module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Håstad, "Satisfying Degree- $d$
   Equations over GF[2] ${ }^{n}$", toc-v009a027, DOI:
   https://doi.org/10.4086/toc.2013.v009a027. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v009a027.AffineFactors
public import Papers.toc_v009a027.DenseWitness
public import Papers.toc_v009a027.ImperfectCompleteness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Implied Affine Condition Detection and Elimination (Section 4.1)

This module implements the polynomial-time algebraic preprocessing phase of Section 4.1 of
Johan Håstad's paper *"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"*
(`doi:10.4086/toc.2013.v009a027`), building on the GF(2) witness finder `denseSolveWitness` in
`Papers.toc_v009a027.DenseWitness`:

1. **Implied affine condition detector (`findImpliedAffine`)**: for a canonical degree-$\le d$
   polynomial $P(x) = P_0(x) + x_{v_0} P_1(x)$, constructs the linear system for $P = A \cdot P_1$
   (eq. 4.1) and tests every candidate pivot variable $v_0$.
2. **Iterative affine elimination (`elimAffineLoop`)**: repeatedly finds an implied affine
   condition $x_{v_0} = R(x)$, eliminates $v_0$ from all equations while canonicalizing mod 2
   (maintaining the polynomial size bound $\le (n + 1)^d$ monomials per equation), and records
   the elimination step for exact back-substitution (`backSubst`).

## Main definitions

* `Papers.toc_v009a027.findImpliedAffine`: polynomial-time implied affine condition finder.
* `Papers.toc_v009a027.elimAffineLoop`, `Papers.toc_v009a027.backSubst`: polynomial-time
  affine elimination loop and back-substitution.

## Main results

* `Papers.toc_v009a027.findImpliedAffine_sound`,
  `Papers.toc_v009a027.findImpliedAffine_complete`: soundness and completeness of eq. (4.1)
  detection.
* `Papers.toc_v009a027.elimAffineLoop_spec`,
  `Papers.toc_v009a027.computableInPolyTime_elimAffineLoopD`: elimination preserves
  satisfiability, degree, and factored-degree, removes all implied affine conditions, and runs
  in polynomial time for every fixed degree `d`.
-/

public section

namespace Papers.toc_v009a027

open Cslib.Complexity Cslib.Complexity.XORSAT Cslib.BitString
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Implied affine condition detection (eq. 4.1) -/

/-- Candidate monomials appearing in `p₀`, `p₁`, or `x_u * p₁` (`u ∈ otherVars`). -/
@[expose] def affCandMons (vars : List ℕ) (v₀ : ℕ) (p : PolyEq) : PolyEq :=
  let p₀ := p.filter fun m => decide (v₀ ∉ m)
  let p₁ := (p.filter fun m => decide (v₀ ∈ m)).map fun m => m.filter fun u => decide (u ≠ v₀)
  let others := vars.filter fun u => decide (u ≠ v₀)
  let raw := p₀ ++ p₁ ++ others.flatMap fun u => p₁.map fun m => canonMon vars (u :: m)
  raw.eraseDupsBy fun a b => decide (a = b)

/-- Construct the dense GF(2) linear system for eq. (4.1):
`c₀ * p₁ + ∑_{u ∈ vars \ {v₀}} α_u * (x_u * p₁) = p₀`
with unknowns `(c₀, (α_u)_{u ∈ vars \ {v₀}})` of width `1 + (vars.filter (≠ v₀)).length`. -/
@[expose] def buildAffSystem (vars : List ℕ) (v₀ : ℕ) (p : PolyEq) : Dense.Input :=
  let p₀ := p.filter fun m => decide (v₀ ∉ m)
  let p₁ := (p.filter fun m => decide (v₀ ∈ m)).map fun m => m.filter fun u => decide (u ≠ v₀)
  let others := vars.filter fun u => decide (u ≠ v₀)
  let cands := affCandMons vars v₀ p
  let rows : Dense.System := cands.map fun m =>
    ⟨oddCount p₁ m :: others.map fun u =>
        oddCount (p₁.map fun m' => canonMon vars (u :: m')) m,
      oddCount p₀ m⟩
  ⟨1 + others.length, rows⟩

/-- Convert a solution vector `c₀ :: α` for pivot `v₀` into the substitution polynomial
`rhs = (1 ⊕ c₀) ⊕ ⨁_{u : α_u = true} x_u` representing `x_{v₀} = rhs` (i.e., `A(x) = 1`). -/
@[expose] def solToSubstRhs (others : List ℕ) (sol : List Bool) : PolyEq :=
  let c₀ := sol.headD false
  let linTerms := ((others.zip sol.tail).filter fun p => p.2).map fun p => [p.1]
  if c₀ then linTerms else [] :: linTerms

/-- Test a single candidate pivot variable `v₀` on polynomial `p`: returns `some (v₀, rhs)` if
`p = 1` implies `x_{v₀} = rhs`. -/
@[expose] def findImpliedForVar (vars : List ℕ) (p : PolyEq) (v₀ : ℕ) : Option (ℕ × PolyEq) :=
  let sys := buildAffSystem vars v₀ p
  if Dense.decide sys then
    let others := vars.filter fun u => decide (u ≠ v₀)
    some (v₀, solToSubstRhs others (denseSolveWitness sys))
  else none

/-- Test all variables in `vars` for an implied affine condition of `p`. -/
@[expose] def findImpliedForPoly (vars : List ℕ) (p : PolyEq) : Option (ℕ × PolyEq) :=
  (vars.find? fun v₀ => Dense.decide (buildAffSystem vars v₀ p)).map fun v₀ =>
    let others := vars.filter fun u => decide (u ≠ v₀)
    (v₀, solToSubstRhs others (denseSolveWitness (buildAffSystem vars v₀ p)))

/-- Search a system `F` for any equation implying an affine condition. -/
@[expose] def findImpliedAffine (vars : List ℕ) (F : PolySystem) : Option (ℕ × PolyEq) :=
  (F.find? fun p => (findImpliedForPoly vars p).isSome).bind (findImpliedForPoly vars)

/-- Expansion of `findImpliedAffine` in terms of `List.find?`. -/
theorem findImpliedAffine_eq (vars : List ℕ) (F : PolySystem) :
    findImpliedAffine vars F =
      (F.find? fun p => (findImpliedForPoly vars p).isSome).bind (findImpliedForPoly vars) := rfl

/-- Substitute `x_{v₀} := rhs` into a canonical polynomial `q`, canonicalizing mod 2. -/
@[expose] def substAffine (vars : List ℕ) (v₀ : ℕ) (rhs : PolyEq) (q : PolyEq) : PolyEq :=
  let q₀ := q.filter fun m => decide (v₀ ∉ m)
  let q₁ := (q.filter fun m => decide (v₀ ∈ m)).map fun m => m.filter fun u => decide (u ≠ v₀)
  reducePoly vars (q₀ ++ polyMul rhs q₁)

/-- State of the Section 4.1 affine elimination loop. -/
@[ext] structure ElimState where
  /-- Remaining active variables. -/
  remVars : List ℕ
  /-- Residual canonicalized polynomial system over `remVars`. -/
  curr : PolySystem
  /-- Recorded eliminations `(v₀, rhs)` (most recently eliminated variable at the head). -/
  substs : List (ℕ × PolyEq)
  deriving DecidableEq

/-- Framed encoding of `ElimState`. -/
enc_structure encElimState : ElimState where
  remVars : (encList encNat), curr : encPolySystem, substs : (encList (encPair encNat encPolyEq))

/-- One step of the Section 4.1 affine elimination loop. -/
@[expose] def elimStep (s : ElimState) : ElimState :=
  match findImpliedAffine s.remVars s.curr with
  | none => s
  | some (v₀, rhs) =>
    let nextVars := s.remVars.filter fun u => decide (u ≠ v₀)
    ⟨nextVars, s.curr.map (substAffine nextVars v₀ rhs), (v₀, rhs) :: s.substs⟩

/-- Run `n = (sysVars F).length` steps of affine elimination starting from `F`. -/
@[expose] def elimAffineLoop (F : PolySystem) : ElimState :=
  let vars := sysVars F
  elimStep^[vars.length] ⟨vars, F.map (reducePoly vars), []⟩

/-- Back-substitute along `substs` (head-to-tail) starting from an assignment `trueVars` to the
remaining variables. -/
@[expose] def backSubst (substs : List (ℕ × PolyEq)) (trueVars : List ℕ) : List ℕ :=
  substs.foldl (fun tv pair =>
    if PolyEq.eval (fun v => decide (v ∈ tv)) pair.2 then
      pair.1 :: tv
    else
      tv.filter fun u => decide (u ≠ pair.1)) trueVars

/-- Expansion of `backSubst` as a left fold over recorded substitutions. -/
theorem backSubst_eq_foldl (substs : List (ℕ × PolyEq)) (trueVars : List ℕ) :
    backSubst substs trueVars = substs.foldl (fun tv pair =>
      if PolyEq.eval (fun v => decide (v ∈ tv)) pair.2 then pair.1 :: tv
      else tv.filter fun u => decide (u ≠ pair.1)) trueVars := rfl

/-- Boolean decision procedure checking whether every monomial in `F` has length `≤ d`. -/
@[expose] def hasDegreeLeBool (d : ℕ) (F : PolySystem) : Bool :=
  F.all fun p => p.all fun m => decide (m.length ≤ d)

/-- Degree-capped Section 4.1 affine elimination loop (identical to `elimAffineLoop F` when
`F.HasDegreeLe d`, and unconditionally polynomial-time on all inputs for every fixed `d`). -/
@[expose] def elimAffineLoopD (d : ℕ) (F : PolySystem) : ElimState :=
  let ok := hasDegreeLeBool d F
  let vars := if ok then sysVars F else []
  let initCurr := if ok then F.map (reducePoly vars) else []
  elimStep^[vars.length] ⟨vars, initCurr, []⟩

/-! ### Semantic correctness of `buildAffSystem`, `findImpliedAffine`, `substAffine`, `backSubst` -/

private theorem buildAffSystem_width (vars : List ℕ) (v₀ : ℕ) (p : PolyEq) :
    Dense.Width (buildAffSystem vars v₀ p).width (buildAffSystem vars v₀ p).rows := by
  intro r hr
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
  simp only [buildAffSystem, List.length_cons, List.length_map]; omega

theorem PolyEq.eval_solToSubstRhs {others : List ℕ} {sol : List Bool}
    (hlen : sol.length = 1 + others.length) (σ : ℕ → Bool) :
    PolyEq.eval σ (solToSubstRhs others sol) =
      (!(sol.headD false) ^^ Dense.dot sol.tail (others.map σ)) := by
  cases sol with
  | nil => simp only [List.length_nil] at hlen; omega
  | cons c₀ α =>
    simp only [List.length_cons, Nat.add_comm 1 others.length, Nat.add_right_cancel_iff] at hlen
    have hlin : PolyEq.eval σ (((others.zip α).filter fun p => p.2).map fun p => [p.1]) =
        Dense.dot α (others.map σ) := by
      clear hlen
      induction others generalizing α with
      | nil => simp [Dense.dot]
      | cons u us ih =>
        cases α with
        | nil => simp [Dense.dot]
        | cons b bs =>
          simp only [List.zip_cons_cons, List.filter_cons, List.map_cons, Dense.dot]
          cases b
          · simp [ih, Bool.zero_eq_false, Bool.mul_eq_and]
          · simp only [↓reduceIte, List.map_cons, PolyEq.eval_cons, Monomial.eval_cons,
              Monomial.eval_nil, Bool.and_true, ih, Bool.add_eq_xor]
            cases σ u <;> cases Dense.dot bs (us.map σ) <;> decide
    simp only [solToSubstRhs, List.headD_cons, List.tail_cons]
    cases c₀
    · simp only [Bool.false_eq_true, ↓reduceIte, PolyEq.eval_cons, Monomial.eval_nil, hlin,
        Bool.not_false]
    · simp only [↓reduceIte, hlin, Bool.not_true, Bool.false_xor]

theorem solToSubstRhs_vars {others : List ℕ} {sol : List Bool} {m : Monomial}
    (hm : m ∈ solToSubstRhs others sol) :
    m.length ≤ 1 ∧ ∀ u ∈ m, u ∈ others := by
  dsimp only [solToSubstRhs] at hm
  split_ifs at hm
  · obtain ⟨⟨u, b⟩, hub, rfl⟩ := List.mem_map.mp hm
    refine ⟨by simp, fun v hv => ?_⟩
    rw [List.mem_singleton.mp hv]
    exact (List.of_mem_zip (List.mem_filter.mp hub).1).1
  · rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨by simp, by simp⟩
    · obtain ⟨⟨u, b⟩, hub, rfl⟩ := List.mem_map.mp hm'
      refine ⟨by simp, fun v hv => ?_⟩
      rw [List.mem_singleton.mp hv]
      exact (List.of_mem_zip (List.mem_filter.mp hub).1).1

theorem solToSubstRhs_length_le (others : List ℕ) (sol : List Bool) :
    (solToSubstRhs others sol).length ≤ others.length + 1 := by
  dsimp only [solToSubstRhs]
  have hlin : (((others.zip sol.tail).filter fun p => p.2).map fun p => [p.1]).length ≤
      others.length := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans
      (by rw [List.length_zip]; exact Nat.min_le_left _ _)
  split_ifs
  · omega
  · rw [List.length_cons]; omega

private theorem eval_split_var (v₀ : ℕ) (p : PolyEq) (σ : ℕ → Bool) :
    let p₀ := p.filter fun m => decide (v₀ ∉ m)
    let p₁ := (p.filter fun m => decide (v₀ ∈ m)).map fun m => m.filter fun u => decide (u ≠ v₀)
    PolyEq.eval σ p = (PolyEq.eval σ p₀ ^^ (σ v₀ && PolyEq.eval σ p₁)) := by
  induction p with
  | nil => simp
  | cons m ps ih =>
    simp only [List.filter_cons, PolyEq.eval_cons] at ih ⊢
    by_cases hv : v₀ ∈ m
    · have hfilt : (σ v₀ && Monomial.eval σ (m.filter fun u => decide (u ≠ v₀))) =
          Monomial.eval σ m := by
        apply Bool.eq_iff_iff.mpr
        simp only [Monomial.eval_eq_all, Bool.and_eq_true, List.all_eq_true]
        constructor
        · rintro ⟨h1, h2⟩ u hu
          by_cases huv : u = v₀
          · exact huv ▸ h1
          · exact h2 u (List.mem_filter.mpr ⟨hu, decide_eq_true huv⟩)
        · intro h
          exact ⟨h v₀ hv, fun u hu => h u (List.mem_filter.mp hu).1⟩
      simp only [hv, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        List.map_cons, PolyEq.eval_cons, ih]
      rw [← hfilt]
      cases σ v₀ <;>
        cases Monomial.eval σ (m.filter fun u => decide (u ≠ v₀)) <;>
        cases PolyEq.eval σ (ps.filter fun m => decide (v₀ ∉ m)) <;>
        cases PolyEq.eval σ ((ps.filter fun m => decide (v₀ ∈ m)).map
          fun m => m.filter fun u => decide (u ≠ v₀)) <;> decide
    · simp only [hv, not_false_eq_true, decide_true, ↓reduceIte, decide_false, Bool.false_eq_true,
        PolyEq.eval_cons, ih]
      cases Monomial.eval σ m <;> cases PolyEq.eval σ (ps.filter fun m => decide (v₀ ∉ m)) <;>
        cases (σ v₀ && PolyEq.eval σ ((ps.filter fun m => decide (v₀ ∈ m)).map
          fun m => m.filter fun u => decide (u ≠ v₀))) <;> decide

private theorem eval_polyMul_solToSubstRhs_iff {vars : List ℕ} (hnd : vars.Nodup)
    {v₀ : ℕ} {p : PolyEq} (hp : IsCanonPoly vars p)
    {sol : List Bool} (hlen : sol.length = (buildAffSystem vars v₀ p).width) :
    Dense.Holds (buildAffSystem vars v₀ p).rows sol ↔
      ∀ σ : ℕ → Bool, PolyEq.eval σ p = true →
        σ v₀ = PolyEq.eval σ (solToSubstRhs (vars.filter fun u => decide (u ≠ v₀)) sol) := by
  let p₀ := p.filter fun m => decide (v₀ ∉ m)
  let p₁ := (p.filter fun m => decide (v₀ ∈ m)).map fun m => m.filter fun u => decide (u ≠ v₀)
  let others := vars.filter fun u => decide (u ≠ v₀)
  have hlen' : sol.length = 1 + others.length := hlen
  let c₀ := sol.headD false
  let α := sol.tail
  -- Polynomial `Q(x) = p₀(x) ⊕ (c₀ ⊕ ∑ α_u x_u) * p₁(x)` as a canonical list over `vars`.
  let Qraw : PolyEq :=
    p₀ ++ (if c₀ then p₁ else []) ++
      ((others.zip α).filter fun q => q.2).flatMap fun q =>
        p₁.map fun m => canonMon vars (q.1 :: m)
  have hQraw_eval (σ : ℕ → Bool) :
      PolyEq.eval σ Qraw =
        (PolyEq.eval σ p₀ ^^ ((c₀ ^^ Dense.dot α (others.map σ)) && PolyEq.eval σ p₁)) := by
    have hpart2 : PolyEq.eval σ
        (((others.zip α).filter fun q => q.2).flatMap fun q =>
          p₁.map fun m => canonMon vars (q.1 :: m)) =
        (Dense.dot α (others.map σ) && PolyEq.eval σ p₁) := by
      have hp₁_sub : ∀ m ∈ p₁, ∀ v ∈ m, v ∈ vars := fun m hm v hv => by
        obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
        exact (hp.2 m' (List.mem_filter.mp hm').1).subset (List.mem_filter.mp hv).1
      have hterm (q : PolyEq) (hq_sub : ∀ m ∈ q, ∀ v ∈ m, v ∈ vars) (u : ℕ) (hu : u ∈ vars) :
          PolyEq.eval σ (q.map fun m => canonMon vars (u :: m)) = (σ u && PolyEq.eval σ q) := by
        induction q with
        | nil => simp
        | cons m ms ih =>
          simp only [List.map_cons, PolyEq.eval_cons]
          have hsub : ∀ v ∈ u :: m, v ∈ vars := fun v hv => by
            rcases List.mem_cons.mp hv with rfl | hvm
            · exact hu
            · exact hq_sub m List.mem_cons_self v hvm
          rw [Monomial.eval_canonMon hsub, Monomial.eval_cons,
            ih (fun m' hm' => hq_sub m' (List.mem_cons_of_mem m hm'))]
          cases σ u <;> cases Monomial.eval σ m <;> cases PolyEq.eval σ ms <;> decide
      have hsub_others : ∀ u ∈ others, u ∈ vars := fun u hu => (List.mem_filter.mp hu).1
      have hgen : ∀ (l : List ℕ) (a : List Bool), (∀ u ∈ l, u ∈ vars) →
          PolyEq.eval σ (((l.zip a).filter fun q => q.2).flatMap fun q =>
            p₁.map fun m => canonMon vars (q.1 :: m)) =
          (Dense.dot a (l.map σ) && PolyEq.eval σ p₁) := by
        intro l
        induction l with
        | nil => intro a _; simp [Dense.dot]
        | cons u us ih =>
          intro a hl
          cases a with
          | nil => simp [Dense.dot]
          | cons b bs =>
            simp only [List.zip_cons_cons, List.filter_cons, List.map_cons, Dense.dot]
            have hu_v : u ∈ vars := hl u List.mem_cons_self
            have hus_v : ∀ w ∈ us, w ∈ vars := fun w hw => hl w (List.mem_cons_of_mem u hw)
            cases b
            · simp [ih bs hus_v, Bool.mul_eq_and, Bool.add_eq_xor]
            · simp only [↓reduceIte, List.flatMap_cons, PolyEq.eval_append,
                hterm p₁ hp₁_sub u hu_v, ih bs hus_v, Bool.add_eq_xor]
              cases σ u <;> cases Dense.dot bs (us.map σ) <;> cases PolyEq.eval σ p₁ <;> decide
      exact hgen others α hsub_others
    simp only [Qraw, PolyEq.eval_append, hpart2]
    cases c₀
    · simp only [Bool.false_eq_true, ↓reduceIte, PolyEq.eval_nil, Bool.xor_false, Bool.false_xor]
    · simp only [↓reduceIte, Bool.true_xor]
      cases PolyEq.eval σ p₀ <;> cases Dense.dot α (others.map σ) <;> cases PolyEq.eval σ p₁ <;>
        decide
  have hQraw_odd (m : Monomial) :
      oddCount Qraw m =
        (oddCount p₀ m ^^ Dense.dot
          (oddCount p₁ m :: others.map fun u =>
            oddCount (p₁.map fun m' => canonMon vars (u :: m')) m) sol) := by
    cases sol with
    | nil => simp only [List.length_nil] at hlen'; omega
    | cons c0 α' =>
      have hα_odd :
          oddCount (((others.zip α').filter fun q => q.2).flatMap fun q =>
            p₁.map fun m' => canonMon vars (q.1 :: m')) m =
          Dense.dot
            (others.map fun u => oddCount (p₁.map fun m' => canonMon vars (u :: m')) m) α' := by
        clear hlen hlen' c₀ α Qraw hQraw_eval
        induction others generalizing α' with
        | nil => simp [oddCount_nil, Dense.dot]
        | cons u us ih =>
          cases α' with
          | nil => simp [oddCount_nil, Dense.dot]
          | cons b bs =>
            simp only [List.zip_cons_cons, List.filter_cons, List.map_cons, Dense.dot]
            cases b
            · simp [ih, Bool.zero_eq_false, Bool.mul_eq_and]
            · simp only [↓reduceIte, List.flatMap_cons, oddCount_append, ih, Bool.add_eq_xor]
              cases oddCount (p₁.map fun m' => canonMon vars (u :: m')) m <;>
                cases Dense.dot (us.map fun u =>
                  oddCount (p₁.map fun m' => canonMon vars (u :: m')) m) bs <;> decide
      simp only [Qraw, c₀, α, List.headD_cons, List.tail_cons, oddCount_append, hα_odd, Dense.dot]
      cases c0
      · simp [oddCount_nil, Bool.zero_eq_false, Bool.mul_eq_and]
      · simp only [↓reduceIte, Bool.add_eq_xor]
        cases oddCount p₀ m <;> cases oddCount p₁ m <;>
          cases Dense.dot (others.map fun u =>
            oddCount (p₁.map fun m' => canonMon vars (u :: m')) m) α' <;> decide
  have hQraw_sub_cands : ∀ m ∈ Qraw, m ∈ affCandMons vars v₀ p := by
    intro m hm
    rw [affCandMons, mem_eraseDupsBy_eq_iff]
    simp only [Qraw, List.mem_append] at hm ⊢
    rcases hm with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · split_ifs at h2
      · exact Or.inl (Or.inr h2)
      · simp at h2
    · right
      obtain ⟨⟨u, b⟩, hub, hm'⟩ := List.mem_flatMap.mp h3
      exact List.mem_flatMap.mpr ⟨u, (List.of_mem_zip (List.mem_filter.mp hub).1).1, hm'⟩
  have hQraw_canon : IsCanonPoly vars (cancelDups Qraw) := by
    refine ⟨nodup_cancelDups _, fun m hm => ?_⟩
    have hmQ := (mem_cancelDups_iff.mp hm).1
    simp only [Qraw, List.mem_append] at hmQ
    rcases hmQ with (h1 | h2) | h3
    · exact hp.2 m (List.mem_filter.mp h1).1
    · split_ifs at h2
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp h2
        exact List.filter_sublist.trans (hp.2 m' (List.mem_filter.mp hm').1)
      · simp at h2
    · obtain ⟨_, _, hm'⟩ := List.mem_flatMap.mp h3
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm'
      exact canonMon_sublist vars _
  -- Equivalence: `Dense.Holds` ↔ `cancelDups Qraw = []` ↔ `∀ σ, PolyEq.eval σ Qraw = false`!
  have hholds_iff_Q : Dense.Holds (buildAffSystem vars v₀ p).rows sol ↔
      ∀ σ : ℕ → Bool, PolyEq.eval σ Qraw = false := by
    have h1 : Dense.Holds (buildAffSystem vars v₀ p).rows sol ↔ cancelDups Qraw = [] := by
      simp only [Dense.Holds, buildAffSystem, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      constructor
      · intro h
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro m hm
        have ⟨hmQ, hodd⟩ := mem_cancelDups_iff.mp hm
        have hrow := h m (hQraw_sub_cands m hmQ)
        have hq := hQraw_odd m
        rw [hrow, Bool.xor_self] at hq
        exact absurd (hodd.symm.trans hq) (by decide)
      · intro hnil m hm
        have hodd : oddCount Qraw m = false := by
          by_contra htr
          have hmQ : m ∈ Qraw := by
            -- If `oddCount Qraw m = true`, then `m ∈ Qraw`!
            have hmem_of_odd : ∀ (l : PolyEq), oddCount l m = true → m ∈ l := by
              intro l; induction l with
              | nil => simp [oddCount_nil]
              | cons a as ih =>
                rw [oddCount_cons]
                by_cases hma : a = m
                · subst hma; intro _; exact List.mem_cons_self
                · simp only [decide_eq_false hma, Bool.false_xor]
                  intro h; exact List.mem_cons_of_mem a (ih h)
            exact hmem_of_odd Qraw (Bool.eq_true_of_not_eq_false htr)
          have hmem := mem_cancelDups_iff.mpr ⟨hmQ, Bool.eq_true_of_not_eq_false htr⟩
          rw [hnil] at hmem; simp at hmem
        have hq := hQraw_odd m
        rw [hodd] at hq
        cases h1' : oddCount p₀ m <;>
          cases h2' : Dense.dot (oddCount p₁ m :: others.map fun u =>
            oddCount (p₁.map fun m' => canonMon vars (u :: m')) m) sol <;>
          simp only [h1', h2', Bool.xor_false, Bool.xor_true] at hq ⊢ <;>
          exact absurd hq (by decide)
    rw [h1]
    constructor
    · intro hnil σ
      rw [← PolyEq.eval_cancelDups, hnil]; rfl
    · intro hall
      by_contra hne
      obtain ⟨σ, hσ⟩ := (isCanonPoly_nontrivial_iff hnd hQraw_canon).mpr hne
      rw [PolyEq.eval_cancelDups] at hσ
      exact absurd (hσ.symm.trans (hall σ)) (by decide)
  rw [hholds_iff_Q]
  -- Finally connect `∀ σ, eval σ Qraw = false` with `∀ σ, eval σ p = true → σ v₀ = eval σ rhs`!
  have hQ_indep : ∀ (σ : ℕ → Bool) (b : Bool),
      PolyEq.eval (Function.update σ v₀ b) Qraw = PolyEq.eval σ Qraw := by
    intro σ b
    rw [hQraw_eval, hQraw_eval]
    have hp₀_eq : PolyEq.eval (Function.update σ v₀ b) p₀ = PolyEq.eval σ p₀ :=
      PolyEq.eval_congr fun m hm u hu =>
        Function.update_of_ne
          (fun (h : u = v₀) => of_decide_eq_true (List.mem_filter.mp hm).2 (h ▸ hu)) _ _
    have hp₁_eq : PolyEq.eval (Function.update σ v₀ b) p₁ = PolyEq.eval σ p₁ :=
      PolyEq.eval_congr fun m hm u hu => by
        obtain ⟨m', _, rfl⟩ := List.mem_map.mp hm
        exact Function.update_of_ne (of_decide_eq_true (List.mem_filter.mp hu).2) _ _
    have hmap_eq : others.map (Function.update σ v₀ b) = others.map σ :=
      List.map_congr_left fun u hu =>
        Function.update_of_ne (of_decide_eq_true (List.mem_filter.mp hu).2) _ _
    rw [hp₀_eq, hp₁_eq, hmap_eq]
  constructor
  · intro hQ0 σ hσ
    have h1 := eval_split_var v₀ p σ
    have h2 := hQ0 σ
    rw [hQraw_eval] at h2
    rw [PolyEq.eval_solToSubstRhs hlen' σ]
    rw [hσ] at h1
    change true = (PolyEq.eval σ p₀ ^^ (σ v₀ && PolyEq.eval σ p₁)) at h1
    change σ v₀ = (!c₀ ^^ Dense.dot α (others.map σ))
    cases h_sv : σ v₀ <;> cases h_p0 : PolyEq.eval σ p₀ <;> cases h_p1 : PolyEq.eval σ p₁ <;>
      cases h_c0 : c₀ <;> cases h_dot : Dense.dot α (others.map σ) <;>
      simp [h_sv, h_p0, h_p1, h_c0, h_dot] at h1 h2 ⊢
  · intro himp σ
    by_contra htr
    have hQ1 : PolyEq.eval σ Qraw = true := Bool.eq_true_of_not_eq_false htr
    -- Set `v₀` to make `σ' v₀ ≠ eval σ' rhs` (i.e., `A(σ') = 0`), then `eval σ' p = true`,
    -- contradicting `himp`!
    let b : Bool := c₀ ^^ Dense.dot α (others.map σ)
    let σ' := Function.update σ v₀ b
    have hQ' : PolyEq.eval σ' Qraw = true := (hQ_indep σ b).trans hQ1
    have hmap_eq : others.map σ' = others.map σ :=
      List.map_congr_left fun u hu =>
        Function.update_of_ne (of_decide_eq_true (List.mem_filter.mp hu).2) _ _
    have hp' : PolyEq.eval σ' p = true := by
      rw [eval_split_var v₀ p σ']
      rw [hQraw_eval, hmap_eq] at hQ'
      have hsv' : σ' v₀ = b := Function.update_self v₀ b σ
      rw [hsv']
      exact hQ'
    have hcontra := himp σ' hp'
    rw [PolyEq.eval_solToSubstRhs hlen' σ', hmap_eq] at hcontra
    have hsv' : σ' v₀ = b := Function.update_self v₀ b σ
    rw [hsv'] at hcontra
    cases c₀ <;> cases Dense.dot α (others.map σ) <;> simp [b, c₀, α] at hcontra

/-- Soundness of `findImpliedForPoly`: if it returns `some (v₀, rhs)`, then `v₀ ∈ vars`, `rhs` has
degree `≤ 1` and length `≤ vars.length + 1` on `vars \ {v₀}`, and `p(σ) = 1 → σ v₀ = rhs(σ)`. -/
theorem findImpliedForPoly_sound {vars : List ℕ} (hnd : vars.Nodup) {p : PolyEq}
    (hp : IsCanonPoly vars p) {v₀ : ℕ} {rhs : PolyEq}
    (hfind : findImpliedForPoly vars p = some (v₀, rhs)) :
    v₀ ∈ vars ∧ rhs.HasDegreeLe 1 ∧ rhs.length ≤ vars.length + 1 ∧
    (∀ m ∈ rhs, ∀ u ∈ m, u ∈ vars ∧ u ≠ v₀) ∧
    (∀ σ : ℕ → Bool, PolyEq.eval σ p = true → σ v₀ = PolyEq.eval σ rhs) := by
  unfold findImpliedForPoly at hfind
  cases h : vars.find? (fun v => Dense.decide (buildAffSystem vars v p)) with
  | none => simp [h] at hfind
  | some v =>
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
    rcases hfind with ⟨hv_eq, rfl⟩
    subst v
    have hv_mem : v₀ ∈ vars := List.mem_of_find?_eq_some h
    have hdec : Dense.decide (buildAffSystem vars v₀ p) = true :=
      List.find?_some (p := fun v => Dense.decide (buildAffSystem vars v p)) h
    obtain ⟨hw, hsat⟩ := (Dense.decide_eq_true_iff _).mp hdec
    obtain ⟨hlen, hholds⟩ := denseSolveWitness_correct hw hsat
    refine ⟨hv_mem, fun m hm => (solToSubstRhs_vars hm).1,
      (solToSubstRhs_length_le _ _).trans (Nat.add_le_add_right (List.length_filter_le _ _) 1),
      fun m hm u hu => ?_, (eval_polyMul_solToSubstRhs_iff hnd hp hlen).mp hholds⟩
    have hu_in := (solToSubstRhs_vars hm).2 u hu
    exact ⟨(List.mem_filter.mp hu_in).1, of_decide_eq_true (List.mem_filter.mp hu_in).2⟩

/-- Completeness of `findImpliedForPoly`: if `findImpliedForPoly vars p = none`, then the Boolean
function `fun x : Fin vars.length → Bool => PolyEq.eval (env x) p` has `NoAffineFactor`! -/
theorem findImpliedForPoly_complete {vars : List ℕ} (hnd : vars.Nodup) {p : PolyEq}
    (hp : IsCanonPoly vars p) (hnone : findImpliedForPoly vars p = none) :
    NoAffineFactor (fun x : Fin vars.length → Bool =>
      bitVal (ZMod 2) (PolyEq.eval (fun v =>
        if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false) p)) := by
  rintro ⟨A, hA, himp⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin vars.length, linearPart A j = 1 := by
    by_contra h; push Not at h
    exact hA.2 (funext fun j => (zmod2_cases (linearPart A j)).resolve_right (h j))
  let v₀ : ℕ := vars[j₀.1]'j₀.2
  have hv₀_mem : v₀ ∈ vars := List.getElem_mem j₀.2
  let others := vars.filter fun u => decide (u ≠ v₀)
  -- Build the witness `sol` from `A`!
  let c₀ : Bool := bitEquiv (A (fun _ => false))
  let α : List Bool := others.map fun u =>
    if h : u ∈ vars then bitEquiv (linearPart A ⟨vars.idxOf u, List.idxOf_lt_length_iff.mpr h⟩)
    else false
  let sol : List Bool := c₀ :: α
  have hlen : sol.length = (buildAffSystem vars v₀ p).width := by
    simp only [sol, α, buildAffSystem, others, List.length_cons, List.length_map]; omega
  have hholds : Dense.Holds (buildAffSystem vars v₀ p).rows sol := by
    rw [eval_polyMul_solToSubstRhs_iff hnd hp hlen]
    intro σ hσ
    let x : Fin vars.length → Bool := fun j => σ (vars[j.1]'j.2)
    have hEval_eq : PolyEq.eval (fun v =>
        if h : v ∈ vars then x ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else false) p =
        PolyEq.eval σ p := by
      refine PolyEq.eval_congr fun m hm v hv => ?_
      have hv_mem : v ∈ vars := (hp.2 m hm).subset hv
      simp [hv_mem, x]
    have hAx1 : A x = 1 := himp x (by dsimp only; rw [hEval_eq, hσ]; rfl)
    have hAx_exp := eq_const_add_sum_linearPart hA.1 x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, one_mul] at hAx_exp
    have hdot_eq : bitVal (ZMod 2) (Dense.dot α (others.map σ)) =
        ∑ j ∈ Finset.univ.erase j₀, linearPart A j * bitVal (ZMod 2) (x j) := by
      have h1 : ∀ (l : List ℕ), l.Nodup → (∀ u ∈ l, u ∈ vars) →
          bitVal (ZMod 2) (Dense.dot
            (l.map fun u => if h : u ∈ vars then
              bitEquiv (linearPart A ⟨vars.idxOf u, List.idxOf_lt_length_iff.mpr h⟩) else false)
            (l.map σ)) =
          ∑ u ∈ l.toFinset,
            (if h : u ∈ vars then
              linearPart A ⟨vars.idxOf u, List.idxOf_lt_length_iff.mpr h⟩ else 0) *
              bitVal (ZMod 2) (σ u) := by
        intro l
        induction l with
        | nil => intro _ _; simp [Dense.dot, bitVal_false]
        | cons u us ih =>
          intro hnd_l hsub_l
          rw [List.nodup_cons] at hnd_l
          have hu_v : u ∈ vars := hsub_l u List.mem_cons_self
          have hus_v : ∀ w ∈ us, w ∈ vars := fun w hw => hsub_l w (List.mem_cons_of_mem u hw)
          simp only [List.map_cons, Dense.dot, List.toFinset_cons]
          rw [Finset.sum_insert (by simp [hnd_l.1])]
          have hbit_add (a b : Bool) : bitVal (ZMod 2) (a + b) =
            bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
            cases a <;> cases b <;> decide
          have hbit_mul (a b : Bool) : bitVal (ZMod 2) (a * b) =
            bitVal (ZMod 2) a * bitVal (ZMod 2) b := by
            cases a <;> cases b <;> decide
          rw [hbit_add, hbit_mul, ih hnd_l.2 hus_v]
          simp only [hu_v, ↓reduceDIte]
          congr 1
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
            (linearPart A ⟨vars.idxOf u, List.idxOf_lt_length_iff.mpr hu_v⟩) with hz | hz <;>
            simp [hz, bitEquiv, bitVal]
      rw [h1 others (hnd.filter _) (fun u hu => (List.mem_filter.mp hu).1)]
      refine (Finset.sum_nbij (fun j : Fin vars.length => vars[j.1]'j.2)
        (fun j hj => ?_) (fun a _ b _ h => ?_) (fun u hu => ?_) (fun j _ => ?_)).symm
      · rw [List.mem_toFinset]
        refine List.mem_filter.mpr ⟨List.getElem_mem j.2, decide_eq_true fun h => ?_⟩
        exact Finset.ne_of_mem_erase hj (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
      · simp only [Finset.mem_coe, List.mem_toFinset] at hu
        have ⟨hu_v, hu_ne⟩ := List.mem_filter.mp hu
        refine ⟨⟨vars.idxOf u, List.idxOf_lt_length_iff.mpr hu_v⟩,
          Finset.mem_erase.mpr ⟨fun h => of_decide_eq_true hu_ne ?_, Finset.mem_univ _⟩,
          List.getElem_idxOf _⟩
        have hidx : vars.idxOf u = j₀.1 := congrArg Fin.val h
        exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu_v)).symm.trans
          (by simp only [v₀, hidx])
      · have hmem : vars[j.1]'j.2 ∈ vars := List.getElem_mem j.2
        simp only [hmem, ↓reduceDIte, x]
        congr 2
        exact (Fin.ext (List.Nodup.idxOf_getElem hnd j.1 j.2)).symm
    rw [PolyEq.eval_solToSubstRhs hlen σ]
    have hAx_bit : bitVal (ZMod 2) (σ v₀) =
        1 + A (fun _ => false) + bitVal (ZMod 2) (Dense.dot α (others.map σ)) := by
      rw [hdot_eq]
      have hxv : x j₀ = σ v₀ := rfl
      rw [hxv] at hAx_exp
      rw [hAx1] at hAx_exp
      have hself (z : ZMod 2) : z + z = 0 := by decide +revert
      have := congrArg (· + A (fun _ => false) +
        ∑ j ∈ Finset.univ.erase j₀, linearPart A j * bitVal (ZMod 2) (x j)) hAx_exp
      calc bitVal (ZMod 2) (σ v₀)
          = A (fun _ => false) + (bitVal (ZMod 2) (σ v₀) +
              ∑ j ∈ Finset.univ.erase j₀, linearPart A j * bitVal (ZMod 2) (x j)) +
              A (fun _ => false) +
              ∑ j ∈ Finset.univ.erase j₀, linearPart A j * bitVal (ZMod 2) (x j) := by
                have h1 := hself (A (fun _ => false))
                have h2 := hself (∑ j ∈ Finset.univ.erase j₀,
                  linearPart A j * bitVal (ZMod 2) (x j))
                calc _ = bitVal (ZMod 2) (σ v₀) + (A (fun _ => false) + A (fun _ => false)) +
                      ((∑ j ∈ Finset.univ.erase j₀, linearPart A j * bitVal (ZMod 2) (x j)) +
                       (∑ j ∈ Finset.univ.erase j₀, linearPart A j * bitVal (ZMod 2) (x j))) := by
                        rw [h1, h2, add_zero, add_zero]
                  _ = _ := by ring
        _ = 1 + A (fun _ => false) +
              ∑ j ∈ Finset.univ.erase j₀, linearPart A j * bitVal (ZMod 2) (x j) := by
                rw [← hAx_exp]
    have hc0_eq : bitVal (ZMod 2) c₀ = A (fun _ => false) := by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (A (fun _ => false)) with h | h <;>
        simp [c₀, h, bitEquiv, bitVal]
    rw [← hc0_eq] at hAx_bit
    change σ v₀ = (!c₀ ^^ Dense.dot α (others.map σ))
    cases h1 : σ v₀ <;> cases h2 : c₀ <;> cases h3 : Dense.dot α (others.map σ) <;>
      simp only [h1, h2, h3, bitVal_true, bitVal_false, Bool.not_true, Bool.not_false,
        Bool.xor_true, Bool.xor_false] at hAx_bit ⊢ <;>
      exact absurd hAx_bit (by decide)
  -- Now `buildAffSystem vars v₀ p` is satisfiable, so `Dense.decide` returns `true`, contradicting
  -- `hnone`!
  have hdec_true : Dense.decide (buildAffSystem vars v₀ p) = true :=
    (Dense.decide_eq_true_iff _).mpr ⟨buildAffSystem_width vars v₀ p, ⟨sol, hlen, hholds⟩⟩
  unfold findImpliedForPoly at hnone
  rw [Option.map_eq_none_iff] at hnone
  have hfalse := List.find?_eq_none.mp hnone v₀ hv₀_mem
  exact hfalse hdec_true
where
  zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert

/-- Evaluating `substAffine vars v₀ rhs q` equals evaluating `q` with `v₀` updated to
`eval σ rhs`. -/
theorem PolyEq.eval_substAffine {vars : List ℕ} {v₀ : ℕ} {rhs q : PolyEq}
    (hrhs_vars : ∀ m ∈ rhs, ∀ u ∈ m, u ∈ vars)
    (hq_vars : ∀ m ∈ q, ∀ u ∈ m, u = v₀ ∨ u ∈ vars) (σ : ℕ → Bool) :
    PolyEq.eval σ (substAffine vars v₀ rhs q) =
      PolyEq.eval (Function.update σ v₀ (PolyEq.eval σ rhs)) q := by
  unfold substAffine
  have hsub : ∀ m ∈ (q.filter fun m => decide (v₀ ∉ m)) ++
      polyMul rhs ((q.filter fun m => decide (v₀ ∈ m)).map fun m => m.filter fun u => decide (u ≠
        v₀)),
      ∀ u ∈ m, u ∈ vars := by
    intro m hm u hu
    rcases List.mem_append.mp hm with h1 | h2
    · have hne : u ≠ v₀ := fun h => of_decide_eq_true (List.mem_filter.mp h1).2 (h ▸ hu)
      exact (hq_vars m (List.mem_filter.mp h1).1 u hu).resolve_left hne
    · obtain ⟨m₁, hm₁, hm'⟩ := List.mem_flatMap.mp h2
      obtain ⟨m₂, hm₂, rfl⟩ := List.mem_map.mp hm'
      rcases List.mem_append.mp hu with hu1 | hu2
      · exact hrhs_vars m₁ hm₁ u hu1
      · obtain ⟨m', hm'', rfl⟩ := List.mem_map.mp hm₂
        have hne : u ≠ v₀ := of_decide_eq_true (List.mem_filter.mp hu2).2
        exact (hq_vars m' (List.mem_filter.mp hm'').1 u
          (List.mem_filter.mp hu2).1).resolve_left hne
  rw [PolyEq.eval_reducePoly hsub, PolyEq.eval_append, PolyEq.eval_polyMul, eval_split_var v₀ q]
  rw [Function.update_self]
  have hq0 : PolyEq.eval (Function.update σ v₀ (PolyEq.eval σ rhs))
      (q.filter fun m => decide (v₀ ∉ m)) = PolyEq.eval σ (q.filter fun m => decide (v₀ ∉ m)) :=
    PolyEq.eval_congr fun m hm u hu =>
      Function.update_of_ne
        (fun (h : u = v₀) => of_decide_eq_true (List.mem_filter.mp hm).2 (h ▸ hu)) _ _
  have hq1 : PolyEq.eval (Function.update σ v₀ (PolyEq.eval σ rhs))
      ((q.filter fun m => decide (v₀ ∈ m)).map fun m => m.filter fun u => decide (u ≠ v₀)) =
      PolyEq.eval σ ((q.filter fun m => decide (v₀ ∈ m)).map fun m => m.filter fun u => decide (u ≠
        v₀)) :=
    PolyEq.eval_congr fun m hm u hu => by
      obtain ⟨m', _, rfl⟩ := List.mem_map.mp hm
      exact Function.update_of_ne (of_decide_eq_true (List.mem_filter.mp hu).2) _ _
  rw [hq0, hq1]

theorem substAffine_hasDegreeLe {vars : List ℕ} (hnd : vars.Nodup) {v₀ : ℕ} {d : ℕ}
    {rhs q : PolyEq} (hrhs : rhs.HasDegreeLe 1) (hq : q.HasDegreeLe d) :
    (substAffine vars v₀ rhs q).HasDegreeLe d := by
  refine polyDeg_reducePoly_le hnd fun m hm => ?_
  rcases List.mem_append.mp hm with h1 | h2
  · exact hq m (List.mem_filter.mp h1).1
  · obtain ⟨m₁, hm₁, hm'⟩ := List.mem_flatMap.mp h2
    obtain ⟨m₂, hm₂, rfl⟩ := List.mem_map.mp hm'
    obtain ⟨m', hm'', rfl⟩ := List.mem_map.mp hm₂
    have hvm' : v₀ ∈ m' := of_decide_eq_true (List.mem_filter.mp hm'').2
    have hlt : (m'.filter fun u => decide (u ≠ v₀)).length < m'.length := by
      have hle := List.length_filter_le (fun u => decide (u ≠ v₀)) m'
      by_contra hge
      have heq := List.filter_eq_self.mp (List.Sublist.eq_of_length
        (List.filter_sublist (p := fun u => decide (u ≠ v₀)) (l := m')) (by omega))
      have := heq v₀ hvm'; simp at this
    have h1 := hrhs m₁ hm₁
    have h2 := hq m' (List.mem_filter.mp hm'').1
    rw [List.length_append]
    omega

/-! ### Part 3: Polynomial size bound `(n + 1) ^ d` for canonical degree-`≤ d` polynomials -/

/-- A duplicate-free list of sublists of `vars` of length `≤ d` has length at most
`(vars.length + 1) ^ d`. -/
theorem length_le_pow_of_isCanonPoly {vars : List ℕ} (hnd : vars.Nodup) {d : ℕ} {p : PolyEq}
    (hp : IsCanonPoly vars p) (hd : p.HasDegreeLe d) :
    p.length ≤ (vars.length + 1) ^ d := by
  let f : Monomial → Finset (Fin vars.length) := fun m =>
    Finset.univ.filter fun j => vars[j.1]'j.2 ∈ m
  have hf_inj : ∀ m₁ ∈ p, ∀ m₂ ∈ p, f m₁ = f m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    refine eq_of_sublist_of_mem_iff hnd (hp.2 m₁ hm₁) (hp.2 m₂ hm₂) fun v => ?_
    constructor
    · intro hv
      have hv_vars : v ∈ vars := (hp.2 m₁ hm₁).subset hv
      let j : Fin vars.length := ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr hv_vars⟩
      have hj1 : j ∈ f m₁ := by simp [f, j, hv]
      rw [heq] at hj1
      simpa [f, j] using hj1
    · intro hv
      have hv_vars : v ∈ vars := (hp.2 m₂ hm₂).subset hv
      let j : Fin vars.length := ⟨vars.idxOf v, List.idxOf_lt_length_iff.mpr hv_vars⟩
      have hj2 : j ∈ f m₂ := by simp [f, j, hv]
      rw [← heq] at hj2
      simpa [f, j] using hj2
  have hf_card : ∀ m ∈ p, (f m).card ≤ d := by
    intro m hm
    have h1 : (f m).card ≤ m.length := by
      have hsub : (f m).image (fun j : Fin vars.length => vars[j.1]'j.2) ⊆ m.toFinset := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hj).2
      have hinj : Function.Injective (fun j : Fin vars.length => vars[j.1]'j.2) :=
        fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
      calc (f m).card = ((f m).image (fun j : Fin vars.length => vars[j.1]'j.2)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ m.toFinset.card := Finset.card_le_card hsub
        _ ≤ m.length := List.toFinset_card_le m
    exact h1.trans (hd m hm)
  have hcard_le : p.length ≤ (Finset.univ.filter fun S : Finset (Fin vars.length) =>
      S.card ≤ d).card := by
    rw [← List.toFinset_card_of_nodup hp.1]
    have himg : p.toFinset.image f ⊆ Finset.univ.filter fun S : Finset (Fin vars.length) =>
        S.card ≤ d := by
      intro S hS
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_card m (List.mem_toFinset.mp hm)⟩
    have hinj_on : Set.InjOn f p.toFinset :=
      fun m₁ hm₁ m₂ hm₂ h => hf_inj m₁ (List.mem_toFinset.mp hm₁) m₂ (List.mem_toFinset.mp hm₂) h
    calc p.toFinset.card = (p.toFinset.image f).card := (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ (Finset.univ.filter fun S : Finset (Fin vars.length) => S.card ≤ d).card :=
          Finset.card_le_card himg
  exact hcard_le.trans (by simpa using card_filter_card_le_le_pow (ι := Fin vars.length) d)

/-! ### Part 3: Polytime certificates and specification of `elimAffineLoop` and `backSubst` -/

private theorem computableInPolyTime_affCandMons :
    ComputableInPolyTime (fun q : (List ℕ × ℕ) × PolyEq => affCandMons q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) encNat) encPolyEq) encPolyEq := by
  unfold affCandMons
  let encVN := encPair (encList encNat) encNat
  let encIn := encPair encVN encPolyEq
  let encM := encList encNat
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := .of_finite _
  have hvars : ComputableInPolyTime (fun q : (List ℕ × ℕ) × PolyEq => q.1.1)
      encIn (encList encNat) := (fst (encList encNat) encNat).comp (fst encVN encPolyEq)
  have hv0 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × PolyEq => q.1.2) encIn encNat :=
    (snd (encList encNat) encNat).comp (fst encVN encPolyEq)
  have hp : ComputableInPolyTime (fun q : (List ℕ × ℕ) × PolyEq => q.2) encIn encPolyEq :=
    snd encVN encPolyEq
  have hmem_v : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × PolyEq) × Monomial => decide (q.1.1.2 ∈ q.2))
      (encPair encIn encM) encBool := by
    have hpred := decide_eq' (hv0.comp ((fst encIn encM).comp (fst (encPair encIn encM) encNat)))
      (snd (encPair encIn encM) encNat)
    have h := anyWithInput (test := fun q u => decide (q.1.1.2 = u)) (snd encIn encM) hpred
    exact h.of_enc_eq fun q => congrArg encBool (Bool.eq_iff_iff.mpr <| by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hu, h⟩ => h ▸ hu⟩)
  have hp0 : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PolyEq => q.2.filter fun m => decide (q.1.2 ∉ m))
      encIn encPolyEq :=
    filterWithInput (test := fun q m => decide (q.1.2 ∉ m)) hp
      ((hnot.comp hmem_v).of_enc_eq fun q => by simp)
  have hp1_filt : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PolyEq => q.2.filter fun m => decide (q.1.2 ∈ m))
      encIn encPolyEq :=
    filterWithInput (test := fun q m => decide (q.1.2 ∈ m)) hp hmem_v
  have hp1 : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PolyEq =>
        (q.2.filter fun m => decide (q.1.2 ∈ m)).map fun m => m.filter fun u => decide (u ≠ q.1.2))
      encIn encPolyEq := by
    refine mapWithInput (f := fun q m => m.filter fun u => decide (u ≠ q.1.2)) hp1_filt
      (filterWithInput (test := fun q u => decide (u ≠ q.1.1.2)) (snd encIn encM) ?_)
    exact (hnot.comp (decide_eq' (snd (encPair encIn encM) encNat)
      (hv0.comp ((fst encIn encM).comp (fst (encPair encIn encM) encNat))))).of_enc_eq
      fun q => by simp
  have hothers : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PolyEq => q.1.1.filter fun u => decide (u ≠ q.1.2))
      encIn (encList encNat) := by
    refine filterWithInput (test := fun q u => decide (u ≠ q.1.2)) hvars ?_
    exact (hnot.comp (decide_eq' (snd encIn encNat) (hv0.comp (fst encIn encNat)))).of_enc_eq
      fun q => by simp
  have hflat : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PolyEq =>
        (q.1.1.filter fun u => decide (u ≠ q.1.2)).flatMap fun u =>
          ((q.2.filter fun m => decide (q.1.2 ∈ m)).map fun m =>
            m.filter fun w => decide (w ≠ q.1.2)).map fun m => canonMon q.1.1 (u :: m))
      encIn encPolyEq := by
    let encInU := encPair encIn encNat
    refine flatMapWithInput
      (f := fun q u => ((q.2.filter fun m => decide (q.1.2 ∈ m)).map fun m =>
        m.filter fun w => decide (w ≠ q.1.2)).map fun m => canonMon q.1.1 (u :: m))
      hothers (mapWithInput (f := fun q m => canonMon q.1.1.1 (q.2 :: m))
        (hp1.comp (fst encIn encNat)) ?_)
    have hvs := hvars.comp ((fst encIn encNat).comp (fst encInU encM))
    have hu := (snd encIn encNat).comp (fst encInU encM)
    have hm := snd encInU encM
    exact (computableInPolyTime_canonMon.comp (hvs.prod (cons' hu hm))).of_enc_eq fun _ => rfl
  have hraw := listAppend' (listAppend' hp0 hp1) hflat
  exact eraseDupsByWithInput hraw
    (decide_eq' ((snd encIn encM).comp (fst (encPair encIn encM) encM))
      (snd (encPair encIn encM) encM))

private theorem computableInPolyTime_buildAffSystem :
    ComputableInPolyTime (fun q : (List ℕ × ℕ) × PolyEq => buildAffSystem q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) encNat) encPolyEq) Dense.encInput := by
  unfold buildAffSystem
  let encVN := encPair (encList encNat) encNat
  let encIn := encPair encVN encPolyEq
  let encM := encList encNat
  let encR := encPair encIn encM
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := .of_finite _
  have hvars : ComputableInPolyTime (fun q : (List ℕ × ℕ) × PolyEq => q.1.1)
      encIn (encList encNat) := (fst (encList encNat) encNat).comp (fst encVN encPolyEq)
  have hv0 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × PolyEq => q.1.2) encIn encNat :=
    (snd (encList encNat) encNat).comp (fst encVN encPolyEq)
  have hp : ComputableInPolyTime (fun q : (List ℕ × ℕ) × PolyEq => q.2) encIn encPolyEq :=
    snd encVN encPolyEq
  have hmem_v : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × PolyEq) × Monomial => decide (q.1.1.2 ∈ q.2))
      encR encBool := by
    have hpred := decide_eq' (hv0.comp ((fst encIn encM).comp (fst encR encNat)))
      (snd encR encNat)
    have h := anyWithInput (test := fun q u => decide (q.1.1.2 = u)) (snd encIn encM) hpred
    exact h.of_enc_eq fun q => congrArg encBool (Bool.eq_iff_iff.mpr <| by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hu, h⟩ => h ▸ hu⟩)
  have hp0 : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PolyEq => q.2.filter fun m => decide (q.1.2 ∉ m))
      encIn encPolyEq :=
    filterWithInput (test := fun q m => decide (q.1.2 ∉ m)) hp
      ((hnot.comp hmem_v).of_enc_eq fun q => by simp)
  have hp1 : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PolyEq =>
        (q.2.filter fun m => decide (q.1.2 ∈ m)).map fun m => m.filter fun u => decide (u ≠ q.1.2))
      encIn encPolyEq := by
    refine mapWithInput (f := fun q m => m.filter fun u => decide (u ≠ q.1.2))
      (filterWithInput (test := fun q m => decide (q.1.2 ∈ m)) hp hmem_v)
      (filterWithInput (test := fun q u => decide (u ≠ q.1.1.2)) (snd encIn encM) ?_)
    exact (hnot.comp (decide_eq' (snd encR encNat)
      (hv0.comp ((fst encIn encM).comp (fst encR encNat))))).of_enc_eq fun q => by simp
  have hothers : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PolyEq => q.1.1.filter fun u => decide (u ≠ q.1.2))
      encIn (encList encNat) := by
    refine filterWithInput (test := fun q u => decide (u ≠ q.1.2)) hvars ?_
    exact (hnot.comp (decide_eq' (snd encIn encNat) (hv0.comp (fst encIn encNat)))).of_enc_eq
      fun q => by simp
  have hwidth := unary_add' (const 1) ((length_list encNat).comp hothers)
  have hrows : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × PolyEq => (buildAffSystem q.1.1 q.1.2 q.2).rows)
      encIn Dense.encSystem := by
    refine mapWithInput
      (f := fun q m =>
        let p₀ := q.2.filter fun m => decide (q.1.2 ∉ m)
        let p₁ := (q.2.filter fun m => decide (q.1.2 ∈ m)).map
          fun m => m.filter fun u => decide (u ≠ q.1.2)
        let others := q.1.1.filter fun u => decide (u ≠ q.1.2)
        (⟨oddCount p₁ m :: others.map fun u =>
          oddCount (p₁.map fun m' => canonMon q.1.1 (u :: m')) m, oddCount p₀ m⟩ : Dense.Row))
      computableInPolyTime_affCandMons ?_
    have hhead : ComputableInPolyTime
        (fun r : ((List ℕ × ℕ) × PolyEq) × Monomial =>
          oddCount ((r.1.2.filter fun m => decide (r.1.1.2 ∈ m)).map fun m =>
            m.filter fun w => decide (w ≠ r.1.1.2)) r.2) encR encBool :=
      (computableInPolyTime_oddCount.comp ((hp1.comp (fst encIn encM)).prod (snd encIn encM))
        ).of_enc_eq fun _ => rfl
    have hhead1 : ComputableInPolyTime
        (fun r : ((List ℕ × ℕ) × PolyEq) × Monomial =>
          [oddCount ((r.1.2.filter fun m => decide (r.1.1.2 ∈ m)).map fun m =>
            m.filter fun w => decide (w ≠ r.1.1.2)) r.2]) encR encBits :=
      hhead.of_enc_eq fun _ => rfl
    have htail : ComputableInPolyTime
        (fun r : ((List ℕ × ℕ) × PolyEq) × Monomial =>
          (r.1.1.1.filter fun u => decide (u ≠ r.1.1.2)).map fun u =>
            oddCount (((r.1.2.filter fun m => decide (r.1.1.2 ∈ m)).map fun m =>
              m.filter fun w => decide (w ≠ r.1.1.2)).map fun m' => canonMon r.1.1.1 (u :: m')) r.2)
        encR encBits := by
      let encRU := encPair encR encNat
      refine mapToBitsWithInput
        (f := fun r u =>
          oddCount (((r.1.2.filter fun m => decide (r.1.1.2 ∈ m)).map fun m =>
            m.filter fun w => decide (w ≠ r.1.1.2)).map fun m' => canonMon r.1.1.1 (u :: m')) r.2)
        (hothers.comp (fst encIn encM)) ?_
      have hmap_u : ComputableInPolyTime
          (fun t : (((List ℕ × ℕ) × PolyEq) × Monomial) × ℕ =>
            (((t.1.1.2.filter fun m => decide (t.1.1.1.2 ∈ m)).map fun m =>
              m.filter fun w => decide (w ≠ t.1.1.1.2)).map fun m' =>
                canonMon t.1.1.1.1 (t.2 :: m'))) encRU encPolyEq :=
        mapWithInput (f := fun t m' => canonMon t.1.1.1.1 (t.2 :: m'))
          (hp1.comp ((fst encIn encM).comp (fst encR encNat)))
          ((computableInPolyTime_canonMon.comp
            ((hvars.comp ((fst encIn encM).comp ((fst encR encNat).comp (fst encRU encM)))).prod
              (cons' ((snd encR encNat).comp (fst encRU encM)) (snd encRU encM)))).of_enc_eq
            fun _ => rfl)
      exact (computableInPolyTime_oddCount.comp
        (hmap_u.prod ((snd encIn encM).comp (fst encR encNat)))).of_enc_eq fun _ => rfl
    have hcoeffs : ComputableInPolyTime
        (fun r : ((List ℕ × ℕ) × PolyEq) × Monomial =>
          oddCount ((r.1.2.filter fun m => decide (r.1.1.2 ∈ m)).map fun m =>
            m.filter fun w => decide (w ≠ r.1.1.2)) r.2 ::
          (r.1.1.1.filter fun u => decide (u ≠ r.1.1.2)).map fun u =>
            oddCount (((r.1.2.filter fun m => decide (r.1.1.2 ∈ m)).map fun m =>
              m.filter fun w => decide (w ≠ r.1.1.2)).map fun m' =>
                canonMon r.1.1.1 (u :: m')) r.2) encR encBits :=
      (bitsAppend hhead1 htail).of_enc_eq fun _ => rfl
    have hrhs : ComputableInPolyTime
        (fun r : ((List ℕ × ℕ) × PolyEq) × Monomial =>
          oddCount (r.1.2.filter fun m => decide (r.1.1.2 ∉ m)) r.2) encR encBool :=
      (computableInPolyTime_oddCount.comp ((hp0.comp (fst encIn encM)).prod (snd encIn encM))
        ).of_enc_eq fun _ => rfl
    exact Dense.encRow_mk_polyTime hcoeffs hrhs
  exact Dense.encInput_mk_polyTime hwidth hrows

private theorem computableInPolyTime_solToSubstRhs :
    ComputableInPolyTime (fun p : List ℕ × List Bool => solToSubstRhs p.1 p.2)
      (encPair (encList encNat) encBits) encPolyEq := by
  unfold solToSubstRhs
  let encP := encPair (encList encNat) encBits
  have hc0 : ComputableInPolyTime (fun p : List ℕ × List Bool => p.2.headD false) encP encBool :=
    (headD false).comp (snd (encList encNat) encBits)
  have htail_list :
      ComputableInPolyTime (fun p : List ℕ × List Bool => p.2.tail) encP (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp
      ((tail (encA := encBool)).comp (snd (encList encNat) encBits))
  have hzip : ComputableInPolyTime (fun p : List ℕ × List Bool => p.1.zip p.2.tail) encP
      (encList (encPair encNat encBool)) :=
    (zip encNat encBool).comp ((fst (encList encNat) encBits).prod htail_list)
  have hfilt := filterWithInput (test := fun _ p => p.2) hzip
    (((snd encNat encBool).comp (snd encP (encPair encNat encBool))).of_enc_eq fun _ => rfl)
  have hlin := mapWithInput (f := fun _ p => [p.1]) hfilt
    ((cons' ((fst encNat encBool).comp (snd encP (encPair encNat encBool))) (const [])).of_enc_eq
      fun _ => rfl)
  exact ite hc0 hlin (cons' (const []) hlin)

private theorem computableInPolyTime_findImpliedForPoly :
    ComputableInPolyTime (fun q : List ℕ × PolyEq => findImpliedForPoly q.1 q.2)
      (encPair (encList encNat) encPolyEq) (encOption (encPair encNat encPolyEq)) := by
  unfold findImpliedForPoly
  let encVP := encPair (encList encNat) encPolyEq
  let encVPV := encPair encVP encNat
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := .of_finite _
  have hsys_find : ComputableInPolyTime
      (fun q : (List ℕ × PolyEq) × ℕ => buildAffSystem q.1.1 q.2 q.1.2)
      encVPV Dense.encInput :=
    (computableInPolyTime_buildAffSystem.comp
      ((((fst (encList encNat) encPolyEq).comp (fst encVP encNat)).prod (snd encVP encNat)).prod
        ((snd (encList encNat) encPolyEq).comp (fst encVP encNat)))).of_enc_eq fun _ => rfl
  have hfind : ComputableInPolyTime
      (fun q : List ℕ × PolyEq =>
        q.1.find? fun v₀ => Dense.decide (buildAffSystem q.1 v₀ q.2))
      encVP (encOption encNat) :=
    findWithInput (fst (encList encNat) encPolyEq)
      ((Dense.computableInPolyTime_decide.comp hsys_find).of_enc_eq fun _ => rfl)
  refine optionMapWithInput hfind ?_
  have hvars : ComputableInPolyTime (fun q : (List ℕ × PolyEq) × ℕ => q.1.1)
      encVPV (encList encNat) := (fst (encList encNat) encPolyEq).comp (fst encVP encNat)
  have hp : ComputableInPolyTime (fun q : (List ℕ × PolyEq) × ℕ => q.1.2) encVPV encPolyEq :=
    (snd (encList encNat) encPolyEq).comp (fst encVP encNat)
  have hv0 : ComputableInPolyTime (fun q : (List ℕ × PolyEq) × ℕ => q.2) encVPV encNat :=
    snd encVP encNat
  have hothers : ComputableInPolyTime
      (fun q : (List ℕ × PolyEq) × ℕ => q.1.1.filter fun u => decide (u ≠ q.2))
      encVPV (encList encNat) :=
    filterWithInput (test := fun q u => decide (u ≠ q.2)) hvars
      ((hnot.comp (decide_eq' (snd encVPV encNat) (hv0.comp (fst encVPV encNat)))).of_enc_eq
        fun _ => by simp)
  have hsol := (computableInPolyTime_denseSolveWitness.comp hsys_find).of_enc_eq fun _ => rfl
  exact hv0.prod ((computableInPolyTime_solToSubstRhs.comp (hothers.prod hsol)).of_enc_eq
    fun _ => rfl)

private theorem computableInPolyTime_findImpliedAffine :
    ComputableInPolyTime (fun q : List ℕ × PolySystem => findImpliedAffine q.1 q.2)
      (encPair (encList encNat) encPolySystem) (encOption (encPair encNat encPolyEq)) := by
  unfold findImpliedAffine
  let encVF := encPair (encList encNat) encPolySystem
  have hforP : ComputableInPolyTime
      (fun q : (List ℕ × PolySystem) × PolyEq => findImpliedForPoly q.1.1 q.2)
      (encPair encVF encPolyEq) (encOption (encPair encNat encPolyEq)) :=
    (computableInPolyTime_findImpliedForPoly.comp
      (((fst (encList encNat) encPolySystem).comp (fst encVF encPolyEq)).prod
        (snd encVF encPolyEq))).of_enc_eq fun _ => rfl
  have hfind : ComputableInPolyTime
      (fun q : List ℕ × PolySystem =>
        q.2.find? fun p => (findImpliedForPoly q.1 p).isSome)
      encVF (encOption encPolyEq) :=
    findWithInput (snd (encList encNat) encPolySystem) (optionIsSome hforP)
  exact (optionElimWithInput hfind (const none) hforP).of_enc_eq fun q => by
    cases q.2.find? fun p => (findImpliedForPoly q.1 p).isSome <;> rfl

private theorem computableInPolyTime_substAffine :
    ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × PolyEq) × PolyEq => substAffine q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList encNat) encNat) encPolyEq) encPolyEq) encPolyEq := by
  unfold substAffine
  let encVN := encPair (encList encNat) encNat
  let encVNR := encPair encVN encPolyEq
  let encIn := encPair encVNR encPolyEq
  let encM := encList encNat
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := .of_finite _
  have hvars : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × PolyEq) × PolyEq => q.1.1.1)
      encIn (encList encNat) :=
    (fst (encList encNat) encNat).comp ((fst encVN encPolyEq).comp (fst encVNR encPolyEq))
  have hv0 : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × PolyEq) × PolyEq => q.1.1.2)
      encIn encNat :=
    (snd (encList encNat) encNat).comp ((fst encVN encPolyEq).comp (fst encVNR encPolyEq))
  have hrhs : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × PolyEq) × PolyEq => q.1.2)
      encIn encPolyEq := (snd encVN encPolyEq).comp (fst encVNR encPolyEq)
  have hq : ComputableInPolyTime (fun q : ((List ℕ × ℕ) × PolyEq) × PolyEq => q.2)
      encIn encPolyEq := snd encVNR encPolyEq
  have hmem_v : ComputableInPolyTime
      (fun t : (((List ℕ × ℕ) × PolyEq) × PolyEq) × Monomial => decide (t.1.1.1.2 ∈ t.2))
      (encPair encIn encM) encBool := by
    have hpred := decide_eq' (hv0.comp ((fst encIn encM).comp (fst (encPair encIn encM) encNat)))
      (snd (encPair encIn encM) encNat)
    have h := anyWithInput (test := fun t u => decide (t.1.1.1.2 = u)) (snd encIn encM) hpred
    exact h.of_enc_eq fun t => congrArg encBool (Bool.eq_iff_iff.mpr <| by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hu, h⟩ => h ▸ hu⟩)
  have hq0 : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × PolyEq) × PolyEq => q.2.filter fun m => decide (q.1.1.2 ∉ m))
      encIn encPolyEq :=
    filterWithInput (test := fun q m => decide (q.1.1.2 ∉ m)) hq
      ((hnot.comp hmem_v).of_enc_eq fun _ => by simp)
  have hq1 : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × PolyEq) × PolyEq =>
        (q.2.filter fun m => decide (q.1.1.2 ∈ m)).map fun m =>
          m.filter fun u => decide (u ≠ q.1.1.2)) encIn encPolyEq := by
    refine mapWithInput (f := fun q m => m.filter fun u => decide (u ≠ q.1.1.2))
      (filterWithInput (test := fun q m => decide (q.1.1.2 ∈ m)) hq hmem_v)
      (filterWithInput (test := fun t u => decide (u ≠ t.1.1.1.2)) (snd encIn encM) ?_)
    exact (hnot.comp (decide_eq' (snd (encPair encIn encM) encNat)
      (hv0.comp ((fst encIn encM).comp (fst (encPair encIn encM) encNat))))).of_enc_eq
      fun _ => by simp
  have hmul := (computableInPolyTime_polyMul.comp (hrhs.prod hq1)).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_reducePoly.comp (hvars.prod (listAppend' hq0 hmul))).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_elimStep :
    ComputableInPolyTime elimStep encElimState encElimState := by
  unfold elimStep
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := .of_finite _
  have hrem := encElimState_remVars_polyTime (id' (encIn := encElimState))
  have hcurr := encElimState_curr_polyTime (id' (encIn := encElimState))
  have hsub := encElimState_substs_polyTime (id' (encIn := encElimState))
  have hopt := (computableInPolyTime_findImpliedAffine.comp (hrem.prod hcurr)).of_enc_eq
    fun _ => rfl
  let encPr := encPair encNat encPolyEq
  let encSPr := encPair encElimState encPr
  have hs := fst encElimState encPr
  have hv0 : ComputableInPolyTime (fun q : ElimState × (ℕ × PolyEq) => q.2.1) encSPr encNat :=
    (fst encNat encPolyEq).comp (snd encElimState encPr)
  have hrhs : ComputableInPolyTime (fun q : ElimState × (ℕ × PolyEq) => q.2.2) encSPr encPolyEq :=
    (snd encNat encPolyEq).comp (snd encElimState encPr)
  have hnextVars : ComputableInPolyTime
      (fun q : ElimState × (ℕ × PolyEq) => q.1.remVars.filter fun u => decide (u ≠ q.2.1))
      encSPr (encList encNat) :=
    filterWithInput (test := fun q u => decide (u ≠ q.2.1)) (hrem.comp hs)
      ((hnot.comp (decide_eq' (snd encSPr encNat) (hv0.comp (fst encSPr encNat)))).of_enc_eq
        fun _ => by simp)
  have hsub_step : ComputableInPolyTime
      (fun q : (ElimState × (ℕ × PolyEq)) × PolyEq =>
        substAffine (q.1.1.remVars.filter fun u => decide (u ≠ q.1.2.1)) q.1.2.1 q.1.2.2 q.2)
      (encPair encSPr encPolyEq) encPolyEq :=
    (computableInPolyTime_substAffine.comp
      ((((hnextVars.comp (fst encSPr encPolyEq)).prod (hv0.comp (fst encSPr encPolyEq))).prod
        (hrhs.comp (fst encSPr encPolyEq))).prod (snd encSPr encPolyEq))).of_enc_eq fun _ => rfl
  have hnextCurr := mapWithInput
    (f := fun q p => substAffine (q.1.remVars.filter fun u => decide (u ≠ q.2.1)) q.2.1 q.2.2 p)
    (hcurr.comp hs) hsub_step
  have hnextSub := cons' (snd encElimState encPr) (hsub.comp hs)
  have hopt' : ComputableInPolyTime (fun s : ElimState => findImpliedAffine s.remVars s.curr)
      encElimState (encOption (encPair encNat encPolyEq)) :=
    hopt.of_enc_eq fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun p : ElimState × (ℕ × PolyEq) =>
        let nextVars := p.1.remVars.filter fun u => decide (u ≠ p.2.1)
        (⟨nextVars, p.1.curr.map (substAffine nextVars p.2.1 p.2.2), p.2 :: p.1.substs⟩ :
          ElimState))
      (encPair encElimState (encPair encNat encPolyEq)) encElimState :=
    (encElimState_mk_polyTime hnextVars hnextCurr hnextSub).of_enc_eq fun _ => rfl
  exact (optionElimWithInput hopt' (id' (encIn := encElimState)) hbody).of_enc_eq fun s => by
    cases findImpliedAffine s.remVars s.curr <;> rfl

/-- Helper: upper bound on encoded length of a list whose elements all have encoded length `≤ M`. -/
private theorem length_encList_le_of_forall {α : Type} (enc : α ↪ List Bool) {l : List α} {M : ℕ}
    (hM : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 2) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have h1 := hM a List.mem_cons_self
    have h2 := ih fun b hb => hM b (List.mem_cons_of_mem a hb)
    have hmul : (as.length + 1) * (2 * M + 2) = as.length * (2 * M + 2) + (2 * M + 2) :=
      Nat.succ_mul _ _
    omega

/-- Invariant preserved across `elimStep` iterations on a degree-`≤ d` system `F`. -/
@[expose] def ElimInv (d : ℕ) (F : PolySystem) (k : ℕ) (s : ElimState) : Prop :=
  s.remVars.Sublist (sysVars F) ∧
  s.remVars.length + s.substs.length = (sysVars F).length ∧
  s.curr.length = F.length ∧
  (∀ p ∈ s.curr, IsCanonPoly s.remVars p ∧ p.HasDegreeLe d) ∧
  (∀ pair ∈ s.substs, pair.1 ∈ sysVars F ∧ pair.2.HasDegreeLe 1 ∧
    pair.2.length ≤ (sysVars F).length + 1 ∧ (∀ m ∈ pair.2, ∀ u ∈ m, u ∈ sysVars F)) ∧
  (k = 0 ∨ s.substs.length ≥ k ∨ findImpliedAffine s.remVars s.curr = none) ∧
  (∀ σ : ℕ → Bool, (∀ p ∈ F, PolyEq.eval σ p = true) →
    ∀ p ∈ s.curr, PolyEq.eval σ p = true) ∧
  (∀ tv : List ℕ, ∀ i (hi : i < F.length) (hi' : i < s.curr.length),
    PolyEq.eval (fun v => decide (v ∈ backSubst s.substs tv)) (F[i]'hi) =
      PolyEq.eval (fun v => decide (v ∈ tv)) (s.curr[i]'hi'))

private theorem elimStep_preserves_inv {d : ℕ} {F : PolySystem}
    {k : ℕ} {s : ElimState} (hinv : ElimInv d F k s) :
    ElimInv d F (k + 1) (elimStep s) := by
  obtain ⟨hsub, hlen_sum, hcurr_len, hcurr, hsubsts, hprog, hsat_pres, hback⟩ := hinv
  have hnd_all : (sysVars F).Nodup := nodup_sysVars F
  have hnd_rem : s.remVars.Nodup := hnd_all.sublist hsub
  unfold elimStep
  cases hfind_orig : findImpliedAffine s.remVars s.curr with
  | none =>
    exact ⟨hsub, hlen_sum, hcurr_len, hcurr, hsubsts, Or.inr (Or.inr hfind_orig), hsat_pres, hback⟩
  | some pair =>
    rcases pair with ⟨v₀, rhs⟩
    have hfind := hfind_orig
    unfold findImpliedAffine at hfind
    cases hf1 : s.curr.find? (fun p => (findImpliedForPoly s.remVars p).isSome) with
    | none => simp [hf1] at hfind
    | some p₀ =>
      simp only [hf1, Option.bind_some] at hfind
      have hp₀_mem : p₀ ∈ s.curr := List.mem_of_find?_eq_some hf1
      obtain ⟨hv₀_rem, hrhs_deg, hrhs_len, hrhs_vars, hp₀_imp⟩ :=
        findImpliedForPoly_sound hnd_rem (hcurr p₀ hp₀_mem).1 hfind
      let nextVars := s.remVars.filter fun u => decide (u ≠ v₀)
      have hnext_sub : nextVars.Sublist s.remVars := List.filter_sublist
      have hnext_nd : nextVars.Nodup := hnd_rem.sublist hnext_sub
      have hnext_len : nextVars.length + 1 = s.remVars.length := by
        have haux : ∀ (l : List ℕ), l.Nodup → v₀ ∈ l →
            (l.filter fun u => decide (u ≠ v₀)).length + 1 = l.length := by
          intro l
          induction l with
          | nil => simp
          | cons a as ih =>
            intro hnd_l hmem
            rw [List.nodup_cons] at hnd_l
            by_cases ha : a = v₀
            · subst ha
              have hfilt : as.filter (fun u => decide (u ≠ a)) = as :=
                List.filter_eq_self.mpr fun u hu => decide_eq_true fun h => hnd_l.1 (h ▸ hu)
              rw [List.filter_cons_of_neg (by simp), hfilt, List.length_cons]
            · have hmem' : v₀ ∈ as := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha)
              simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte, List.length_cons]
              have := ih hnd_l.2 hmem'
              omega
        exact haux s.remVars hnd_rem hv₀_rem
      refine ⟨hnext_sub.trans hsub, ?_, by simp [hcurr_len], ?_, ?_, ?_, ?_, ?_⟩
      · change nextVars.length + (s.substs.length + 1) = (sysVars F).length; omega
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact ⟨isCanonPoly_reducePoly nextVars _,
          substAffine_hasDegreeLe hnext_nd hrhs_deg (hcurr p hp).2⟩
      · intro pr hpr
        rcases List.mem_cons.mp hpr with rfl | hpr'
        · exact ⟨hsub.subset hv₀_rem, hrhs_deg,
            hrhs_len.trans (Nat.add_le_add_right hsub.length_le 1),
            fun m hm u hu => hsub.subset (hrhs_vars m hm u hu).1⟩
        · exact hsubsts pr hpr'
      · simp only [List.length_cons]
        rcases hprog with rfl | hge | hnone
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
        · rw [hnone] at hfind_orig; simp at hfind_orig
      · intro σ hF q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have hσ_p0 : PolyEq.eval σ p₀ = true := hsat_pres σ hF p₀ hp₀_mem
        have hσ_v0 : σ v₀ = PolyEq.eval σ rhs := hp₀_imp σ hσ_p0
        have hupd : Function.update σ v₀ (PolyEq.eval σ rhs) = σ := by
          funext u; by_cases hu : u = v₀ <;> simp [hu, hσ_v0]
        rw [PolyEq.eval_substAffine
          (fun m hm u hu => List.mem_filter.mpr
            ⟨(hrhs_vars m hm u hu).1, decide_eq_true (hrhs_vars m hm u hu).2⟩)
          (fun m hm u hu => by
            by_cases huv : u = v₀
            · exact Or.inl huv
            · exact Or.inr (List.mem_filter.mpr
                ⟨((hcurr p hp).1.2 m hm).subset hu, decide_eq_true huv⟩)),
          hupd]
        exact hsat_pres σ hF p hp
      · intro tv i hi hi'
        simp only [List.getElem_map]
        let b := PolyEq.eval (fun v => decide (v ∈ tv)) rhs
        let tv' := if b then v₀ :: tv else tv.filter fun u => decide (u ≠ v₀)
        have htv_eq_gen : ∀ bv : Bool,
            (fun v => decide (v ∈ if bv = true then v₀ :: tv else tv.filter fun u =>
              decide (u ≠ v₀))) = Function.update (fun v => decide (v ∈ tv)) v₀ bv := by
          intro bv; funext u
          cases bv <;> by_cases hu : u = v₀ <;> simp [hu]
        have htv_eq : (fun v => decide (v ∈ tv')) =
            Function.update (fun v => decide (v ∈ tv)) v₀ b := htv_eq_gen b
        have hback_cons : backSubst ((v₀, rhs) :: s.substs) tv = backSubst s.substs tv' := rfl
        have hi'' : i < s.curr.length := by simp only [List.length_map] at hi'; exact hi'
        rw [hback_cons, hback tv' i hi hi'', htv_eq]
        have hp_mem : s.curr[i]'hi'' ∈ s.curr := List.getElem_mem hi''
        exact (PolyEq.eval_substAffine
          (fun m hm u hu => List.mem_filter.mpr
            ⟨(hrhs_vars m hm u hu).1, decide_eq_true (hrhs_vars m hm u hu).2⟩)
          (fun m hm u hu => by
            by_cases huv : u = v₀
            · exact Or.inl huv
            · exact Or.inr (List.mem_filter.mpr
                ⟨((hcurr _ hp_mem).1.2 m hm).subset hu, decide_eq_true huv⟩))
          (fun v => decide (v ∈ tv))).symm

/-- `ElimInv` holds at every step `k` of iterating `elimStep` from the canonicalized system `F`. -/
theorem elimStep_iterate_inv {d : ℕ} {F : PolySystem} (hdeg : F.HasDegreeLe d) (k : ℕ) :
    ElimInv d F k (elimStep^[k] ⟨sysVars F, F.map (reducePoly (sysVars F)), []⟩) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    refine ⟨List.Sublist.refl _, by simp, by simp, ?_, by simp, Or.inl rfl, ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨isCanonPoly_reducePoly _ _, polyDeg_reducePoly_le (nodup_sysVars F) (hdeg p hp)⟩
    · intro σ hF q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      rw [PolyEq.eval_reducePoly (fun m hm v hv => mem_sysVars_of_mem hp hm hv)]
      exact hF p hp
    · intro tv i hi _
      simp only [backSubst, List.foldl_nil, List.getElem_map]
      exact (PolyEq.eval_reducePoly (fun m hm v hv =>
        mem_sysVars_of_mem (List.getElem_mem hi) hm hv) _).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact elimStep_preserves_inv ih

/-- **Section 4.1 elimination specification**: for any degree-`≤ d` system `F`, `elimAffineLoop F`
produces a canonical degree-`≤ d` residual system over a duplicate-free sublist of `sysVars F`,
has no remaining implied affine conditions, preserves satisfiability, and matches `backSubst`
equation-by-equation. -/
theorem elimAffineLoop_spec {d : ℕ} {F : PolySystem} (hdeg : F.HasDegreeLe d) :
    let s := elimAffineLoop F
    s.remVars.Nodup ∧
    s.curr.length = F.length ∧
    (∀ p ∈ s.curr, IsCanonPoly s.remVars p ∧ p.HasDegreeLe d) ∧
    (findImpliedAffine s.remVars s.curr = none) ∧
    (∀ σ : ℕ → Bool, (∀ p ∈ F, PolyEq.eval σ p = true) →
      ∀ p ∈ s.curr, PolyEq.eval σ p = true) ∧
    (∀ tv : List ℕ, ∀ i (hi : i < F.length) (hi' : i < s.curr.length),
      PolyEq.eval (fun v => decide (v ∈ backSubst s.substs tv)) (F[i]'hi) =
        PolyEq.eval (fun v => decide (v ∈ tv)) (s.curr[i]'hi')) := by
  have hinv := elimStep_iterate_inv hdeg (sysVars F).length
  change ElimInv d F (sysVars F).length (elimAffineLoop F) at hinv
  obtain ⟨hsub, hlen_sum, hcurr_len, hcurr, _, hprog, hsat_pres, hback⟩ := hinv
  have hnone : findImpliedAffine (elimAffineLoop F).remVars (elimAffineLoop F).curr = none := by
    rcases hprog with h0 | hge | hnone
    · have hrem0 : (elimAffineLoop F).remVars = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      rw [hrem0]
      simp [findImpliedAffine, findImpliedForPoly]
    · have hrem0 : (elimAffineLoop F).remVars = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      rw [hrem0]
      simp [findImpliedAffine, findImpliedForPoly]
    · exact hnone
  exact ⟨(nodup_sysVars F).sublist hsub, hcurr_len, hcurr, hnone, hsat_pres, hback⟩

/-- `hasDegreeLeBool d F = true` iff `F.HasDegreeLe d`. -/
theorem hasDegreeLeBool_eq_true_iff (d : ℕ) (F : PolySystem) :
    hasDegreeLeBool d F = true ↔ F.HasDegreeLe d := by
  simp [hasDegreeLeBool, PolySystem.hasDegreeLe_iff, PolyEq.hasDegreeLe_iff, List.all_eq_true]

/-- On degree-`≤ d` systems, `elimAffineLoopD d F` coincides with `elimAffineLoop F`. -/
theorem elimAffineLoopD_eq_of_hasDegreeLe {d : ℕ} {F : PolySystem} (hdeg : F.HasDegreeLe d) :
    elimAffineLoopD d F = elimAffineLoop F := by
  have hok : hasDegreeLeBool d F = true := (hasDegreeLeBool_eq_true_iff d F).mpr hdeg
  simp [elimAffineLoopD, elimAffineLoop, hok]

private theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

/-- The encoded length of any element of a framed list is at most the encoded length of the list. -/
theorem length_elem_le_encList {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih hxs; omega

private theorem length_flatten_le_encList_encList {α : Type} (enc : α ↪ List Bool)
    (l : List (List α)) : l.flatten.length ≤ (encList (encList enc) l).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatten_cons, List.length_append, encList_cons, length_frame]
    have h1 := length_le_encList enc a
    omega

private theorem length_eraseDupsBy_le {α : Type} (r : α → α → Bool) (l : List α) :
    (l.eraseDupsBy r).length ≤ l.length := by
  suffices ∀ n (l : List α), l.length ≤ n → (l.eraseDupsBy r).length ≤ l.length from
    this l.length l le_rfl
  intro n; induction n with
  | zero => intro l hl; cases l <;> simp at hl ⊢
  | succ k ih =>
    intro l hl; cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDupsBy_cons, List.length_cons, List.length_cons]
      have hlen := List.length_filter_le (fun b => decide (r b a = false)) as
      have := ih (as.filter fun b => decide (r b a = false))
        (by simp only [List.length_cons] at hl; omega)
      omega

private theorem length_sysVars_le (F : PolySystem) :
    (sysVars F).length ≤ (encPolySystem F).length := by
  have h1 : (sysVars F).length ≤ F.flatten.flatten.length := length_eraseDupsBy_le _ _
  have h2 : ∀ (G : PolySystem), G.flatten.flatten.length ≤
      (encList (encList (encList encNat)) G).length := by
    intro G
    induction G with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatten_cons, List.flatten_append, List.length_append,
        encList_cons, length_frame]
      have hp := length_flatten_le_encList_encList encNat p
      omega
  exact h1.trans (h2 F)

private theorem length_encNat_le_of_mem_sysVars {F : PolySystem} {u : ℕ} (hu : u ∈ sysVars F) :
    (encNat u).length ≤ (encPolySystem F).length := by
  rw [mem_sysVars_iff] at hu
  obtain ⟨m, hm, hum⟩ := List.mem_flatten.mp hu
  obtain ⟨p, hp, hmp⟩ := List.mem_flatten.mp hm
  have h1 := length_elem_le_encList encNat hum
  have h2 := length_elem_le_encList (encList encNat) hmp
  have h3 := length_elem_le_encList encPolyEq hp
  exact h1.trans (h2.trans h3)

/-- For every fixed degree `d`, `elimAffineLoopD d` runs in polynomial time on all polynomial
systems. -/
theorem computableInPolyTime_elimAffineLoopD (d : ℕ) :
    ComputableInPolyTime (elimAffineLoopD d) encPolySystem encElimState := by
  unfold elimAffineLoopD
  have hok : ComputableInPolyTime (hasDegreeLeBool d) encPolySystem encBool := by
    unfold hasDegreeLeBool
    refine allWithInput (id' (encIn := encPolySystem))
      (allWithInput (snd encPolySystem encPolyEq) ?_)
    exact unary_le.comp
      (((length_list encNat).comp (snd (encPair encPolySystem encPolyEq) (encList encNat))).prod
        (const d))
  have hvars : ComputableInPolyTime (fun F : PolySystem =>
      if hasDegreeLeBool d F then sysVars F else []) encPolySystem (encList encNat) :=
    ite hok computableInPolyTime_sysVars (const [])
  have hinitCurr : ComputableInPolyTime (fun F : PolySystem =>
      if hasDegreeLeBool d F then F.map (reducePoly (sysVars F)) else [])
      encPolySystem encPolySystem :=
    ite hok (mapWithInput (f := fun F p => reducePoly (sysVars F) p)
      (id' (encIn := encPolySystem))
      ((computableInPolyTime_reducePoly.comp
        ((computableInPolyTime_sysVars.comp (fst encPolySystem encPolyEq)).prod
          (snd encPolySystem encPolyEq))).of_enc_eq fun _ => rfl)) (const [])
  have hinit : ComputableInPolyTime (fun F : PolySystem =>
      (⟨if hasDegreeLeBool d F then sysVars F else [],
        if hasDegreeLeBool d F then F.map (reducePoly (sysVars F)) else [], []⟩ : ElimState))
      encPolySystem encElimState :=
    encElimState_mk_polyTime hvars hinitCurr (const [])
  have hcount : ComputableInPolyTime (fun F : PolySystem =>
      (if hasDegreeLeBool d F then sysVars F else []).length) encPolySystem encUnary :=
    (length_list encNat).comp hvars
  -- Construct an explicit polynomial bound `B(L)` on intermediate `ElimState` encodings.
  let boundFn : ℕ → ℕ := fun L =>
    2 * (L * (2 * L + 2)) + 2 +
    2 * (L * (2 * ((L + 1) ^ d * (2 * (d * (2 * L + 2)) + 2)) + 2)) + 2 +
    L * (2 * (2 * L + 2 + (L + 1) * (2 * (2 * L + 2) + 2)) + 2) + 32
  have hB_poly : PolyBounded (fun F : PolySystem => (encPolySystem F).length)
      (fun F => boundFn (encPolySystem F).length) := by
    have hPB : Cslib.PolynomiallyBounded boundFn := by dsimp only [boundFn]; fun_prop
    obtain ⟨c, k, hck⟩ := Cslib.polynomiallyBounded_iff_le.mp hPB
    exact PolyBounded.of_forall_le c k fun F => hck (encPolySystem F).length
  have hiter : ComputableInPolyTime (fun F : PolySystem =>
      elimStep^[(if hasDegreeLeBool d F then sysVars F else []).length]
        ⟨if hasDegreeLeBool d F then sysVars F else [],
         if hasDegreeLeBool d F then F.map (reducePoly (sysVars F)) else [], []⟩)
      encPolySystem encElimState := by
    refine iterate hcount hinit computableInPolyTime_elimStep
      (bound := fun F => boundFn (encPolySystem F).length) hB_poly ?_
    intro F i hi
    by_cases hdegB : hasDegreeLeBool d F = true
    · have hdeg : F.HasDegreeLe d := (hasDegreeLeBool_eq_true_iff d F).mp hdegB
      simp only [hdegB, ↓reduceIte]
      obtain ⟨hsub, hlen_sum, hcurr_len, hcurr, hsubsts, _, _, _⟩ := elimStep_iterate_inv hdeg i
      set s := elimStep^[i] ⟨sysVars F, F.map (reducePoly (sysVars F)), []⟩
      set L := (encPolySystem F).length
      have hL_vars : (sysVars F).length ≤ L := length_sysVars_le F
      have hL_F : F.length ≤ L := length_le_encList encPolyEq F
      have hrem_le : s.remVars.length ≤ L := hsub.length_le.trans hL_vars
      have hsub_len_le : s.substs.length ≤ L := by omega
      have henc_rem : (encList encNat s.remVars).length ≤ L * (2 * L + 2) :=
        (length_encList_le_of_forall encNat (l := s.remVars) (M := L)
          fun u hu => length_encNat_le_of_mem_sysVars (hsub.subset hu)).trans
            (Nat.mul_le_mul_right _ hrem_le)
      have henc_curr : (encPolySystem s.curr).length ≤
          L * (2 * ((L + 1) ^ d * (2 * (d * (2 * L + 2)) + 2)) + 2) :=
        (length_encList_le_of_forall encPolyEq (l := s.curr)
          (M := (L + 1) ^ d * (2 * (d * (2 * L + 2)) + 2)) fun p hp => by
          obtain ⟨hcp, hdp⟩ := hcurr p hp
          have hplen : p.length ≤ (L + 1) ^ d :=
            (length_le_pow_of_isCanonPoly ((nodup_sysVars F).sublist hsub) hcp hdp).trans
              (Nat.pow_le_pow_left (by omega) d)
          exact (length_encList_le_of_forall (encList encNat) (l := p)
            (M := d * (2 * L + 2)) fun m hm =>
            (length_encList_le_of_forall encNat (l := m) (M := L) fun u hu =>
              length_encNat_le_of_mem_sysVars (hsub.subset ((hcp.2 m hm).subset hu))).trans
              (Nat.mul_le_mul_right _ (hdp m hm))).trans (Nat.mul_le_mul_right _ hplen)).trans
          (Nat.mul_le_mul_right _ (by omega))
      have henc_substs : (encList (encPair encNat encPolyEq) s.substs).length ≤
          L * (2 * (2 * L + 2 + (L + 1) * (2 * (2 * L + 2) + 2)) + 2) :=
        (length_encList_le_of_forall (encPair encNat encPolyEq) (l := s.substs)
          (M := 2 * L + 2 + (L + 1) * (2 * (2 * L + 2) + 2)) fun pr hpr => by
          obtain ⟨hv_mem, hrhs_deg, hrhs_len, hrhs_vars⟩ := hsubsts pr hpr
          have hv_len : (encNat pr.1).length ≤ L := length_encNat_le_of_mem_sysVars hv_mem
          have hrhs_enc : (encPolyEq pr.2).length ≤ (L + 1) * (2 * (2 * L + 2) + 2) :=
            (length_encList_le_of_forall (encList encNat) (l := pr.2)
              (M := 2 * L + 2) fun m hm =>
              (length_encList_le_of_forall encNat (l := m) (M := L) fun u hu =>
                length_encNat_le_of_mem_sysVars (hrhs_vars m hm u hu)).trans
                (by simpa using Nat.mul_le_mul_right (2 * L + 2) (hrhs_deg m hm))).trans
              (Nat.mul_le_mul_right _ (by omega))
          enc_len at *).trans (Nat.mul_le_mul_right _ hsub_len_le)
      enc_len [encElimState_apply, boundFn] at *
    · simp only [Bool.not_eq_true] at hdegB
      simp only [hdegB, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.le_zero] at hi
      subst hi; simp only [hdegB, Bool.false_eq_true, ↓reduceIte, Function.iterate_zero_apply]
      enc_len [encElimState_apply, encPolySystem, boundFn] at *
  exact hiter.of_enc_eq fun F => by cases hdegB : hasDegreeLeBool d F <;> simp

end Papers.toc_v009a027
