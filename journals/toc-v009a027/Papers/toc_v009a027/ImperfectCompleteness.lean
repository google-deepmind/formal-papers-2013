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

public import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
public import CslibFrontier.Computability.PolyTime.PessimisticEstimator
public import Papers.toc_v009a027.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Imperfect Completeness for `MAX-d-EQ` (Theorems 3.1 and 3.2)

This module formalizes Section 3 of Johan Håstad's paper
*"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"* (`doi:10.4086/toc.2013.v009a027`):

1. **Theorem 3.1 (`theorem_3_1`, `theorem_3_1_optVal`)**: a deterministic polynomial-time
   conditional-expectations algorithm (`greedyPolySolver d`) using the integer pessimistic
   estimator $\sum_i [P_i \not\equiv 0] \cdot 2^{d - \deg(P_i)}$. On any system of $m$ nontrivial
   degree-$\le d$ equations it satisfies at least $m \cdot 2^{-d}$ equations, and on any
   degree-$\le d$ system it satisfies at least $2^{-d} \cdot \mathrm{OPT} \cdot m$ equations.
2. **Theorem 3.2 (`gapMaxDEq_npHard`, `theorem_3_2`)**: polynomial-time $d$-wise product
   reduction from Håstad's MAX-E3LIN-2 hardness (`Cslib.Complexity.GapExactThreeLin_npHard`)
   showing that for every $d \ge 1$ and $\varepsilon > 0$, approximating `MAX-d-EQ` within
   $2^{-d} + \varepsilon$ is NP-hard (implies `P = NP`).

## Main definitions

* `Papers.toc_v009a027.sysVars`, `Papers.toc_v009a027.canonMon`,
  `Papers.toc_v009a027.reducePoly`: canonical multilinear polynomial reduction over
  $\mathrm{GF}[2]$ with respect to an ordered variable list.
* `Papers.toc_v009a027.substVar`, `Papers.toc_v009a027.polyScore`,
  `Papers.toc_v009a027.greedyPolySolver`: deterministic polynomial-time solver for Theorem 3.1.
* `Papers.toc_v009a027.linToPolyEq`, `Papers.toc_v009a027.polyMul`,
  `Papers.toc_v009a027.prodReduce`: $d$-wise product reduction from MAX-E3LIN-2 to `MAX-d-EQ`.

## Main results

* `Papers.toc_v009a027.theorem_3_1`: deterministic polynomial-time algorithm satisfying at least
  $m \cdot 2^{-d}$ nontrivial degree-$\le d$ equations.
* `Papers.toc_v009a027.theorem_3_1_optVal`: deterministic polynomial-time $2^{-d}$-approximation
  for arbitrary `MAX-d-EQ` systems.
* `Papers.toc_v009a027.gapMaxDEq_npHard`: NP-hardness of
  `GapMaxDEq d ((1 - δ) ^ d) ((1 / 2 + ε) ^ d)`.
* `Papers.toc_v009a027.theorem_3_2`: no polynomial-time $(2^{-d} + \varepsilon)$-approximation
  for `MAX-d-EQ` ($d \ge 1$) unless `P = NP`.
-/

public section

namespace Papers.toc_v009a027

open Cslib.Logic.PL Cslib.Complexity Cslib.Computability Turing.MultiTapeTM ComputableInPolyTime

/-! ### Canonical multilinear polynomial representation over $\mathrm{GF}[2]$ -/

/-- Duplicate-free ordered list of all variables appearing in a polynomial system `F`. -/
@[expose] def sysVars (F : PolySystem) : List ℕ :=
  F.flatten.flatten.eraseDupsBy fun a b => decide (a = b)

/-- Membership in `sysVars F` is equivalent to membership in the flattened variable list. -/
theorem mem_sysVars_iff {F : PolySystem} {u : ℕ} : u ∈ sysVars F ↔ u ∈ F.flatten.flatten :=
  mem_eraseDupsBy_eq_iff

/-- Canonicalize a monomial `m` with respect to an ordered variable list `vars`, keeping only
variables occurring in `m` in the order of `vars`. -/
@[expose] def canonMon (vars : List ℕ) (m : Monomial) : Monomial :=
  vars.filter fun v => decide (v ∈ m)

/-- Parity of the number of occurrences of `m` in `ps`. -/
@[expose] def oddCount (ps : PolyEq) (m : Monomial) : Bool :=
  ps.foldl (fun b m' => if m' = m then !b else b) false

/-- `oddCount` on the empty list is `false`. -/
@[simp] theorem oddCount_nil (m : Monomial) : oddCount [] m = false := rfl

/-- Cancel even-multiplicity monomials (keeping canonical order and no duplicates). -/
@[expose] def cancelDups (ps : PolyEq) : PolyEq :=
  (ps.eraseDupsBy fun a b => decide (a = b)).filter (oddCount ps)

/-- Canonicalize all monomials in `p` relative to `vars` and cancel even multiplicities mod 2. -/
@[expose] def reducePoly (vars : List ℕ) (p : PolyEq) : PolyEq :=
  cancelDups (p.map (canonMon vars))

/-- Substitute `v := b` into a polynomial equation `p` (already canonicalized). -/
@[expose] def substVar (v : ℕ) (b : Bool) (p : PolyEq) : PolyEq :=
  if b then cancelDups (p.map fun m => m.filter fun u => decide (u ≠ v))
  else p.filter fun m => decide (v ∉ m)

/-- Syntactic degree of a polynomial equation (maximum monomial length, `0` for `[]`). -/
@[expose] def polyDeg (p : PolyEq) : ℕ :=
  p.foldl (fun acc m => max acc m.length) 0

/-- Integer pessimistic score for Theorem 3.1: `0` if `p = []`, else `2 ^ (d - polyDeg p)`. -/
@[expose] def polyScore (d : ℕ) (p : PolyEq) : ℕ :=
  if p.isEmpty then 0 else 2 ^ (d - polyDeg p)

/-! ### Semantic correctness of canonicalization and substitution -/

theorem mem_sysVars_of_mem {F : PolySystem} {p : PolyEq} (hp : p ∈ F)
    {m : Monomial} (hm : m ∈ p) {v : ℕ} (hv : v ∈ m) : v ∈ sysVars F := by
  have hmem : v ∈ F.flatten.flatten :=
    List.mem_flatten.mpr ⟨m, List.mem_flatten.mpr ⟨p, hp, hm⟩, hv⟩
  rw [sysVars]
  exact mem_eraseDupsBy_eq_iff.mpr hmem

theorem nodup_sysVars (F : PolySystem) : (sysVars F).Nodup :=
  nodup_eraseDupsBy_eq _

theorem canonMon_sublist (vars : List ℕ) (m : Monomial) : (canonMon vars m).Sublist vars :=
  List.filter_sublist

theorem canonMon_mem_iff {vars : List ℕ} {m : Monomial} {v : ℕ} :
    v ∈ canonMon vars m ↔ v ∈ vars ∧ v ∈ m := by
  simp [canonMon]

theorem canonMon_length_le {vars : List ℕ} (hnd : vars.Nodup) (m : Monomial) :
    (canonMon vars m).length ≤ m.length := by
  have hnd' : (canonMon vars m).Nodup := hnd.filter _
  have hsub : ∀ v ∈ canonMon vars m, v ∈ m := fun v hv => (canonMon_mem_iff.mp hv).2
  exact List.Nodup.length_le_of_subset hnd' hsub

theorem Monomial.eval_canonMon {vars : List ℕ} {m : Monomial} (hsub : ∀ v ∈ m, v ∈ vars)
    (σ : ℕ → Bool) :
    Monomial.eval σ (canonMon vars m) = Monomial.eval σ m := by
  apply Bool.eq_iff_iff.mpr
  simp only [Monomial.eval_eq_all, List.all_eq_true]
  constructor
  · intro h v hv
    exact h v (canonMon_mem_iff.mpr ⟨hsub v hv, hv⟩)
  · intro h v hv
    exact h v (canonMon_mem_iff.mp hv).2

private theorem oddCount_foldl (ps : PolyEq) (m : Monomial) (init : Bool) :
    ps.foldl (fun b m' => if m' = m then !b else b) init =
      (init ^^ oddCount ps m) := by
  induction ps generalizing init with
  | nil => simp [oddCount]
  | cons a as ih =>
    simp only [oddCount, List.foldl_cons] at ih ⊢
    rw [ih, ih (if a = m then !false else false)]
    by_cases h : a = m <;> cases init <;> simp [h]

theorem oddCount_cons (a : Monomial) (ps : PolyEq) (m : Monomial) :
    oddCount (a :: ps) m = (decide (a = m) ^^ oddCount ps m) := by
  rw [oddCount, List.foldl_cons, oddCount_foldl]
  by_cases h : a = m <;> simp [h]

theorem oddCount_append (ps qs : PolyEq) (m : Monomial) :
    oddCount (ps ++ qs) m = (oddCount ps m ^^ oddCount qs m) := by
  induction ps with
  | nil => simp [oddCount]
  | cons a as ih =>
    rw [List.cons_append, oddCount_cons, oddCount_cons, ih, Bool.xor_assoc]

private theorem eval_eq_xor_oddCount_aux (ps : PolyEq) (L : PolyEq) (hnd : L.Nodup)
    (hsub : ∀ m ∈ ps, m ∈ L) (σ : ℕ → Bool) :
    PolyEq.eval σ ps = PolyEq.eval σ (L.filter (oddCount ps)) := by
  induction ps with
  | nil =>
    have hf : L.filter (oddCount []) = [] := by
      simp [oddCount]
    rw [hf]
  | cons a as ih =>
    have haL : a ∈ L := hsub a List.mem_cons_self
    have has : ∀ m ∈ as, m ∈ L := fun m hm => hsub m (List.mem_cons_of_mem a hm)
    rw [PolyEq.eval_cons, ih has]
    -- Show `eval σ (L.filter (oddCount (a :: as))) = Monomial.eval σ a ^^ eval σ (L.filter
    -- (oddCount as))`
    clear ih has hsub
    induction L with
    | nil => simp at haL
    | cons x xs ihL =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp haL with rfl | haxs
      · have hfilt : xs.filter (oddCount (a :: as)) = xs.filter (oddCount as) := by
          refine List.filter_congr fun m hm => ?_
          have hne : a ≠ m := fun h => hnd.1 (h ▸ hm)
          simp [oddCount_cons, hne]
        simp only [List.filter_cons, oddCount_cons, decide_true, Bool.true_xor, hfilt]
        cases oddCount as a
        · simp [PolyEq.eval_cons]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, PolyEq.eval_cons]
          cases Monomial.eval σ a <;> cases PolyEq.eval σ (xs.filter (oddCount as)) <;> decide
      · have hne : a ≠ x := fun h => hnd.1 (h ▸ haxs)
        simp only [List.filter_cons, oddCount_cons, decide_eq_false hne, Bool.false_xor]
        cases oddCount as x
        · exact ihL hnd.2 haxs
        · simp only [↓reduceIte, PolyEq.eval_cons]
          rw [← ihL hnd.2 haxs]
          cases Monomial.eval σ a <;> cases Monomial.eval σ x <;>
            cases PolyEq.eval σ (xs.filter (oddCount as)) <;> rfl

theorem PolyEq.eval_cancelDups (ps : PolyEq) (σ : ℕ → Bool) :
    PolyEq.eval σ (cancelDups ps) = PolyEq.eval σ ps :=
  (eval_eq_xor_oddCount_aux ps (ps.eraseDupsBy fun a b => decide (a = b))
    (nodup_eraseDupsBy_eq ps)
    (fun _ hm => mem_eraseDupsBy_eq_iff.mpr hm) σ).symm

theorem PolyEq.eval_reducePoly {vars : List ℕ} {p : PolyEq}
    (hsub : ∀ m ∈ p, ∀ v ∈ m, v ∈ vars) (σ : ℕ → Bool) :
    PolyEq.eval σ (reducePoly vars p) = PolyEq.eval σ p := by
  rw [reducePoly, PolyEq.eval_cancelDups]
  induction p with
  | nil => rfl
  | cons m ps ih =>
    simp only [List.map_cons, PolyEq.eval_cons,
      Monomial.eval_canonMon (hsub m List.mem_cons_self) σ,
      ih fun m' hm' v hv => hsub m' (List.mem_cons_of_mem m hm') v hv]

theorem mem_cancelDups_iff {ps : PolyEq} {m : Monomial} :
    m ∈ cancelDups ps ↔ m ∈ ps ∧ oddCount ps m = true := by
  simp [cancelDups, mem_eraseDupsBy_eq_iff]

theorem nodup_cancelDups (ps : PolyEq) : (cancelDups ps).Nodup :=
  (nodup_eraseDupsBy_eq ps).filter _

/-- A canonicalized polynomial over a `Nodup` variable list `vars` satisfies: every monomial is a
sublist of `vars` and `p` is duplicate-free. -/
@[expose] def IsCanonPoly (vars : List ℕ) (p : PolyEq) : Prop :=
  p.Nodup ∧ ∀ m ∈ p, m.Sublist vars

theorem isCanonPoly_reducePoly (vars : List ℕ) (p : PolyEq) :
    IsCanonPoly vars (reducePoly vars p) := by
  refine ⟨nodup_cancelDups _, fun m hm => ?_⟩
  obtain ⟨m', _, rfl⟩ := List.mem_map.mp (mem_cancelDups_iff.mp hm).1
  exact canonMon_sublist vars m'

/-- Two sublists of a duplicate-free list `vars` with the same elements are equal. -/
theorem eq_of_sublist_of_mem_iff {vars m₁ m₂ : List ℕ} (hnd : vars.Nodup)
    (h₁ : m₁.Sublist vars) (h₂ : m₂.Sublist vars)
    (heq : ∀ v, v ∈ m₁ ↔ v ∈ m₂) : m₁ = m₂ := by
  induction vars generalizing m₁ m₂ with
  | nil =>
    rw [List.sublist_nil.mp h₁, List.sublist_nil.mp h₂]
  | cons a vs ih =>
    rw [List.nodup_cons] at hnd
    cases h₁ with
    | cons _ h₁' =>
      cases h₂ with
      | cons _ h₂' => exact ih hnd.2 h₁' h₂' heq
      | cons_cons _ h₂' =>
        exfalso
        have ha : a ∈ m₁ := (heq a).mpr List.mem_cons_self
        exact hnd.1 (h₁'.subset ha)
    | cons_cons _ h₁' =>
      cases h₂ with
      | cons _ h₂' =>
        exfalso
        have ha : a ∈ m₂ := (heq a).mp List.mem_cons_self
        exact hnd.1 (h₂'.subset ha)
      | cons_cons _ h₂' =>
        congr 1
        refine ih hnd.2 h₁' h₂' fun v => ?_
        by_cases hva : v = a
        · subst hva
          exact ⟨fun h => (hnd.1 (h₁'.subset h)).elim, fun h => (hnd.1 (h₂'.subset h)).elim⟩
        · have hv := heq v
          simpa [hva] using hv

/-- A canonical polynomial over a `Nodup` variable list is nontrivial iff it is nonempty! -/
theorem isCanonPoly_nontrivial_iff {vars : List ℕ} (hnd : vars.Nodup) {p : PolyEq}
    (hp : IsCanonPoly vars p) :
    p.Nontrivial ↔ p ≠ [] := by
  constructor
  · rintro ⟨σ, hσ⟩ h0; subst h0; simp at hσ
  · intro hne
    -- Pick a minimal-length monomial `m₀ ∈ p`.
    have hex : ∃ m₀ ∈ p, ∀ m ∈ p, m₀.length ≤ m.length := by
      have hne' : p.toFinset.Nonempty := by
        obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
        exact ⟨a, by simp⟩
      obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image p.toFinset List.length hne'
      exact ⟨m₀, List.mem_toFinset.mp hm₀, fun m hm => hmin m (List.mem_toFinset.mpr hm)⟩
    obtain ⟨m₀, hm₀, hmin⟩ := hex
    let σ : ℕ → Bool := fun v => decide (v ∈ m₀)
    refine ⟨σ, ?_⟩
    have hm₀_eval : Monomial.eval σ m₀ = true := by
      simp [Monomial.eval_eq_all, σ]
    have hother_eval : ∀ m ∈ p, m ≠ m₀ → Monomial.eval σ m = false := by
      intro m hm hne_m
      by_contra htr
      have htr' : Monomial.eval σ m = true := Bool.eq_true_of_not_eq_false htr
      simp only [Monomial.eval_eq_all, List.all_eq_true, σ, decide_eq_true_eq] at htr'
      have hnd_m : m.Nodup := hnd.sublist (hp.2 m hm)
      have hnd_m0 : m₀.Nodup := hnd.sublist (hp.2 m₀ hm₀)
      have hlen_le : m.length ≤ m₀.length := List.Nodup.length_le_of_subset hnd_m htr'
      have hlen_eq : m.length = m₀.length := le_antisymm hlen_le (hmin m hm)
      have hmem_iff : ∀ v, v ∈ m ↔ v ∈ m₀ := fun v => by
        refine ⟨fun hv => htr' v hv, fun hv => ?_⟩
        by_contra hnot
        have hsub' : ∀ u ∈ m, u ∈ m₀.erase v := fun u hu =>
          (List.mem_erase_of_ne (show u ≠ v from fun h => hnot (h ▸ hu))).mpr (htr' u hu)
        have hlt := List.Nodup.length_le_of_subset hnd_m hsub'
        rw [List.length_erase_of_mem hv] at hlt
        have hpos : 0 < m₀.length := List.length_pos_of_mem hv
        omega
      exact hne_m (eq_of_sublist_of_mem_iff hnd (hp.2 m hm) (hp.2 m₀ hm₀) hmem_iff)
    -- Now compute `PolyEq.eval σ p` using `hp.1` (`p.Nodup`): exactly one monomial evaluates to
    -- `true`.
    have heval_nodup : ∀ (l : PolyEq), l.Nodup → m₀ ∈ l →
        (∀ m ∈ l, m ≠ m₀ → Monomial.eval σ m = false) → PolyEq.eval σ l = true := by
      intro l hl hm0 hoth
      induction l with
      | nil => simp at hm0
      | cons a as ih =>
        rw [List.nodup_cons] at hl
        rw [PolyEq.eval_cons]
        rcases List.mem_cons.mp hm0 with rfl | hmem
        · rw [hm₀_eval]
          have hall0 : PolyEq.eval σ as = false := by
            have hnot_as : m₀ ∉ as := hl.1
            have hoth' : ∀ m ∈ as, m ≠ m₀ → Monomial.eval σ m = false :=
              fun m hm => hoth m (List.mem_cons_of_mem _ hm)
            clear ih hl hm0 hoth
            induction as with
            | nil => rfl
            | cons b bs ihb =>
              rw [PolyEq.eval_cons, hoth' b List.mem_cons_self
                (fun h => hnot_as (h ▸ List.mem_cons_self)), Bool.false_xor]
              exact ihb (fun h => hnot_as (List.mem_cons_of_mem b h))
                (fun m hm => hoth' m (List.mem_cons_of_mem b hm))
          rw [hall0]; rfl
        · have hne_a : a ≠ m₀ := fun h => hl.1 (h ▸ hmem)
          rw [hoth a List.mem_cons_self hne_a, Bool.false_xor]
          exact ih hl.2 hmem fun m hm => hoth m (List.mem_cons_of_mem a hm)
    exact heval_nodup p hp.1 hm₀ hother_eval

/-- `polyDeg` properties. -/
private theorem polyDeg_foldl_eq (p : PolyEq) (acc : ℕ) :
    p.foldl (fun a m => max a m.length) acc = max acc (polyDeg p) := by
  induction p generalizing acc with
  | nil => simp [polyDeg]
  | cons m ps ih =>
    simp only [polyDeg, List.foldl_cons] at ih ⊢
    rw [ih, ih (max 0 m.length), Nat.zero_max, Nat.max_assoc]

theorem polyDeg_cons (m : Monomial) (p : PolyEq) :
    polyDeg (m :: p) = max m.length (polyDeg p) := by
  simp only [polyDeg, List.foldl_cons, Nat.zero_max]
  exact polyDeg_foldl_eq p m.length

theorem length_le_polyDeg {p : PolyEq} {m : Monomial} (hm : m ∈ p) : m.length ≤ polyDeg p := by
  induction p with
  | nil => simp at hm
  | cons a as ih =>
    rw [polyDeg_cons]
    rcases List.mem_cons.mp hm with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem polyDeg_le_iff {p : PolyEq} {d : ℕ} :
    polyDeg p ≤ d ↔ p.HasDegreeLe d := by
  constructor
  · intro h m hm; exact (length_le_polyDeg hm).trans h
  · intro h
    induction p with
    | nil => simp [polyDeg]
    | cons a as ih =>
      rw [polyDeg_cons, max_le_iff]
      exact ⟨h a List.mem_cons_self, ih fun m hm => h m (List.mem_cons_of_mem a hm)⟩

theorem exists_length_eq_polyDeg {p : PolyEq} (hp : p ≠ []) :
    ∃ m ∈ p, m.length = polyDeg p := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a as ih =>
    rw [polyDeg_cons]
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, by simp [polyDeg]⟩
    | cons b bs =>
      obtain ⟨m, hm, hlen⟩ := ih (List.cons_ne_nil b bs)
      by_cases hle : a.length ≤ polyDeg (b :: bs)
      · exact ⟨m, List.mem_cons_of_mem a hm, by rw [max_eq_right hle, hlen]⟩
      · exact ⟨a, List.mem_cons_self, by rw [max_eq_left (by omega)]⟩

theorem polyDeg_reducePoly_le {vars : List ℕ} (hnd : vars.Nodup) {p : PolyEq} {d : ℕ}
    (hd : p.HasDegreeLe d) : (reducePoly vars p).HasDegreeLe d := by
  intro m hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp (mem_cancelDups_iff.mp hm).1
  exact (canonMon_length_le hnd m').trans (hd m' hm')

/-- Substituting `v := b` matches evaluating with `Function.update σ v b`. -/
theorem PolyEq.eval_substVar (v : ℕ) (b : Bool) (p : PolyEq) (σ : ℕ → Bool) :
    PolyEq.eval σ (substVar v b p) = PolyEq.eval (Function.update σ v b) p := by
  cases b
  · simp only [substVar, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => rfl
    | cons m ps ih =>
      simp only [List.filter_cons, PolyEq.eval_cons]
      by_cases hv : v ∈ m
      · have h0 : Monomial.eval (Function.update σ v false) m = false := by
          simp only [Monomial.eval_eq_all, List.all_eq_false]
          exact ⟨v, hv, by simp⟩
        have hdec : decide (v ∉ m) = false := decide_eq_false (not_not.mpr hv)
        simp only [hdec, Bool.false_eq_true, ↓reduceIte, h0, Bool.false_xor, ih]
      · have heq : Monomial.eval (Function.update σ v false) m = Monomial.eval σ m :=
          Monomial.eval_congr fun u hu => Function.update_of_ne (fun h => hv (by rwa [← h])) _ _
        have hdec : decide (v ∉ m) = true := decide_eq_true hv
        simp only [hdec, ↓reduceIte, PolyEq.eval_cons, heq, ih]
  · simp only [substVar, ↓reduceIte, PolyEq.eval_cancelDups]
    induction p with
    | nil => rfl
    | cons m ps ih =>
      simp only [List.map_cons, PolyEq.eval_cons, ih]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Monomial.eval_eq_all, List.all_eq_true]
      constructor
      · intro h u hu
        by_cases huv : u = v
        · subst huv; simp
        · rw [Function.update_of_ne huv]
          exact h u (List.mem_filter.mpr ⟨hu, decide_eq_true huv⟩)
      · intro h u hu
        have ⟨hum, huv⟩ := List.mem_filter.mp hu
        have huv' : u ≠ v := of_decide_eq_true huv
        simpa [Function.update_of_ne huv'] using h u hum

/-- `substVar` preserves `IsCanonPoly` and removes `v` from every monomial. -/
theorem isCanonPoly_substVar {vars : List ℕ} {p : PolyEq} (hp : IsCanonPoly vars p)
    (v : ℕ) (b : Bool) :
    IsCanonPoly vars (substVar v b p) ∧ ∀ m ∈ substVar v b p, v ∉ m := by
  cases b
  · refine ⟨⟨hp.1.filter _, fun m hm => hp.2 m (List.mem_filter.mp hm).1⟩,
      fun m hm => of_decide_eq_true (List.mem_filter.mp hm).2⟩
  · refine ⟨⟨nodup_cancelDups _, fun m hm => ?_⟩, fun m hm => ?_⟩
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp (mem_cancelDups_iff.mp hm).1
      exact List.filter_sublist.trans (hp.2 m' hm')
    · obtain ⟨m', _, rfl⟩ := List.mem_map.mp (mem_cancelDups_iff.mp hm).1
      simp

theorem substVar_hasDegreeLe {d : ℕ} {p : PolyEq} (hd : p.HasDegreeLe d) (v : ℕ) (b : Bool) :
    (substVar v b p).HasDegreeLe d := by
  cases b
  · intro m hm; exact hd m (List.mem_filter.mp hm).1
  · intro m hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp (mem_cancelDups_iff.mp hm).1
    exact List.length_filter_le _ m' |>.trans (hd m' hm')

/-- **Key averaging inequality for Theorem 3.1**: for any canonical polynomial `p` of degree `≤ d`
over `Nodup` `vars` and any variable `v`,
`2 * polyScore d p ≤ polyScore d (substVar v false p) + polyScore d (substVar v true p)`. -/
theorem two_mul_polyScore_le_add_substVar {vars : List ℕ} (hnd : vars.Nodup) {d : ℕ}
    {p : PolyEq} (hp : IsCanonPoly vars p) (hd : p.HasDegreeLe d) (v : ℕ) :
    2 * polyScore d p ≤
      polyScore d (substVar v false p) + polyScore d (substVar v true p) := by
  by_cases hemp : p = []
  · subst hemp; simp [polyScore]
  have hp_not_empty : p.isEmpty = false := List.isEmpty_eq_false_iff.mpr hemp
  have hdeg_le : polyDeg p ≤ d := polyDeg_le_iff.mpr hd
  set p0 := substVar v false p
  set p1 := substVar v true p
  have hp0_deg : polyDeg p0 ≤ polyDeg p :=
    polyDeg_le_iff.mpr (substVar_hasDegreeLe (polyDeg_le_iff.mp le_rfl) v false)
  have hp1_deg : polyDeg p1 ≤ polyDeg p :=
    polyDeg_le_iff.mpr (substVar_hasDegreeLe (polyDeg_le_iff.mp le_rfl) v true)
  -- Case 1: both `p0` and `p1` are nonempty!
  by_cases h01 : p0 ≠ [] ∧ p1 ≠ []
  · simp only [polyScore, hp_not_empty, List.isEmpty_eq_false_iff.mpr h01.1,
      List.isEmpty_eq_false_iff.mpr h01.2, Bool.false_eq_true, ↓reduceIte]
    have h1 : 2 ^ (d - polyDeg p) ≤ 2 ^ (d - polyDeg p0) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (d - polyDeg p) ≤ 2 ^ (d - polyDeg p1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Helper: any monomial `m ∈ p` with `v ∈ m` shrinks strictly when `v` is removed.
  have hdrop_len : ∀ m ∈ p, v ∈ m → (m.filter fun u => decide (u ≠ v)).length + 1 ≤ m.length := by
    intro m hm hvm
    have hlt : (m.filter fun u => decide (u ≠ v)).length < m.length := by
      have hle := List.length_filter_le (fun u => decide (u ≠ v)) m
      by_contra hge
      have heq := List.filter_eq_self.mp
        (List.Sublist.eq_of_length (List.filter_sublist (p := fun u => decide (u ≠ v)) (l := m))
          (by omega))
      have := heq v hvm
      simp at this
    omega
  -- Case 2: `p0 = []` (every monomial in `p` contains `v`!).
  by_cases hp0 : p0 = []
  · have hall_v : ∀ m ∈ p, v ∈ m := by
      intro m hm
      by_contra hnot
      have hmem : m ∈ p0 := List.mem_filter.mpr ⟨hm, decide_eq_true hnot⟩
      rw [hp0] at hmem; simp at hmem
    have hp1_ne : p1 ≠ [] := by
      obtain ⟨σ, hσ⟩ := (isCanonPoly_nontrivial_iff hnd hp).mpr hemp
      have hsv : σ v = true := by
        cases hv : σ v
        · exfalso
          have hev := PolyEq.eval_substVar v false p σ
          have hupd : Function.update σ v false = σ := by
            funext u; by_cases hu : u = v <;> simp [hu, hv]
          rw [hupd, hσ] at hev
          change PolyEq.eval σ p0 = true at hev
          rw [hp0] at hev; simp at hev
        · rfl
      intro hp1_nil
      have hev := PolyEq.eval_substVar v true p σ
      have hupd : Function.update σ v true = σ := by
        funext u; by_cases hu : u = v <;> simp [hu, hsv]
      rw [hupd, hσ] at hev
      change PolyEq.eval σ p1 = true at hev
      rw [hp1_nil] at hev; simp at hev
    have hp1_deg_lt : polyDeg p1 + 1 ≤ polyDeg p := by
      obtain ⟨m, hm, hmlen⟩ := exists_length_eq_polyDeg hp1_ne
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp (mem_cancelDups_iff.mp hm).1
      have h1 := hdrop_len m' hm' (hall_v m' hm')
      have h2 := length_le_polyDeg hm'
      omega
    simp only [polyScore, hp_not_empty, hp0, List.isEmpty_nil,
      List.isEmpty_eq_false_iff.mpr hp1_ne, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hpow : 2 * 2 ^ (d - polyDeg p) = 2 ^ (d - polyDeg p + 1) := by rw [Nat.pow_succ]; ring
    rw [hpow]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Case 3: `p0 ≠ []` and `p1 = []`!
  · have hp1 : p1 = [] := by
      by_contra h; exact h01 ⟨hp0, h⟩
    -- Then `p0` and `q1` (the `v`-containing part with `v` dropped) MUST agree, so EVERY monomial
    -- of `p0` equals `m'.filter (≠ v)` for some `m' ∈ p` with `v ∈ m'`!
    have hp0_deg_lt : polyDeg p0 + 1 ≤ polyDeg p := by
      obtain ⟨m, hm, hmlen⟩ := exists_length_eq_polyDeg hp0
      have hm_in_p : m ∈ p := (List.mem_filter.mp hm).1
      have hv_not_m : v ∉ m := of_decide_eq_true (List.mem_filter.mp hm).2
      have hm_filt : m.filter (fun u => decide (u ≠ v)) = m :=
        List.filter_eq_self.mpr fun u hu => decide_eq_true (fun h => hv_not_m (h ▸ hu))
      let ps_t := p.map fun m' => m'.filter fun u => decide (u ≠ v)
      have hm_in_pst : m ∈ ps_t := List.mem_map.mpr ⟨m, hm_in_p, hm_filt⟩
      have hodd_false : oddCount ps_t m = false := by
        by_contra htr
        have hmem : m ∈ p1 := mem_cancelDups_iff.mpr ⟨hm_in_pst, Bool.eq_true_of_not_eq_false htr⟩
        rw [hp1] at hmem; simp at hmem
      -- Since `m` occurs once in `ps_t` from `m ∈ p` itself, and total occurrences are even,
      -- there MUST exist a DIFFERENT `m' ∈ p` (`m' ≠ m`) with `m'.filter (≠ v) = m`!
      have hex_other : ∃ m' ∈ p, m' ≠ m ∧ m'.filter (fun u => decide (u ≠ v)) = m := by
        by_contra hall
        push Not at hall
        have hcount_one : ∀ (l : PolyEq), l.Nodup → m ∈ l →
            (∀ m' ∈ l, m' ≠ m → m'.filter (fun u => decide (u ≠ v)) ≠ m) →
            oddCount (l.map fun m' => m'.filter fun u => decide (u ≠ v)) m = true := by
          intro l hl hml hoth
          induction l with
          | nil => simp at hml
          | cons a as ih =>
            rw [List.nodup_cons] at hl
            simp only [List.map_cons, oddCount_cons]
            rcases List.mem_cons.mp hml with rfl | hmem
            · rw [hm_filt]
              simp only [decide_true, Bool.true_xor]
              have h0 : oddCount (as.map fun m' => m'.filter fun u => decide (u ≠ v)) m =
                false := by
                have hnot_as : m ∉ as := hl.1
                have hoth' : ∀ m' ∈ as, m' ≠ m → m'.filter (fun u => decide (u ≠ v)) ≠ m :=
                  fun m' hm' => hoth m' (List.mem_cons_of_mem _ hm')
                clear ih hl hml hoth
                induction as with
                | nil => rfl
                | cons b bs ihb =>
                  simp only [List.map_cons, oddCount_cons]
                  have hne := hoth' b List.mem_cons_self
                    (fun h => hnot_as (h ▸ List.mem_cons_self))
                  rw [decide_eq_false hne, Bool.false_xor]
                  exact ihb (fun h => hnot_as (List.mem_cons_of_mem b h))
                    (fun m' hm' => hoth' m' (List.mem_cons_of_mem b hm'))
              rw [h0]; rfl
            · have hne := hoth a List.mem_cons_self (fun h => hl.1 (h ▸ hmem))
              rw [decide_eq_false hne, Bool.false_xor]
              exact ih hl.2 hmem fun m' hm' => hoth m' (List.mem_cons_of_mem a hm')
        have htrue := hcount_one p hp.1 hm_in_p hall
        exact absurd (htrue.symm.trans hodd_false) (by decide)
      obtain ⟨m', hm', hne_m', hfilt_m'⟩ := hex_other
      have hvm' : v ∈ m' := by
        by_contra hnot
        have heq : m'.filter (fun u => decide (u ≠ v)) = m' :=
          List.filter_eq_self.mpr fun u hu => decide_eq_true (fun h => hnot (h ▸ hu))
        exact hne_m' (heq.symm.trans hfilt_m')
      have h1 := hdrop_len m' hm' hvm'
      have h2 := length_le_polyDeg hm'
      rw [hfilt_m', hmlen] at h1
      omega
    simp only [polyScore, hp_not_empty, hp1, List.isEmpty_nil,
      List.isEmpty_eq_false_iff.mpr hp0, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hpow : 2 * 2 ^ (d - polyDeg p) = 2 ^ (d - polyDeg p + 1) := by rw [Nat.pow_succ]; ring
    rw [hpow]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### Theorem 3.1: Deterministic polynomial-time greedy solver -/

/-- State of the Theorem 3.1 greedy algorithm: list of variables set to `true` and the current
residual system of canonicalized polynomials. -/
@[ext] structure GreedyPolyState where
  /-- Variables assigned `true` so far. -/
  trueVars : List ℕ
  /-- Current residual canonicalized polynomial system. -/
  curr : PolySystem
  deriving DecidableEq

/-- Framed encoding of `GreedyPolyState`. -/
enc_structure encGreedyPolyState : GreedyPolyState where
  trueVars : (encList encNat), curr : encPolySystem

/-- `PolyTimeGreedyInput` specification for Theorem 3.1 (minimizing `m * 2 ^ d - ∑ score`). -/
@[expose] def greedyPolyInput (d : ℕ) :
    PolyTimeGreedyInput PolySystem ℕ GreedyPolyState ℕ where
  rounds F := sysVars F
  init F := ⟨[], F.map (reducePoly (sysVars F))⟩
  branch _ v b s :=
    ⟨if b then v :: s.trueVars else s.trueVars, s.curr.map (substVar v b)⟩
  estimate F s := F.length * 2 ^ d - (s.curr.map (polyScore d)).sum

/-- **Theorem 3.1 algorithm**: deterministic polynomial-time algorithm returning the list of
variables set to `true`. -/
@[expose] def greedyPolySolver (d : ℕ) (F : PolySystem) : List ℕ :=
  ((greedyPolyInput d).run F).trueVars

/-! ### Polynomial-time certificates for Theorem 3.1 -/

private theorem length_encList_filter_le {α : Type} (enc : α ↪ List Bool)
    (p : α → Bool) (l : List α) :
    (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, encList_cons, List.length_append]
    split_ifs
    · simp only [encList_cons, List.length_append]; omega
    · omega

private theorem length_encList_eraseDupsBy_le {α : Type} (enc : α ↪ List Bool)
    (r : α → α → Bool) (l : List α) :
    (encList enc (l.eraseDupsBy r)).length ≤ (encList enc l).length := by
  suffices ∀ (n : ℕ) (l : List α), l.length ≤ n →
      (encList enc (l.eraseDupsBy r)).length ≤ (encList enc l).length from this l.length l le_rfl
  intro n
  induction n with
  | zero =>
    intro l hl; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]; simp
  | succ n ih =>
    intro l hl
    cases l with
    | nil => rfl
    | cons a as =>
      rw [List.eraseDupsBy_cons, encList_cons, encList_cons, List.length_append, List.length_append]
      have hlen : (as.filter fun b => decide (r b a = false)).length ≤ n :=
        (List.length_filter_le _ as).trans (by simp at hl; omega)
      have h1 := ih _ hlen
      have h2 := length_encList_filter_le enc (fun b => decide (r b a = false)) as
      omega

private theorem length_encPolyEq_map_filter_le (p : PolyEq) (v : ℕ) :
    (encPolyEq (p.map fun m => m.filter fun u => decide (u ≠ v))).length ≤
      (encPolyEq p).length := by
  induction p with
  | nil => rfl
  | cons m ps ih =>
    have h1 := length_encList_filter_le encNat (fun u => decide (u ≠ v)) m
    enc_len [encPolyEq, List.map_cons] at *

private theorem length_encPolyEq_substVar_le (v : ℕ) (b : Bool) (p : PolyEq) :
    (encPolyEq (substVar v b p)).length ≤ (encPolyEq p).length := by
  cases b
  · exact length_encList_filter_le (encList encNat) _ p
  · exact (length_encList_filter_le (encList encNat) _ _).trans
      ((length_encList_eraseDupsBy_le (encList encNat) _ _).trans
        (length_encPolyEq_map_filter_le p v))

private theorem length_encPolySystem_map_substVar_le (v : ℕ) (b : Bool) (F : PolySystem) :
    (encPolySystem (F.map (substVar v b))).length ≤ (encPolySystem F).length := by
  induction F with
  | nil => rfl
  | cons p ps ih =>
    have h1 := length_encPolyEq_substVar_le v b p
    enc_len [encPolySystem, List.map_cons] at *

/-- `sysVars` runs in polynomial time. -/
theorem computableInPolyTime_sysVars :
    ComputableInPolyTime sysVars encPolySystem (encList encNat) :=
  eraseDupsByWithInput ((flatten encNat).comp (flatten (encList encNat)))
    (decide_eq' (fst _ _).snd' (snd _ _))

/-- `canonMon` runs in polynomial time. -/
theorem computableInPolyTime_canonMon :
    ComputableInPolyTime (fun p : List ℕ × Monomial => canonMon p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  unfold canonMon
  let encIn := encPair (encList encNat) (encList encNat)
  refine filterWithInput (fst (encList encNat) (encList encNat)) <| (anyWithInput
    (test := fun q u => decide (q.2 = u))
    ((snd (encList encNat) (encList encNat)).comp (fst encIn encNat))
    (decide_eq' ((snd encIn encNat).comp (fst (encPair encIn encNat) encNat))
      (snd (encPair encIn encNat) encNat))).of_enc_eq fun q => congrArg encBool <|
    Bool.eq_iff_iff.mpr <| by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hu, h⟩ => h ▸ hu⟩

/-- `oddCount` runs in polynomial time. -/
theorem computableInPolyTime_oddCount :
    ComputableInPolyTime (fun p : PolyEq × Monomial => oddCount p.1 p.2)
      (encPair encPolyEq (encList encNat)) encBool := by
  unfold oddCount
  let encM := encList encNat
  refine foldlWithInput_of_bounded_growth (encA := encM) (encB := encBool) (encL := encList encM)
    (const false) ⟨fst (encList encM) encM, ?_, inferInstance, inferInstance⟩
    (growth := fun _ => 0) ⟨.const 0, fun _ _ _ _ => by simp⟩
  let encIn := encPair (encList encM) encM
  have hdec := decide_eq' (snd (encPair encIn encBool) encM)
    ((snd (encList encM) encM).comp ((fst encIn encBool).comp (fst (encPair encIn encBool) encM)))
  have hb := (snd encIn encBool).comp (fst (encPair encIn encBool) encM)
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := .of_finite _
  exact (ComputableInPolyTime.ite hdec (hnot.comp hb) hb).of_enc_eq fun q => by
    simp only [encBool_apply, Function.comp_apply, decide_eq_true_eq]

private theorem computableInPolyTime_cancelDups :
    ComputableInPolyTime cancelDups encPolyEq encPolyEq := by
  unfold cancelDups
  have hnd : ComputableInPolyTime (fun ps : PolyEq => ps.eraseDupsBy fun a b => decide (a = b))
      encPolyEq encPolyEq :=
    eraseDupsByWithInput id' (decide_eq' (fst _ _).snd' (snd _ _))
  exact filterWithInput hnd computableInPolyTime_oddCount

/-- `reducePoly` runs in polynomial time. -/
theorem computableInPolyTime_reducePoly :
    ComputableInPolyTime (fun p : List ℕ × PolyEq => reducePoly p.1 p.2)
      (encPair (encList encNat) encPolyEq) encPolyEq := by
  unfold reducePoly
  exact computableInPolyTime_cancelDups.comp
    (mapWithInput (snd _ _)
      (computableInPolyTime_canonMon.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))))

private theorem computableInPolyTime_substVar :
    ComputableInPolyTime (fun p : (ℕ × Bool) × PolyEq => substVar p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encBool) encPolyEq) encPolyEq := by
  unfold substVar
  let encIn := encPair (encPair encNat encBool) encPolyEq
  let encM := encList encNat
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := .of_finite _
  have htrue : ComputableInPolyTime
      (fun p : (ℕ × Bool) × PolyEq =>
        cancelDups (p.2.map fun m => m.filter fun u => decide (u ≠ p.1.1)))
      encIn encPolyEq := by
    refine computableInPolyTime_cancelDups.comp
      (mapWithInput (snd (encPair encNat encBool) encPolyEq) ?_)
    refine filterWithInput (snd encIn encM) ?_
    have hne := hnot.comp
      (decide_eq' (snd (encPair encIn encM) encNat)
        ((fst encNat encBool).comp
          ((fst (encPair encNat encBool) encPolyEq).comp
            ((fst encIn encM).comp (fst (encPair encIn encM) encNat)))))
    exact hne.of_enc_eq fun q => by simp
  have hfalse : ComputableInPolyTime
      (fun p : (ℕ × Bool) × PolyEq => p.2.filter fun m => decide (p.1.1 ∉ m))
      encIn encPolyEq := by
    refine filterWithInput (snd (encPair encNat encBool) encPolyEq) ?_
    have hpred : ComputableInPolyTime
        (fun q : (((ℕ × Bool) × PolyEq) × Monomial) × ℕ => decide (q.1.1.1.1 = q.2))
        (encPair (encPair encIn encM) encNat) encBool :=
      decide_eq'
        ((fst encNat encBool).comp
          ((fst (encPair encNat encBool) encPolyEq).comp
            ((fst encIn encM).comp (fst (encPair encIn encM) encNat))))
        (snd (encPair encIn encM) encNat)
    have hnotmem := hnot.comp (anyWithInput (test := fun q u => decide (q.1.1.1 = u))
      (snd encIn encM) hpred)
    exact hnotmem.of_enc_eq fun q => congrArg encBool (Bool.eq_iff_iff.mpr <| by
      simp only [Function.comp_apply, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      exact ⟨fun h _ hu heq => h (heq ▸ hu), fun h hm => h _ hm rfl⟩)
  exact ComputableInPolyTime.ite ((snd encNat encBool).comp (fst _ _)) htrue hfalse

private theorem computableInPolyTime_polyDeg :
    ComputableInPolyTime polyDeg encPolyEq encUnary := by
  unfold polyDeg
  let encM := encList encNat
  refine foldlWithInput_of_bounded_growth (encA := encM) (encB := encUnary) (encL := encList encM)
    (const 0) ⟨id', ?_, inferInstance, inferInstance⟩
    (growth := fun p => (encPolyEq p).length) ⟨PolyBounded.self, ?_⟩
  · have hacc := (snd (encList encM) encUnary).comp (fst (encPair (encList encM) encUnary) encM)
    have hlen := (length_list encNat).comp (snd (encPair (encList encM) encUnary) encM)
    exact (ComputableInPolyTime.ite (unary_le' hacc hlen) hlen hacc).of_enc_eq fun q => by
      simp only [encUnary_apply, Function.comp_apply, decide_eq_true_eq]
      split_ifs <;> congr 1 <;> omega
  · intro p acc m hm
    have hml := length_le_encList_of_mem encM hm
    have hm_len : m.length ≤ (encList encNat m).length := by
      clear hml hm; induction m with
      | nil => simp
      | cons a as ih =>
        simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega
    simp only [encUnary_apply, List.length_replicate, encPolyEq_eq, encM] at hml ⊢; omega

private theorem computableInPolyTime_polyScore (d : ℕ) :
    ComputableInPolyTime (polyScore d) encPolyEq encNat := by
  unfold polyScore
  have hpow := binary_two_pow.comp (unary_sub' (const d) computableInPolyTime_polyDeg)
  exact ite (listIsEmpty' (encList encNat)) (const 0) hpow

/-- `greedyPolySolver d` runs in polynomial time. -/
theorem computableInPolyTime_greedyPolySolver (d : ℕ) :
    ComputableInPolyTime (greedyPolySolver d) encPolySystem (encList encNat) := by
  have hrun : ComputableInPolyTime (greedyPolyInput d).run encPolySystem encGreedyPolyState := by
    refine (greedyPolyInput d).computableInPolyTime_run_nat (encR := encNat)
      computableInPolyTime_sysVars ?_ ?_ ?_
      (growth := fun F => 4 * (encPolySystem F).length + 8)
      (((PolyBounded.const 4).mul .self).add (.const 8)) ?_
    · -- `init`
      have hred : ComputableInPolyTime (fun p : PolySystem × PolyEq => reducePoly (sysVars p.1) p.2)
          (encPair (encList encPolyEq) encPolyEq) encPolyEq :=
        computableInPolyTime_reducePoly.comp
          ((computableInPolyTime_sysVars.comp (fst encPolySystem encPolyEq)).prod
            (snd encPolySystem encPolyEq))
      have hmap : ComputableInPolyTime (fun F : PolySystem => F.map (reducePoly (sysVars F)))
          encPolySystem encPolySystem :=
        mapWithInput (f := fun F p => reducePoly (sysVars F) p)
          (id' (encIn := encList encPolyEq)) hred
      exact encGreedyPolyState_mk_polyTime (const []) hmap
    · -- `branch`
      let encFS := encPair encPolySystem encGreedyPolyState
      let encFSV := encPair encFS encNat
      let encB := encPair encFSV encBool
      have hs : ComputableInPolyTime
          (fun p : ((PolySystem × GreedyPolyState) × ℕ) × Bool => p.1.1.2)
          encB encGreedyPolyState :=
        (snd encPolySystem encGreedyPolyState).comp ((fst encFS encNat).comp (fst encFSV encBool))
      have hv : ComputableInPolyTime
          (fun p : ((PolySystem × GreedyPolyState) × ℕ) × Bool => p.1.2) encB encNat :=
        (snd encFS encNat).comp (fst encFSV encBool)
      have hb : ComputableInPolyTime
          (fun p : ((PolySystem × GreedyPolyState) × ℕ) × Bool => p.2) encB encBool :=
        snd encFSV encBool
      have htv := ite hb (cons' hv (encGreedyPolyState_trueVars_polyTime hs))
        (encGreedyPolyState_trueVars_polyTime hs)
      have hstep : ComputableInPolyTime
          (fun q : (((PolySystem × GreedyPolyState) × ℕ) × Bool) × PolyEq =>
            substVar q.1.1.2 q.1.2 q.2)
          (encPair encB encPolyEq) encPolyEq :=
        (computableInPolyTime_substVar.comp
          (((hv.comp (fst encB encPolyEq)).prod (hb.comp (fst encB encPolyEq))).prod
            (snd encB encPolyEq))).of_enc_eq fun _ => rfl
      have hcurr : ComputableInPolyTime
          (fun p : ((PolySystem × GreedyPolyState) × ℕ) × Bool =>
            p.1.1.2.curr.map (substVar p.1.2 p.2)) encB encPolySystem :=
        mapWithInput (f := fun p q => substVar p.1.2 p.2 q)
          (encGreedyPolyState_curr_polyTime hs) hstep
      exact encGreedyPolyState_mk_polyTime htv hcurr
    · -- `estimate`
      have hlen := binary_mul'
        ((length_list_binary encPolyEq).comp (fst encPolySystem encGreedyPolyState)) (const (2 ^ d))
      have hsum := binary_sum.comp
        ((map (computableInPolyTime_polyScore d)).comp
          (encGreedyPolyState_curr_polyTime (snd encPolySystem encGreedyPolyState)))
      exact binary_sub' hlen hsum
    · -- `hgrowth`: `curr` never grows, and `trueVars` grows by at most `frame (encNat v)`!
      intro F s v b hv
      have hve : v ∈ F.flatten.flatten := mem_eraseDupsBy_eq_iff.mp hv
      obtain ⟨m, hmF, hvm⟩ := List.mem_flatten.mp hve
      obtain ⟨p, hpF, hmp⟩ := List.mem_flatten.mp hmF
      have h1 := length_le_encList_of_mem encNat hvm
      have h2 := length_le_encList_of_mem (encList encNat) hmp
      have h3 := length_le_encList_of_mem encPolyEq hpF; simp only [encPolyEq_eq] at h3
      have hcur_le := length_encPolySystem_map_substVar_le v b s.curr
      have htv_le : (encList encNat (if b then v :: s.trueVars else s.trueVars)).length ≤
          (encList encNat s.trueVars).length + 2 * (encPolySystem F).length + 2 := by
        split_ifs
        · simp only [encList_cons, List.length_append, length_frame, encPolySystem_eq,
            encPolyEq_eq]; omega
        · omega
      enc_len [encGreedyPolyState_apply, greedyPolyInput] at *
  exact encGreedyPolyState_trueVars_polyTime hrun

private theorem polyScore_le_two_pow (d : ℕ) (p : PolyEq) : polyScore d p ≤ 2 ^ d := by
  unfold polyScore; split_ifs
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le d _)

private theorem sum_map_polyScore_le (d : ℕ) (F : PolySystem) :
    (F.map (polyScore d)).sum ≤ F.length * 2 ^ d := by
  induction F with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h := polyScore_le_two_pow d p; omega

/-- Core Theorem 3.1 guarantee: `greedyPolySolver d` satisfies at least `2 ^ (-d)` times the
number of nontrivial equations in `F`. -/
theorem greedyPolySolver_countSat_ge (d : ℕ) {F : PolySystem} (hdeg : F.HasDegreeLe d) :
    ((F.countP fun p => decide ¬(reducePoly (sysVars F) p).isEmpty) : ℝ) * (2 : ℝ)⁻¹ ^ d ≤
      (F.countSat (fun v => decide (v ∈ greedyPolySolver d F)) : ℝ) := by
  let Inv : List ℕ → GreedyPolyState → Prop := fun rs s =>
    rs.Nodup ∧
    s.curr.length = F.length ∧
    (∀ p ∈ s.curr, IsCanonPoly (sysVars F) p ∧ p.HasDegreeLe d ∧
      ∀ m ∈ p, ∀ u ∈ m, u ∈ rs) ∧
    (∀ v ∈ s.trueVars, v ∉ rs) ∧
    ∀ i (hi : i < F.length) (hi' : i < s.curr.length) (σ : ℕ → Bool),
      (∀ u ∉ rs, σ u = decide (u ∈ s.trueVars)) →
      PolyEq.eval σ (s.curr[i]'hi') = PolyEq.eval σ (F[i]'hi)
  have hinv_init : Inv (sysVars F) ((greedyPolyInput d).init F) := by
    refine ⟨nodup_sysVars F, by simp [greedyPolyInput], ?_, by simp [greedyPolyInput], ?_⟩
    · intro p hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      refine ⟨isCanonPoly_reducePoly _ _,
        polyDeg_reducePoly_le (nodup_sysVars F) (hdeg p₀ hp₀), fun m hm u hu => ?_⟩
      obtain ⟨m₀, _, rfl⟩ := List.mem_map.mp (mem_cancelDups_iff.mp hm).1
      exact (canonMon_mem_iff.mp hu).1
    · intro i hi hi' σ _
      simp only [greedyPolyInput, List.getElem_map]
      exact PolyEq.eval_reducePoly
        (fun m hm u hu => mem_sysVars_of_mem (List.getElem_mem hi) hm hu) σ
  have hinv_branch : ∀ v rs s b, Inv (v :: rs) s →
      Inv rs ((greedyPolyInput d).branch F v b s) := by
    intro v rs s b ⟨hnd, hlen, hcur, htv_disj, heval⟩
    rw [List.nodup_cons] at hnd
    refine ⟨hnd.2, by simp [greedyPolyInput, hlen], ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hcan, hpd, hvars⟩ := hcur p₀ hp₀
      obtain ⟨hcan', hv_not⟩ := isCanonPoly_substVar hcan v b
      refine ⟨hcan', substVar_hasDegreeLe hpd v b, fun m hm u hu => ?_⟩
      have hu_ne : u ≠ v := fun h => hv_not m hm (h ▸ hu)
      have hu_in : u ∈ v :: rs := by
        cases b
        · exact hvars m (List.mem_filter.mp hm).1 u hu
        · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp (mem_cancelDups_iff.mp hm).1
          exact hvars m₀ hm₀ u (List.mem_filter.mp hu).1
      exact (List.mem_cons.mp hu_in).resolve_left hu_ne
    · intro u hu
      dsimp only [greedyPolyInput] at hu
      split_ifs at hu
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact hnd.1
        · exact fun h => htv_disj u hu' (List.mem_cons_of_mem v h)
      · exact fun h => htv_disj u hu (List.mem_cons_of_mem v h)
    · intro i hi hi' σ hσ
      simp only [greedyPolyInput, List.getElem_map]
      rw [PolyEq.eval_substVar]
      have hsv : σ v = b := by
        have hv1 := hσ v hnd.1
        dsimp only [greedyPolyInput] at hv1
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hv1
          have hv_not : v ∉ s.trueVars := fun h => htv_disj v h List.mem_cons_self
          simpa [hv_not] using hv1
        · simp only [↓reduceIte, List.mem_cons, true_or, decide_true] at hv1; exact hv1
      have hupd : Function.update σ v b = σ := by
        funext u; by_cases hu : u = v <;> simp [hu, hsv]
      rw [hupd]
      refine heval i hi (by omega) σ fun u hu => ?_
      have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
      have hu_rs : u ∉ rs := fun h => hu (List.mem_cons_of_mem v h)
      have h1 := hσ u hu_rs
      dsimp only [greedyPolyInput] at h1
      cases b <;> simpa [huv] using h1
  have hmin : ∀ v rs s, Inv (v :: rs) s →
      min ((greedyPolyInput d).estimate F ((greedyPolyInput d).branch F v true s))
        ((greedyPolyInput d).estimate F ((greedyPolyInput d).branch F v false s)) ≤
        (greedyPolyInput d).estimate F s := by
    intro v rs s ⟨_, hlen, hcur, _, _⟩
    refine min_le_of_add_le_two_nsmul ?_
    rw [two_nsmul]
    simp only [greedyPolyInput]
    have hsum_le : ∀ l : PolySystem, (∀ p ∈ l, IsCanonPoly (sysVars F) p ∧ p.HasDegreeLe d) →
        2 * (l.map (polyScore d)).sum ≤
          ((l.map (substVar v true)).map (polyScore d)).sum +
          ((l.map (substVar v false)).map (polyScore d)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        have hp := hl p List.mem_cons_self
        have hstep := two_mul_polyScore_le_add_substVar (nodup_sysVars F) hp.1 hp.2 v
        have hrest := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
        omega
    have havg := hsum_le s.curr fun p hp => ⟨(hcur p hp).1, (hcur p hp).2.1⟩
    have hb0 := sum_map_polyScore_le d s.curr
    have hb1 := sum_map_polyScore_le d (s.curr.map (substVar v true))
    have hb2 := sum_map_polyScore_le d (s.curr.map (substVar v false))
    simp only [List.length_map, hlen] at hb0 hb1 hb2
    omega
  obtain ⟨hinv_end, hest_le⟩ := Cslib.PessimisticEstimator.greedy_spec
    ((greedyPolyInput d).branch F) ((greedyPolyInput d).estimate F) Inv
    hinv_branch hmin (sysVars F) ((greedyPolyInput d).init F) hinv_init
  obtain ⟨_, hlen_end, hcur_end, _, heval_end⟩ := hinv_end
  set sEnd := (greedyPolyInput d).run F
  have hlen_sEnd : sEnd.curr.length = F.length := hlen_end
  let σ : ℕ → Bool := fun v => decide (v ∈ sEnd.trueVars)
  -- At termination, every residual equation `p ∈ sEnd.curr` has no variables, so
  -- `polyScore d p = if PolyEq.eval σ p then 2 ^ d else 0`.
  have hscore_end : ∀ i (hi : i < F.length) (hi' : i < sEnd.curr.length),
      polyScore d (sEnd.curr[i]'hi') = if PolyEq.eval σ (F[i]'hi) then 2 ^ d else 0 := by
    intro i hi hi'
    obtain ⟨hcan, _, hvars⟩ := hcur_end _ (List.getElem_mem _)
    have hev : PolyEq.eval σ (sEnd.curr[i]'hi') = PolyEq.eval σ (F[i]'hi) :=
      heval_end i hi hi' σ (fun _ _ => rfl)
    rw [← hev]
    have hall_nil : ∀ m ∈ sEnd.curr[i]'hi', m = [] := fun m hm =>
      List.eq_nil_iff_forall_not_mem.mpr fun u hu => by simpa using hvars m hm u hu
    cases hpi : sEnd.curr[i]'hi' with
    | nil => simp [polyScore]
    | cons m ms =>
      have hm_nil : m = [] := hall_nil m (by rw [hpi]; exact List.mem_cons_self)
      have hms_nil : ms = [] := by
        cases ms with
        | nil => rfl
        | cons m' ms' =>
          have hnd : (sEnd.curr[i]'hi').Nodup := hcan.1
          rw [hpi, List.nodup_cons] at hnd
          exact (hnd.1 (by simp [hm_nil, hall_nil m' (by rw [hpi]; simp)])).elim
      subst hm_nil hms_nil; simp [polyScore, polyDeg]
  have hsum_end : (sEnd.curr.map (polyScore d)).sum = F.countSat σ * 2 ^ d := by
    have h1 : ∀ (l₁ l₂ : PolySystem), l₁.length = l₂.length →
        (∀ i (hi : i < l₂.length) (hi' : i < l₁.length), polyScore d (l₁[i]'hi') =
          if PolyEq.eval σ (l₂[i]'hi) then 2 ^ d else 0) →
        (l₁.map (polyScore d)).sum = l₂.countSat σ * 2 ^ d := by
      intro l₁ l₂; induction l₁ generalizing l₂ with
      | nil => intro hl _; cases l₂ <;> simp_all [PolySystem.countSat_eq_countP]
      | cons a as ih =>
        intro hl hmatch; cases l₂ with
        | nil => simp at hl
        | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          have h0 := hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          have hrest := ih bs hl fun i hi hi' => by
            simpa using hmatch (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
          simp only [List.map_cons, List.sum_cons, h0, hrest, PolySystem.countSat_eq_countP,
            List.countP_cons]
          by_cases hb : PolyEq.eval σ b = true <;> simp [hb, Nat.add_mul, add_comm]
    exact h1 sEnd.curr F hlen_sEnd hscore_end
  have hsum_init : (F.countP fun p => decide ¬(reducePoly (sysVars F) p).isEmpty) ≤
      (((greedyPolyInput d).init F).curr.map (polyScore d)).sum := by
    simp only [greedyPolyInput]
    have h2 : ∀ (l : PolySystem) (vs : List ℕ),
        (l.countP fun q => decide ¬(reducePoly vs q).isEmpty) ≤
          ((l.map (reducePoly vs)).map (polyScore d)).sum := by
      intro l vs; induction l with
      | nil => simp
      | cons q qs ihq =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons]
        have hq : (if decide ¬(reducePoly vs q).isEmpty then 1 else 0) ≤
            polyScore d (reducePoly vs q) := by
          unfold polyScore; cases (reducePoly vs q).isEmpty
          · simp only [Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte]
            exact Nat.one_le_two_pow
          · simp
        omega
    exact h2 F (sysVars F)
  have hb_init := sum_map_polyScore_le d ((greedyPolyInput d).init F).curr
  have hb_end := sum_map_polyScore_le d sEnd.curr
  have hest_le' : (greedyPolyInput d).estimate F sEnd ≤
      (greedyPolyInput d).estimate F ((greedyPolyInput d).init F) := hest_le
  simp only [greedyPolyInput, List.length_map, hlen_sEnd] at hest_le' hb_init hb_end hsum_init
  have hnat : (F.countP fun p => decide ¬(reducePoly (sysVars F) p).isEmpty) ≤
      F.countSat σ * 2 ^ d := by
    rw [hsum_end] at hest_le' hb_end
    omega
  have hreal : ((F.countP fun p => decide ¬(reducePoly (sysVars F) p).isEmpty) : ℝ) ≤
      (F.countSat σ : ℝ) * (2 : ℝ) ^ d := by
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpow_pos]
  exact hreal

/-- **Theorem 3.1 (Håstad, Section 3)**: given any system `F` of `m` nontrivial polynomial
equations of degree at most `d` over $\mathrm{GF}[2]$, the deterministic polynomial-time
algorithm `greedyPolySolver d` finds an assignment satisfying at least `m * 2 ^ (-d)` equations. -/
theorem theorem_3_1 (d : ℕ) :
    ComputableInPolyTime (greedyPolySolver d) encPolySystem (encList encNat) ∧
    ∀ F : PolySystem, F.HasDegreeLe d →
      (∀ p ∈ F, p.Nontrivial) →
      (F.length : ℝ) * (2 : ℝ)⁻¹ ^ d ≤
        (F.countSat (fun v => decide (v ∈ greedyPolySolver d F)) : ℝ) := by
  refine ⟨computableInPolyTime_greedyPolySolver d, fun F hdeg hnt => ?_⟩
  have hcount : (F.countP fun p => decide ¬(reducePoly (sysVars F) p).isEmpty) = F.length := by
    rw [List.countP_eq_length]
    intro p hp
    simp only [decide_eq_true_eq, List.isEmpty_iff]
    change reducePoly (sysVars F) p ≠ []
    rw [← isCanonPoly_nontrivial_iff (nodup_sysVars F) (isCanonPoly_reducePoly (sysVars F) p)]
    obtain ⟨σ, hσ⟩ := hnt p hp
    exact ⟨σ, by rwa [PolyEq.eval_reducePoly (fun m hm u hu => mem_sysVars_of_mem hp hm hu)]⟩
  simpa only [hcount] using greedyPolySolver_countSat_ge d hdeg

/-- **Theorem 3.1 (arbitrary-system $2^{-d}$-approximation)**: on any degree-$\le d$ system `F`
(even containing unsatisfiable `0 = 1` equations), `greedyPolySolver d` achieves satisfaction
count at least `2 ^ (-d) * optVal F * F.length`. -/
theorem theorem_3_1_optVal (d : ℕ) :
    ComputableInPolyTime (greedyPolySolver d) encPolySystem (encList encNat) ∧
    ∀ F : PolySystem, F.HasDegreeLe d →
      (2 : ℝ)⁻¹ ^ d * F.optVal * (F.length : ℝ) ≤
        (F.countSat (fun v => decide (v ∈ greedyPolySolver d F)) : ℝ) := by
  refine ⟨computableInPolyTime_greedyPolySolver d, fun F hdeg => ?_⟩
  by_cases hnil : F = []
  · subst hnil; simp [PolySystem.countSat_eq_countP]
  have hpos : 0 < F.length := List.length_pos_of_ne_nil hnil
  obtain ⟨σopt, hopt⟩ := F.exists_countSat_div_eq_optVal hpos
  have hle_count : F.countSat σopt ≤
      F.countP (fun p => decide ¬(reducePoly (sysVars F) p).isEmpty) := by
    rw [PolySystem.countSat_eq_countP]
    refine List.countP_mono_left fun p hp hev => ?_
    simp only [decide_eq_true_eq, List.isEmpty_iff]
    change reducePoly (sysVars F) p ≠ []
    rw [← isCanonPoly_nontrivial_iff (nodup_sysVars F) (isCanonPoly_reducePoly (sysVars F) p)]
    exact ⟨σopt, by rwa [PolyEq.eval_reducePoly (fun m hm u hu => mem_sysVars_of_mem hp hm hu)]⟩
  have hge := greedyPolySolver_countSat_ge d hdeg
  have hopt_mul : F.optVal * (F.length : ℝ) = (F.countSat σopt : ℝ) := by
    rw [← hopt, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hpos.ne')]
  have hcast : (F.countSat σopt : ℝ) ≤
      (F.countP fun p => decide ¬(reducePoly (sysVars F) p).isEmpty : ℝ) := by
    exact_mod_cast hle_count
  calc (2 : ℝ)⁻¹ ^ d * F.optVal * (F.length : ℝ)
      = (F.countSat σopt : ℝ) * (2 : ℝ)⁻¹ ^ d := by rw [mul_assoc, hopt_mul, mul_comm]
    _ ≤ ((F.countP fun p => decide ¬(reducePoly (sysVars F) p).isEmpty) : ℝ) * (2 : ℝ)⁻¹ ^ d :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
    _ ≤ (F.countSat (fun v => decide (v ∈ greedyPolySolver d F)) : ℝ) := hge

/-! ### Theorem 3.2: NP-hardness of approximating `MAX-d-EQ` beyond $2^{-d}$ -/

/-- Convert a linear parity constraint `∑_{v ∈ scope} x_v = rel` into a degree-`≤ 1` polynomial
equation `A(x) = 1` (eq. 3.1). -/
@[expose] def linToPolyEq (c : Constraint Bool ℕ) : PolyEq :=
  if c.rel then c.scope.map fun v => [v]
  else [] :: c.scope.map fun v => [v]

/-- Formal product of two polynomials over $\mathrm{GF}[2]$. -/
@[expose] def polyMul (p q : PolyEq) : PolyEq :=
  p.flatMap fun m₁ => q.map fun m₂ => m₁ ++ m₂

/-- `d`-fold Cartesian product of polynomial equations (all `d`-wise products of equations in
`F`). -/
@[expose] def polyPowSys : ℕ → PolySystem → PolySystem
  | 0, _ => [[[]]]
  | k + 1, F => F.flatMap fun p => (polyPowSys k F).map fun q => polyMul p q

/-- Theorem 3.2 reduction from `CSP Bool ℕ` parity systems to `PolySystem` of degree `≤ d`.
Maps the empty system to a single trivially satisfied equation `1 = 1`. -/
@[expose] def prodReduce (d : ℕ) (F : CSP Bool ℕ) : PolySystem :=
  if F.isEmpty then [[[]]] else polyPowSys d (F.map linToPolyEq)

theorem PolyEq.eval_linToPolyEq (c : Constraint Bool ℕ) (σ : ℕ → Bool) :
    PolyEq.eval σ (linToPolyEq c) = Constraint.eval CSP.paritySem σ c := by
  have hmap : ∀ l : List ℕ, PolyEq.eval σ (l.map fun v => [v]) =
    (l.map σ).foldl Bool.xor false := by
    intro l
    have hfold : ∀ (ls : List Bool) (init : Bool),
        ls.foldl Bool.xor init = (init ^^ ls.sum) := by
      intro ls; induction ls with
      | nil => intro init; simp [Bool.zero_eq_false]
      | cons a as ih =>
        intro init; simp only [List.foldl_cons, List.sum_cons, ih, Bool.add_eq_xor, Bool.xor_assoc]
    rw [hfold]
    simp only [Bool.false_xor]
    induction l with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons, PolyEq.eval_cons, Monomial.eval_cons, Monomial.eval_nil,
        Bool.and_true, List.sum_cons, Bool.add_eq_xor, ih]
  simp only [linToPolyEq, Constraint.eval, CSP.paritySem]
  cases hrel : c.rel
  · simp only [Bool.false_eq_true, ↓reduceIte, PolyEq.eval_cons, Monomial.eval_nil, hmap]
    cases (c.scope.map σ).foldl Bool.xor false <;> rfl
  · simp only [↓reduceIte, hmap]
    cases (c.scope.map σ).foldl Bool.xor false <;> rfl

theorem linToPolyEq_hasDegreeLe_one (c : Constraint Bool ℕ) : (linToPolyEq c).HasDegreeLe 1 := by
  intro m hm
  unfold linToPolyEq at hm
  split_ifs at hm
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm; simp
  · rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm'; simp

theorem PolyEq.eval_polyMul (p q : PolyEq) (σ : ℕ → Bool) :
    PolyEq.eval σ (polyMul p q) = (PolyEq.eval σ p && PolyEq.eval σ q) := by
  induction p with
  | nil => simp [polyMul]
  | cons m ps ih =>
    simp only [polyMul, List.flatMap_cons, PolyEq.eval_append, PolyEq.eval_cons] at ih ⊢
    rw [ih]
    have hrow : PolyEq.eval σ (q.map fun m₂ => m ++ m₂) =
        (Monomial.eval σ m && PolyEq.eval σ q) := by
      clear ih
      induction q with
      | nil => simp
      | cons m₂ qs ihq =>
        simp only [List.map_cons, PolyEq.eval_cons, Monomial.eval_append]
        rw [ihq]
        cases Monomial.eval σ m <;> cases Monomial.eval σ m₂ <;> cases PolyEq.eval σ qs <;> rfl
    rw [hrow]
    cases Monomial.eval σ m <;> cases PolyEq.eval σ ps <;> cases PolyEq.eval σ q <;> rfl

theorem polyMul_hasDegreeLe {d₁ d₂ : ℕ} {p q : PolyEq}
    (hp : p.HasDegreeLe d₁) (hq : q.HasDegreeLe d₂) :
    (polyMul p q).HasDegreeLe (d₁ + d₂) := by
  intro m hm
  obtain ⟨m₁, hm₁, hm'⟩ := List.mem_flatMap.mp hm
  obtain ⟨m₂, hm₂, rfl⟩ := List.mem_map.mp hm'
  rw [List.length_append]
  exact Nat.add_le_add (hp m₁ hm₁) (hq m₂ hm₂)

theorem length_polyPowSys (d : ℕ) (F : PolySystem) :
    (polyPowSys d F).length = F.length ^ d := by
  induction d with
  | zero => simp [polyPowSys]
  | succ k ih =>
    simp only [polyPowSys, List.length_flatMap, List.length_map,
      ih, List.map_const', List.sum_replicate, smul_eq_mul, pow_succ']

theorem polyPowSys_hasDegreeLe (d : ℕ) {F : PolySystem} (hF : F.HasDegreeLe 1) :
    (polyPowSys d F).HasDegreeLe d := by
  induction d with
  | zero =>
    intro p hp m hm
    simp only [polyPowSys, List.mem_singleton] at hp
    subst hp
    simp only [List.mem_singleton] at hm
    subst hm; simp
  | succ k ih =>
    intro p hp
    obtain ⟨p₁, hp₁, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hp'
    rw [Nat.add_comm]
    exact polyMul_hasDegreeLe (hF p₁ hp₁) (ih p₂ hp₂)

theorem countSat_polyPowSys (d : ℕ) (F : PolySystem) (σ : ℕ → Bool) :
    (polyPowSys d F).countSat σ = (F.countSat σ) ^ d := by
  induction d with
  | zero => simp [polyPowSys, PolySystem.countSat_eq_countP]
  | succ k ih =>
    simp only [polyPowSys, PolySystem.countSat_eq_countP, List.countP_flatMap, Function.comp_def,
      List.countP_map, pow_succ']
    have hrow (p : PolyEq) :
        (polyPowSys k F).countP (fun q => PolyEq.eval σ (polyMul p q)) =
          if PolyEq.eval σ p then (F.countSat σ) ^ k else 0 := by
      simp_rw [PolyEq.eval_polyMul]
      cases PolyEq.eval σ p
      · simp
      · simpa [PolySystem.countSat_eq_countP] using ih
    simp_rw [hrow]
    have hsum_ite : ∀ (l : PolySystem) (c : ℕ),
        (l.map fun p => if PolyEq.eval σ p then c else 0).sum = l.countSat σ * c := by
      intro l c
      induction l with
      | nil => simp [PolySystem.countSat_eq_countP]
      | cons p ps ihp =>
        simp only [List.map_cons, List.sum_cons, PolySystem.countSat_eq_countP,
          List.countP_cons] at ihp ⊢
        cases PolyEq.eval σ p <;> simp [ihp, Nat.add_mul, add_comm]
    exact hsum_ite F ((F.countSat σ) ^ k)

private theorem computableInPolyTime_linToPolyEq :
    ComputableInPolyTime linToPolyEq (encConstraint encBool encNat) encPolyEq := by
  have hscope : ComputableInPolyTime (fun c : Constraint Bool ℕ => c.scope)
      (encConstraint encBool encNat) (encList encNat) := by
    unfold encConstraint; fun_prop
  have hrel : ComputableInPolyTime (fun c : Constraint Bool ℕ => c.rel)
      (encConstraint encBool encNat) encBool := by
    unfold encConstraint; fun_prop
  have hsingle : ComputableInPolyTime (fun c : Constraint Bool ℕ => c.scope.map fun v => [v])
      (encConstraint encBool encNat) encPolyEq :=
    mapWithInput hscope (cons' (snd _ _) (const []))
  exact ComputableInPolyTime.ite hrel hsingle (cons' (const []) hsingle)

/-- `polyMul` runs in polynomial time. -/
theorem computableInPolyTime_polyMul :
    ComputableInPolyTime (fun p : PolyEq × PolyEq => polyMul p.1 p.2)
      (encPair encPolyEq encPolyEq) encPolyEq := by
  unfold polyMul
  refine flatMapWithInput (fst _ _) ?_
  exact mapWithInput ((snd encPolyEq encPolyEq).comp (fst _ _))
    (listAppend' ((snd _ _).comp (fst _ _)) (snd _ _))

private theorem computableInPolyTime_polyPowSys (d : ℕ) :
    ComputableInPolyTime (polyPowSys d) encPolySystem encPolySystem := by
  induction d with
  | zero => exact const [[[]]]
  | succ k ih =>
    refine flatMapWithInput id' (mapWithInput (ih.comp (fst _ _))
      (computableInPolyTime_polyMul.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))))

/-- `prodReduce d` is polynomial-time for every fixed `d`. -/
theorem computableInPolyTime_prodReduce (d : ℕ) :
    ComputableInPolyTime (prodReduce d) (encCSP encBool encNat) encPolySystem := by
  unfold prodReduce
  exact ite (listIsEmpty' (encConstraint encBool encNat)) (const [[[]]])
    ((computableInPolyTime_polyPowSys d).comp (map computableInPolyTime_linToPolyEq))

/-- Reduction from `GapExactThreeLin c s` to `GapMaxDEq d (c ^ d) (s ^ d)`. -/
theorem polyTimeReducible_GapExactThreeLin_GapMaxDEq {d : ℕ} (hd : 1 ≤ d)
    {c s : ℝ} (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1) :
    PromiseProblem.PolyTimeReducible (encCSP encBool encNat) encPolySystem
      (GapExactThreeLin c s) (GapMaxDEq d (c ^ d) (s ^ d)) := by
  have hpow_lt : s ^ d < c ^ d := pow_lt_pow_left₀ hsc hs0 (by omega)
  refine ⟨prodReduce d, computableInPolyTime_prodReduce d, fun F hF => ?_, fun F hF => ?_⟩
  · rw [mem_yes_GapExactThreeLin] at hF
    rw [mem_yes_GapMaxDEq]
    by_cases hnil : F = []
    · subst hnil
      refine ⟨fun p hp m hm => by
        simp only [prodReduce, List.isEmpty_nil, ↓reduceIte, List.mem_singleton] at hp
        subst hp; simp only [List.mem_singleton] at hm; subst hm; simp, ?_⟩
      have h1 : (prodReduce d []).optVal = 1 :=
        (PolySystem.optVal_eq_one_iff _).mpr ⟨fun _ => false, by simp [prodReduce]⟩
      rw [h1]; exact pow_le_one₀ (by linarith) hc1
    · have hne : F.isEmpty = false := List.isEmpty_eq_false_iff.mpr hnil
      have hpos : 0 < F.length := List.length_pos_of_ne_nil hnil
      refine ⟨(by
        simp only [prodReduce, hne, Bool.false_eq_true, ↓reduceIte]
        exact polyPowSys_hasDegreeLe d fun p hp => by
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact linToPolyEq_hasDegreeLe_one e), ?_⟩
      obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
      have hsat_eq : (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) / F.length =
          1 - F.unsatVal CSP.paritySem := by
        have hsplit : F.countP (Constraint.eval CSP.paritySem σ) +
            F.countP (fun e => !Constraint.eval CSP.paritySem σ e) = F.length :=
          (List.length_eq_countP_add_countP _ (l := F)).symm
        have hadd : (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) / F.length +
            (F.countP (fun e => !Constraint.eval CSP.paritySem σ e) : ℝ) / F.length = 1 := by
          rw [← add_div, ← Nat.cast_add, hsplit, div_self (Nat.cast_ne_zero.mpr hpos.ne')]
        linarith
      have hcs : PolySystem.countSat (F.map linToPolyEq) σ =
          F.countP (Constraint.eval CSP.paritySem σ) := by
        rw [PolySystem.countSat_eq_countP, List.countP_map]
        exact List.countP_congr fun e _ => by simp [PolyEq.eval_linToPolyEq]
      have hpos_out : 0 < (prodReduce d F).length := by
        simp only [prodReduce, hne, Bool.false_eq_true, ↓reduceIte, length_polyPowSys,
          List.length_map]; exact pow_pos hpos d
      refine le_trans ?_ ((prodReduce d F).countSat_div_le_optVal hpos_out σ)
      simp only [prodReduce, hne, Bool.false_eq_true, ↓reduceIte, countSat_polyPowSys,
        length_polyPowSys, List.length_map, hcs, Nat.cast_pow, ← div_pow, hsat_eq]
      exact pow_le_pow_left₀ (by linarith) hF.2 d
  · rw [mem_no_GapExactThreeLin hsc] at hF; rw [mem_no_GapMaxDEq hpow_lt]
    have hnil : F ≠ [] := fun h0 => by
      subst h0; simp only [CSP.unsatVal_nil, sub_zero] at hF; linarith
    have hne : F.isEmpty = false := List.isEmpty_eq_false_iff.mpr hnil
    have hpos : 0 < F.length := List.length_pos_of_ne_nil hnil
    have hpos_out : 0 < (prodReduce d F).length := by
      simp only [prodReduce, hne, Bool.false_eq_true, ↓reduceIte, length_polyPowSys,
        List.length_map]; exact pow_pos hpos d
    refine ⟨(by
      simp only [prodReduce, hne, Bool.false_eq_true, ↓reduceIte]
      exact polyPowSys_hasDegreeLe d fun p hp => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp; exact linToPolyEq_hasDegreeLe_one e),
      (PolySystem.optVal_le_iff hpos_out).mpr fun σ => ?_⟩
    have hcs : PolySystem.countSat (F.map linToPolyEq) σ =
        F.countP (Constraint.eval CSP.paritySem σ) := by
      rw [PolySystem.countSat_eq_countP, List.countP_map]
      exact List.countP_congr fun e _ => by simp [PolyEq.eval_linToPolyEq]
    have hsat_le : (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) / F.length ≤ s := by
      have hsplit : F.countP (Constraint.eval CSP.paritySem σ) +
          F.countP (fun e => !Constraint.eval CSP.paritySem σ e) = F.length :=
        (List.length_eq_countP_add_countP _ (l := F)).symm
      have hadd : (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) / F.length +
          (F.countP (fun e => !Constraint.eval CSP.paritySem σ e) : ℝ) / F.length = 1 := by
        rw [← add_div, ← Nat.cast_add, hsplit, div_self (Nat.cast_ne_zero.mpr hpos.ne')]
      linarith [CSP.unsatVal_le CSP.paritySem F σ]
    simp only [prodReduce, hne, Bool.false_eq_true, ↓reduceIte, countSat_polyPowSys,
      length_polyPowSys, List.length_map, hcs, Nat.cast_pow, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hsat_le d

/-- **Theorem 3.2 (gap NP-hardness form)**: for every `d ≥ 1` and `δ, ε > 0` with
`1 / 2 + ε < 1 - δ`, `GapMaxDEq d ((1 - δ) ^ d) ((1 / 2 + ε) ^ d)` is NP-hard. -/
theorem gapMaxDEq_npHard {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (h : 1 / 2 + ε < 1 - δ) :
    PromiseProblem.NPHard encPolySystem (GapMaxDEq d ((1 - δ) ^ d) ((1 / 2 + ε) ^ d)) :=
  (GapExactThreeLin_npHard hδ hε h).trans
    (polyTimeReducible_GapExactThreeLin_GapMaxDEq hd (by linarith) h (by linarith))

/-- Evaluating a `PolySystem`'s satisfied equation count on an explicit true-variable list is
polynomial-time. -/
theorem computableInPolyTime_polySystem_countSat :
    ComputableInPolyTime
      (fun p : PolySystem × List ℕ => p.1.countSat fun v => decide (v ∈ p.2))
      (encPair encPolySystem (encList encNat)) encNat := by
  have hevalMon : ComputableInPolyTime
      (fun q : List ℕ × Monomial => Monomial.eval (fun v => decide (v ∈ q.1)) q.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
    simp_rw [Monomial.eval_eq_all]
    let encIn := encPair (encList encNat) (encList encNat)
    refine allWithInput (snd (encList encNat) (encList encNat)) <| (anyWithInput
      (test := fun q u => decide (q.2 = u))
      ((fst (encList encNat) (encList encNat)).comp (fst encIn encNat))
      (decide_eq' ((snd encIn encNat).comp (fst (encPair encIn encNat) encNat))
        (snd (encPair encIn encNat) encNat))).of_enc_eq fun q => congrArg encBool <|
      Bool.eq_iff_iff.mpr <| by
        simp only [List.any_eq_true, decide_eq_true_eq]
        exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hu, h⟩ => h ▸ hu⟩
  have hevalPoly : ComputableInPolyTime
      (fun q : List ℕ × PolyEq => PolyEq.eval (fun v => decide (v ∈ q.1)) q.2)
      (encPair (encList encNat) encPolyEq) encBool := by
    let eM := encList encNat
    have hfold : ComputableInPolyTime
        (fun q : List ℕ × List Monomial =>
          q.2.foldl (fun b m => b ^^ Monomial.eval (fun v => decide (v ∈ q.1)) m) false)
        (encPair (encList encNat) (encList eM)) encBool := by
      refine foldlWithInput_of_bounded_growth (encA := eM) (encB := encBool) (encL := encList eM)
        (const false) ⟨snd (encList encNat) (encList eM), ?_, inferInstance, inferInstance⟩
        (growth := fun _ => 0) ⟨.const 0, fun _ _ _ _ => by simp⟩
      let encQ := encPair (encList encNat) (encList eM)
      let encQB := encPair encQ encBool
      have hm := hevalMon.comp (((fst (encList encNat) (encList eM)).comp
        ((fst encQ encBool).comp (fst encQB eM))).prod (snd encQB eM))
      exact (ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 ^^ p.2) :
        ComputableInPolyTime _ (encPair encBool encBool) encBool).comp
          (((snd encQ encBool).comp (fst encQB eM)).prod hm)
    exact hfold.of_enc_eq fun q => by
      simp only [encBool_apply, PolyEq.eval_eq_sum_map]
      have haux (l : PolyEq) (init : Bool) :
          l.foldl (fun b m => b ^^ Monomial.eval (fun v => decide (v ∈ q.1)) m) init =
            (init ^^ (l.map (Monomial.eval fun v => decide (v ∈ q.1))).sum) := by
        induction l generalizing init with
        | nil => simp [Bool.zero_eq_false]
        | cons m ms ih => simp [ih, Bool.add_eq_xor]
      rw [haux, Bool.false_xor]
  simp_rw [PolySystem.countSat_eq_countP]
  exact unary_to_binary.comp (countPWithInput (fst _ _)
    (hevalPoly.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))))

/-- **Theorem 3.2 (Håstad, Section 3)**: for every $d \ge 1$ and every $\rho > 2^{-d}$, any
polynomial-time $\rho$-approximation algorithm for `MAX-d-EQ` implies `P = NP`. -/
theorem theorem_3_2 {d : ℕ} (hd : 1 ≤ d) {A : PolySystem → List ℕ} {ρ : ℝ}
    (hρ : (2 : ℝ)⁻¹ ^ d < ρ)
    (hA : ComputableInPolyTime A encPolySystem (encList encNat))
    (happrox : ∀ F : PolySystem, F.HasDegreeLe d →
      ρ * F.optVal * (F.length : ℝ) ≤
        (F.countSat (fun v => decide (v ∈ A F)) : ℝ))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  have hratio_lim : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ((1 / 2 + δ) / (1 - δ)) ^ d < ρ := by
    have hcont : ContinuousAt (fun t : ℝ => ((1 / 2 + t) / (1 - t)) ^ d) 0 :=
      ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)).pow d
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (gt_mem_nhds (by simpa [one_div] using hρ)))
    refine ⟨min (r / 2) (1 / 8), by positivity, by linarith [min_le_right (r / 2) (1 / 8)], ?_⟩
    exact hball <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith [min_le_left (r / 2) (1 / 8)]
  obtain ⟨δ, hδ0, hδ4, hrat⟩ := hratio_lim
  have hgap_lin : 1 / 2 + δ < 1 - δ := by linarith
  have hs_lt_ρc : (1 / 2 + δ) ^ d < ρ * (1 - δ) ^ d := by
    rwa [div_pow, div_lt_iff₀ (pow_pos (by linarith : (0 : ℝ) < 1 - δ) d)] at hrat
  have hgap : (1 / 2 + δ) ^ d < (1 - δ) ^ d := pow_lt_pow_left₀ hgap_lin (by linarith) (by omega)
  obtain ⟨q, hsq, hqρc⟩ := exists_rat_btwn hs_lt_ρc
  set a := q.num.toNat; set b := q.den
  have hb : (0 : ℝ) < b := by exact_mod_cast q.den_pos
  have hab : (q : ℝ) = a / b := by
    have hnum : (a : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2
      (by exact_mod_cast ((by positivity : (0 : ℝ) ≤ (1 / 2 + δ) ^ d).trans_lt hsq).le))
    rw [Rat.cast_def, ← hnum, Int.cast_natCast]
  let dec : PolySystem → Bool := fun F =>
    decide (a * F.length ≤ b * F.countSat (fun v => decide (v ∈ A F)))
  have hdec_pt : ComputableInPolyTime dec encPolySystem encBool :=
    binary_le' (binary_mul' (const a) (length_list_binary encPolyEq))
      (binary_mul' (const b) (computableInPolyTime_polySystem_countSat.comp (id'.prod hA)))
  have hiff (F : PolySystem) : a * F.length ≤ b * F.countSat (fun v => decide (v ∈ A F)) ↔
      (q : ℝ) * F.length ≤ (F.countSat (fun v => decide (v ∈ A F)) : ℝ) := by
    rw [hab, div_mul_eq_mul_div, div_le_iff₀ hb, ← @Nat.cast_le ℝ]; push_cast
    constructor <;> intro h <;> nlinarith
  have hmem : GapMaxDEq d ((1 - δ) ^ d) ((1 / 2 + δ) ^ d) ∈ PromiseP encPolySystem := by
    refine mem_PromiseP_iff.mpr ⟨dec, hdec_pt, fun F hF => ?_, fun F hF => ?_⟩
    · rw [mem_yes_GapMaxDEq] at hF
      have hρ0 : 0 ≤ ρ := by linarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d)]
      exact decide_eq_true <| (hiff F).mpr <| (mul_le_mul_of_nonneg_right
        (hqρc.le.trans (mul_le_mul_of_nonneg_left hF.2 hρ0)) (Nat.cast_nonneg _)).trans
        (happrox F hF.1)
    · rw [mem_no_GapMaxDEq hgap] at hF
      refine decide_eq_false fun h => ?_
      have hne : F ≠ [] := fun h0 => by
        subst h0; simp only [PolySystem.optVal_nil] at hF
        linarith [pow_lt_one₀ (by linarith : (0 : ℝ) ≤ 1 / 2 + δ) (by linarith) (by omega : d ≠ 0)]
      have hpos : (0 : ℝ) < F.length := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
      have hsat_le := (PolySystem.optVal_le_iff (List.length_pos_of_ne_nil hne)).mp hF.2
        (fun v => decide (v ∈ A F))
      rw [div_le_iff₀ hpos] at hsat_le; nlinarith [(hiff F).mp h]
  exact (gapMaxDEq_npHard hd hδ0 hδ0 hgap_lin).P_eq_NP_of_mem_PromiseP hmem enc

end Papers.toc_v009a027
