module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Zeev Dvir, Elad Verbin,
   Amir Yehudayoff, "Pseudorandomness for Width-2 Branching Programs", toc-v009a007, DOI:
   https://doi.org/10.4086/toc.2013.v009a007. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v009a007.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fooling Width-2 Branching Programs (Section 2: Theorems 2.1 and 1.1)

Formalizes Section 2 of *Pseudorandomness for Width-2 Branching Programs* (Bogdanov–Dvir–Verbin–
Yehudayoff, *Theory of Computing* 9(7), 2013):

* **Theorem 2.1** (`theorem_2_1`): every Boolean function `f` computed by a `(k, t, n)`-2BP
  (`t ≥ 1`) admits a real linear combination `(-1)^f(x) = ∑ᵢ αᵢ (-1)^{gᵢ(x)}` where each `gᵢ`
  has `𝔽₂`-degree at most `k` and `∑ᵢ |αᵢ| ≤ t`.
* **Theorem 1.1** (`theorem_1_1` and `isEpsPseudorandom_width2BPClass_of_f2PolyClass`): any
  `ε`-PRG (or `ε`-pseudorandom distribution) against degree-`k` polynomials over `𝔽₂` is a
  `(t * ε)`-PRG against `(k, t, n)`-2BPs.
* Concrete expressiveness realizations from Sections 1.1 and 1.3: `k`-DNF formulas, degree-`k`
  polynomials over `𝔽₂`, and the inner-product function on `2 m` variables are computed by
  `(k, t, n)`-2BPs.
-/

public section

namespace Papers.toc_v009a007

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-! ### Theorem 2.1: Decomposition of width-2 branching programs (Section 2.2) -/

/-- The `±1` interpolation identity for a Boolean selector `z ↦ if z then b₁ else b₀`
(Section 2.2, line 151). -/
private theorem signVal_cond_eq (z b₀ b₁ : Bool) :
    signVal (if z then b₁ else b₀) =
      (signVal b₀ - signVal b₁) / 2 * signVal z + (signVal b₀ + signVal b₁) / 2 := by
  cases z <;> simp only [signVal_false, signVal_true, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Inductive core of Theorem 2.1 on `steps = t - 1` transitions: yields an `L₁`-weight bound of
at most `steps + 1 = t`. -/
private theorem exists_signVal_decomp_aux (k n : ℕ) :
    ∀ (steps : ℕ) (B : Width2BP k (steps + 1) n),
      ∃ (s : ℕ) (α : Fin s → ℝ) (g : Fin s → BooleanFunction n),
        (∀ x, signVal (B.eval x) = ∑ i, α i * signVal (g i x)) ∧
        (∀ i, g i ∈ F2PolyClass n k) ∧
        ∑ i, |α i| ≤ (steps + 1 : ℕ)
  | 0, B => by
    refine ⟨1, fun _ => 1, fun _ _ => false, fun x => ?_, fun _ => const_mem_f2PolyClass n k false,
      by simp⟩
    simp [Width2BP.eval_one]
  | 1, B => by
    refine ⟨1, fun _ => 1, fun _ => B.eval, fun x => by simp, fun _ => ?_, by norm_num⟩
    have heq : B.eval = fun x => B.step 0 false (x ∘ B.vars 0) := funext B.eval_two
    rw [heq]
    exact comp_mem_f2PolyClass (B.vars 0) (B.step 0 false)
  | steps + 2, B => by
    obtain ⟨s, α, g, hrep, hdeg, hnorm⟩ := exists_signVal_decomp_aux k n (steps + 1) B.prefixBP
    let ρ : Fin k → Fin n := B.vars (Fin.last (steps + 1))
    let P : Bool → BitString k → Bool := B.step (Fin.last (steps + 1))
    let p₀ : BooleanFunction n := fun x => P false (x ∘ ρ)
    let p₁ : BooleanFunction n := fun x => P true (x ∘ ρ)
    have hp₀ : p₀ ∈ F2PolyClass n k := comp_mem_f2PolyClass ρ (P false)
    have hp₁ : p₁ ∈ F2PolyClass n k := comp_mem_f2PolyClass ρ (P true)
    let boolFin2 : Bool ≃ Fin 2 :=
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => decide (i = 1)
        left_inv := fun b => by cases b <;> decide
        right_inv := fun i => by fin_cases i <;> decide }
    let e : (Fin s ⊕ Fin s) ⊕ Bool ≃ Fin (s + s + 2) :=
      (Equiv.sumCongr finSumFinEquiv boolFin2).trans finSumFinEquiv
    let β₀ : (Fin s ⊕ Fin s) ⊕ Bool → ℝ
      | .inl (.inl i) => α i / 2
      | .inl (.inr i) => -(α i / 2)
      | .inr false => 1 / 2
      | .inr true => 1 / 2
    let h₀ : (Fin s ⊕ Fin s) ⊕ Bool → BooleanFunction n
      | .inl (.inl i) => fun x => p₀ x ^^ g i x
      | .inl (.inr i) => fun x => p₁ x ^^ g i x
      | .inr false => p₀
      | .inr true => p₁
    refine ⟨s + s + 2, fun i => β₀ (e.symm i), fun i => h₀ (e.symm i), ?_, ?_, ?_⟩
    · intro x
      rw [Fintype.sum_equiv e.symm _ (fun u => β₀ u * signVal (h₀ u x)) (fun _ => rfl)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [β₀, h₀, signVal_xor]
      have hstep : B.eval x = if B.prefixBP.eval x then p₁ x else p₀ x := by
        rw [B.eval_succ_succ x]
        cases B.prefixBP.eval x <;> rfl
      rw [hstep, signVal_cond_eq, hrep x]
      have hsum₁ :
          ∑ i : Fin s, α i / 2 * (signVal (p₀ x) * signVal (g i x)) =
            signVal (p₀ x) / 2 * ∑ i : Fin s, α i * signVal (g i x) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      have hsum₂ :
          ∑ i : Fin s, -(α i / 2) * (signVal (p₁ x) * signVal (g i x)) =
            -(signVal (p₁ x) / 2) * ∑ i : Fin s, α i * signVal (g i x) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [hsum₁, hsum₂]
      ring
    · intro j
      dsimp only
      rcases hu : e.symm j with (i | i) | (⟨⟩ | ⟨⟩)
      · exact xor_mem_f2PolyClass hp₀ (hdeg i)
      · exact xor_mem_f2PolyClass hp₁ (hdeg i)
      · exact hp₀
      · exact hp₁
    · rw [Fintype.sum_equiv e.symm _ (fun u => |β₀ u|) (fun _ => rfl)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [β₀, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2), ← sum_div]
      push_cast at hnorm ⊢
      linarith

/-- **Theorem 2.1** (Bogdanov–Dvir–Verbin–Yehudayoff): every Boolean function `f` computed by a
`(k, t, n)`-2BP (`1 ≤ t`) admits a real linear combination `(-1)^f(x) = ∑ᵢ αᵢ (-1)^{gᵢ(x)}` where
each `gᵢ` has `𝔽₂`-degree at most `k` and `∑ᵢ |αᵢ| ≤ t`. -/
theorem theorem_2_1 {k t n : ℕ} (ht : 1 ≤ t) {f : BooleanFunction n}
    (hf : f ∈ Width2BPClass k t n) :
    ∃ (s : ℕ) (α : Fin s → ℝ) (g : Fin s → BooleanFunction n),
      (∀ x, signVal (f x) = ∑ i, α i * signVal (g i x)) ∧
      (∀ i, g i ∈ F2PolyClass n k) ∧
      ∑ i, |α i| ≤ t := by
  rw [mem_width2BPClass_iff] at hf
  obtain ⟨B, rfl⟩ := hf
  cases t with
  | zero => omega
  | succ steps => exact exists_signVal_decomp_aux k n steps B

/-! ### Theorem 1.1: PRGs for degree-`k` polynomials fool `(k, t, n)`-2BPs (Section 2.1) -/

/-- Distribution-level form of **Theorem 1.1**: if `D` is `ε`-pseudorandom against degree-`k`
polynomials over `𝔽₂`, then `D` is `(t * ε)`-pseudorandom against `(k, t, n)`-2BPs. -/
theorem isEpsPseudorandom_width2BPClass_of_f2PolyClass {k t n : ℕ} {D : PMF (BitString n)}
    {ε : ℝ} (hD : IsEpsPseudorandom D ε (F2PolyClass n k)) :
    IsEpsPseudorandom D (t * ε) (Width2BPClass k t n) := by
  rw [isEpsPseudorandom_iff] at hD ⊢
  have hε0 : 0 ≤ ε := by
    have h0 := hD (fun _ => false) (const_mem_f2PolyClass n k false)
    rw [Fools] at h0
    exact (abs_nonneg _).trans h0
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · intro f hf
    rw [mem_width2BPClass_iff] at hf
    obtain ⟨B, rfl⟩ := hf
    have hconst : B.eval = fun _ => false := funext fun x => B.eval_zero x
    rw [hconst, Fools]
    have hunif : 𝔼 _ : BitString n, bitVal ℝ false = 0 := by simp [bitVal]
    have hsum : ∑ x : BitString n, (D x).toReal * bitVal ℝ false = 0 := by simp [bitVal]
    rw [hsum, hunif, sub_self, abs_zero]
    simp
  · intro f hf
    obtain ⟨s, α, g, hrep, hdeg, hnorm⟩ := theorem_2_1 ht hf
    rw [Fools]
    have hlin :
        ∑ x, (D x).toReal * signVal (f x) - 𝔼 x, signVal (f x) =
          ∑ i : Fin s, α i *
            (∑ x, (D x).toReal * signVal (g i x) - 𝔼 x, signVal (g i x)) := by
      have hDsum :
          ∑ x, (D x).toReal * signVal (f x) =
            ∑ i : Fin s, α i * ∑ x, (D x).toReal * signVal (g i x) := by
        simp_rw [hrep, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
      have hUsum :
          𝔼 x : BitString n, signVal (f x) =
            ∑ i : Fin s, α i * 𝔼 x : BitString n, signVal (g i x) := by
        simp_rw [hrep, Fintype.expect_eq_sum_div_card]
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum, mul_div_assoc]
      rw [hDsum, hUsum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm
    have hbound :
        2 * |∑ x, (D x).toReal * bitVal ℝ (f x) - 𝔼 x, bitVal ℝ (f x)| ≤ 2 * (t * ε) := by
      calc 2 * |∑ x, (D x).toReal * bitVal ℝ (f x) - 𝔼 x, bitVal ℝ (f x)|
          = |∑ x, (D x).toReal * signVal (f x) - 𝔼 x, signVal (f x)| :=
            two_mul_abs_bitVal_sub_eq_abs_signVal_sub D f
        _ = |∑ i : Fin s, α i *
              (∑ x, (D x).toReal * signVal (g i x) - 𝔼 x, signVal (g i x))| := by
            rw [hlin]
        _ ≤ ∑ i : Fin s, |α i *
              (∑ x, (D x).toReal * signVal (g i x) - 𝔼 x, signVal (g i x))| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s, |α i| *
              (2 * |∑ x, (D x).toReal * bitVal ℝ (g i x) - 𝔼 x, bitVal ℝ (g i x)|) := by
            refine sum_congr rfl fun i _ => ?_
            rw [abs_mul, two_mul_abs_bitVal_sub_eq_abs_signVal_sub D (g i)]
        _ ≤ ∑ i : Fin s, |α i| * (2 * ε) := by
            refine sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hD (g i) (hdeg i)) (by norm_num)) (abs_nonneg _)
        _ = (∑ i : Fin s, |α i|) * (2 * ε) := (sum_mul _ _ _).symm
        _ ≤ t * (2 * ε) := mul_le_mul_of_nonneg_right hnorm (by linarith)
        _ = 2 * (t * ε) := by ring
    linarith

/-- **Theorem 1.1** (Bogdanov–Dvir–Verbin–Yehudayoff): if `G : {0, 1}^m → {0, 1}^n` is an
`ε`-PRG against degree-`k` polynomials in `n` variables over `𝔽₂`, then `G` is a `(t * ε)`-PRG
against `(k, t, n)`-2BPs. -/
theorem theorem_1_1 {m n k t : ℕ} {G : BitString m → BitString n} {ε : ℝ}
    (hG : IsEpsPRG G ε (F2PolyClass n k)) :
    IsEpsPRG G (t * ε) (Width2BPClass k t n) := by
  rw [isEpsPRG_iff] at hG ⊢
  exact isEpsPseudorandom_width2BPClass_of_f2PolyClass hG

/-! ### Expressiveness of `(k, t, n)`-2BPs (Sections 1.1 and 1.3) -/

/-- A `k`-DNF formula with `s` terms, each term specifying `k` variable indices and target literal
polarities. -/
@[ext]
structure KDNF (k s n : ℕ) where
  /-- Variable indices appearing in each term. -/
  vars : Fin s → Fin k → Fin n
  /-- Target bit polarity (`true` for positive literal `xᵢ`, `false` for negated `¬xᵢ`). -/
  pol : Fin s → Fin k → Bool

/-- Evaluate a `k`-DNF formula on an `n`-bit input. -/
def KDNF.eval {k s n : ℕ} (φ : KDNF k s n) (x : BitString n) : Bool :=
  decide (∃ j : Fin s, ∀ r : Fin k, x (φ.vars j r) = φ.pol j r)

/-- Evaluation formula for `KDNF.eval`. -/
theorem KDNF.eval_eq_decide {k s n : ℕ} (φ : KDNF k s n) (x : BitString n) :
    φ.eval x = decide (∃ j : Fin s, ∀ r : Fin k, x (φ.vars j r) = φ.pol j r) := by
  rfl

/-- Every `k`-DNF with `s` terms is computed by a `(k, s + 1, n)`-2BP (Section 1.1). -/
theorem kdnf_mem_width2BPClass {k s n : ℕ} (φ : KDNF k s n) :
    φ.eval ∈ Width2BPClass k (s + 1) n := by
  rw [mem_width2BPClass_iff]
  let B : Width2BP k (s + 1) n :=
    { vars := fun j => φ.vars j
      step := fun j acc block => acc || decide (∀ r : Fin k, block r = φ.pol j r) }
  refine ⟨B, funext fun x => ?_⟩
  have hfold : ∀ (m : ℕ) (hm : m ≤ s),
      Fin.foldl m (fun acc (j : Fin m) =>
        acc || decide (∀ r : Fin k, x (φ.vars ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ r) =
          φ.pol ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ r)) false =
      decide (∃ j : Fin m, ∀ r : Fin k,
        x (φ.vars ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ r) =
          φ.pol ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ r) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hm)]
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff, Fin.exists_fin_succ']
      rfl
  simpa [Width2BP.eval_eq_foldl, B, KDNF.eval] using hfold s le_rfl

/-- The inner product function `IP(x₁, …, x_{2m}) = ∑_{i=0}^{m-1} x_{2i} x_{2i+1} (mod 2)`
(Section 1.3). -/
def innerProductFn (m : ℕ) (x : BitString (2 * m)) : Bool :=
  ∑ i : Fin m, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩

/-- Evaluation formula for `innerProductFn`. -/
theorem innerProductFn_apply (m : ℕ) (x : BitString (2 * m)) :
    innerProductFn m x = ∑ i : Fin m, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ := by
  rfl

/-- The inner product function on `2 m` variables is computed by a `(2, m + 1, 2 m)`-2BP
(Section 1.3). -/
theorem innerProductFn_mem_width2BPClass (m : ℕ) :
    innerProductFn m ∈ Width2BPClass 2 (m + 1) (2 * m) := by
  rw [mem_width2BPClass_iff]
  let B : Width2BP 2 (m + 1) (2 * m) :=
    { vars := fun j r =>
        if r = 0 then ⟨2 * j.1, by omega⟩ else ⟨2 * j.1 + 1, by omega⟩
      step := fun _ acc block => acc ^^ (block 0 && block 1) }
  refine ⟨B, funext fun x => ?_⟩
  have hfold : ∀ (r : ℕ) (hr : r ≤ m),
      Fin.foldl r (fun acc (j : Fin r) =>
        acc ^^ (x ⟨2 * j.1, by omega⟩ && x ⟨2 * j.1 + 1, by omega⟩)) false =
      ∑ j : Fin r, x ⟨2 * j.1, by omega⟩ * x ⟨2 * j.1 + 1, by omega⟩ := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hr), Fin.sum_univ_castSucc]
      rfl
  simpa [Width2BP.eval_eq_foldl, B, innerProductFn] using hfold m le_rfl

/-- Every Boolean function of `𝔽₂`-degree at most `k` on `n ≥ 1` variables is computed by a
`(k, t, n)`-2BP for some length `t ≥ 1` (Section 1.1). -/
theorem f2PolyClass_mem_width2BPClass {k n : ℕ} (hn : 1 ≤ n) {f : BooleanFunction n}
    (hf : f ∈ F2PolyClass n k) : ∃ t : ℕ, 1 ≤ t ∧ f ∈ Width2BPClass k t n := by
  have hfold_add : ∀ (s₁ s₂ : ℕ) (u : Fin (s₁ + s₂) → Bool),
      Fin.foldl (s₁ + s₂) (fun acc j => acc ^^ u j) false =
        (Fin.foldl s₁ (fun acc j => acc ^^ u (Fin.castAdd s₂ j)) false ^^
          Fin.foldl s₂ (fun acc j => acc ^^ u (Fin.natAdd s₁ j)) false) := by
    intro s₁ s₂
    induction s₂ with
    | zero => intro u; simp
    | succ s₂ ih =>
      intro u
      change Fin.foldl (s₁ + s₂ + 1) (fun acc j => acc ^^ u j) false = _
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ih (fun j => u j.castSucc)]
      have h1 : ∀ j : Fin s₁, (Fin.castAdd s₂ j).castSucc = Fin.castAdd (s₂ + 1) j := fun _ => rfl
      have h2 : ∀ j : Fin s₂, (Fin.natAdd s₁ j).castSucc = Fin.natAdd s₁ j.castSucc := fun _ => by
        ext; simp
      have h3 : Fin.last (s₁ + s₂) = Fin.natAdd s₁ (Fin.last s₂) := by ext; simp
      simp_rw [h1, h2, h3]
      cases Fin.foldl s₁ (fun acc j => acc ^^ u (Fin.castAdd (s₂ + 1) j)) false <;>
        cases Fin.foldl s₂ (fun acc j => acc ^^ u (Fin.natAdd s₁ j.castSucc)) false <;>
        cases u (Fin.natAdd s₁ (Fin.last s₂)) <;> rfl
  let P : (BitString n → ZMod 2) → Prop := fun g =>
    ∃ (s : ℕ) (vars : Fin s → Fin k → Fin n) (terms : Fin s → BitString k → Bool),
      ∀ x : BitString n, g x =
        bitVal (ZMod 2) (Fin.foldl s (fun acc j => acc ^^ terms j (x ∘ vars j)) false)
  have hP : P (fun x => bitVal (ZMod 2) (f x)) := by
    refine Submodule.span_induction (p := fun g _ => P g) ?_ ?_ ?_ ?_ (mem_f2PolyClass_iff.mp hf)
    · rintro _ ⟨S, hS, rfl⟩
      let e : Fin S.card ≃ S := S.equivFin.symm
      let v : Fin k → Fin n := fun r =>
        if hr : r.val < S.card then (e ⟨r.val, hr⟩).1 else ⟨0, hn⟩
      let term : BitString k → Bool := fun block =>
        decide (∀ r : Fin k, r.val < S.card → block r = true)
      refine ⟨1, fun _ => v, fun _ => term, fun x => ?_⟩
      change monomial (ZMod 2) S x = bitVal (ZMod 2) (false ^^ term (x ∘ v))
      rw [Bool.false_xor, monomial_apply]
      have hiff : (∀ r : Fin k, r.val < S.card → (x ∘ v) r = true) ↔ ∀ i ∈ S, x i = true := by
        constructor
        · intro h i hi
          let j : Fin S.card := e.symm ⟨i, hi⟩
          have hr : j.val < k := Nat.lt_of_lt_of_le j.isLt hS
          have hxr := h ⟨j.val, hr⟩ j.isLt
          have hvj : v ⟨j.val, hr⟩ = i := by
            simp only [v, j.isLt, ↓reduceDIte]
            exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
          simpa only [Function.comp_apply, hvj] using hxr
        · intro h r hr
          simp only [Function.comp_apply, v, hr, ↓reduceDIte]
          exact h (e ⟨r.val, hr⟩).1 (e ⟨r.val, hr⟩).2
      by_cases hmon : ∀ i ∈ S, x i = true
      · have ht : term (x ∘ v) = true := decide_eq_true (hiff.mpr hmon)
        rw [ite_eq_left hmon, ht]
        rfl
      · have ht : term (x ∘ v) = false := decide_eq_false (fun h => hmon (hiff.mp h))
        rw [ite_eq_right hmon, ht]
        rfl
    · exact ⟨0, Fin.elim0, Fin.elim0, fun _ => rfl⟩
    · rintro g₁ g₂ _ _ ⟨s₁, vars₁, terms₁, h₁⟩ ⟨s₂, vars₂, terms₂, h₂⟩
      refine ⟨s₁ + s₂, Fin.addCases vars₁ vars₂, Fin.addCases terms₁ terms₂, fun x => ?_⟩
      rw [Pi.add_apply, h₁ x, h₂ x, hfold_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      generalize Fin.foldl s₁ (fun acc j => acc ^^ terms₁ j (x ∘ vars₁ j)) false = b₁
      generalize Fin.foldl s₂ (fun acc j => acc ^^ terms₂ j (x ∘ vars₂ j)) false = b₂
      cases b₁ <;> cases b₂ <;> rfl
    · rintro c g _ ⟨s, vars, terms, h⟩
      fin_cases c
      · refine ⟨0, Fin.elim0, Fin.elim0, fun x => ?_⟩
        change (0 : ZMod 2) * g x = bitVal (ZMod 2) false
        simp [bitVal]
      · refine ⟨s, vars, terms, fun x => ?_⟩
        change (1 : ZMod 2) * g x = _
        rw [one_mul]
        exact h x
  obtain ⟨s, vars, terms, h⟩ := hP
  let B : Width2BP k (s + 1) n :=
    { vars := vars
      step := fun j acc block => acc ^^ terms j block }
  refine ⟨s + 1, Nat.succ_le_succ (Nat.zero_le _),
    mem_width2BPClass_iff.mpr ⟨B, funext fun x => ?_⟩⟩
  have hx : bitVal (ZMod 2) (f x) = bitVal (ZMod 2) (B.eval x) := by
    rw [B.eval_eq_foldl]
    exact h x
  cases hf' : f x <;> cases hB' : B.eval x <;> simp_all [bitVal]

end Papers.toc_v009a007
