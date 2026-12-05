module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelito Camacho Calderón, Adriana Ortiz
   Rodríguez, "On the realization problem of plane real algebraic curves as Hessian curves",
   arXiv:1306.3483, https://arxiv.org/abs/1306.3483. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.WaveFront.PlanarCalculus
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.JordanCurve.Interval

/-!
# Univariate Polynomial Interlacing, Oval Jordan Curves, and Radial Planar Calculus

Reusable algebraic, topological, and analytic lemmas under standard Lean axioms supporting the
realization of outer ovals and concentric circles as Hessian curves in `arXiv:1306.3483v1`.

## Main declarations

1. **Rolle root-interlacing and sign-change root counting (`Polynomial ℝ`)**:
   - `Papers.arxiv_1306_3483.eq_natDegree_and_simple_roots_of_strictMono`: root simplicity and
     exhaustion for a polynomial of degree at most `N` vanishing at `N` strictly increasing reals.
   - `Papers.arxiv_1306_3483.exists_strictMono_roots_of_alternating_signs`,
     `Papers.arxiv_1306_3483.exists_interlacing_roots_of_sign_change`: sign-alternation root
     interlacing, degree determination, and simplicity via the Intermediate Value Theorem.
   - `Papers.arxiv_1306_3483.exists_strictMono_roots_derivative`: Rolle root-interlacing and
     simplicity of critical points for a polynomial with `N + 1` strictly increasing real roots.
   - `Papers.arxiv_1306_3483.splits_derivative_and_rootMultiplicity_drop`,
     `Papers.arxiv_1306_3483.splits_derivative_of_prod_linear_le_two`,
     `Papers.arxiv_1306_3483.iteratedDeriv_three_ne_zero_of_prod_linear_le_two`: exact Rolle
     multiplicity drop for real-split polynomials with root multiplicities at most `2` and
     non-degeneracy of all univariate inflection points.
   - `Papers.arxiv_1306_3483.roots_second_derivative_X_sq_mul_prod`,
     `Papers.arxiv_1306_3483.pos_eval_prod_mul_second_derivative_gt`,
     `Papers.arxiv_1306_3483.pos_eval_prod_mul_second_derivative_lt`: degree, leading
     coefficient, nonzero simple real roots, and asymptotic signs of $R''(x)$ for
     $R(x) = x^2 \prod_k (x - c_k)$.
   - `Papers.arxiv_1306_3483.derivative_sq_sub_mul_second_derivative_prod`,
     `Papers.arxiv_1306_3483.four_mul_derivative_sq_sub_two_mul_pos`: Wronskian sum-of-squares
     identity and strict positivity of $4 Q'(x)^2 - 2 Q(x) Q''(x)$.
2. **Hyperelliptic oval Jordan curves**:
   - `Papers.arxiv_1306_3483.ovalSet`, `Papers.arxiv_1306_3483.isJordanCurve_ovalSet`: closed
     hyperelliptic branches $(y - s(x))^2 = \varphi(x)$ over $[a, b]$ with $\varphi(a) = \varphi(b)
     = 0$ and $\varphi > 0$ on $(a, b)$ form topological Jordan curves in $\mathbb{R}^2$.
3. **Radial Hessian and gradient calculus on $\mathbb{R}^2$**:
   - `Papers.arxiv_1306_3483.normSq2`, `Papers.arxiv_1306_3483.normSq2_eq_norm_sq`,
     `Papers.arxiv_1306_3483.radial_partialU`, `Papers.arxiv_1306_3483.radial_partialV`,
     `Papers.arxiv_1306_3483.radial_partialUU`, `Papers.arxiv_1306_3483.radial_partialVV`,
     `Papers.arxiv_1306_3483.radial_partialUV`, `Papers.arxiv_1306_3483.radial_hessian_det`,
     `Papers.arxiv_1306_3483.radial_fderiv_ne_zero`: first- and second-order coordinate partials,
     Hessian determinant, and nonvanishing Fréchet derivative for radial planar functions
     $q \mapsto g(q_0^2 + q_1^2)$.

## Source correspondence

Supports Sections 1, 2, and 3 of `ACC-AOR.tex`
(`ovalos-exteriores.tex`, `ovalos-anidados-par.tex`, and `ovalos-anidados-impar.tex`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_1306_3483

open Polynomial Set WithLp
open scoped ContDiff Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Rolle root-interlacing, multiplicity drop, and Wronskian positivity -/

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (evalRingHom x) f s

/-- Analytic-algebraic derivative bridge: the `k`-th iterated derivative of polynomial evaluation
`s ↦ P.eval s` equals evaluation of `Polynomial.derivative^[k] P`. -/
theorem iteratedDeriv_eval_poly (k : ℕ) (P : ℝ[X]) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ P.eval s) t = (Polynomial.derivative^[k] P).eval t := by
  induction k generalizing P t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun s : ℝ ↦ P.eval s) = fun s ↦ P.derivative.eval s from
      _root_.funext (fun _ ↦ P.deriv), ih P.derivative t, Function.iterate_succ_apply]

/-- If a nonzero polynomial `P : ℝ[X]` of degree at most `N` vanishes at `N` strictly increasing
real points `s : Fin N → ℝ`, then `P` has degree `N`, those `N` points exhaust all real roots of
`P`, and every root is simple (`P.derivative.eval (s k) ≠ 0`). -/
theorem eq_natDegree_and_simple_roots_of_strictMono {N : ℕ} {s : Fin N → ℝ} (hs : StrictMono s)
    {P : ℝ[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ N) (hroots : ∀ k, P.eval (s k) = 0) :
    P.natDegree = N ∧ (∀ x, P.eval x = 0 ↔ ∃ k, x = s k) ∧
      (∀ k, P.derivative.eval (s k) ≠ 0) := by
  classical
  let S : Finset ℝ := Finset.univ.image s
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hs.injective, Finset.card_fin]
  have hS_sub : S.val ⊆ P.roots := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨k, -, rfl⟩
    exact (mem_roots hP).mpr (hroots k)
  have hcard_le : S.card ≤ P.roots.card :=
    Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hS_sub)
  have hroots_le : P.roots.card ≤ P.natDegree := P.card_roots'
  have hdeg_eq : P.natDegree = N := le_antisymm hdeg (hS_card ▸ hcard_le.trans hroots_le)
  have hcard_eq : P.roots.card = S.card := by omega
  have htoFinset_sub : S ⊆ P.roots.toFinset :=
    fun x hx ↦ Multiset.mem_toFinset.mpr (hS_sub hx)
  have htoFinset_card_le : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have htoFinset_eq : P.roots.toFinset = S :=
    (Finset.eq_of_subset_of_card_le htoFinset_sub (by omega)).symm
  have hnodup : P.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [htoFinset_eq, hcard_eq])
  refine ⟨hdeg_eq, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hx_mem : x ∈ S := by
        rw [← htoFinset_eq, Multiset.mem_toFinset, mem_roots hP]
        exact hx
      rcases Finset.mem_image.mp hx_mem with ⟨k, -, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact hroots k
  · intro k hk_deriv
    have hmult : 1 < P.rootMultiplicity (s k) :=
      (one_lt_rootMultiplicity_iff_isRoot hP).mpr ⟨hroots k, hk_deriv⟩
    have hle_one : P.rootMultiplicity (s k) ≤ 1 := by
      rw [← count_roots]
      exact Multiset.nodup_iff_count_le_one.mp hnodup (s k)
    omega

private lemma exists_root_in_Ioo_of_mul_neg {P : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hsign : P.eval u * P.eval v < 0) : ∃ z ∈ Ioo u v, P.eval z = 0 := by
  have hu0 : P.eval u ≠ 0 := fun h ↦ by simp [h] at hsign
  have hv0 : P.eval v ≠ 0 := fun h ↦ by simp [h] at hsign
  rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
  · have hv_pos : 0 < P.eval v := by nlinarith
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc huv.le P.continuousOn ⟨hu_neg.le, hv_pos.le⟩
    refine ⟨z, ⟨lt_of_le_of_ne hz_mem.1 ?_, lt_of_le_of_ne hz_mem.2 ?_⟩, hz0⟩
    · rintro rfl; exact hu0 hz0
    · rintro rfl; exact hv0 hz0
  · have hv_neg : P.eval v < 0 := by nlinarith
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' huv.le P.continuousOn ⟨hv_neg.le, hu_pos.le⟩
    refine ⟨z, ⟨lt_of_le_of_ne hz_mem.1 ?_, lt_of_le_of_ne hz_mem.2 ?_⟩, hz0⟩
    · rintro rfl; exact hu0 hz0
    · rintro rfl; exact hv0 hz0

/-- **Sign-alternation root-interlacing theorem.** Given `1 ≤ N`, strictly increasing points
`a : Fin (N + 1) → ℝ`, and `P : ℝ[X]` with `P.natDegree ≤ N` such that
`P.eval (a k.castSucc) * P.eval (a k.succ) < 0` for every `k : Fin N`, we have `P ≠ 0`,
`P.natDegree = N`, and there exist `N` strictly increasing simple roots `s : Fin N → ℝ` strictly
interlacing `a` and exhausting all real roots of `P`. -/
theorem exists_strictMono_roots_of_alternating_signs {N : ℕ} (hN : 1 ≤ N)
    {a : Fin (N + 1) → ℝ} (ha : StrictMono a) {P : ℝ[X]} (hdeg : P.natDegree ≤ N)
    (hsign : ∀ k : Fin N, P.eval (a k.castSucc) * P.eval (a k.succ) < 0) :
    P ≠ 0 ∧ P.natDegree = N ∧ ∃ s : Fin N → ℝ, StrictMono s ∧
      (∀ k : Fin N, a k.castSucc < s k ∧ s k < a k.succ) ∧
      (∀ k : Fin N, P.eval (s k) = 0) ∧
      (∀ x : ℝ, P.eval x = 0 ↔ ∃ k, x = s k) ∧
      (∀ k : Fin N, P.derivative.eval (s k) ≠ 0) := by
  have hP : P ≠ 0 := by
    rintro rfl
    have h0 := hsign ⟨0, hN⟩
    simp at h0
  have hex : ∀ k : Fin N, ∃ z ∈ Ioo (a k.castSucc) (a k.succ), P.eval z = 0 :=
    fun k ↦ exists_root_in_Ioo_of_mul_neg (ha Fin.castSucc_lt_succ) (hsign k)
  choose s hs_mem hs_root using hex
  have hs_mono : StrictMono s := fun i j hij ↦
    ((hs_mem i).2.trans_le (ha.monotone hij)).trans (hs_mem j).1
  obtain ⟨hdeg_eq, hall, hsimple⟩ :=
    eq_natDegree_and_simple_roots_of_strictMono hs_mono hP hdeg hs_root
  exact ⟨hP, hdeg_eq, s, hs_mono, hs_mem, hs_root, hall, hsimple⟩

/-- Variant of `exists_strictMono_roots_of_alternating_signs` valid for all `N : ℕ` provided
`P.eval (a 0) ≠ 0` (handling `N = 0` as well). -/
theorem exists_interlacing_roots_of_sign_change {N : ℕ} {a : Fin (N + 1) → ℝ}
    (ha : StrictMono a) {P : ℝ[X]} (hdeg : P.natDegree ≤ N) (ha0 : P.eval (a 0) ≠ 0)
    (hsign : ∀ k : Fin N, P.eval (a k.castSucc) * P.eval (a k.succ) < 0) :
    P ≠ 0 ∧ P.natDegree = N ∧ ∃ s : Fin N → ℝ, StrictMono s ∧
      (∀ k : Fin N, a k.castSucc < s k ∧ s k < a k.succ) ∧
      (∀ k : Fin N, P.eval (s k) = 0) ∧
      (∀ x : ℝ, P.eval x = 0 ↔ ∃ k, x = s k) ∧
      (∀ k : Fin N, P.derivative.eval (s k) ≠ 0) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hP : P ≠ 0 := fun h ↦ ha0 (by simp [h])
    have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    refine ⟨hP, hdeg0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_,
      fun i ↦ i.elim0⟩
    intro x
    rw [eq_C_of_natDegree_eq_zero hdeg0] at ha0 ⊢
    simp only [eval_C] at ha0 ⊢
    exact ⟨fun hx ↦ (ha0 hx).elim, fun ⟨k, _⟩ ↦ k.elim0⟩
  · exact exists_strictMono_roots_of_alternating_signs hN ha hdeg hsign

/-- **Rolle root-interlacing theorem for `Polynomial ℝ`.** If `P : ℝ[X]` is nonzero of degree
`N + 1` and vanishes at `N + 1` strictly increasing points `r : Fin (N + 1) → ℝ`, then
`P.derivative` has degree `N` and possesses `N` strictly increasing simple real roots
`s : Fin N → ℝ` strictly interlacing `r` and exhausting all real roots of `P.derivative`. -/
theorem exists_strictMono_roots_derivative {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : StrictMono r)
    {P : ℝ[X]} (hP : P ≠ 0) (hdeg : P.natDegree = N + 1) (hroots : ∀ i, P.eval (r i) = 0) :
    ∃ s : Fin N → ℝ, StrictMono s ∧
      (∀ k : Fin N, r k.castSucc < s k ∧ s k < r k.succ) ∧
      P.derivative.natDegree = N ∧
      (∀ k : Fin N, P.derivative.eval (s k) = 0) ∧
      (∀ x : ℝ, P.derivative.eval x = 0 ↔ ∃ k, x = s k) ∧
      (∀ k : Fin N, P.derivative.derivative.eval (s k) ≠ 0) := by
  have hd_ne : P.derivative ≠ 0 := by
    rw [derivative_ne_zero, hdeg]
    exact Nat.succ_ne_zero N
  have hd_deg : P.derivative.natDegree = N := by
    rw [natDegree_derivative, hdeg]
    omega
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, hd_deg, fun i ↦ i.elim0, ?_,
      fun i ↦ i.elim0⟩
    intro x
    have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have hPd : P.derivative = C P.leadingCoeff := by
      have hdeg1 : P.natDegree = 1 := hdeg
      rw [eq_C_of_natDegree_eq_zero hd_deg, coeff_derivative, zero_add, Nat.cast_zero, zero_add,
        mul_one, ← hdeg1, ← leadingCoeff]
    rw [hPd, eval_C]
    exact ⟨fun hx ↦ (hlc hx).elim, fun ⟨k, _⟩ ↦ k.elim0⟩
  · have hex : ∀ k : Fin N, ∃ z ∈ Ioo (r k.castSucc) (r k.succ), P.derivative.eval z = 0 := by
      intro k
      obtain ⟨z, hz_mem, hz_deriv⟩ := exists_deriv_eq_zero (hr Fin.castSucc_lt_succ)
        P.continuousOn ((hroots k.castSucc).trans (hroots k.succ).symm)
      exact ⟨z, hz_mem, by rwa [P.deriv] at hz_deriv⟩
    choose s hs_mem hs_root using hex
    have hs_mono : StrictMono s := fun i j hij ↦
      ((hs_mem i).2.trans_le (hr.monotone hij)).trans (hs_mem j).1
    obtain ⟨-, hall, hsimple⟩ :=
      eq_natDegree_and_simple_roots_of_strictMono hs_mono hd_ne hd_deg.le hs_root
    exact ⟨s, hs_mono, hs_mem, hd_deg, hs_root, hall, hsimple⟩

/-- **General Rolle multiplicity-drop step for real-split polynomials.** If `Q : ℝ[X]` splits
completely over `ℝ` (`Q.Splits`) with `1 ≤ Q.natDegree` and every real root has multiplicity at
most `M` (`1 ≤ M`), then `Q.derivative` is nonzero, splits completely over `ℝ`, and every real root
of `Q.derivative` has multiplicity at most `max (M - 1) 1`. -/
theorem splits_derivative_and_rootMultiplicity_drop {Q : ℝ[X]} (hQ_splits : Q.Splits)
    (hdeg : 1 ≤ Q.natDegree) {M : ℕ} (hM : 1 ≤ M)
    (hmult : ∀ x : ℝ, Q.rootMultiplicity x ≤ M) :
    Q.derivative ≠ 0 ∧ Q.derivative.Splits ∧
      ∀ x : ℝ, Q.derivative.rootMultiplicity x ≤ max (M - 1) 1 := by
  classical
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hd0 : Q.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hcard_Q : Q.roots.card = Q.natDegree := splits_iff_card_roots.mp hQ_splits
  have hd_deg : Q.derivative.natDegree = Q.natDegree - 1 := natDegree_derivative Q
  have hle1 : Q.roots.card ≤ Q.derivative.roots.card + 1 := Q.card_roots_le_derivative
  have hle2 : Q.derivative.roots.card ≤ Q.derivative.natDegree := Q.derivative.card_roots'
  have hd_card : Q.derivative.roots.card = Q.derivative.natDegree := by omega
  have hd_splits : Q.derivative.Splits := splits_iff_card_roots.mpr hd_card
  refine ⟨hd0, hd_splits, fun x ↦ ?_⟩
  by_cases hx_root : Q.IsRoot x
  · rw [derivative_rootMultiplicity_of_root hx_root]
    have := hmult x
    omega
  · have hsum_eq :
        (∑ y ∈ Q.roots.toFinset, Q.derivative.roots.count y) +
          (∑ y ∈ Q.derivative.roots.toFinset \ Q.roots.toFinset, Q.derivative.roots.count y) =
          Q.derivative.roots.card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union,
        ← Multiset.toFinset_sum_count_eq Q.derivative.roots,
        ← Finset.sum_subset Finset.subset_union_right]
      intro y _ hy₂
      simpa only [Multiset.mem_toFinset, Multiset.count_eq_zero] using hy₂
    have hpart1 :
        ∑ y ∈ Q.roots.toFinset, (Q.rootMultiplicity y - 1) ≤
          ∑ y ∈ Q.roots.toFinset, Q.derivative.roots.count y := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [count_roots]
      exact rootMultiplicity_sub_one_le_derivative_rootMultiplicity Q y
    have hpart2 :
        Q.roots.toFinset.card ≤ (Q.derivative.roots.toFinset \ Q.roots.toFinset).card + 1 :=
      Q.card_roots_toFinset_le_card_roots_derivative_sdiff_roots_succ
    have hpart3 :
        (Q.derivative.roots.toFinset \ Q.roots.toFinset).card ≤
          ∑ y ∈ Q.derivative.roots.toFinset \ Q.roots.toFinset, Q.derivative.roots.count y := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rw [Nat.succ_le_iff, Multiset.count_pos, ← Multiset.mem_toFinset]
      exact (Finset.mem_sdiff.mp hy).1
    have hQ_decomp :
        (∑ y ∈ Q.roots.toFinset, (Q.rootMultiplicity y - 1)) + Q.roots.toFinset.card =
          Q.roots.card := by
      calc
        (∑ y ∈ Q.roots.toFinset, (Q.rootMultiplicity y - 1)) + Q.roots.toFinset.card
            = ∑ y ∈ Q.roots.toFinset, (Q.roots.count y - 1 + 1) := by
              simp only [Finset.sum_add_distrib, Finset.card_eq_sum_ones, count_roots]
        _ = ∑ y ∈ Q.roots.toFinset, Q.roots.count y :=
              Finset.sum_congr rfl fun y hy ↦ Nat.sub_add_cancel
                (Nat.succ_le_iff.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hy)))
        _ = Q.roots.card := Multiset.toFinset_sum_count_eq Q.roots
    have hpart3_eq :
        ∑ y ∈ Q.derivative.roots.toFinset \ Q.roots.toFinset, Q.derivative.roots.count y =
          (Q.derivative.roots.toFinset \ Q.roots.toFinset).card := by omega
    by_cases hxd : Q.derivative.IsRoot x
    · have hx_sdiff : x ∈ Q.derivative.roots.toFinset \ Q.roots.toFinset := by
        rw [Finset.mem_sdiff, Multiset.mem_toFinset, mem_roots hd0, Multiset.mem_toFinset,
          mem_roots hQ0]
        exact ⟨hxd, hx_root⟩
      have hone_le : ∀ y ∈ Q.derivative.roots.toFinset \ Q.roots.toFinset,
          1 ≤ Q.derivative.roots.count y := by
        intro y hy
        rw [Nat.succ_le_iff, Multiset.count_pos, ← Multiset.mem_toFinset]
        exact (Finset.mem_sdiff.mp hy).1
      have hcount_eq_one : Q.derivative.roots.count x = 1 := by
        by_contra hne
        have hgt : 1 < Q.derivative.roots.count x :=
          lt_of_le_of_ne (hone_le x hx_sdiff) (Ne.symm hne)
        have hlt_sum :
            (Q.derivative.roots.toFinset \ Q.roots.toFinset).card <
              ∑ y ∈ Q.derivative.roots.toFinset \ Q.roots.toFinset,
                Q.derivative.roots.count y := by
          rw [Finset.card_eq_sum_ones]
          exact Finset.sum_lt_sum hone_le ⟨x, hx_sdiff, hgt⟩
        omega
      rw [← count_roots, hcount_eq_one]
      exact le_max_right _ _
    · rw [rootMultiplicity_eq_zero hxd]
      omega

private lemma exists_strictMono_prod_of_splits_le_one {Q : ℝ[X]} (hQ0 : Q ≠ 0)
    (hQ_splits : Q.Splits) {m : ℕ} (hdeg : Q.natDegree = m)
    (hle_one : ∀ x : ℝ, Q.rootMultiplicity x ≤ 1) :
    ∃ (c' : ℝ) (β : Fin m → ℝ), c' ≠ 0 ∧ StrictMono β ∧
      Q = C c' * ∏ j : Fin m, (X - C (β j)) := by
  classical
  have hcard : Q.roots.card = m := by rw [splits_iff_card_roots.mp hQ_splits, hdeg]
  have hnodup : Q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    exact hle_one x
  let S : Finset ℝ := Q.roots.toFinset
  have hS_val : S.val = Q.roots := by
    change Q.roots.dedup = Q.roots
    exact hnodup.dedup
  have hS_card : S.card = m := by rw [Finset.card_def, hS_val, hcard]
  let e : Fin m ≃o S := S.orderIsoOfFin hS_card
  let β : Fin m → ℝ := fun j ↦ (e j : ℝ)
  have hβ_mono : StrictMono β := fun i j hij ↦ e.strictMono hij
  refine ⟨Q.leadingCoeff, β, leadingCoeff_ne_zero.mpr hQ0, hβ_mono, ?_⟩
  conv_lhs => rw [hQ_splits.eq_prod_roots]
  congr 1
  rw [← hS_val, ← Finset.prod_eq_multiset_prod]
  symm
  refine Finset.prod_bij (fun j _ ↦ β j) (fun j _ ↦ (e j).2)
    (fun i _ j _ hij ↦ hβ_mono.injective hij)
    (fun x hx ↦ ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [β]⟩) (fun _ _ ↦ rfl)

private lemma splits_and_rootMultiplicity_prod_linear {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (α : Fin d → ℝ) :
    let P : ℝ[X] := C c * ∏ i : Fin d, (X - C (α i))
    P ≠ 0 ∧ P.natDegree = d ∧ P.Splits ∧
      ∀ x : ℝ, P.rootMultiplicity x = (Finset.univ.filter (fun i ↦ α i = x)).card := by
  classical
  intro P
  have hprod_ne : (∏ i : Fin d, (X - C (α i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (α i)
  have hP0 : P ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hprod_ne
  have hdeg : P.natDegree = d := by
    rw [natDegree_C_mul hc, natDegree_prod _ _ fun i _ ↦ X_sub_C_ne_zero (α i)]
    simp
  have hroots : P.roots = (Finset.univ : Finset (Fin d)).val.map α := by
    dsimp [P]
    rw [roots_C_mul _ hc, roots_prod _ _ hprod_ne]
    simp_rw [roots_X_sub_C]
    rw [Multiset.bind_singleton]
  have hsplits : P.Splits := by
    rw [splits_iff_card_roots, hroots, hdeg]
    simp
  refine ⟨hP0, hdeg, hsplits, fun x ↦ ?_⟩
  rw [← count_roots, hroots, Multiset.count_map, Finset.card_def, Finset.filter_val]
  simp only [eq_comm]

/-- **Exact Rolle multiplicity drop for real-split polynomials with root multiplicities `≤ 2`.**
If `P = C c * ∏ i : Fin d, (X - C (α i))` with `c ≠ 0`, `2 ≤ d`, and every value appears at most
twice among `α`, then `P.derivative` has all real root multiplicities `≤ 1` and splits into `d - 1`
distinct real linear factors. -/
theorem splits_derivative_of_prod_linear_le_two {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : c ≠ 0)
    {α : Fin d → ℝ} (hmult : ∀ x : ℝ, (Finset.univ.filter (fun i ↦ α i = x)).card ≤ 2) :
    let P : ℝ[X] := C c * ∏ i : Fin d, (X - C (α i))
    (∀ x : ℝ, P.derivative.rootMultiplicity x ≤ 1) ∧
      ∃ (c' : ℝ) (β : Fin (d - 1) → ℝ), c' ≠ 0 ∧ StrictMono β ∧
        P.derivative = C c' * ∏ j : Fin (d - 1), (X - C (β j)) := by
  intro P
  obtain ⟨_, hdeg, hsplits, hrm⟩ := splits_and_rootMultiplicity_prod_linear hc α
  have hrm_le : ∀ x : ℝ, P.rootMultiplicity x ≤ 2 := fun x ↦ (hrm x).trans_le (hmult x)
  obtain ⟨hd0, hd_splits, hd_mult⟩ :=
    splits_derivative_and_rootMultiplicity_drop hsplits (by omega) (M := 2) (by omega) hrm_le
  have hd_le_one : ∀ x : ℝ, P.derivative.rootMultiplicity x ≤ 1 :=
    fun x ↦ (hd_mult x).trans (by simp)
  have hd_deg : P.derivative.natDegree = d - 1 := by rw [natDegree_derivative, hdeg]
  exact ⟨hd_le_one, exists_strictMono_prod_of_splits_le_one hd0 hd_splits hd_deg hd_le_one⟩

/-- **Non-degeneracy of univariate inflection points for real-split polynomials with root
multiplicities `≤ 2`.** If `P = C c * ∏ i : Fin d, (X - C (α i))` with `c ≠ 0`, `2 ≤ d`, and no
root appears `≥ 3` times among `α`, then every inflection point of `s ↦ P.eval s` is
non-degenerate:
`iteratedDeriv 2 (fun s ↦ P.eval s) t = 0 → iteratedDeriv 3 (fun s ↦ P.eval s) t ≠ 0`. -/
theorem iteratedDeriv_three_ne_zero_of_prod_linear_le_two {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : c ≠ 0)
    {α : Fin d → ℝ} (hmult : ∀ x : ℝ, (Finset.univ.filter (fun i ↦ α i = x)).card ≤ 2) (t : ℝ)
    (ht2 : iteratedDeriv 2 (fun s : ℝ ↦
      (C c * ∏ i : Fin d, (X - C (α i))).eval s) t = 0) :
    iteratedDeriv 3 (fun s : ℝ ↦
      (C c * ∏ i : Fin d, (X - C (α i))).eval s) t ≠ 0 := by
  set P : ℝ[X] := C c * ∏ i : Fin d, (X - C (α i))
  rw [iteratedDeriv_eval_poly 2 P t] at ht2
  rw [iteratedDeriv_eval_poly 3 P t]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at ht2 ⊢
  obtain ⟨_, hdeg, hsplits, hrm⟩ := splits_and_rootMultiplicity_prod_linear hc α
  have hrm_le : ∀ x : ℝ, P.rootMultiplicity x ≤ 2 := fun x ↦ (hrm x).trans_le (hmult x)
  obtain ⟨_, hd_splits, hd_mult⟩ :=
    splits_derivative_and_rootMultiplicity_drop hsplits (by omega) (M := 2) (by omega) hrm_le
  have hd_le_one : ∀ x : ℝ, P.derivative.rootMultiplicity x ≤ 1 :=
    fun x ↦ (hd_mult x).trans (by simp)
  have hd_deg : P.derivative.natDegree = d - 1 := by rw [natDegree_derivative, hdeg]
  rcases eq_or_lt_of_le hd with rfl | hd_gt2
  · have hdd_ne : P.derivative.derivative ≠ 0 := by
      rw [derivative_ne_zero, hd_deg]; omega
    have hdd_deg : P.derivative.derivative.natDegree = 0 := by
      rw [natDegree_derivative, hd_deg]
    rw [eq_C_of_natDegree_eq_zero hdd_deg] at hdd_ne ht2
    simp only [eval_C] at ht2
    exact (hdd_ne (by simp [ht2])).elim
  · have hd_deg_ge1 : 1 ≤ P.derivative.natDegree := by rw [hd_deg]; omega
    obtain ⟨hdd0, -, hdd_mult⟩ :=
      splits_derivative_and_rootMultiplicity_drop hd_splits hd_deg_ge1 (M := 1) le_rfl hd_le_one
    have hdd_le_one : P.derivative.derivative.rootMultiplicity t ≤ 1 :=
      (hdd_mult t).trans (by simp)
    intro ht3
    have hgt_one : 1 < P.derivative.derivative.rootMultiplicity t :=
      (one_lt_rootMultiplicity_iff_isRoot hdd0).mpr ⟨ht2, ht3⟩
    omega

/-- Explicit expansion of $R''(x)$ for $R(x) = X^2 Q(x)$:
$R'' = 2 Q + 4 X Q' + X^2 Q''$. -/
theorem second_derivative_X_sq_mul (Q : ℝ[X]) :
    (X ^ 2 * Q).derivative.derivative =
      C 2 * Q + C 4 * X * Q.derivative + X ^ 2 * Q.derivative.derivative := by
  have hC2 : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
  have hC4 : (C 4 : ℝ[X]) = 4 := map_ofNat C 4
  have hd1 : (X ^ 2 * Q).derivative = 2 * X * Q + X ^ 2 * Q.derivative := by
    rw [derivative_mul, derivative_X_pow]
    push_cast; rw [hC2]; ring
  have hd2 : (2 * X * Q : ℝ[X]).derivative = 2 * Q + 2 * X * Q.derivative := by
    rw [← hC2, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, hC2]
  have hd3 : (X ^ 2 * Q.derivative).derivative =
      2 * X * Q.derivative + X ^ 2 * Q.derivative.derivative := by
    rw [derivative_mul, derivative_X_pow]
    push_cast; rw [hC2]; ring
  rw [hd1, derivative_add, hd2, hd3, hC2, hC4]
  ring

/-- **Roots of $R''(x)$ for $R(x) = X^2 \prod_k (X - C(c_k))$.** Given an injective family
`c : Fin N → ℝ` of nonzero reals, let `Q = ∏ k, (X - C (c k))` and `R = X ^ 2 * Q`. Then
`R.derivative.derivative` has degree `N`, leading coefficient `(N + 2) * (N + 1)`, and `N` strictly
increasing nonzero simple real roots exhausting all real roots of `R.derivative.derivative`. -/
theorem roots_second_derivative_X_sq_mul_prod {N : ℕ} {c : Fin N → ℝ}
    (hc_inj : Function.Injective c) (hc_nz : ∀ k, c k ≠ 0) :
    let Q : ℝ[X] := ∏ k : Fin N, (X - C (c k))
    let R : ℝ[X] := X ^ 2 * Q
    R.derivative.derivative.natDegree = N ∧
      R.derivative.derivative.leadingCoeff = ((N + 2 : ℝ) * (N + 1 : ℝ)) ∧
      ∃ η : Fin N → ℝ, StrictMono η ∧
        (∀ k : Fin N, η k ≠ 0) ∧
        (∀ k : Fin N, R.derivative.derivative.eval (η k) = 0) ∧
        (∀ x : ℝ, R.derivative.derivative.eval x = 0 ↔ ∃ k, x = η k) ∧
        (∀ k : Fin N, R.derivative.derivative.derivative.eval (η k) ≠ 0) := by
  classical
  intro Q R
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (c k)
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_deg : Q.natDegree = N := by
    rw [natDegree_prod _ _ fun k _ ↦ X_sub_C_ne_zero (c k)]; simp
  have hR_monic : R.Monic := (monic_X_pow 2).mul hQ_monic
  have hR_ne : R ≠ 0 := hR_monic.ne_zero
  have hR_deg : R.natDegree = N + 2 := by
    rw [(monic_X_pow 2).natDegree_mul hQ_monic, natDegree_X_pow, hQ_deg]; omega
  have hR1_deg : R.derivative.natDegree = N + 1 := by rw [natDegree_derivative, hR_deg]; omega
  have hR2_deg : R.derivative.derivative.natDegree = N := by
    rw [natDegree_derivative, hR1_deg]; omega
  have hR2_lc : R.derivative.derivative.leadingCoeff = ((N + 2 : ℝ) * (N + 1 : ℝ)) := by
    rw [leadingCoeff_derivative, leadingCoeff_derivative, hR_monic.leadingCoeff, hR_deg, hR1_deg]
    push_cast; ring
  have hQ_roots : Q.roots = (Finset.univ : Finset (Fin N)).val.map c := by
    dsimp [Q]; rw [roots_prod _ _ hQ_ne]; simp_rw [roots_X_sub_C]; rw [Multiset.bind_singleton]
  have hR_roots : R.roots = 2 • ({0} : Multiset ℝ) + Q.roots := by
    dsimp [R]; rw [roots_mul hR_ne, roots_X_pow]
  have hR_splits : R.Splits := by
    rw [splits_iff_card_roots, hR_roots, hQ_roots, hR_deg]; simp; omega
  have hQ0_ne : Q.eval 0 ≠ 0 := by
    dsimp [Q]; rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by simp [hc_nz k]
  have hR_mult : ∀ x : ℝ, R.rootMultiplicity x ≤ 2 := by
    intro x
    rw [← count_roots, hR_roots, Multiset.count_add, Multiset.count_nsmul]
    by_cases hx0 : x = 0
    · subst hx0
      have hQ_count0 : Q.roots.count 0 = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hQ0_ne ((mem_roots hQ_ne).mp hmem)
      simp [hQ_count0]
    · have h0_count : ({0} : Multiset ℝ).count x = 0 := by simp [hx0]
      have hQ_le1 : Q.roots.count x ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp (hQ_roots ▸ Finset.univ.nodup.map hc_inj) x
      omega
  obtain ⟨hR1_ne, hR1_splits, hR1_mult⟩ :=
    splits_derivative_and_rootMultiplicity_drop hR_splits (by omega) (M := 2) (by omega) hR_mult
  have hR1_le1 : ∀ x : ℝ, R.derivative.rootMultiplicity x ≤ 1 :=
    fun x ↦ (hR1_mult x).trans (by simp)
  obtain ⟨c', β, -, hβ_mono, hR1_eq⟩ :=
    exists_strictMono_prod_of_splits_le_one hR1_ne hR1_splits hR1_deg hR1_le1
  have hβ_roots : ∀ j : Fin (N + 1), R.derivative.eval (β j) = 0 := by
    intro j
    rw [hR1_eq, eval_mul, eval_C, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)]
    · ring
    · simp
  obtain ⟨η, hη_mono, -, -, hη_roots, hη_all, hη_simple⟩ :=
    exists_strictMono_roots_derivative hβ_mono hR1_ne hR1_deg hβ_roots
  have hR2_zero_ne : R.derivative.derivative.eval 0 ≠ 0 := by
    dsimp [R]; rw [second_derivative_X_sq_mul]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have : 2 * Q.eval 0 + 4 * 0 * Q.derivative.eval 0 + 0 ^ 2 * Q.derivative.derivative.eval 0 =
        2 * Q.eval 0 := by ring
    rw [this]; exact mul_ne_zero two_ne_zero hQ0_ne
  have hη_nz : ∀ k : Fin N, η k ≠ 0 := fun k hk ↦ hR2_zero_ne (hk ▸ hη_roots k)
  exact ⟨hR2_deg, hR2_lc, η, hη_mono, hη_nz, hη_roots, hη_all, hη_simple⟩

/-- For `Q = ∏ k : Fin N, (X - C (c k))` and `R = X ^ 2 * Q`, at every `x : ℝ` with `0 < x` and
`∀ k, c k < x` we have `0 < Q.eval x * R.derivative.derivative.eval x`. -/
theorem pos_eval_prod_mul_second_derivative_gt {N : ℕ} (c : Fin N → ℝ) {x : ℝ}
    (hx0 : 0 < x) (hxc : ∀ k : Fin N, c k < x) :
    let Q : ℝ[X] := ∏ k : Fin N, (X - C (c k))
    let R : ℝ[X] := X ^ 2 * Q
    0 < Q.eval x * R.derivative.derivative.eval x := by
  classical
  intro Q R
  have hfac_pos : ∀ k : Fin N, 0 < x - c k := fun k ↦ sub_pos.mpr (hxc k)
  have hQ_pos : 0 < Q.eval x := by
    dsimp [Q]; rw [eval_prod]
    exact Finset.prod_pos fun k _ ↦ by simpa using hfac_pos k
  have hQd_nonneg : 0 ≤ Q.derivative.eval x := by
    dsimp [Q]
    rw [derivative_prod_finset, eval_finset_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [derivative_X_sub_C, mul_one, eval_prod]
    exact Finset.prod_nonneg fun j _ ↦ by simpa using (hfac_pos j).le
  have hQdd_nonneg : 0 ≤ Q.derivative.derivative.eval x := by
    dsimp [Q]
    rw [derivative_prod_finset]
    simp_rw [derivative_X_sub_C, mul_one]
    rw [derivative_sum, eval_finset_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [derivative_prod_finset, eval_finset_sum]
    refine Finset.sum_nonneg fun l _ ↦ ?_
    rw [derivative_X_sub_C, mul_one, eval_prod]
    exact Finset.prod_nonneg fun j _ ↦ by simpa using (hfac_pos j).le
  have hRdd_pos : 0 < R.derivative.derivative.eval x := by
    dsimp [R]
    rw [second_derivative_X_sq_mul]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have hterm1 : 0 < 2 * Q.eval x := by linarith
    have hterm2 : 0 ≤ 4 * x * Q.derivative.eval x :=
      mul_nonneg (mul_nonneg (by norm_num) hx0.le) hQd_nonneg
    have hterm3 : 0 ≤ x ^ 2 * Q.derivative.derivative.eval x :=
      mul_nonneg (sq_nonneg x) hQdd_nonneg
    linarith
  exact mul_pos hQ_pos hRdd_pos

/-- For `Q = ∏ k : Fin N, (X - C (c k))` and `R = X ^ 2 * Q`, at every `x : ℝ` with `x < 0` and
`∀ k, x < c k` we also have `0 < Q.eval x * R.derivative.derivative.eval x`. -/
theorem pos_eval_prod_mul_second_derivative_lt {N : ℕ} (c : Fin N → ℝ) {x : ℝ}
    (hx0 : x < 0) (hxc : ∀ k : Fin N, x < c k) :
    let Q : ℝ[X] := ∏ k : Fin N, (X - C (c k))
    let R : ℝ[X] := X ^ 2 * Q
    0 < Q.eval x * R.derivative.derivative.eval x := by
  intro Q R
  let c' : Fin N → ℝ := fun k ↦ -c k
  let Q' : ℝ[X] := ∏ k : Fin N, (X - C (c' k))
  let R' : ℝ[X] := X ^ 2 * Q'
  have hpos' : 0 < Q'.eval (-x) * R'.derivative.derivative.eval (-x) :=
    pos_eval_prod_mul_second_derivative_gt c' (neg_pos.mpr hx0)
      (fun k ↦ by dsimp [c']; linarith [hxc k])
  have hQ_comp : Q.comp (-X) = C ((-1 : ℝ) ^ N) * Q' := by
    dsimp [Q, Q', c']
    rw [prod_comp]
    have h1 : ∀ k : Fin N, (X - C (c k)).comp (-X) = C (-1 : ℝ) * (X - C (-c k)) := by
      intro k
      ext m
      simp [sub_comp, X_comp, C_comp]
      ring
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow]
  have hR_comp : R.comp (-X) = C ((-1 : ℝ) ^ N) * R' := by
    dsimp [R, R']
    rw [mul_comp, pow_comp, X_comp, neg_sq, hQ_comp]
    ring
  have hderiv_comp_negX : ∀ P : ℝ[X], (P.comp (-X)).derivative = -(P.derivative.comp (-X)) := by
    intro P
    rw [derivative_comp, derivative_neg, derivative_X]
    ring
  have hR2_comp :
      R.derivative.derivative.comp (-X) = C ((-1 : ℝ) ^ N) * R'.derivative.derivative := by
    have hd1 : (R.comp (-X)).derivative = -(R.derivative.comp (-X)) := hderiv_comp_negX R
    have hd2 : (R.comp (-X)).derivative.derivative = R.derivative.derivative.comp (-X) := by
      rw [hd1, derivative_neg, hderiv_comp_negX, neg_neg]
    rw [← hd2, hR_comp, derivative_C_mul, derivative_C_mul]
  have hQ_eval : Q.eval x = ((-1 : ℝ) ^ N) * Q'.eval (-x) := by
    have := congr_arg (eval (-x)) hQ_comp
    simpa [eval_comp] using this
  have hR2_eval : R.derivative.derivative.eval x =
      ((-1 : ℝ) ^ N) * R'.derivative.derivative.eval (-x) := by
    have := congr_arg (eval (-x)) hR2_comp
    simpa [eval_comp] using this
  rw [hQ_eval, hR2_eval]
  have hsq : ((-1 : ℝ) ^ N) * ((-1 : ℝ) ^ N) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    0 < Q'.eval (-x) * R'.derivative.derivative.eval (-x) := hpos'
    _ = (((-1 : ℝ) ^ N) * ((-1 : ℝ) ^ N)) *
          (Q'.eval (-x) * R'.derivative.derivative.eval (-x)) := by rw [hsq, one_mul]
    _ = ((-1 : ℝ) ^ N * Q'.eval (-x)) *
          ((-1 : ℝ) ^ N * R'.derivative.derivative.eval (-x)) := by ring

/-- **Algebraic Wronskian sum-of-squares identity.** For any finite family `c : ι → ℝ`, the monic
product `Q = ∏ k ∈ s, (X - C (c k))` satisfies
`Q.derivative ^ 2 - Q * Q.derivative.derivative = ∑ k ∈ s, (∏ j ∈ s.erase k, (X - C (c j))) ^ 2`. -/
theorem derivative_sq_sub_mul_second_derivative_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ι → ℝ) :
    let Q : ℝ[X] := ∏ k ∈ s, (X - C (c k))
    Q.derivative ^ 2 - Q * Q.derivative.derivative =
      ∑ k ∈ s, (∏ j ∈ s.erase k, (X - C (c j))) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    dsimp only at ih ⊢
    set P : ℝ[X] := ∏ k ∈ s, (X - C (c k))
    set L : ℝ[X] := X - C (c a)
    have hL1 : L.derivative = 1 := derivative_X_sub_C (c a)
    have hLP1 : (L * P).derivative = P + L * P.derivative := by
      rw [derivative_mul, hL1, one_mul]
    have hLP2 :
        (L * P).derivative.derivative = 2 * P.derivative + L * P.derivative.derivative := by
      rw [hLP1, derivative_add, derivative_mul, hL1, one_mul]
      ring
    have halg : (L * P).derivative ^ 2 - (L * P) * (L * P).derivative.derivative =
        P ^ 2 + L ^ 2 * (P.derivative ^ 2 - P * P.derivative.derivative) := by
      rw [hLP2, hLP1]; ring
    rw [Finset.prod_insert ha, halg, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hak : a ≠ k := fun h ↦ ha (h ▸ hk)
    have hanot : a ∉ s.erase k := fun h ↦ ha (Finset.erase_subset k s h)
    rw [← mul_pow, Finset.erase_insert_of_ne hak, Finset.prod_insert hanot]

/-- **Strict positivity of $4 Q'(x)^2 - 2 Q(x) Q''(x)$.** Given `1 ≤ N` and an injective family
`c : Fin N → ℝ`, let `Q = ∏ k : Fin N, (X - C (c k))`. Then for every `x : ℝ`,
`0 < 4 * (Q.derivative.eval x) ^ 2 - 2 * Q.eval x * Q.derivative.derivative.eval x`. -/
theorem four_mul_derivative_sq_sub_two_mul_pos {N : ℕ} (hN : 1 ≤ N) {c : Fin N → ℝ}
    (hc_inj : Function.Injective c) (x : ℝ) :
    let Q : ℝ[X] := ∏ k : Fin N, (X - C (c k))
    0 < 4 * (Q.derivative.eval x) ^ 2 - 2 * Q.eval x * Q.derivative.derivative.eval x := by
  classical
  intro Q
  have hid := congr_arg (eval x)
    (derivative_sq_sub_mul_second_derivative_prod (Finset.univ : Finset (Fin N)) c)
  simp only [eval_sub, eval_pow, eval_mul] at hid
  rw [eval_finset_sum] at hid
  simp only [eval_pow] at hid
  have hsum_pos : 0 < ∑ k : Fin N, ((∏ j ∈ Finset.univ.erase k, (X - C (c j))).eval x) ^ 2 := by
    have hex_nz : ∃ k₀ : Fin N, (∏ j ∈ Finset.univ.erase k₀, (X - C (c j))).eval x ≠ 0 := by
      by_cases hx : ∃ k₀ : Fin N, c k₀ = x
      · rcases hx with ⟨k₀, rfl⟩
        refine ⟨k₀, ?_⟩
        rw [eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        have hjk : j ≠ k₀ := Finset.ne_of_mem_erase hj
        simp [sub_ne_zero.mpr (hc_inj.ne hjk.symm)]
      · push Not at hx
        refine ⟨⟨0, hN⟩, ?_⟩
        rw [eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
        simp [sub_ne_zero.mpr (hx j).symm]
    rcases hex_nz with ⟨k₀, hk₀⟩
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
  have hdecomp :
      4 * (Q.derivative.eval x) ^ 2 - 2 * Q.eval x * Q.derivative.derivative.eval x =
        2 * ((Q.derivative.eval x) ^ 2 - Q.eval x * Q.derivative.derivative.eval x) +
          2 * (Q.derivative.eval x) ^ 2 := by ring
  rw [hdecomp, show (Q.derivative.eval x) ^ 2 - Q.eval x * Q.derivative.derivative.eval x =
      ∑ k : Fin N, ((∏ j ∈ Finset.univ.erase k, (X - C (c j))).eval x) ^ 2 from hid]
  have hsq : 0 ≤ 2 * (Q.derivative.eval x) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

/-! ### 2. Hyperelliptic oval Jordan-curve theorem -/

/-- Closed hyperelliptic oval locus in `ℝ²` over `[a, b]` around the midline `y = s x` with
vertical half-width squared `φ x`:
`{p : ℝ² | p 0 ∈ Set.Icc a b ∧ (p 1 - s (p 0)) ^ 2 = φ (p 0)}`. -/
@[expose]
def ovalSet (a b : ℝ) (s φ : ℝ → ℝ) : Set ℝ² :=
  {p : ℝ² | p 0 ∈ Icc a b ∧ (p 1 - s (p 0)) ^ 2 = φ (p 0)}

/-- Definitional unfolding of `ovalSet`. -/
theorem ovalSet_def (a b : ℝ) (s φ : ℝ → ℝ) :
    ovalSet a b s φ = {p : ℝ² | p 0 ∈ Icc a b ∧ (p 1 - s (p 0)) ^ 2 = φ (p 0)} := rfl

/-- Pointwise membership criterion for `ovalSet`. -/
@[simp, grind =]
theorem mem_ovalSet {a b : ℝ} {s φ : ℝ → ℝ} {p : ℝ²} :
    p ∈ ovalSet a b s φ ↔ p 0 ∈ Icc a b ∧ (p 1 - s (p 0)) ^ 2 = φ (p 0) := Iff.rfl

/-- **Hyperelliptic oval Jordan-curve theorem.** Given `a < b`, a function `s : ℝ → ℝ` continuous
on `[a, b]`, and `φ : ℝ → ℝ` continuous on `[a, b]` with `φ a = 0`, `φ b = 0`, and `0 < φ x` for
all `x ∈ (a, b)`, the locus `ovalSet a b s φ` is a topological Jordan curve in `ℝ²`. -/
theorem isJordanCurve_ovalSet {a b : ℝ} {s φ : ℝ → ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hφ_cont : ContinuousOn φ (Icc a b))
    (hφa : φ a = 0) (hφb : φ b = 0) (hφ_pos : ∀ x ∈ Ioo a b, 0 < φ x) :
    TauCeti.IsJordanCurve (ovalSet a b s φ) := by
  let x₁ : ℝ → ℝ := fun t ↦ a + t * (b - a)
  let x₂ : ℝ → ℝ := fun t ↦ b - (t - 1) * (b - a)
  let γ₁ : ℝ → ℝ² := fun t ↦ toLp 2 ![x₁ t, s (x₁ t) + Real.sqrt (φ (x₁ t))]
  let γ₂ : ℝ → ℝ² := fun t ↦ toLp 2 ![x₂ t, s (x₂ t) - Real.sqrt (φ (x₂ t))]
  let γ : ℝ → ℝ² := fun t ↦ if t ≤ 1 then γ₁ t else γ₂ t
  have hx₁_maps : MapsTo x₁ (Icc (0 : ℝ) 1) (Icc a b) :=
    fun _ ⟨ht0, ht1⟩ ↦ ⟨by nlinarith, by nlinarith⟩
  have hx₂_maps : MapsTo x₂ (Icc (1 : ℝ) 2) (Icc a b) :=
    fun _ ⟨ht1, ht2⟩ ↦ ⟨by nlinarith, by nlinarith⟩
  have hcont_toLp : ∀ {f g : ℝ → ℝ} {S : Set ℝ},
      ContinuousOn f S → ContinuousOn g S →
        ContinuousOn (fun t ↦ (toLp 2 ![f t, g t] : ℝ²)) S := fun {f g _} hf hg ↦ by
    rw [show (fun t ↦ (toLp 2 ![f t, g t] : ℝ²)) = fun t ↦
        f t • EuclideanSpace.single 0 (1 : ℝ) + g t • EuclideanSpace.single 1 (1 : ℝ) by
      ext t i; fin_cases i <;> simp]
    exact (hf.smul continuousOn_const).add (hg.smul continuousOn_const)
  have hx₁_cont : Continuous x₁ := by fun_prop
  have hx₂_cont : Continuous x₂ := by fun_prop
  have hγ₁_cont : ContinuousOn γ₁ (Icc (0 : ℝ) 1) :=
    hcont_toLp hx₁_cont.continuousOn ((hs.comp hx₁_cont.continuousOn hx₁_maps).add
      (Real.continuous_sqrt.comp_continuousOn (hφ_cont.comp hx₁_cont.continuousOn hx₁_maps)))
  have hγ₂_cont : ContinuousOn γ₂ (Icc (1 : ℝ) 2) :=
    hcont_toLp hx₂_cont.continuousOn ((hs.comp hx₂_cont.continuousOn hx₂_maps).sub
      (Real.continuous_sqrt.comp_continuousOn (hφ_cont.comp hx₂_cont.continuousOn hx₂_maps)))
  have hγ_match1 : γ₁ 1 = γ₂ 1 := by
    ext i; fin_cases i <;> simp [γ₁, γ₂, x₁, x₂, hφb]
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 2) := by
    rw [(Icc_union_Icc_eq_Icc zero_le_one (by norm_num : (1 : ℝ) ≤ 2)).symm]
    refine ContinuousOn.union_of_isClosed (hγ₁_cont.congr fun t ht ↦ ite_eq_left ht.2)
      (hγ₂_cont.congr fun t ht ↦ ?_) isClosed_Icc isClosed_Icc
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [γ, hγ_match1]
    · exact ite_eq_right (not_le.mpr hlt)
  have hγ_closed : γ 0 = γ 2 := by
    have h0 : γ 0 = γ₁ 0 := by dsimp [γ]; norm_num
    have h2 : γ 2 = γ₂ 2 := by dsimp [γ]; norm_num
    have hx22 : x₂ 2 = a := by dsimp [x₂]; ring
    rw [h0, h2]; ext i; fin_cases i <;> simp [γ₁, γ₂, x₁, hx22, hφa]
  have hφ_nonneg : ∀ x ∈ Icc a b, 0 ≤ φ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hxa; · simp [hφa]
    rcases eq_or_lt_of_le hx.2 with rfl | hxb; · simp [hφb]
    exact (hφ_pos x ⟨hxa, hxb⟩).le
  have hcross_absurd : ∀ {u v : ℝ}, u ≤ 1 → 1 < v → v < 2 → γ₁ u = γ₂ v → False :=
    fun {u v} _ hv1 hv2 huv ↦ by
      have hc0 : (γ₁ u) 0 = (γ₂ v) 0 := congr_arg (fun p : ℝ² ↦ p 0) huv
      have hc1 : (γ₁ u) 1 = (γ₂ v) 1 := congr_arg (fun p : ℝ² ↦ p 1) huv
      simp only [γ₁, γ₂, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
      have hsqrt0 : Real.sqrt (φ (x₂ v)) = 0 := by rw [hc0] at hc1; linarith
      have hx2_Ioo : x₂ v ∈ Ioo a b := ⟨by dsimp [x₂]; nlinarith, by dsimp [x₂]; nlinarith⟩
      linarith [Real.sqrt_pos.mpr (hφ_pos (x₂ v) hx2_Ioo)]
  have hγ_left : ∀ {t : ℝ}, t ≤ 1 → γ t = γ₁ t := fun ht ↦ ite_eq_left ht
  have hγ_right : ∀ {t : ℝ}, 1 < t → γ t = γ₂ t := fun ht ↦ ite_eq_right (not_le.mpr ht)
  have hγ_inj : InjOn γ (Ico (0 : ℝ) 2) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    by_cases h1 : t₁ ≤ 1 <;> by_cases h2 : t₂ ≤ 1
    · rw [hγ_left h1, hγ_left h2] at heq
      have hc0 := congr_arg (fun p : ℝ² ↦ p 0) heq
      simp only [γ₁, x₁, Matrix.cons_val_zero] at hc0; nlinarith
    · push Not at h2
      rw [hγ_left h1, hγ_right h2] at heq
      exact (hcross_absurd h1 h2 ht₂.2 heq).elim
    · push Not at h1
      rw [hγ_right h1, hγ_left h2] at heq
      exact (hcross_absurd h2 h1 ht₁.2 heq.symm).elim
    · push Not at h1 h2
      rw [hγ_right h1, hγ_right h2] at heq
      have hc0 := congr_arg (fun p : ℝ² ↦ p 0) heq
      simp only [γ₂, x₂, Matrix.cons_val_zero] at hc0; nlinarith
  have hγ_img : γ '' Icc (0 : ℝ) 2 = ovalSet a b s φ := by
    ext p; constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases hle : t ≤ 1
      · rw [hγ_left hle, mem_ovalSet]
        have hxt := hx₁_maps ⟨ht.1, hle⟩
        simp only [γ₁, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
        exact ⟨hxt, Real.sq_sqrt (hφ_nonneg _ hxt)⟩
      · push Not at hle
        rw [hγ_right hle, mem_ovalSet]
        have hxt := hx₂_maps ⟨hle.le, ht.2⟩
        simp only [γ₂, Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel_left, neg_sq]
        exact ⟨hxt, Real.sq_sqrt (hφ_nonneg _ hxt)⟩
    · rintro ⟨hp0, hp1⟩
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hba_ne : b - a ≠ 0 := hba_pos.ne'
      have hsq_eq : (p 1 - s (p 0)) ^ 2 = (Real.sqrt (φ (p 0))) ^ 2 := by
        rw [hp1, Real.sq_sqrt (hφ_nonneg _ hp0)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hplus | hminus
      · let t := (p 0 - a) / (b - a)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp0.1) hba_pos.le
        have ht1 : t ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right hp0.2 a)
        refine ⟨t, ⟨ht0, ht1.trans (by norm_num)⟩, ?_⟩
        have hxt : x₁ t = p 0 := by dsimp [x₁, t]; field_simp; ring
        rw [hγ_left ht1]; ext i; fin_cases i <;> simp [γ₁, hxt]; linarith
      · let t := 1 + (b - p 0) / (b - a)
        have ht1 : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hp0.2) hba_pos.le)
        have ht2 : t ≤ 2 := by
          linarith [(div_le_one hba_pos).mpr (sub_le_sub_left hp0.1 b)]
        refine ⟨t, ⟨by linarith, ht2⟩, ?_⟩
        have hxt : x₂ t = p 0 := by dsimp [x₂, t]; field_simp; ring
        have hγ₂p : γ₂ t = p := by ext i; fin_cases i <;> simp [γ₂, hxt]; linarith
        rcases eq_or_lt_of_le ht1 with h1_eq | h1_lt
        · rw [← h1_eq] at hγ₂p ⊢
          rw [hγ_left le_rfl, hγ_match1, hγ₂p]
        · rw [hγ_right h1_lt, hγ₂p]
  rw [← hγ_img]
  exact TauCeti.isJordanCurve_image_Icc (by norm_num : (0 : ℝ) < 2) hγ_cont hγ_closed hγ_inj

/-! ### 3. Radial Hessian and gradient formulas on `ℝ²` -/

/-- Squared Euclidean norm `p 0 ^ 2 + p 1 ^ 2` on `ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def normSq2 (p : ℝ²) : ℝ := p 0 ^ 2 + p 1 ^ 2

/-- Definitional unfolding of `normSq2`. -/
theorem normSq2_def (p : ℝ²) : normSq2 p = p 0 ^ 2 + p 1 ^ 2 := rfl

/-- Pointwise evaluation of `normSq2`. -/
@[simp, grind =]
theorem normSq2_apply (p : ℝ²) : normSq2 p = p 0 ^ 2 + p 1 ^ 2 := rfl

/-- `normSq2` is non-negative everywhere on `ℝ²`. -/
theorem normSq2_nonneg (p : ℝ²) : 0 ≤ normSq2 p := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `normSq2 p` equals the squared Euclidean norm `‖p‖ ^ 2` on `ℝ²`. -/
theorem normSq2_eq_norm_sq (p : ℝ²) : normSq2 p = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [normSq2_apply]

/-- `normSq2` is smooth (`C^∞`) on `ℝ²`. -/
theorem contDiff_normSq2 {n : WithTop ℕ∞} : ContDiff ℝ n normSq2 := by
  have h0 : ContDiff ℝ n (fun p : ℝ² ↦ p 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have h1 : ContDiff ℝ n (fun p : ℝ² ↦ p 1) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  exact (h0.pow 2).add (h1.pow 2)

private lemma continuous_normSq2 : Continuous normSq2 := (contDiff_normSq2 (n := 0)).continuous
private lemma differentiable_normSq2 : Differentiable ℝ normSq2 :=
  (contDiff_normSq2 (n := 1)).differentiable one_ne_zero

private lemma diffAt_radial {g : ℝ → ℝ} {p : ℝ²} (hg : DifferentiableAt ℝ g (normSq2 p)) :
    DifferentiableAt ℝ (fun q : ℝ² ↦ g (normSq2 q)) p :=
  hg.comp p differentiable_normSq2.differentiableAt

/-- Smoothness composition rule for a radial function `q ↦ g (normSq2 q)`. -/
theorem contDiffAt_radial {g : ℝ → ℝ} {p : ℝ²} {n : WithTop ℕ∞}
    (hg : ContDiffAt ℝ n g (normSq2 p)) :
    ContDiffAt ℝ n (fun q : ℝ² ↦ g (normSq2 q)) p :=
  hg.fun_comp p contDiff_normSq2.contDiffAt

/-- First coordinate partial derivative `∂_u (g ∘ normSq2)` of a radial function on `ℝ²`. -/
theorem radial_partialU {g : ℝ → ℝ} {p : ℝ²} (hg : DifferentiableAt ℝ g (normSq2 p)) :
    WaveFront.partialU (fun q : ℝ² ↦ g (normSq2 q)) p = 2 * p 0 * deriv g (normSq2 p) := by
  rw [WaveFront.partialU_eq_deriv (diffAt_radial hg)]
  have hslice : HasDerivAt (fun u : ℝ ↦ normSq2 (toLp 2 ![u, p 1])) (2 * p 0) (p 0) := by
    rw [show (fun u : ℝ ↦ normSq2 (toLp 2 ![u, p 1])) = fun u ↦ u ^ 2 + p 1 ^ 2 by ext u; simp]
    simpa [two_mul] using (hasDerivAt_pow 2 (p 0)).add_const (p 1 ^ 2)
  have hg' : HasDerivAt g (deriv g (normSq2 p)) (normSq2 (toLp 2 ![p 0, p 1])) := by
    simpa [normSq2] using hg.hasDerivAt
  have hcomp : HasDerivAt (fun u : ℝ ↦ g (normSq2 (toLp 2 ![u, p 1])))
      (deriv g (normSq2 p) * (2 * p 0)) (p 0) := hg'.comp (p 0) hslice
  rw [hcomp.deriv]; ring

/-- Second coordinate partial derivative `∂_v (g ∘ normSq2)` of a radial function on `ℝ²`. -/
theorem radial_partialV {g : ℝ → ℝ} {p : ℝ²} (hg : DifferentiableAt ℝ g (normSq2 p)) :
    WaveFront.partialV (fun q : ℝ² ↦ g (normSq2 q)) p = 2 * p 1 * deriv g (normSq2 p) := by
  rw [WaveFront.partialV_eq_deriv (diffAt_radial hg)]
  have hslice : HasDerivAt (fun v : ℝ ↦ normSq2 (toLp 2 ![p 0, v])) (2 * p 1) (p 1) := by
    rw [show (fun v : ℝ ↦ normSq2 (toLp 2 ![p 0, v])) = fun v ↦ p 0 ^ 2 + v ^ 2 by ext v; simp]
    simpa [two_mul] using (hasDerivAt_pow 2 (p 1)).const_add (p 0 ^ 2)
  have hg' : HasDerivAt g (deriv g (normSq2 p)) (normSq2 (toLp 2 ![p 0, p 1])) := by
    simpa [normSq2] using hg.hasDerivAt
  have hcomp : HasDerivAt (fun v : ℝ ↦ g (normSq2 (toLp 2 ![p 0, v])))
      (deriv g (normSq2 p) * (2 * p 1)) (p 1) := hg'.comp (p 1) hslice
  rw [hcomp.deriv]; ring

private lemma radial_c2_helpers {g : ℝ → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ 2 g (normSq2 p)) :
    (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g (normSq2 q)) ∧ DifferentiableAt ℝ (deriv g) (normSq2 p) :=
  ⟨continuous_normSq2.continuousAt.eventually
      ((hg.eventually (by simp)).mono fun _ hr ↦ hr.differentiableAt (by norm_num)),
    ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero⟩

private lemma diffAt_coord (i : Fin 2) (p : ℝ²) : DifferentiableAt ℝ (fun q : ℝ² ↦ q i) p :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).differentiableAt

private lemma partialU_coord0 (p : ℝ²) : WaveFront.partialU (fun q : ℝ² ↦ q 0) p = 1 := by
  rw [WaveFront.partialU_eq_deriv (diffAt_coord 0 p)]; simp

private lemma partialU_coord1 (p : ℝ²) : WaveFront.partialU (fun q : ℝ² ↦ q 1) p = 0 := by
  rw [WaveFront.partialU_eq_deriv (diffAt_coord 1 p)]; simp

private lemma partialV_coord1 (p : ℝ²) : WaveFront.partialV (fun q : ℝ² ↦ q 1) p = 1 := by
  rw [WaveFront.partialV_eq_deriv (diffAt_coord 1 p)]; simp

/-- Second pure coordinate partial `∂_u ∂_u (g ∘ normSq2)` of a $C^2$ radial function on `ℝ²`. -/
theorem radial_partialUU {g : ℝ → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ 2 g (normSq2 p)) :
    WaveFront.partialU (WaveFront.partialU (fun q : ℝ² ↦ g (normSq2 q))) p =
      2 * deriv g (normSq2 p) + 4 * p 0 ^ 2 * iteratedDeriv 2 g (normSq2 p) := by
  obtain ⟨hg_ev, hdg⟩ := radial_c2_helpers hg
  have hev : WaveFront.partialU (fun q : ℝ² ↦ g (normSq2 q)) =ᶠ[𝓝 p]
      fun q ↦ (2 * q 0) * deriv g (normSq2 q) := hg_ev.mono fun _ hq ↦ radial_partialU hq
  rw [WaveFront.partialU_def, hev.fderiv_eq, ← WaveFront.partialU_def,
    WaveFront.partialU_mul ((differentiableAt_const 2).fun_mul (diffAt_coord 0 p))
      (diffAt_radial hdg),
    WaveFront.partialU_mul (differentiableAt_const 2) (diffAt_coord 0 p),
    WaveFront.partialU_const, partialU_coord0, radial_partialU hdg,
    iteratedDeriv_succ, iteratedDeriv_one]; ring

/-- Second pure coordinate partial `∂_v ∂_v (g ∘ normSq2)` of a $C^2$ radial function on `ℝ²`. -/
theorem radial_partialVV {g : ℝ → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ 2 g (normSq2 p)) :
    WaveFront.partialV (WaveFront.partialV (fun q : ℝ² ↦ g (normSq2 q))) p =
      2 * deriv g (normSq2 p) + 4 * p 1 ^ 2 * iteratedDeriv 2 g (normSq2 p) := by
  obtain ⟨hg_ev, hdg⟩ := radial_c2_helpers hg
  have hev : WaveFront.partialV (fun q : ℝ² ↦ g (normSq2 q)) =ᶠ[𝓝 p]
      fun q ↦ (2 * q 1) * deriv g (normSq2 q) := hg_ev.mono fun _ hq ↦ radial_partialV hq
  rw [WaveFront.partialV_def, hev.fderiv_eq, ← WaveFront.partialV_def,
    WaveFront.partialV_mul ((differentiableAt_const 2).fun_mul (diffAt_coord 1 p))
      (diffAt_radial hdg),
    WaveFront.partialV_mul (differentiableAt_const 2) (diffAt_coord 1 p),
    WaveFront.partialV_const, partialV_coord1, radial_partialV hdg,
    iteratedDeriv_succ, iteratedDeriv_one]; ring

/-- Mixed second coordinate partial `∂_u ∂_v (g ∘ normSq2)` of a $C^2$ radial function on `ℝ²`. -/
theorem radial_partialUV {g : ℝ → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ 2 g (normSq2 p)) :
    WaveFront.partialU (WaveFront.partialV (fun q : ℝ² ↦ g (normSq2 q))) p =
      4 * p 0 * p 1 * iteratedDeriv 2 g (normSq2 p) := by
  obtain ⟨hg_ev, hdg⟩ := radial_c2_helpers hg
  have hev : WaveFront.partialV (fun q : ℝ² ↦ g (normSq2 q)) =ᶠ[𝓝 p]
      fun q ↦ (2 * q 1) * deriv g (normSq2 q) := hg_ev.mono fun _ hq ↦ radial_partialV hq
  rw [WaveFront.partialU_def, hev.fderiv_eq, ← WaveFront.partialU_def,
    WaveFront.partialU_mul ((differentiableAt_const 2).fun_mul (diffAt_coord 1 p))
      (diffAt_radial hdg),
    WaveFront.partialU_mul (differentiableAt_const 2) (diffAt_coord 1 p),
    WaveFront.partialU_const, partialU_coord1, radial_partialU hdg,
    iteratedDeriv_succ, iteratedDeriv_one]; ring

/-- **Radial Hessian determinant formula on `ℝ²`.** For `f(q) = g(normSq2 q)` with `g` $C^2$ at
`normSq2 p`,
`f_{uu}(p) f_{vv}(p) - f_{uv}(p)^2 = 4 g'(r) (g'(r) + 2 r g''(r))` where `r = normSq2 p`. -/
theorem radial_hessian_det {g : ℝ → ℝ} {p : ℝ²} (hg : ContDiffAt ℝ 2 g (normSq2 p)) :
    WaveFront.partialU (WaveFront.partialU (fun q : ℝ² ↦ g (normSq2 q))) p *
        WaveFront.partialV (WaveFront.partialV (fun q : ℝ² ↦ g (normSq2 q))) p -
      WaveFront.partialU (WaveFront.partialV (fun q : ℝ² ↦ g (normSq2 q))) p ^ 2 =
      4 * deriv g (normSq2 p) *
        (deriv g (normSq2 p) + 2 * normSq2 p * iteratedDeriv 2 g (normSq2 p)) := by
  rw [radial_partialUU hg, radial_partialVV hg, radial_partialUV hg]
  simp only [normSq2_apply]; ring

/-- **Nonvanishing Fréchet derivative of a radial function away from the origin.** If `H : ℝ → ℝ`
is differentiable at `normSq2 p`, `normSq2 p ≠ 0`, and `deriv H (normSq2 p) ≠ 0`, then
`fderiv ℝ (fun q : ℝ² ↦ H (normSq2 q)) p ≠ 0`. -/
theorem radial_fderiv_ne_zero {H : ℝ → ℝ} {p : ℝ²} (hH : DifferentiableAt ℝ H (normSq2 p))
    (hp : normSq2 p ≠ 0) (hdH : deriv H (normSq2 p) ≠ 0) :
    fderiv ℝ (fun q : ℝ² ↦ H (normSq2 q)) p ≠ 0 := by
  rw [WaveFront.fderiv_ne_zero_iff_partialU_or_partialV, radial_partialU hH, radial_partialV hH]
  have hp01 : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra h; push Not at h; exact hp (by simp [normSq2, h.1, h.2])
  rcases hp01 with hp0 | hp1
  · exact Or.inl (mul_ne_zero (mul_ne_zero two_ne_zero hp0) hdH)
  · exact Or.inr (mul_ne_zero (mul_ne_zero two_ne_zero hp1) hdH)

end

end Papers.arxiv_1306_3483
