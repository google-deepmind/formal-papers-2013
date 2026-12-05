module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sian-Jheng Lin, Wei-Ho Chung, "Novel
   Repair-by-Transfer Codes and Systematic Exact-MBR Codes with Lower Complexities and Smaller
   Field Sizes", arXiv:1309.3752 (v1), https://arxiv.org/abs/1309.3752v1. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_1309_3752.Basic
public import Papers.arxiv_1309_3752.PSRS
public import Papers.arxiv_1309_3752.RepairByTransfer
public import Papers.arxiv_1309_3752.SystematicExactMBR
public import Papers.arxiv_1309_3752.SystematicRBT

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact-MBR Comparisons, End-to-End RBT Bridges, and Appendix A Formalization Note

Formalizes Section 5.2 (Rashmi et al. Cauchy systematic Exact-MBR construction and its
`n ≤ q + k - d` vs `n ≤ q` field-size comparison), Appendix A's primitive-element field-size
bound `n ≤ q - 1`, end-to-end storage/systematic RBT bridges (`Section 3.2–3.3`), and a
genuine-carrier counterexample documenting the `gcd(g_0, g_1) = g_0` typo in Appendix A.1.

## Main declarations

- `Papers.arxiv_1309_3752.rashmiCauchyLeft` and
  `Papers.arxiv_1309_3752.rashmiCauchyRight`: Rashmi et al.'s Cauchy systematic Exact-MBR
  encoding submatrices (Eq. (51)).
- `Papers.arxiv_1309_3752.exists_isExactMBREncodingMatrix_rashmiCauchy`: feasibility of
  Rashmi et al.'s Cauchy matrix for `n - k + d ≤ |F|` (`Section 5.2`).
- `Papers.arxiv_1309_3752.rashmi_fieldBound_le_psrs_fieldBound`: field-size comparison
  `q + k - d ≤ q` (`Section 5.2`).
- `Papers.arxiv_1309_3752.exists_distinct_powers_of_le_card_sub_one`: primitive-root
  evaluation condition for `n ≤ |F| - 1` (`Appendix A`).
- `Papers.arxiv_1309_3752.rbtFullReconstruct_fromSymmetrized` and
  `Papers.arxiv_1309_3752.rbtSymmetrize_sysRBT_topRight`: end-to-end storage and systematic
  visibility bridges (`Section 3.2–3.3`).
- `Papers.arxiv_1309_3752.appendixA_gcd_counterexample`: concrete counterexample in `ZMod 7`
  for the Appendix A.1 claim `gcd(g_0, g_1) = g_0` and `g_0 ∣ c(x)`.

## Source correspondence

- `arXiv:1309.3752v1`, Sections 3.2–3.3 and Section 5.2 (Table 2, Eq. (51)).
- `arXiv:1309.3752v1`, Appendix A (lines 757–760).

## Formalization notes

- Appendix A.1 (line 760) writes `gcd(g_0(x), g_1(x)) = g_0(x)` divides `c(x)` and identifies
  the `(n, k, d)` PSRS code with the `(n, d)` RS code of generator `g_0`. Since `k ≤ d` implies
  `n - d ≤ n - k`, `g_1` divides `g_0`, so `gcd(g_0, g_1) ∼ g_1` and `g_1 ∣ c(x)` (proved in
  `PSRS.lean`), whereas `g_0` fails to divide `c(x)` whenever `k < d` and `b ≠ 0`
  (`appendixA_gcd_counterexample`).
-/

namespace Papers.arxiv_1309_3752

open Finset Matrix Polynomial

private lemma cauchySys_rashmi_det_ne_zero {F : Type*} [Field F] {k m d : ℕ}
    {x : Fin m → F} {y : Fin (k + d) → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (g : (Fin k ⊕ Fin d) ↪ Fin k ⊕ Fin m) :
    ((fromBlocks (1 : Matrix (Fin k) (Fin k) F) (0 : Matrix (Fin k) (Fin d) F)
        (Matrix.of fun i (j : Fin k) ↦ (x i - y ⟨j.1, by omega⟩)⁻¹)
        (Matrix.of fun i (j : Fin d) ↦ (x i - y ⟨k + j.1, by omega⟩)⁻¹)).submatrix
      g id).det ≠ 0 := by
  classical
  set Ck : Matrix (Fin m) (Fin k) F :=
    Matrix.of fun i (j : Fin k) ↦ (x i - y ⟨j.1, by omega⟩)⁻¹
  set Cd : Matrix (Fin m) (Fin d) F :=
    Matrix.of fun i (j : Fin d) ↦ (x i - y ⟨k + j.1, by omega⟩)⁻¹
  set M := (fromBlocks (1 : Matrix (Fin k) (Fin k) F)
    (0 : Matrix (Fin k) (Fin d) F) Ck Cd).submatrix g id
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let a : Fin k → F := fun i ↦ v (Sum.inl i)
  let b : Fin d → F := fun j ↦ v (Sum.inr j)
  have ha_hit : ∀ r (i : Fin k), g r = Sum.inl i → a i = 0 := by
    intro r i hr
    have hr0 := congr_fun hv r
    simp only [M, mulVec, dotProduct, submatrix_apply, id_eq, hr,
      Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply,
      zero_mul, sum_const_zero, add_zero, Matrix.one_apply] at hr0
    simpa [a] using hr0
  let remL : Finset (Fin k) := univ.filter fun i ↦ ∀ r, g r ≠ Sum.inl i
  let hitL : Finset (Fin k) := univ.filter fun i ↦ ∃ r, g r = Sum.inl i
  let topR : Finset (Fin k ⊕ Fin d) := univ.filter fun r ↦ ∃ i, g r = Sum.inl i
  let botR : Finset (Fin k ⊕ Fin d) := univ.filter fun r ↦ ∃ j, g r = Sum.inr j
  have htop_bij : topR.card = hitL.card := by
    refine Finset.card_bij (fun r hr ↦ by
      have := (mem_filter.mp hr).2
      exact Classical.choose this) ?_ ?_ ?_
    · intro r hr
      simp only [hitL, mem_filter, mem_univ, true_and]
      exact ⟨r, Classical.choose_spec (mem_filter.mp hr).2⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := Classical.choose_spec (mem_filter.mp hr₁).2
      have h2 := Classical.choose_spec (mem_filter.mp hr₂).2
      exact g.injective (h1.trans ((congrArg Sum.inl heq).trans h2.symm))
    · intro i hi
      obtain ⟨r, hr⟩ := (mem_filter.mp hi).2
      have hmem : r ∈ topR := mem_filter.mpr ⟨mem_univ r, ⟨i, hr⟩⟩
      refine ⟨r, hmem, ?_⟩
      have hspec := Classical.choose_spec (mem_filter.mp hmem).2
      exact Sum.inl.inj (hspec.symm.trans hr)
  have hsplitR : topR.card + botR.card = k + d := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k ⊕ Fin d)))
      (p := fun r ↦ ∃ i, g r = Sum.inl i)
    have hbot_eq : (univ.filter fun r : Fin k ⊕ Fin d ↦ ¬ ∃ i, g r = Sum.inl i) = botR := by
      ext r
      simp only [botR, mem_filter, mem_univ, true_and]
      rcases g r with i | j <;> simp
    rw [hbot_eq, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    exact h
  have hsplitL : hitL.card + remL.card = k := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      (p := fun i ↦ ∃ r, g r = Sum.inl i)
    have hrem_eq : (univ.filter fun i : Fin k ↦ ¬ ∃ r, g r = Sum.inl i) = remL := by
      ext i
      simp [remL]
    rw [hrem_eq, card_univ, Fintype.card_fin] at h
    exact h
  have hcard_eq : botR.card = remL.card + d := by omega
  let eR : Fin botR.card ≃ botR := (botR.equivFin).symm
  let eC : Fin botR.card ≃ remL ⊕ Fin d :=
    ((finCongr hcard_eq).trans finSumFinEquiv.symm).trans
      ((remL.equivFin.sumCongr (Equiv.refl (Fin d))).symm)
  let xRow : Fin botR.card → F := fun r ↦
    x (Classical.choose (mem_filter.mp (eR r).2).2)
  let yCol : Fin botR.card → F := fun c ↦
    match eC c with
    | Sum.inl i => y ⟨i.1.1, by omega⟩
    | Sum.inr j => y ⟨k + j.1, by omega⟩
  have hxRow_inj : Function.Injective xRow := by
    intro r₁ r₂ heq
    have hx' := hx heq
    have h1 := Classical.choose_spec (mem_filter.mp (eR r₁).2).2
    have h2 := Classical.choose_spec (mem_filter.mp (eR r₂).2).2
    exact eR.injective (Subtype.ext (g.injective (h1.trans ((congrArg Sum.inr hx').trans h2.symm))))
  have hyCol_inj : Function.Injective yCol := by
    intro c₁ c₂ heq
    apply eC.injective
    rcases hc1 : eC c₁ with i₁ | j₁ <;> rcases hc2 : eC c₂ with i₂ | j₂
    · simp only [yCol, hc1, hc2] at heq
      have hval := congrArg (Fin.val : Fin (k + d) → ℕ) (hy heq)
      exact congrArg Sum.inl (Subtype.ext (Fin.ext hval))
    · simp only [yCol, hc1, hc2] at heq
      have hval := congrArg (Fin.val : Fin (k + d) → ℕ) (hy heq)
      dsimp only at hval
      omega
    · simp only [yCol, hc1, hc2] at heq
      have hval := congrArg (Fin.val : Fin (k + d) → ℕ) (hy heq)
      dsimp only at hval
      omega
    · simp only [yCol, hc1, hc2] at heq
      have hval := congrArg (Fin.val : Fin (k + d) → ℕ) (hy heq)
      dsimp only at hval
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hxy_ne : ∀ r c, xRow r - yCol c ≠ 0 := by
    intro r c
    apply sub_ne_zero.mpr
    dsimp only [yCol]
    rcases eC c with i | j <;> exact hxy _ _
  have hcauchy_det : (Matrix.cauchySubMatrix xRow yCol).det ≠ 0 :=
    Matrix.det_cauchySubMatrix_ne_zero hxy_ne hxRow_inj hyCol_inj
  let u : Fin botR.card → F := fun c ↦
    match eC c with
    | Sum.inl i => a i.1
    | Sum.inr j => b j
  have hu_mul : Matrix.cauchySubMatrix xRow yCol *ᵥ u = 0 := by
    ext r
    have hr_spec := Classical.choose_spec (mem_filter.mp (eR r).2).2
    let i₀ := Classical.choose (mem_filter.mp (eR r).2).2
    have hgv := congr_fun hv (eR r).1
    have ha_zero : ∀ i : Fin k, i ∉ remL → a i = 0 := by
      intro i hi
      simp only [remL, mem_filter, mem_univ, true_and, not_forall, not_not] at hi
      obtain ⟨r', hr'⟩ := hi
      exact ha_hit r' i hr'
    have hsumL : ∑ i : Fin k, Ck i₀ i * a i = ∑ i ∈ remL, Ck i₀ i * a i := by
      symm
      refine sum_subset (subset_univ remL) fun i _ hi ↦ ?_
      rw [ha_zero i hi, mul_zero]
    have hgv' : ∑ i ∈ remL, Ck i₀ i * a i + ∑ j : Fin d, Cd i₀ j * b j = 0 := by
      rw [← hsumL]
      have hexp : (M *ᵥ v) (eR r).1 =
          ∑ i : Fin k, Ck i₀ i * a i + ∑ j : Fin d, Cd i₀ j * b j := by
        dsimp only [M, mulVec, dotProduct, submatrix_apply, id_eq]
        rw [hr_spec, Fintype.sum_sum_type]
        simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂]
        rfl
      rw [← hexp]
      exact hgv
    have heqv : (∑ c : Fin botR.card, Matrix.cauchySubMatrix xRow yCol r c * u c) =
        ∑ i ∈ remL, Ck i₀ i * a i + ∑ j : Fin d, Cd i₀ j * b j := by
      calc
        (∑ c : Fin botR.card, Matrix.cauchySubMatrix xRow yCol r c * u c)
            = ∑ z : remL ⊕ Fin d,
                (match z with
                | Sum.inl i => Ck i₀ i.1 * a i.1
                | Sum.inr j => Cd i₀ j * b j) := by
              refine Fintype.sum_equiv eC _ _ fun c ↦ ?_
              rcases hc : eC c with i | j
              · dsimp only [Matrix.cauchySubMatrix_apply, xRow, yCol, u, Ck]
                rw [hc]
                rfl
              · dsimp only [Matrix.cauchySubMatrix_apply, xRow, yCol, u, Cd]
                rw [hc]
                rfl
        _ = ∑ i ∈ remL, Ck i₀ i * a i + ∑ j : Fin d, Cd i₀ j * b j := by
              rw [Fintype.sum_sum_type]
              dsimp only
              rw [Finset.sum_coe_sort remL (fun i ↦ Ck i₀ i * a i)]
    rw [Pi.zero_apply, mulVec, dotProduct, heqv, hgv']
  have hu0 : u = 0 := by
    by_contra hu
    exact hcauchy_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, hu_mul⟩)
  apply hv0
  ext z
  rcases z with i | j
  · by_cases hi : i ∈ remL
    · have hc := congr_fun hu0 (eC.symm (Sum.inl ⟨i, hi⟩))
      simpa [u, a] using hc
    · simp only [remL, mem_filter, mem_univ, true_and, not_forall, not_not] at hi
      obtain ⟨r', hr'⟩ := hi
      exact ha_hit r' i hr'
  · have hc := congr_fun hu0 (eC.symm (Sum.inr j))
    simpa [u, b] using hc

public section

/-! ### Section 5.2 and Appendix A: Rashmi Cauchy Comparison & Primitive-Root Bound -/

/-- Left `n × k` submatrix `[I_k; Φ̃]` of Rashmi et al.'s first systematic Exact-MBR construction
(Eq. (51)). -/
def rashmiCauchyLeft {F : Type*} [Field F] {n k d : ℕ}
    (x : Fin (n - k) → F) (y : Fin (k + (d - k)) → F) :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F :=
  fromRows (1 : Matrix (Fin k) (Fin k) F)
    (Matrix.of fun i (j : Fin k) ↦ (x i - y ⟨j.1, by omega⟩)⁻¹)

/-- Right `n × (d - k)` submatrix `[0; Δ̃]` of Rashmi et al.'s first systematic Exact-MBR
construction (Eq. (51)). -/
def rashmiCauchyRight {F : Type*} [Field F] {n k d : ℕ}
    (x : Fin (n - k) → F) (y : Fin (k + (d - k)) → F) :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin (d - k)) F :=
  fromRows (0 : Matrix (Fin k) (Fin (d - k)) F)
    (Matrix.of fun i (j : Fin (d - k)) ↦ (x i - y ⟨k + j.1, by omega⟩)⁻¹)

/-- Rashmi et al.'s Cauchy encoding matrix satisfies the Exact-MBR rank conditions whenever
`x` and `y` are disjoint injective lists of `n - k` and `d` elements (`Section 5.2`). -/
theorem isExactMBREncodingMatrix_rashmiCauchy {F : Type*} [Field F] {n k d : ℕ}
    {x : Fin (n - k) → F} {y : Fin (k + (d - k)) → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    (∀ h : (Fin k ⊕ Fin (d - k)) ↪ Fin k ⊕ Fin (n - k),
      IsUnit ((fromCols (rashmiCauchyLeft x y) (rashmiCauchyRight x y)).submatrix h id)) ∧
    (∀ g : Fin k ↪ Fin k ⊕ Fin (n - k),
      IsUnit ((rashmiCauchyLeft x y).submatrix g id)) := by
  refine ⟨fun h ↦ ?_, fun g ↦ ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hmat : fromCols (rashmiCauchyLeft x y) (rashmiCauchyRight x y) =
        fromBlocks (1 : Matrix (Fin k) (Fin k) F) (0 : Matrix (Fin k) (Fin (d - k)) F)
          (Matrix.of fun i (j : Fin k) ↦ (x i - y ⟨j.1, by omega⟩)⁻¹)
          (Matrix.of fun i (j : Fin (d - k)) ↦ (x i - y ⟨k + j.1, by omega⟩)⁻¹) := by
      ext r c
      rcases r with r | r <;> rcases c with c | c <;>
        simp [rashmiCauchyLeft, rashmiCauchyRight]
    rw [hmat]
    exact cauchySys_rashmi_det_ne_zero hx hy hxy h
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    let eR : Fin k ≃ Fin k ⊕ Fin 0 := (Equiv.sumEmpty (Fin k) (Fin 0)).symm
    let g' : (Fin k ⊕ Fin 0) ↪ Fin k ⊕ Fin (n - k) :=
      ⟨g ∘ eR.symm, g.injective.comp eR.symm.injective⟩
    let y0 : Fin (k + 0) → F := fun j ↦ y ⟨j.1, by omega⟩
    have hy0 : Function.Injective y0 := fun j₁ j₂ hj ↦
      Fin.ext (congrArg (Fin.val : Fin (k + (d - k)) → ℕ) (hy hj))
    have h0 := cauchySys_rashmi_det_ne_zero (d := 0) hx hy0
      (fun i j ↦ hxy i ⟨j.1, by omega⟩) g'
    have hsub : (rashmiCauchyLeft x y).submatrix g id =
        ((fromBlocks (1 : Matrix (Fin k) (Fin k) F) (0 : Matrix (Fin k) (Fin 0) F)
          (Matrix.of fun i (j : Fin k) ↦ (x i - y0 ⟨j.1, by omega⟩)⁻¹)
          (Matrix.of fun i (j : Fin 0) ↦ (x i - y0 ⟨k + j.1, by omega⟩)⁻¹)).submatrix
            g' id).submatrix eR eR := by
      ext r c
      simp only [submatrix_apply, id_eq, g', Function.Embedding.coeFn_mk, Function.comp_apply,
        Equiv.symm_apply_apply, rashmiCauchyLeft, y0]
      have heRc : eR c = Sum.inl c := rfl
      rw [heRc]
      rcases g r with a | b <;> simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact h0

/-- Existence of Rashmi et al.'s systematic Cauchy Exact-MBR encoding matrix over a finite field
`F` whenever `n - k + d ≤ |F|` (i.e. `n ≤ |F| + k - d`, `Section 5.2`). -/
theorem exists_isExactMBREncodingMatrix_rashmiCauchy (F : Type*) [Field F] [Fintype F]
    {n k d : ℕ} (hkd : k ≤ d) (hkn : k ≤ n) (hbound : (n - k) + d ≤ Fintype.card F) :
    ∃ (Φ : Matrix (Fin n) (Fin k) F) (Δ : Matrix (Fin n) (Fin (d - k)) F),
      IsExactMBREncodingMatrix Φ Δ := by
  have hsum_d : k + (d - k) = d := Nat.add_sub_cancel' hkd
  have hsum_n : k + (n - k) = n := Nat.add_sub_cancel' hkn
  have hcard : Fintype.card (Fin (n - k) ⊕ Fin (k + (d - k))) ≤ Fintype.card F := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let x : Fin (n - k) → F := fun i ↦ e (Sum.inl i)
  let y : Fin (k + (d - k)) → F := fun j ↦ e (Sum.inr j)
  have hx : Function.Injective x := e.injective.comp Sum.inl_injective
  have hy : Function.Injective y := e.injective.comp Sum.inr_injective
  have hxy : ∀ i j, x i ≠ y j := fun i j h ↦ Sum.inl_ne_inr (e.injective h)
  let eN : Fin n ≃ Fin k ⊕ Fin (n - k) := (finCongr hsum_n.symm).trans finSumFinEquiv.symm
  let Φ : Matrix (Fin n) (Fin k) F := (rashmiCauchyLeft x y).submatrix eN id
  let Δ : Matrix (Fin n) (Fin (d - k)) F := (rashmiCauchyRight x y).submatrix eN id
  refine ⟨Φ, Δ, (isExactMBREncodingMatrix_iff Φ Δ).mpr ?_⟩
  have hrank := isExactMBREncodingMatrix_rashmiCauchy hx hy hxy
  refine ⟨fun h ↦ ?_, fun g ↦ ?_⟩
  · let h' : (Fin k ⊕ Fin (d - k)) ↪ Fin k ⊕ Fin (n - k) :=
      { toFun := eN ∘ h, inj' := eN.injective.comp h.injective }
    have hsub : (fromCols Φ Δ).submatrix h id =
        (fromCols (rashmiCauchyLeft x y) (rashmiCauchyRight x y)).submatrix h' id := by
      ext r c
      rcases c with c | c <;> simp [Φ, Δ, h']
    rw [hsub]
    exact hrank.1 h'
  · let g' : Fin k ↪ Fin k ⊕ Fin (n - k) :=
      { toFun := eN ∘ g, inj' := eN.injective.comp g.injective }
    have hsub : Φ.submatrix g id = (rashmiCauchyLeft x y).submatrix g' id := by
      ext r c
      simp [Φ, g']
    rw [hsub]
    exact hrank.2 g'

/-- Field-size range comparison (`Section 5.2`): PSRS supports up to `n ≤ q`, whereas Rashmi
et al.'s Cauchy construction requires `n - k + d ≤ q`, giving the strictly smaller range
`q + k - d < q` whenever `k < d ≤ q`. -/
theorem rashmi_fieldBound_le_psrs_fieldBound {q k d : ℕ} (hkd : k < d) (hdq : d ≤ q) :
    q + k - d < q := by
  omega

/-- Strict advantage over `GF(q)` (`Section 5.2`): at `n = |F|` with `k < d ≤ n`, the systematic
PSRS Exact-MBR encoding matrix exists (`exists_isExactMBREncodingMatrix_psrs`), whereas Rashmi
et al.'s Cauchy condition `n - k + d ≤ |F|` fails. -/
theorem psrs_feasible_beyond_rashmi_cauchy (F : Type*) [Field F] [Fintype F]
    {n k d : ℕ} (hkd : k < d) (hdn : d ≤ n) (hnF : n = Fintype.card F) :
    (∃ (Φ : Matrix (Fin n) (Fin k) F) (Δ : Matrix (Fin n) (Fin (d - k)) F),
      IsExactMBREncodingMatrix Φ Δ) ∧
    ¬ ((n - k) + d ≤ Fintype.card F) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Φ, Δ, h, _, _⟩ := exists_isExactMBREncodingMatrix_psrs F hkd.le hdn hnF.le
    exact ⟨Φ, Δ, h⟩
  · omega

/-- Appendix A primitive-element field-size theorem (line 757): over any
finite field `F` with `n ≤ |F| - 1`, there exists `α : F` (a generator of `Fˣ`) such that
`1, α, ..., α^{n-1}` are pairwise distinct. -/
theorem exists_distinct_powers_of_le_card_sub_one (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : n ≤ Fintype.card F - 1) :
    ∃ α : F, ∀ i j : Fin n, α ^ i.1 = α ^ j.1 → i = j := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card Fˣ := by
    have hcard : Nat.card (Subgroup.zpowers g) = Fintype.card Fˣ := by
      have huniv : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
      rw [huniv, Subgroup.card_top, Nat.card_eq_fintype_card]
    rw [Nat.card_zpowers] at hcard
    exact hcard
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  refine ⟨(g : F), fun i j hij ↦ ?_⟩
  have hij_units : g ^ i.1 = g ^ j.1 := Units.ext (by simpa using hij)
  have hmod := (isOfFinOrder_of_finite g).pow_inj_mod (n := i.1) (m := j.1)
  have hord_lt : n ≤ orderOf g := by rw [hord, hcard_units]; exact hn
  have hmod_eq := hmod.mp hij_units
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.2 hord_lt),
    Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 hord_lt)] at hmod_eq
  exact Fin.ext hmod_eq

/-! ### End-to-End RBT Storage/Systematic Bridges and Appendix A Discrepancy Counterexample -/

/-- Row-wise symmetrization inversion (Section 3.2, Eq. (23)): from the `k` symmetrized
rows stored on nodes `g 0, ..., g (k - 1)`, inverting each row recovers `Ĉ_DC` and reconstructs
`(T, S)`. -/
theorem rbtFullReconstruct_fromSymmetrized {F : Type*} [Field F] {n k : ℕ} (hkn : k ≤ n)
    (Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F)
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (n - k)) F)
    (g : Fin k ↪ Fin k ⊕ Fin (n - k))
    (hΨ : IsUnit (rbtEncodingMatrix Φ))
    (hΦ : IsUnit (Φ.submatrix g id)) :
    let e : Fin n ≃ Fin k ⊕ Fin (n - k) :=
      (finCongr (Nat.add_sub_cancel' hkn).symm).trans finSumFinEquiv.symm
    let C_hat : Matrix (Fin n) (Fin n) F := (rbtCongruence Φ S T).submatrix e e
    let C_check := rbtSymmetrize C_hat
    let C_hat_DC : Matrix (Fin k) (Fin k ⊕ Fin (n - k)) F :=
      (rbtSymmetrize C_check).submatrix (e.symm ∘ g) e.symm
    let D_hat_DC := C_hat_DC * ((rbtEncodingMatrix Φ)ᵀ)⁻¹
    let Φ_DC := Φ.submatrix g id
    let Δ_DC := (rbtRightEncoding n k F).submatrix g id
    let T_rec := Φ_DC⁻¹ * D_hat_DC.submatrix id Sum.inr
    let S_rec := Φ_DC⁻¹ * (D_hat_DC.submatrix id Sum.inl + Δ_DC * T_recᵀ)
    T_rec = T ∧ S_rec = S := by
  intro e C_hat C_check C_hat_DC D_hat_DC Φ_DC Δ_DC T_rec S_rec
  have hinv : rbtSymmetrize C_check = C_hat := rbtSymmetrize_involutive C_hat
  have hC : C_hat_DC = (rbtCongruence Φ S T).submatrix g id := by
    ext r c
    simp only [C_hat_DC, hinv, C_hat, submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  dsimp only [T_rec, S_rec, D_hat_DC, Φ_DC, Δ_DC]
  rw [hC]
  exact rbtFullReconstruct Φ S T g hΨ hΦ

/-- Systematic visibility after symmetrization (`Section 3.3`): the top-right `k × (n - k)`
block of `rbtSymmetrize ((rbtCongruence ...).submatrix e e)` stores `U_R` verbatim without
negation. -/
theorem rbtSymmetrize_sysRBT_topRight {F : Type*} [CommRing F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F)
    {U_L : Matrix (Fin k) (Fin k) F} (hUL : IsSkewSymmetricZeroDiag U_L)
    (U_R : Matrix (Fin k) (Fin (n - k)) F) (i : Fin k) (j : Fin (n - k)) :
    let e := (finSumFinEquiv (m := k) (n := n - k)).symm
    let C_hat : Matrix (Fin (k + (n - k))) (Fin (k + (n - k))) F :=
      (rbtCongruence (sysRBTLeftEncoding Φ_check) U_L
        (sysRBTRemappedT Φ_check U_L U_R)).submatrix e e
    rbtSymmetrize C_hat ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩ = U_R i j := by
  intro e C_hat
  have hle : (⟨i.1, by omega⟩ : Fin (k + (n - k))).1 ≤
      (⟨k + j.1, by omega⟩ : Fin (k + (n - k))).1 := by
    change i.1 ≤ k + j.1
    omega
  rw [rbtSymmetrize_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  have he1 : e ⟨i.1, by omega⟩ = Sum.inl i :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp))
  have he2 : e ⟨k + j.1, by omega⟩ = Sum.inr j :=
    (Equiv.symm_apply_eq _).mpr (Fin.ext (by simp))
  simp only [C_hat, submatrix_apply, he1, he2, rbtCongruence_sysRBT Φ_check hUL U_R,
    fromBlocks_apply₁₂]

local instance instFactPrime7_Comp : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete counterexample over `ZMod 7` (`n = 6, k = 3, d = 4`, `α = 3`, `a = 0`, `b = ![1]`)
disproving the Appendix A.1 (line 760) statement that `gcd(g_0, g_1) = g_0`
divides every PSRS codeword `c(x)` (instead `gcd(g_0, g_1) ∼ g_1` and `g_1 ∣ c(x)`). -/
theorem appendixA_gcd_counterexample :
    let α : ZMod 7 := 3
    let a : Fin 3 → ZMod 7 := 0
    let b : Fin 1 → ZMod 7 := ![1]
    psrsGenPoly1 α 6 4 ∣ psrsGenCodeword α 6 3 4 a b ∧
    ¬ (psrsGenPoly0 α 6 3 ∣ psrsGenCodeword α 6 3 4 a b) ∧
    EuclideanDomain.gcd (psrsGenPoly0 α 6 3) (psrsGenPoly1 α 6 4) ≠ psrsGenPoly0 α 6 3 := by
  intro α a b
  have hdvd : psrsGenPoly1 α 6 4 ∣ psrsGenCodeword α 6 3 4 a b :=
    psrsGenPoly1_dvd_psrsGenCodeword α 6 (by omega : 3 ≤ 4) a b
  have hc0 : psrsGenCodeword0 α 6 3 a = 0 := by
    have ha : aPoly a = 0 := by
      rw [aPoly_def]
      simp [a]
    rw [psrsGenCodeword0_def, ha, mul_zero, zero_modByMonic, sub_zero]
  have hcw : psrsGenCodeword α 6 3 4 a b = X ^ 2 - (X ^ 2) %ₘ (X ^ 2 - 4 * X + 3) := by
    have hb : bPoly (k := 3) (d := 4) b = 1 := by
      rw [bPoly_def]
      simp [b]
    have hg1 : psrsGenPoly1 α 6 4 = X ^ 2 - 4 * X + 3 := by
      rw [psrsGenPoly1_def]
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
        one_mul, pow_zero, pow_one, C_1]
      have hα : α = 3 := rfl
      rw [hα]
      simp only [map_ofNat]
      ring
    rw [psrsGenCodeword_def, hc0, zero_add, psrsGenCodeword1_def, hb, hg1]
    simp only [Nat.reduceSub, mul_one]
  have hrem : (X ^ 2 : (ZMod 7)[X]) %ₘ (X ^ 2 - 4 * X + 3) = 4 * X - 3 := by
    have hpoly : (X ^ 2 - 4 * X + 3 : (ZMod 7)[X]) = X ^ 2 + (-4 * X + 3) := by ring
    have hm : (X ^ 2 - 4 * X + 3 : (ZMod 7)[X]).Monic := by
      rw [hpoly]
      refine monic_X_pow_add ?_
      compute_degree!
    refine (div_modByMonic_unique 1 (4 * X - 3) hm ⟨by ring, ?_⟩).2
    have hdeg_lhs : (4 * X - 3 : (ZMod 7)[X]).degree ≤ 1 := by compute_degree!
    have hdeg_rhs : (X ^ 2 - 4 * X + 3 : (ZMod 7)[X]).degree = 2 := by
      rw [hpoly, degree_add_eq_left_of_degree_lt]
      · simp
      · compute_degree!
    rw [hdeg_rhs]
    exact lt_of_le_of_lt hdeg_lhs (by decide)
  have hcw_eq : psrsGenCodeword α 6 3 4 a b = X ^ 2 - 4 * X + 3 := by
    rw [hcw, hrem]
    ring
  have hcw_ne0 : psrsGenCodeword α 6 3 4 a b ≠ 0 := by
    intro h0
    rw [hcw_eq] at h0
    have hcoeff := congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 2) h0
    simp only [coeff_add, coeff_sub, coeff_X_pow, ite_true, coeff_mul_X, coeff_zero] at hcoeff
    norm_num at hcoeff
  have hdeg_cw : (psrsGenCodeword α 6 3 4 a b).degree = 2 := by
    rw [hcw_eq]
    have hpoly : (X ^ 2 - 4 * X + 3 : (ZMod 7)[X]) = X ^ 2 + (-4 * X + 3) := by ring
    rw [hpoly, degree_add_eq_left_of_degree_lt]
    · simp
    · compute_degree!
  have hdeg_g0 : (psrsGenPoly0 α 6 3).degree = 3 := by
    rw [degree_psrsGenPoly0]
    norm_num
  have hnot_dvd : ¬ (psrsGenPoly0 α 6 3 ∣ psrsGenCodeword α 6 3 4 a b) := by
    intro hdvd0
    have hle := Polynomial.degree_le_of_dvd hdvd0 hcw_ne0
    rw [hdeg_g0, hdeg_cw] at hle
    exact absurd hle (by decide)
  have hgcd_ne : EuclideanDomain.gcd (psrsGenPoly0 α 6 3) (psrsGenPoly1 α 6 4) ≠
      psrsGenPoly0 α 6 3 := by
    intro heq
    have hdvd_gcd : EuclideanDomain.gcd (psrsGenPoly0 α 6 3) (psrsGenPoly1 α 6 4) ∣
        psrsGenPoly1 α 6 4 := EuclideanDomain.gcd_dvd_right _ _
    rw [heq] at hdvd_gcd
    exact hnot_dvd (dvd_trans hdvd_gcd hdvd)
  exact ⟨hdvd, hnot_dvd, hgcd_ne⟩

end

end Papers.arxiv_1309_3752
