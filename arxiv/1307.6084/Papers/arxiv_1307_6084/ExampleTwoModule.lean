module

public import Papers.arxiv_1307_6084.ModuleCorrectness

import PaperLib.RingTheory.KrullDimension.ModuleSupport
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Module-Level Characterization and Realization for $2 - 3X - 2X^2 + 2X^3 + 4X^4$

Formalization of Example 2.2 (`main.tex`, `arXiv:1307.6084v2`):
for any finitely generated nonnegatively $\mathbb{Z}$-graded `MvPolynomial σ K`-module `(M, ℳ)`
whose Hilbert–Poincaré series equals `example2Poly / (1 - X)^{\dim M}`, necessarily
`4 ≤ \dim M` and `hdepth_1(M) = \dim M - 4`, together with an explicit family of genuine
`d`-dimensional `MvPolynomial (Fin d) K`-modules `Example2RealizationModule K d` realizing
`hilbertSerreNumerator = example2Poly` and `zHilbertDepth = d - 4` for every field `K` and every
`d ≥ 4`.

## Main declarations

All declarations reside in `Papers.«arxiv-1307.6084»`:

- `zHilbertDepth_of_hilbertPowerSeries_eq_example2Poly`.
- `Example2QuotientFour`, `Example2QuotientOne`, `Example2RealizationModule`,
  `example2RealizationZPiece`, `instDecompositionExample2Realization`,
  `instGradedSMulExample2Realization`, `example2RealizationModule_zModuleDim`,
  `example2RealizationModule_hilbertSerreNumerator_and_zHilbertDepth`.

## Source correspondence

- `main.tex` (`arXiv:1307.6084v2`, Section 2, Example 2.2):
  `zHilbertDepth_of_hilbertPowerSeries_eq_example2Poly`, `Example2RealizationModule`,
  `example2RealizationModule_zModuleDim`,
  `example2RealizationModule_hilbertSerreNumerator_and_zHilbertDepth`.
-/

@[expose] public section

open DirectSum MvPolynomial

namespace Papers.arxiv_1307_6084

/-! ### 1. Module-level characterization and realization in every dimension $d \ge 4$ -/

section Example2Module

/-- For any finitely generated nonnegatively $\mathbb{Z}$-graded `MvPolynomial σ K`-module
`(M, ℳ)` over `[Field K] [Finite σ]` whose Hilbert–Poincaré series equals
`example2Poly / (1 - X)^{\dim M}`, necessarily `4 ≤ zModuleDim K σ M`,
`hilbertSerreNumerator K σ ℳ = example2Poly`, `moduleHDepthAlg K σ ℳ = zModuleDim K σ M - 4`, and
`zHilbertDepth σ ℳ = zModuleDim K σ M - 4`. -/
theorem zHilbertDepth_of_hilbertPowerSeries_eq_example2Poly {K : Type*} (σ : Type*) {M : Type*}
    [Field K] [Finite σ] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥)
    (hhp : zHilbertPowerSeries K ℳ =
      (example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ zModuleDim K σ M) :
    4 ≤ zModuleDim K σ M ∧
      hilbertSerreNumerator K σ ℳ = example2Poly ∧
      moduleHDepthAlg K σ ℳ = zModuleDim K σ M - 4 ∧
      zHilbertDepth σ ℳ = ((zModuleDim K σ M - 4 : ℕ) : ℕ∞) := by
  have hnn :
      ((example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ zModuleDim K σ M).HasNonnegCoeffs :=
    hhp ▸ zHilbertPowerSeries_hasNonnegCoeffs ℳ
  have h4 : 4 ≤ zModuleDim K σ M := by
    by_contra! hlt
    have hneg_coeff : ∃ j : ℕ, PowerSeries.coeff j
        ((example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ zModuleDim K σ M) < 0 := by
      interval_cases hdim : zModuleDim K σ M
      · refine ⟨1, ?_⟩
        rw [pow_zero, mul_one, Polynomial.coeff_coe, example2Poly_def]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · refine ⟨1, ?_⟩
        rw [pow_one, PowerSeries.coeff_mul_mk_one]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.coeff_coe,
          example2Poly_def]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · refine ⟨2, ?_⟩
        have h2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2)
          powerSeriesJet_five_example2Poly_pow_two
        rw [coeff_powerSeriesJet, ite_eq_left (by omega : 2 ≤ 5)] at h2
        rw [h2]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · refine ⟨3, ?_⟩
        have h3 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 3)
          powerSeriesJet_five_example2Poly_pow_three
        rw [coeff_powerSeriesJet, ite_eq_left (by omega : 3 ≤ 5)] at h3
        rw [h3]
        norm_num [Polynomial.coeff_X, Polynomial.coeff_X_pow]
    obtain ⟨j, hj⟩ := hneg_coeff
    have h0 := hnn.coeff_nonneg j
    omega
  have hspec : ((1 - PowerSeries.X : PowerSeries ℤ) ^ zModuleDim K σ M) *
      zHilbertPowerSeries K ℳ = (example2Poly : PowerSeries ℤ) := by
    rw [hhp, mul_comm (example2Poly : PowerSeries ℤ), ← mul_assoc,
      PowerSeries.one_sub_X_pow_mul_mk_one_pow, one_mul]
  have hnum : hilbertSerreNumerator K σ ℳ = example2Poly :=
    eq_hilbertSerreNumerator_of_mul_eq hspec
  have hpos : 0 < example2Poly.eval 1 := by rw [eval_one_example2Poly]; omega
  refine ⟨h4, hnum, ?_, ?_⟩
  · rw [moduleHDepthAlg_def, hnum, hdepthAlg_example2Poly h4]
  · rw [zHilbertDepth_eq_hdepthAlg_of_mul_eq σ hneg hpos hspec, hdepthAlg_example2Poly h4]

/-- Coordinate quotient `MvPolynomial (Fin d) K ⧸ (X_i : i < 4)` of dimension `d - 4` for `4 ≤ d`.
-/
abbrev Example2QuotientFour (K : Type*) [CommRing K] (d : ℕ) : Type _ :=
  MvPolynomial (Fin d) K ⧸ coordVarIdeal K {i : Fin d | i.val < 4}

/-- Coordinate quotient `MvPolynomial (Fin d) K ⧸ (X_i : i < 1)` of dimension `d - 1` for `1 ≤ d`.
-/
abbrev Example2QuotientOne (K : Type*) [CommRing K] (d : ℕ) : Type _ :=
  MvPolynomial (Fin d) K ⧸ coordVarIdeal K {i : Fin d | i.val < 1}

/-- Explicit `d`-dimensional finitely generated nonnegatively $\mathbb{Z}$-graded
`MvPolynomial (Fin d) K`-module realizing `hilbertSerreNumerator = example2Poly` for every `d ≥ 4`.
-/
abbrev Example2RealizationModule (K : Type*) [CommRing K] (d : ℕ) : Type _ :=
  ((Fin 2 → Example2QuotientFour K d) × (Fin 5 → Example2QuotientFour K d) ×
    (Fin 6 → Example2QuotientFour K d) × (Fin 4 → Example2QuotientFour K d) ×
    (Fin 2 → Example2QuotientFour K d)) ×
    ((Fin 3 → Example2QuotientOne K d) × Example2QuotientOne K d ×
      (Fin 5 → Example2QuotientOne K d)) ×
    (Fin 3 → MvPolynomial (Fin d) K)

/-- Canonical nonnegatively $\mathbb{Z}$-graded decomposition on `Example2RealizationModule K d`. -/
noncomputable def example2RealizationZPiece (K : Type*) [CommRing K] (d : ℕ) :
    ℤ → Submodule K (Example2RealizationModule K d) :=
  let 𝒬4 : ℤ → Submodule K (Example2QuotientFour K d) :=
    quotientZGradedPiece (zGradedPiece K (Fin d)) (coordVarIdeal K {i : Fin d | i.val < 4})
  let 𝒬1 : ℤ → Submodule K (Example2QuotientOne K d) :=
    quotientZGradedPiece (zGradedPiece K (Fin d)) (coordVarIdeal K {i : Fin d | i.val < 1})
  let ℛ : ℤ → Submodule K (MvPolynomial (Fin d) K) := zGradedPiece K (Fin d)
  prodZGradedPiece
    (prodZGradedPiece (piZGradedPiece fun _ : Fin 2 ↦ 𝒬4)
      (prodZGradedPiece (piZGradedPiece fun _ : Fin 5 ↦ shiftZGradedPiece 𝒬4 1)
        (prodZGradedPiece (piZGradedPiece fun _ : Fin 6 ↦ shiftZGradedPiece 𝒬4 2)
          (prodZGradedPiece (piZGradedPiece fun _ : Fin 4 ↦ shiftZGradedPiece 𝒬4 3)
            (piZGradedPiece fun _ : Fin 2 ↦ shiftZGradedPiece 𝒬4 4)))))
    (prodZGradedPiece
      (prodZGradedPiece (piZGradedPiece fun _ : Fin 3 ↦ shiftZGradedPiece 𝒬1 5)
        (prodZGradedPiece (shiftZGradedPiece 𝒬1 6)
          (piZGradedPiece fun _ : Fin 5 ↦ shiftZGradedPiece 𝒬1 7)))
      (piZGradedPiece fun _ : Fin 3 ↦ shiftZGradedPiece ℛ 8))

/-- `DirectSum.Decomposition` instance on `example2RealizationZPiece K d`. -/
@[instance_reducible]
noncomputable def instDecompositionExample2Realization (K : Type*) [CommRing K] (d : ℕ) :
    DirectSum.Decomposition (example2RealizationZPiece K d) := by
  let _ := quotientZDecomposition
    (isMonomialIdeal_coordVarIdeal K {i : Fin d | i.val < 4}).isHomogeneous_zGradedPiece
  let _ := quotientZDecomposition
    (isMonomialIdeal_coordVarIdeal K {i : Fin d | i.val < 1}).isHomogeneous_zGradedPiece
  let _ : ∀ s : ℤ, DirectSum.Decomposition (shiftZGradedPiece
      (quotientZGradedPiece (zGradedPiece K (Fin d))
        (coordVarIdeal K {i : Fin d | i.val < 4})) s) :=
    fun s ↦ shiftZDecomposition _ s
  let _ : ∀ s : ℤ, DirectSum.Decomposition (shiftZGradedPiece
      (quotientZGradedPiece (zGradedPiece K (Fin d))
        (coordVarIdeal K {i : Fin d | i.val < 1})) s) :=
    fun s ↦ shiftZDecomposition _ s
  let _ := shiftZDecomposition (zGradedPiece K (Fin d)) 8
  let 𝒬4 : ℤ → Submodule K (Example2QuotientFour K d) :=
    quotientZGradedPiece (zGradedPiece K (Fin d)) (coordVarIdeal K {i : Fin d | i.val < 4})
  let 𝒬1 : ℤ → Submodule K (Example2QuotientOne K d) :=
    quotientZGradedPiece (zGradedPiece K (Fin d)) (coordVarIdeal K {i : Fin d | i.val < 1})
  let ℛ : ℤ → Submodule K (MvPolynomial (Fin d) K) := zGradedPiece K (Fin d)
  let _ := piZDecomposition (fun _ : Fin 2 ↦ 𝒬4)
  let _ := piZDecomposition (fun _ : Fin 5 ↦ shiftZGradedPiece 𝒬4 1)
  let _ := piZDecomposition (fun _ : Fin 6 ↦ shiftZGradedPiece 𝒬4 2)
  let _ := piZDecomposition (fun _ : Fin 4 ↦ shiftZGradedPiece 𝒬4 3)
  let _ := piZDecomposition (fun _ : Fin 2 ↦ shiftZGradedPiece 𝒬4 4)
  let _ := piZDecomposition (fun _ : Fin 3 ↦ shiftZGradedPiece 𝒬1 5)
  let _ := piZDecomposition (fun _ : Fin 5 ↦ shiftZGradedPiece 𝒬1 7)
  let _ := piZDecomposition (fun _ : Fin 3 ↦ shiftZGradedPiece ℛ 8)
  let P34 := prodZGradedPiece (piZGradedPiece fun _ : Fin 4 ↦ shiftZGradedPiece 𝒬4 3)
    (piZGradedPiece fun _ : Fin 2 ↦ shiftZGradedPiece 𝒬4 4)
  let P234 := prodZGradedPiece (piZGradedPiece fun _ : Fin 6 ↦ shiftZGradedPiece 𝒬4 2) P34
  let P1234 := prodZGradedPiece (piZGradedPiece fun _ : Fin 5 ↦ shiftZGradedPiece 𝒬4 1) P234
  let _ := prodZDecomposition (piZGradedPiece fun _ : Fin 4 ↦ shiftZGradedPiece 𝒬4 3)
    (piZGradedPiece fun _ : Fin 2 ↦ shiftZGradedPiece 𝒬4 4)
  let _ := prodZDecomposition (piZGradedPiece fun _ : Fin 6 ↦ shiftZGradedPiece 𝒬4 2) P34
  let _ := prodZDecomposition (piZGradedPiece fun _ : Fin 5 ↦ shiftZGradedPiece 𝒬4 1) P234
  let _ := prodZDecomposition (piZGradedPiece fun _ : Fin 2 ↦ 𝒬4) P1234
  let P67 := prodZGradedPiece (shiftZGradedPiece 𝒬1 6)
    (piZGradedPiece fun _ : Fin 5 ↦ shiftZGradedPiece 𝒬1 7)
  let P567 := prodZGradedPiece (piZGradedPiece fun _ : Fin 3 ↦ shiftZGradedPiece 𝒬1 5) P67
  let _ := prodZDecomposition (shiftZGradedPiece 𝒬1 6)
    (piZGradedPiece fun _ : Fin 5 ↦ shiftZGradedPiece 𝒬1 7)
  let _ := prodZDecomposition (piZGradedPiece fun _ : Fin 3 ↦ shiftZGradedPiece 𝒬1 5) P67
  let _ := prodZDecomposition P567 (piZGradedPiece fun _ : Fin 3 ↦ shiftZGradedPiece ℛ 8)
  exact prodZDecomposition _ _

/-- `SetLike.GradedSMul` instance on `example2RealizationZPiece K d`. -/
instance instGradedSMulExample2Realization (K : Type*) [CommRing K] (d : ℕ) :
    SetLike.GradedSMul (zGradedPiece K (Fin d)) (example2RealizationZPiece K d) := by
  rw [example2RealizationZPiece]
  infer_instance

private lemma zHilbertPowerSeries_quotient_coordVarIdeal_lt {K : Type*} [Field K] {d k : ℕ}
    (hk : k ≤ d) :
    zHilbertPowerSeries K
      (quotientZGradedPiece (zGradedPiece K (Fin d))
        (coordVarIdeal K {i : Fin d | i.val < k})) =
      (PowerSeries.mk 1 : PowerSeries ℤ) ^ (d - k) := by
  classical
  ext n
  rw [coeff_zHilbertPowerSeries,
    finrank_quotientZGradedPiece_of_isMonomialIdeal (isMonomialIdeal_coordVarIdeal K _) n]
  have hmem (α : Fin d →₀ ℕ) :
      monomial α (1 : K) ∉ coordVarIdeal K {i : Fin d | i.val < k} ↔
        ∀ i : Fin d, i.val < k → α i = 0 := by
    rw [mem_coordVarIdeal_iff, support_monomial, ite_eq_right (fun h ↦ absurd h one_ne_zero)]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq]
    push Not
    rfl
  let Sk := {α : Fin d →₀ ℕ // (∑ i : Fin d, α i = n) ∧
    monomial α (1 : K) ∉ coordVarIdeal K {i : Fin d | i.val < k}}
  have hd_split : k + (d - k) = d := Nat.add_sub_cancel' hk
  let ek : Sk ≃ {β : Fin (d - k) →₀ ℕ // (∑ j : Fin (d - k), (β j : ℤ)) = (n : ℤ)} :=
    { toFun := fun ⟨α, hsum, hnot⟩ ↦
        ⟨Finsupp.equivFunOnFinite.symm fun j : Fin (d - k) ↦ α ⟨k + j.val, by omega⟩, by
          change (∑ j : Fin (d - k), (α ⟨k + j.val, by omega⟩ : ℤ)) = (n : ℤ)
          have hsum_eq : ∑ i : Fin d, α i =
              (∑ i : Fin k, α ⟨i.val, by omega⟩) +
                ∑ j : Fin (d - k), α ⟨k + j.val, by omega⟩ := by
            rw [← Equiv.sum_comp (finCongr hd_split), Fin.sum_univ_add]
            rfl
          have hzero : ∑ i : Fin k, α ⟨i.val, by omega⟩ = 0 :=
            Finset.sum_eq_zero fun i _ ↦ (hmem α).mp hnot ⟨i.val, by omega⟩ i.isLt
          have htail : ∑ j : Fin (d - k), α ⟨k + j.val, by omega⟩ = n := by omega
          exact_mod_cast htail⟩
      invFun := fun ⟨β, hsum⟩ ↦
        ⟨Finsupp.equivFunOnFinite.symm
          (fun i : Fin d ↦ if hi : i.val < k then 0 else β ⟨i.val - k, by omega⟩), by
          change (∑ i : Fin d, if hi : i.val < k then 0 else β ⟨i.val - k, by omega⟩) = n
          rw [← Equiv.sum_comp (finCongr hd_split), Fin.sum_univ_add]
          have hleft : (∑ i : Fin k,
              (if hi : (finCongr hd_split (Fin.castAdd (d - k) i)).val < k then 0
                else β ⟨(finCongr hd_split (Fin.castAdd (d - k) i)).val - k, by omega⟩)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ dite_eq_left i.isLt
          have hright : (∑ j : Fin (d - k),
              (if hj : (finCongr hd_split (Fin.natAdd k j)).val < k then 0
                else β ⟨(finCongr hd_split (Fin.natAdd k j)).val - k, by omega⟩)) =
              ∑ j : Fin (d - k), β j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hval : (finCongr hd_split (Fin.natAdd k j)).val = k + j.val := rfl
            rw [dite_eq_right (by omega)]
            exact congrArg β (Fin.ext (by simp))
          rw [hleft, zero_add, hright]
          exact_mod_cast hsum, (hmem _).mpr fun i hi ↦ dite_eq_left hi⟩
      left_inv := fun ⟨α, _, hnot⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
        change (if hi : i.val < k then 0 else α ⟨k + (i.val - k), by omega⟩) = α i
        split_ifs with hi
        · exact ((hmem α).mp hnot i hi).symm
        · exact congrArg α (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨β, _⟩ ↦ Subtype.ext <| Finsupp.ext fun j ↦ by
        change (if hj : k + j.val < k then 0 else β ⟨k + j.val - k, by omega⟩) = β j
        rw [dite_eq_right (by omega)]
        exact congrArg β (Fin.ext (by dsimp only; omega)) }
  rw [Nat.card_congr ek, ← finrank_zGradedPiece_eq_natCard (R := K) (σ := Fin (d - k)) (n : ℤ)]
  have hser : zHilbertPowerSeries K (zGradedPiece K (Fin (d - k))) =
      (PowerSeries.mk 1 : PowerSeries ℤ) ^ (d - k) := by
    have hmul := zHilbertPowerSeries_zGradedPiece_mul K (Fin (d - k))
    rw [Fintype.card_fin] at hmul
    rw [← mul_one (zHilbertPowerSeries K (zGradedPiece K (Fin (d - k)))),
      ← PowerSeries.one_sub_X_pow_mul_mk_one_pow (d - k), ← mul_assoc, hmul, one_mul]
  simpa [coeff_zHilbertPowerSeries] using congrArg (PowerSeries.coeff n) hser

/-- Over any field `K` and any `d : ℕ`, `Example2RealizationModule K d` is nontrivial and has
module Krull dimension `d`. -/
theorem example2RealizationModule_zModuleDim (K : Type*) [Field K] (d : ℕ) :
    Nontrivial (Example2RealizationModule K d) ∧
      zModuleDim K (Fin d) (Example2RealizationModule K d) = d := by
  have hnt : Nontrivial (Example2RealizationModule K d) :=
    ⟨⟨(0, 0, fun _ ↦ 1), (0, 0, 0), fun h0 ↦ one_ne_zero (congrFun (congrArg (·.2.2) h0) 0)⟩⟩
  refine ⟨hnt, le_antisymm ((zModuleDim_le_card K (Fin d) (Example2RealizationModule K d)).trans_eq
    (Fintype.card_fin d)) ?_⟩
  let S := MvPolynomial (Fin d) K
  have hle : Module.supportDim S S ≤ Module.supportDim S (Example2RealizationModule K d) := by
    rw [Module.supportDim_prod]
    refine le_max_of_le_right ?_
    rw [Module.supportDim_prod, Module.supportDim_pi]
    exact le_max_of_le_right (le_iSup (fun _ : Fin 3 ↦ Module.supportDim S S) 0)
  have hspec := zModuleDim_spec K (Fin d) (Example2RealizationModule K d)
  have hdimS : Module.supportDim S S = (d : ℕ) := by
    rw [Module.supportDim_self_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← hspec, hdimS] at hle
  exact_mod_cast hle

/-- For every field `K` and every `d ≥ 4`, `Example2RealizationModule K d` has Hilbert–Poincaré
series `example2Poly * (mk 1) ^ d`, `hilbertSerreNumerator = example2Poly`,
`moduleHDepthAlg = d - 4`, and `zHilbertDepth = d - 4`. -/
theorem example2RealizationModule_hilbertSerreNumerator_and_zHilbertDepth
    (K : Type*) [Field K] {d : ℕ} (hd : 4 ≤ d) :
    zHilbertPowerSeries K (example2RealizationZPiece K d) =
        (example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ d ∧
      hilbertSerreNumerator K (Fin d) (example2RealizationZPiece K d) = example2Poly ∧
      moduleHDepthAlg K (Fin d) (example2RealizationZPiece K d) = d - 4 ∧
      zHilbertDepth (Fin d) (example2RealizationZPiece K d) = ((d - 4 : ℕ) : ℕ∞) := by
  let _ := instDecompositionExample2Realization K d
  let _ := quotientZDecomposition
    (isMonomialIdeal_coordVarIdeal K {i : Fin d | i.val < 4}).isHomogeneous_zGradedPiece
  let _ := quotientZDecomposition
    (isMonomialIdeal_coordVarIdeal K {i : Fin d | i.val < 1}).isHomogeneous_zGradedPiece
  let _ : ∀ s : ℤ, DirectSum.Decomposition (shiftZGradedPiece
      (quotientZGradedPiece (zGradedPiece K (Fin d))
        (coordVarIdeal K {i : Fin d | i.val < 4})) s) :=
    fun s ↦ shiftZDecomposition _ s
  let _ : ∀ s : ℤ, DirectSum.Decomposition (shiftZGradedPiece
      (quotientZGradedPiece (zGradedPiece K (Fin d))
        (coordVarIdeal K {i : Fin d | i.val < 1})) s) :=
    fun s ↦ shiftZDecomposition _ s
  let _ := shiftZDecomposition (zGradedPiece K (Fin d)) 8
  have hQ4_neg : ∀ c < 0,
      quotientZGradedPiece (zGradedPiece K (Fin d))
        (coordVarIdeal K {i : Fin d | i.val < 4}) c = ⊥ :=
    fun c hc ↦ by rw [quotientZGradedPiece_apply, zGradedPiece_of_neg hc, Submodule.map_bot]
  have hQ1_neg : ∀ c < 0,
      quotientZGradedPiece (zGradedPiece K (Fin d))
        (coordVarIdeal K {i : Fin d | i.val < 1}) c = ⊥ :=
    fun c hc ↦ by rw [quotientZGradedPiece_apply, zGradedPiece_of_neg hc, Submodule.map_bot]
  have hR_neg : ∀ c < 0, zGradedPiece K (Fin d) c = ⊥ := fun c hc ↦ zGradedPiece_of_neg hc
  have hR_series : zHilbertPowerSeries K (zGradedPiece K (Fin d)) =
      (PowerSeries.mk 1 : PowerSeries ℤ) ^ d := by
    have hmul := zHilbertPowerSeries_zGradedPiece_mul K (Fin d)
    rw [Fintype.card_fin] at hmul
    rw [← mul_one (zHilbertPowerSeries K (zGradedPiece K (Fin d))),
      ← PowerSeries.one_sub_X_pow_mul_mk_one_pow d, ← mul_assoc, hmul, one_mul]
  have hQ4_series := zHilbertPowerSeries_quotient_coordVarIdeal_lt (K := K) hd
  have hQ1_series :=
    zHilbertPowerSeries_quotient_coordVarIdeal_lt (K := K) (by omega : 1 ≤ d)
  have hseries : zHilbertPowerSeries K (example2RealizationZPiece K d) =
      (example2Poly : PowerSeries ℤ) * (PowerSeries.mk 1) ^ d := by
    rw [example2RealizationZPiece]
    simp only [zHilbertPowerSeries_prodZGradedPiece, zHilbertPowerSeries_piZGradedPiece,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hQ4_series]
    have hs1 : zHilbertPowerSeries K (shiftZGradedPiece
        (quotientZGradedPiece (zGradedPiece K (Fin d))
          (coordVarIdeal K {i : Fin d | i.val < 4})) 1) =
        PowerSeries.X ^ 1 * (PowerSeries.mk 1) ^ (d - 4) := by
      simpa [hQ4_series] using zHilbertPowerSeries_shiftZGradedPiece_natCast hQ4_neg 1
    have hs2 : zHilbertPowerSeries K (shiftZGradedPiece
        (quotientZGradedPiece (zGradedPiece K (Fin d))
          (coordVarIdeal K {i : Fin d | i.val < 4})) 2) =
        PowerSeries.X ^ 2 * (PowerSeries.mk 1) ^ (d - 4) := by
      simpa [hQ4_series] using zHilbertPowerSeries_shiftZGradedPiece_natCast hQ4_neg 2
    have hs3 : zHilbertPowerSeries K (shiftZGradedPiece
        (quotientZGradedPiece (zGradedPiece K (Fin d))
          (coordVarIdeal K {i : Fin d | i.val < 4})) 3) =
        PowerSeries.X ^ 3 * (PowerSeries.mk 1) ^ (d - 4) := by
      simpa [hQ4_series] using zHilbertPowerSeries_shiftZGradedPiece_natCast hQ4_neg 3
    have hs4 : zHilbertPowerSeries K (shiftZGradedPiece
        (quotientZGradedPiece (zGradedPiece K (Fin d))
          (coordVarIdeal K {i : Fin d | i.val < 4})) 4) =
        PowerSeries.X ^ 4 * (PowerSeries.mk 1) ^ (d - 4) := by
      simpa [hQ4_series] using zHilbertPowerSeries_shiftZGradedPiece_natCast hQ4_neg 4
    have hs5 : zHilbertPowerSeries K (shiftZGradedPiece
        (quotientZGradedPiece (zGradedPiece K (Fin d))
          (coordVarIdeal K {i : Fin d | i.val < 1})) 5) =
        PowerSeries.X ^ 5 * (PowerSeries.mk 1) ^ (d - 1) := by
      simpa [hQ1_series] using zHilbertPowerSeries_shiftZGradedPiece_natCast hQ1_neg 5
    have hs6 : zHilbertPowerSeries K (shiftZGradedPiece
        (quotientZGradedPiece (zGradedPiece K (Fin d))
          (coordVarIdeal K {i : Fin d | i.val < 1})) 6) =
        PowerSeries.X ^ 6 * (PowerSeries.mk 1) ^ (d - 1) := by
      simpa [hQ1_series] using zHilbertPowerSeries_shiftZGradedPiece_natCast hQ1_neg 6
    have hs7 : zHilbertPowerSeries K (shiftZGradedPiece
        (quotientZGradedPiece (zGradedPiece K (Fin d))
          (coordVarIdeal K {i : Fin d | i.val < 1})) 7) =
        PowerSeries.X ^ 7 * (PowerSeries.mk 1) ^ (d - 1) := by
      simpa [hQ1_series] using zHilbertPowerSeries_shiftZGradedPiece_natCast hQ1_neg 7
    have hs8 : zHilbertPowerSeries K (shiftZGradedPiece (zGradedPiece K (Fin d)) 8) =
        PowerSeries.X ^ 8 * (PowerSeries.mk 1) ^ d := by
      simpa [hR_series] using zHilbertPowerSeries_shiftZGradedPiece_natCast hR_neg 8
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
    have hpoly : example2Poly =
        (Polynomial.C 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 +
          Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 4) *
          (1 - Polynomial.X) ^ 4 +
        (Polynomial.C 3 * Polynomial.X ^ 5 + Polynomial.X ^ 6 +
          Polynomial.C 5 * Polynomial.X ^ 7) * (1 - Polynomial.X) +
        Polynomial.C 3 * Polynomial.X ^ 8 := by
      rw [example2Poly_def]; simp only [map_ofNat]; ring
    have hd_ps : (example2Poly : PowerSeries ℤ) =
        ((2 + 5 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
          2 * PowerSeries.X ^ 4 : PowerSeries ℤ) * (1 - PowerSeries.X) ^ 4) +
        ((3 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 + 5 * PowerSeries.X ^ 7 : PowerSeries ℤ) *
          (1 - PowerSeries.X)) + 3 * PowerSeries.X ^ 8 := by
      rw [hpoly]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_C]
      norm_cast
    have hd4 : (PowerSeries.mk 1 : PowerSeries ℤ) ^ d =
        (PowerSeries.mk 1) ^ 4 * (PowerSeries.mk 1) ^ (d - 4) := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    have hd1 : (PowerSeries.mk 1 : PowerSeries ℤ) ^ d =
        PowerSeries.mk 1 * (PowerSeries.mk 1) ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    have hterm4 : ((1 - PowerSeries.X : PowerSeries ℤ) ^ 4) * (PowerSeries.mk 1) ^ d =
        (PowerSeries.mk 1) ^ (d - 4) := by
      rw [hd4, ← mul_assoc, PowerSeries.one_sub_X_pow_mul_mk_one_pow, one_mul]
    have hterm1 : (1 - PowerSeries.X : PowerSeries ℤ) * (PowerSeries.mk 1) ^ d =
        (PowerSeries.mk 1) ^ (d - 1) := by
      rw [hd1, ← mul_assoc, PowerSeries.one_sub_X_mul_mk_one, one_mul]
    rw [hd_ps, add_mul, add_mul, mul_assoc _ ((1 - PowerSeries.X) ^ 4), hterm4,
      mul_assoc _ (1 - PowerSeries.X), hterm1]
    push_cast
    ring
  have hneg : ∀ c < 0, example2RealizationZPiece K d c = ⊥ := fun c hc ↦ by
    rw [example2RealizationZPiece, eq_bot_iff]
    rintro x hx
    rw [Submodule.mem_bot]
    rcases hx with ⟨⟨hx0, hx1, hx2, hx3, hx4⟩, ⟨hx5, hx6, hx7⟩, hx8⟩
    have hbot0 : ∀ i : Fin 2, x.1.1 i = 0 := fun i ↦ by
      have h := mem_piZGradedPiece_iff.mp hx0 i
      rwa [hQ4_neg c hc, Submodule.mem_bot] at h
    have hbot1 : ∀ i : Fin 5, x.1.2.1 i = 0 := fun i ↦ by
      have h := mem_piZGradedPiece_iff.mp hx1 i
      rwa [shiftZGradedPiece_apply, hQ4_neg (c - 1) (by omega), Submodule.mem_bot] at h
    have hbot2 : ∀ i : Fin 6, x.1.2.2.1 i = 0 := fun i ↦ by
      have h := mem_piZGradedPiece_iff.mp hx2 i
      rwa [shiftZGradedPiece_apply, hQ4_neg (c - 2) (by omega), Submodule.mem_bot] at h
    have hbot3 : ∀ i : Fin 4, x.1.2.2.2.1 i = 0 := fun i ↦ by
      have h := mem_piZGradedPiece_iff.mp hx3 i
      rwa [shiftZGradedPiece_apply, hQ4_neg (c - 3) (by omega), Submodule.mem_bot] at h
    have hbot4 : ∀ i : Fin 2, x.1.2.2.2.2 i = 0 := fun i ↦ by
      have h := mem_piZGradedPiece_iff.mp hx4 i
      rwa [shiftZGradedPiece_apply, hQ4_neg (c - 4) (by omega), Submodule.mem_bot] at h
    have hbot5 : ∀ i : Fin 3, x.2.1.1 i = 0 := fun i ↦ by
      have h := mem_piZGradedPiece_iff.mp hx5 i
      rwa [shiftZGradedPiece_apply, hQ1_neg (c - 5) (by omega), Submodule.mem_bot] at h
    have hbot6 : x.2.1.2.1 = 0 := by
      rw [shiftZGradedPiece_apply, hQ1_neg (c - 6) (by omega)] at hx6
      exact (Submodule.mem_bot K).mp hx6
    have hbot7 : ∀ i : Fin 5, x.2.1.2.2 i = 0 := fun i ↦ by
      have h := mem_piZGradedPiece_iff.mp hx7 i
      rwa [shiftZGradedPiece_apply, hQ1_neg (c - 7) (by omega), Submodule.mem_bot] at h
    have hbot8 : ∀ i : Fin 3, x.2.2 i = 0 := fun i ↦ by
      have h := mem_piZGradedPiece_iff.mp hx8 i
      rwa [shiftZGradedPiece_apply, hR_neg (c - 8) (by omega), Submodule.mem_bot] at h
    exact Prod.ext
      (Prod.ext (funext hbot0)
        (Prod.ext (funext hbot1)
          (Prod.ext (funext hbot2) (Prod.ext (funext hbot3) (funext hbot4)))))
      (Prod.ext (Prod.ext (funext hbot5) (Prod.ext hbot6 (funext hbot7))) (funext hbot8))
  have hdim := (example2RealizationModule_zModuleDim K d).2
  have hhp' : zHilbertPowerSeries K (example2RealizationZPiece K d) =
      (example2Poly : PowerSeries ℤ) *
        (PowerSeries.mk 1) ^ zModuleDim K (Fin d) (Example2RealizationModule K d) := by
    rwa [hdim]
  obtain ⟨_, hnum, halg, hdepth⟩ :=
    zHilbertDepth_of_hilbertPowerSeries_eq_example2Poly (Fin d) hneg hhp'
  rw [hdim] at halg hdepth
  exact ⟨hseries, hnum, halg, hdepth⟩

end Example2Module

end Papers.arxiv_1307_6084
