module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, "On the modified entropy
   equation", arXiv:1307.0655, https://arxiv.org/abs/1307.0655. Original paper copyright (c)
   2013 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.FunctionalEquation.ConeHom
public import Papers.arxiv_1307_0655.Defs

import PaperLib.Analysis.FunctionalEquation.Associativity
import PaperLib.Analysis.FunctionalEquation.InfoEquation
import PaperLib.Analysis.FunctionalEquation.InfoRegularity
import Papers.arxiv_1307_0655.MainTheorem

/-!
# Regular Solutions and Corollaries of the Modified Entropy Equation (`arXiv:1307.0655v1`)

Formalization of Section 3 (*Regular solutions of equation (1) and other corollaries*) of
Eszter Gselmann, *"On the modified entropy equation"* (`arXiv:1307.0655v1`).

## Main declarations

- `Papers.arxiv_1307_0655.modified_entropy_boundary_continuous_solution`:
  classification of symmetric solutions of Gselmann's modified entropy equation on
  `Real.openPosOrthant (Fin k)` under continuity of the boundary trace `(u, v) ↦ f 0 u v` on
  `Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k)`.
- `Papers.arxiv_1307_0655.modified_entropy_continuous_solution`:
  continuous solution classification of the modified entropy equation on
  `Real.openPosOrthant (Fin k)`.
- `Papers.arxiv_1307_0655.agms_entropy_equation_solution`:
  representation of symmetric one-dimensional solutions of the generalized entropy equation with
  derivation term `φ (x * y) = x * φ y + y * φ x`.
- `Papers.arxiv_1307_0655.aczel_entropy_equation_iff`:
  Aczél's characterization of Shannon entropy on `aczelDomain` from the classical entropy equation
  on `kaminskiMikusinskiDomain`, positive homogeneity of degree `1`, symmetry, and any one of four
  weak regularity conditions on `x ↦ f (1 - x) x 0` over `(0, 1)`.
- `Papers.arxiv_1307_0655.kaminski_mikusinski_entropy_corollary`:
  Kamiński–Mikusiński continuous characterization of Shannon entropy on
  `kaminskiMikusinskiDomain`.

## Source correspondence

- `main.tex`:
  - Theorem 3.1 (lines 624–740): `modified_entropy_continuous_solution`.
  - Remark 3.2 and proof (lines 742–760): `modified_entropy_boundary_continuous_solution`.
  - Theorem 3.3 (lines 765–822): `agms_entropy_equation_solution`.
  - Theorem 3.4 (lines 825–923): `aczel_entropy_equation_iff`.
  - Corollary 3.5 (lines 925–945): `kaminski_mikusinski_entropy_corollary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1307_0655

section ModifiedEntropyReduction

private def boundaryTrace {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ)
    (u v : Fin k → ℝ) : ℝ := f 0 u v

private def infoProfile {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ)
    (t : Fin k → ℝ) : ℝ := f 0 (1 - t) t

private lemma boundaryTrace_symm {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hsymm : IsSymmetric3 (Real.posOrthant (Fin k)) f)
    {u v : Fin k → ℝ} (hu : u ∈ Real.openPosOrthant (Fin k))
    (hv : v ∈ Real.openPosOrthant (Fin k)) : boundaryTrace f u v = boundaryTrace f v u :=
  hsymm.swap_yz (Real.zero_mem_posOrthant (Fin k))
    (Real.openPosOrthant_subset_posOrthant (Fin k) hu)
    (Real.openPosOrthant_subset_posOrthant (Fin k) hv)

private lemma infoProfile_symm {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hsymm : IsSymmetric3 (Real.posOrthant (Fin k)) f)
    {t : Fin k → ℝ} (ht : t ∈ Real.unitOpenBox (Fin k)) :
    infoProfile f (1 - t) = infoProfile f t := by
  have hsub : (1 : Fin k → ℝ) - (1 - t) = t := by ext i; simp [Pi.sub_apply]
  dsimp only [infoProfile]; rw [hsub]
  exact boundaryTrace_symm hsymm (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht)
    (Real.unitOpenBox_subset_openPosOrthant (Fin k) (Real.one_sub_mem_unitOpenBox ht))

private lemma infoProfile_continuousOn {k : ℕ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hcont : ContinuousOn (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ f 0 p.1 p.2)
      (Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k))) :
    ContinuousOn (infoProfile f) (Real.unitOpenBox (Fin k)) :=
  hcont.comp ((continuous_pi fun i ↦ continuous_const.sub (continuous_apply i)).prodMk
    (continuous_pi continuous_apply)).continuousOn fun _ ht ↦
      ⟨Real.unitOpenBox_subset_openPosOrthant (Fin k) (Real.one_sub_mem_unitOpenBox ht),
       Real.unitOpenBox_subset_openPosOrthant (Fin k) ht⟩

private lemma modifiedEntropy_eq_boundaryTrace {k : ℕ} {μ : (Fin k → ℝ) → ℝ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hsymm : IsSymmetric3 (Real.posOrthant (Fin k)) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant (Fin k)) μ f)
    {x y z : Fin k → ℝ} (hx : x ∈ Real.openPosOrthant (Fin k))
    (hy : y ∈ Real.openPosOrthant (Fin k)) (hz : z ∈ Real.openPosOrthant (Fin k)) :
    f x y z = boundaryTrace f x (y + z) + μ (y + z) * infoProfile f (y / (y + z)) := by
  have ht := Real.div_add_mem_unitOpenBox hy hz
  have h0 : f x (y + z) 0 = boundaryTrace f x (y + z) :=
    hsymm.cycle_xzy (Real.openPosOrthant_subset_posOrthant (Fin k) hx)
      (Real.openPosOrthant_subset_posOrthant (Fin k) (Real.add_mem_openPosOrthant hy hz))
      (Real.zero_mem_posOrthant (Fin k))
  have hprof : f 0 (y / (y + z)) (z / (y + z)) = infoProfile f (y / (y + z)) := by
    rw [← Real.one_sub_div_add_eq hy hz]
    exact boundaryTrace_symm hsymm (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht)
      (Real.unitOpenBox_subset_openPosOrthant (Fin k) (Real.one_sub_mem_unitOpenBox ht))
  rw [heq hx hy hz, h0, hprof]

private lemma boundaryTrace_sub_swap {k : ℕ} {μ a : (Fin k → ℝ) → ℝ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hsymm : IsSymmetric3 (Real.posOrthant (Fin k)) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant (Fin k)) μ f)
    (hprof : ∀ ⦃y z : Fin k → ℝ⦄, y ∈ Real.openPosOrthant (Fin k) →
      z ∈ Real.openPosOrthant (Fin k) →
      μ (y + z) * infoProfile f (y / (y + z)) = a y + a z - a (y + z))
    {x y z : Fin k → ℝ} (hx : x ∈ Real.openPosOrthant (Fin k))
    (hy : y ∈ Real.openPosOrthant (Fin k)) (hz : z ∈ Real.openPosOrthant (Fin k)) :
    boundaryTrace f x (y + z) - a x - a (y + z) =
      boundaryTrace f y (x + z) - a y - a (x + z) := by
  have h1 := modifiedEntropy_eq_boundaryTrace hsymm heq hx hy hz
  have h2 := modifiedEntropy_eq_boundaryTrace hsymm heq hy hx hz
  rw [hprof hy hz] at h1; rw [hprof hx hz] at h2
  have hfxy := hsymm.swap_xy (Real.openPosOrthant_subset_posOrthant (Fin k) hx)
    (Real.openPosOrthant_subset_posOrthant (Fin k) hy)
    (Real.openPosOrthant_subset_posOrthant (Fin k) hz)
  linarith

private lemma infoProfile_isFEIMOn {k : ℕ} {μ : (Fin k → ℝ) → ℝ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hsymm : IsSymmetric3 (Real.posOrthant (Fin k)) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant (Fin k)) μ f) :
    Real.IsFEIMOn μ (infoProfile f) := by
  rw [Real.isFEIMOn_unitOpenBox_iff]; intro x y hx hy hxy
  have hxo := Real.unitOpenBox_subset_openPosOrthant (Fin k) hx
  have hyo := Real.unitOpenBox_subset_openPosOrthant (Fin k) hy
  let z : Fin k → ℝ := 1 - (x + y)
  have hzo := Real.unitOpenBox_subset_openPosOrthant (Fin k) (Real.one_sub_mem_unitOpenBox hxy)
  have hyz_eq : y + z = 1 - x := by ext i; simp [z, Pi.add_apply, Pi.sub_apply]; ring
  have hxz_eq : x + z = 1 - y := by ext i; simp [z, Pi.add_apply, Pi.sub_apply]; ring
  have hswap : f x y z = f y x z :=
    hsymm.swap_xy (Real.openPosOrthant_subset_posOrthant (Fin k) hxo)
      (Real.openPosOrthant_subset_posOrthant (Fin k) hyo)
      (Real.openPosOrthant_subset_posOrthant (Fin k) hzo)
  rw [modifiedEntropy_eq_boundaryTrace hsymm heq hxo hyo hzo,
    modifiedEntropy_eq_boundaryTrace hsymm heq hyo hxo hzo, hyz_eq, hxz_eq,
    boundaryTrace_symm hsymm hxo (Real.unitOpenBox_subset_openPosOrthant (Fin k)
      (Real.one_sub_mem_unitOpenBox hx)),
    boundaryTrace_symm hsymm hyo (Real.unitOpenBox_subset_openPosOrthant (Fin k)
      (Real.one_sub_mem_unitOpenBox hy))] at hswap
  exact hswap

private lemma isMultiplicativeOn_unitOpenBox_of_openPosOrthant {k : ℕ} {μ : (Fin k → ℝ) → ℝ}
    (hμ : Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) μ) :
    Real.IsMultiplicativeOn (Real.unitOpenBox (Fin k)) μ :=
  Real.isMultiplicativeOn_unitOpenBox_iff.mpr fun _ _ hx hy ↦
    (Real.isMultiplicativeOn_openPosOrthant_iff.mp hμ)
      (Real.unitOpenBox_subset_openPosOrthant (Fin k) hx)
      (Real.unitOpenBox_subset_openPosOrthant (Fin k) hy)

private lemma isProjectionOn_unitOpenBox_of_openPosOrthant {k : ℕ} {μ : (Fin k → ℝ) → ℝ}
    (hproj : Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ) :
    Real.IsProjectionOn (Real.unitOpenBox (Fin k)) μ :=
  Real.isProjectionOn_iff.mpr fun _ _ _ _ hx hy hxy_a hxy_m ↦
    hproj ⟨⟨Real.unitOpenBox_subset_posOrthant (Fin k) hx,
      Real.unitOpenBox_subset_posOrthant (Fin k) hy,
      Real.unitOpenBox_subset_openPosOrthant (Fin k) hx,
      Real.unitOpenBox_subset_openPosOrthant (Fin k) hy,
      Real.unitOpenBox_subset_openPosOrthant (Fin k) hxy_a⟩,
     ⟨Real.unitOpenBox_subset_posOrthant (Fin k) hx,
      Real.unitOpenBox_subset_posOrthant (Fin k) hy,
      Real.unitOpenBox_subset_openPosOrthant (Fin k) hx,
      Real.unitOpenBox_subset_openPosOrthant (Fin k) hy,
      Real.unitOpenBox_subset_openPosOrthant (Fin k) hxy_m⟩⟩

private lemma proj_infoProfile_mul_eq {k : ℕ} {μ l : (Fin k → ℝ) → ℝ}
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hproj : Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ)
    (hl : Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l)
    (hrep : ∀ t ∈ Real.unitOpenBox (Fin k),
      infoProfile f t = μ (1 - t) * l (1 - t) + μ t * l t)
    {y z : Fin k → ℝ} (hy : y ∈ Real.openPosOrthant (Fin k))
    (hz : z ∈ Real.openPosOrthant (Fin k)) :
    μ (y + z) * infoProfile f (y / (y + z)) =
      μ y * l y + μ z * l z - μ (y + z) * l (y + z) := by
  have hyz := Real.add_mem_openPosOrthant hy hz
  have ht := Real.div_add_mem_unitOpenBox hy hz
  have h1t_eq : 1 - y / (y + z) = z / (y + z) := Real.one_sub_div_add_eq hy hz
  have hlog := Real.isLogarithmicOn_openPosOrthant_iff.mp hl
  have hproj_eval : ∀ ⦃a b : Fin k → ℝ⦄, a ∈ Real.openPosOrthant (Fin k) →
      b ∈ Real.openPosOrthant (Fin k) → μ (a + b) = μ a + μ b ∧ μ (a * b) = μ a * μ b :=
    fun a b ha hb ↦ hproj ⟨⟨Real.openPosOrthant_subset_posOrthant _ ha,
      Real.openPosOrthant_subset_posOrthant _ hb, ha, hb, Real.add_mem_openPosOrthant ha hb⟩,
      ⟨Real.openPosOrthant_subset_posOrthant _ ha,
      Real.openPosOrthant_subset_posOrthant _ hb, ha, hb, Real.mul_mem_openPosOrthant ha hb⟩⟩
  have hprod_y : (y + z) * (y / (y + z)) = y := by
    ext i; simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]; exact mul_div_cancel₀ _ (hyz i).ne'
  have hprod_z : (y + z) * (z / (y + z)) = z := by
    ext i; simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]; exact mul_div_cancel₀ _ (hyz i).ne'
  have hμy : μ (y + z) * μ (y / (y + z)) = μ y := by
    rw [← (hproj_eval hyz (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht)).2, hprod_y]
  have hμz : μ (y + z) * μ (z / (y + z)) = μ z := by
    rw [← (hproj_eval hyz (Real.unitOpenBox_subset_openPosOrthant (Fin k)
      (h1t_eq ▸ Real.one_sub_mem_unitOpenBox ht))).2, hprod_z]
  have hly : l (y + z) + l (y / (y + z)) = l y := by
    rw [← hlog hyz (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht), hprod_y]
  have hlz : l (y + z) + l (z / (y + z)) = l z := by
    rw [← hlog hyz (Real.unitOpenBox_subset_openPosOrthant (Fin k)
      (h1t_eq ▸ Real.one_sub_mem_unitOpenBox ht)), hprod_z]
  rw [hrep _ ht, h1t_eq]
  calc μ (y + z) * (μ (z / (y + z)) * l (z / (y + z)) + μ (y / (y + z)) * l (y / (y + z)))
      = (μ (y + z) * μ (z / (y + z))) * (l z - l (y + z)) +
          (μ (y + z) * μ (y / (y + z))) * (l y - l (y + z)) := by
        rw [show l (z / (y + z)) = l z - l (y + z) by linarith,
          show l (y / (y + z)) = l y - l (y + z) by linarith]; ring
    _ = μ y * l y + μ z * l z - (μ y + μ z) * l (y + z) := by rw [hμz, hμy]; ring
    _ = μ y * l y + μ z * l z - μ (y + z) * l (y + z) := by rw [← (hproj_eval hy hz).1]

private lemma exists_proj_rep_of_isModifiedEntropyEqOn {k : ℕ} {μ : (Fin k → ℝ) → ℝ}
    (hμ : Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) μ)
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hsymm : IsSymmetric3 (Real.posOrthant (Fin k)) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant (Fin k)) μ f)
    (hproj : Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ) :
    ∃ (l ψ₁ : (Fin k → ℝ) → ℝ), Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l ∧
      ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
        ∀ z ∈ Real.openPosOrthant (Fin k),
        f x y z = μ x * l x + μ y * l y + μ z * l z + ψ₁ (x + y + z) := by
  by_cases hμ0 : ∀ x ∈ Real.openPosOrthant (Fin k), μ x = 0
  · obtain ⟨ψ₁, hψ₁⟩ := Real.exists_eq_add_of_symm_of_swap_add_openPosOrthant
      (H := boundaryTrace f) (fun _ hu _ hv ↦ boundaryTrace_symm hsymm hu hv)
      (fun x hx y hy z hz ↦ by
        simpa using boundaryTrace_sub_swap (a := fun _ : Fin k → ℝ ↦ 0) hsymm heq
          (fun y z hy hz ↦ by simp [hμ0 _ (Real.add_mem_openPosOrthant hy hz)]) hx hy hz)
    refine ⟨fun _ ↦ 0, ψ₁, (Real.isProjectionOn_zero (Real.openPosOrthant (Fin k))).2.2.1,
      fun x hx y hy z hz ↦ ?_⟩
    rw [modifiedEntropy_eq_boundaryTrace hsymm heq hx hy hz,
      hμ0 (y + z) (Real.add_mem_openPosOrthant hy hz), zero_mul, add_zero,
      hψ₁ x hx (y + z) (Real.add_mem_openPosOrthant hy hz), ← add_assoc,
      hμ0 x hx, hμ0 y hy, hμ0 z hz]; ring
  · have hne : ∃ x ∈ Real.unitOpenBox (Fin k), μ x ≠ 0 := by
      rcases (Real.isProjectionOn_openPosOrthant_iff.mp hproj).resolve_left hμ0 with ⟨i₀, hi₀⟩
      exact ⟨fun _ ↦ 1 / 2, Real.half_mem_unitOpenBox (Fin k), by
        rw [hi₀ _ (Real.unitOpenBox_subset_openPosOrthant (Fin k)
          (Real.half_mem_unitOpenBox (Fin k)))]; norm_num⟩
    obtain ⟨l, hl, hrep⟩ := Real.exists_log_of_isFEIMOn_proj_sym
      (isMultiplicativeOn_unitOpenBox_of_openPosOrthant hμ)
      (isProjectionOn_unitOpenBox_of_openPosOrthant hproj) hne
      (infoProfile_isFEIMOn hsymm heq) (fun _ ht ↦ infoProfile_symm hsymm ht)
    obtain ⟨ψ₁, hψ₁⟩ := Real.exists_eq_add_of_symm_of_swap_add_openPosOrthant
      (H := fun u v ↦ boundaryTrace f u v - μ u * l u - μ v * l v)
      (fun u hu v hv ↦ by simp only [boundaryTrace_symm hsymm hu hv]; ring)
      (fun _ hx _ hy _ hz ↦ boundaryTrace_sub_swap (a := fun u ↦ μ u * l u) hsymm heq
        (fun y z hy hz ↦ proj_infoProfile_mul_eq hproj hl hrep hy hz) hx hy hz)
    refine ⟨l, ψ₁, hl, fun x hx y hy z hz ↦ ?_⟩
    have h1 := modifiedEntropy_eq_boundaryTrace hsymm heq hx hy hz
    rw [proj_infoProfile_mul_eq hproj hl hrep hy hz] at h1
    have hH := hψ₁ x hx (y + z) (Real.add_mem_openPosOrthant hy hz)
    rw [← add_assoc] at hH; linarith

end ModifiedEntropyReduction

section RegularityExtraction

private lemma isOpen_unitOpenBox (k : ℕ) : IsOpen (Real.unitOpenBox (Fin k)) := by
  have heq : Real.unitOpenBox (Fin k) =
      ⋂ i : Fin k, (fun x : Fin k → ℝ ↦ x i) ⁻¹' Set.Ioo 0 1 := by
    ext x; simp [Real.mem_unitOpenBox_iff]
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)

private lemma isOpen_openPosOrthant (k : ℕ) : IsOpen (Real.openPosOrthant (Fin k)) := by
  have heq : Real.openPosOrthant (Fin k) =
      ⋂ i : Fin k, (fun x : Fin k → ℝ ↦ x i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [Real.mem_openPosOrthant_iff]
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

private lemma log_coord_proj_split {l_coord : ℝ → ℝ}
    (hlog : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l_coord (a * b) = l_coord a + l_coord b)
    (hcont : ContinuousOn (fun t : ℝ ↦ t * l_coord t + (1 - t) * l_coord (1 - t))
      (Set.Ioo (0 : ℝ) 1)) :
    ∃ (c₀ : ℝ) (φ : ℝ → ℝ), (∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → φ (a + b) = φ a + φ b) ∧
      ∀ t : ℝ, 0 < t → t * l_coord t = c₀ * (t * Real.log t) + φ t := by
  let g₀ : ℝ → ℝ := fun t ↦ t * l_coord t + (1 - t) * l_coord (1 - t)
  have hg₀_symm : Real.IsSymmInfoFun1D g₀ := by
    refine ⟨fun t _ ↦ by dsimp only [g₀]; rw [sub_sub_cancel]; ring, fun x y hx hy hxy ↦ ?_⟩
    have h1x : 0 < 1 - x := by linarith
    have h1y : 0 < 1 - y := by linarith
    have h1xy : 0 < 1 - x - y := by linarith
    have lyx : l_coord y = l_coord (1 - x) + l_coord (y / (1 - x)) := by
      rw [← hlog h1x (div_pos hy h1x), mul_div_cancel₀ y h1x.ne']
    have lxy : l_coord x = l_coord (1 - y) + l_coord (x / (1 - y)) := by
      rw [← hlog h1y (div_pos hx h1y), mul_div_cancel₀ x h1y.ne']
    have h1myx : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by field_simp [h1x.ne']
    have h1mxy : 1 - x / (1 - y) = (1 - x - y) / (1 - y) := by field_simp [h1y.ne']; ring
    have l1myx : l_coord (1 - x - y) = l_coord (1 - x) + l_coord (1 - y / (1 - x)) := by
      rw [h1myx, ← hlog h1x (div_pos h1xy h1x), mul_div_cancel₀ (1 - x - y) h1x.ne']
    have l1mxy : l_coord (1 - x - y) = l_coord (1 - y) + l_coord (1 - x / (1 - y)) := by
      rw [h1mxy, ← hlog h1y (div_pos h1xy h1y), mul_div_cancel₀ (1 - x - y) h1y.ne']
    dsimp only [g₀]
    rw [show l_coord (y / (1 - x)) = l_coord y - l_coord (1 - x) by linarith,
      show l_coord (1 - y / (1 - x)) = l_coord (1 - x - y) - l_coord (1 - x) by linarith,
      show l_coord (x / (1 - y)) = l_coord x - l_coord (1 - y) by linarith,
      show l_coord (1 - x / (1 - y)) = l_coord (1 - x - y) - l_coord (1 - y) by linarith,
      h1myx, h1mxy]
    field_simp [h1x.ne', h1y.ne']; ring
  obtain ⟨c₀, hc₀⟩ := Real.eq_mul_shannonInfo1D_of_continuousOn hg₀_symm hcont
  let δ : ℝ → ℝ := fun t ↦ l_coord t - c₀ * Real.log t
  let φ : ℝ → ℝ := fun t ↦ t * δ t
  have hδ_log : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → δ (a * b) = δ a + δ b := fun a b ha hb ↦ by
    dsimp only [δ]; rw [hlog ha hb, Real.log_mul ha.ne' hb.ne']; ring
  have hδ1 : δ 1 = 0 := by have h := hδ_log zero_lt_one zero_lt_one; rw [mul_one] at h; linarith
  have hφ_sym : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t + φ (1 - t) = 0 := fun t ht ↦ by
    have h1 := hc₀ t ht; rw [Real.shannonInfo1D_apply] at h1
    dsimp only [g₀, φ, δ] at h1 ⊢; linarith
  have hφ_shift : ∀ u : ℝ, 0 < u → φ (1 + u) = φ u := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith
    have hs := hφ_sym (1 / (1 + u)) ⟨div_pos zero_lt_one h1u, (div_lt_one h1u).mpr (by linarith)⟩
    rw [show 1 - 1 / (1 + u) = u / (1 + u) by field_simp [h1u.ne']; ring] at hs
    have hδ_inv : δ (1 / (1 + u)) = -δ (1 + u) := by
      have hm := hδ_log (div_pos zero_lt_one h1u) h1u
      rw [div_mul_cancel₀ 1 h1u.ne'] at hm; linarith
    have hδ_div : δ (u / (1 + u)) = δ u - δ (1 + u) := by
      have hm := hδ_log (div_pos hu h1u) h1u; rw [div_mul_cancel₀ u h1u.ne'] at hm; linarith
    dsimp only [φ] at hs ⊢; rw [hδ_inv, hδ_div] at hs
    have hmul := congrArg ((1 + u) * ·) hs; field_simp [h1u.ne'] at hmul; linarith
  refine ⟨c₀, φ, fun a b ha hb ↦ ?_, fun t _ ↦ by dsimp only [φ, δ]; ring⟩
  have hsh := hφ_shift (b / a) (div_pos hb ha)
  rw [show 1 + b / a = (a + b) / a by field_simp [ha.ne']] at hsh
  have hδ_ba : δ (b / a) = δ b - δ a := by
    have hm := hδ_log (div_pos hb ha) ha; rw [div_mul_cancel₀ b ha.ne'] at hm; linarith
  have hδ_aba : δ ((a + b) / a) = δ (a + b) - δ a := by
    have hm := hδ_log (div_pos (add_pos ha hb) ha) ha
    rw [div_mul_cancel₀ (a + b) ha.ne'] at hm; linarith
  dsimp only [φ] at hsh ⊢; rw [hδ_ba, hδ_aba] at hsh
  have hmul := congrArg (a * ·) hsh; field_simp [ha.ne'] at hmul; linarith

private lemma log_coord_other_eq_mul_log {l_coord : ℝ → ℝ}
    (hlog : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l_coord (a * b) = l_coord a + l_coord b)
    (hcont : ContinuousOn (fun t : ℝ ↦ l_coord (t * (1 - t))) (Set.Ioo (0 : ℝ) 1)) :
    ∃ c_j : ℝ, ∀ t : ℝ, 0 < t → l_coord t = c_j * Real.log t := by
  let σ : ℝ → ℝ := fun s ↦ (1 - Real.sqrt (1 - 4 * s)) / 2
  have hσ_cont : Continuous σ :=
    (continuous_const.sub (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))).div_const 2
  have hσ_maps : Set.MapsTo σ (Set.Ioo (0 : ℝ) (1 / 4)) (Set.Ioo (0 : ℝ) 1) := fun s hs ↦ by
    have h14s : 0 < 1 - 4 * s := by linarith [hs.2]
    have hsq_pos : 0 < Real.sqrt (1 - 4 * s) := Real.sqrt_pos.mpr h14s
    have hsq_lt : Real.sqrt (1 - 4 * s) < 1 :=
      calc Real.sqrt (1 - 4 * s) < Real.sqrt 1 := Real.sqrt_lt_sqrt h14s.le (by linarith [hs.1])
        _ = 1 := Real.sqrt_one
    dsimp only [σ]; exact ⟨by linarith, by linarith⟩
  have hσ_prod : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 4), σ s * (1 - σ s) = s := fun s hs ↦ by
    have hsq : Real.sqrt (1 - 4 * s) ^ 2 = 1 - 4 * s := Real.sq_sqrt (by linarith [hs.2])
    dsimp only [σ]
    calc (1 - Real.sqrt (1 - 4 * s)) / 2 * (1 - (1 - Real.sqrt (1 - 4 * s)) / 2)
        = (1 - Real.sqrt (1 - 4 * s) ^ 2) / 4 := by ring
      _ = s := by rw [hsq]; ring
  have hcont_quarter : ContinuousOn l_coord (Set.Ioo (0 : ℝ) (1 / 4)) :=
    (hcont.comp hσ_cont.continuousOn hσ_maps).congr fun s hs ↦ by
      simp only [Function.comp_apply, hσ_prod s hs]
  have hcont_Ioi : ContinuousOn l_coord (Set.Ioi (0 : ℝ)) := by
    intro x₀ hx₀
    have hx₀_pos : 0 < x₀ := hx₀
    have hm_pos : 0 < 8 * x₀ := mul_pos (by norm_num) hx₀_pos
    have hx₀_mem : x₀ / (8 * x₀) ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
      ⟨div_pos hx₀_pos hm_pos, by rw [div_lt_div_iff₀ hm_pos (by norm_num)]; linarith⟩
    have hcat : ContinuousAt (fun x : ℝ ↦ l_coord (8 * x₀) + l_coord (x / (8 * x₀))) x₀ :=
      continuousAt_const.add ((hcont_quarter.continuousAt
        (Ioo_mem_nhds hx₀_mem.1 hx₀_mem.2)).comp
        (f := fun x : ℝ ↦ x / (8 * x₀)) (continuousAt_id.div_const _))
    have hev : (fun x : ℝ ↦ l_coord (8 * x₀) + l_coord (x / (8 * x₀))) =ᶠ[nhds x₀] l_coord := by
      filter_upwards [Ioi_mem_nhds hx₀_pos] with x hx
      rw [← hlog hm_pos (div_pos hx hm_pos), mul_div_cancel₀ x hm_pos.ne']
    exact (hcat.congr hev).continuousWithinAt
  exact Real.continuousOn_Ioi_logarithmic_iff.mp ⟨hcont_Ioi, hlog⟩

private lemma continuousOn_of_isMultiplicativeOn_not_proj_sum_continuousOn {k : ℕ}
    {μ : (Fin k → ℝ) → ℝ}
    (hμ : Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) μ)
    (hnproj : ¬ Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ)
    (hs : ContinuousOn (fun t : Fin k → ℝ ↦ μ (1 - t) + μ t) (Real.unitOpenBox (Fin k))) :
    ContinuousOn μ (Real.openPosOrthant (Fin k)) := by
  have hmul := Real.isMultiplicativeOn_openPosOrthant_iff.mp hμ
  have hμ_ne : ∀ x ∈ Real.openPosOrthant (Fin k), μ x ≠ 0 := fun a ha ha0 ↦ hnproj <| by
    have h1 : μ 1 = 0 := by
      have hm := hmul ha (Real.inv_mem_openPosOrthant ha)
      have ha_inv : a * a⁻¹ = 1 := by ext i; exact mul_inv_cancel₀ (ha i).ne'
      rwa [ha_inv, ha0, zero_mul] at hm
    have hz : ∀ x ∈ Real.openPosOrthant (Fin k), μ x = 0 := fun x hx ↦ by
      have hm := hmul (Real.one_mem_openPosOrthant (Fin k)) hx; rwa [one_mul, h1, zero_mul] at hm
    exact (Real.isProjectionOn_congr hz).mpr
      (Real.isProjectionOn_zero (Real.openPosOrthant (Fin k))).2.2.2
  have hμ_pos : ∀ x ∈ Real.openPosOrthant (Fin k), 0 < μ x := fun x hx ↦ by
    let r : Fin k → ℝ := fun i ↦ Real.sqrt (x i)
    have hr : r ∈ Real.openPosOrthant (Fin k) := fun i ↦ Real.sqrt_pos.mpr (hx i)
    have hrr : r * r = x := by ext i; exact Real.mul_self_sqrt (hx i).le
    have hsq : μ x = μ r * μ r := by rw [← hrr, hmul hr hr]
    exact lt_of_le_of_ne (by rw [hsq]; exact mul_self_nonneg _) (hμ_ne x hx).symm
  have hμ1 : μ 1 = 1 := by
    have hm := hmul (Real.one_mem_openPosOrthant (Fin k)) (Real.one_mem_openPosOrthant (Fin k))
    rw [one_mul] at hm
    exact mul_left_cancel₀ (hμ_ne 1 (Real.one_mem_openPosOrthant (Fin k))) (by linarith)
  let s : (Fin k → ℝ) → ℝ := fun t ↦ μ (1 - t) + μ t
  have hs_pos : ∀ t ∈ Real.unitOpenBox (Fin k), 0 < s t := fun t ht ↦
    add_pos (hμ_pos _ (Real.unitOpenBox_subset_openPosOrthant (Fin k)
      (Real.one_sub_mem_unitOpenBox ht)))
      (hμ_pos _ (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht))
  have hex_y₁ : ∃ y₁ ∈ Real.unitOpenBox (Fin k), s (1 / (1 + y₁)) ≠ 1 := by
    by_contra hall; push Not at hall
    have hhalf_add : ∀ ⦃u v : Fin k → ℝ⦄, u ∈ Real.openPosOrthant (Fin k) →
        v ∈ Real.openPosOrthant (Fin k) → (∀ i, u i < v i) → μ (u + v) = μ u + μ v := by
      intro u v hu hv huv
      have hsy := hall (u / v) fun i ↦ ⟨div_pos (hu i) (hv i), (div_lt_one (hv i)).mpr (huv i)⟩
      have h1y_eq : 1 - 1 / (1 + u / v) = u / (u + v) := by
        ext i; have hvi : v i ≠ 0 := (hv i).ne'
        have hpos1 : 0 < 1 + u i / v i := add_pos zero_lt_one (div_pos (hu i) (hv i))
        simp only [Pi.sub_apply, Pi.one_apply, Pi.div_apply, Pi.add_apply]
        rw [one_sub_div hpos1.ne', add_sub_cancel_left, one_add_div hvi,
          div_div_div_cancel_right₀ hvi, add_comm]
      have h1y_eq' : 1 / (1 + u / v) = v / (u + v) := by
        ext i; have hvi : v i ≠ 0 := (hv i).ne'
        simp only [Pi.one_apply, Pi.div_apply, Pi.add_apply]
        rw [one_add_div hvi, one_div_div, add_comm]
      dsimp only [s] at hsy; rw [h1y_eq, h1y_eq'] at hsy
      have huv_o := Real.add_mem_openPosOrthant hu hv
      have hm1 := hmul huv_o (Real.unitOpenBox_subset_openPosOrthant (Fin k)
        (Real.div_add_mem_unitOpenBox hu hv))
      have hm2 := hmul huv_o (Real.unitOpenBox_subset_openPosOrthant (Fin k)
        (Real.div_add_mem_unitOpenBox hv hu))
      have hp1 : (u + v) * (u / (u + v)) = u := by
        ext i; simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]
        exact mul_div_cancel₀ _ (huv_o i).ne'
      have hp2 : (u + v) * (v / (v + u)) = v := by
        ext i; have hvui : v i + u i ≠ 0 := (add_pos (hv i) (hu i)).ne'
        simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]
        rw [add_comm (u i) (v i)]; exact mul_div_cancel₀ _ hvui
      rw [hp1] at hm1; rw [hp2] at hm2
      have hm2' : μ v = μ (u + v) * μ (v / (u + v)) := by
        have hac : v + u = u + v := add_comm v u; rwa [hac] at hm2
      calc μ (u + v) = μ (u + v) * (μ (u / (u + v)) + μ (v / (u + v))) := by rw [hsy, mul_one]
        _ = μ u + μ v := by rw [mul_add, ← hm1, ← hm2']
    apply hnproj
    refine Real.isProjectionOn_of_isAdditiveOn_of_isMultiplicativeOn ?_ hμ
    rw [Real.isAdditiveOn_iff]; intro u v _ _ hu hv _
    let M : ℝ := ∑ i : Fin k, (u i + v i) + 1
    have hM : ∀ i : Fin k, u i + v i < M := fun i ↦ by
      have hle := Finset.single_le_sum (f := fun j : Fin k ↦ u j + v j)
        (fun j _ ↦ by linarith [hu j, hv j]) (Finset.mem_univ i)
      dsimp only [M]; linarith
    let w : Fin k → ℝ := fun _ ↦ M
    have hw : w ∈ Real.openPosOrthant (Fin k) := fun i ↦ by
      have : 0 < u i + v i := add_pos (hu i) (hv i); linarith [hM i]
    have h1 := hhalf_add hu (Real.add_mem_openPosOrthant hv hw) fun i ↦ by
      simp only [w, Pi.add_apply]; linarith [hv i, hM i]
    have h2 := hhalf_add hv hw fun i ↦ by simp only [w]; linarith [hu i, hM i]
    have h3 := hhalf_add (Real.add_mem_openPosOrthant hu hv) hw fun i ↦ by
      simp only [w, Pi.add_apply]; exact hM i
    rw [← add_assoc] at h1; linarith
  obtain ⟨y₁, hy₁, hsy₁⟩ := hex_y₁
  let hvec : Fin k → ℝ := fun _ ↦ 1 / 2
  have hh_box : hvec ∈ Real.unitOpenBox (Fin k) := Real.half_mem_unitOpenBox (Fin k)
  have hh_pos : 0 < μ hvec := hμ_pos hvec (Real.unitOpenBox_subset_openPosOrthant (Fin k) hh_box)
  have hformula : ∀ y ∈ Real.unitOpenBox (Fin k), s (1 / (1 + y)) ≠ 1 →
      μ y = (s ((1 - y) / 2) / μ hvec - s y - 1 / s (1 / (1 + y))) *
        (s (1 / (1 + y)) / (1 - s (1 / (1 + y)))) := by
    intro y hy hsy_ne
    have hyo := Real.unitOpenBox_subset_openPosOrthant (Fin k) hy
    have h1y_o := Real.add_mem_openPosOrthant (Real.one_mem_openPosOrthant (Fin k)) hyo
    have h1my_o := Real.unitOpenBox_subset_openPosOrthant (Fin k) (Real.one_sub_mem_unitOpenBox hy)
    have hinv_box : 1 / (1 + y) ∈ Real.unitOpenBox (Fin k) := fun i ↦
      ⟨div_pos zero_lt_one (h1y_o i), (div_lt_one (h1y_o i)).mpr (by simp [hyo i])⟩
    have hinv_sub : 1 - 1 / (1 + y) = y / (1 + y) := by
      ext i; simp only [Pi.sub_apply, Pi.one_apply, Pi.div_apply, Pi.add_apply]
      have hi : 1 + y i ≠ 0 := (h1y_o i).ne'
      rw [one_sub_div hi, add_sub_cancel_left]
    have hm_1 : μ (1 + y) * μ (1 / (1 + y)) = 1 := by
      rw [← hmul h1y_o (Real.unitOpenBox_subset_openPosOrthant (Fin k) hinv_box),
        show (1 + y) * (1 / (1 + y)) = 1 by
          ext i; simp only [Pi.mul_apply, Pi.div_apply, Pi.one_apply, Pi.add_apply]
          exact mul_one_div_cancel (h1y_o i).ne', hμ1]
    have hm_y : μ (1 + y) * μ (y / (1 + y)) = μ y := by
      rw [← hmul h1y_o (Real.unitOpenBox_subset_openPosOrthant (Fin k)
        (Real.one_sub_mem_unitOpenBox hinv_box |> fun h ↦ by rwa [hinv_sub] at h)),
        show (1 + y) * (y / (1 + y)) = y by
          ext i; simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]
          exact mul_div_cancel₀ _ (h1y_o i).ne']
    have hs1 : μ (1 + y) * s (1 / (1 + y)) = 1 + μ y := by
      dsimp only [s]; rw [hinv_sub, mul_add, hm_1, hm_y, add_comm]
    have hs2 : s ((1 - y) / 2) = μ hvec * (μ (1 + y) + μ (1 - y)) := by
      have hp1 : hvec * (1 + y) = 1 - (1 - y) / 2 := by
        ext i; simp only [hvec, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
          Pi.ofNat_apply]; ring
      have hp2 : hvec * (1 - y) = (1 - y) / 2 := by
        ext i; simp only [hvec, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Pi.ofNat_apply]; ring
      dsimp only [s]; rw [← hp1, ← hp2,
        hmul (Real.unitOpenBox_subset_openPosOrthant (Fin k) hh_box) h1y_o,
        hmul (Real.unitOpenBox_subset_openPosOrthant (Fin k) hh_box) h1my_o, mul_add]
    have hs_inv_pos : 0 < s (1 / (1 + y)) := hs_pos _ hinv_box
    have hdiv_h : s ((1 - y) / 2) / μ hvec = μ (1 + y) + μ (1 - y) :=
      div_eq_of_eq_mul hh_pos.ne' (hs2.trans (mul_comm _ _))
    rw [eq_div_of_mul_eq hs_inv_pos.ne' hs1, show μ (1 - y) = s y - μ y by dsimp only [s]; ring]
      at hdiv_h
    have hlin : μ y * ((1 - s (1 / (1 + y))) / s (1 / (1 + y))) =
        s ((1 - y) / 2) / μ hvec - s y - 1 / s (1 / (1 + y)) := by
      field_simp [hs_inv_pos.ne'] at hdiv_h ⊢; linarith
    rw [← hlin]; field_simp [hs_inv_pos.ne', sub_ne_zero.mpr hsy_ne.symm]
  have hcont_at_y₁ : ContinuousAt μ y₁ := by
    let φ₁ : (Fin k → ℝ) → (Fin k → ℝ) := fun y ↦ 1 / (1 + y)
    let φ₂ : (Fin k → ℝ) → (Fin k → ℝ) := fun y ↦ (1 - y) / 2
    have hbox_nhds : Real.unitOpenBox (Fin k) ∈ nhds y₁ := (isOpen_unitOpenBox k).mem_nhds hy₁
    have hφ₁_on : ContinuousOn φ₁ (Real.unitOpenBox (Fin k)) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_const.div
        (continuousOn_const.add (continuous_apply i).continuousOn)
        fun y hy ↦ (add_pos zero_lt_one (hy i).1).ne'
    have hφ₂_cont : ContinuousAt φ₂ y₁ :=
      (continuous_pi fun i ↦ (continuous_const.sub (continuous_apply i)).div_const 2).continuousAt
    have hφ₁_mem : φ₁ y₁ ∈ Real.unitOpenBox (Fin k) := fun i ↦ by
      have hi := (Real.mem_unitOpenBox_iff.mp hy₁) i
      simp only [φ₁, Pi.div_apply, Pi.one_apply, Pi.add_apply]
      exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hφ₂_mem : φ₂ y₁ ∈ Real.unitOpenBox (Fin k) := fun i ↦ by
      have hi := (Real.mem_unitOpenBox_iff.mp hy₁) i
      simp only [φ₂, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply]
      exact ⟨by linarith, by linarith⟩
    have hs_y₁ : ContinuousAt s y₁ := hs.continuousAt hbox_nhds
    have hs_φ₁ : ContinuousAt (fun y ↦ s (φ₁ y)) y₁ :=
      (hs.continuousAt ((isOpen_unitOpenBox k).mem_nhds hφ₁_mem)).comp
        (hφ₁_on.continuousAt hbox_nhds)
    have hs_φ₂ : ContinuousAt (fun y ↦ s (φ₂ y)) y₁ :=
      (hs.continuousAt ((isOpen_unitOpenBox k).mem_nhds hφ₂_mem)).comp hφ₂_cont
    have hrhs_cont : ContinuousAt (fun y ↦
        (s (φ₂ y) / μ hvec - s y - 1 / s (φ₁ y)) * (s (φ₁ y) / (1 - s (φ₁ y)))) y₁ :=
      (((hs_φ₂.div_const (μ hvec)).sub hs_y₁).sub
        (continuousAt_const.div hs_φ₁ (hs_pos _ hφ₁_mem).ne')).mul
        (hs_φ₁.div (continuousAt_const.sub hs_φ₁) (sub_ne_zero.mpr hsy₁.symm))
    refine hrhs_cont.congr ?_
    filter_upwards [hbox_nhds, hs_φ₁.eventually_ne hsy₁] with y hy hne_y
    exact (hformula y hy hne_y).symm
  intro x₀ hx₀
  let scale : (Fin k → ℝ) → (Fin k → ℝ) := fun x ↦ (y₁ / x₀) * x
  have hscale_cont : Continuous scale :=
    continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  have hscale_x₀ : scale x₀ = y₁ := by
    ext i; simp only [scale, Pi.mul_apply, Pi.div_apply]; field_simp [(hx₀ i).ne']
  have hcomp : ContinuousAt (fun x : Fin k → ℝ ↦ μ (scale x)) x₀ :=
    ContinuousAt.comp (g := μ) (f := scale) (x := x₀) (by rwa [hscale_x₀])
      hscale_cont.continuousAt
  have hcat : ContinuousAt (fun x : Fin k → ℝ ↦ μ (x₀ / y₁) * μ (scale x)) x₀ :=
    continuousAt_const.mul hcomp
  have hev : (fun x : Fin k → ℝ ↦ μ (x₀ / y₁) * μ (scale x)) =ᶠ[nhds x₀] μ := by
    filter_upwards [(isOpen_openPosOrthant k).mem_nhds hx₀] with x hx
    have hco := Real.div_mem_openPosOrthant hx₀ (Real.unitOpenBox_subset_openPosOrthant (Fin k) hy₁)
    have hso := Real.mul_mem_openPosOrthant
      (Real.div_mem_openPosOrthant (Real.unitOpenBox_subset_openPosOrthant (Fin k) hy₁) hx₀) hx
    have hprod : (x₀ / y₁) * scale x = x := by
      ext i; simp only [scale, Pi.mul_apply, Pi.div_apply]; field_simp [(hx₀ i).ne', (hy₁ i).1.ne']
    rw [← hmul hco hso, hprod]
  exact (hcat.congr hev).continuousWithinAt

private lemma proj_log_regularize {k : ℕ} (i₀ : Fin k) {l₀ : (Fin k → ℝ) → ℝ}
    (hl₀ : Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l₀)
    (hsum_cont : ContinuousOn
      (fun t : Fin k → ℝ ↦ (1 - t i₀) * l₀ (1 - t) + t i₀ * l₀ t)
      (Real.unitOpenBox (Fin k))) :
    ∃ (l : (Fin k → ℝ) → ℝ) (φ : ℝ → ℝ),
      ContinuousOn l (Real.openPosOrthant (Fin k)) ∧
      Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l ∧
      (∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → φ (a + b) = φ a + φ b) ∧
      ∀ x ∈ Real.openPosOrthant (Fin k), x i₀ * l₀ x = x i₀ * l x + φ (x i₀) := by
  obtain ⟨l_coord, hl_coord, hl₀_sum⟩ := Real.isLogarithmicOn_openPosOrthant_iff_sum.mp hl₀
  let half : Fin k → ℝ := fun _ ↦ 1 / 2
  have hupd_maps : ∀ j : Fin k,
      Set.MapsTo (fun t : ℝ ↦ Function.update half j t) (Set.Ioo (0 : ℝ) 1)
        (Real.unitOpenBox (Fin k)) := fun j t ht m ↦ by
    by_cases hmj : m = j
    · subst hmj; simp [ht.1, ht.2]
    · simp [half, hmj]; norm_num
  have hupd_sum : ∀ (j : Fin k) {t : ℝ}, 0 < t → t < 1 →
      l₀ (Function.update half j t) =
        l_coord j t + ∑ m ∈ Finset.univ.erase j, l_coord m (1 / 2) ∧
      l₀ (1 - Function.update half j t) =
        l_coord j (1 - t) + ∑ m ∈ Finset.univ.erase j, l_coord m (1 / 2) := by
    intro j t ht0 ht1
    have hmem : Function.update half j t ∈ Real.unitOpenBox (Fin k) := hupd_maps j ⟨ht0, ht1⟩
    refine ⟨?_, ?_⟩
    · rw [hl₀_sum _ (Real.unitOpenBox_subset_openPosOrthant (Fin k) hmem),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun m hm ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    · rw [hl₀_sum _ (Real.unitOpenBox_subset_openPosOrthant (Fin k)
          (Real.one_sub_mem_unitOpenBox hmem)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [Pi.sub_apply, Pi.one_apply, Function.update_self]; congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]; dsimp only [half]; norm_num
  have hcont_i₀ : ContinuousOn
      (fun t : ℝ ↦ t * l_coord i₀ t + (1 - t) * l_coord i₀ (1 - t)) (Set.Ioo (0 : ℝ) 1) := by
    refine ((hsum_cont.comp (continuous_const.update i₀ continuous_id).continuousOn
      (hupd_maps i₀)).sub
      (continuousOn_const (c := ∑ j ∈ Finset.univ.erase i₀, l_coord j (1 / 2)))).congr
      fun t ht ↦ ?_
    obtain ⟨hl1, hl2⟩ := hupd_sum i₀ ht.1 ht.2
    simp only [Function.comp_apply, Pi.sub_apply, id_eq, Function.update_self]
    rw [hl1, hl2]; ring
  obtain ⟨c₀, φ, hφ_add, hl_i₀⟩ := log_coord_proj_split (hl_coord i₀) hcont_i₀
  have hc_other : ∀ j : Fin k, j ≠ i₀ →
      ∃ c_j : ℝ, ∀ t : ℝ, 0 < t → l_coord j t = c_j * Real.log t := by
    intro j hj
    refine log_coord_other_eq_mul_log (hl_coord j) ?_
    refine ((continuousOn_const (c := (2 : ℝ))).mul ((hsum_cont.comp
      (continuous_const.update j continuous_id).continuousOn (hupd_maps j)).sub
      (continuousOn_const (c := ∑ m ∈ Finset.univ.erase j, l_coord m (1 / 2))))).congr
      fun t ht ↦ ?_
    obtain ⟨hl1, hl2⟩ := hupd_sum j ht.1 ht.2
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq]
    rw [Function.update_of_ne hj.symm]
    dsimp only [half]
    rw [hl1, hl2, hl_coord j ht.1 (sub_pos.mpr ht.2)]; ring
  classical
  let c : Fin k → ℝ := fun j ↦ if hj : j = i₀ then c₀ else Classical.choose (hc_other j hj)
  let l : (Fin k → ℝ) → ℝ := fun x ↦ ∑ j : Fin k, c j * Real.log (x j)
  have ⟨hl_cont, hl_log⟩ :=
    Real.continuousOn_openPosOrthant_logarithmic_iff.mpr ⟨c, fun _ _ ↦ rfl⟩
  refine ⟨l, φ, hl_cont, hl_log, hφ_add, fun x hx ↦ ?_⟩
  rw [hl₀_sum x hx]; dsimp only [l]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hsum_eq : ∑ j ∈ Finset.univ.erase i₀, l_coord j (x j) =
      ∑ j ∈ Finset.univ.erase i₀, c j * Real.log (x j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hne_j : j ≠ i₀ := Finset.ne_of_mem_erase hj
      simp only [c, hne_j, ↓reduceDIte]
      exact Classical.choose_spec (hc_other j hne_j) (x j) (hx j)
  rw [hsum_eq]; simp only [c, ↓reduceDIte]
  rw [mul_add, hl_i₀ (x i₀) (hx i₀), mul_add]; ring

end RegularityExtraction

section MainTheorems

/-- **Boundary-continuous solution of Gselmann's modified entropy equation** (`arXiv:1307.0655v1`,
Remark 3.2, `main.tex:742-760`): if `(μ, f)` solves
`IsModifiedEntropyEqOn (Real.openPosOrthant (Fin k)) μ f` with `μ` multiplicative on
`Real.openPosOrthant (Fin k)`, `f` symmetric on `Real.posOrthant (Fin k)`, and the boundary
trace `(u, v) ↦ f 0 u v` continuous on
`Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k)`, then `f` falls into the three
continuous representation branches according to whether `μ` is a projection, `μ ≡ 1`, or
otherwise. -/
theorem modified_entropy_boundary_continuous_solution {k : ℕ}
    {μ : (Fin k → ℝ) → ℝ} (hμ : Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) μ)
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hsymm : IsSymmetric3 (Real.posOrthant (Fin k)) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant (Fin k)) μ f)
    (hcont : ContinuousOn (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ f 0 p.1 p.2)
      (Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k))) :
    (Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ →
      ∃ (l ψ₁ : (Fin k → ℝ) → ℝ),
        ContinuousOn l (Real.openPosOrthant (Fin k)) ∧
        Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l ∧
        ContinuousOn ψ₁ (Real.openPosOrthant (Fin k)) ∧
        ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = μ x * l x + μ y * l y + μ z * l z + ψ₁ (x + y + z)) ∧
    ((∀ x ∈ Real.openPosOrthant (Fin k), μ x = 1) →
      ∃ ψ₂ : (Fin k → ℝ) → ℝ,
        ContinuousOn ψ₂ (Real.openPosOrthant (Fin k)) ∧
        ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = ψ₂ (x + y + z)) ∧
    (¬ Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ →
      ¬ (∀ x ∈ Real.openPosOrthant (Fin k), μ x = 1) →
      ∃ (ψ₃ : (Fin k → ℝ) → ℝ) (b : ℝ),
        ContinuousOn ψ₃ (Real.openPosOrthant (Fin k)) ∧
        ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = b * (μ x + μ y + μ z) + ψ₃ (x + y + z)) := by
  have hF_cont : ContinuousOn (Function.uncurry (boundaryTrace f))
      (Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k)) := hcont
  have hh_cont : ContinuousOn (infoProfile f) (Real.unitOpenBox (Fin k)) :=
    infoProfile_continuousOn hcont
  have hμ_box := isMultiplicativeOn_unitOpenBox_of_openPosOrthant hμ
  have hfeim := infoProfile_isFEIMOn hsymm heq
  have hfst_cont : Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ p.1) := continuous_fst
  have hsnd_cont : Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ p.2) := continuous_snd
  have hmap1 : Set.MapsTo (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ p.1)
      (Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k))
      (Real.openPosOrthant (Fin k)) := fun _ hp ↦ hp.1
  have hmap2 : Set.MapsTo (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ p.2)
      (Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k))
      (Real.openPosOrthant (Fin k)) := fun _ hp ↦ hp.2
  refine ⟨?_, ?_, ?_⟩
  · intro hproj
    rcases Real.isProjectionOn_openPosOrthant_iff.mp hproj with hμ0 | ⟨i₀, hi₀⟩
    · obtain ⟨ψ₁, hψ₁_cont, hψ₁⟩ :=
        Real.exists_continuousOn_eq_add_of_symm_of_swap_add_openPosOrthant
          (H := boundaryTrace f) (fun _ hu _ hv ↦ boundaryTrace_symm hsymm hu hv)
          (fun x hx y hy z hz ↦ by
            simpa using boundaryTrace_sub_swap (a := fun _ : Fin k → ℝ ↦ 0) hsymm heq
              (fun y z hy hz ↦ by simp [hμ0 _ (Real.add_mem_openPosOrthant hy hz)]) hx hy hz)
          hF_cont
      refine ⟨fun _ ↦ 0, ψ₁, continuousOn_const,
        (Real.isProjectionOn_zero (Real.openPosOrthant (Fin k))).2.2.1, hψ₁_cont,
        fun x hx y hy z hz ↦ ?_⟩
      rw [modifiedEntropy_eq_boundaryTrace hsymm heq hx hy hz,
        hμ0 (y + z) (Real.add_mem_openPosOrthant hy hz), zero_mul, add_zero,
        hψ₁ x hx (y + z) (Real.add_mem_openPosOrthant hy hz), ← add_assoc,
        hμ0 x hx, hμ0 y hy, hμ0 z hz]; ring
    · have hne : ∃ x ∈ Real.unitOpenBox (Fin k), μ x ≠ 0 :=
        ⟨fun _ ↦ 1 / 2, Real.half_mem_unitOpenBox (Fin k), by
          rw [hi₀ _ (Real.unitOpenBox_subset_openPosOrthant (Fin k)
            (Real.half_mem_unitOpenBox (Fin k)))]; norm_num⟩
      obtain ⟨l₀, hl₀, hrep₀⟩ := Real.exists_log_of_isFEIMOn_proj_sym
        hμ_box (isProjectionOn_unitOpenBox_of_openPosOrthant hproj) hne hfeim
        (fun _ ht ↦ infoProfile_symm hsymm ht)
      have hsum_cont : ContinuousOn
          (fun t : Fin k → ℝ ↦ (1 - t i₀) * l₀ (1 - t) + t i₀ * l₀ t)
          (Real.unitOpenBox (Fin k)) :=
        hh_cont.congr fun t ht ↦ by
          rw [hrep₀ t ht, hi₀ _ (Real.unitOpenBox_subset_openPosOrthant (Fin k)
            (Real.one_sub_mem_unitOpenBox ht)),
            hi₀ _ (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht)]
          simp only [Pi.sub_apply, Pi.one_apply]
      obtain ⟨l, φ, hl_cont, hl_log, hφ_add, hcoord_eq⟩ :=
        proj_log_regularize i₀ hl₀ hsum_cont
      have hμl_eq : ∀ x ∈ Real.openPosOrthant (Fin k),
          μ x * l₀ x = μ x * l x + φ (x i₀) := fun x hx ↦ by
        rw [hi₀ x hx]; exact hcoord_eq x hx
      have hprof_mul' : ∀ ⦃y z : Fin k → ℝ⦄, y ∈ Real.openPosOrthant (Fin k) →
          z ∈ Real.openPosOrthant (Fin k) →
          μ (y + z) * infoProfile f (y / (y + z)) =
            μ y * l y + μ z * l z - μ (y + z) * l (y + z) := fun y z hy hz ↦ by
        rw [proj_infoProfile_mul_eq hproj hl₀ hrep₀ hy hz,
          hμl_eq y hy, hμl_eq z hz, hμl_eq (y + z) (Real.add_mem_openPosOrthant hy hz)]
        simp only [Pi.add_apply]; rw [hφ_add (hy i₀) (hz i₀)]; ring
      have hμ_cont : ContinuousOn μ (Real.openPosOrthant (Fin k)) :=
        (continuous_apply i₀).continuousOn.congr fun x hx ↦ hi₀ x hx
      have hH_cont : ContinuousOn
          (Function.uncurry fun u v ↦ boundaryTrace f u v - μ u * l u - μ v * l v)
          (Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k)) :=
        (hF_cont.sub ((hμ_cont.comp hfst_cont.continuousOn hmap1).mul
          (hl_cont.comp hfst_cont.continuousOn hmap1))).sub
          ((hμ_cont.comp hsnd_cont.continuousOn hmap2).mul
            (hl_cont.comp hsnd_cont.continuousOn hmap2))
      obtain ⟨ψ₁, hψ₁_cont, hψ₁⟩ :=
        Real.exists_continuousOn_eq_add_of_symm_of_swap_add_openPosOrthant
          (H := fun u v ↦ boundaryTrace f u v - μ u * l u - μ v * l v)
          (fun u hu v hv ↦ by simp only [boundaryTrace_symm hsymm hu hv]; ring)
          (fun _ hx _ hy _ hz ↦ boundaryTrace_sub_swap (a := fun u ↦ μ u * l u)
            hsymm heq hprof_mul' hx hy hz) hH_cont
      refine ⟨l, ψ₁, hl_cont, hl_log, hψ₁_cont, fun x hx y hy z hz ↦ ?_⟩
      have h1 := modifiedEntropy_eq_boundaryTrace hsymm heq hx hy hz
      rw [hprof_mul' hy hz] at h1
      have hH := hψ₁ x hx (y + z) (Real.add_mem_openPosOrthant hy hz)
      rw [← add_assoc] at hH; linarith
  · intro hμ1
    obtain ⟨c, hc⟩ := Real.exists_const_of_isFEIMOn_one_sym
      (fun x hx ↦ hμ1 x (Real.unitOpenBox_subset_openPosOrthant (Fin k) hx)) hfeim
      (fun _ ht ↦ infoProfile_symm hsymm ht)
    obtain ⟨ψ₂', hψ₂'_cont, hψ₂'⟩ :=
      Real.exists_continuousOn_eq_add_of_symm_of_swap_add_openPosOrthant
        (H := boundaryTrace f) (fun _ hu _ hv ↦ boundaryTrace_symm hsymm hu hv)
        (fun x hx y hy z hz ↦ by
          have h := boundaryTrace_sub_swap (a := fun _ : Fin k → ℝ ↦ c) hsymm heq
            (fun y z hy hz ↦ by
              rw [hμ1 _ (Real.add_mem_openPosOrthant hy hz),
                hc _ (Real.div_add_mem_unitOpenBox hy hz)]; ring) hx hy hz
          linarith) hF_cont
    refine ⟨fun s ↦ ψ₂' s + c, hψ₂'_cont.add continuousOn_const, fun x hx y hy z hz ↦ ?_⟩
    rw [modifiedEntropy_eq_boundaryTrace hsymm heq hx hy hz,
      hμ1 (y + z) (Real.add_mem_openPosOrthant hy hz),
      hc _ (Real.div_add_mem_unitOpenBox hy hz), one_mul,
      hψ₂' x hx (y + z) (Real.add_mem_openPosOrthant hy hz), ← add_assoc]
  · intro hnproj hn1
    have hext_eq : ∀ {g : (Fin k → ℝ) → ℝ},
        Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) g →
        (∀ x ∈ Real.unitOpenBox (Fin k), μ x = g x) →
        ∀ x ∈ Real.openPosOrthant (Fin k), μ x = g x := fun hg heq_box x hx ↦ by
      rw [Real.extendMultiplicative_eq hμ (fun _ _ ↦ rfl) x hx]
      exact (Real.extendMultiplicative_eq hg (fun y hy ↦ (heq_box y hy).symm) x hx).symm
    have hμ0_box : ¬ (∀ x ∈ Real.unitOpenBox (Fin k), μ x = 0) := fun hz0 ↦ hnproj <|
      (Real.isProjectionOn_congr (hext_eq
        (Real.isMultiplicativeOn_openPosOrthant_iff.mpr fun _ _ _ _ ↦ by simp) hz0)).mpr
        (Real.isProjectionOn_zero (Real.openPosOrthant (Fin k))).2.2.2
    have hnproj_box : ¬ Real.IsProjectionOn (Real.unitOpenBox (Fin k)) μ := fun hproj_box ↦ by
      rcases Real.isProjectionOn_unitOpenBox_iff.mp hproj_box with hz0 | ⟨i₀, hi₀⟩
      · exact hμ0_box hz0
      · exact hnproj <| (Real.isProjectionOn_congr (hext_eq
          (Real.isMultiplicativeOn_openPosOrthant_iff.mpr fun _ _ _ _ ↦ by simp) hi₀)).mpr
          (Real.isProjectionOn_coord (Real.openPosOrthant (Fin k)) i₀).2.2
    have hn1_box : ¬ (∀ x ∈ Real.unitOpenBox (Fin k), μ x = 1) := fun h1_box ↦ hn1 <|
      hext_eq (Real.isMultiplicativeOn_openPosOrthant_iff.mpr fun _ _ _ _ ↦ by simp) h1_box
    obtain ⟨b, hb⟩ := Real.exists_linear_of_isFEIMOn_other_sym
      hμ_box hμ0_box hnproj_box hn1_box hfeim (fun _ ht ↦ infoProfile_symm hsymm ht)
    have hmul := Real.isMultiplicativeOn_openPosOrthant_iff.mp hμ
    have hprof_mul : ∀ ⦃y z : Fin k → ℝ⦄, y ∈ Real.openPosOrthant (Fin k) →
        z ∈ Real.openPosOrthant (Fin k) →
        μ (y + z) * infoProfile f (y / (y + z)) = b * μ y + b * μ z - b * μ (y + z) := by
      intro y z hy hz
      have hyz := Real.add_mem_openPosOrthant hy hz
      have ht := Real.div_add_mem_unitOpenBox hy hz
      have h1t_eq : 1 - y / (y + z) = z / (y + z) := Real.one_sub_div_add_eq hy hz
      have hprod_y : (y + z) * (y / (y + z)) = y := by
        ext i; simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]
        exact mul_div_cancel₀ _ (hyz i).ne'
      have hprod_z : (y + z) * (z / (y + z)) = z := by
        ext i; simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]
        exact mul_div_cancel₀ _ (hyz i).ne'
      have hμy : μ (y + z) * μ (y / (y + z)) = μ y := by
        rw [← hmul hyz (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht), hprod_y]
      have hμz : μ (y + z) * μ (z / (y + z)) = μ z := by
        rw [← hmul hyz (Real.unitOpenBox_subset_openPosOrthant (Fin k)
          (h1t_eq ▸ Real.one_sub_mem_unitOpenBox ht)), hprod_z]
      rw [hb _ ht, h1t_eq]
      calc μ (y + z) * (b * μ (z / (y + z)) + b * μ (y / (y + z)) - b)
          = b * (μ (y + z) * μ (z / (y + z))) + b * (μ (y + z) * μ (y / (y + z))) -
              b * μ (y + z) := by ring
        _ = b * μ y + b * μ z - b * μ (y + z) := by rw [hμz, hμy]; ring
    have hH_cont : ContinuousOn
        (Function.uncurry fun u v ↦ boundaryTrace f u v - b * μ u - b * μ v)
        (Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k)) := by
      by_cases hb0 : b = 0
      · subst hb0; exact hF_cont.congr fun p _ ↦ by simp [Function.uncurry]
      · have hs_cont : ContinuousOn (fun t : Fin k → ℝ ↦ μ (1 - t) + μ t)
            (Real.unitOpenBox (Fin k)) :=
          ((hh_cont.add continuousOn_const).div_const b).congr fun t ht ↦ by
            simp only [Pi.add_apply]; rw [hb t ht]; field_simp [hb0]; ring
        have hμ_cont := continuousOn_of_isMultiplicativeOn_not_proj_sum_continuousOn
          hμ hnproj hs_cont
        exact (hF_cont.sub (continuousOn_const.mul (hμ_cont.comp hfst_cont.continuousOn hmap1))).sub
          (continuousOn_const.mul (hμ_cont.comp hsnd_cont.continuousOn hmap2))
    obtain ⟨ψ₃, hψ₃_cont, hψ₃⟩ :=
      Real.exists_continuousOn_eq_add_of_symm_of_swap_add_openPosOrthant
        (H := fun u v ↦ boundaryTrace f u v - b * μ u - b * μ v)
        (fun u hu v hv ↦ by simp only [boundaryTrace_symm hsymm hu hv]; ring)
        (fun _ hx _ hy _ hz ↦ boundaryTrace_sub_swap (a := fun u ↦ b * μ u)
          hsymm heq hprof_mul hx hy hz) hH_cont
    refine ⟨ψ₃, b, hψ₃_cont, fun x hx y hy z hz ↦ ?_⟩
    have h1 := modifiedEntropy_eq_boundaryTrace hsymm heq hx hy hz
    rw [hprof_mul hy hz] at h1
    have hH := hψ₃ x hx (y + z) (Real.add_mem_openPosOrthant hy hz)
    rw [← add_assoc] at hH; linarith

/-- **Continuous solution of Gselmann's modified entropy equation** (`arXiv:1307.0655v1`,
Theorem 3.1, `main.tex:624-740`): if `(μ, f)` solves
`IsModifiedEntropyEqOn (Real.openPosOrthant (Fin k)) μ f` with `μ` multiplicative on
`Real.openPosOrthant (Fin k)`, `f` symmetric on `Real.posOrthant (Fin k)`, and `f` continuous on
`Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k)`,
then `f` falls into the three continuous representation branches. -/
theorem modified_entropy_continuous_solution {k : ℕ}
    {μ : (Fin k → ℝ) → ℝ} (hμ : Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) μ)
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hsymm : IsSymmetric3 (Real.posOrthant (Fin k)) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant (Fin k)) μ f)
    (hcont : ContinuousOn (fun p : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k) ×ˢ
        Real.openPosOrthant (Fin k))) :
    (Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ →
      ∃ (l ψ₁ : (Fin k → ℝ) → ℝ),
        ContinuousOn l (Real.openPosOrthant (Fin k)) ∧
        Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l ∧
        ContinuousOn ψ₁ (Real.openPosOrthant (Fin k)) ∧
        ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = μ x * l x + μ y * l y + μ z * l z + ψ₁ (x + y + z)) ∧
    ((∀ x ∈ Real.openPosOrthant (Fin k), μ x = 1) →
      ∃ ψ₂ : (Fin k → ℝ) → ℝ,
        ContinuousOn ψ₂ (Real.openPosOrthant (Fin k)) ∧
        ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = ψ₂ (x + y + z)) ∧
    (¬ Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ →
      ¬ (∀ x ∈ Real.openPosOrthant (Fin k), μ x = 1) →
      ∃ (ψ₃ : (Fin k → ℝ) → ℝ) (b : ℝ),
        ContinuousOn ψ₃ (Real.openPosOrthant (Fin k)) ∧
        ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = b * (μ x + μ y + μ z) + ψ₃ (x + y + z)) := by
  have hgen := modified_entropy_general_solution hμ hsymm heq
  have hs3 : ∀ {s : Fin k → ℝ},
      s ∈ Real.openPosOrthant (Fin k) → s / 3 ∈ Real.openPosOrthant (Fin k) := fun hs i ↦
    div_pos (hs i) three_pos
  have hdiag_sum : ∀ s : Fin k → ℝ, s / 3 + s / 3 + s / 3 = s := fun s ↦ by
    ext i; simp only [Pi.add_apply, Pi.div_apply, Pi.ofNat_apply]; ring
  have hdiv3_cont : Continuous (fun s : Fin k → ℝ ↦ s / 3) :=
    continuous_pi fun i ↦ (continuous_apply i).div_const 3
  have hdiag_cont :
      ContinuousOn (fun s : Fin k → ℝ ↦ f (s / 3) (s / 3) (s / 3))
        (Real.openPosOrthant (Fin k)) :=
    hcont.comp (hdiv3_cont.prodMk (hdiv3_cont.prodMk hdiv3_cont)).continuousOn
      fun _ hs ↦ ⟨hs3 hs, hs3 hs, hs3 hs⟩
  let γ : (Fin k → ℝ) → (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) := fun t ↦ (t, 1 - t, 1)
  have hγ_cont : Continuous γ :=
    continuous_id.prodMk
      ((continuous_pi fun i ↦ continuous_const.sub (continuous_apply i)).prodMk continuous_const)
  have htri_cont : ContinuousOn (fun t : Fin k → ℝ ↦ f t (1 - t) 1) (Real.unitOpenBox (Fin k)) :=
    hcont.comp hγ_cont.continuousOn fun _ ht ↦
      ⟨Real.unitOpenBox_subset_openPosOrthant (Fin k) ht,
        Real.unitOpenBox_subset_openPosOrthant (Fin k) (Real.one_sub_mem_unitOpenBox ht),
        Real.one_mem_openPosOrthant (Fin k)⟩
  have htri_sum : ∀ t : Fin k → ℝ, t + (1 - t) + 1 = 2 := fun t ↦ by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.ofNat_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hproj
    rcases Real.isProjectionOn_openPosOrthant_iff.mp hproj with hμ0 | ⟨i₀, hi₀⟩
    · obtain ⟨_, ψ₁, _, hrep₁⟩ := hgen.1 hproj
      refine ⟨fun _ ↦ 0, ψ₁, continuousOn_const,
        (Real.isProjectionOn_zero (Real.openPosOrthant (Fin k))).2.2.1, ?_, ?_⟩
      · refine hdiag_cont.congr fun s hs ↦ ?_
        dsimp only
        rw [hrep₁ (s / 3) (hs3 hs) (s / 3) (hs3 hs) (s / 3) (hs3 hs), hμ0 _ (hs3 hs),
          hdiag_sum s]; ring
      · intro x hx y hy z hz
        rw [hrep₁ x hx y hy z hz, hμ0 x hx, hμ0 y hy, hμ0 z hz]; ring
    · obtain ⟨l₀, ψ₀, hl₀, hrep₀⟩ := hgen.1 hproj
      have hl₀_1 : l₀ 1 = 0 := by
        have h := (Real.isLogarithmicOn_openPosOrthant_iff.mp hl₀)
          (Real.one_mem_openPosOrthant (Fin k)) (Real.one_mem_openPosOrthant (Fin k))
        rw [one_mul] at h; linarith
      have hsum_cont : ContinuousOn
          (fun t : Fin k → ℝ ↦ (1 - t i₀) * l₀ (1 - t) + t i₀ * l₀ t)
          (Real.unitOpenBox (Fin k)) :=
        (htri_cont.sub (continuousOn_const (c := ψ₀ 2))).congr fun t ht ↦ by
          dsimp only [Pi.sub_apply]
          rw [hrep₀ t (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht)
            (1 - t) (Real.unitOpenBox_subset_openPosOrthant (Fin k)
              (Real.one_sub_mem_unitOpenBox ht))
            1 (Real.one_mem_openPosOrthant (Fin k)),
            hi₀ _ (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht),
            hi₀ _ (Real.unitOpenBox_subset_openPosOrthant (Fin k)
              (Real.one_sub_mem_unitOpenBox ht)),
            hl₀_1, mul_zero, add_zero, htri_sum t]
          simp only [Pi.sub_apply, Pi.one_apply]; ring
      obtain ⟨l, φ, hl_cont, hl_log, hφ_add, hcoord_eq⟩ :=
        proj_log_regularize i₀ hl₀ hsum_cont
      let ψ₁ : (Fin k → ℝ) → ℝ := fun s ↦ ψ₀ s + φ (s i₀)
      have hrep_new : ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = μ x * l x + μ y * l y + μ z * l z + ψ₁ (x + y + z) := by
        intro x hx y hy z hz
        rw [hrep₀ x hx y hy z hz, hi₀ x hx, hi₀ y hy, hi₀ z hz,
          hcoord_eq x hx, hcoord_eq y hy, hcoord_eq z hz]
        dsimp only [ψ₁]
        simp only [Pi.add_apply]
        rw [hφ_add (add_pos (hx i₀) (hy i₀)) (hz i₀), hφ_add (hx i₀) (hy i₀)]
        ring
      have hψ₁_cont : ContinuousOn ψ₁ (Real.openPosOrthant (Fin k)) :=
        (hdiag_cont.sub ((continuousOn_const (c := (3 : ℝ))).mul
          (((continuous_apply i₀).continuousOn.div_const 3).mul
            (hl_cont.comp hdiv3_cont.continuousOn fun _ hs ↦ hs3 hs)))).congr fun s hs ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Function.comp_apply]
          rw [hrep_new (s / 3) (hs3 hs) (s / 3) (hs3 hs) (s / 3) (hs3 hs), hdiag_sum s,
            hi₀ _ (hs3 hs)]
          simp only [Pi.div_apply, Pi.ofNat_apply]; ring
      exact ⟨l, ψ₁, hl_cont, hl_log, hψ₁_cont, hrep_new⟩
  · intro hμ1
    obtain ⟨ψ₂, hψ₂⟩ := hgen.2.1 hμ1
    refine ⟨ψ₂, hdiag_cont.congr fun s hs ↦ ?_, hψ₂⟩
    dsimp only
    rw [hψ₂ (s / 3) (hs3 hs) (s / 3) (hs3 hs) (s / 3) (hs3 hs), hdiag_sum s]
  · intro hnproj hn1
    obtain ⟨ψ₃, b, hψ₃⟩ := hgen.2.2 hnproj hn1
    by_cases hb0 : b = 0
    · refine ⟨ψ₃, b, hdiag_cont.congr fun s hs ↦ ?_, hψ₃⟩
      dsimp only
      rw [hψ₃ (s / 3) (hs3 hs) (s / 3) (hs3 hs) (s / 3) (hs3 hs), hdiag_sum s, hb0, zero_mul,
        zero_add]
    · have hs_cont : ContinuousOn (fun t : Fin k → ℝ ↦ μ (1 - t) + μ t)
          (Real.unitOpenBox (Fin k)) :=
        (((htri_cont.sub (continuousOn_const (c := ψ₃ 2))).div_const b).sub
          (continuousOn_const (c := μ 1))).congr fun t ht ↦ by
            dsimp only [Pi.sub_apply, Pi.div_apply]
            rw [hψ₃ t (Real.unitOpenBox_subset_openPosOrthant (Fin k) ht)
              (1 - t) (Real.unitOpenBox_subset_openPosOrthant (Fin k)
                (Real.one_sub_mem_unitOpenBox ht))
              1 (Real.one_mem_openPosOrthant (Fin k)), htri_sum t]
            field_simp [hb0]; ring
      have hμ_cont :=
        continuousOn_of_isMultiplicativeOn_not_proj_sum_continuousOn hμ hnproj hs_cont
      have hψ₃_cont : ContinuousOn ψ₃ (Real.openPosOrthant (Fin k)) :=
        (hdiag_cont.sub ((continuousOn_const (c := 3 * b)).mul
          (hμ_cont.comp hdiv3_cont.continuousOn fun _ hs ↦ hs3 hs))).congr fun s hs ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
          rw [hψ₃ (s / 3) (hs3 hs) (s / 3) (hs3 hs) (s / 3) (hs3 hs), hdiag_sum s]; ring
      exact ⟨ψ₃, b, hψ₃_cont, hψ₃⟩

/-- **Aczél–Gselmann–Maksa–Sander generalized entropy equation** (`arXiv:1307.0655v1`,
Theorem 3.3, `[AGMS08]`, `main.tex:765-822`): if `f : ℝ → ℝ → ℝ → ℝ` is symmetric on `[0, ∞)`
and satisfies `f x y z = f x (y + z) 0 + (y + z) * f 0 (y / (y + z)) (z / (y + z))` for all
`x, y, z > 0`, then `f x y z = φ x + φ y + φ z + ψ (x + y + z)` on `(0, ∞)³` for a derivation
`φ (x * y) = x * φ y + y * φ x` on `(0, ∞)` and a function `ψ : ℝ → ℝ`. -/
theorem agms_entropy_equation_solution {f : ℝ → ℝ → ℝ → ℝ}
    (hsymm : IsSymmetric3 (Set.Ici (0 : ℝ)) f)
    (heq : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      f x y z = f x (y + z) 0 + (y + z) * f 0 (y / (y + z)) (z / (y + z))) :
    ∃ φ ψ : ℝ → ℝ,
      (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → φ (x * y) = x * φ y + y * φ x) ∧
      (∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        f x y z = φ x + φ y + φ z + ψ (x + y + z)) := by
  obtain ⟨l1, ψ1, hl1, hrep1⟩ := exists_proj_rep_of_isModifiedEntropyEqOn
    (f := fun u v w : Fin 1 → ℝ ↦ f (u 0) (v 0) (w 0)) (μ := fun u : Fin 1 → ℝ ↦ u 0)
    (Real.isProjectionOn_coord (Real.openPosOrthant (Fin 1)) 0).2.1
    (fun _ _ _ hu hv hw ↦ hsymm (hu 0) (hv 0) (hw 0))
    (fun _ _ _ hu hv hw ↦ heq (hu 0) (hv 0) (hw 0))
    (Real.isProjectionOn_coord (Real.openPosOrthant (Fin 1)) 0).2.2
  have hlog1 := Real.isLogarithmicOn_openPosOrthant_iff.mp hl1
  refine ⟨fun x ↦ x * l1 (fun _ ↦ x), fun s ↦ ψ1 (fun _ ↦ s), fun x y hx hy ↦ ?_,
    fun x y z hx hy hz ↦ ?_⟩
  · dsimp only; rw [show (fun _ : Fin 1 ↦ x * y) = (fun _ ↦ x) * (fun _ ↦ y) from rfl,
      hlog1 (fun _ ↦ hx) (fun _ ↦ hy)]; ring
  · exact hrep1 (fun _ ↦ x) (fun _ ↦ hx) (fun _ ↦ y) (fun _ ↦ hy) (fun _ ↦ z) (fun _ ↦ hz)

/-- **Aczél's characterization of Shannon entropy** (`arXiv:1307.0655v1`, Theorem 3.4, `[Acz77]`,
`main.tex:825-923`): assuming `f` is symmetric on `[0, ∞)`, positively homogeneous of degree `1` on
`aczelDomain`, and `x ↦ f (1 - x) x 0` satisfies any one of the four weak regularity conditions on
`(0, 1)`, `f` satisfies the classical entropy equation on `kaminskiMikusinskiDomain` if and only if
`f x y z = c * shannonEntropy3 x y z` on `aczelDomain` for some constant `c : ℝ`. -/
theorem aczel_entropy_equation_iff {f : ℝ → ℝ → ℝ → ℝ}
    (hsymm : IsSymmetric3 (Set.Ici (0 : ℝ)) f)
    (hhom : IsPosHomog3On aczelDomain f)
    (hreg :
      (∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt (fun x ↦ f (1 - x) x 0) x₀) ∨
      (∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
        BddAbove ((fun x ↦ |f (1 - x) x 0|) '' Set.Ioo a b)) ∨
      (∀ ⦃a b : ℝ⦄, 0 < a → a < b → b < 1 →
        IntervalIntegrable (fun x ↦ f (1 - x) x 0) MeasureTheory.volume a b) ∨
      MeasureTheory.AEStronglyMeasurable (fun x ↦ f (1 - x) x 0)
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IsClassicalEntropyEqOn kaminskiMikusinskiDomain f ↔
      ∃ c : ℝ, ∀ ⦃x y z : ℝ⦄, (x, y, z) ∈ aczelDomain → f x y z = c * shannonEntropy3 x y z := by
  constructor
  · intro hent
    have haxis_x : ∀ u : ℝ, 0 < u → f u 0 0 = 0 := fun u hu ↦ by
      have he := hent (⟨by linarith, by linarith, le_rfl, by dsimp; positivity⟩ :
        (u / 2, u / 2, (0 : ℝ)) ∈ kaminskiMikusinskiDomain)
      rw [add_halves u] at he; linarith
    have haxis_y : ∀ u : ℝ, 0 < u → f 0 u 0 = 0 := fun u hu ↦
      (hsymm.swap_xy le_rfl hu.le le_rfl).trans (haxis_x u hu)
    have haxis_z : ∀ u : ℝ, 0 < u → f 0 0 u = 0 := fun u hu ↦
      (hsymm.swap_xz le_rfl le_rfl hu.le).trans (haxis_x u hu)
    have hmod_1d : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        f x y z = f x (y + z) 0 + (y + z) * f 0 (y / (y + z)) (z / (y + z)) :=
      fun x y z hx hy hz ↦ by
        have hyz : 0 < y + z := add_pos hy hz
        have hhom_yz := hhom hyz ⟨le_rfl, (div_pos hy hyz).le, (div_pos hz hyz).le, by positivity⟩
        rw [mul_zero, mul_div_cancel₀ y hyz.ne', mul_div_cancel₀ z hyz.ne'] at hhom_yz
        rw [hsymm.cycle_xyz hx.le hy.le hz.le, hent ⟨hy.le, hz.le, hx.le, by positivity⟩,
          hsymm.swap_xy hyz.le hx.le le_rfl, hsymm.cycle_xzy hy.le hz.le le_rfl, hhom_yz]
    let h₀ : ℝ → ℝ := fun x ↦ f (1 - x) x 0
    let f1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun u v w ↦ f (u 0) (v 0) (w 0)
    have hsymm1 : IsSymmetric3 (Real.posOrthant (Fin 1)) f1 := fun _ _ _ hu hv hw ↦
      hsymm (hu 0) (hv 0) (hw 0)
    have heq1 : IsModifiedEntropyEqOn (Real.openPosOrthant (Fin 1))
        (fun u : Fin 1 → ℝ ↦ u 0) f1 := fun _ _ _ hu hv hw ↦ hmod_1d (hu 0) (hv 0) (hw 0)
    have hfeim1 := infoProfile_isFEIMOn hsymm1 heq1
    have hprof_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, infoProfile f1 (fun _ ↦ t) = h₀ t := fun t ht ↦ by
      dsimp only [infoProfile, f1, h₀, Pi.sub_apply, Pi.one_apply]
      exact hsymm.cycle_xyz le_rfl (sub_pos.mpr ht.2).le ht.1.le
    have hh₀_symm : Real.IsSymmInfoFun1D h₀ := by
      refine ⟨fun x hx ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
      · dsimp only [h₀]; rw [sub_sub_cancel]
        exact hsymm.swap_xy (sub_pos.mpr hx.2).le hx.1.le le_rfl
      · have hfe := (Real.isFEIMOn_unitOpenBox_iff.mp hfeim1)
          (fun _ ↦ ⟨hx, by linarith⟩) (fun _ ↦ ⟨hy, by linarith⟩)
          (fun _ ↦ ⟨add_pos hx hy, hxy⟩)
        have hd1 : (fun _ : Fin 1 ↦ y) / (1 - fun _ : Fin 1 ↦ x) = fun _ ↦ y / (1 - x) := rfl
        have hd2 : (fun _ : Fin 1 ↦ x) / (1 - fun _ : Fin 1 ↦ y) = fun _ ↦ x / (1 - y) := rfl
        simp only [Pi.sub_apply, Pi.one_apply] at hfe
        rw [hd1, hd2, hprof_eq x ⟨hx, by linarith⟩,
          hprof_eq _ ⟨div_pos hy (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
          hprof_eq y ⟨hy, by linarith⟩, hprof_eq _
            ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩] at hfe
        exact hfe
    obtain ⟨l1, hl1, hrep1⟩ := Real.exists_log_of_isFEIMOn_proj_sym
      (Real.isProjectionOn_coord (Real.unitOpenBox (Fin 1)) 0).2.1
      (Real.isProjectionOn_coord (Real.unitOpenBox (Fin 1)) 0).2.2
      ⟨fun _ ↦ 1 / 2, Real.half_mem_unitOpenBox (Fin 1), by norm_num⟩
      hfeim1 (fun _ ht ↦ infoProfile_symm hsymm1 ht)
    let l : ℝ → ℝ := fun t ↦ l1 (fun _ ↦ t)
    have hl : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a * b) = l a + l b := fun _ _ ha hb ↦
      (Real.isLogarithmicOn_openPosOrthant_iff.mp hl1) (fun _ ↦ ha) (fun _ ↦ hb)
    have hrep : ∀ x ∈ Set.Ioo (0 : ℝ) 1, h₀ x = x * l x + (1 - x) * l (1 - x) := fun x hx ↦ by
      have h := hrep1 (fun _ ↦ x) (fun _ ↦ hx)
      rw [hprof_eq x hx] at h; change h₀ x = (1 - x) * l (1 - x) + x * l x at h; linarith
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, h₀ x = c * Real.shannonInfo1D x := by
      rcases hreg with h1 | h2 | h3 | h4
      · exact Real.eq_mul_shannonInfo1D_of_continuousAt hh₀_symm hl hrep h1
      · exact Real.eq_mul_shannonInfo1D_of_bddOn_Ioo hh₀_symm hl hrep h2
      · exact Real.eq_mul_shannonInfo1D_of_intervalIntegrable hh₀_symm h3
      · exact Real.eq_mul_shannonInfo1D_of_aestronglyMeasurable hh₀_symm hl hrep h4
    have htail : ∀ ⦃y z : ℝ⦄, 0 < y → 0 < z →
        (y + z) * f 0 (y / (y + z)) (z / (y + z)) =
          c * (y * Real.log y + z * Real.log z - (y + z) * Real.log (y + z)) := fun y z hy hz ↦ by
      have hyz : 0 < y + z := add_pos hy hz
      have h1t : 1 - y / (y + z) = z / (y + z) := by field_simp [hyz.ne']; ring
      have hsym_f0 : f 0 (y / (y + z)) (z / (y + z)) = h₀ (y / (y + z)) := by
        dsimp only [h₀]; rw [h1t]
        exact (hsymm.cycle_xyz le_rfl (div_pos hy hyz).le (div_pos hz hyz).le).trans
          (hsymm.swap_xy (div_pos hy hyz).le (div_pos hz hyz).le le_rfl)
      rw [hsym_f0, hc _ ⟨div_pos hy hyz, (div_lt_one hyz).mpr (by linarith)⟩,
        Real.shannonInfo1D_apply, h1t, Real.log_div hy.ne' hyz.ne',
        Real.log_div hz.ne' hyz.ne']
      field_simp [hyz.ne']; ring
    obtain ⟨ψ1, hψ1⟩ := Real.exists_eq_add_of_symm_of_swap_add_openPosOrthant (ι := Fin 1)
      (H := fun u v ↦ f (u 0) (v 0) 0 - c * (u 0 * Real.log (u 0) + v 0 * Real.log (v 0)))
      (fun u hu v hv ↦ by simp only [hsymm.swap_xy (hu 0).le (hv 0).le le_rfl]; ring)
      (fun x hx y hy z hz ↦ by
        have h1 := hmod_1d (hx 0) (hy 0) (hz 0); have h2 := hmod_1d (hy 0) (hx 0) (hz 0)
        rw [htail (hy 0) (hz 0)] at h1; rw [htail (hx 0) (hz 0)] at h2
        have hfxy := hsymm.swap_xy (hx 0).le (hy 0).le (hz 0).le
        simp only [Pi.add_apply] at h1 h2 ⊢; linarith)
    let ψ : ℝ → ℝ := fun s ↦ ψ1 (fun _ ↦ s)
    have hint_form : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        f x y z = c * (x * Real.log x + y * Real.log y + z * Real.log z) + ψ (x + y + z) :=
      fun x y z hx hy hz ↦ by
        have h1 := hmod_1d hx hy hz; rw [htail hy hz] at h1
        have hH := hψ1 (fun _ ↦ x) (fun _ ↦ hx) (fun _ ↦ y + z) (fun _ ↦ add_pos hy hz)
        have hsum : (fun _ : Fin 1 ↦ x) + (fun _ ↦ y + z) = fun _ ↦ x + y + z := by
          ext _; simp only [Pi.add_apply]; ring
        rw [hsum] at hH; dsimp only [ψ]; linarith
    have hψ_hom : ∀ lam : ℝ, 0 < lam →
        ψ lam = -c * lam * Real.log lam + lam * ψ 1 := fun lam hlam ↦ by
      have hhom3 := hhom hlam (⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ :
        ((1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 3 : ℝ)) ∈ aczelDomain)
      have hf1 := hint_form (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 3)
        (by norm_num : (0 : ℝ) < 1 / 3)
      have hflam := hint_form (div_pos hlam three_pos) (div_pos hlam three_pos)
        (div_pos hlam three_pos)
      rw [show (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 by norm_num] at hf1
      rw [show lam / 3 + lam / 3 + lam / 3 = lam by ring] at hflam
      rw [show lam * (1 / 3 : ℝ) = lam / 3 by ring, hflam, hf1,
        Real.log_div hlam.ne' three_pos.ne', Real.log_div one_ne_zero three_pos.ne',
        Real.log_one] at hhom3
      linarith
    let r : ℝ → ℝ → ℝ := fun u v ↦ f u v 0 - c * shannonEntropy3 u v 0
    have hr_eq : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        r (x + y) z + r x y = (x + y + z) * ψ 1 := fun x y z hx hy hz ↦ by
      have he := hent ⟨hx.le, hy.le, hz.le, by positivity⟩
      have hf := hint_form hx hy hz
      rw [hψ_hom (x + y + z) (by linarith)] at hf
      have hsh := shannonEntropy3_classicalEntropyEq x y z
      simp only [r, shannonEntropy3_apply, zero_mul, add_zero] at hsh ⊢
      linear_combination -he + hf - c * hsh
    have hr_hom : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → r (2 * u) (2 * v) = 2 * r u v := fun u v hu hv ↦ by
      have hh := hhom two_pos (⟨hu.le, hv.le, le_rfl, by linarith⟩ : (u, v, (0 : ℝ)) ∈ aczelDomain)
      have hsh := shannonEntropy3_posHomog two_pos hu.le hv.le le_rfl
      rw [mul_zero] at hh hsh; simp only [r]; linear_combination hh - c * hsh
    have he112 := hr_eq zero_lt_one zero_lt_one two_pos
    have he111 := hr_eq zero_lt_one zero_lt_one zero_lt_one
    have he211 := hr_eq two_pos zero_lt_one zero_lt_one
    have he312 := hr_eq (by norm_num : (0 : ℝ) < 3) zero_lt_one two_pos
    have h22 : r 2 2 = 2 * r 1 1 := by convert hr_hom zero_lt_one zero_lt_one using 2 <;> norm_num
    have h42 : r 4 2 = 2 * r 2 1 := by convert hr_hom two_pos zero_lt_one using 2 <;> norm_num
    norm_num at he112 he111 he211 he312
    have hψ1_zero : ψ 1 = 0 := by linarith
    have hr11_zero : r 1 1 = 0 := by linarith
    have hr_zero : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → r u v = 0 := fun u v hu hv ↦ by
      have he := hr_eq hu hv (add_pos hu hv); rw [hψ1_zero, mul_zero] at he
      have hh := hhom (add_pos hu hv) (⟨zero_le_one, zero_le_one, le_rfl, by norm_num⟩ :
        ((1 : ℝ), (1 : ℝ), (0 : ℝ)) ∈ aczelDomain)
      have hsh := shannonEntropy3_posHomog (add_pos hu hv) zero_le_one zero_le_one le_rfl
      rw [mul_one, mul_zero] at hh hsh
      have hdiag : r (u + v) (u + v) = (u + v) * r 1 1 := by
        simp only [r]; linear_combination hh - c * hsh
      rw [hr11_zero, mul_zero] at hdiag; linarith
    refine ⟨c, fun x y z hdom ↦ ?_⟩
    rw [mem_aczelDomain_iff] at hdom; obtain ⟨hx, hy, hz, hsum⟩ := hdom
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · rcases eq_or_lt_of_le hz with rfl | hz_pos
        · simp at hsum
        · rw [haxis_z z hz_pos]; simp [shannonEntropy3_apply]
      · rcases eq_or_lt_of_le hz with rfl | hz_pos
        · rw [haxis_y y hy_pos]; simp [shannonEntropy3_apply]
        · have hr := hr_zero hy_pos hz_pos; dsimp only [r] at hr
          rw [hsymm.cycle_xyz le_rfl hy_pos.le hz_pos.le,
            shannonEntropy3_swap_xy 0 y z, shannonEntropy3_swap_yz y 0 z]; linarith
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · rcases eq_or_lt_of_le hz with rfl | hz_pos
        · rw [haxis_x x hx_pos]; simp [shannonEntropy3_apply]
        · have hr := hr_zero hx_pos hz_pos; dsimp only [r] at hr
          rw [hsymm.swap_yz hx_pos.le le_rfl hz_pos.le, shannonEntropy3_swap_yz x 0 z]; linarith
      · rcases eq_or_lt_of_le hz with rfl | hz_pos
        · have hr := hr_zero hx_pos hy_pos; dsimp only [r] at hr; linarith
        · rw [hint_form hx_pos hy_pos hz_pos, hψ_hom (x + y + z) (by linarith),
            hψ1_zero, mul_zero, add_zero]; simp only [shannonEntropy3_apply]; ring
  · rintro ⟨c, hc⟩ x y z hmem
    rw [mem_kaminskiMikusinskiDomain_iff] at hmem; obtain ⟨hx, hy, hz, hprod⟩ := hmem
    have hxyz_dom : (x, y, z) ∈ aczelDomain := ⟨hx, hy, hz, by
      by_contra hle; push Not at hle
      have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      have hz0 : z = 0 := by linarith
      simp [hx0, hy0, hz0] at hprod⟩
    have hxy0_dom : (x, y, (0 : ℝ)) ∈ aczelDomain := ⟨hx, hy, le_rfl, by
      by_contra hle; push Not at hle
      have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      simp [hx0, hy0] at hprod⟩
    rw [hc hxyz_dom, hc ⟨add_nonneg hx hy, hz, le_rfl, by linarith [hxyz_dom.2.2.2]⟩,
      hc hxy0_dom, ← mul_add, shannonEntropy3_classicalEntropyEq]

/-- **Kamiński–Mikusiński characterization of Shannon entropy** (`arXiv:1307.0655v1`,
Corollary 3.5, `[KM74]`, `main.tex:925-945`): if `f` is continuous, symmetric, and positively
homogeneous of degree `1` on `kaminskiMikusinskiDomain`, and satisfies the classical entropy
equation on the interior `kaminskiMikusinskiInterior`, then
`f x y z = c * shannonEntropy3 x y z` on `kaminskiMikusinskiDomain` for some constant
`c : ℝ`. -/
theorem kaminski_mikusinski_entropy_corollary {f : ℝ → ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) kaminskiMikusinskiDomain)
    (hsymm : ∀ ⦃x y z : ℝ⦄, (x, y, z) ∈ kaminskiMikusinskiDomain →
      f x y z = f y x z ∧ f x y z = f x z y)
    (hhom : IsPosHomog3On kaminskiMikusinskiDomain f)
    (hent_int : IsClassicalEntropyEqOn kaminskiMikusinskiInterior f) :
    ∃ c : ℝ, ∀ ⦃x y z : ℝ⦄, (x, y, z) ∈ kaminskiMikusinskiDomain →
      f x y z = c * shannonEntropy3 x y z := by
  classical
  let ftilde : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ if x * y + y * z + z * x = 0 then 0 else f x y z
  have hagree : ∀ ⦃x y z : ℝ⦄, (x, y, z) ∈ kaminskiMikusinskiDomain → ftilde x y z = f x y z :=
    fun _ _ _ hmem ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hmem.2.2.2.ne'
  have hsymm_tilde : IsSymmetric3 (Set.Ici (0 : ℝ)) ftilde := fun x y z hx hy hz ↦ by
    have hxy_eq : x * y + y * z + z * x = y * x + x * z + z * y := by ring
    have hyz_eq : x * y + y * z + z * x = x * z + z * y + y * x := by ring
    dsimp only [ftilde]
    by_cases h0 : x * y + y * z + z * x = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hxy_eq ▸ h0) h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hyz_eq ▸ h0) h]
      exact ⟨rfl, rfl⟩
    · have hnn : 0 ≤ x * y + y * z + z * x :=
        add_nonneg (add_nonneg (mul_nonneg hx hy) (mul_nonneg hy hz)) (mul_nonneg hz hx)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
        ite_eq_right_iff.mpr fun h ↦ absurd h (hxy_eq ▸ h0),
        ite_eq_right_iff.mpr fun h ↦ absurd h (hyz_eq ▸ h0)]
      exact hsymm ⟨hx, hy, hz, lt_of_le_of_ne hnn (Ne.symm h0)⟩
  have hhom_tilde : IsPosHomog3On aczelDomain ftilde := fun lam x y z hlam hdom ↦ by
    have hscale : (lam * x) * (lam * y) + (lam * y) * (lam * z) + (lam * z) * (lam * x) =
        lam ^ 2 * (x * y + y * z + z * x) := by ring
    dsimp only [ftilde]
    by_cases h0 : x * y + y * z + z * x = 0
    · have h0' : (lam * x) * (lam * y) + (lam * y) * (lam * z) + (lam * z) * (lam * x) = 0 := by
        rw [hscale, h0, mul_zero]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h0' h,
        ite_eq_left_iff.mpr fun h ↦ absurd h0 h, mul_zero]
    · have h0' : (lam * x) * (lam * y) + (lam * y) * (lam * z) + (lam * z) * (lam * x) ≠ 0 := by
        rw [hscale]; exact mul_ne_zero (pow_ne_zero 2 hlam.ne') h0
      have hnn : 0 ≤ x * y + y * z + z * x := add_nonneg
        (add_nonneg (mul_nonneg hdom.1 hdom.2.1) (mul_nonneg hdom.2.1 hdom.2.2.1))
        (mul_nonneg hdom.2.2.1 hdom.1)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0', ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      exact hhom hlam ⟨hdom.1, hdom.2.1, hdom.2.2.1, lt_of_le_of_ne hnn (Ne.symm h0)⟩
  have hent_tilde : IsClassicalEntropyEqOn kaminskiMikusinskiDomain ftilde := by
    intro x y z hmem
    rw [mem_kaminskiMikusinskiDomain_iff] at hmem; obtain ⟨hx, hy, hz, hprod⟩ := hmem
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · simp at hprod
      · rcases eq_or_lt_of_le hz with rfl | hz_pos
        · simp at hprod
        · have h1 : ((0 : ℝ), y, z) ∈ kaminskiMikusinskiDomain :=
            ⟨le_rfl, hy_pos.le, hz_pos.le, by dsimp; positivity⟩
          have h2 : (y, z, (0 : ℝ)) ∈ kaminskiMikusinskiDomain :=
            ⟨hy_pos.le, hz_pos.le, le_rfl, by dsimp; positivity⟩
          have h0 : ftilde 0 y 0 = 0 := by dsimp only [ftilde]; simp
          rw [hagree h1, zero_add, hagree h2, h0, add_zero]
          exact ((hsymm h1).1).trans ((hsymm ⟨hy_pos.le, le_rfl, hz_pos.le,
            by dsimp; positivity⟩).2)
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · rcases eq_or_lt_of_le hz with rfl | hz_pos
        · simp at hprod
        · have h1 : (x, (0 : ℝ), z) ∈ kaminskiMikusinskiDomain :=
            ⟨hx_pos.le, le_rfl, hz_pos.le, by dsimp; positivity⟩
          have h2 : (x, z, (0 : ℝ)) ∈ kaminskiMikusinskiDomain :=
            ⟨hx_pos.le, hz_pos.le, le_rfl, by dsimp; positivity⟩
          have h0 : ftilde x 0 0 = 0 := by dsimp only [ftilde]; simp
          rw [hagree h1, add_zero, hagree h2, h0, add_zero]
          exact (hsymm h1).2
      · rcases eq_or_lt_of_le hz with rfl | hz_pos
        · have h1 : (x, y, (0 : ℝ)) ∈ kaminskiMikusinskiDomain :=
            ⟨hx_pos.le, hy_pos.le, le_rfl, by dsimp; positivity⟩
          have h0 : ftilde (x + y) 0 0 = 0 := by dsimp only [ftilde]; simp
          rw [hagree h1, h0, zero_add]
        · rw [hagree ⟨hx_pos.le, hy_pos.le, hz_pos.le, by positivity⟩,
            hagree ⟨(add_pos hx_pos hy_pos).le, hz_pos.le, le_rfl, by dsimp; positivity⟩,
            hagree ⟨hx_pos.le, hy_pos.le, le_rfl, by dsimp; positivity⟩]
          exact hent_int ⟨hx_pos, hy_pos, hz_pos⟩
  have hcont_h₀ : ContinuousAt (fun x ↦ ftilde (1 - x) x 0) (1 / 2) := by
    let γ : ℝ → ℝ × ℝ × ℝ := fun x ↦ (1 - x, x, 0)
    have hγ_cont : Continuous γ :=
      (continuous_const.sub continuous_id).prodMk (continuous_id.prodMk continuous_const)
    have hγ_maps : Set.MapsTo γ (Set.Ioo (0 : ℝ) 1) kaminskiMikusinskiDomain := fun x hx ↦
      ⟨(sub_pos.mpr hx.2).le, hx.1.le, le_rfl, by
        have := sub_pos.mpr hx.2; have := hx.1; dsimp only [γ]; positivity⟩
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hc_at : ContinuousAt (fun x ↦ f (1 - x) x 0) (1 / 2) :=
      (hcont.comp hγ_cont.continuousOn hγ_maps).continuousAt
        (Ioo_mem_nhds hhalf_mem.1 hhalf_mem.2)
    refine hc_at.congr ?_
    filter_upwards [Ioo_mem_nhds hhalf_mem.1 hhalf_mem.2] with x hx
    exact (hagree (hγ_maps hx)).symm
  obtain ⟨c, hc⟩ := (aczel_entropy_equation_iff hsymm_tilde hhom_tilde
    (Or.inl ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hcont_h₀⟩)).mp hent_tilde
  refine ⟨c, fun x y z hmem ↦ ?_⟩
  rw [← hagree hmem]
  exact hc (kaminskiMikusinskiDomain_subset_aczelDomain hmem)

end MainTheorems

end Papers.arxiv_1307_0655
