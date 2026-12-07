module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, "On the modified entropy
   equation", arXiv:1307.0655, https://arxiv.org/abs/1307.0655. Original paper copyright (c)
   2013 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.ConeHom
public import PaperLib.Analysis.FunctionalEquation.InfoEquation
public import Papers.arxiv_1307_0655.Defs

import PaperLib.Analysis.FunctionalEquation.Associativity
import Papers.arxiv_1307_0655.Section1Preliminaries

/-!
# General Solution of the Modified Entropy Equation (`arXiv:1307.0655v1`, Section 2)

This module formalizes Section 2 of Eszter Gselmann, *"On the modified entropy equation"*
(`arXiv:1307.0655v1`, lines 324–614), determining the general algebraic solution of the modified
entropy equation
$$f(x, y, z) = f(x, y + z, \mathbf{0}) + \mu(y + z)\, f\!\left(\mathbf{0}, \frac{y}{y + z},
  \frac{z}{y + z}\right)$$
on `Real.openPosOrthant (Fin k)` for any three-variable function `f` symmetric on
`Real.posOrthant (Fin k)` and any multiplicative weight `μ` on `Real.openPosOrthant (Fin k)`,
without any regularity assumptions, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1307_0655.tracePair`, `tracePair_def`, `tracePair_apply`:
  the two-variable section `F u v = f 0 u v` (Equation (2.4)).
- `Papers.arxiv_1307_0655.infoSection`, `infoSection_def`, `infoSection_apply`:
  the information-function section `h t = F (1 - t) t = f 0 (1 - t) t` (Equation (2.5)).
- `Papers.arxiv_1307_0655.tracePair_symm`, `infoSection_symm`,
  `eq_tracePair_add_mul_infoSection`, `tracePair_add_mul_infoSection_symm`,
  `infoSection_isFEIMOn`:
  symmetry identities (Equations (2.6) and (2.7)), the reduced decomposition (Equation (2.8)),
  the two-variable swap identity (Equation (2.9)), and the reduction of `infoSection f` to the
  fundamental equation of information of multiplicative type on `Real.unitOpenBox ι`.
- `Papers.arxiv_1307_0655.modified_entropy_general_solution`:
  Theorem 2.1 (`main.tex:328-614`), classifying all solutions `(μ, f)` into Case I (`μ` a
  projection), Case II (`μ ≡ 1`), and Case III (`μ` neither a projection nor identically `1`).
- `Papers.arxiv_1307_0655.modified_entropy_case1_boundary_counterexample`:
  counterexample on `Fin 1 → ℝ` showing that the Case I formula need not extend to the boundary
  of `Real.posOrthant (Fin 1)` when `μ ≡ 0`.

## Source correspondence

- `main.tex`:
  - Definitions Equation (2.4) and Equation (2.5) (lines 360–367): `tracePair`, `infoSection`.
  - Equations (2.6)–(2.9) (lines 368–386):
    `tracePair_symm`, `infoSection_symm`, `eq_tracePair_add_mul_infoSection`,
    `tracePair_add_mul_infoSection_symm`.
  - FEIM reduction on `D` (lines 388–395): `infoSection_isFEIMOn`.
  - Theorem 2.1 and proof (lines 328–614): `modified_entropy_general_solution`.
-/

public section

namespace Papers.arxiv_1307_0655

section Section2Reductions

/-- Auxiliary two-variable section `F u v = f 0 u v` (Equation (2.4), `main.tex:361-363`). -/
@[expose] def tracePair {ι : Type*} (f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ) (u v : ι → ℝ) : ℝ :=
  f 0 u v

/-- Definitional equality for `tracePair`. -/
theorem tracePair_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ) :
    tracePair f = fun u v ↦ f 0 u v :=
  rfl

/-- Evaluation lemma for `tracePair`. -/
@[simp]
theorem tracePair_apply {ι : Type*} (f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ) (u v : ι → ℝ) :
    tracePair f u v = f 0 u v :=
  rfl

/-- Information-function section `h t = F (1 - t) t = f 0 (1 - t) t`
(Equation (2.5), `main.tex:365-367`). -/
@[expose] def infoSection {ι : Type*} (f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ) (t : ι → ℝ) : ℝ :=
  f 0 (1 - t) t

/-- Definitional equality for `infoSection`. -/
theorem infoSection_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ) :
    infoSection f = fun t ↦ f 0 (1 - t) t :=
  rfl

/-- Evaluation lemma for `infoSection`. -/
@[simp]
theorem infoSection_apply {ι : Type*} (f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ) (t : ι → ℝ) :
    infoSection f t = f 0 (1 - t) t :=
  rfl

/-- Symmetry (Equation (2.6), `main.tex:369-371`) of `tracePair f` on `Real.openPosOrthant ι`. -/
theorem tracePair_symm {ι : Type*} {f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ}
    (hf : IsSymmetric3 (Real.posOrthant ι) f) {u v : ι → ℝ}
    (hu : u ∈ Real.openPosOrthant ι) (hv : v ∈ Real.openPosOrthant ι) :
    tracePair f u v = tracePair f v u :=
  hf.swap_yz (Real.zero_mem_posOrthant ι)
    (Real.openPosOrthant_subset_posOrthant ι hu)
    (Real.openPosOrthant_subset_posOrthant ι hv)

/-- Reflection symmetry (Equation (2.7), `main.tex:373-375`) of `infoSection f` on
`Real.unitOpenBox ι`. -/
theorem infoSection_symm {ι : Type*} {f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ}
    (hf : IsSymmetric3 (Real.posOrthant ι) f) {t : ι → ℝ}
    (ht : t ∈ Real.unitOpenBox ι) :
    infoSection f t = infoSection f (1 - t) := by
  have h1t := Real.one_sub_mem_unitOpenBox ht
  simp only [infoSection_apply, sub_sub_cancel]
  exact tracePair_symm hf
    (Real.unitOpenBox_subset_openPosOrthant ι h1t)
    (Real.unitOpenBox_subset_openPosOrthant ι ht)

/-- Reduced representation (Equation (2.8), `main.tex:377-380`) of `f x y z` in terms of
`tracePair f` and `infoSection f` on `Real.openPosOrthant ι`. -/
theorem eq_tracePair_add_mul_infoSection {ι : Type*} {μ : (ι → ℝ) → ℝ}
    {f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ}
    (hf : IsSymmetric3 (Real.posOrthant ι) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant ι) μ f)
    {x y z : ι → ℝ} (hx : x ∈ Real.openPosOrthant ι) (hy : y ∈ Real.openPosOrthant ι)
    (hz : z ∈ Real.openPosOrthant ι) :
    f x y z = tracePair f x (y + z) + μ (y + z) * infoSection f (y / (y + z)) := by
  have hyz := Real.add_mem_openPosOrthant hy hz
  have h0 := Real.zero_mem_posOrthant ι
  have hx0 := Real.openPosOrthant_subset_posOrthant ι hx
  have hyz0 := Real.openPosOrthant_subset_posOrthant ι hyz
  have hdiv1 := Real.div_mem_openPosOrthant hy hyz
  have hdiv2 := Real.div_mem_openPosOrthant hz hyz
  rw [heq hx hy hz, tracePair_apply, infoSection_apply, Real.one_sub_div_add_eq hy hz,
    hf.cycle_xzy hx0 hyz0 h0,
    hf.swap_yz h0 (Real.openPosOrthant_subset_posOrthant ι hdiv1)
      (Real.openPosOrthant_subset_posOrthant ι hdiv2)]

/-- Two-variable swap identity (Equation (2.9), `main.tex:382-386`) derived from Equation (2.8)
and symmetry in `(x, y)`. -/
theorem tracePair_add_mul_infoSection_symm {ι : Type*} {μ : (ι → ℝ) → ℝ}
    {f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ}
    (hf : IsSymmetric3 (Real.posOrthant ι) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant ι) μ f)
    {x y z : ι → ℝ} (hx : x ∈ Real.openPosOrthant ι) (hy : y ∈ Real.openPosOrthant ι)
    (hz : z ∈ Real.openPosOrthant ι) :
    tracePair f x (y + z) + μ (y + z) * infoSection f (y / (y + z)) =
      tracePair f y (x + z) + μ (x + z) * infoSection f (x / (x + z)) := by
  rw [← eq_tracePair_add_mul_infoSection hf heq hx hy hz,
    ← eq_tracePair_add_mul_infoSection hf heq hy hx hz]
  exact hf.swap_xy (Real.openPosOrthant_subset_posOrthant ι hx)
    (Real.openPosOrthant_subset_posOrthant ι hy)
    (Real.openPosOrthant_subset_posOrthant ι hz)

/-- Substituting `z = 1 - x - y` into Equation (2.9) shows that `(μ, infoSection f)` satisfies
the fundamental equation of information of multiplicative type on `Real.unitOpenBox ι`. -/
theorem infoSection_isFEIMOn {ι : Type*} {μ : (ι → ℝ) → ℝ}
    {f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ}
    (hf : IsSymmetric3 (Real.posOrthant ι) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant ι) μ f) :
    Real.IsFEIMOn μ (infoSection f) := by
  rw [Real.isFEIMOn_unitOpenBox_iff]
  intro x y hx hy hxy
  let z : ι → ℝ := 1 - (x + y)
  have hz_box : z ∈ Real.unitOpenBox ι := Real.one_sub_mem_unitOpenBox hxy
  have hxo := Real.unitOpenBox_subset_openPosOrthant ι hx
  have hyo := Real.unitOpenBox_subset_openPosOrthant ι hy
  have hzo := Real.unitOpenBox_subset_openPosOrthant ι hz_box
  have hyz : y + z = 1 - x := by
    ext i; simp only [z, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring
  have hxz : x + z = 1 - y := by
    ext i; simp only [z, Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring
  have hsym := tracePair_add_mul_infoSection_symm hf heq hxo hyo hzo
  rw [hyz, hxz] at hsym
  have h1x := Real.unitOpenBox_subset_openPosOrthant ι (Real.one_sub_mem_unitOpenBox hx)
  have h1y := Real.unitOpenBox_subset_openPosOrthant ι (Real.one_sub_mem_unitOpenBox hy)
  have hFx : tracePair f x (1 - x) = infoSection f x := tracePair_symm hf hxo h1x
  have hFy : tracePair f y (1 - y) = infoSection f y := tracePair_symm hf hyo h1y
  linarith

end Section2Reductions

section MainTheorem

private lemma isMultiplicativeOn_unitOpenBox_of_openPosOrthant {ι : Type*} {μ : (ι → ℝ) → ℝ}
    (hμ : Real.IsMultiplicativeOn (Real.openPosOrthant ι) μ) :
    Real.IsMultiplicativeOn (Real.unitOpenBox ι) μ := by
  rw [Real.isMultiplicativeOn_unitOpenBox_iff]
  intro x y hx hy
  exact (Real.isMultiplicativeOn_openPosOrthant_iff.mp hμ)
    (Real.unitOpenBox_subset_openPosOrthant ι hx)
    (Real.unitOpenBox_subset_openPosOrthant ι hy)

private lemma isProjectionOn_unitOpenBox_of_openPosOrthant {ι : Type*} {μ : (ι → ℝ) → ℝ}
    (hproj : Real.IsProjectionOn (Real.openPosOrthant ι) μ) :
    Real.IsProjectionOn (Real.unitOpenBox ι) μ := by
  rw [Real.isProjectionOn_iff]
  intro x y _ _ hx hy hadd hmul
  have hxo := Real.unitOpenBox_subset_openPosOrthant ι hx
  have hyo := Real.unitOpenBox_subset_openPosOrthant ι hy
  exact hproj ⟨⟨Real.openPosOrthant_subset_posOrthant ι hxo,
      Real.openPosOrthant_subset_posOrthant ι hyo, hxo, hyo,
      Real.unitOpenBox_subset_openPosOrthant ι hadd⟩,
    ⟨Real.openPosOrthant_subset_posOrthant ι hxo,
      Real.openPosOrthant_subset_posOrthant ι hyo, hxo, hyo,
      Real.unitOpenBox_subset_openPosOrthant ι hmul⟩⟩

private lemma mul_div_add_cancel {ι : Type*} {y z : ι → ℝ}
    (hy : y ∈ Real.openPosOrthant ι) (hz : z ∈ Real.openPosOrthant ι) :
    (y + z) * (y / (y + z)) = y ∧ (y + z) * (z / (y + z)) = z := by
  refine ⟨?_, ?_⟩
  · ext i; have hne : y i + z i ≠ 0 := (add_pos (hy i) (hz i)).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply]; field_simp [hne]
  · ext i; have hne : y i + z i ≠ 0 := (add_pos (hy i) (hz i)).ne'
    simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply]; field_simp [hne]

private lemma eq_add_of_symm_swap_add_openPosOrthant {k : ℕ} {H : (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hsymm : ∀ u ∈ Real.openPosOrthant (Fin k), ∀ v ∈ Real.openPosOrthant (Fin k), H u v = H v u)
    (hswap : ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
      ∀ z ∈ Real.openPosOrthant (Fin k), H x (y + z) = H y (x + z)) :
    ∃ ψ : (Fin k → ℝ) → ℝ,
      ∀ u ∈ Real.openPosOrthant (Fin k), ∀ v ∈ Real.openPosOrthant (Fin k),
        H u v = ψ (u + v) := by
  have hassoc := Real.isLeftRightAssocOn_of_symm_of_swap_add
    (fun _ _ hu hv ↦ Real.add_mem_openPosOrthant hu hv) hsymm hswap
  exact (maksa_associativity fun _ hu _ hv _ hw ↦ hassoc hu hv hw).1

/-- **General solution of the modified entropy equation** (Theorem 2.1, `main.tex:328-614`): for
multiplicative `μ` on `Real.openPosOrthant (Fin k)` and three-variable `f` symmetric on
`Real.posOrthant (Fin k)` satisfying `IsModifiedEntropyEqOn` on `Real.openPosOrthant (Fin k)`:
- Case I (`μ` a projection): `f x y z = μ x * l x + μ y * l y + μ z * l z + ψ₁ (x + y + z)` on
  `Real.openPosOrthant (Fin k)` for some logarithmic `l` and arbitrary `ψ₁`;
- Case II (`μ ≡ 1`): `f x y z = ψ₂ (x + y + z)` on `Real.openPosOrthant (Fin k)`;
- Case III (otherwise): `f x y z = b * (μ x + μ y + μ z) + ψ₃ (x + y + z)` on
  `Real.openPosOrthant (Fin k)` for some `b : ℝ` and `ψ₃`. -/
theorem modified_entropy_general_solution {k : ℕ} {μ : (Fin k → ℝ) → ℝ}
    (hμ : Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) μ)
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hf : IsSymmetric3 (Real.posOrthant (Fin k)) f)
    (heq : IsModifiedEntropyEqOn (Real.openPosOrthant (Fin k)) μ f) :
    (Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ →
      ∃ (l ψ₁ : (Fin k → ℝ) → ℝ), Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l ∧
        ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = μ x * l x + μ y * l y + μ z * l z + ψ₁ (x + y + z)) ∧
    ((∀ x ∈ Real.openPosOrthant (Fin k), μ x = 1) →
      ∃ ψ₂ : (Fin k → ℝ) → ℝ,
        ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = ψ₂ (x + y + z)) ∧
    (¬ Real.IsProjectionOn (Real.openPosOrthant (Fin k)) μ →
      ¬ (∀ x ∈ Real.openPosOrthant (Fin k), μ x = 1) →
      ∃ (ψ₃ : (Fin k → ℝ) → ℝ) (b : ℝ),
        ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          f x y z = b * (μ x + μ y + μ z) + ψ₃ (x + y + z)) := by
  have hμ_box := isMultiplicativeOn_unitOpenBox_of_openPosOrthant hμ
  have hFEIM := infoSection_isFEIMOn hf heq
  have hsym_h : ∀ x ∈ Real.unitOpenBox (Fin k), infoSection f x = infoSection f (1 - x) :=
    fun _ hx ↦ infoSection_symm hf hx
  have hmul_open := Real.isMultiplicativeOn_openPosOrthant_iff.mp hμ
  refine ⟨?_, ?_, ?_⟩
  · intro hproj
    by_cases hμ0 : ∀ x ∈ Real.openPosOrthant (Fin k), μ x = 0
    · have hF_swap : ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          tracePair f x (y + z) = tracePair f y (x + z) := by
        intro x hx y hy z hz
        have h9 := tracePair_add_mul_infoSection_symm hf heq hx hy hz
        rw [hμ0 (y + z) (Real.add_mem_openPosOrthant hy hz),
          hμ0 (x + z) (Real.add_mem_openPosOrthant hx hz), zero_mul, zero_mul, add_zero,
          add_zero] at h9
        exact h9
      obtain ⟨ψ₁, hψ₁⟩ :=
        eq_add_of_symm_swap_add_openPosOrthant (fun _ hu _ hv ↦ tracePair_symm hf hu hv) hF_swap
      refine ⟨fun _ ↦ 0, ψ₁, (Real.isProjectionOn_zero _).2.2.1, fun x hx y hy z hz ↦ ?_⟩
      rw [eq_tracePair_add_mul_infoSection hf heq hx hy hz,
        hψ₁ x hx (y + z) (Real.add_mem_openPosOrthant hy hz),
        hμ0 (y + z) (Real.add_mem_openPosOrthant hy hz), zero_mul, add_zero, mul_zero, mul_zero,
        mul_zero, zero_add, zero_add, zero_add, add_assoc]
    · have hproj_box := isProjectionOn_unitOpenBox_of_openPosOrthant hproj
      have hn0_box : ¬ ∀ x ∈ Real.unitOpenBox (Fin k), μ x = 0 := fun h0 ↦ hμ0 <|
        Real.eqOn_openPosOrthant_of_isMultiplicativeOn hμ
          (Real.isProjectionOn_zero (Real.openPosOrthant (Fin k))).2.1 h0
      rcases feim_general_solution hμ_box hFEIM with
        ⟨_, l_box, c, hl_box, hh_box⟩ | ⟨hμ1_box, _, _, _, _⟩ | ⟨hnproj, _, _⟩
      · have hc0 : c = 0 := by
          by_contra hc_ne
          have hμ_sym : ∀ x ∈ Real.unitOpenBox (Fin k), μ x = μ (1 - x) := fun x hx ↦ by
            have hs := hsym_h x hx
            rw [hh_box x hx, hh_box (1 - x) (Real.one_sub_mem_unitOpenBox hx),
              sub_sub_cancel] at hs
            exact mul_left_cancel₀ hc_ne (by linarith)
          rcases multiplicative_eq_zero_or_one_of_symm hμ_box hμ_sym with h0 | h1
          · exact hn0_box h0
          · exact (Real.not_isAdditiveOn_one_unitOpenBox (Fin k)).2.2
              ((Real.isProjectionOn_congr h1).mp hproj_box)
        obtain ⟨⟨l, hl, hl_eq⟩, _⟩ := existsUnique_logarithmic_extension hl_box
        have hlog_open := Real.isLogarithmicOn_openPosOrthant_iff.mp hl
        have h_mul_info : ∀ {y z : Fin k → ℝ},
            y ∈ Real.openPosOrthant (Fin k) → z ∈ Real.openPosOrthant (Fin k) →
            μ (y + z) * infoSection f (y / (y + z)) =
              μ y * l y + μ z * l z - μ (y + z) * l (y + z) := by
          intro y z hy hz
          have hyz := Real.add_mem_openPosOrthant hy hz
          have ht := Real.div_add_mem_unitOpenBox hy hz
          have h1t_eq := Real.one_sub_div_add_eq hy hz
          have hzt : z / (y + z) ∈ Real.unitOpenBox (Fin k) :=
            h1t_eq ▸ Real.one_sub_mem_unitOpenBox ht
          obtain ⟨hcy, hcz⟩ := mul_div_add_cancel hy hz
          have hμy : μ (y + z) * μ (y / (y + z)) = μ y := by
            rw [← hmul_open hyz (Real.unitOpenBox_subset_openPosOrthant _ ht), hcy]
          have hμz : μ (y + z) * μ (z / (y + z)) = μ z := by
            rw [← hmul_open hyz (Real.div_mem_openPosOrthant hz hyz), hcz]
          have hly : l y = l (y + z) + l (y / (y + z)) := by
            have h := hlog_open hyz (Real.unitOpenBox_subset_openPosOrthant _ ht)
            rwa [hcy] at h
          have hlz : l z = l (y + z) + l (z / (y + z)) := by
            have h := hlog_open hyz (Real.div_mem_openPosOrthant hz hyz)
            rwa [hcz] at h
          have hμ_add : μ (y + z) = μ y + μ z :=
            (hproj ⟨⟨Real.openPosOrthant_subset_posOrthant _ hy,
                Real.openPosOrthant_subset_posOrthant _ hz, hy, hz, hyz⟩,
              ⟨Real.openPosOrthant_subset_posOrthant _ hy,
                Real.openPosOrthant_subset_posOrthant _ hz, hy, hz,
                Real.mul_mem_openPosOrthant hy hz⟩⟩).1
          rw [hh_box _ ht, hc0, add_zero, h1t_eq, ← hl_eq _ ht, ← hl_eq _ hzt]
          have hly' : l (y / (y + z)) = l y - l (y + z) := by linarith
          have hlz' : l (z / (y + z)) = l z - l (y + z) := by linarith
          calc μ (y + z) * (μ (z / (y + z)) * l (z / (y + z)) +
                μ (y / (y + z)) * l (y / (y + z)))
              = (μ (y + z) * μ (z / (y + z))) * l (z / (y + z)) +
                  (μ (y + z) * μ (y / (y + z))) * l (y / (y + z)) := by ring
            _ = μ z * (l z - l (y + z)) + μ y * (l y - l (y + z)) := by
                rw [hμz, hμy, hlz', hly']
            _ = μ y * l y + μ z * l z - (μ y + μ z) * l (y + z) := by ring
            _ = μ y * l y + μ z * l z - μ (y + z) * l (y + z) := by rw [← hμ_add]
        let H : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun u v ↦ tracePair f u v - μ u * l u - μ v * l v
        have hH_symm : ∀ u ∈ Real.openPosOrthant (Fin k), ∀ v ∈ Real.openPosOrthant (Fin k),
            H u v = H v u := fun u hu v hv ↦ by
          dsimp only [H]; rw [tracePair_symm hf hu hv]; ring
        have hH_swap : ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
            ∀ z ∈ Real.openPosOrthant (Fin k), H x (y + z) = H y (x + z) := by
          intro x hx y hy z hz
          have h9 := tracePair_add_mul_infoSection_symm hf heq hx hy hz
          rw [h_mul_info hy hz, h_mul_info hx hz] at h9
          dsimp only [H]; linarith
        obtain ⟨ψ₁, hψ₁⟩ := eq_add_of_symm_swap_add_openPosOrthant hH_symm hH_swap
        refine ⟨l, ψ₁, hl, fun x hx y hy z hz ↦ ?_⟩
        have hH_val := hψ₁ x hx (y + z) (Real.add_mem_openPosOrthant hy hz)
        dsimp only [H] at hH_val
        rw [← add_assoc] at hH_val
        rw [eq_tracePair_add_mul_infoSection hf heq hx hy hz, h_mul_info hy hz]
        linarith
      · exact absurd ((Real.isProjectionOn_congr hμ1_box).mp hproj_box)
          (Real.not_isAdditiveOn_one_unitOpenBox (Fin k)).2.2
      · exact absurd ⟨hproj_box, hn0_box⟩ hnproj
  · intro hμ1
    have hμ1_box : ∀ x ∈ Real.unitOpenBox (Fin k), μ x = 1 := fun x hx ↦
      hμ1 x (Real.unitOpenBox_subset_openPosOrthant _ hx)
    rcases feim_general_solution hμ_box hFEIM with
      ⟨⟨hproj_box, _⟩, _⟩ | ⟨_, l_box, c, hl_box, hh_box⟩ | ⟨_, hn1_box, _⟩
    · exact absurd ((Real.isProjectionOn_congr hμ1_box).mp hproj_box)
        (Real.not_isAdditiveOn_one_unitOpenBox (Fin k)).2.2
    · have hl_sym : ∀ x ∈ Real.unitOpenBox (Fin k), l_box x = l_box (1 - x) := fun x hx ↦ by
        have hs := hsym_h x hx
        rw [hh_box x hx, hh_box (1 - x) (Real.one_sub_mem_unitOpenBox hx), sub_sub_cancel] at hs
        linarith
      have hl0 := logarithmic_eq_zero_of_symm hl_box hl_sym
      have hh_const : ∀ x ∈ Real.unitOpenBox (Fin k), infoSection f x = c := fun x hx ↦ by
        rw [hh_box x hx, hl0 (1 - x) (Real.one_sub_mem_unitOpenBox hx), zero_add]
      have hF_swap : ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k),
          tracePair f x (y + z) = tracePair f y (x + z) := by
        intro x hx y hy z hz
        have h9 := tracePair_add_mul_infoSection_symm hf heq hx hy hz
        rw [hμ1 (y + z) (Real.add_mem_openPosOrthant hy hz),
          hμ1 (x + z) (Real.add_mem_openPosOrthant hx hz),
          hh_const _ (Real.div_add_mem_unitOpenBox hy hz),
          hh_const _ (Real.div_add_mem_unitOpenBox hx hz)] at h9
        linarith
      obtain ⟨ψ₂_star, hψ₂⟩ :=
        eq_add_of_symm_swap_add_openPosOrthant (fun _ hu _ hv ↦ tracePair_symm hf hu hv) hF_swap
      refine ⟨fun s ↦ ψ₂_star s + c, fun x hx y hy z hz ↦ ?_⟩
      rw [eq_tracePair_add_mul_infoSection hf heq hx hy hz,
        hψ₂ x hx (y + z) (Real.add_mem_openPosOrthant hy hz),
        hμ1 (y + z) (Real.add_mem_openPosOrthant hy hz),
        hh_const _ (Real.div_add_mem_unitOpenBox hy hz), one_mul]
      ring
    · exact absurd hμ1_box hn1_box
  · intro hnproj hn1
    have hn0_box : ¬ ∀ x ∈ Real.unitOpenBox (Fin k), μ x = 0 := fun h0 ↦
      hnproj ((Real.isProjectionOn_congr (Real.eqOn_openPosOrthant_of_isMultiplicativeOn hμ
        (Real.isProjectionOn_zero _).2.1 h0)).mpr (Real.isProjectionOn_zero _).2.2.2)
    have hn1_box : ¬ ∀ x ∈ Real.unitOpenBox (Fin k), μ x = 1 := fun h1 ↦
      hn1 (Real.eqOn_openPosOrthant_of_isMultiplicativeOn hμ (Real.isMultiplicativeOn_one _) h1)
    have hnproj_box : ¬ Real.IsProjectionOn (Real.unitOpenBox (Fin k)) μ := by
      intro hproj_box
      rcases Real.isProjectionOn_unitOpenBox_iff.mp hproj_box with h0 | ⟨i₀, hi₀⟩
      · exact hn0_box h0
      · exact hnproj ((Real.isProjectionOn_congr
          (Real.eqOn_openPosOrthant_of_isMultiplicativeOn hμ
            (Real.isProjectionOn_coord _ i₀).2.1 hi₀)).mpr
          (Real.isProjectionOn_coord _ i₀).2.2)
    rcases feim_general_solution hμ_box hFEIM with
      ⟨⟨hproj_box, _⟩, _⟩ | ⟨hμ1_box, _⟩ | ⟨_, _, b, c, hh_box⟩
    · exact absurd hproj_box hnproj_box
    · exact absurd hμ1_box hn1_box
    · have hbc : b = c := by
        by_contra hbc_ne
        have hμ_sym : ∀ x ∈ Real.unitOpenBox (Fin k), μ x = μ (1 - x) := fun x hx ↦ by
          have hs := hsym_h x hx
          rw [hh_box x hx, hh_box (1 - x) (Real.one_sub_mem_unitOpenBox hx),
            sub_sub_cancel] at hs
          exact mul_left_cancel₀ (sub_ne_zero.mpr hbc_ne) (by linarith)
        rcases multiplicative_eq_zero_or_one_of_symm hμ_box hμ_sym with h0 | h1
        · exact hn0_box h0
        · exact hn1_box h1
      have h_mul_info : ∀ {y z : Fin k → ℝ},
          y ∈ Real.openPosOrthant (Fin k) → z ∈ Real.openPosOrthant (Fin k) →
          μ (y + z) * infoSection f (y / (y + z)) = b * μ z + b * μ y - b * μ (y + z) := by
        intro y z hy hz
        have hyz := Real.add_mem_openPosOrthant hy hz
        have ht := Real.div_add_mem_unitOpenBox hy hz
        have h1t_eq := Real.one_sub_div_add_eq hy hz
        obtain ⟨hcy, hcz⟩ := mul_div_add_cancel hy hz
        have hμy : μ (y + z) * μ (y / (y + z)) = μ y := by
          rw [← hmul_open hyz (Real.unitOpenBox_subset_openPosOrthant _ ht), hcy]
        have hμz : μ (y + z) * μ (z / (y + z)) = μ z := by
          rw [← hmul_open hyz (Real.div_mem_openPosOrthant hz hyz), hcz]
        rw [hh_box _ ht, ← hbc, h1t_eq]
        calc μ (y + z) * (b * μ (z / (y + z)) + b * μ (y / (y + z)) - b)
            = b * (μ (y + z) * μ (z / (y + z))) + b * (μ (y + z) * μ (y / (y + z))) -
                b * μ (y + z) := by ring
          _ = b * μ z + b * μ y - b * μ (y + z) := by rw [hμz, hμy]
      let H : (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun u v ↦ tracePair f u v - b * μ u - b * μ v
      have hH_symm : ∀ u ∈ Real.openPosOrthant (Fin k), ∀ v ∈ Real.openPosOrthant (Fin k),
          H u v = H v u := fun u hu v hv ↦ by
        dsimp only [H]; rw [tracePair_symm hf hu hv]; ring
      have hH_swap : ∀ x ∈ Real.openPosOrthant (Fin k), ∀ y ∈ Real.openPosOrthant (Fin k),
          ∀ z ∈ Real.openPosOrthant (Fin k), H x (y + z) = H y (x + z) := by
        intro x hx y hy z hz
        have h9 := tracePair_add_mul_infoSection_symm hf heq hx hy hz
        rw [h_mul_info hy hz, h_mul_info hx hz] at h9
        dsimp only [H]; linarith
      obtain ⟨ψ₃, hψ₃⟩ := eq_add_of_symm_swap_add_openPosOrthant hH_symm hH_swap
      refine ⟨ψ₃, b, fun x hx y hy z hz ↦ ?_⟩
      have hH_val := hψ₃ x hx (y + z) (Real.add_mem_openPosOrthant hy hz)
      dsimp only [H] at hH_val
      rw [← add_assoc] at hH_val
      rw [eq_tracePair_add_mul_infoSection hf heq hx hy hz, h_mul_info hy hz]
      linarith

/-- **Boundary counterexample for Case I of Theorem 2.1** (`main.tex:334-341`): on `Fin 1 → ℝ`,
with `μ ≡ 0` and `f` equal to `0` when at least two arguments lie in
`Real.openPosOrthant (Fin 1)` and `1` otherwise, `(μ, f)` satisfies all hypotheses of
Theorem 2.1, yet no representation
`f x y z = μ x * l x + μ y * l y + μ z * l z + ψ₁ (x + y + z)` can hold on all of
`Real.posOrthant (Fin 1)` (disagreeing at `(0, 0, 3)` vs `(1, 1, 1)`). -/
theorem modified_entropy_case1_boundary_counterexample :
    let μ : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x y z ↦ by
      classical
      exact if (x ∈ Real.openPosOrthant (Fin 1) ∧ y ∈ Real.openPosOrthant (Fin 1)) ∨
        (y ∈ Real.openPosOrthant (Fin 1) ∧ z ∈ Real.openPosOrthant (Fin 1)) ∨
        (z ∈ Real.openPosOrthant (Fin 1) ∧ x ∈ Real.openPosOrthant (Fin 1)) then 0 else 1
    Real.IsMultiplicativeOn (Real.openPosOrthant (Fin 1)) μ ∧
      Real.IsProjectionOn (Real.openPosOrthant (Fin 1)) μ ∧
      IsSymmetric3 (Real.posOrthant (Fin 1)) f ∧
      IsModifiedEntropyEqOn (Real.openPosOrthant (Fin 1)) μ f ∧
      ¬ ∃ (l ψ₁ : (Fin 1 → ℝ) → ℝ),
        ∀ x ∈ Real.posOrthant (Fin 1), ∀ y ∈ Real.posOrthant (Fin 1),
          ∀ z ∈ Real.posOrthant (Fin 1),
          f x y z = μ x * l x + μ y * l y + μ z * l z + ψ₁ (x + y + z) := by
  classical
  dsimp only
  refine ⟨(Real.isProjectionOn_zero _).2.1, (Real.isProjectionOn_zero _).2.2.2, ?_, ?_, ?_⟩
  · intro x y z _ _ _
    refine ⟨?_, ?_⟩
    · by_cases hx : x ∈ Real.openPosOrthant (Fin 1) <;>
        by_cases hy : y ∈ Real.openPosOrthant (Fin 1) <;>
        by_cases hz : z ∈ Real.openPosOrthant (Fin 1) <;>
        simp [hx, hy, hz]
    · by_cases hx : x ∈ Real.openPosOrthant (Fin 1) <;>
        by_cases hy : y ∈ Real.openPosOrthant (Fin 1) <;>
        by_cases hz : z ∈ Real.openPosOrthant (Fin 1) <;>
        simp [hx, hy, hz]
  · intro x y z hx hy hz
    have hyz : y + z ∈ Real.openPosOrthant (Fin 1) := Real.add_mem_openPosOrthant hy hz
    simp [hx, hy, hz, hyz]
  · rintro ⟨l, ψ₁, hrep⟩
    have h0_pos : (0 : Fin 1 → ℝ) ∈ Real.posOrthant (Fin 1) := Real.zero_mem_posOrthant _
    have h1_pos : (1 : Fin 1 → ℝ) ∈ Real.posOrthant (Fin 1) := Real.one_mem_posOrthant _
    have h3_pos : (3 : Fin 1 → ℝ) ∈ Real.posOrthant (Fin 1) := fun _ ↦ by norm_num
    have h1_open : (1 : Fin 1 → ℝ) ∈ Real.openPosOrthant (Fin 1) := Real.one_mem_openPosOrthant _
    have h0_nopen : (0 : Fin 1 → ℝ) ∉ Real.openPosOrthant (Fin 1) :=
      Real.zero_notMem_openPosOrthant _
    have eqA := hrep 0 h0_pos 0 h0_pos 3 h3_pos
    have eqB := hrep 1 h1_pos 1 h1_pos 1 h1_pos
    have hsum : (3 : Fin 1 → ℝ) = 1 + 1 + 1 := by ext _; simp; norm_num
    simp only [h0_nopen, h1_open, and_self, false_and, and_false, or_self, ↓reduceIte,
      zero_mul, zero_add] at eqA eqB
    rw [hsum] at eqA
    linarith

end MainTheorem

end Papers.arxiv_1307_0655
