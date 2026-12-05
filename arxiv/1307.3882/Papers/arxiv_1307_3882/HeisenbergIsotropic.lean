module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.Homogeneous.Nilmanifold
public import Papers.arxiv_1307_3882.EquivariantWavelet

/-!
# Real Heisenberg Phase-Space Geometry, Polarizing Subgroups, and Howe's Isotropic Symbol

This module specializes complemented commutator subgroups, coset conjugation defects, quotient
Haar measures, unitary characters, and the generalized isotropic integral transform $\wideparen{k}$
to `TauCeti.HeisenbergGroup ℝ` from Sections 1–3 of Vladimir V. Kisil, *"Boundedness of Relative
Convolutions on Nilpotent Lie Groups"* (`arXiv:1307.3882v1`), under standard Lean axioms:

1. **Central phase-space homeomorphism and section**: `heisenbergQuotientZAxisHomeomorph`,
   `heisenbergQuotientZAxisMeasurableEquiv`, `heisenbergZAxisSection`, and
   `isComplementedCommutatorSection_zAxis`
   ($H(\mathbb{R}) / Z \simeq \mathbb{R} \times \mathbb{R}$).
2. **Maximal abelian polarizing subgroup $P = \{g \mid g_x = 0\}$**:
   `heisenbergPolarizingSubgroup`, `heisenbergQuotientPolarizingHomeomorph`,
   `heisenbergQuotientPolarizingMeasurableEquiv`, and `heisenbergPolarizingSection`
   ($H(\mathbb{R}) / P \simeq \mathbb{R}$).
3. **Characters, Haar measures, Howe's symbol, and central-induction reducibility**:
   `heisenbergCentralChar`, `heisenbergPolarizingChar`, `heisenbergPhaseMeasure`,
   `heisenbergPolarizingMeasure`, `conjCosetDefect_zAxis`,
   `parenTransform_zAxis_eq_symplecticFourier`, and
   `not_isIrreducibleUnitary_kirillovInducedRep_zAxis`.

## Source correspondence

* Section 1 & Section 3, Definition 2 and generalized isotropic transform
  (Eqs. (9)–(11), lines 329–363 of `nilpotent-boundedness-howe.tex`): `heisenbergZAxisSection`,
  `isComplementedCommutatorSection_zAxis`, `heisenbergPolarizingSubgroup`,
  `conjCosetDefect_zAxis`, `parenTransform_zAxis_eq_symplecticFourier`.

## Formalization notes

* Section 3, Proposition 3 (`arXiv:1307.3882v1`, lines 364–370): inducing directly from
  $Z = Z(H(\mathbb{R}))$ is reducible for every $\hbar \in \mathbb{R}$
  (`not_isIrreducibleUnitary_kirillovInducedRep_zAxis`; see `Papers/arxiv-1307.3882/README.md`,
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter Function MeasureTheory Set TauCeti TauCeti.HeisenbergGroup Topology
open scoped ENNReal NNReal

/-! ### Phase-space homeomorphism and complemented commutator section for `zAxis` -/

/-- Explicit phase-space homeomorphism $H(\mathbb{R}) / Z \simeq_{\mathrm{top}} \mathbb{R}^2$
sending the left coset of $(x, y, z)$ modulo `zAxis` to $(x, y)$. -/
def heisenbergQuotientZAxisHomeomorph :
    HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) ≃ₜ ℝ × ℝ where
  toFun := Quotient.lift (fun g : HeisenbergGroup ℝ ↦ (g.x, g.y)) fun g₁ g₂ h ↦ by
    obtain ⟨hx, hy⟩ := mem_zAxis_iff.mp (QuotientGroup.leftRel_apply.mp h)
    simp only [mul_x, inv_x, mul_y, inv_y] at hx hy; ext <;> linarith
  invFun p := QuotientGroup.mk (⟨p.1, p.2, 0⟩ : HeisenbergGroup ℝ)
  left_inv q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.mpr (mem_zAxis_iff.mpr (by simp))
  right_inv _ := rfl
  continuous_toFun := (continuous_x.prodMk continuous_y).quotient_lift _
  continuous_invFun := QuotientGroup.continuous_mk.comp
    (continuous_iff.mpr ⟨continuous_fst, continuous_snd, continuous_const⟩)
/-- Coordinate evaluation of `heisenbergQuotientZAxisHomeomorph` on a coset `⟦g⟧`. -/
@[simp, grind =] theorem heisenbergQuotientZAxisHomeomorph_mk (g : HeisenbergGroup ℝ) :
    heisenbergQuotientZAxisHomeomorph (QuotientGroup.mk g) = (g.x, g.y) := by rfl
/-- Evaluation of `heisenbergQuotientZAxisHomeomorph.symm` on `(u, v) : ℝ × ℝ`. -/
@[simp, grind =] theorem heisenbergQuotientZAxisHomeomorph_symm_apply (p : ℝ × ℝ) :
    heisenbergQuotientZAxisHomeomorph.symm p =
      QuotientGroup.mk (⟨p.1, p.2, 0⟩ : HeisenbergGroup ℝ) := by rfl

/-- Measurable equivalence $H(\mathbb{R}) / Z \simeq_{\mathrm{m}} \mathbb{R} \times \mathbb{R}$
underlying `heisenbergQuotientZAxisHomeomorph`. -/
def heisenbergQuotientZAxisMeasurableEquiv :
    HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) ≃ᵐ ℝ × ℝ where
  toEquiv := heisenbergQuotientZAxisHomeomorph.toEquiv
  measurable_toFun := QuotientGroup.measurable_from_quotient.mpr
    (continuous_x.prodMk continuous_y).measurable
  measurable_invFun := QuotientGroup.measurable_coe.comp
    (show Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2, 0⟩ : HeisenbergGroup ℝ) from
      continuous_iff.mpr ⟨continuous_fst, continuous_snd, continuous_const⟩).measurable
/-- Coercion of `heisenbergQuotientZAxisMeasurableEquiv` agrees with the homeomorphism. -/
@[simp] theorem coe_heisenbergQuotientZAxisMeasurableEquiv :
    (heisenbergQuotientZAxisMeasurableEquiv :
      HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℝ × ℝ) =
      heisenbergQuotientZAxisHomeomorph := by rfl
/-- Coercion of `heisenbergQuotientZAxisMeasurableEquiv.symm` agrees with the inverse. -/
@[simp] theorem coe_heisenbergQuotientZAxisMeasurableEquiv_symm :
    (heisenbergQuotientZAxisMeasurableEquiv.symm :
      ℝ × ℝ → HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) =
      heisenbergQuotientZAxisHomeomorph.symm := by rfl

/-- Canonical continuous coset section $s : H(\mathbb{R}) / Z \to H(\mathbb{R})$ sending the coset
of $(x, y, z)$ to $(x, y, 0)$. -/
def heisenbergZAxisSection
    (q : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) : HeisenbergGroup ℝ :=
  ⟨(heisenbergQuotientZAxisHomeomorph q).1, (heisenbergQuotientZAxisHomeomorph q).2, 0⟩
/-- Definitional unfolding of `heisenbergZAxisSection`. -/
theorem heisenbergZAxisSection_def
    (q : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) :
    heisenbergZAxisSection q =
      ⟨(heisenbergQuotientZAxisHomeomorph q).1, (heisenbergQuotientZAxisHomeomorph q).2, 0⟩ := by
  rfl
/-- Coordinate evaluation of `heisenbergZAxisSection` on a coset `⟦g⟧`. -/
@[simp, grind =] theorem heisenbergZAxisSection_mk (g : HeisenbergGroup ℝ) :
    heisenbergZAxisSection (QuotientGroup.mk g) = ⟨g.x, g.y, 0⟩ := by rfl
/-- Coordinate evaluation of `heisenbergZAxisSection` on the inverse homeomorphism. -/
@[grind =] theorem heisenbergZAxisSection_symm_apply (p : ℝ × ℝ) :
    heisenbergZAxisSection (heisenbergQuotientZAxisHomeomorph.symm p) = ⟨p.1, p.2, 0⟩ := by rfl

/-- `heisenbergZAxisSection` is a complemented commutator section for `zAxis`. -/
theorem isComplementedCommutatorSection_zAxis :
    IsComplementedCommutatorSection (zAxis : Subgroup (HeisenbergGroup ℝ))
      heisenbergZAxisSection :=
  isComplementedCommutatorSection_of_commutator_le commutator_eq_zAxis.le
    (continuous_iff.mpr ⟨continuous_fst.comp heisenbergQuotientZAxisHomeomorph.continuous,
      continuous_snd.comp heisenbergQuotientZAxisHomeomorph.continuous, continuous_const⟩)
    heisenbergQuotientZAxisHomeomorph.left_inv
/-- The `z`-axis subgroup of `HeisenbergGroup ℝ` has the complemented commutator property. -/
theorem hasComplementedCommutatorProperty_zAxis :
    HasComplementedCommutatorProperty (zAxis : Subgroup (HeisenbergGroup ℝ)) :=
  hasComplementedCommutatorProperty_iff.mpr
    ⟨heisenbergZAxisSection, isComplementedCommutatorSection_zAxis⟩
/-- The center $Z(H(\mathbb{R}))$ has the complemented commutator property. -/
theorem hasComplementedCommutatorProperty_center :
    HasComplementedCommutatorProperty (Subgroup.center (HeisenbergGroup ℝ)) := by
  have hcenter : Subgroup.center (HeisenbergGroup ℝ) = zAxis := by
    refine le_antisymm (fun g hg ↦ mem_zAxis_iff.mpr ⟨?_, ?_⟩) zAxis_le_center
    · have h1 := congrArg (fun x : HeisenbergGroup ℝ ↦ x.z)
        (Subgroup.mem_center_iff.mp hg ⟨0, 1, 0⟩)
      simp at h1; linarith
    · have h2 := congrArg (fun x : HeisenbergGroup ℝ ↦ x.z)
        (Subgroup.mem_center_iff.mp hg ⟨1, 0, 0⟩)
      simp at h2; linarith
  rw [hcenter]; exact hasComplementedCommutatorProperty_zAxis
/-- `HeisenbergGroup ℝ` is two-step nilpotent (`[G, G] = zAxis ≤ Z(G)`). -/
scoped instance instIsTwoStepNilpotentHeisenbergGroup :
    IsTwoStepNilpotent (HeisenbergGroup ℝ) :=
  ⟨fun _ hx ↦ zAxis_le_center (commutator_eq_zAxis.le hx)⟩

/-! ### Maximal abelian polarizing subgroup $\{g \mid g_x = 0\}$ -/

/-- The maximal abelian polarizing subgroup $P = \{(0, y, z) : y, z \in \mathbb{R}\}$ of
`HeisenbergGroup ℝ` used to induce the Schrödinger representation on $L^2(\mathbb{R})$. -/
def heisenbergPolarizingSubgroup : Subgroup (HeisenbergGroup ℝ) where
  carrier := {g | g.x = 0}
  mul_mem' {a b} ha hb := by simp only [mem_ofPred_eq, mul_x] at ha hb ⊢; rw [ha, hb, add_zero]
  one_mem' := rfl
  inv_mem' {a} ha := by simp only [mem_ofPred_eq, inv_x] at ha ⊢; rw [ha, neg_zero]
/-- Carrier characterization of `heisenbergPolarizingSubgroup`. -/
theorem heisenbergPolarizingSubgroup_def :
    (heisenbergPolarizingSubgroup : Set (HeisenbergGroup ℝ)) = {g | g.x = 0} := by rfl
/-- Membership in `heisenbergPolarizingSubgroup` is equivalent to vanishing `x`-coordinate. -/
@[simp, grind =] theorem mem_heisenbergPolarizingSubgroup_iff {g : HeisenbergGroup ℝ} :
    g ∈ heisenbergPolarizingSubgroup ↔ g.x = 0 := by rfl
/-- `heisenbergPolarizingSubgroup` contains `zAxis`. -/
theorem zAxis_le_heisenbergPolarizingSubgroup :
    (zAxis : Subgroup (HeisenbergGroup ℝ)) ≤ heisenbergPolarizingSubgroup :=
  fun _ hg ↦ (mem_zAxis_iff.mp hg).1

/-- Explicit homeomorphism $H(\mathbb{R}) / P \simeq_{\mathrm{top}} \mathbb{R}$ sending the left
coset of $(x, y, z)$ modulo `heisenbergPolarizingSubgroup` to $x \in \mathbb{R}$. -/
def heisenbergQuotientPolarizingHomeomorph :
    HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup ≃ₜ ℝ where
  toFun := Quotient.lift (fun g : HeisenbergGroup ℝ ↦ g.x) fun g₁ g₂ h ↦ by
    have hx : (g₁⁻¹ * g₂).x = 0 :=
      mem_heisenbergPolarizingSubgroup_iff.mp (QuotientGroup.leftRel_apply.mp h)
    simp only [mul_x, inv_x] at hx; linarith
  invFun t := QuotientGroup.mk (⟨t, 0, 0⟩ : HeisenbergGroup ℝ)
  left_inv q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.mpr (mem_heisenbergPolarizingSubgroup_iff.mpr (by simp))
  right_inv _ := rfl
  continuous_toFun := continuous_x.quotient_lift _
  continuous_invFun := QuotientGroup.continuous_mk.comp
    (continuous_iff.mpr ⟨continuous_id, continuous_const, continuous_const⟩)
/-- Coordinate evaluation of `heisenbergQuotientPolarizingHomeomorph` on a coset `⟦g⟧`. -/
@[simp, grind =] theorem heisenbergQuotientPolarizingHomeomorph_mk (g : HeisenbergGroup ℝ) :
    heisenbergQuotientPolarizingHomeomorph (QuotientGroup.mk g) = g.x := by rfl
/-- Evaluation of `heisenbergQuotientPolarizingHomeomorph.symm` on `t : ℝ`. -/
@[simp, grind =] theorem heisenbergQuotientPolarizingHomeomorph_symm_apply (t : ℝ) :
    heisenbergQuotientPolarizingHomeomorph.symm t =
      QuotientGroup.mk (⟨t, 0, 0⟩ : HeisenbergGroup ℝ) := by rfl

/-- Measurable equivalence $H(\mathbb{R}) / P \simeq_{\mathrm{m}} \mathbb{R}$ underlying
`heisenbergQuotientPolarizingHomeomorph`. -/
def heisenbergQuotientPolarizingMeasurableEquiv :
    HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup ≃ᵐ ℝ where
  toEquiv := heisenbergQuotientPolarizingHomeomorph.toEquiv
  measurable_toFun := QuotientGroup.measurable_from_quotient.mpr continuous_x.measurable
  measurable_invFun := QuotientGroup.measurable_coe.comp
    (show Continuous fun t : ℝ ↦ (⟨t, 0, 0⟩ : HeisenbergGroup ℝ) from
      continuous_iff.mpr ⟨continuous_id, continuous_const, continuous_const⟩).measurable
/-- Coercion of `heisenbergQuotientPolarizingMeasurableEquiv` agrees with the homeomorphism. -/
@[simp] theorem coe_heisenbergQuotientPolarizingMeasurableEquiv :
    (heisenbergQuotientPolarizingMeasurableEquiv :
      HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup → ℝ) =
      heisenbergQuotientPolarizingHomeomorph := by rfl
/-- Coercion of `heisenbergQuotientPolarizingMeasurableEquiv.symm` agrees with the inverse. -/
@[simp] theorem coe_heisenbergQuotientPolarizingMeasurableEquiv_symm :
    (heisenbergQuotientPolarizingMeasurableEquiv.symm :
      ℝ → HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup) =
      heisenbergQuotientPolarizingHomeomorph.symm := by rfl

/-- Canonical continuous coset section $s_P : H(\mathbb{R}) / P \to H(\mathbb{R})$ sending the
coset of $(x, y, z)$ to $(x, 0, 0)$. -/
def heisenbergPolarizingSection
    (q : HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup) : HeisenbergGroup ℝ :=
  ⟨heisenbergQuotientPolarizingHomeomorph q, 0, 0⟩
/-- Definitional unfolding of `heisenbergPolarizingSection`. -/
theorem heisenbergPolarizingSection_def
    (q : HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup) :
    heisenbergPolarizingSection q = ⟨heisenbergQuotientPolarizingHomeomorph q, 0, 0⟩ := by rfl
/-- Coordinate evaluation of `heisenbergPolarizingSection` on a coset `⟦g⟧`. -/
@[simp, grind =] theorem heisenbergPolarizingSection_mk (g : HeisenbergGroup ℝ) :
    heisenbergPolarizingSection (QuotientGroup.mk g) = ⟨g.x, 0, 0⟩ := by rfl
/-- Coordinate evaluation of `heisenbergPolarizingSection` on the inverse homeomorphism. -/
@[grind =] theorem heisenbergPolarizingSection_symm_apply (t : ℝ) :
    heisenbergPolarizingSection (heisenbergQuotientPolarizingHomeomorph.symm t) = ⟨t, 0, 0⟩ := by
  rfl

/-- `heisenbergPolarizingSection` is a complemented commutator section for $P$. -/
theorem isComplementedCommutatorSection_polarizing :
    IsComplementedCommutatorSection heisenbergPolarizingSubgroup heisenbergPolarizingSection :=
  isComplementedCommutatorSection_of_commutator_le
    (commutator_eq_zAxis.le.trans zAxis_le_heisenbergPolarizingSubgroup)
    (continuous_iff.mpr
      ⟨heisenbergQuotientPolarizingHomeomorph.continuous, continuous_const, continuous_const⟩)
    heisenbergQuotientPolarizingHomeomorph.left_inv
/-- The polarizing subgroup $\{g \mid g_x = 0\} \le H(\mathbb{R})$ has the complemented commutator
property. -/
theorem hasComplementedCommutatorProperty_polarizing :
    HasComplementedCommutatorProperty heisenbergPolarizingSubgroup :=
  hasComplementedCommutatorProperty_iff.mpr
    ⟨heisenbergPolarizingSection, isComplementedCommutatorSection_polarizing⟩

/-! ### Central and polarizing unitary characters -/

/-- The central unitary character $\chi_\hbar : Z(H(\mathbb{R})) \to \mathbb{C}$ given on `zAxis`
by $\chi_\hbar(0, 0, z) = \exp(2\pi i \hbar z)$ for Planck parameter $\hbar \in \mathbb{R}$. -/
noncomputable def heisenbergCentralChar (ħ : ℝ) :
    (zAxis : Subgroup (HeisenbergGroup ℝ)) →* ℂ where
  toFun h := Complex.exp (2 * Real.pi * Complex.I * ħ * h.1.z)
  map_one' := by simp
  map_mul' h₁ h₂ := by
    have hx₁ : h₁.1.x = 0 := (mem_zAxis_iff.mp h₁.2).1
    simp only [Subgroup.coe_mul, mul_z, hx₁, zero_mul, add_zero, Complex.ofReal_add]
    rw [← Complex.exp_add]; congr 1; ring
/-- Function-level unfolding of `heisenbergCentralChar`. -/
theorem heisenbergCentralChar_def (ħ : ℝ) :
    (heisenbergCentralChar ħ : ↥(zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ) =
      fun h ↦ Complex.exp (2 * Real.pi * Complex.I * ħ * h.1.z) := by rfl
/-- Pointwise evaluation of `heisenbergCentralChar`. -/
@[simp, grind =]
theorem heisenbergCentralChar_apply (ħ : ℝ) (h : (zAxis : Subgroup (HeisenbergGroup ℝ))) :
    heisenbergCentralChar ħ h = Complex.exp (2 * Real.pi * Complex.I * ħ * h.1.z) := by rfl
/-- For every $\hbar \in \mathbb{R}$, `heisenbergCentralChar ħ` is a continuous unitary character
of `zAxis`. -/
theorem isUnitaryChar_heisenbergCentralChar (ħ : ℝ) :
    IsUnitaryChar (heisenbergCentralChar ħ) := by
  rw [isUnitaryChar_iff]; refine ⟨?_, fun h ↦ ?_⟩
  · change Continuous fun h : (zAxis : Subgroup (HeisenbergGroup ℝ)) ↦
      Complex.exp (2 * Real.pi * Complex.I * ħ * h.1.z)
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_z.comp continuous_subtype_val)))
  · rw [heisenbergCentralChar_apply, show (2 : ℂ) * Real.pi * Complex.I * ħ * h.1.z =
      ((2 * Real.pi * ħ * h.1.z : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

/-- Unitary character $\widetilde{\chi}_\hbar : P \to \mathbb{C}$ on
`heisenbergPolarizingSubgroup` extending `heisenbergCentralChar ħ` via
$(0, y, z) \mapsto \exp(2\pi i \hbar z)$. -/
noncomputable def heisenbergPolarizingChar (ħ : ℝ) : heisenbergPolarizingSubgroup →* ℂ where
  toFun p := Complex.exp (2 * Real.pi * Complex.I * ħ * p.1.z)
  map_one' := by simp
  map_mul' p₁ p₂ := by
    have hx₁ : p₁.1.x = 0 := mem_heisenbergPolarizingSubgroup_iff.mp p₁.2
    simp only [Subgroup.coe_mul, mul_z, hx₁, zero_mul, add_zero, Complex.ofReal_add]
    rw [← Complex.exp_add]; congr 1; ring
/-- Function-level unfolding of `heisenbergPolarizingChar`. -/
theorem heisenbergPolarizingChar_def (ħ : ℝ) :
    (heisenbergPolarizingChar ħ : heisenbergPolarizingSubgroup → ℂ) =
      fun p ↦ Complex.exp (2 * Real.pi * Complex.I * ħ * p.1.z) := by rfl
/-- Pointwise evaluation of `heisenbergPolarizingChar`. -/
@[simp, grind =]
theorem heisenbergPolarizingChar_apply (ħ : ℝ) (p : heisenbergPolarizingSubgroup) :
    heisenbergPolarizingChar ħ p = Complex.exp (2 * Real.pi * Complex.I * ħ * p.1.z) := by rfl
/-- For every $\hbar \in \mathbb{R}$, `heisenbergPolarizingChar ħ` is a continuous unitary
character of `heisenbergPolarizingSubgroup`. -/
theorem isUnitaryChar_heisenbergPolarizingChar (ħ : ℝ) :
    IsUnitaryChar (heisenbergPolarizingChar ħ) := by
  rw [isUnitaryChar_iff]; refine ⟨?_, fun p ↦ ?_⟩
  · change Continuous fun p : heisenbergPolarizingSubgroup ↦
      Complex.exp (2 * Real.pi * Complex.I * ħ * p.1.z)
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_z.comp continuous_subtype_val)))
  · rw [heisenbergPolarizingChar_apply, show (2 : ℂ) * Real.pi * Complex.I * ħ * p.1.z =
      ((2 * Real.pi * ħ * p.1.z : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
/-- Restricting `heisenbergPolarizingChar ħ` to `zAxis` recovers `heisenbergCentralChar ħ`. -/
@[simp] theorem heisenbergPolarizingChar_comp_inclusion_eq (ħ : ℝ) :
    (heisenbergPolarizingChar ħ).comp (Subgroup.inclusion zAxis_le_heisenbergPolarizingSubgroup) =
      heisenbergCentralChar ħ := by ext; rfl

/-! ### Quotient Haar and invariant measures on $H(\mathbb{R}) / Z$ and $H(\mathbb{R}) / P$ -/

/-- Normality of `zAxis` in `HeisenbergGroup ℝ`. -/
scoped instance instNormalHeisenbergZAxis : (zAxis : Subgroup (HeisenbergGroup ℝ)).Normal :=
  isComplementedCommutatorSection_zAxis.normal
/-- Normality of `heisenbergPolarizingSubgroup` in `HeisenbergGroup ℝ`. -/
scoped instance instNormalHeisenbergPolarizingSubgroup : heisenbergPolarizingSubgroup.Normal :=
  isComplementedCommutatorSection_polarizing.normal
/-- Hausdorff property of $H(\mathbb{R}) / Z$. -/
scoped instance instT2SpaceHeisenbergQuotientZAxis :
    T2Space (HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) :=
  t2Space_of_continuous_rightInverse isComplementedCommutatorSection_zAxis.continuous
    isComplementedCommutatorSection_zAxis.rightInverse
/-- Borel $\sigma$-algebra agreement on $H(\mathbb{R}) / Z$. -/
scoped instance instBorelSpaceHeisenbergQuotientZAxis :
    BorelSpace (HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) :=
  borelSpace_of_continuous_rightInverse isComplementedCommutatorSection_zAxis.continuous
    isComplementedCommutatorSection_zAxis.rightInverse
/-- Local compactness of $H(\mathbb{R}) / Z$. -/
scoped instance instLocallyCompactSpaceHeisenbergQuotientZAxis :
    LocallyCompactSpace (HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) :=
  QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
/-- Nontriviality of the Heisenberg phase-space quotient $H(\mathbb{R}) / Z$. -/
scoped instance instNontrivialHeisenbergQuotientZAxis :
    Nontrivial (HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) :=
  ⟨1, QuotientGroup.mk ⟨1, 0, 0⟩, fun h ↦ by
    have hz := mem_zAxis_iff.mp (QuotientGroup.eq.mp h.symm); norm_num at hz⟩
/-- The commutative locally compact quotient $H(\mathbb{R}) / Z$ is unimodular. -/
theorem isUnimodularGroup_heisenbergQuotientZAxis :
    IsUnimodularGroup (HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) :=
  isUnimodularGroup_quotient_of_commutator_le commutator_eq_zAxis.le
/-- Hausdorff property of $H(\mathbb{R}) / P$. -/
scoped instance instT2SpaceHeisenbergQuotientPolarizing :
    T2Space (HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup) :=
  t2Space_of_continuous_rightInverse isComplementedCommutatorSection_polarizing.continuous
    isComplementedCommutatorSection_polarizing.rightInverse
/-- Borel $\sigma$-algebra agreement on $H(\mathbb{R}) / P$. -/
scoped instance instBorelSpaceHeisenbergQuotientPolarizing :
    BorelSpace (HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup) :=
  borelSpace_of_continuous_rightInverse isComplementedCommutatorSection_polarizing.continuous
    isComplementedCommutatorSection_polarizing.rightInverse
/-- Local compactness of $H(\mathbb{R}) / P$. -/
scoped instance instLocallyCompactSpaceHeisenbergQuotientPolarizing :
    LocallyCompactSpace (HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup) :=
  QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace

/-- Canonical phase-space Haar measure on $H(\mathbb{R}) / Z$, obtained as the pushforward of
planar Lebesgue measure along `heisenbergQuotientZAxisHomeomorph.symm`. -/
noncomputable def heisenbergPhaseMeasure :
    Measure (HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) :=
  Measure.map heisenbergQuotientZAxisHomeomorph.symm volume
/-- Definitional unfolding of `heisenbergPhaseMeasure`. -/
theorem heisenbergPhaseMeasure_def :
    heisenbergPhaseMeasure = Measure.map heisenbergQuotientZAxisHomeomorph.symm volume := by rfl
/-- `heisenbergQuotientZAxisMeasurableEquiv.symm` is measure-preserving onto
`heisenbergPhaseMeasure`. -/
theorem measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm :
    MeasurePreserving heisenbergQuotientZAxisMeasurableEquiv.symm volume
      heisenbergPhaseMeasure :=
  ⟨heisenbergQuotientZAxisMeasurableEquiv.symm.measurable, rfl⟩
/-- `heisenbergQuotientZAxisMeasurableEquiv` is measure-preserving from `heisenbergPhaseMeasure`. -/
theorem measurePreserving_heisenbergQuotientZAxisMeasurableEquiv :
    MeasurePreserving heisenbergQuotientZAxisMeasurableEquiv heisenbergPhaseMeasure volume :=
  measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm.symm
    heisenbergQuotientZAxisMeasurableEquiv.symm

/-- Left-multiplication invariance of `heisenbergPhaseMeasure` on $H(\mathbb{R}) / Z$. -/
scoped instance instIsMulLeftInvariantHeisenbergPhaseMeasure :
    heisenbergPhaseMeasure.IsMulLeftInvariant where
  map_mul_left_eq_self q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hmp : MeasurePreserving ((g.x, g.y) + · : ℝ × ℝ → ℝ × ℝ) volume volume := by
      rw [Measure.volume_eq_prod, show ((g.x, g.y) + · : ℝ × ℝ → ℝ × ℝ) =
          Prod.map (g.x + ·) (g.y + ·) by ext <;> rfl]
      exact (measurePreserving_add_left volume g.x).prod (measurePreserving_add_left volume g.y)
    rw [heisenbergPhaseMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
      show ((QuotientGroup.mk g * ·) : _ → _) ∘ heisenbergQuotientZAxisHomeomorph.symm =
        heisenbergQuotientZAxisHomeomorph.symm ∘ ((g.x, g.y) + ·) by
        ext ⟨u, v⟩; exact QuotientGroup.eq.mpr (mem_zAxis_iff.mpr (by simp)),
      ← Measure.map_map (by fun_prop) (by fun_prop), hmp.map_eq]
/-- Regularity of `heisenbergPhaseMeasure` on $H(\mathbb{R}) / Z$. -/
scoped instance instRegularHeisenbergPhaseMeasure : heisenbergPhaseMeasure.Regular :=
  Measure.Regular.map heisenbergQuotientZAxisHomeomorph.symm
/-- `heisenbergPhaseMeasure` is a Haar measure on $H(\mathbb{R}) / Z$. -/
scoped instance instIsHaarMeasureHeisenbergPhaseMeasure :
    heisenbergPhaseMeasure.IsHaarMeasure where
  lt_top_of_isCompact :=
    (Measure.IsFiniteMeasureOnCompacts.map _
      heisenbergQuotientZAxisHomeomorph.symm).lt_top_of_isCompact
  open_pos :=
    (heisenbergQuotientZAxisHomeomorph.symm.continuous.isOpenPosMeasure_map
      heisenbergQuotientZAxisHomeomorph.symm.surjective).open_pos
/-- The phase space $H(\mathbb{R}) / Z \cong \mathbb{R}^2$ has infinite Haar measure. -/
theorem heisenbergPhaseMeasure_univ : heisenbergPhaseMeasure univ = ∞ := by
  rw [heisenbergPhaseMeasure_def,
    Measure.map_apply heisenbergQuotientZAxisHomeomorph.symm.continuous.measurable
      MeasurableSet.univ,
    preimage_univ, ← univ_prod_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_univ,
    ENNReal.top_mul ENNReal.top_ne_zero]

/-- Canonical $H(\mathbb{R})$-invariant measure on $H(\mathbb{R}) / P$, obtained as the
pushforward of one-dimensional Lebesgue measure along
`heisenbergQuotientPolarizingHomeomorph.symm`. -/
noncomputable def heisenbergPolarizingMeasure :
    Measure (HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup) :=
  Measure.map heisenbergQuotientPolarizingHomeomorph.symm volume
/-- Definitional unfolding of `heisenbergPolarizingMeasure`. -/
theorem heisenbergPolarizingMeasure_def :
    heisenbergPolarizingMeasure =
      Measure.map heisenbergQuotientPolarizingHomeomorph.symm volume := by rfl
/-- `heisenbergQuotientPolarizingMeasurableEquiv.symm` is measure-preserving onto
`heisenbergPolarizingMeasure`. -/
theorem measurePreserving_heisenbergQuotientPolarizingMeasurableEquiv_symm :
    MeasurePreserving heisenbergQuotientPolarizingMeasurableEquiv.symm volume
      heisenbergPolarizingMeasure :=
  ⟨heisenbergQuotientPolarizingMeasurableEquiv.symm.measurable, rfl⟩
/-- `heisenbergQuotientPolarizingMeasurableEquiv` is measure-preserving from
`heisenbergPolarizingMeasure`. -/
theorem measurePreserving_heisenbergQuotientPolarizingMeasurableEquiv :
    MeasurePreserving heisenbergQuotientPolarizingMeasurableEquiv
      heisenbergPolarizingMeasure volume :=
  measurePreserving_heisenbergQuotientPolarizingMeasurableEquiv_symm.symm
    heisenbergQuotientPolarizingMeasurableEquiv.symm
/-- Left-multiplication invariance of `heisenbergPolarizingMeasure` on $H(\mathbb{R}) / P$. -/
scoped instance instIsMulLeftInvariantHeisenbergPolarizingMeasure :
    heisenbergPolarizingMeasure.IsMulLeftInvariant where
  map_mul_left_eq_self q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [heisenbergPolarizingMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
      show ((QuotientGroup.mk g * ·) : _ → _) ∘ heisenbergQuotientPolarizingHomeomorph.symm =
        heisenbergQuotientPolarizingHomeomorph.symm ∘ (g.x + ·) by
        ext t; exact QuotientGroup.eq.mpr (mem_heisenbergPolarizingSubgroup_iff.mpr (by simp)),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_add_left volume g.x).map_eq]
/-- Regularity of `heisenbergPolarizingMeasure` on $H(\mathbb{R}) / P$. -/
scoped instance instRegularHeisenbergPolarizingMeasure : heisenbergPolarizingMeasure.Regular :=
  Measure.Regular.map heisenbergQuotientPolarizingHomeomorph.symm
/-- `heisenbergPolarizingMeasure` is a Haar measure on $H(\mathbb{R}) / P$. -/
scoped instance instIsHaarMeasureHeisenbergPolarizingMeasure :
    heisenbergPolarizingMeasure.IsHaarMeasure where
  lt_top_of_isCompact :=
    (Measure.IsFiniteMeasureOnCompacts.map _
      heisenbergQuotientPolarizingHomeomorph.symm).lt_top_of_isCompact
  open_pos :=
    (heisenbergQuotientPolarizingHomeomorph.symm.continuous.isOpenPosMeasure_map
      heisenbergQuotientPolarizingHomeomorph.symm.surjective).open_pos

/-! ### Howe's symplectic Fourier isotropic symbol and central-induction reducibility -/

/-- Explicit formula for the coset conjugation defect on $H(\mathbb{R}) / Z$:
$h(q, g) = (0, 0, g_x v - u g_y)$ for $(u, v) = \mathrm{heisenbergQuotientZAxisHomeomorph}(q)$. -/
theorem conjCosetDefect_zAxis
    (q : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) (g : HeisenbergGroup ℝ) :
    (conjCosetDefect isComplementedCommutatorSection_zAxis q g : HeisenbergGroup ℝ) =
      ⟨0, 0, g.x * (heisenbergQuotientZAxisHomeomorph q).2 -
        (heisenbergQuotientZAxisHomeomorph q).1 * g.y⟩ := by
  rw [coe_conjCosetDefect, heisenbergZAxisSection_def]; ext <;> simp; ring
/-- Explicit symplectic pairing formula for `conjCosetDefect` on `zAxis` at a coset `⟦a⟧`. -/
@[grind =] theorem conjCosetDefect_zAxis_mk (a g : HeisenbergGroup ℝ) :
    (conjCosetDefect isComplementedCommutatorSection_zAxis (QuotientGroup.mk a) g :
      HeisenbergGroup ℝ) = ⟨0, 0, g.x * a.y - a.x * g.y⟩ :=
  conjCosetDefect_zAxis (QuotientGroup.mk a) g

/-- **Howe's isotropic symbol formula**: on the real Heisenberg group, the generalized isotropic
transform $\wideparen{k}(g)$ over $H(\mathbb{R}) / Z$ with respect to `heisenbergPhaseMeasure`
and `heisenbergCentralChar ħ` equals the symplectic Fourier integral on
$\mathbb{R} \times \mathbb{R}$: $\wideparen{k}(g) = \int_{\mathbb{R} \times \mathbb{R}}
k([(u, v, 0)]) e^{2\pi i \hbar (g_x v - u g_y)}\, du\, dv$. -/
theorem parenTransform_zAxis_eq_symplecticFourier (ħ : ℝ)
    (k : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ)
    (g : HeisenbergGroup ℝ) :
    parenTransform isComplementedCommutatorSection_zAxis (heisenbergCentralChar ħ)
      heisenbergPhaseMeasure k g =
      ∫ p : ℝ × ℝ, k (heisenbergQuotientZAxisHomeomorph.symm p) *
        Complex.exp (2 * Real.pi * Complex.I * ħ * (g.x * p.2 - p.1 * g.y)) := by
  rw [parenTransform_apply, heisenbergPhaseMeasure_def,
    ← coe_heisenbergQuotientZAxisMeasurableEquiv_symm,
    heisenbergQuotientZAxisMeasurableEquiv.symm.measurableEmbedding.integral_map]
  congr 1 with p
  rw [coe_heisenbergQuotientZAxisMeasurableEquiv_symm, heisenbergCentralChar_apply,
    heisenbergQuotientZAxisHomeomorph_symm_apply, conjCosetDefect_zAxis_mk]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]
/-- Coordinate specialization of Howe's isotropic symbol formula for a planar kernel
$K : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ pulled back along
`heisenbergQuotientZAxisHomeomorph`. -/
theorem parenTransform_zAxis_comp_eq_symplecticFourier (ħ : ℝ) (K : ℝ × ℝ → ℂ)
    (g : HeisenbergGroup ℝ) :
    parenTransform isComplementedCommutatorSection_zAxis (heisenbergCentralChar ħ)
      heisenbergPhaseMeasure (K ∘ heisenbergQuotientZAxisHomeomorph) g =
      ∫ p : ℝ × ℝ, K p *
        Complex.exp (2 * Real.pi * Complex.I * ħ * (g.x * p.2 - p.1 * g.y)) := by
  rw [parenTransform_zAxis_eq_symplecticFourier]; rfl
/-- On $H(\mathbb{R}) / Z$, the generalized isotropic transform $\wideparen{k}(g)$ depends only on
the horizontal phase-space projection $(g_x, g_y)$ and is independent of $g_z$. -/
theorem parenTransform_zAxis_eq_of_xy_eq (ħ : ℝ)
    (ν : Measure (HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))))
    (k : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ)
    {g₁ g₂ : HeisenbergGroup ℝ} (hx : g₁.x = g₂.x) (hy : g₁.y = g₂.y) :
    parenTransform isComplementedCommutatorSection_zAxis (heisenbergCentralChar ħ) ν k g₁ =
    parenTransform isComplementedCommutatorSection_zAxis (heisenbergCentralChar ħ) ν k g₂ := by
  simp only [parenTransform_apply]; congr 1 with q; congr 2
  exact Subtype.ext (by rw [conjCosetDefect_zAxis, conjCosetDefect_zAxis, hx, hy])

/-- Conjugation invariance of `heisenbergCentralChar ħ` under `HeisenbergGroup ℝ`. -/
theorem heisenbergCentralChar_conj (ħ : ℝ) (g : HeisenbergGroup ℝ)
    (z : (zAxis : Subgroup (HeisenbergGroup ℝ))) :
    heisenbergCentralChar ħ
      ⟨g * (z : HeisenbergGroup ℝ) * g⁻¹, instNormalHeisenbergZAxis.conj_mem z z.2 g⟩ =
      heisenbergCentralChar ħ z := by
  congr 1; apply Subtype.ext; dsimp only
  rw [Subgroup.mem_center_iff.mp (zAxis_le_center z.2) g]; group

/-- Inducing `heisenbergCentralChar ħ` directly from the central subgroup `zAxis` yields a
reducible unitary representation of `HeisenbergGroup ℝ` on `Lp ℂ 2 heisenbergPhaseMeasure` for
every $\hbar \in \mathbb{R}$. -/
theorem not_isIrreducibleUnitary_kirillovInducedRep_zAxis (ħ : ℝ) :
    ¬ (kirillovInducedRep isComplementedCommutatorSection_zAxis.continuous
      isComplementedCommutatorSection_zAxis.rightInverse (isUnitaryChar_heisenbergCentralChar ħ)
      heisenbergPhaseMeasure).IsIrreducibleUnitary :=
  not_isIrreducibleUnitary_kirillovInducedRep isComplementedCommutatorSection_zAxis.continuous
    isComplementedCommutatorSection_zAxis.rightInverse (isUnitaryChar_heisenbergCentralChar ħ)
    (heisenbergCentralChar_conj ħ) heisenbergPhaseMeasure
    isUnimodularGroup_heisenbergQuotientZAxis

end Papers.arxiv_1307_3882
