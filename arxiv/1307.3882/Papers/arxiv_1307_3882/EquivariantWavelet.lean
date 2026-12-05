module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.KirillovInduced
public import Papers.arxiv_1307_3882.WaveletTransform

/-!
# Modulo-Subgroup Regular Representations and Equivariant Wavelets

This module formalizes subgroup-equivariant wavelets, automatic conjugation invariance of scalar
characters on normal subgroups, modulo-$Z_0$ right and conjugation regular representations
($\Lambda_{\chi_0} \otimes R_{\chi_0}$), and reducibility of normal-subgroup induced
representations, from Sections 2–3 of Vladimir V. Kisil, *"Boundedness of Relative Convolutions on
Nilpotent Lie Groups"* (`arXiv:1307.3882v1`), under standard Lean axioms:

1. **Equivariant wavelets and conjugation invariance**: `instSMulInvariantMeasureQuotientGroup` and
   `isMulLeftInvariant_of_smulInvariantMeasure` relate coset and group left-invariance on $G / N$;
   `waveletTransformBCF_mul_right_of_scalar` proves $[\mathcal{W}_\phi v](g z) = \chi_0(z)
   [\mathcal{W}_\phi v](g)$, and `conj_char_eq_of_scalar_action` shows $\chi_0$ is
   $G$-conjugation-invariant on any normal subgroup $Z_0 \trianglelefteq G$.
2. **Modulo-$Z_0$ regular representations**: `rightSectionCocycle` and `rightSectionCocycleMulIso`
   construct the unitary strongly continuous representations `modRightRegularRep` ($R_{\chi_0}$)
   and `modConjRegularRep` ($\Lambda_{\chi_0} \otimes R_{\chi_0}$) on $L^2(G / Z_0, \mu_0)$, with
   commutation `kirillovInducedRep_comp_modRightRegularRep`.
3. **Reducibility over nontrivial normal quotients**: `not_isIrreducibleUnitary_kirillovInducedRep`
   proves that $\Lambda_{\chi_0}$ on $L^2(G / Z_0, \mu_0)$ is reducible whenever $G / Z_0$ is
   nontrivial Hausdorff unimodular and $\chi_0$ is $G$-conjugation-invariant.

## Main declarations

* `instSMulInvariantMeasureQuotientGroup`, `isMulLeftInvariant_of_smulInvariantMeasure`,
  `isUnitaryChar_comp_inclusion`, `waveletTransformBCF_mul_right_of_scalar`,
  `conj_char_eq_of_scalar_action`, `conj_char_eq_of_isIrreducibleUnitary`.
* `rightSectionCocycle`, `section_mul_rightSectionCocycle_eq`, `char_rightSectionCocycle_mul`,
  `continuous_rightSectionCocycle`, `conjSectionCocycle_mem`, `rightSectionCocycleMulIso`.
* `modRightRegularRep`, `kirillovInducedRep_comp_modRightRegularRep`, `modConjRegularRep`,
  `not_isIrreducibleUnitary_kirillovInducedRep`.

## Source correspondence

* Section 2 (lines 264–282 of `nilpotent-boundedness-howe.tex`) & Section 3, Proposition 3
  (Eq. (12), lines 364–397): `waveletTransformBCF_mul_right_of_scalar`,
  `conj_char_eq_of_scalar_action`, `rightSectionCocycle`, `modRightRegularRep`,
  `kirillovInducedRep_comp_modRightRegularRep`, `modConjRegularRep`.

## Formalization notes

* Section 3, Proposition 3 (`arXiv:1307.3882v1`, lines 364–370): inducing directly from a normal
  subgroup $Z_0 \trianglelefteq G$ with nontrivial unimodular quotient $G / Z_0$ and
  $G$-conjugation-invariant $\chi_0$ is reducible (`not_isIrreducibleUnitary_kirillovInducedRep`);
  irreducible representations arise from polarizing subgroups $P \ge Z_0$ and are square-integrable
  modulo $Z_0$ (see `Papers/arxiv-1307.3882/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation DomMulAct Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate commutatorElement ENNReal InnerProductSpace
  NNReal

/-- On a quotient group `G ⧸ N` by a normal subgroup `N`, any left-multiplication-invariant measure
is invariant under the left coset action of `G`. -/
scoped instance instSMulInvariantMeasureQuotientGroup {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {N : Subgroup G} [N.Normal] (μ : Measure (G ⧸ N)) [μ.IsMulLeftInvariant] :
    SMulInvariantMeasure G (G ⧸ N) μ :=
  ⟨fun g s hs ↦ by
    have hfun : (g • · : G ⧸ N → G ⧸ N) = ((g : G ⧸ N) * ·) := by
      ext q; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q; rfl
    have hm : Measurable ((g : G ⧸ N) * · : G ⧸ N → G ⧸ N) :=
      hfun ▸ QuotientGroup.measurable_const_smul_quotient g
    rw [hfun, ← Measure.map_apply hm hs, map_mul_left_eq_self]⟩

/-- Conversely, when `N` is normal in `G`, any `G`-invariant measure on `G ⧸ N` is left-invariant
under quotient group multiplication. -/
theorem isMulLeftInvariant_of_smulInvariantMeasure {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {N : Subgroup G} [N.Normal] (μ : Measure (G ⧸ N))
    [SMulInvariantMeasure G (G ⧸ N) μ] : μ.IsMulLeftInvariant :=
  ⟨fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hfun : ((g : G ⧸ N) * · : G ⧸ N → G ⧸ N) = (g • ·) := by
      ext x; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; rfl
    rw [hfun]
    exact Measure.ext fun s hs ↦ by
      rw [Measure.map_apply (QuotientGroup.measurable_const_smul_quotient g) hs,
        SMulInvariantMeasure.measure_preimage_smul g hs]⟩

/-! ### Equivariant wavelets and conjugation-invariant characters -/

section EquivariantWaveletBCF

/-- Restricting a continuous unitary character along a subgroup inclusion yields a continuous
unitary character. -/
theorem isUnitaryChar_comp_inclusion {G : Type*} [Group G] [TopologicalSpace G]
    {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) {χ : H₂ →* ℂ} (hχ : IsUnitaryChar χ) :
    IsUnitaryChar (χ.comp (Subgroup.inclusion h)) := by
  rw [isUnitaryChar_iff] at hχ ⊢
  exact ⟨hχ.1.comp (continuous_subtype_val.subtype_mk _), fun z ↦ hχ.2 (Subgroup.inclusion h z)⟩

/-- **Right equivariance of the wavelet transform**: when `ρ` acts on a subgroup `Z₀` by the scalar
`star ∘ χ₀`, every wavelet matrix coefficient satisfies `[W_φ v](g * z) = χ₀ z * [W_φ v](g)`. -/
theorem waveletTransformBCF_mul_right_of_scalar {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) {Z₀ : Subgroup G} {χ₀ : Z₀ →* ℂ}
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    (φ v : V) (g : G) (z : Z₀) :
    waveletTransformBCF ρ hρ hcont φ v (g * z) = χ₀ z * waveletTransformBCF ρ hρ hcont φ v g := by
  rw [waveletTransformBCF_apply, waveletTransformBCF_apply, map_mul, mul_apply_eq_comp, hρ_Z z,
    _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, inner_smul_left,
    RCLike.star_def, starRingEnd_self_apply]

/-- **Automatic conjugation invariance of central/normal scalar characters**: if a representation
`ρ` on a nontrivial space `V` acts on a normal subgroup `Z₀` via `z ↦ star (χ₀ z) • id`, then `χ₀`
is `G`-conjugation-invariant. -/
theorem conj_char_eq_of_scalar_action {G V : Type*} [Group G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [Nontrivial V] (ρ : ContRepresentation ℂ G V)
    {Z₀ : Subgroup G} [hN : Z₀.Normal] {χ₀ : Z₀ →* ℂ}
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V) (g : G) (z : Z₀) :
    χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hgv₀ : ρ g v₀ ≠ 0 := fun h0 ↦ hv₀ <| by
    have h1 : ρ g⁻¹ (ρ g v₀) = v₀ := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [h0, map_zero] at h1; exact h1.symm
  let z' : Z₀ := ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩
  have hz'g : (z' : G) * g = g * (z : G) := by dsimp only [z']; group
  have hact : ρ z' (ρ g v₀) = ρ g (ρ z v₀) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hz'g]
  rw [hρ_Z z', hρ_Z z, _root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, map_smul] at hact
  have hsub : (star (χ₀ z') - star (χ₀ z)) • ρ g v₀ = 0 := by rw [sub_smul, hact, sub_self]
  exact star_injective (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hgv₀))

/-- Irreducible-unitary specialization of `conj_char_eq_of_scalar_action`. -/
theorem conj_char_eq_of_isIrreducibleUnitary {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ρ : ContRepresentation ℂ G V}
    (hirr : ρ.IsIrreducibleUnitary) {Z₀ : Subgroup G} [hN : Z₀.Normal] {χ₀ : Z₀ →* ℂ}
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V) (g : G) (z : Z₀) :
    χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z :=
  have := ((isIrreducibleUnitary_iff ρ).mp hirr).1; conj_char_eq_of_scalar_action ρ hρ_Z g z

end EquivariantWaveletBCF

/-! ### Modulo-`Z₀` right and conjugation regular representations -/

section ModRegularReps
section RightSectionCocycle

variable {G : Type*} [Group G] {Z₀ : Subgroup G} [hN : Z₀.Normal] {s₀ : G ⧸ Z₀ → G}

/-- For a right inverse `s₀ : G ⧸ Z₀ → G` to `QuotientGroup.mk` on a normal subgroup `Z₀`,
`(s₀ (q * (g : G ⧸ Z₀)))⁻¹ * (s₀ q * g) ∈ Z₀` for all `g : G` and `q : G ⧸ Z₀`. -/
theorem rightSectionCocycle_mem (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    (g : G) (q : G ⧸ Z₀) : (s₀ (q * (g : G ⧸ Z₀)))⁻¹ * (s₀ q * g) ∈ Z₀ :=
  QuotientGroup.eq.mp (by rw [hs₀_inv, QuotientGroup.mk_mul, hs₀_inv])

/-- **Right-coset section cocycle** `r(g, q) = (s₀ (q * (g : G ⧸ Z₀)))⁻¹ * (s₀ q * g) ∈ Z₀`
associated to a right inverse `s₀ : G ⧸ Z₀ → G` on a normal subgroup `Z₀`. -/
def rightSectionCocycle (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    (g : G) (q : G ⧸ Z₀) : Z₀ :=
  ⟨(s₀ (q * (g : G ⧸ Z₀)))⁻¹ * (s₀ q * g), rightSectionCocycle_mem hs₀_inv g q⟩

/-- Subtype unfolding of `rightSectionCocycle`. -/
theorem rightSectionCocycle_def (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    (g : G) (q : G ⧸ Z₀) : rightSectionCocycle hs₀_inv g q =
      ⟨(s₀ (q * (g : G ⧸ Z₀)))⁻¹ * (s₀ q * g), rightSectionCocycle_mem hs₀_inv g q⟩ := by rfl

/-- Coercion of `rightSectionCocycle` to the ambient group `G`. -/
@[simp, grind =]
theorem coe_rightSectionCocycle (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    (g : G) (q : G ⧸ Z₀) :
    (rightSectionCocycle hs₀_inv g q : G) = (s₀ (q * (g : G ⧸ Z₀)))⁻¹ * (s₀ q * g) := by rfl

/-- Right-multiplication section factorization
`s₀ (q * (g : G ⧸ Z₀)) * (rightSectionCocycle hs₀_inv g q : G) = s₀ q * g`. -/
theorem section_mul_rightSectionCocycle_eq
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) (g : G) (q : G ⧸ Z₀) :
    s₀ (q * (g : G ⧸ Z₀)) * (rightSectionCocycle hs₀_inv g q : G) = s₀ q * g := by
  rw [coe_rightSectionCocycle]; group

/-- Evaluating `rightSectionCocycle` at `1 : G` yields `1 : Z₀`. -/
@[simp]
theorem rightSectionCocycle_one (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    (q : G ⧸ Z₀) : rightSectionCocycle hs₀_inv 1 q = 1 := by ext; simp

/-- **Character cocycle law for `rightSectionCocycle`**: when `χ₀ : Z₀ →* ℂ` is
`G`-conjugation-invariant, `χ₀ (rightSectionCocycle hs₀_inv (g₁ * g₂) q) =
  χ₀ (rightSectionCocycle hs₀_inv g₁ q) * χ₀ (rightSectionCocycle hs₀_inv g₂ (q * g₁))`. -/
theorem char_rightSectionCocycle_mul
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (g₁ g₂ : G) (q : G ⧸ Z₀) :
    χ₀ (rightSectionCocycle hs₀_inv (g₁ * g₂) q) =
      χ₀ (rightSectionCocycle hs₀_inv g₁ q) *
        χ₀ (rightSectionCocycle hs₀_inv g₂ (q * (g₁ : G ⧸ Z₀))) := by
  let r₁ := rightSectionCocycle hs₀_inv g₁ q
  let r₂ := rightSectionCocycle hs₀_inv g₂ (q * (g₁ : G ⧸ Z₀))
  let r₁_conj : Z₀ := ⟨g₂⁻¹ * (r₁ : G) * (g₂⁻¹)⁻¹, hN.conj_mem r₁ r₁.2 g₂⁻¹⟩
  have hprod : rightSectionCocycle hs₀_inv (g₁ * g₂) q = r₂ * r₁_conj := by
    ext
    simp only [coe_rightSectionCocycle, Subgroup.coe_mul, r₁, r₂, r₁_conj, QuotientGroup.mk_mul,
      ← mul_assoc q]
    have h₁ := (section_mul_rightSectionCocycle_eq hs₀_inv g₁ q).symm
    calc
      (s₀ (q * (g₁ : G ⧸ Z₀) * (g₂ : G ⧸ Z₀)))⁻¹ * (s₀ q * (g₁ * g₂))
          = (s₀ (q * (g₁ : G ⧸ Z₀) * (g₂ : G ⧸ Z₀)))⁻¹ * ((s₀ q * g₁) * g₂) := by group
      _ = (s₀ (q * (g₁ : G ⧸ Z₀) * (g₂ : G ⧸ Z₀)))⁻¹ *
            ((s₀ (q * (g₁ : G ⧸ Z₀)) * (rightSectionCocycle hs₀_inv g₁ q : G)) * g₂) := by rw [h₁]
      _ = ((s₀ (q * (g₁ : G ⧸ Z₀) * (g₂ : G ⧸ Z₀)))⁻¹ * (s₀ (q * (g₁ : G ⧸ Z₀)) * g₂)) *
            (g₂⁻¹ * (rightSectionCocycle hs₀_inv g₁ q : G) * (g₂⁻¹)⁻¹) := by group
  rw [hprod, map_mul, hχ₀_conj g₂⁻¹ r₁, mul_comm]

/-- Joint continuity of `(g, q) ↦ rightSectionCocycle hs₀_inv g q` on `G × (G ⧸ Z₀)`. -/
@[continuity, fun_prop]
theorem continuous_rightSectionCocycle [TopologicalSpace G] [IsTopologicalGroup G]
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) :
    Continuous fun p : G × (G ⧸ Z₀) ↦ rightSectionCocycle hs₀_inv p.1 p.2 :=
  Continuous.subtype_mk
    ((hs₀_cont.comp (continuous_snd.mul (QuotientGroup.continuous_mk.comp continuous_fst))).inv.mul
      ((hs₀_cont.comp continuous_snd).mul continuous_fst)) _

/-- Two-sided conjugation defect membership `(s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ *
(g₁⁻¹ * s₀ q * g₂) ∈ Z₀` for any right inverse `s₀` on a normal subgroup `Z₀`. -/
theorem conjSectionCocycle_mem (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    (g₁ g₂ : G) (q : G ⧸ Z₀) :
    (s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * (g₁⁻¹ * s₀ q * g₂) ∈ Z₀ :=
  QuotientGroup.eq.mp (by rw [hs₀_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, hs₀_inv])

private theorem char_mackey_mul_rightSectionCocycle
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (g₁ g₂ : G) (q : G ⧸ Z₀) :
    χ₀ (mackeyCocycle hs₀_inv g₁ q) * χ₀ (rightSectionCocycle hs₀_inv g₂ (g₁⁻¹ • q)) =
      χ₀ ⟨(s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * (g₁⁻¹ * s₀ q * g₂),
        conjSectionCocycle_mem hs₀_inv g₁ g₂ q⟩ ∧
    χ₀ (rightSectionCocycle hs₀_inv g₂ q) *
        χ₀ (mackeyCocycle hs₀_inv g₁ (q * (g₂ : G ⧸ Z₀))) =
      χ₀ ⟨(s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * (g₁⁻¹ * s₀ q * g₂),
        conjSectionCocycle_mem hs₀_inv g₁ g₂ q⟩ := by
  have hsmul₁ : g₁⁻¹ • q = (g₁ : G ⧸ Z₀)⁻¹ * q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q; rfl
  have hsmul₂ : g₁⁻¹ • (q * (g₂ : G ⧸ Z₀)) = (g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀) := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (g₁⁻¹ * (a * g₂)) = _; simp [QuotientGroup.mk_mul, mul_assoc]
  let m₁ := mackeyCocycle hs₀_inv g₁ q
  let m₁_conj : Z₀ := ⟨g₂⁻¹ * (m₁ : G) * (g₂⁻¹)⁻¹, hN.conj_mem m₁ m₁.2 g₂⁻¹⟩
  let c₁₂ : Z₀ := ⟨(s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * (g₁⁻¹ * s₀ q * g₂),
    conjSectionCocycle_mem hs₀_inv g₁ g₂ q⟩
  have hL : c₁₂ = rightSectionCocycle hs₀_inv g₂ (g₁⁻¹ • q) * m₁_conj := by
    ext
    simp only [c₁₂, m₁_conj, m₁, Subgroup.coe_mul, coe_rightSectionCocycle, coe_mackeyCocycle,
      hsmul₁]
    have hm := inv_mul_section_eq_mul_mackeyCocycle hs₀_inv g₁ q
    rw [hsmul₁] at hm
    calc
      (s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * (g₁⁻¹ * s₀ q * g₂)
          = (s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * ((g₁⁻¹ * s₀ q) * g₂) := by group
      _ = (s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ *
            ((s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q) * (mackeyCocycle hs₀_inv g₁ q : G)) * g₂) := by rw [hm]
      _ = ((s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * (s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q) * g₂)) *
            (g₂⁻¹ * ((s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q))⁻¹ * (g₁⁻¹ * s₀ q)) * (g₂⁻¹)⁻¹) := by
          rw [coe_mackeyCocycle, hsmul₁]; group
  have hR : c₁₂ = mackeyCocycle hs₀_inv g₁ (q * (g₂ : G ⧸ Z₀)) *
      rightSectionCocycle hs₀_inv g₂ q := by
    ext
    simp only [c₁₂, Subgroup.coe_mul, coe_mackeyCocycle, coe_rightSectionCocycle, hsmul₂]
    have hr := (section_mul_rightSectionCocycle_eq hs₀_inv g₂ q).symm
    calc
      (s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * (g₁⁻¹ * s₀ q * g₂)
          = (s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * (g₁⁻¹ * (s₀ q * g₂)) := by group
      _ = (s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ *
            (g₁⁻¹ * (s₀ (q * (g₂ : G ⧸ Z₀)) * (rightSectionCocycle hs₀_inv g₂ q : G))) := by rw [hr]
      _ = ((s₀ ((g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀)))⁻¹ * (g₁⁻¹ * s₀ (q * (g₂ : G ⧸ Z₀)))) *
            ((s₀ (q * (g₂ : G ⧸ Z₀)))⁻¹ * (s₀ q * g₂)) := by
          rw [coe_rightSectionCocycle]; group
  refine ⟨?_, ?_⟩
  · change _ = χ₀ c₁₂; rw [hL, map_mul, hχ₀_conj g₂⁻¹ m₁, mul_comm]
  · change _ = χ₀ c₁₂; rw [hR, map_mul, mul_comm]

end RightSectionCocycle

section ModRightAndConjDef

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {Z₀ : Subgroup G} [hN : Z₀.Normal] {s₀ : G ⧸ Z₀ → G}

private theorem memLp_rightSectionCocycle_mul (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (μ₀ : Measure (G ⧸ Z₀)) (g : G) (η : Lp ℂ 2 μ₀) :
    MemLp (fun q ↦ χ₀ (rightSectionCocycle hs₀_inv g q) * η q) 2 μ₀ := by
  obtain ⟨hχ₀_cont, hχ₀_norm⟩ := (isUnitaryChar_iff χ₀).mp hχ₀
  have hψ_cont : Continuous fun q : G ⧸ Z₀ ↦ χ₀ (rightSectionCocycle hs₀_inv g q) :=
    hχ₀_cont.comp ((continuous_rightSectionCocycle hs₀_cont hs₀_inv).comp
      (continuous_const.prodMk continuous_id))
  exact (Lp.memLp η).norm.mono' (hψ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable η))
    (Filter.Eventually.of_forall fun q ↦ by rw [norm_mul, hχ₀_norm, one_mul])

/-- Isometric multiplication on `Lp ℂ 2 μ₀` by `q ↦ χ₀ (rightSectionCocycle hs₀_inv g q)`. -/
noncomputable def rightSectionCocycleMulIso (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (μ₀ : Measure (G ⧸ Z₀)) (g : G) :
    Lp ℂ 2 μ₀ →ₗᵢ[ℂ] Lp ℂ 2 μ₀ where
  toFun η := (memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η).toLp
    (fun q ↦ χ₀ (rightSectionCocycle hs₀_inv g q) * η q)
  map_add' η₁ η₂ := Lp.ext <| by
    filter_upwards [(memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g (η₁ + η₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η₁).toLp _)
        ((memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η₂).toLp _),
      (memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η₁).coeFn_toLp,
      (memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η₂).coeFn_toLp,
      Lp.coeFn_add η₁ η₂] with q h₁₂ hadd h₁ h₂ hη
    rw [h₁₂, hadd, Pi.add_apply, h₁, h₂, hη, Pi.add_apply, mul_add]
  map_smul' c η := Lp.ext <| by
    filter_upwards [(memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g (c • η)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η).toLp _),
      (memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η).coeFn_toLp,
      Lp.coeFn_smul c η] with q hc hsmul h₁ hη
    rw [hc, RingHom.id_apply, hsmul, Pi.smul_apply, h₁, hη, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  norm_map' η := by
    obtain ⟨_, hχ₀_norm⟩ := (isUnitaryChar_iff χ₀).mp hχ₀
    change ‖(memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η).toLp _‖ = ‖η‖
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable η) ?_
    filter_upwards [(memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η).coeFn_toLp]
      with q hq
    rw [hq, norm_mul, hχ₀_norm, one_mul]

/-- Characterization of `rightSectionCocycleMulIso` as the `MemLp.toLp` lift of pointwise
multiplication by `q ↦ χ₀ (rightSectionCocycle hs₀_inv g q)`. -/
theorem rightSectionCocycleMulIso_def (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (μ₀ : Measure (G ⧸ Z₀)) (g : G) (η : Lp ℂ 2 μ₀) :
    ∃ hmem : MemLp (fun q ↦ χ₀ (rightSectionCocycle hs₀_inv g q) * η q) 2 μ₀,
      rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g η =
        hmem.toLp (fun q ↦ χ₀ (rightSectionCocycle hs₀_inv g q) * η q) :=
  ⟨memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η, rfl⟩

/-- Almost-everywhere evaluation of `rightSectionCocycleMulIso`. -/
theorem coeFn_rightSectionCocycleMulIso (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (μ₀ : Measure (G ⧸ Z₀)) (g : G) (η : Lp ℂ 2 μ₀) :
    (rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g η : G ⧸ Z₀ → ℂ) =ᵐ[μ₀]
      fun q ↦ χ₀ (rightSectionCocycle hs₀_inv g q) * η q :=
  (memLp_rightSectionCocycle_mul hs₀_cont hs₀_inv hχ₀ μ₀ g η).coeFn_toLp

private theorem tendsto_rightSectionCocycleMulIso_one [R1Space G] (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (μ₀ : Measure (G ⧸ Z₀)) [μ₀.InnerRegularCompactLTTop]
    (ξ : Lp ℂ 2 μ₀) :
    Tendsto (fun g : G ↦ rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g ξ) (𝓝 1) (𝓝 ξ) := by
  have : R1Space (G ⧸ Z₀) := r1Space_of_continuous_rightInverse hs₀_cont hs₀_inv
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  obtain ⟨hχ₀_cont, _⟩ := (isUnitaryChar_iff χ₀).mp hχ₀
  let M := rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀
  have hP_closed : IsClosed {η : Lp ℂ 2 μ₀ | Tendsto (fun g : G ↦ M g η) (𝓝 1) (𝓝 η)} := by
    refine closure_subset_iff_isClosed.mp fun η hη ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨η', hPη', hdist⟩ := Metric.mem_closure_iff.mp hη (ε / 3) (by positivity)
    rw [dist_eq_norm] at hdist
    filter_upwards [Metric.tendsto_nhds.mp hPη' (ε / 3) (by positivity)] with g hg
    rw [dist_eq_norm] at hg ⊢
    have hsplit : M g η - η = M g (η - η') + (M g η' - η') + (η' - η) := by rw [map_sub]; abel
    have htri := (norm_add_le (M g (η - η') + (M g η' - η')) (η' - η)).trans
      (add_le_add (norm_add_le (M g (η - η')) (M g η' - η')) le_rfl)
    rw [← hsplit, (M g).norm_map, norm_sub_rev η' η] at htri; linarith
  have hK_lim (c : ℂ) {K : Set (G ⧸ Z₀)} (hKc : IsCompact K) (hKm : MeasurableSet K)
      (hμK : μ₀ K ≠ ∞) : Tendsto (fun g : G ↦ M g (indicatorConstLp 2 hKm hμK c)) (𝓝 1)
        (𝓝 (indicatorConstLp 2 hKm hμK c)) := by
    obtain ⟨fK, hfK_def⟩ : ∃ f : Lp ℂ 2 μ₀, f = indicatorConstLp 2 hKm hμK c := ⟨_, rfl⟩
    rw [← hfK_def]; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    by_cases h0 : ‖fK‖ = 0
    · exact Filter.Eventually.of_forall fun g ↦ by
        rw [norm_eq_zero.mp h0, map_zero, dist_self]; exact hε
    have hfK_pos : 0 < ‖fK‖ := lt_of_le_of_ne (norm_nonneg fK) (Ne.symm h0)
    have hδ : 0 < ε / (2 * ‖fK‖) := div_pos hε (mul_pos zero_lt_two hfK_pos)
    let δnn : ℝ≥0 := ⟨ε / (2 * ‖fK‖), hδ.le⟩
    have hδnn : (0 : ℝ≥0) < δnn := NNReal.coe_lt_coe.mp hδ
    have hU_open : IsOpen {p : G × (G ⧸ Z₀) |
        ‖χ₀ (rightSectionCocycle hs₀_inv p.1 p.2) - 1‖₊ < δnn} :=
      isOpen_lt (continuous_nnNorm.comp
        ((hχ₀_cont.comp (continuous_rightSectionCocycle hs₀_cont hs₀_inv)).sub continuous_const))
        continuous_const
    obtain ⟨V, W, hV_open, -, h1V, hKW, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton hKc hU_open (by
        rintro ⟨_, q⟩ ⟨rfl, -⟩
        change ‖χ₀ (rightSectionCocycle hs₀_inv 1 q) - 1‖₊ < δnn
        rw [rightSectionCocycle_one, map_one, sub_self, nnNorm_zero]; exact hδnn)
    have hfK_ae : (fK : G ⧸ Z₀ → ℂ) =ᵐ[μ₀] K.indicator (fun _ ↦ c) := by
      rw [hfK_def]; exact indicatorConstLp_coeFn
    filter_upwards [hV_open.mem_nhds (h1V (mem_singleton 1))] with g hgV
    rw [dist_eq_norm]
    have heLp : eLpNorm (M g fK - fK : Lp ℂ 2 μ₀) 2 μ₀ ≤ δnn • eLpNorm fK 2 μ₀ := by
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) ?_ 2
      filter_upwards [Lp.coeFn_sub (M g fK) fK,
        coeFn_rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g fK, hfK_ae]
        with q hsub hM hfK_eq
      rw [hsub, Pi.sub_apply, hM, ← sub_one_mul, nnNorm_mul]
      by_cases hqK : q ∈ K
      · exact mul_le_mul_of_nonneg_right
          (le_of_lt (@hVW (g, q) (Set.mk_mem_prod hgV (hKW hqK)))) zero_le
      · rw [hfK_eq, indicator_of_notMem hqK, nnNorm_zero, mul_zero]; exact zero_le
    have hfin : (δnn • eLpNorm fK 2 μ₀) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp fK).eLpNorm_lt_top.ne
    have hle : ‖M g fK - fK‖ ≤ (δnn : ℝ) * ‖fK‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact (ENNReal.toReal_mono hfin heLp).trans_eq (by rw [ENNReal.toReal_smul]; rfl)
    calc
      ‖M g fK - fK‖ ≤ (ε / (2 * ‖fK‖)) * ‖fK‖ := hle
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top
    (fun η ↦ Tendsto (fun g : G ↦ M g η) (𝓝 1) (𝓝 η)) ?_
    (fun f g _ _ _ hPf hPg ↦ (hPf.add hPg).congr fun x ↦ ((M x).map_add _ _).symm) hP_closed ξ
  intro c t ht hμt
  rw [Lp.simpleFunc.coe_indicatorConst]; apply hP_closed.closure_subset
  rw [Metric.mem_closure_iff]; intro r hr
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_eLpNorm_indicator_le (p := 2) (μ := μ₀) ENNReal.ofNat_ne_top c
    (ENNReal.ofReal_pos.mpr (half_pos hr)).ne'
  obtain ⟨K, hKt, hKc, hKcl, hK⟩ := ht.exists_isCompact_isClosed_sdiff_lt hμt.ne
    (ε := (η₀ : ℝ≥0∞)) (ENNReal.coe_ne_zero.mpr hη₀_pos.ne')
  have hμK : μ₀ K ≠ ∞ := ((measure_mono hKt).trans_lt hμt).ne
  refine ⟨indicatorConstLp 2 hKcl.measurableSet hμK c, hK_lim c hKc hKcl.measurableSet hμK, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hae : (indicatorConstLp 2 ht hμt.ne c - indicatorConstLp 2 hKcl.measurableSet hμK c :
      Lp ℂ 2 μ₀) =ᵐ[μ₀] (t \ K).indicator (fun _ ↦ c) := by
    filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 ht hμt.ne c)
        (indicatorConstLp 2 hKcl.measurableSet hμK c),
      indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hμt.ne) (c := c),
      indicatorConstLp_coeFn (p := 2) (hs := hKcl.measurableSet) (hμs := hμK) (c := c)]
      with q hsub h₁ h₂
    rw [hsub, Pi.sub_apply, h₁, h₂]
    by_cases hqK : q ∈ K
    · simp [hqK, hKt hqK]
    · by_cases hqt : q ∈ t <;> simp [hqK, hqt]
  rw [eLpNorm_congr_ae hae]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hr).le
    (hη₀ (t \ K) hK.le (ht.diff hKcl.measurableSet).nullMeasurableSet)).trans_lt (half_lt_self hr)

section LocallyCompact

variable [LocallyCompactSpace G]

/-- **Modulo-`Z₀` unitary right regular representation** `R_{χ₀}` of `G` on `Lp ℂ 2 μ₀`, acting
almost everywhere by `(R_{χ₀}(g) F)(q) = χ₀ (rightSectionCocycle hs₀_inv g q) * F (q * g)`. -/
noncomputable def modRightRegularRep (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) : ContRepresentation ℂ G (Lp ℂ 2 μ₀) :=
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        (rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g).toContinuousLinearMap ∘L
          rightRegularRep μ₀ (g : G ⧸ Z₀)
      map_one' := by
        ext F
        simp only [QuotientGroup.mk_one, map_one, one_apply_eq_self,
          ContinuousLinearMap.comp_apply]
        filter_upwards [coeFn_rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ 1 F] with q hq
        change (rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ 1 F : G ⧸ Z₀ → ℂ) q = F q
        rw [hq, rightSectionCocycle_one, map_one, one_mul]
      map_mul' := fun g₁ g₂ ↦ by
        ext F
        let η₂ := (rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g₂)
          (rightRegularRep μ₀ (g₂ : G ⧸ Z₀) F)
        filter_upwards [
          coeFn_rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ (g₁ * g₂)
            (rightRegularRep μ₀ ((g₁ * g₂ : G) : G ⧸ Z₀) F),
          coeFn_rightRegularRep μ₀ huni₀ ((g₁ * g₂ : G) : G ⧸ Z₀) F,
          coeFn_rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g₁
            (rightRegularRep μ₀ (g₁ : G ⧸ Z₀) η₂),
          coeFn_rightRegularRep μ₀ huni₀ (g₁ : G ⧸ Z₀) η₂,
          (Measure.quasiMeasurePreserving_mul_right_of_regular μ₀ (g₁ : G ⧸ Z₀)).ae
            (coeFn_rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g₂
              (rightRegularRep μ₀ (g₂ : G ⧸ Z₀) F)),
          (Measure.quasiMeasurePreserving_mul_right_of_regular μ₀ (g₁ : G ⧸ Z₀)).ae
            (coeFn_rightRegularRep μ₀ huni₀ (g₂ : G ⧸ Z₀) F)] with q hL₁ hL₂ hR₁ hR₂ hR₃ hR₄
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        change (rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ (g₁ * g₂)
            (rightRegularRep μ₀ ((g₁ * g₂ : G) : G ⧸ Z₀) F) : G ⧸ Z₀ → ℂ) q =
          (rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g₁
            (rightRegularRep μ₀ (g₁ : G ⧸ Z₀) η₂) : G ⧸ Z₀ → ℂ) q
        rw [hL₁, hL₂, hR₁, hR₂, hR₃, hR₄, char_rightSectionCocycle_mul hs₀_inv hχ₀_conj,
          QuotientGroup.mk_mul, mul_assoc, mul_assoc] }

/-- Operator evaluation of `modRightRegularRep` as `rightSectionCocycleMulIso` applied to
`rightRegularRep μ₀ (g : G ⧸ Z₀) F`. -/
theorem modRightRegularRep_def [BorelSpace (G ⧸ Z₀)] (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (g : G) (F : Lp ℂ 2 μ₀) :
    modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g F =
      rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g
        (rightRegularRep μ₀ (g : G ⧸ Z₀) F) := by rfl

/-- Almost-everywhere evaluation `(R_{χ₀}(g) F)(q) = χ₀ (rightSectionCocycle hs₀_inv g q) *
F(q * g)` of `modRightRegularRep`. -/
theorem coeFn_modRightRegularRep (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (g : G) (F : Lp ℂ 2 μ₀) :
    (modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g F : G ⧸ Z₀ → ℂ) =ᵐ[μ₀]
      fun q ↦ χ₀ (rightSectionCocycle hs₀_inv g q) * F (q * (g : G ⧸ Z₀)) := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  rw [modRightRegularRep_def]
  filter_upwards [coeFn_rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g
      (rightRegularRep μ₀ (g : G ⧸ Z₀) F),
    coeFn_rightRegularRep μ₀ huni₀ (g : G ⧸ Z₀) F] with q h₁ h₂
  exact h₁.trans (by rw [h₂])

/-- `modRightRegularRep` is unitary on `Lp ℂ 2 μ₀`. -/
theorem isUnitary_modRightRegularRep (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) :
    (modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀).IsUnitary := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  exact (isUnitary_iff_norm_map _).mpr fun g F ↦ by
    rw [modRightRegularRep_def, LinearIsometry.norm_map, (isUnitary_rightRegularRep μ₀).norm_map]

/-- `modRightRegularRep` is strongly continuous on `Lp ℂ 2 μ₀`. -/
theorem isStronglyContinuous_modRightRegularRep [R1Space G] (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) :
    (modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀).IsStronglyContinuous := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  refine ((isUnitary_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀
    ).isJointlyContinuous_of_continuousAt_one fun F ↦ ?_).continuous_apply
  rw [ContinuousAt, map_one, one_apply_eq_self, tendsto_iff_norm_sub_tendsto_zero]
  let Rop (g : G) : Lp ℂ 2 μ₀ := rightRegularRep μ₀ (g : G ⧸ Z₀) F
  have hr : Tendsto (fun g : G ↦ ‖Rop g - F‖) (𝓝 1) (𝓝 0) := by
    have hc : Continuous Rop :=
      (isStronglyContinuous_rightRegularRep μ₀ F).comp QuotientGroup.continuous_mk
    have hct := hc.continuousAt (x := (1 : G)).tendsto
    have hR1 : Rop 1 = F := by
      dsimp only [Rop]; rw [QuotientGroup.mk_one, map_one, one_apply_eq_self]
    rwa [hR1, tendsto_iff_norm_sub_tendsto_zero] at hct
  have hmul : Tendsto
      (fun g : G ↦ ‖rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g F - F‖) (𝓝 1) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_rightSectionCocycleMulIso_one hs₀_cont hs₀_inv hχ₀ μ₀ F)
  have hsum : Tendsto (fun g : G ↦ ‖Rop g - F‖ +
      ‖rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g F - F‖) (𝓝 1) (𝓝 0) := by
    rw [← add_zero (0 : ℝ)]; exact hr.add hmul
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun g ↦ ?_) hsum
  rw [modRightRegularRep_def]
  let M := rightSectionCocycleMulIso hs₀_cont hs₀_inv hχ₀ μ₀ g
  change ‖M (Rop g) - F‖ ≤ ‖Rop g - F‖ + ‖M F - F‖
  have hsplit : M (Rop g) - F = M (Rop g - F) + (M F - F) := by rw [map_sub]; abel
  rw [hsplit]; exact (norm_add_le _ _).trans (by rw [LinearIsometry.norm_map])

/-- **Commutation of modulo-`Z₀` left and right regular representations**:
`kirillovInducedRep ... g₁ ∘L modRightRegularRep ... g₂ =
  modRightRegularRep ... g₂ ∘L kirillovInducedRep ... g₁`. -/
theorem kirillovInducedRep_comp_modRightRegularRep (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (g₁ g₂ : G) :
    kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₁ ∘L
        modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂ =
      modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂ ∘L
        kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₁ := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  ext F; simp only [ContinuousLinearMap.comp_apply]
  filter_upwards [
    coeFn_kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₁
      (modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂ F),
    (measurePreserving_smul g₁⁻¹ μ₀).quasiMeasurePreserving.ae
      (coeFn_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂ F),
    coeFn_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂
      (kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₁ F),
    (Measure.quasiMeasurePreserving_mul_right_of_regular μ₀ (g₂ : G ⧸ Z₀)).ae
      (coeFn_kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₁ F)] with q hL₁ hL₂ hR₁ hR₂
  rw [hL₁, hL₂, hR₁, hR₂]
  have hsmul₁ : g₁⁻¹ • q = (g₁ : G ⧸ Z₀)⁻¹ * q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q; rfl
  have hsmul₂ : g₁⁻¹ • (q * (g₂ : G ⧸ Z₀)) = (g₁ : G ⧸ Z₀)⁻¹ * q * (g₂ : G ⧸ Z₀) := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (g₁⁻¹ * (a * g₂)) = _; simp [QuotientGroup.mk_mul, mul_assoc]
  obtain ⟨hcL, hcR⟩ := char_mackey_mul_rightSectionCocycle hs₀_inv hχ₀_conj g₁ g₂ q
  rw [← mul_assoc, ← mul_assoc, hcL, hcR, hsmul₁, hsmul₂]

/-- **Modulo-`Z₀` conjugation regular representation** `Λ_{χ₀} ⊗ R_{χ₀}` of `G` on `Lp ℂ 2 μ₀`,
defined by composing `kirillovInducedRep` and `modRightRegularRep`. -/
noncomputable def modConjRegularRep (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) : ContRepresentation ℂ G (Lp ℂ 2 μ₀) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g ∘L
          modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g
      map_one' := by ext F; simp
      map_mul' := fun g₁ g₂ ↦ by
        simp only [map_mul, ContinuousLinearMap.mul_def]
        calc
          (kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₁ ∘L
              kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₂) ∘L
            (modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₁ ∘L
              modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂)
              = kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₁ ∘L
                  (kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₂ ∘L
                    modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₁) ∘L
                  modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂ := by
                simp only [ContinuousLinearMap.comp_assoc]
          _ = kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₁ ∘L
                (modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₁ ∘L
                  kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₂) ∘L
                modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂ := by
                rw [kirillovInducedRep_comp_modRightRegularRep]
          _ = (kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₁ ∘L
                modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₁) ∘L
              (kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g₂ ∘L
                modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂) := by
                simp only [ContinuousLinearMap.comp_assoc] }

/-- Definitional operator factorization of `modConjRegularRep`. -/
theorem modConjRegularRep_def (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (g : G) :
    modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g =
      kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g ∘L
        modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g := by rfl

/-- Pointwise operator evaluation of `modConjRegularRep`. -/
@[simp, grind =]
theorem modConjRegularRep_apply (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (g : G) (F : Lp ℂ 2 μ₀) :
    modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g F =
      kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g
        (modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g F) := by rfl

/-- `modConjRegularRep` is unitary on `Lp ℂ 2 μ₀`. -/
theorem isUnitary_modConjRegularRep (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) :
    (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀).IsUnitary :=
  (isUnitary_iff_norm_map _).mpr fun g F ↦ by
    rw [modConjRegularRep_apply, (isUnitary_kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀).norm_map,
      (isUnitary_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀).norm_map]

/-- `modConjRegularRep` is strongly continuous on `Lp ℂ 2 μ₀`. -/
theorem isStronglyContinuous_modConjRegularRep [R1Space G] (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) :
    (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀).IsStronglyContinuous := fun F ↦
  (IsStronglyContinuous.continuous_prod
    (isUnitary_kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀)
    (isStronglyContinuous_kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀)).comp
    (continuous_id.prodMk
      (isStronglyContinuous_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ F))

/-- **Explicit almost-everywhere action of `modConjRegularRep`**:
`(modConjRegularRep ... g F)(q) = χ₀((s₀(g⁻¹ q g))⁻¹ * (g⁻¹ * s₀ q * g)) * F(g⁻¹ q g)`. -/
theorem coeFn_modConjRegularRep (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (g : G) (F : Lp ℂ 2 μ₀) :
    (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g F : G ⧸ Z₀ → ℂ) =ᵐ[μ₀]
      fun q ↦ χ₀ ⟨(s₀ ((g : G ⧸ Z₀)⁻¹ * q * (g : G ⧸ Z₀)))⁻¹ * (g⁻¹ * s₀ q * g),
        conjSectionCocycle_mem hs₀_inv g g q⟩ * F ((g : G ⧸ Z₀)⁻¹ * q * (g : G ⧸ Z₀)) := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  filter_upwards [
    coeFn_kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g
      (modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g F),
    (measurePreserving_smul g⁻¹ μ₀).quasiMeasurePreserving.ae
      (coeFn_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g F)] with q h₁ h₂
  rw [modConjRegularRep_apply, h₁, h₂, ← mul_assoc,
    (char_mackey_mul_rightSectionCocycle hs₀_inv hχ₀_conj g g q).1]
  have hsmul : g⁻¹ • q = (g : G ⧸ Z₀)⁻¹ * q := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q; rfl
  rw [hsmul]

/-- **Reducibility of normal-subgroup induced unitary representations**: when `Z₀` is normal in a
Hausdorff locally compact group `G`, the quotient `G ⧸ Z₀` is nontrivial and unimodular, and `χ₀`
is `G`-conjugation-invariant, `kirillovInducedRep` on `Lp ℂ 2 μ₀` is reducible. -/
theorem not_isIrreducibleUnitary_kirillovInducedRep [T2Space G] (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (μ₀ : Measure (G ⧸ Z₀)) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) [Nontrivial (G ⧸ Z₀)] :
    ¬ (kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀).IsIrreducibleUnitary := by
  have : T2Space (G ⧸ Z₀) := t2Space_of_continuous_rightInverse hs₀_cont hs₀_inv
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  have : LocallyCompactSpace (G ⧸ Z₀) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  intro hirr
  obtain ⟨q₀, hq₀⟩ := exists_ne (1 : G ⧸ Z₀)
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₀
  obtain ⟨U₁, U₂, hU₁, hU₂, h1U₁, hg₂U₂, hdisj⟩ := t2_separation hq₀.symm
  let W : Set (G ⧸ Z₀) := U₁ ∩ (· * (g₂ : G ⧸ Z₀)) ⁻¹' U₂
  have hW_open : IsOpen W := hU₁.inter (hU₂.preimage (continuous_mul_const _))
  have h1W : (1 : G ⧸ Z₀) ∈ W := ⟨h1U₁, by simpa only [mem_preimage, one_mul] using hg₂U₂⟩
  obtain ⟨K, hK_nhds, hKW, hKc⟩ := local_compact_nhds (hW_open.mem_nhds h1W)
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hμK_pos : 0 < μ₀ K :=
    (isOpen_interior.measure_pos μ₀ ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩).trans_le
      (measure_mono interior_subset)
  have hμK_lt : μ₀ K < ∞ := hKc.measure_lt_top
  let F : Lp ℂ 2 μ₀ := indicatorConstLp 2 hKm hμK_lt.ne (1 : ℂ)
  let T := modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂
  obtain ⟨c, hc⟩ := ((isIrreducibleUnitary_iff _).mp hirr).2.2 T fun g₁ ↦
    (kirillovInducedRep_comp_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₁ g₂).symm
  have hTF : T F = c • F := by rw [hc, _root_.smul_apply, ContinuousLinearMap.id_apply]
  have hK_shift : ∀ q ∈ K, q * (g₂ : G ⧸ Z₀) ∉ K := fun q hq hqg ↦
    hdisj.le_bot ⟨(hKW hqg).1, (hKW hq).2⟩
  have hc0 : c = 0 := by
    by_contra hc_ne
    have hae : ∀ᵐ q ∂μ₀, q ∉ K := by
      filter_upwards [coeFn_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g₂ F,
        (Measure.quasiMeasurePreserving_mul_right_of_regular μ₀ (g₂ : G ⧸ Z₀)).ae
          (indicatorConstLp_coeFn (p := 2) (hs := hKm) (hμs := hμK_lt.ne) (c := (1 : ℂ))),
        hTF ▸ Lp.coeFn_smul c F,
        indicatorConstLp_coeFn (p := 2) (hs := hKm) (hμs := hμK_lt.ne) (c := (1 : ℂ))]
        with q hT hF_shift hsmul hF hqK
      have hL : (T F : G ⧸ Z₀ → ℂ) q = 0 := by
        rw [hT, hF_shift, indicator_of_notMem (hK_shift q hqK), mul_zero]
      have hR : (T F : G ⧸ Z₀ → ℂ) q = c := by
        rw [hsmul, Pi.smul_apply, hF, indicator_of_mem hqK, smul_eq_mul, mul_one]
      exact hc_ne (hR.symm.trans hL)
    exact hμK_pos.ne' (by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hae)
  rw [hc0, zero_smul] at hTF
  have hF0 : F = 0 := norm_eq_zero.mp <| by
    rw [← (isUnitary_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀).norm_map g₂ F,
      hTF, norm_zero]
  have hae_notK : ∀ᵐ q ∂μ₀, q ∉ K := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hKm) (hμs := hμK_lt.ne) (c := (1 : ℂ)),
      hF0 ▸ Lp.coeFn_zero ℂ 2 μ₀] with q h₁ h₂ hqK
    have h10 : (1 : ℂ) = 0 := by
      simpa only [indicator_of_mem hqK, Pi.zero_apply] using h₁.symm.trans h₂
    exact one_ne_zero h10
  exact hμK_pos.ne' (by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hae_notK)

end LocallyCompact
end ModRightAndConjDef
end ModRegularReps

end Papers.arxiv_1307_3882
