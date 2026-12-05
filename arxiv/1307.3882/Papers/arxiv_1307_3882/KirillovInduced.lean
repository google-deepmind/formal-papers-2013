module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.ComplementedCommutator
public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution

/-!
# Left-Coset Mackey Cocycles and Induced Unitary Representations

This module formalizes the left-coset Mackey cocycle and the induced unitary representation
$\rho^\chi$ on $L^2(G / H, \nu)$ associated to a continuous coset section $s : G / H \to G$, a
unitary character $\chi : H \to \mathbb{C}^\times$, and a $G$-invariant measure $\nu$ on $G / H$,
from Sections 2–3 of Vladimir V. Kisil, *"Boundedness of Relative Convolutions on Nilpotent Lie
Groups"* (`arXiv:1307.3882v1`), under standard Lean axioms.

Given a right inverse $s : G / H \to G$ to the canonical projection $G \to G / H$, left
translation on $G / H$ determines the *Mackey cocycle* (`mackeyCocycle`):
$$
  c(g, q) = s(g^{-1} \cdot q)^{-1} g^{-1} s(q) \in H, \qquad
  g^{-1} s(q) = s(g^{-1} \cdot q)\, c(g, q).
$$
We establish:

1. **Algebraic cocycle law and joint continuity**: `mackeyCocycle` satisfies the identity law
   $c(1, q) = 1$ (`mackeyCocycle_one`), the twisted multiplicative cocycle identity
   $c(g_1 g_2, q) = c(g_2, g_1^{-1} \cdot q)\, c(g_1, q)$ (`mackeyCocycle_mul`), and joint
   continuity on $G \times (G / H)$ whenever $s$ is continuous (`continuous_mackeyCocycle`).
2. **Isometric cocycle multiplier and induced representation**: on a Borel topological group $G$,
   pointwise multiplication by $q \mapsto \chi(c(g, q))$ defines a $\mathbb{C}$-linear isometry
   `mackeyCocycleMulIso` on $L^2(G / H, \nu)$. Composing with left coset translation gives the
   induced representation `kirillovInducedRep`, acting almost everywhere by
   $$
     \bigl(\rho^\chi(g)\xi\bigr)(q) = \chi\bigl(c(g, q)\bigr)\, \xi(g^{-1} \cdot q).
   $$
3. **Unitarity, strong continuity, and central scalar action**: `kirillovInducedRep` is unitary
   (`isUnitary_kirillovInducedRep`), strongly continuous whenever $\nu$ is locally finite and inner
   regular with respect to compact sets on finite-measure sets
   (`isStronglyContinuous_kirillovInducedRep`), and acts on every central subgroup element
   $z \in Z(G) \cap H$ by the scalar $\overline{\chi(z)}$ (`kirillovInducedRep_of_mem_center`).

## Main declarations

* `mackeyCocycle`, `coe_mackeyCocycle`, `inv_mul_section_eq_mul_mackeyCocycle`,
  `mackeyCocycle_one`, `mackeyCocycle_mul`, `continuous_mackeyCocycle`: left-coset Mackey cocycle,
  coset factorization, multiplicative cocycle law, and joint continuity.
* `mackeyCocycleMulIso`, `mackeyCocycleMulIso_def`, `coeFn_mackeyCocycleMulIso`: isometric
  pointwise Mackey-cocycle character multiplier on $L^2(G / H, \nu)$.
* `kirillovInducedRep`, `kirillovInducedRep_def`, `coeFn_kirillovInducedRep`,
  `isUnitary_kirillovInducedRep`, `isStronglyContinuous_kirillovInducedRep`,
  `kirillovInducedRep_of_mem_center`: left-coset induced unitary representation, strong continuity,
  and central scalar action.

## Source correspondence

* Section 2 (lines 264–270 of `nilpotent-boundedness-howe.tex`, citing Kirillov, §13.2) &
  Section 3, Proposition 3 (Eq. (12), lines 364–397):
  `mackeyCocycle`, `inv_mul_section_eq_mul_mackeyCocycle`, `mackeyCocycle_mul`,
  `continuous_mackeyCocycle`, `mackeyCocycleMulIso`, `kirillovInducedRep`,
  `coeFn_kirillovInducedRep`, `isUnitary_kirillovInducedRep`,
  `isStronglyContinuous_kirillovInducedRep`, `kirillovInducedRep_of_mem_center`.
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Left-coset Mackey cocycle -/

section MackeyCocycle

variable {G : Type*} [Group G] {H : Subgroup G} {s : G ⧸ H → G}

/-- For a right inverse $s : G / H \to G$ to `QuotientGroup.mk`, the element
$(s(g^{-1} \cdot q))^{-1} (g^{-1} s(q))$ belongs to $H$ for all $g \in G$ and $q \in G / H$. -/
theorem mackeyCocycle_mem (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (g : G)
    (q : G ⧸ H) : (s (g⁻¹ • q))⁻¹ * (g⁻¹ * s q) ∈ H :=
  QuotientGroup.eq.mp (by rw [hs_inv (g⁻¹ • q)]; (conv_lhs => rw [← hs_inv q]); rfl)

/-- The **left-coset Mackey cocycle** $c(g, q) = (s(g^{-1} \cdot q))^{-1} (g^{-1} s(q)) \in H$
associated to a right inverse $s : G / H \to G$ to `QuotientGroup.mk`. -/
def mackeyCocycle (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (g : G)
    (q : G ⧸ H) : H :=
  ⟨(s (g⁻¹ • q))⁻¹ * (g⁻¹ * s q), mackeyCocycle_mem hs_inv g q⟩

/-- Subtype unfolding of `mackeyCocycle`. -/
theorem mackeyCocycle_def (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (g : G)
    (q : G ⧸ H) :
    mackeyCocycle hs_inv g q = ⟨(s (g⁻¹ • q))⁻¹ * (g⁻¹ * s q), mackeyCocycle_mem hs_inv g q⟩ :=
  Eq.refl _

/-- Coercion of `mackeyCocycle` to the ambient group $G$. -/
@[simp, grind =]
theorem coe_mackeyCocycle (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (g : G)
    (q : G ⧸ H) : (mackeyCocycle hs_inv g q : G) = (s (g⁻¹ • q))⁻¹ * (g⁻¹ * s q) := Eq.refl _

/-- Coset factorization identity $g^{-1} s(q) = s(g^{-1} \cdot q)\, c(g, q)$ in $G$. -/
theorem inv_mul_section_eq_mul_mackeyCocycle
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (g : G) (q : G ⧸ H) :
    g⁻¹ * s q = s (g⁻¹ • q) * (mackeyCocycle hs_inv g q : G) := by
  rw [coe_mackeyCocycle]; group

/-- Evaluating `mackeyCocycle` at the identity $1 \in G$ gives $1 \in H$. -/
@[simp]
theorem mackeyCocycle_one (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (q : G ⧸ H) : mackeyCocycle hs_inv 1 q = 1 := by ext; simp

/-- Multiplicative cocycle law $c(g_1 g_2, q) = c(g_2, g_1^{-1} \cdot q)\, c(g_1, q)$ in $H$. -/
theorem mackeyCocycle_mul (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (g₁ g₂ : G)
    (q : G ⧸ H) : mackeyCocycle hs_inv (g₁ * g₂) q =
      mackeyCocycle hs_inv g₂ (g₁⁻¹ • q) * mackeyCocycle hs_inv g₁ q := by
  ext; simp only [coe_mackeyCocycle, Subgroup.coe_mul, mul_inv_rev, mul_smul]; group

/-- Joint continuity of $(g, q) \mapsto c(g, q)$ on $G \times (G / H)$. -/
@[continuity, fun_prop]
theorem continuous_mackeyCocycle [TopologicalSpace G] [IsTopologicalGroup G]
    (hs_cont : Continuous s) (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) :
    Continuous fun p : G × (G ⧸ H) ↦ mackeyCocycle hs_inv p.1 p.2 :=
  Continuous.subtype_mk ((hs_cont.comp (continuous_fst.inv.smul continuous_snd)).inv.mul
    (continuous_fst.inv.mul (hs_cont.comp continuous_snd))) _

end MackeyCocycle

/-! ### Left-coset induced unitary representation -/

section InducedAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} {s : G ⧸ H → G}

private theorem memLp_kirillovCocycle_mul (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) (g : G) (η : Lp ℂ 2 ν) :
    MemLp (fun q ↦ χ (mackeyCocycle hs_inv g q) * η q) 2 ν := by
  have hψ_cont : Continuous fun q : G ⧸ H ↦ χ (mackeyCocycle hs_inv g q) :=
    hχ.1.comp ((continuous_mackeyCocycle hs_cont hs_inv).comp
      (continuous_const.prodMk continuous_id))
  exact (Lp.memLp η).norm.mono' (hψ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable η))
    (Filter.Eventually.of_forall fun q ↦ by rw [norm_mul, hχ.2, one_mul])

/-- Isometric multiplication on `Lp ℂ 2 ν` by $q \mapsto \chi(c(g, q))$. -/
noncomputable def mackeyCocycleMulIso (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) (g : G) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν where
  toFun η := (memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η).toLp
    (fun q ↦ χ (mackeyCocycle hs_inv g q) * η q)
  map_add' η₁ η₂ := Lp.ext <| by
    filter_upwards [(memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g (η₁ + η₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η₁).toLp _)
        ((memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η₂).toLp _),
      (memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η₁).coeFn_toLp,
      (memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η₂).coeFn_toLp,
      Lp.coeFn_add η₁ η₂] with q h₁₂ hadd h₁ h₂ hη
    rw [h₁₂, hadd, Pi.add_apply, h₁, h₂, hη, Pi.add_apply, mul_add]
  map_smul' c η := Lp.ext <| by
    filter_upwards [(memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g (c • η)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η).toLp _),
      (memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η).coeFn_toLp,
      Lp.coeFn_smul c η] with q hc hsmul h₁ hη
    rw [hc, RingHom.id_apply, hsmul, Pi.smul_apply, h₁, hη, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  norm_map' η := by
    change ‖(memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η).toLp _‖ = ‖η‖
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae
      ((memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η).toLp _ |> Lp.aestronglyMeasurable)
      (Lp.aestronglyMeasurable η) ?_
    filter_upwards [(memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η).coeFn_toLp] with q hq
    rw [hq, norm_mul, hχ.2, one_mul]

/-- Characterization of `mackeyCocycleMulIso` as the `MemLp.toLp` lift of pointwise multiplication
by $q \mapsto \chi(c(g, q))$. -/
theorem mackeyCocycleMulIso_def (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) (g : G) (η : Lp ℂ 2 ν) :
    ∃ hmem : MemLp (fun q ↦ χ (mackeyCocycle hs_inv g q) * η q) 2 ν,
      mackeyCocycleMulIso hs_cont hs_inv hχ ν g η =
        hmem.toLp (fun q ↦ χ (mackeyCocycle hs_inv g q) * η q) :=
  ⟨memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η, rfl⟩

/-- Almost-everywhere evaluation of `mackeyCocycleMulIso`. -/
theorem coeFn_mackeyCocycleMulIso (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) (g : G) (η : Lp ℂ 2 ν) :
    (mackeyCocycleMulIso hs_cont hs_inv hχ ν g η : G ⧸ H → ℂ) =ᵐ[ν]
      fun q ↦ χ (mackeyCocycle hs_inv g q) * η q :=
  (memLp_kirillovCocycle_mul hs_cont hs_inv hχ ν g η).coeFn_toLp

/-- The **left-coset induced unitary representation** $\rho^\chi$ of $G$ on `Lp ℂ 2 ν` associated
to a continuous section $s : G / H \to G$, a unitary character $\chi : H \to \mathbb{C}$, and a
$G$-invariant measure $\nu$ on $G / H$, acting almost everywhere by
$(\rho^\chi(g)\xi)(q) = \chi(c(g, q))\, \xi(g^{-1} \cdot q)$. -/
noncomputable def kirillovInducedRep (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) [SMulInvariantMeasure G (G ⧸ H) ν] :
    ContRepresentation ℂ G (Lp ℂ 2 ν) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        (mackeyCocycleMulIso hs_cont hs_inv hχ ν g).toContinuousLinearMap ∘L
          LinearMap.mkContinuous
            (DistribMulAction.toLinearEquiv ℂ (Lp ℂ 2 ν) (DomMulAct.mk g⁻¹)).toLinearMap 1
            fun f ↦ by rw [one_mul]; exact (DomMulAct.norm_smul_Lp (DomMulAct.mk g⁻¹) f).le
      map_one' := by
        ext ξ
        have h1 : DomMulAct.mk (1 : G)⁻¹ • ξ = ξ := by rw [inv_one, DomMulAct.mk_one, one_smul]
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearMap.mkContinuous_apply, LinearEquiv.coe_coe, DistribMulAction.toLinearEquiv_apply,
          h1, one_apply_eq_self]
        filter_upwards [coeFn_mackeyCocycleMulIso hs_cont hs_inv hχ ν 1 ξ] with q hq
        rw [hq, mackeyCocycle_one, map_one, one_mul]
      map_mul' := fun g₁ g₂ ↦ by
        ext ξ
        let η₂ : Lp ℂ 2 ν := mackeyCocycleMulIso hs_cont hs_inv hχ ν g₂ (DomMulAct.mk g₂⁻¹ • ξ)
        filter_upwards [coeFn_mackeyCocycleMulIso hs_cont hs_inv hχ ν (g₁ * g₂)
            (DomMulAct.mk (g₁ * g₂)⁻¹ • ξ),
          DomMulAct.smul_Lp_ae_eq (DomMulAct.mk (g₁ * g₂)⁻¹) ξ,
          coeFn_mackeyCocycleMulIso hs_cont hs_inv hχ ν g₁ (DomMulAct.mk g₁⁻¹ • η₂),
          DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g₁⁻¹) η₂,
          (measurePreserving_smul g₁⁻¹ ν).quasiMeasurePreserving.ae
            (coeFn_mackeyCocycleMulIso hs_cont hs_inv hχ ν g₂ (DomMulAct.mk g₂⁻¹ • ξ)),
          (measurePreserving_smul g₁⁻¹ ν).quasiMeasurePreserving.ae
            (DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g₂⁻¹) ξ)] with q hL₁ hL₂ hR₁ hR₂ hR₃ hR₄
        change (mackeyCocycleMulIso hs_cont hs_inv hχ ν (g₁ * g₂)
            (DomMulAct.mk (g₁ * g₂)⁻¹ • ξ) : G ⧸ H → ℂ) q =
          (mackeyCocycleMulIso hs_cont hs_inv hχ ν g₁ (DomMulAct.mk g₁⁻¹ • η₂) : G ⧸ H → ℂ) q
        rw [hL₁, hL₂, hR₁, hR₂]
        change χ (mackeyCocycle hs_inv (g₁ * g₂) q) * ξ ((g₁ * g₂)⁻¹ • q) =
          χ (mackeyCocycle hs_inv g₁ q) *
            ((mackeyCocycleMulIso hs_cont hs_inv hχ ν g₂ (DomMulAct.mk g₂⁻¹ • ξ) :
              Lp ℂ 2 ν) : G ⧸ H → ℂ) (g₁⁻¹ • q)
        change ((DomMulAct.mk g₂⁻¹ • ξ : Lp ℂ 2 ν) : G ⧸ H → ℂ) (g₁⁻¹ • q) =
          ξ (g₂⁻¹ • (g₁⁻¹ • q)) at hR₄
        rw [hR₃, hR₄, mackeyCocycle_mul, map_mul, mul_inv_rev, mul_smul]; ring }

/-- Operator evaluation of `kirillovInducedRep` as `mackeyCocycleMulIso` applied to the left-coset
translation `DomMulAct.mk g⁻¹ • ξ`. -/
theorem kirillovInducedRep_def (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) [SMulInvariantMeasure G (G ⧸ H) ν] (g : G) (ξ : Lp ℂ 2 ν) :
    kirillovInducedRep hs_cont hs_inv hχ ν g ξ =
      mackeyCocycleMulIso hs_cont hs_inv hχ ν g (DomMulAct.mk g⁻¹ • ξ) := Eq.refl _

/-- Almost-everywhere evaluation $(\rho^\chi(g)\xi)(q) = \chi(c(g, q))\, \xi(g^{-1} \cdot q)$ of
`kirillovInducedRep`. -/
theorem coeFn_kirillovInducedRep (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) [SMulInvariantMeasure G (G ⧸ H) ν] (g : G) (ξ : Lp ℂ 2 ν) :
    (kirillovInducedRep hs_cont hs_inv hχ ν g ξ : G ⧸ H → ℂ) =ᵐ[ν]
      fun q ↦ χ (mackeyCocycle hs_inv g q) * ξ (g⁻¹ • q) := by
  filter_upwards [coeFn_mackeyCocycleMulIso hs_cont hs_inv hχ ν g (DomMulAct.mk g⁻¹ • ξ),
    DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g⁻¹) ξ] with q h₁ h₂
  rw [kirillovInducedRep_def, h₁, h₂]; rfl

/-- The induced representation `kirillovInducedRep` is unitary on `Lp ℂ 2 ν`. -/
theorem isUnitary_kirillovInducedRep (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) [SMulInvariantMeasure G (G ⧸ H) ν] :
    (kirillovInducedRep hs_cont hs_inv hχ ν).IsUnitary :=
  (isUnitary_iff_norm_map _).mpr fun g ξ ↦ by
    rw [kirillovInducedRep_def, LinearIsometry.norm_map, DomMulAct.norm_smul_Lp]

private theorem isClosed_tendsto_mackeyCocycleMulIso_one (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) :
    IsClosed {η : Lp ℂ 2 ν |
      Tendsto (fun g : G ↦ mackeyCocycleMulIso hs_cont hs_inv hχ ν g η) (𝓝 1) (𝓝 η)} := by
  let M := mackeyCocycleMulIso hs_cont hs_inv hχ ν
  refine closure_subset_iff_isClosed.mp fun η hη ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨η', hPη', hdist⟩ := Metric.mem_closure_iff.mp hη (ε / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  filter_upwards [Metric.tendsto_nhds.mp hPη' (ε / 3) (by positivity)] with g hg
  rw [dist_eq_norm] at hg ⊢
  have hsplit : M g η - η = M g (η - η') + (M g η' - η') + (η' - η) := by rw [map_sub]; abel
  have htri := (norm_add_le (M g (η - η') + (M g η' - η')) (η' - η)).trans
    (add_le_add (norm_add_le (M g (η - η')) (M g η' - η')) le_rfl)
  rw [← hsplit, (M g).norm_map, norm_sub_rev η' η] at htri
  linarith

private theorem tendsto_mackeyCocycleMulIso_indicator_isCompact (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) (c : ℂ) {K : Set (G ⧸ H)} (hKc : IsCompact K) (hKm : MeasurableSet K)
    (hνK : ν K ≠ ∞) :
    Tendsto (fun g : G ↦ mackeyCocycleMulIso hs_cont hs_inv hχ ν g (indicatorConstLp 2 hKm hνK c))
      (𝓝 1) (𝓝 (indicatorConstLp 2 hKm hνK c)) := by
  obtain ⟨fK, hfK_def⟩ : ∃ f : Lp ℂ 2 ν, f = indicatorConstLp 2 hKm hνK c := ⟨_, rfl⟩
  rw [← hfK_def]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_cases h0 : ‖fK‖ = 0
  · refine Filter.Eventually.of_forall fun g ↦ ?_
    rw [norm_eq_zero.mp h0, map_zero, dist_self]; exact hε
  have hfK_pos : 0 < ‖fK‖ := lt_of_le_of_ne (norm_nonneg fK) (Ne.symm h0)
  have hδ : 0 < ε / (2 * ‖fK‖) := div_pos hε (mul_pos zero_lt_two hfK_pos)
  obtain ⟨δnn, hδnn_val⟩ : ∃ d : ℝ≥0, (d : ℝ) = ε / (2 * ‖fK‖) := ⟨⟨_, hδ.le⟩, rfl⟩
  have hδnn : (0 : ℝ≥0) < δnn := NNReal.coe_lt_coe.mp (by rw [NNReal.coe_zero, hδnn_val]; exact hδ)
  have hU_open : IsOpen {p : G × (G ⧸ H) | ‖χ (mackeyCocycle hs_inv p.1 p.2) - 1‖₊ < δnn} :=
    isOpen_lt (continuous_nnNorm.comp ((hχ.1.comp (continuous_mackeyCocycle hs_cont hs_inv)).sub
      continuous_const)) continuous_const
  have h1K : ({1} : Set G) ×ˢ K ⊆
      {p : G × (G ⧸ H) | ‖χ (mackeyCocycle hs_inv p.1 p.2) - 1‖₊ < δnn} := by
    rintro ⟨_, q⟩ ⟨rfl, -⟩
    change ‖χ (mackeyCocycle hs_inv 1 q) - 1‖₊ < δnn
    rw [mackeyCocycle_one, map_one, sub_self, nnNorm_zero]; exact hδnn
  obtain ⟨V, W, hV_open, -, h1V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hKc hU_open h1K
  have hfK_ae : (fK : G ⧸ H → ℂ) =ᵐ[ν] K.indicator (fun _ ↦ c) := by
    rw [hfK_def]; exact indicatorConstLp_coeFn
  filter_upwards [hV_open.mem_nhds (h1V (mem_singleton 1))] with g hgV
  rw [dist_eq_norm]
  have heLp : eLpNorm (mackeyCocycleMulIso hs_cont hs_inv hχ ν g fK - fK : Lp ℂ 2 ν) 2 ν ≤
      δnn • eLpNorm fK 2 ν := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) ?_ 2
    filter_upwards [Lp.coeFn_sub (mackeyCocycleMulIso hs_cont hs_inv hχ ν g fK) fK,
      coeFn_mackeyCocycleMulIso hs_cont hs_inv hχ ν g fK, hfK_ae] with q hsub hM hfK_eq
    rw [hsub, Pi.sub_apply, hM, ← sub_one_mul, nnNorm_mul]
    by_cases hqK : q ∈ K
    · exact mul_le_mul_of_nonneg_right (le_of_lt (@hVW (g, q) (Set.mk_mem_prod hgV (hKW hqK))))
        zero_le
    · rw [hfK_eq, indicator_of_notMem hqK, nnNorm_zero, mul_zero]; exact zero_le
  have hfin : (δnn • eLpNorm fK 2 ν) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp fK).eLpNorm_lt_top.ne
  have hle : ‖mackeyCocycleMulIso hs_cont hs_inv hχ ν g fK - fK‖ ≤ (δnn : ℝ) * ‖fK‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine (ENNReal.toReal_mono hfin heLp).trans_eq ?_
    rw [ENNReal.toReal_smul]; rfl
  calc
    ‖mackeyCocycleMulIso hs_cont hs_inv hχ ν g fK - fK‖ ≤ (δnn : ℝ) * ‖fK‖ := hle
    _ = ε / 2 := by rw [hδnn_val]; field_simp
    _ < ε := half_lt_self hε

private theorem tendsto_mackeyCocycleMulIso_one (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (ξ : Lp ℂ 2 ν) :
    Tendsto (fun g : G ↦ mackeyCocycleMulIso hs_cont hs_inv hχ ν g ξ) (𝓝 1) (𝓝 ξ) := by
  have : R1Space (G ⧸ H) := r1Space_of_continuous_rightInverse hs_cont hs_inv
  have : BorelSpace (G ⧸ H) := borelSpace_of_continuous_rightInverse hs_cont hs_inv
  have hP_closed := isClosed_tendsto_mackeyCocycleMulIso_one hs_cont hs_inv hχ ν
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top
    (fun η ↦ Tendsto (fun g : G ↦ mackeyCocycleMulIso hs_cont hs_inv hχ ν g η) (𝓝 1) (𝓝 η)) ?_
    (fun f g hf hg _ hPf hPg ↦ (hPf.add hPg).congr fun x ↦
      ((mackeyCocycleMulIso hs_cont hs_inv hχ ν x).map_add _ _).symm) hP_closed ξ
  intro c t ht hνt
  rw [Lp.simpleFunc.coe_indicatorConst]
  apply hP_closed.closure_subset
  rw [Metric.mem_closure_iff]; intro r hr
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_eLpNorm_indicator_le (p := 2) (μ := ν) ENNReal.ofNat_ne_top c
    (ENNReal.ofReal_pos.mpr (half_pos hr)).ne'
  obtain ⟨K, hKt, hKc, hKcl, hK⟩ := ht.exists_isCompact_isClosed_sdiff_lt hνt.ne
    (ε := (η₀ : ℝ≥0∞)) (ENNReal.coe_ne_zero.mpr hη₀_pos.ne')
  have hνK : ν K ≠ ∞ := ((measure_mono hKt).trans_lt hνt).ne
  refine ⟨indicatorConstLp 2 hKcl.measurableSet hνK c,
    tendsto_mackeyCocycleMulIso_indicator_isCompact hs_cont hs_inv hχ ν c hKc hKcl.measurableSet
      hνK, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hae : (indicatorConstLp 2 ht hνt.ne c - indicatorConstLp 2 hKcl.measurableSet hνK c :
      Lp ℂ 2 ν) =ᵐ[ν] (t \ K).indicator (fun _ ↦ c) := by
    filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 ht hνt.ne c)
        (indicatorConstLp 2 hKcl.measurableSet hνK c),
      indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hνt.ne) (c := c),
      indicatorConstLp_coeFn (p := 2) (hs := hKcl.measurableSet) (hμs := hνK) (c := c)]
      with q hsub h₁ h₂
    rw [hsub, Pi.sub_apply, h₁, h₂]
    by_cases hqK : q ∈ K
    · simp [hqK, hKt hqK]
    · by_cases hqt : q ∈ t <;> simp [hqK, hqt]
  rw [eLpNorm_congr_ae hae]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hr).le
    (hη₀ (t \ K) hK.le (ht.diff hKcl.measurableSet).nullMeasurableSet)).trans_lt (half_lt_self hr)

/-- The induced representation `kirillovInducedRep` is strongly continuous whenever $\nu$ is
locally finite and inner regular with respect to compact sets on finite-measure sets. -/
theorem isStronglyContinuous_kirillovInducedRep (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) [SMulInvariantMeasure G (G ⧸ H) ν] [IsLocallyFiniteMeasure ν]
    [ν.InnerRegularCompactLTTop] :
    (kirillovInducedRep hs_cont hs_inv hχ ν).IsStronglyContinuous := by
  have : R1Space (G ⧸ H) := r1Space_of_continuous_rightInverse hs_cont hs_inv
  have : BorelSpace (G ⧸ H) := borelSpace_of_continuous_rightInverse hs_cont hs_inv
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  refine ((isUnitary_kirillovInducedRep hs_cont hs_inv hχ ν).isJointlyContinuous_of_continuousAt_one
    fun ξ ↦ ?_).continuous_apply
  rw [ContinuousAt, map_one, one_apply_eq_self, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : DomMulAct.mk (1 : G)⁻¹ • ξ = ξ := by rw [inv_one, DomMulAct.mk_one, one_smul]
  have hdom : Tendsto (fun g : G ↦ ‖DomMulAct.mk g⁻¹ • ξ - ξ‖) (𝓝 1) (𝓝 0) := by
    have hc : Continuous fun g : G ↦ DomMulAct.mk g⁻¹ • ξ :=
      (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const
    have hct := hc.continuousAt (x := (1 : G)).tendsto
    rwa [h1, tendsto_iff_norm_sub_tendsto_zero] at hct
  have hmul : Tendsto
      (fun g : G ↦ ‖mackeyCocycleMulIso hs_cont hs_inv hχ ν g ξ - ξ‖) (𝓝 1) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_mackeyCocycleMulIso_one hs_cont hs_inv hχ ν ξ)
  have hsum : Tendsto (fun g : G ↦ ‖DomMulAct.mk g⁻¹ • ξ - ξ‖ +
      ‖mackeyCocycleMulIso hs_cont hs_inv hχ ν g ξ - ξ‖) (𝓝 1) (𝓝 0) := by
    rw [← add_zero (0 : ℝ)]; exact hdom.add hmul
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun g ↦ ?_) hsum
  rw [kirillovInducedRep_def]
  have hsplit : mackeyCocycleMulIso hs_cont hs_inv hχ ν g (DomMulAct.mk g⁻¹ • ξ) - ξ =
      mackeyCocycleMulIso hs_cont hs_inv hχ ν g (DomMulAct.mk g⁻¹ • ξ - ξ) +
        (mackeyCocycleMulIso hs_cont hs_inv hχ ν g ξ - ξ) := by rw [map_sub]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (by rw [LinearIsometry.norm_map])

/-- Central action formula: for $z \in Z(G) \cap H$, `kirillovInducedRep` acts by the scalar
`star (χ ⟨z, hz⟩)`. -/
theorem kirillovInducedRep_of_mem_center (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (ν : Measure (G ⧸ H)) [SMulInvariantMeasure G (G ⧸ H) ν] {z : G}
    (hz_center : z ∈ Subgroup.center G) (hz : z ∈ H) :
    kirillovInducedRep hs_cont hs_inv hχ ν z =
      star (χ ⟨z, hz⟩) • ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
  have hz_smul : ∀ q : G ⧸ H, z⁻¹ • q = q := fun q ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    refine QuotientGroup.eq.mpr ?_
    change (z⁻¹ * a)⁻¹ * a ∈ H
    rw [(Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hz_center) a).symm,
      show (a * z⁻¹)⁻¹ * a = z by group]
    exact hz
  have hcoc : ∀ q : G ⧸ H, mackeyCocycle hs_inv z q = ⟨z, hz⟩⁻¹ := fun q ↦ by
    ext; simp only [coe_mackeyCocycle, hz_smul q, InvMemClass.coe_inv]
    rw [(Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ hz_center) (s q)).symm]; group
  have hchar : χ (⟨z, hz⟩⁻¹) = star (χ ⟨z, hz⟩) := by
    rw [map_inv]
    exact inv_eq_of_mul_eq_one_left (by simpa [RCLike.star_def] using hχ.conj_mul_self ⟨z, hz⟩)
  ext ξ
  filter_upwards [coeFn_kirillovInducedRep hs_cont hs_inv hχ ν z ξ,
    Lp.coeFn_smul (star (χ ⟨z, hz⟩)) ξ] with q h₁ h₂
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, hz_smul q, hcoc q, hchar]

end InducedAction

end Papers.arxiv_1307_3882
