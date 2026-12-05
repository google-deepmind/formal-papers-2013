module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ExponentialSum.TwoStepNilpotent.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import PaperLib.Topology.LocallyCompactGroupLie.QuotientInd
public import PaperLib.RepresentationTheory.Continuous.SmoothTDLC

/-!
# Complemented Commutator Subgroups, Coset Conjugation Defects, and the Isotropic Transform

This module formalizes the topological quotient foundations, complemented commutator subgroups,
coset conjugation defects, and the generalized isotropic integral transform $\wideparen{k}$ from
Sections 2–3 of Vladimir V. Kisil, *"Boundedness of Relative Convolutions on Nilpotent Lie
Groups"* (`arXiv:1307.3882v1`), under standard Lean axioms.

Given a topological group $G$, a subgroup $H \le G$ with left-coset homogeneous space $X = G / H$,
and the canonical projection $p : G \to G / H$, a continuous right inverse $s : G / H \to G$ is a
*complemented commutator section* (`IsComplementedCommutatorSection`) if conjugation by $s(x)$
preserves every left coset:
$$
  p\bigl(s(x)^{-1} g s(x)\bigr) = p(g) \qquad \forall x \in G / H,\; g \in G.
$$
A subgroup $H$ has the *complemented commutator property* (`HasComplementedCommutatorProperty`)
when such a continuous section exists. We establish:

1. **Quotient section embeddings, Borel measurability, and unimodularity**: any continuous coset
   section $s : G / H \to G$ is a topological embedding transferring $T_2$, $R_1$, and Borel
   measurability from $G$ to $G / H$ (`isEmbedding_of_continuous_rightInverse`,
   `t2Space_of_continuous_rightInverse`, `r1Space_of_continuous_rightInverse`,
   `borelSpace_of_continuous_rightInverse`), while any normal subgroup containing $[G, G]$ has a
   commutative and unimodular locally compact quotient
   (`isMulCommutative_quotient_of_commutator_le`, `isUnimodularGroup_quotient_of_commutator_le`).
2. **Algebraic and topological characterizations**: any right inverse satisfying the coset
   conjugation law forces $H$ to be normal (`normal_of_rightInverse_conj_mk_eq`) and to contain
   the commutator subgroup $[G, G]$ (`commutator_le_of_rightInverse_conj_mk_eq`); conversely,
   whenever $[G, G] \le H$, *every* continuous section $s : G / H \to G$ is a complemented
   commutator section (`isComplementedCommutatorSection_of_commutator_le`), giving the exact
   criterion `hasComplementedCommutatorProperty_iff_commutator_le`. For any nontrivial nilpotent
   group $G$, $[G, G] \ne \top$ and $G / [G, G]$ is nontrivial
   (`commutator_ne_top_of_isNilpotent`, `nontrivial_quotient_commutator_of_isNilpotent`), while
   the integer lattice $\mathbb{Z} \le \mathbb{R}$ (`Multiplicative ℝ`) shows that the topological
   section condition is genuinely nontrivial even when $[G, G] = \bot \le H$
   (`not_hasComplementedCommutatorProperty_zpowers_one`).
3. **Coset conjugation defect $h(x, g) \in H$**: for a complemented commutator section $s$,
   `conjCosetDefect` extracts the unique element $h(x, g) = g^{-1} s(x)^{-1} g s(x) \in H$
   satisfying $s(x)^{-1} g s(x) = g h(x, g)$, proves its joint continuity on $(G / H) \times G$
   (`continuous_conjCosetDefect`), and shows that in any two-step nilpotent group
   $g \mapsto h(x, g)$ is multiplicative (`conjCosetDefect_mul_right_of_isTwoStepNilpotent`) and
   trivial on the center (`conjCosetDefect_eq_one_of_mem_center`).
4. **Generalized isotropic transform $\wideparen{k}$**: for a character $\chi : H \to \mathbb{C}$
   and measure $\nu$ on $G / H$, `parenTransform` defines
   $\wideparen{k}(g) = \int_{G/H} k(x) \chi(h(x, g))\, d\nu(x)$, establishes the unconditional
   pointwise bound $\|\wideparen{k}(g)\| \le \int \|k\|\, d\nu$ for unitary characters $\chi$
   (`norm_parenTransform_le`), and lifts $\wideparen{\cdot}$ on first-countable topological groups
   to the norm-contractive continuous linear operator
   `parenTransformBCF : (G ⧸ H →₁[ν] ℂ) →L[ℂ] (G →ᵇ ℂ)` into bounded continuous functions.

## Main declarations

* `instOpensMeasurableSpaceQuotientGroup`, `isEmbedding_of_continuous_rightInverse`,
  `t2Space_of_continuous_rightInverse`, `r1Space_of_continuous_rightInverse`,
  `borelSpace_of_continuous_rightInverse`, `isMulCommutative_quotient_of_commutator_le`,
  `isUnimodularGroup_quotient_of_commutator_le`: topological, Borel, and unimodular quotient
  transfer under continuous coset sections and commutator containment.
* `IsTwoStepNilpotent`, `IsTwoStepNilpotent.commutatorElement_mem_center`,
  `IsComplementedCommutatorSection`, `HasComplementedCommutatorProperty`,
  `IsComplementedCommutatorSection.normal`, `IsComplementedCommutatorSection.commutator_le`,
  `isComplementedCommutatorSection_of_commutator_le`,
  `hasComplementedCommutatorProperty_iff_commutator_le`,
  `hasComplementedCommutatorProperty_top`,
  `isComplementedCommutatorSection_center_of_isTwoStepNilpotent`,
  `commutator_ne_top_of_isNilpotent`, `nontrivial_quotient_commutator_of_isNilpotent`,
  `not_hasComplementedCommutatorProperty_zpowers_one`: complemented commutator sections and
  subgroups, characterizations, nilpotent abelianization non-triviality, and topological section
  obstruction.
* `conjCosetDefect`, `conj_section_eq_mul_conjCosetDefect`,
  `conj_section_eq_mul_iff_eq_conjCosetDefect`, `existsUnique_conj_section_eq_mul`,
  `continuous_conjCosetDefect`, `conjCosetDefect_mul_right_of_isTwoStepNilpotent`: unique coset
  conjugation defect, joint continuity, and two-step nilpotent multiplicativity.
* `parenTransform`, `norm_parenTransform_le`, `continuous_parenTransform`, `parenTransformBCF`,
  `norm_parenTransformBCF_le`: generalized isotropic transform $\wideparen{k}$ on $G / H$ and
  bounded continuous $L^1$-contraction.

## Source correspondence

* Section 2 (lines 264–270 of `nilpotent-boundedness-howe.tex`) & Section 3, Definition 2
  (Eq. (9), lines 329–338):
  `isEmbedding_of_continuous_rightInverse`, `borelSpace_of_continuous_rightInverse`,
  `IsComplementedCommutatorSection`, `HasComplementedCommutatorProperty`.
* Section 3, commutator subgroup remarks and nilpotent specialization (lines 339–345):
  `IsComplementedCommutatorSection.normal`, `IsComplementedCommutatorSection.commutator_le`,
  `isComplementedCommutatorSection_of_commutator_le`,
  `hasComplementedCommutatorProperty_iff_commutator_le`,
  `nontrivial_quotient_of_ne_top`, `commutator_ne_top_of_isNilpotent`,
  `nontrivial_quotient_commutator_of_isNilpotent`,
  `not_hasComplementedCommutatorProperty_zpowers_one`,
  `isMulCommutative_quotient_of_commutator_le`, `isUnimodularGroup_quotient_of_commutator_le`.
* Section 3, coset conjugation defect identity (Eq. (10), lines 347–353):
  `conjCosetDefect`, `conj_section_eq_mul_conjCosetDefect`,
  `conj_section_eq_mul_iff_eq_conjCosetDefect`, `existsUnique_conj_section_eq_mul`,
  `continuous_conjCosetDefect`.
* Section 3, generalized isotropic transform and two-step nilpotent discussion
  (Eq. (11), lines 354–363):
  `conjCosetDefect_mul_right_of_isTwoStepNilpotent`, `parenTransform`,
  `norm_parenTransform_le`, `continuous_parenTransform`, `parenTransformBCF`,
  `norm_parenTransformBCF_le`.

## Formalization notes

In Section 3 (`arXiv:1307.3882v1`), immediately after Definition 2, the remark that
$H = \exp([\mathfrak{g}, \mathfrak{g}])$ "as well as any larger subgroup" has the complemented
commutator property implicitly restricts to subgroups admitting a continuous global coset section
$s : G / H \to G$ (such as closed connected subgroups of an exponential Lie group via Kirillov,
§13.2, cited in Section 2). Here `hasComplementedCommutatorProperty_iff_commutator_le` shows that
$[G, G] \le H$ is the exact algebraic condition for every continuous section to satisfy the coset
conjugation law, while `not_hasComplementedCommutatorProperty_zpowers_one` records that the
disconnected closed subgroup $\mathbb{Z} \le \mathbb{R}$ on the abelian exponential Lie group
$\mathbb{R}$ satisfies $[G, G] = \bot \le H$ without admitting any continuous coset section.
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction commutatorElement

/-! ### Quotient coset embeddings, Borel measurability, and unimodularity -/

/-- When a topological group $G$ carries an opens-measurable $\sigma$-algebra, every left-coset
quotient $G / H$ equipped with `QuotientGroup.measurableSpace` is also an
`OpensMeasurableSpace`. -/
scoped instance instOpensMeasurableSpaceQuotientGroup {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (H : Subgroup G) :
    OpensMeasurableSpace (G ⧸ H) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hU ↦
    measurableSet_quotient.mpr (hU.preimage QuotientGroup.continuous_mk).measurableSet⟩

section QuotientSectionTransfer

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {s : G ⧸ H → G}

/-- A continuous right inverse $s : G / H \to G$ to `QuotientGroup.mk` is a topological
embedding. -/
theorem isEmbedding_of_continuous_rightInverse (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) : Topology.IsEmbedding s :=
  hs_inv.isEmbedding QuotientGroup.continuous_mk hs_cont

/-- A continuous coset section transfers `T2Space` from $G$ to $G / H$. -/
theorem t2Space_of_continuous_rightInverse [T2Space G] (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) : T2Space (G ⧸ H) :=
  (isEmbedding_of_continuous_rightInverse hs_cont hs_inv).t2Space

/-- A continuous coset section transfers `R1Space` from $G$ to $G / H$. -/
theorem r1Space_of_continuous_rightInverse [R1Space G] (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) : R1Space (G ⧸ H) :=
  (isEmbedding_of_continuous_rightInverse hs_cont hs_inv).r1Space

/-- If $G$ is a Borel space and $G \to G / H$ admits a continuous right inverse, then the quotient
measurable space on $G / H$ coincides with its Borel $\sigma$-algebra. -/
theorem borelSpace_of_continuous_rightInverse [MeasurableSpace G] [BorelSpace G]
    (hs_cont : Continuous s) (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) :
    BorelSpace (G ⧸ H) := by
  refine ⟨le_antisymm (fun A hA ↦ ?_) (instOpensMeasurableSpaceQuotientGroup H).1⟩
  have hpre : s ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A) = A := by ext x; simp [hs_inv x]
  rw [← hpre]
  have hmG : @MeasurableSet G (borel G) ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A) := by
    rw [← BorelSpace.measurable_eq (α := G)]
    exact measurableSet_quotient.mp hA
  exact hs_cont.borel_measurable hmG

end QuotientSectionTransfer

/-- When $H$ is normal in $G$ and contains $[G, G]$, the quotient $G / H$ is commutative. -/
theorem isMulCommutative_quotient_of_commutator_le {G : Type*} [Group G] {H : Subgroup G}
    [H.Normal] (hcomm : commutator G ≤ H) : IsMulCommutative (G ⧸ H) := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    show (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ by rw [commutatorElement_def]; group]
  exact hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

open scoped IsMulCommutative in
/-- When $H$ is a normal subgroup of a locally compact topological group $G$ containing $[G, G]$,
the locally compact commutative quotient group $G / H$ is unimodular. -/
theorem isUnimodularGroup_quotient_of_commutator_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Subgroup G} [H.Normal]
    (hcomm : commutator G ≤ H) : IsUnimodularGroup (G ⧸ H) := by
  have : IsMulCommutative (G ⧸ H) := isMulCommutative_quotient_of_commutator_le hcomm
  exact isUnimodularGroup_of_commGroup (G ⧸ H)

/-! ### Complemented commutator sections and algebraic-topological characterizations -/

section AlgebraicCharacterization

variable {G : Type*} [Group G] {H : Subgroup G} {s : G ⧸ H → G}

/-- Purely algebraic normality criterion: if $s : G / H \to G$ is a right inverse to the coset
projection $G \to G / H$ such that conjugation by $s(x)$ preserves every left coset of $H$, then
$H$ is a normal subgroup of $G$. -/
theorem normal_of_rightInverse_conj_mk_eq
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (hs_conj : ∀ (x : G ⧸ H) (g : G), (((s x)⁻¹ * g * s x : G) : G ⧸ H) = (g : G ⧸ H)) :
    H.Normal := by
  refine ⟨fun h hh g ↦ ?_⟩
  let a : G := g⁻¹
  let x : G ⧸ H := (a : G ⧸ H)
  have hh₀ : (s x)⁻¹ * a ∈ H := QuotientGroup.eq.mp (hs_inv x)
  have hconj : (s x)⁻¹ * h * s x ∈ H := by
    have hinv := H.mul_mem (QuotientGroup.eq.mp (hs_conj x h)) (H.inv_mem hh)
    rw [mul_inv_cancel_right] at hinv
    simpa only [inv_inv] using H.inv_mem hinv
  have ha : g * h * g⁻¹ = ((s x)⁻¹ * a)⁻¹ * ((s x)⁻¹ * h * s x) * ((s x)⁻¹ * a) := by
    simp only [a]; group
  rw [ha]
  exact H.mul_mem (H.mul_mem (H.inv_mem hh₀) hconj) hh₀

/-- Purely algebraic commutator bound: if $s : G / H \to G$ is a right inverse to $G \to G / H$
such that conjugation by $s(x)$ preserves every left coset of $H$, then $[G, G] \le H$. -/
theorem commutator_le_of_rightInverse_conj_mk_eq
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (hs_conj : ∀ (x : G ⧸ H) (g : G), (((s x)⁻¹ * g * s x : G) : G ⧸ H) = (g : G ⧸ H)) :
    commutator G ≤ H := by
  have hN : H.Normal := normal_of_rightInverse_conj_mk_eq hs_inv hs_conj
  have hcomm_inv : ∀ a b : G, b⁻¹ * a⁻¹ * b * a ∈ H := fun a b ↦ by
    let x : G ⧸ H := (a : G ⧸ H)
    have hh₀ : (s x)⁻¹ * a ∈ H := QuotientGroup.eq.mp (hs_inv x)
    have hdef : b⁻¹ * (s x)⁻¹ * b * s x ∈ H := by
      simpa only [mul_assoc] using QuotientGroup.eq.mp (hs_conj x b).symm
    have hnorm : b⁻¹ * ((s x)⁻¹ * a)⁻¹ * b ∈ H := by
      simpa only [inv_inv] using hN.conj_mem _ (H.inv_mem hh₀) b⁻¹
    have hdecomp : b⁻¹ * a⁻¹ * b * a =
        (b⁻¹ * ((s x)⁻¹ * a)⁻¹ * b) * (b⁻¹ * (s x)⁻¹ * b * s x) * ((s x)⁻¹ * a) := by group
    rw [hdecomp]
    exact H.mul_mem (H.mul_mem hnorm hdef) hh₀
  refine Subgroup.commutator_le.mpr fun p _ q _ ↦ ?_
  simpa only [commutatorElement_def, inv_inv, mul_assoc] using hcomm_inv q⁻¹ p⁻¹

/-- For any proper subgroup $H \ne \top$ of $G$, the left-coset space $G / H$ is nontrivial. -/
theorem nontrivial_quotient_of_ne_top (hH : H ≠ ⊤) : Nontrivial (G ⧸ H) := by
  have hex : ∃ g : G, g ∉ H := by
    by_contra! hall
    exact hH (eq_top_iff.mpr fun g _ ↦ hall g)
  obtain ⟨g, hg⟩ := hex
  exact ⟨(1 : G), (g : G ⧸ H), fun heq ↦ hg (by simpa using QuotientGroup.eq.mp heq)⟩

end AlgebraicCharacterization

/-! ### Two-step nilpotent groups -/

section TwoStepNilpotent

/-- A group $G$ is **two-step nilpotent** (of nilpotency class at most $2$) if its commutator
subgroup $[G, G]$ is contained in its center $Z(G)$. -/
class IsTwoStepNilpotent (G : Type*) [Group G] : Prop where
  /-- The commutator subgroup of a two-step nilpotent group lies in its center. -/
  commutator_le_center : commutator G ≤ Subgroup.center G

namespace IsTwoStepNilpotent

/-- Every commutator element `⁅a, b⁆` in a two-step nilpotent group lies in `Subgroup.center G`. -/
theorem commutatorElement_mem_center {G : Type*} [Group G] [IsTwoStepNilpotent G] (a b : G) :
    ⁅a, b⁆ ∈ Subgroup.center G :=
  commutator_le_center (G := G)
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

end IsTwoStepNilpotent

end TwoStepNilpotent

section TopologicalDefs

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A map $s : G / H \to G$ is a **complemented commutator section** for $H \le G$ if $s$ is
continuous, is a right inverse to the canonical quotient map $G \to G / H$, and satisfies
$((s(x)^{-1} g s(x)) : G / H) = (g : G / H)$ for all $x \in G / H$ and $g \in G$. -/
def IsComplementedCommutatorSection (H : Subgroup G) (s : G ⧸ H → G) : Prop :=
  Continuous s ∧ RightInverse s (QuotientGroup.mk : G → G ⧸ H) ∧
    ∀ (x : G ⧸ H) (g : G), (((s x)⁻¹ * g * s x : G) : G ⧸ H) = (g : G ⧸ H)

/-- Propositional equality unfolding of `IsComplementedCommutatorSection`. -/
theorem isComplementedCommutatorSection_def (H : Subgroup G) (s : G ⧸ H → G) :
    IsComplementedCommutatorSection H s =
      (Continuous s ∧ RightInverse s (QuotientGroup.mk : G → G ⧸ H) ∧
        ∀ (x : G ⧸ H) (g : G), (((s x)⁻¹ * g * s x : G) : G ⧸ H) = (g : G ⧸ H)) := Eq.refl _

/-- Logical equivalence unfolding of `IsComplementedCommutatorSection`. -/
@[simp, grind =]
theorem isComplementedCommutatorSection_iff {H : Subgroup G} {s : G ⧸ H → G} :
    IsComplementedCommutatorSection H s ↔
      Continuous s ∧ RightInverse s (QuotientGroup.mk : G → G ⧸ H) ∧
        ∀ (x : G ⧸ H) (g : G), (((s x)⁻¹ * g * s x : G) : G ⧸ H) = (g : G ⧸ H) := Iff.rfl

namespace IsComplementedCommutatorSection

/-- A complemented commutator section is continuous. -/
theorem continuous {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) : Continuous s := hs.1

/-- A complemented commutator section is a right inverse to `QuotientGroup.mk`. -/
theorem rightInverse {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) :
    RightInverse s (QuotientGroup.mk : G → G ⧸ H) := hs.2.1

/-- Projecting `s x` back to $G / H$ recovers $x$. -/
theorem mk_apply {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) (x : G ⧸ H) : (s x : G ⧸ H) = x := hs.2.1 x

/-- Conjugation by `s x` preserves every left coset in $G / H$. -/
theorem mk_conj_eq {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) (x : G ⧸ H) (g : G) :
    (((s x)⁻¹ * g * s x : G) : G ⧸ H) = (g : G ⧸ H) := hs.2.2 x g

/-- Any subgroup admitting a complemented commutator section is normal in $G$. -/
theorem normal {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) : H.Normal :=
  normal_of_rightInverse_conj_mk_eq hs.rightInverse hs.mk_conj_eq

/-- Any subgroup admitting a complemented commutator section contains the commutator subgroup
$[G, G]$. -/
theorem commutator_le {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) : commutator G ≤ H :=
  commutator_le_of_rightInverse_conj_mk_eq hs.rightInverse hs.mk_conj_eq

end IsComplementedCommutatorSection

/-- A subgroup $H \le G$ has the **complemented commutator property** if it admits a complemented
commutator section $s : G / H \to G$. -/
def HasComplementedCommutatorProperty (H : Subgroup G) : Prop :=
  ∃ s : G ⧸ H → G, IsComplementedCommutatorSection H s

/-- Propositional equality unfolding of `HasComplementedCommutatorProperty`. -/
theorem hasComplementedCommutatorProperty_def (H : Subgroup G) :
    HasComplementedCommutatorProperty H =
      ∃ s : G ⧸ H → G, IsComplementedCommutatorSection H s := Eq.refl _

/-- Logical equivalence unfolding of `HasComplementedCommutatorProperty`. -/
@[simp, grind =]
theorem hasComplementedCommutatorProperty_iff {H : Subgroup G} :
    HasComplementedCommutatorProperty H ↔
      ∃ s : G ⧸ H → G, IsComplementedCommutatorSection H s := Iff.rfl

namespace HasComplementedCommutatorProperty

/-- Any subgroup with the complemented commutator property is normal in $G$. -/
theorem normal {H : Subgroup G} (hH : HasComplementedCommutatorProperty H) : H.Normal :=
  let ⟨_, hs⟩ := hH; hs.normal

/-- Any subgroup with the complemented commutator property contains $[G, G]$. -/
theorem commutator_le {H : Subgroup G} (hH : HasComplementedCommutatorProperty H) :
    commutator G ≤ H :=
  let ⟨_, hs⟩ := hH; hs.commutator_le

end HasComplementedCommutatorProperty

/-- Whenever $[G, G] \le H$, every continuous right inverse $s : G / H \to G$ to `QuotientGroup.mk`
is a complemented commutator section. -/
theorem isComplementedCommutatorSection_of_commutator_le {H : Subgroup G} {s : G ⧸ H → G}
    (hcomm : commutator G ≤ H) (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) :
    IsComplementedCommutatorSection H s := by
  refine ⟨hs_cont, hs_inv, fun x g ↦ QuotientGroup.eq.mpr ?_⟩
  have heq : ((s x)⁻¹ * g * s x)⁻¹ * g = ⁅(s x)⁻¹, g⁻¹⁆ := by rw [commutatorElement_def]; group
  rw [heq]
  exact hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- Full algebraic-topological characterization: $H \le G$ has the complemented commutator property
if and only if $[G, G] \le H$ and $G \to G / H$ admits a continuous global section. -/
theorem hasComplementedCommutatorProperty_iff_commutator_le {H : Subgroup G} :
    HasComplementedCommutatorProperty H ↔
      commutator G ≤ H ∧
        ∃ s : G ⧸ H → G, Continuous s ∧ RightInverse s (QuotientGroup.mk : G → G ⧸ H) :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨hs.commutator_le, s, hs.continuous, hs.rightInverse⟩,
    fun ⟨hcomm, s, hs_cont, hs_inv⟩ ↦
      ⟨s, isComplementedCommutatorSection_of_commutator_le hcomm hs_cont hs_inv⟩⟩

variable (G) in
/-- The constant map $x \mapsto 1$ is a complemented commutator section for $\top \le G$. -/
theorem isComplementedCommutatorSection_top :
    IsComplementedCommutatorSection (⊤ : Subgroup G) (fun _ ↦ 1) := by
  refine ⟨continuous_const, fun x ↦ ?_, fun _ _ ↦ by simp⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact QuotientGroup.eq.mpr (Subgroup.mem_top _)

variable (G) in
/-- The improper subgroup $\top \le G$ always has the complemented commutator property. -/
theorem hasComplementedCommutatorProperty_top :
    HasComplementedCommutatorProperty (⊤ : Subgroup G) :=
  ⟨fun _ ↦ 1, isComplementedCommutatorSection_top G⟩

/-- In a two-step nilpotent topological group $G$, every continuous right inverse to
$G \to G / Z(G)$ is a complemented commutator section for the center $Z(G)$. -/
theorem isComplementedCommutatorSection_center_of_isTwoStepNilpotent [IsTwoStepNilpotent G]
    {s : G ⧸ Subgroup.center G → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ Subgroup.center G)) :
    IsComplementedCommutatorSection (Subgroup.center G) s :=
  isComplementedCommutatorSection_of_commutator_le
    (IsTwoStepNilpotent.commutator_le_center (G := G)) hs_cont hs_inv

end TopologicalDefs

/-! ### Nilpotent commutator non-triviality and topological section obstruction -/

private lemma lowerCentralSeries_eq_top_of_commutator_eq_top {G : Type*} [Group G]
    (hcomm : commutator G = ⊤) : ∀ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n = ⊤
  | 0 => Subgroup.lowerCentralSeries_zero ⊤
  | n + 1 => by
    rw [Subgroup.lowerCentralSeries_succ, lowerCentralSeries_eq_top_of_commutator_eq_top hcomm n]
    exact hcomm

/-- Every nontrivial nilpotent group $G$ has a proper commutator subgroup $[G, G] \ne \top$. -/
theorem commutator_ne_top_of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G]
    [Nontrivial G] : commutator G ≠ ⊤ := fun htop ↦ by
  obtain ⟨n, hn⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := G)).mp inferInstance
  exact bot_ne_top (hn.symm.trans (lowerCentralSeries_eq_top_of_commutator_eq_top htop n))

/-- For every nontrivial nilpotent group $G$, the abelianization coset space $G / [G, G]$ is
nontrivial. -/
theorem nontrivial_quotient_commutator_of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G]
    [Nontrivial G] : Nontrivial (G ⧸ commutator G) :=
  nontrivial_quotient_of_ne_top commutator_ne_top_of_isNilpotent

/-- On the abelian topological group `Multiplicative ℝ`, the discrete subgroup generated by $1$
contains the commutator subgroup (`⊥ ≤ zpowers (ofAdd 1)`). -/
theorem commutator_le_zpowers_one_multiplicative_real :
    commutator (Multiplicative ℝ) ≤ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)) :=
  Subgroup.commutator_le.mpr fun a _ b _ ↦ by
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a b)]
    exact Subgroup.one_mem _

/-- Topological section obstruction: although `Multiplicative ℝ` is abelian so
`commutator (Multiplicative ℝ) ≤ Subgroup.zpowers (Multiplicative.ofAdd 1)`, the subgroup
`Subgroup.zpowers (Multiplicative.ofAdd 1)` does **not** have the complemented commutator property
because the circle quotient $\mathbb{R} / \mathbb{Z}$ admits no continuous section into
$\mathbb{R}$. -/
theorem not_hasComplementedCommutatorProperty_zpowers_one :
    ¬ HasComplementedCommutatorProperty (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) := by
  rintro ⟨s, hs⟩
  let H : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  let φ : ℝ → ℝ := fun t ↦
    Multiplicative.toAdd (s (QuotientGroup.mk (Multiplicative.ofAdd t) : Multiplicative ℝ ⧸ H)) - t
  have hφ_cont : Continuous φ :=
    (continuous_toAdd.comp
      (hs.continuous.comp (QuotientGroup.continuous_mk.comp continuous_ofAdd))).sub continuous_id
  have hφ_int : ∀ t : ℝ, ∃ k : ℤ, φ t = k := fun t ↦ by
    have hrel : (Multiplicative.ofAdd t)⁻¹ *
        s (QuotientGroup.mk (Multiplicative.ofAdd t) : Multiplicative ℝ ⧸ H) ∈ H :=
      QuotientGroup.eq.mp (hs.rightInverse (QuotientGroup.mk (Multiplicative.ofAdd t))).symm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hrel
    have hadd := congrArg Multiplicative.toAdd hk
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, toAdd_mul, toAdd_inv] at hadd
    exact ⟨k, by dsimp only [φ]; linarith⟩
  have hmk01 : (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℝ)) : Multiplicative ℝ ⧸ H) =
      QuotientGroup.mk (Multiplicative.ofAdd (0 : ℝ)) :=
    QuotientGroup.eq.mpr (by
      simpa only [ofAdd_zero, mul_one] using
        H.inv_mem (Subgroup.mem_zpowers (Multiplicative.ofAdd (1 : ℝ))))
  obtain ⟨k₀, hφ0⟩ := hφ_int 0
  have hφ1 : φ 1 = (k₀ : ℝ) - 1 := by dsimp only [φ] at hφ0 ⊢; rw [hmk01]; linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hφ_cont.continuousOn
    (⟨by linarith, by linarith⟩ : (k₀ : ℝ) - 1 / 2 ∈ Icc (φ 1) (φ 0))
  obtain ⟨k₁, hk₁⟩ := hφ_int t
  have hint : 2 * k₀ - 2 * k₁ = 1 :=
    Int.cast_injective (by push_cast; linarith [ht, hk₁] : ((2 * k₀ - 2 * k₁ : ℤ) : ℝ) = (1 : ℤ))
  omega

/-! ### Unique coset conjugation defect $h(x, g) \in H$ -/

section ConjCosetDefect

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {s : G ⧸ H → G}

/-- For a complemented commutator section $s : G / H \to G$, the element
$g^{-1} s(x)^{-1} g s(x)$ belongs to $H$ for all $x \in G / H$ and $g \in G$. -/
theorem conjCosetDefect_mem (hs : IsComplementedCommutatorSection H s) (x : G ⧸ H) (g : G) :
    g⁻¹ * (s x)⁻¹ * g * s x ∈ H := by
  simpa only [mul_assoc] using QuotientGroup.eq.mp (hs.mk_conj_eq x g).symm

/-- The **coset conjugation defect** $h(x, g) = g^{-1} s(x)^{-1} g s(x) \in H$ associated to a
complemented commutator section $s : G / H \to G$. -/
def conjCosetDefect (hs : IsComplementedCommutatorSection H s) (x : G ⧸ H) (g : G) : H :=
  ⟨g⁻¹ * (s x)⁻¹ * g * s x, conjCosetDefect_mem hs x g⟩

/-- Subtype unfolding of `conjCosetDefect`. -/
theorem conjCosetDefect_def (hs : IsComplementedCommutatorSection H s) (x : G ⧸ H) (g : G) :
    conjCosetDefect hs x g = ⟨g⁻¹ * (s x)⁻¹ * g * s x, conjCosetDefect_mem hs x g⟩ := Eq.refl _

/-- Coercion of `conjCosetDefect` to the ambient group $G$. -/
@[simp, grind =]
theorem coe_conjCosetDefect (hs : IsComplementedCommutatorSection H s) (x : G ⧸ H) (g : G) :
    (conjCosetDefect hs x g : G) = g⁻¹ * (s x)⁻¹ * g * s x := Eq.refl _

/-- Exact conjugation-multiplication identity $s(x)^{-1} g s(x) = g \cdot h(x, g)$ in $G$. -/
theorem conj_section_eq_mul_conjCosetDefect (hs : IsComplementedCommutatorSection H s)
    (x : G ⧸ H) (g : G) : (s x)⁻¹ * g * s x = g * (conjCosetDefect hs x g : G) := by
  rw [coe_conjCosetDefect]; group

/-- Uniqueness of the coset conjugation defect: for $h \in H$, $s(x)^{-1} g s(x) = g h$ holds if
and only if $h = h(x, g)$. -/
theorem conj_section_eq_mul_iff_eq_conjCosetDefect (hs : IsComplementedCommutatorSection H s)
    (x : G ⧸ H) (g : G) (h : H) :
    (s x)⁻¹ * g * s x = g * (h : G) ↔ h = conjCosetDefect hs x g := by
  rw [conj_section_eq_mul_conjCosetDefect hs x g, mul_right_inj, Subtype.ext_iff, eq_comm]

/-- Existence and uniqueness of $h \in H$ satisfying $s(x)^{-1} g s(x) = g h$. -/
theorem existsUnique_conj_section_eq_mul (hs : IsComplementedCommutatorSection H s)
    (x : G ⧸ H) (g : G) : ∃! h : H, (s x)⁻¹ * g * s x = g * (h : G) :=
  ⟨conjCosetDefect hs x g, conj_section_eq_mul_conjCosetDefect hs x g,
    fun _ hh ↦ (conj_section_eq_mul_iff_eq_conjCosetDefect hs x g _).mp hh⟩

/-- Evaluating `conjCosetDefect` at the identity $1 \in G$ gives $1 \in H$. -/
@[simp]
theorem conjCosetDefect_one_right (hs : IsComplementedCommutatorSection H s) (x : G ⧸ H) :
    conjCosetDefect hs x 1 = 1 := by ext; simp

/-- When $g \in Z(G)$ lies in the center of $G$, the coset conjugation defect $h(x, g)$ is $1$. -/
theorem conjCosetDefect_eq_one_of_mem_center (hs : IsComplementedCommutatorSection H s)
    (x : G ⧸ H) {g : G} (hg : g ∈ Subgroup.center G) : conjCosetDefect hs x g = 1 := by
  ext; simp only [coe_conjCosetDefect, Subgroup.coe_one]
  have hcomm : (s x)⁻¹ * g = g * (s x)⁻¹ := Subgroup.mem_center_iff.mp hg (s x)⁻¹
  calc g⁻¹ * (s x)⁻¹ * g * s x
      = g⁻¹ * ((s x)⁻¹ * g) * s x := by group
    _ = g⁻¹ * (g * (s x)⁻¹) * s x := by rw [hcomm]
    _ = 1 := by group

/-- In a two-step nilpotent group $G$, the coset conjugation defect $g \mapsto h(x, g)$ is a group
homomorphism $G \to H$: $h(x, g_1 g_2) = h(x, g_1) h(x, g_2)$ for all $x \in G / H$ and
$g_1, g_2 \in G$. -/
theorem conjCosetDefect_mul_right_of_isTwoStepNilpotent [IsTwoStepNilpotent G]
    (hs : IsComplementedCommutatorSection H s) (x : G ⧸ H) (g₁ g₂ : G) :
    conjCosetDefect hs x (g₁ * g₂) =
      conjCosetDefect hs x g₁ * conjCosetDefect hs x g₂ := by
  ext; simp only [coe_conjCosetDefect, Subgroup.coe_mul]
  have hc_mem : g₁⁻¹ * (s x)⁻¹ * g₁ * s x ∈ Subgroup.center G := by
    rw [show g₁⁻¹ * (s x)⁻¹ * g₁ * s x = ⁅g₁⁻¹, (s x)⁻¹⁆ by rw [commutatorElement_def]; group]
    exact IsTwoStepNilpotent.commutatorElement_mem_center g₁⁻¹ (s x)⁻¹
  have hc_comm : g₂⁻¹ * (g₁⁻¹ * (s x)⁻¹ * g₁ * s x) =
      (g₁⁻¹ * (s x)⁻¹ * g₁ * s x) * g₂⁻¹ := Subgroup.mem_center_iff.mp hc_mem g₂⁻¹
  calc (g₁ * g₂)⁻¹ * (s x)⁻¹ * (g₁ * g₂) * s x
      = (g₂⁻¹ * (g₁⁻¹ * (s x)⁻¹ * g₁ * s x)) * ((s x)⁻¹ * g₂ * s x) := by group
    _ = ((g₁⁻¹ * (s x)⁻¹ * g₁ * s x) * g₂⁻¹) * ((s x)⁻¹ * g₂ * s x) := by rw [hc_comm]
    _ = (g₁⁻¹ * (s x)⁻¹ * g₁ * s x) * (g₂⁻¹ * (s x)⁻¹ * g₂ * s x) := by group

/-- Joint continuity of the coset conjugation defect $(x, g) \mapsto h(x, g) \in H$ on a
topological group $G$. -/
@[continuity, fun_prop]
theorem continuous_conjCosetDefect [IsTopologicalGroup G]
    (hs : IsComplementedCommutatorSection H s) :
    Continuous fun p : (G ⧸ H) × G ↦ conjCosetDefect hs p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hs_fst : Continuous fun p : (G ⧸ H) × G ↦ s p.1 := hs.continuous.comp continuous_fst
  exact (((continuous_snd.inv.mul hs_fst.inv).mul continuous_snd).mul hs_fst)

end ConjCosetDefect

/-! ### Generalized isotropic transform $\wideparen{k}$ -/

section ParenTransform

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {s : G ⧸ H → G}

/-- The **generalized isotropic integral transform**
$\wideparen{k}(g) = \int_{G / H} k(x)\, \chi(g^{-1} s(x)^{-1} g s(x))\, d\nu(x)$ associated to a
complemented commutator section $s : G / H \to G$, a character $\chi : H \to \mathbb{C}$, and a
measure $\nu$ on $G / H$. -/
noncomputable def parenTransform (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ)
    [MeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) (k : G ⧸ H → ℂ) (g : G) : ℂ :=
  ∫ x, k x * χ (conjCosetDefect hs x g) ∂ν

/-- Function-level unfolding of `parenTransform`. -/
theorem parenTransform_def (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ)
    [MeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) (k : G ⧸ H → ℂ) :
    parenTransform hs χ ν k = fun g ↦ ∫ x, k x * χ (conjCosetDefect hs x g) ∂ν := Eq.refl _

/-- Pointwise integral formula for `parenTransform`. -/
@[simp, grind =]
theorem parenTransform_apply (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ)
    [MeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) (k : G ⧸ H → ℂ) (g : G) :
    parenTransform hs χ ν k g = ∫ x, k x * χ (conjCosetDefect hs x g) ∂ν := Eq.refl _

/-- Almost-everywhere congruence of kernels preserves `parenTransform`. -/
theorem parenTransform_congr_ae (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ)
    [MeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) {k₁ k₂ : G ⧸ H → ℂ} (hk : k₁ =ᵐ[ν] k₂) :
    parenTransform hs χ ν k₁ = parenTransform hs χ ν k₂ :=
  funext fun _ ↦ integral_congr_ae (hk.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Evaluating `parenTransform` at $1 \in G$ recovers the integral $\int k\, d\nu$. -/
theorem parenTransform_one (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ)
    [MeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) (k : G ⧸ H → ℂ) :
    parenTransform hs χ ν k 1 = ∫ x, k x ∂ν := by simp

/-- Unconditional pointwise norm bound: for any unitary character $\chi : H \to \mathbb{C}$,
$\|\wideparen{k}(g)\| \le \int_{G / H} \|k(x)\|\, d\nu(x)$ for every $g \in G$, with no
countability or measurability assumptions on $G$ or $G / H$. -/
theorem norm_parenTransform_le (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) [MeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H))
    (k : G ⧸ H → ℂ) (g : G) :
    ‖parenTransform hs χ ν k g‖ ≤ ∫ x, ‖k x‖ ∂ν := by
  rw [parenTransform_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1 with x
  rw [norm_mul, ((isUnitaryChar_iff χ).mp hχ).2, mul_one]

section ContinuousAndBCF

variable [IsTopologicalGroup G]

/-- For an integrable kernel $k \in L^1(G / H, \nu)$ on an opens-measurable quotient space and a
unitary character $\chi$, the integrand $x \mapsto k(x) \chi(h(x, g))$ is integrable for every
$g \in G$. -/
theorem integrable_parenTransform_integrand (hs : IsComplementedCommutatorSection H s)
    {χ : H →* ℂ} (hχ : IsUnitaryChar χ) [MeasurableSpace (G ⧸ H)]
    [OpensMeasurableSpace (G ⧸ H)] {ν : Measure (G ⧸ H)} {k : G ⧸ H → ℂ}
    (hk : Integrable k ν) (g : G) :
    Integrable (fun x ↦ k x * χ (conjCosetDefect hs x g)) ν := by
  obtain ⟨hχ_cont, hχ_norm⟩ := (isUnitaryChar_iff χ).mp hχ
  have hchar_cont : Continuous fun x : G ⧸ H ↦ χ (conjCosetDefect hs x g) :=
    hχ_cont.comp ((continuous_conjCosetDefect hs).comp (continuous_id.prodMk continuous_const))
  refine hk.norm.mono' (hk.aestronglyMeasurable.mul hchar_cont.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, hχ_norm, mul_one]

/-- Dominated continuity of $\wideparen{k} : G \to \mathbb{C}$ on a first-countable topological
group $G$ whenever $k \in L^1(G / H, \nu)$ and $\chi$ is a unitary character. -/
theorem continuous_parenTransform [FirstCountableTopology G]
    (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) [MeasurableSpace (G ⧸ H)]
    [OpensMeasurableSpace (G ⧸ H)] {ν : Measure (G ⧸ H)} {k : G ⧸ H → ℂ}
    (hk : Integrable k ν) :
    Continuous (parenTransform hs χ ν k) := by
  obtain ⟨hχ_cont, hχ_norm⟩ := (isUnitaryChar_iff χ).mp hχ
  refine MeasureTheory.continuous_of_dominated
    (fun g ↦ (integrable_parenTransform_integrand hs hχ hk g).aestronglyMeasurable)
    (fun g ↦ Filter.Eventually.of_forall fun x ↦ by rw [norm_mul, hχ_norm, mul_one])
    hk.norm (Filter.Eventually.of_forall fun x ↦ ?_)
  exact continuous_const.mul
    (hχ_cont.comp ((continuous_conjCosetDefect hs).comp (continuous_const.prodMk continuous_id)))

/-- The generalized isotropic transform as a norm-contractive continuous $\mathbb{C}$-linear
operator `(G ⧸ H →₁[ν] ℂ) →L[ℂ] (G →ᵇ ℂ)` from $L^1(G / H, \nu)$ into the Banach space of bounded
continuous complex-valued functions on $G$. -/
noncomputable def parenTransformBCF [FirstCountableTopology G]
    (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) [MeasurableSpace (G ⧸ H)]
    [OpensMeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) :
    (G ⧸ H →₁[ν] ℂ) →L[ℂ] (G →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun k ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (parenTransform hs χ ν k)
        (continuous_parenTransform hs hχ (L1.integrable_coeFn k)) ‖k‖
        (fun g ↦ (norm_parenTransform_le hs hχ ν k g).trans_eq (L1.norm_eq_integral_norm k).symm)
      map_add' := fun k₁ k₂ ↦ by
        ext g; simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, add_apply]
        rw [parenTransform_congr_ae hs χ ν (Lp.coeFn_add k₁ k₂)]
        simp only [parenTransform_apply, Pi.add_apply, add_mul]
        exact integral_add
          (integrable_parenTransform_integrand hs hχ (L1.integrable_coeFn k₁) g)
          (integrable_parenTransform_integrand hs hχ (L1.integrable_coeFn k₂) g)
      map_smul' := fun c k ↦ by
        ext g; simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, RingHom.id_apply,
          smul_apply, smul_eq_mul]
        rw [parenTransform_congr_ae hs χ ν (Lp.coeFn_smul c k)]
        simp only [parenTransform_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _ }
    1 (fun k ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
        (continuous_parenTransform hs hχ (L1.integrable_coeFn k)) (norm_nonneg k) _)

/-- Function-level unfolding of `parenTransformBCF` as `parenTransform` on the underlying
$L^1$ representative. -/
theorem parenTransformBCF_def [FirstCountableTopology G]
    (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) [MeasurableSpace (G ⧸ H)]
    [OpensMeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) (k : G ⧸ H →₁[ν] ℂ) :
    (parenTransformBCF hs hχ ν k : G → ℂ) = parenTransform hs χ ν k := Eq.refl _

/-- Pointwise evaluation formula for `parenTransformBCF`. -/
@[simp, grind =]
theorem parenTransformBCF_apply [FirstCountableTopology G]
    (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) [MeasurableSpace (G ⧸ H)]
    [OpensMeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) (k : G ⧸ H →₁[ν] ℂ) (g : G) :
    parenTransformBCF hs hχ ν k g = ∫ x, (k : G ⧸ H → ℂ) x * χ (conjCosetDefect hs x g) ∂ν :=
  Eq.refl _

/-- Evaluating `parenTransformBCF` on `hk.toL1 k` agrees everywhere with `parenTransform` of
$k$. -/
theorem parenTransformBCF_toL1 [FirstCountableTopology G]
    (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) [MeasurableSpace (G ⧸ H)]
    [OpensMeasurableSpace (G ⧸ H)] {ν : Measure (G ⧸ H)} {k : G ⧸ H → ℂ}
    (hk : Integrable k ν) (g : G) :
    parenTransformBCF hs hχ ν (hk.toL1 k) g = parenTransform hs χ ν k g := by
  change parenTransform hs χ ν (hk.toL1 k) g = parenTransform hs χ ν k g
  rw [parenTransform_congr_ae hs χ ν (hk.coeFn_toL1)]

/-- Supremum-norm contraction $\|\wideparen{k}\|_\infty \le \|k\|_{L^1(\nu)}$ for every
$k \in L^1(G / H, \nu)$. -/
theorem norm_parenTransformBCF_le [FirstCountableTopology G]
    (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) [MeasurableSpace (G ⧸ H)]
    [OpensMeasurableSpace (G ⧸ H)] (ν : Measure (G ⧸ H)) (k : G ⧸ H →₁[ν] ℂ) :
    ‖parenTransformBCF hs hχ ν k‖ ≤ ‖k‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg k)).mpr fun g ↦
    (norm_parenTransform_le hs hχ ν k g).trans_eq (L1.norm_eq_integral_norm k).symm

end ContinuousAndBCF

end ParenTransform

end Papers.arxiv_1307_3882
