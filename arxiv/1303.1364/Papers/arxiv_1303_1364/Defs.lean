module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Niroomand, Francesco G. Russo, "On
   the tensor degree of finite groups", arXiv:1303.1364v1, https://arxiv.org/abs/1303.1364v1.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ExteriorPower.MillerIsomorphism
public import PaperLib.GroupTheory.ExteriorPower.NonabelianTensorSquare
public import Mathlib.GroupTheory.CommutingProbability

/-!
# Definitions for the Tensor Degree of Finite Groups

Core definitions for Niroomand and Russo's paper *On the tensor degree of finite groups*
(`arXiv:1303.1364`), built on canonical shared carriers (`NonabelianExteriorSquare`,
`NonabelianTensorSquare`, `NonabelianExteriorSquare.exteriorCenter`, `commProb`,
`MonoidHom.IsStemExtension`, and `Group.SchurMultiplier`):

- `exteriorCentralizer` ($C_G^\wedge(x)$) and `tensorCentralizer` ($C_G^\otimes(x)$)
- `tensorCenter` ($Z^\otimes(G)$), alongside upstream `NonabelianExteriorSquare.exteriorCenter`
  ($Z^\wedge(G)$)
- `exteriorDegree` ($d^\wedge(G)$) and `tensorDegree` ($d^\otimes(G)$)
- `IsRightUnidegree`, `IsLeftUnidegree`, `IsLeftAndRightUnidegree`, `IsUnicentral`
- `IsSchurCover` (representation / Schur cover $\pi : E \to_* G$)

## Source correspondence (`main.tex`)

- Section 1 (`main.tex:100-108`): `exteriorCentralizer`, `tensorCentralizer`, `tensorCenter`,
  `exteriorDegree`, `tensorDegree`.
- Section 2 (`main.tex:175-202`): `IsSchurCover`, `IsRightUnidegree`, `IsLeftUnidegree`,
  `IsLeftAndRightUnidegree`, `IsUnicentral`.
-/

public section

namespace Papers.arxiv_1303_1364

open NonabelianExteriorSquare NonabelianTensorSquare
open scoped commutatorElement

/-! ### 1. Exterior Centralizer, Tensor Centralizer, and Tensor Center -/

section Centralizers

private lemma commute_of_wedge_eq_one {G : Type*} [Group G] {a x : G} (h : wedge a x = 1) :
    a * x = x * a := by
  have hcomm : ⁅a, x⁆ = 1 := by
    rw [← NonabelianExteriorSquare.commutatorHom_wedge a x, h, map_one]
  exact commutatorElement_eq_one_iff_mul_comm.mp hcomm

private lemma commute_of_tprod_eq_one {G : Type*} [Group G] {a x : G} (h : tprod a x = 1) :
    a * x = x * a := by
  have hcomm : ⁅a, x⁆ = 1 := by
    rw [← NonabelianTensorSquare.commutatorHom_tprod a x, h, map_one]
  exact commutatorElement_eq_one_iff_mul_comm.mp hcomm

/-- The **exterior centralizer** $C_G^\wedge(x) = \{a \in G \mid a \wedge x = 1_{G \wedge G}\}$
of an element $x \in G$. -/
def exteriorCentralizer (G : Type*) [Group G] (x : G) : Subgroup G where
  carrier := {a : G | wedge a x = 1}
  one_mem' := wedge_one_left x
  mul_mem' {a b} ha hb := by
    change wedge (a * b) x = 1
    have hax : a * x * a⁻¹ = x := by
      rw [commute_of_wedge_eq_one ha, mul_inv_cancel_right]
    have hconj : wedge (a * b * a⁻¹) (a * x * a⁻¹) = 1 := by
      rw [← NonabelianExteriorSquare.conjAut_apply_wedge, hb, map_one]
    rw [hax] at hconj
    rw [wedge_mul_left, hax, hconj, ha, mul_one]
  inv_mem' {a} ha := by
    change wedge a⁻¹ x = 1
    have hax : a⁻¹ * x * a = x := by
      have ha' := commute_of_wedge_eq_one ha
      calc a⁻¹ * x * a = a⁻¹ * (a * x) := by rw [ha', mul_assoc]
        _ = x := inv_mul_cancel_left a x
    rw [wedge_inv_left, hax, ha, inv_one]

/-- Definitional unfolding of `exteriorCentralizer`. -/
lemma exteriorCentralizer_def (G : Type*) [Group G] (x : G) :
    (exteriorCentralizer G x : Set G) = {a : G | wedge a x = 1} := by
  rfl

/-- Membership characterization for `exteriorCentralizer`:
$a \in C_G^\wedge(x) \iff a \wedge x = 1$. -/
@[simp, grind =]
theorem mem_exteriorCentralizer_iff {G : Type*} [Group G] {a x : G} :
    a ∈ exteriorCentralizer G x ↔ wedge a x = 1 := by
  rfl

/-- The **tensor centralizer** $C_G^\otimes(x) = \{a \in G \mid a \otimes x = 1_{G \otimes G}\}$
of an element $x \in G$. -/
def tensorCentralizer (G : Type*) [Group G] (x : G) : Subgroup G where
  carrier := {a : G | tprod a x = 1}
  one_mem' := tprod_one_left x
  mul_mem' {a b} ha hb := by
    change tprod (a * b) x = 1
    have hax : a * x * a⁻¹ = x := by
      rw [commute_of_tprod_eq_one ha, mul_inv_cancel_right]
    have hconj : tprod (a * b * a⁻¹) (a * x * a⁻¹) = 1 := by
      rw [← NonabelianTensorSquare.conjAut_apply_tprod, hb, map_one]
    rw [hax] at hconj
    rw [tprod_mul_left, hax, hconj, ha, mul_one]
  inv_mem' {a} ha := by
    change tprod a⁻¹ x = 1
    have hax : a⁻¹ * x * a = x := by
      have ha' := commute_of_tprod_eq_one ha
      calc a⁻¹ * x * a = a⁻¹ * (a * x) := by rw [ha', mul_assoc]
        _ = x := inv_mul_cancel_left a x
    rw [tprod_inv_left, hax, ha, inv_one]

/-- Definitional unfolding of `tensorCentralizer`. -/
lemma tensorCentralizer_def (G : Type*) [Group G] (x : G) :
    (tensorCentralizer G x : Set G) = {a : G | tprod a x = 1} := by
  rfl

/-- Membership characterization for `tensorCentralizer`:
$a \in C_G^\otimes(x) \iff a \otimes x = 1$. -/
@[simp, grind =]
theorem mem_tensorCentralizer_iff {G : Type*} [Group G] {a x : G} :
    a ∈ tensorCentralizer G x ↔ tprod a x = 1 := by
  rfl

/-- The **tensor center** $Z^\otimes(G) = \{g \in G \mid \forall y \in G,\; g \otimes y = 1\}$
of a group $G$. -/
def tensorCenter (G : Type*) [Group G] : Subgroup G where
  carrier := {g : G | ∀ y : G, tprod g y = 1}
  one_mem' y := tprod_one_left y
  mul_mem' {g₁ g₂} hg₁ hg₂ y := by
    have hc : g₁ * g₂ * g₁⁻¹ = g₂ := by
      rw [commute_of_tprod_eq_one (hg₁ g₂), mul_inv_cancel_right]
    rw [tprod_mul_left, hc, hg₂ (g₁ * y * g₁⁻¹), hg₁ y, mul_one]
  inv_mem' {g} hg y := by
    rw [tprod_inv_left, hg (g⁻¹ * y * g), inv_one]

/-- Definitional unfolding of `tensorCenter`. -/
lemma tensorCenter_def (G : Type*) [Group G] :
    (tensorCenter G : Set G) = {g : G | ∀ y : G, tprod g y = 1} := by
  rfl

/-- Membership characterization for `tensorCenter`:
$g \in Z^\otimes(G)$ if and only if $g \otimes y = 1$ for all $y \in G$. -/
@[simp, grind =]
theorem mem_tensorCenter_iff {G : Type*} [Group G] {g : G} :
    g ∈ tensorCenter G ↔ ∀ y : G, tprod g y = 1 := by
  rfl

end Centralizers

/-! ### 2. Exterior Degree and Tensor Degree -/

section Degrees

/-- The **exterior degree**
$d^\wedge(G) = |\{(x, y) \in G \times G \mid x \wedge y = 1_{G \wedge G}\}| / |G|^2$. -/
noncomputable def exteriorDegree (G : Type*) [Group G] : ℚ :=
  (Nat.card { p : G × G // wedge p.1 p.2 = 1 } : ℚ) / (Nat.card G : ℚ) ^ 2

/-- Definitional formula for `exteriorDegree`. -/
theorem exteriorDegree_def (G : Type*) [Group G] :
    exteriorDegree G =
      (Nat.card { p : G × G // wedge p.1 p.2 = 1 } : ℚ) / (Nat.card G : ℚ) ^ 2 := by
  rfl

/-- The **tensor degree**
$d^\otimes(G) = |\{(x, y) \in G \times G \mid x \otimes y = 1_{G \otimes G}\}| / |G|^2$. -/
noncomputable def tensorDegree (G : Type*) [Group G] : ℚ :=
  (Nat.card { p : G × G // tprod p.1 p.2 = 1 } : ℚ) / (Nat.card G : ℚ) ^ 2

/-- Definitional formula for `tensorDegree`. -/
theorem tensorDegree_def (G : Type*) [Group G] :
    tensorDegree G =
      (Nat.card { p : G × G // tprod p.1 p.2 = 1 } : ℚ) / (Nat.card G : ℚ) ^ 2 := by
  rfl

end Degrees

/-! ### 3. Unidegree, Unicentrality, and Schur Covers -/

section UnidegreeAndCover

/-- A group $G$ is **right unidegree** (or *unidegree*) if $d^\wedge(G) = d(G)$. -/
def IsRightUnidegree (G : Type*) [Group G] : Prop :=
  exteriorDegree G = commProb G

/-- Definitional equality for `IsRightUnidegree`. -/
lemma isRightUnidegree_def (G : Type*) [Group G] :
    IsRightUnidegree G = (exteriorDegree G = commProb G) := by
  rfl

/-- Unfolding equivalence for `IsRightUnidegree`. -/
@[simp, grind =]
theorem isRightUnidegree_iff {G : Type*} [Group G] :
    IsRightUnidegree G ↔ exteriorDegree G = commProb G := by
  rfl

/-- A group $G$ is **left unidegree** if $d^\otimes(G) = d(G)$. -/
def IsLeftUnidegree (G : Type*) [Group G] : Prop :=
  tensorDegree G = commProb G

/-- Definitional equality for `IsLeftUnidegree`. -/
lemma isLeftUnidegree_def (G : Type*) [Group G] :
    IsLeftUnidegree G = (tensorDegree G = commProb G) := by
  rfl

/-- Unfolding equivalence for `IsLeftUnidegree`. -/
@[simp, grind =]
theorem isLeftUnidegree_iff {G : Type*} [Group G] :
    IsLeftUnidegree G ↔ tensorDegree G = commProb G := by
  rfl

/-- A group $G$ is **left and right unidegree** if $d^\otimes(G) = d(G)$ and $d^\wedge(G) = d(G)$.
-/
def IsLeftAndRightUnidegree (G : Type*) [Group G] : Prop :=
  IsLeftUnidegree G ∧ IsRightUnidegree G

/-- Definitional equality for `IsLeftAndRightUnidegree`. -/
lemma isLeftAndRightUnidegree_def (G : Type*) [Group G] :
    IsLeftAndRightUnidegree G = (IsLeftUnidegree G ∧ IsRightUnidegree G) := by
  rfl

/-- Unfolding equivalence for `IsLeftAndRightUnidegree`. -/
@[simp, grind =]
theorem isLeftAndRightUnidegree_iff {G : Type*} [Group G] :
    IsLeftAndRightUnidegree G ↔ IsLeftUnidegree G ∧ IsRightUnidegree G := by
  rfl

/-- A group $G$ is **unicentral** if $Z^\wedge(G) = Z(G)$. -/
def IsUnicentral (G : Type*) [Group G] : Prop :=
  exteriorCenter G = Subgroup.center G

/-- Definitional equality for `IsUnicentral`. -/
lemma isUnicentral_def (G : Type*) [Group G] :
    IsUnicentral G = (exteriorCenter G = Subgroup.center G) := by
  rfl

/-- Unfolding equivalence for `IsUnicentral`. -/
@[simp, grind =]
theorem isUnicentral_iff {G : Type*} [Group G] :
    IsUnicentral G ↔ exteriorCenter G = Subgroup.center G := by
  rfl

/-- A homomorphism $\pi : E \to_* G$ is a **Schur cover** of $G$ if it is a stem extension
($\pi$ is surjective and $\ker(\pi) \le Z(E) \cap [E, E]$) whose kernel is isomorphic to
$\mathrm{Multiplicative}(M(G))$. -/
def IsSchurCover {E G : Type*} [Group E] [Group G] (π : E →* G) : Prop :=
  π.IsStemExtension ∧ Nonempty (π.ker ≃* Multiplicative (Group.SchurMultiplier G))

/-- Definitional equality for `IsSchurCover`. -/
lemma isSchurCover_def {E G : Type*} [Group E] [Group G] (π : E →* G) :
    IsSchurCover π =
      (π.IsStemExtension ∧ Nonempty (π.ker ≃* Multiplicative (Group.SchurMultiplier G))) := by
  rfl

/-- Unfolding equivalence for `IsSchurCover`. -/
@[simp, grind =]
theorem isSchurCover_iff {E G : Type*} [Group E] [Group G] {π : E →* G} :
    IsSchurCover π ↔
      π.IsStemExtension ∧ Nonempty (π.ker ≃* Multiplicative (Group.SchurMultiplier G)) := by
  rfl

end UnidegreeAndCover

end Papers.arxiv_1303_1364
