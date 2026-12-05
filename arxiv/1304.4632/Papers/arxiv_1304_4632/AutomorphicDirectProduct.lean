module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Kane, Andrew Shallue, "Lifting
   Automorphisms of Quotients by Central Subgroups", arXiv:1304.4632 (v1),
   https://arxiv.org/abs/1304.4632. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1304_4632.AutomorphicLifts

import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Section 2 (Part 2): Automorphic Lifts for Internal Direct Products

This module formalizes the second part of Section 2 ("Automorphic Lifts", lines 517–556) of
Ben Kane and Andrew Shallue's preprint *Lifting Automorphisms of Quotients by Central Subgroups*
(`arXiv:1304.4632v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
When a central subgroup $N = \prod_{s} \langle z_s \rangle$ of a presented group $G$ decomposes
as an internal direct product of cyclic subgroups, we establish the repaired block-augmented
matrix characterizations of $\mathrm{AutLift}(N, \varphi)$ and prove the concluding finitude and
infinitude dichotomy for order-preserving generating tuples of $N$.

## Main declarations

- `Papers.arxiv_1304_4632.blockAugExpMatrix`: the block-augmented exponent-sum matrix $M''$
  stacking `relExpMatrix r` above the generator-word exponent-sum rows for $f_{z_u}$.
- `Papers.arxiv_1304_4632.directProductCoord`,
  `Papers.arxiv_1304_4632.list_prod_zpow_directProductCoord`,
  `Papers.arxiv_1304_4632.directProductCoord_list_prod_zpow`: unique coordinate extraction in
  $\prod_s \mathbb{Z}/(\mathrm{orderOf}(z_s))\mathbb{Z}$ for elements of an internal direct
  product $N = \prod_s \langle z_s \rangle$ of central cyclic subgroups.
- `Papers.arxiv_1304_4632.autLiftEquivDirectProductMatrix`,
  `Papers.arxiv_1304_4632.autLiftEquivDirectProductMatrixSigma`: repaired non-cyclic central
  characterizations of $\mathrm{AutLift}(N, \varphi)$ via block matrix congruences modulo
  $\mathrm{orderOf}(z_s)$, both as a subtype of homomorphic-lift solution tuples generating $N$
  and as a sigma type indexed by order-preserving generating tuples $z' : \mathrm{Fin}\,t \to N$.
- `Papers.arxiv_1304_4632.autLift_remark_infinite_genPairs`,
  `Papers.arxiv_1304_4632.autLift_remark_infinite_rhs`,
  `Papers.arxiv_1304_4632.autLift_remark_finite_genPairs`: infinitude of order-preserving
  generating tuples (and induced coordinate RHS choices) when at least two direct factors have
  infinite order, and finitude whenever at most one direct factor has infinite order.

## Source correspondence

Corresponds to the second half of Section 2 (lines 517–556) of
`main.tex`:

- Matrix $M''$ and coordinate decomposition (lines 519–529):
  `Papers.arxiv_1304_4632.blockAugExpMatrix`, `Papers.arxiv_1304_4632.directProductCoord`.
- Corollary 2 (lines 530–550, repaired):
  `Papers.arxiv_1304_4632.autLiftEquivDirectProductMatrix`,
  `Papers.arxiv_1304_4632.autLiftEquivDirectProductMatrixSigma`.
- Concluding remark (lines 552–556):
  `Papers.arxiv_1304_4632.autLift_remark_infinite_genPairs`,
  `Papers.arxiv_1304_4632.autLift_remark_infinite_rhs`,
  `Papers.arxiv_1304_4632.autLift_remark_finite_genPairs`.

## Formalization Notes

In Corollary 2 (lines 530–550 of `arXiv:1304.4632v1`), the block-diagonal congruence system omits
the internal direct-product independence hypothesis on $\langle z_1 \rangle, \dots, \langle z_t
\rangle$ and writes a single modulus $\#N$ across all blocks rather than the individual factor
order $\mathrm{orderOf}(z_s)$. Both `autLiftEquivDirectProductMatrix` and
`autLiftEquivDirectProductMatrixSigma` state the repaired characterization under
`iSupIndep (fun s ↦ Subgroup.zpowers (z s))` with block-$s$ modulus $\mathrm{orderOf}(z_s)$.
-/

namespace Papers.arxiv_1304_4632

open scoped Matrix

public section

section DirectProductAndRemark

variable {α β G : Type*} [Group G]

private lemma sigma_subtype_ext {ι α : Type*} {Q : ι → α → Prop}
    {x y : Σ i : ι, {a : α // Q i a}} (hi : x.1 = y.1) (ha : x.2.1 = y.2.1) :
    x = y := by
  rcases x with ⟨i₁, a₁, h₁⟩
  rcases y with ⟨i₂, a₂, h₂⟩
  dsimp only at hi ha
  subst hi; subst ha
  rfl

/-- The block-augmented exponent-sum matrix `M''` stacking `relExpMatrix r` (`Sum.inl k`) above
the generator-word exponent-sum rows for `fz` (`Sum.inr u`). -/
noncomputable def blockAugExpMatrix {t : ℕ} (r : β → FreeGroup α) (fz : Fin t → FreeGroup α) :
    Matrix (β ⊕ Fin t) α ℤ :=
  Matrix.of fun row j ↦ match row with
    | Sum.inl k => relExpMatrix r k j | Sum.inr u => FreeGroup.expSum j (fz u)

/-- Definitional unfolding of `blockAugExpMatrix`. -/
theorem blockAugExpMatrix_def {t : ℕ} (r : β → FreeGroup α) (fz : Fin t → FreeGroup α) :
    blockAugExpMatrix r fz = Matrix.of fun row j ↦ match row with
      | Sum.inl k => relExpMatrix r k j | Sum.inr u => FreeGroup.expSum j (fz u) := by rfl

/-- Entrywise evaluation of `blockAugExpMatrix` on a relator row `Sum.inl k`. -/
@[simp, grind =]
theorem blockAugExpMatrix_apply_inl {t : ℕ} (r : β → FreeGroup α) (fz : Fin t → FreeGroup α)
    (k : β) (j : α) : blockAugExpMatrix r fz (Sum.inl k) j = relExpMatrix r k j := by rfl

/-- Entrywise evaluation of `blockAugExpMatrix` on a generator row `Sum.inr u`. -/
@[simp, grind =]
theorem blockAugExpMatrix_apply_inr {t : ℕ} (r : β → FreeGroup α) (fz : Fin t → FreeGroup α)
    (u : Fin t) (j : α) : blockAugExpMatrix r fz (Sum.inr u) j = FreeGroup.expSum j (fz u) := by
  rfl

private lemma isMulCommutative_and_fg_of_directProduct {N : Subgroup G} {t : ℕ} (z : Fin t → G)
    (hz_comm : ∀ s, z s ∈ Subgroup.center G)
    (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s)) :
    IsMulCommutative N ∧ Group.FG N := by
  have hcomm : IsMulCommutative N :=
    ⟨⟨fun a b ↦ Subtype.ext (by
      have ha : a.1 ∈ ⨆ s, Subgroup.zpowers (z s) := hz_gen ▸ a.2
      have hle : ⨆ s, Subgroup.zpowers (z s) ≤ Subgroup.center G :=
        iSup_le fun s ↦ Subgroup.zpowers_le.mpr (hz_comm s)
      exact (Subgroup.mem_center_iff.mp (hle ha) b.1).symm)⟩⟩
  have hcl : Subgroup.closure (Set.range z) = N := by
    rw [hz_gen]
    refine le_antisymm ?_
      (iSup_le fun s ↦ Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨s, rfl⟩))
    rw [Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    exact le_iSup (fun s' ↦ Subgroup.zpowers (z s')) s (Subgroup.mem_zpowers (z s))
  let S : Set N := Set.range fun s ↦
    (⟨z s, hz_gen ▸ le_iSup (fun s' ↦ Subgroup.zpowers (z s')) s
      (Subgroup.mem_zpowers (z s))⟩ : N)
  refine ⟨hcomm, Group.fg_iff.mpr ⟨S, ?_, Set.finite_range _⟩⟩
  rw [eq_top_iff]; rintro ⟨x, hx⟩ _
  have hmap : Subgroup.map N.subtype (Subgroup.closure S) = Subgroup.closure (Set.range z) := by
    rw [MonoidHom.map_closure]; congr 1; ext y; simp [S]
  have hx' : x ∈ Subgroup.map N.subtype (Subgroup.closure S) := hmap.symm ▸ (hcl.symm ▸ hx)
  obtain ⟨⟨y, hy⟩, hyS, hxy⟩ := hx'
  obtain rfl : y = x := hxy; exact hyS

private lemma list_ofFn_prod_one_of_forall {n : ℕ} (g : Fin n → G) (hg : ∀ s, g s = 1) :
    (List.ofFn g).prod = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, hg 0, one_mul]; exact ih _ fun s ↦ hg s.succ

private lemma exists_list_prod_zpow_mem {N : Subgroup G} {t : ℕ} (z : Fin t → G)
    (hz_comm : ∀ s, z s ∈ Subgroup.center G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    {y : G} (hy : y ∈ N) : ∃ c : Fin t → ℤ, y = (List.ofFn fun s : Fin t ↦ z s ^ c s).prod := by
  let H : Subgroup G :=
    { carrier := {x : G | ∃ c : Fin t → ℤ, x = (List.ofFn fun s : Fin t ↦ z s ^ c s).prod}
      one_mem' := ⟨fun _ ↦ 0, (list_ofFn_prod_one_of_forall _ fun s ↦ zpow_zero (z s)).symm⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨fun s ↦ c₁ s + c₂ s, list_prod_zpow_mul_list_prod_zpow z hz_comm c₁ c₂⟩
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨fun s ↦ -c s, inv_eq_of_mul_eq_one_right ?_⟩
        rw [list_prod_zpow_mul_list_prod_zpow z hz_comm]
        exact list_ofFn_prod_one_of_forall _ fun s ↦ by simp }
  have hle : N ≤ H := by
    rw [hz_gen]; refine iSup_le fun s₀ x hx ↦ ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx; classical
    refine ⟨fun s ↦ if s = s₀ then k else 0, ?_⟩
    rw [list_ofFn_prod_eq_single (fun s ↦ z s ^ if s = s₀ then k else 0) s₀]
    · simp
    · intro s hs; simp [hs]
  exact hle hy

/-- Unique coordinate tuple in $\prod_s \mathbb{Z}/(\mathrm{orderOf}(z_s))\mathbb{Z}$ for an
element $y \in N = \prod_s \langle z_s \rangle$. -/
noncomputable def directProductCoord (N : Subgroup G) (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (y : N) (s : Fin t) : ZMod (orderOf (z s)) :=
  have hz_comm : ∀ s', z s' ∈ Subgroup.center G := fun s' ↦
    hN_le (hz_gen ▸ le_iSup (fun u ↦ Subgroup.zpowers (z u)) s' (Subgroup.mem_zpowers (z s')))
  (Classical.choose (exists_list_prod_zpow_mem z hz_comm hz_gen y.2) s : ZMod (orderOf (z s)))

/-- Evaluating the `List.ofFn` product of `z s ^ directProductCoord ... y s` recovers `y`. -/
@[simp]
theorem list_prod_zpow_directProductCoord (N : Subgroup G) (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s)) (y : N) :
    (List.ofFn fun s : Fin t ↦
        z s ^ (ZMod.cast (directProductCoord N hN_le z hz_gen y s) : ℤ)).prod = (y : G) := by
  have hz_comm : ∀ s', z s' ∈ Subgroup.center G := fun s' ↦
    hN_le (hz_gen ▸ le_iSup (fun u ↦ Subgroup.zpowers (z u)) s' (Subgroup.mem_zpowers (z s')))
  have hspec := Classical.choose_spec (exists_list_prod_zpow_mem z hz_comm hz_gen y.2)
  have heq : (fun s : Fin t ↦
      z s ^ (ZMod.cast (directProductCoord N hN_le z hz_gen y s) : ℤ)) =
      fun s : Fin t ↦
        z s ^ (Classical.choose (exists_list_prod_zpow_mem z hz_comm hz_gen y.2) s) :=
    funext fun s ↦ zpow_cast_zmod_eq (z s) rfl _
  rw [heq, ← hspec]

/-- Coordinates of a `List.ofFn` product over `z` recover the input vector `c`. -/
@[simp]
theorem directProductCoord_list_prod_zpow (N : Subgroup G) (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (c : (s : Fin t) → ZMod (orderOf (z s)))
    (hc : (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (c s) : ℤ)).prod ∈ N) (s : Fin t) :
    directProductCoord N hN_le z hz_gen
        ⟨(List.ofFn fun s' : Fin t ↦ z s' ^ (ZMod.cast (c s') : ℤ)).prod, hc⟩ s = c s := by
  have hz_comm : ∀ s', z s' ∈ Subgroup.center G := fun s' ↦
    hN_le (hz_gen ▸ le_iSup (fun u ↦ Subgroup.zpowers (z u)) s' (Subgroup.mem_zpowers (z s')))
  have hprod : (List.ofFn fun s' : Fin t ↦ z s' ^ (ZMod.cast (directProductCoord N hN_le z hz_gen
      ⟨(List.ofFn fun u : Fin t ↦ z u ^ (ZMod.cast (c u) : ℤ)).prod, hc⟩ s') : ℤ)).prod =
      (List.ofFn fun s' : Fin t ↦ z s' ^ (ZMod.cast (c s') : ℤ)).prod :=
    list_prod_zpow_directProductCoord N hN_le z hz_gen _
  have hmod := (list_prod_zpow_eq_list_prod_zpow_iff z hz_comm hz_indep _ _).mp hprod s
  simpa [ZMod.intCast_zmod_cast] using hmod

private lemma eval_fz_of_lift_directProduct [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (fz : Fin t → FreeGroup α) (hfz : ∀ u, e (PresentedGroup.mk (Set.range r) (fz u)) = z u)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : Fin t → β → ℤ)
    (hw : ∀ k, FreeGroup.lift xbar (r k) = (List.ofFn fun s : Fin t ↦ z s ^ (-w s k)).prod)
    (wm1 : Fin t → Fin t → ℤ)
    (hwm1 : ∀ u, FreeGroup.lift xbar (fz u) = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u)).prod)
    (ψ : Lift N (φ : G ⧸ N →* G ⧸ N)) (u : Fin t) :
    (ψ : G →* G) (z u) = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u +
      ∑ j : α, FreeGroup.expSum j (fz u) *
        (ZMod.cast ((liftEquivDirectProductMatrix r e N hN_le z hz_gen hz_indep
          (φ : G ⧸ N →* G ⧸ N) xbar (fun i ↦ hxbar i) w hw ψ).1 s j) : ℤ))).prod := by
  let v := (liftEquivDirectProductMatrix r e N hN_le z hz_gen hz_indep
    (φ : G ⧸ N →* G ⧸ N) xbar (fun i ↦ hxbar i) w hw ψ).1
  have hz_comm : ∀ s, z s ∈ Subgroup.center G := fun s ↦
    hN_le (hz_gen ▸ le_iSup (fun s' ↦ Subgroup.zpowers (z s')) s (Subgroup.mem_zpowers (z s)))
  have hcomp : FreeGroup.lift (fun i ↦ (ψ : G →* G) (e (PresentedGroup.of i))) (fz u) =
      (ψ : G →* G) (e (PresentedGroup.mk (Set.range r) (fz u))) :=
    PaperLib.PresentedGroup.lift_of_apply ((ψ : G →* G).comp e.toMonoidHom) (fz u)
  have hgen : (fun i ↦ (ψ : G →* G) (e (PresentedGroup.of i))) =
      fun i ↦ xbar i * (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (v s i) : ℤ)).prod :=
    funext fun i ↦ (liftEquivDirectProductMatrix_apply r e N hN_le z hz_gen hz_indep
      (φ : G ⧸ N →* G ⧸ N) xbar (fun j ↦ hxbar j) w hw ψ i).symm
  have hprod_center :
      ∀ i, (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (v s i) : ℤ)).prod ∈ Subgroup.center G :=
    fun i ↦ list_ofFn_prod_mem (Subgroup.center G) _ fun s ↦
      Subgroup.zpow_mem (Subgroup.center G) (hz_comm s) _
  calc (ψ : G →* G) (z u) = (ψ : G →* G) (e (PresentedGroup.mk (Set.range r) (fz u))) := by
        rw [hfz u]
    _ = FreeGroup.lift (fun i ↦ (ψ : G →* G) (e (PresentedGroup.of i))) (fz u) := hcomp.symm
    _ = FreeGroup.lift
        (fun i ↦ xbar i * (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (v s i) : ℤ)).prod)
        (fz u) := by rw [hgen]
    _ = FreeGroup.lift xbar (fz u) * (List.ofFn fun s : Fin t ↦
          z s ^ (∑ j : α, FreeGroup.expSum j (fz u) * (ZMod.cast (v s j) : ℤ))).prod := by
      rw [freeGroup_lift_mul_central hprod_center, freeGroup_lift_list_prod_zpow z hz_comm]
    _ = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u)).prod * (List.ofFn fun s : Fin t ↦
          z s ^ (∑ j : α, FreeGroup.expSum j (fz u) * (ZMod.cast (v s j) : ℤ))).prod := by
      rw [hwm1 u]
    _ = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u +
        ∑ j : α, FreeGroup.expSum j (fz u) * (ZMod.cast (v s j) : ℤ))).prod :=
      list_prod_zpow_mul_list_prod_zpow z hz_comm _ _

/-- When $N = \prod_s \langle z_s \rangle$ is an internal direct product of central cyclic
subgroups, automorphic lifts of $\varphi \in \mathrm{Aut}(G/N)$ correspond bijectively to
solution tuples $(v_s)_{s \in \mathrm{Fin}\,t}$ solving
$M v_s \equiv w_s \pmod{\mathrm{orderOf}(z_s)}$ such that
$\{\psi(z_u)\}_{u \in \mathrm{Fin}\,t}$ generates $N$. -/
noncomputable def autLiftEquivDirectProductMatrix [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (fz : Fin t → FreeGroup α) (hfz : ∀ u, e (PresentedGroup.mk (Set.range r) (fz u)) = z u)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : Fin t → β → ℤ)
    (hw : ∀ k, FreeGroup.lift xbar (r k) = (List.ofFn fun s : Fin t ↦ z s ^ (-w s k)).prod)
    (wm1 : Fin t → Fin t → ℤ)
    (hwm1 : ∀ u, FreeGroup.lift xbar (fz u) = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u)).prod) :
    AutLift N φ ≃ {v : (s : Fin t) → α → ZMod (orderOf (z s)) //
      (∀ s, (relExpMatrix r).map Int.cast *ᵥ v s = fun k ↦ (w s k : ZMod (orderOf (z s)))) ∧
        Subgroup.closure (Set.range fun u : Fin t ↦ (List.ofFn fun s : Fin t ↦
          z s ^ (-wm1 s u + ∑ j : α, FreeGroup.expSum j (fz u) *
            (ZMod.cast (v s j) : ℤ))).prod) = N} := by
  have hz_comm : ∀ s, z s ∈ Subgroup.center G := fun s ↦
    hN_le (hz_gen ▸ le_iSup (fun s' ↦ Subgroup.zpowers (z s')) s (Subgroup.mem_zpowers (z s)))
  obtain ⟨hcomm, hfg⟩ := isMulCommutative_and_fg_of_directProduct z hz_comm hz_gen
  let eLift := liftEquivDirectProductMatrix r e N hN_le z hz_gen hz_indep
    (φ : G ⧸ N →* G ⧸ N) xbar (fun i ↦ hxbar i) w hw
  have hN_cl : Subgroup.closure (Set.range z) = N := by
    rw [hz_gen]
    refine le_antisymm ?_
      (iSup_le fun s ↦ Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨s, rfl⟩))
    rw [Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    exact le_iSup (fun s' ↦ Subgroup.zpowers (z s')) s (Subgroup.mem_zpowers (z s))
  have hcond : ∀ ψ : Lift N (φ : G ⧸ N →* G ⧸ N), Function.Bijective (ψ : G →* G) ↔
      Subgroup.closure (Set.range fun u : Fin t ↦ (List.ofFn fun s : Fin t ↦
        z s ^ (-wm1 s u + ∑ j : α, FreeGroup.expSum j (fz u) *
          (ZMod.cast ((eLift ψ).1 s j) : ℤ))).prod) = N := fun ψ ↦ by
    rw [@lift_bijective_iff_map_eq G _ N _ hcomm hfg φ ψ]
    let f : G →* G := ψ
    have hmap : N.map f = Subgroup.closure (Set.range fun u : Fin t ↦ f (z u)) := by
      rw [← hN_cl, MonoidHom.map_closure, ← Set.range_comp]; rfl
    have hfun : (fun u : Fin t ↦ f (z u)) = fun u : Fin t ↦ (List.ofFn fun s : Fin t ↦
        z s ^ (-wm1 s u + ∑ j : α, FreeGroup.expSum j (fz u) *
          (ZMod.cast ((eLift ψ).1 s j) : ℤ))).prod :=
      funext fun u ↦ eval_fz_of_lift_directProduct r e N hN_le z hz_gen hz_indep fz hfz φ xbar
        hxbar w hw wm1 hwm1 ψ u
    change N.map f = N ↔ _
    rw [hmap, hfun]
  exact
    { toFun := fun ψ ↦
        let v := eLift ψ.toLift
        ⟨v.1, v.2, (hcond ψ.toLift).mp (ψ : MulAut G).bijective⟩
      invFun := fun v ↦
        (autLiftEquivBijectiveLift N φ).symm
          ⟨eLift.symm ⟨v.1, v.2.1⟩, (hcond _).mpr (by rw [eLift.apply_symm_apply]; exact v.2.2)⟩
      left_inv := fun ψ ↦ by
        ext g
        simp [eLift.symm_apply_apply]
      right_inv := fun v ↦ by
        apply Subtype.ext
        dsimp only
        have h1 : ((autLiftEquivBijectiveLift N φ).symm
            ⟨eLift.symm ⟨v.1, v.2.1⟩,
              (hcond _).mpr (by rw [eLift.apply_symm_apply]; exact v.2.2)⟩).toLift =
            eLift.symm ⟨v.1, v.2.1⟩ := by
          ext g; simp
        rw [h1, eLift.apply_symm_apply] }

/-- Evaluating the inverse of `autLiftEquivDirectProductMatrix` at $e(\mathrm{of}(i))$ yields
$\overline{x}_i \prod_s z_s^{v_{s,i}}$. -/
@[simp, grind =]
theorem autLiftEquivDirectProductMatrix_symm_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (fz : Fin t → FreeGroup α) (hfz : ∀ u, e (PresentedGroup.mk (Set.range r) (fz u)) = z u)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : Fin t → β → ℤ)
    (hw : ∀ k, FreeGroup.lift xbar (r k) = (List.ofFn fun s : Fin t ↦ z s ^ (-w s k)).prod)
    (wm1 : Fin t → Fin t → ℤ)
    (hwm1 : ∀ u, FreeGroup.lift xbar (fz u) = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u)).prod)
    (v : {v : (s : Fin t) → α → ZMod (orderOf (z s)) //
      (∀ s, (relExpMatrix r).map Int.cast *ᵥ v s = fun k ↦ (w s k : ZMod (orderOf (z s)))) ∧
        Subgroup.closure (Set.range fun u : Fin t ↦ (List.ofFn fun s : Fin t ↦
          z s ^ (-wm1 s u + ∑ j : α, FreeGroup.expSum j (fz u) *
            (ZMod.cast (v s j) : ℤ))).prod) = N}) (i : α) :
    ((autLiftEquivDirectProductMatrix r e N hN_le z hz_gen hz_indep fz hfz φ xbar hxbar w hw
        wm1 hwm1).symm v : MulAut G) (e (PresentedGroup.of i)) =
      xbar i * (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (v.1 s i) : ℤ)).prod := by
  change ((autLiftEquivBijectiveLift N φ).symm _ : MulAut G) (e (PresentedGroup.of i)) = _
  rw [autLiftEquivBijectiveLift_symm_apply]
  exact liftEquivDirectProductMatrix_symm_apply r e N hN_le z hz_gen hz_indep (φ : G ⧸ N →* G ⧸ N)
    xbar (fun j ↦ hxbar j) w hw ⟨v.1, v.2.1⟩ i

/-- Recovering $\psi(e(\mathrm{of}(i)))$ from `autLiftEquivDirectProductMatrix`. -/
theorem autLiftEquivDirectProductMatrix_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (fz : Fin t → FreeGroup α) (hfz : ∀ u, e (PresentedGroup.mk (Set.range r) (fz u)) = z u)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : Fin t → β → ℤ)
    (hw : ∀ k, FreeGroup.lift xbar (r k) = (List.ofFn fun s : Fin t ↦ z s ^ (-w s k)).prod)
    (wm1 : Fin t → Fin t → ℤ)
    (hwm1 : ∀ u, FreeGroup.lift xbar (fz u) = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u)).prod)
    (ψ : AutLift N φ) (i : α) :
    xbar i * (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast ((autLiftEquivDirectProductMatrix r e N
      hN_le z hz_gen hz_indep fz hfz φ xbar hxbar w hw wm1 hwm1 ψ).1 s i) : ℤ)).prod =
      (ψ : MulAut G) (e (PresentedGroup.of i)) := by
  let eqv := autLiftEquivDirectProductMatrix r e N hN_le z hz_gen hz_indep fz hfz φ xbar hxbar w
    hw wm1 hwm1
  have h := autLiftEquivDirectProductMatrix_symm_apply r e N hN_le z hz_gen hz_indep fz hfz φ
    xbar hxbar w hw wm1 hwm1 (eqv ψ) i
  rw [eqv.symm_apply_apply] at h; exact h.symm

/-- `AutLift N φ` decomposes as a disjoint union indexed by order-preserving generating tuples
$z' : \mathrm{Fin}\,t \to N$ of solutions to the block-augmented matrix equations modulo
$\mathrm{orderOf}(z_s)$. -/
noncomputable def autLiftEquivDirectProductMatrixSigma [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (fz : Fin t → FreeGroup α) (hfz : ∀ u, e (PresentedGroup.mk (Set.range r) (fz u)) = z u)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : Fin t → β → ℤ)
    (hw : ∀ k, FreeGroup.lift xbar (r k) = (List.ofFn fun s : Fin t ↦ z s ^ (-w s k)).prod)
    (wm1 : Fin t → Fin t → ℤ)
    (hwm1 : ∀ u, FreeGroup.lift xbar (fz u) = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u)).prod) :
    AutLift N φ ≃ Σ z' : {z' : Fin t → N //
        Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s)},
      {v : (s : Fin t) → α → ZMod (orderOf (z s)) //
        ∀ s, (blockAugExpMatrix r fz).map Int.cast *ᵥ v s = Sum.elim
          (fun k ↦ (w s k : ZMod (orderOf (z s))))
          (fun u ↦ (wm1 s u : ZMod (orderOf (z s))) +
            directProductCoord N hN_le z hz_gen (z'.1 u) s)} := by
  have hz_comm : ∀ s, z s ∈ Subgroup.center G := fun s ↦
    hN_le (hz_gen ▸ le_iSup (fun s' ↦ Subgroup.zpowers (z s')) s (Subgroup.mem_zpowers (z s)))
  let eqv0 := autLiftEquivDirectProductMatrix r e N hN_le z hz_gen hz_indep fz hfz φ xbar hxbar
    w hw wm1 hwm1
  let imgElem (v : (s : Fin t) → α → ZMod (orderOf (z s))) (u : Fin t) : G :=
    (List.ofFn fun s : Fin t ↦
      z s ^ (-wm1 s u + ∑ j : α, FreeGroup.expSum j (fz u) * (ZMod.cast (v s j) : ℤ))).prod
  have imgElem_mem : ∀ v u, imgElem v u ∈ N := fun v u ↦
    list_ofFn_prod_mem N _ fun s ↦ hz_gen ▸ le_iSup (fun s' ↦ Subgroup.zpowers (z s')) s
      (Subgroup.zpow_mem_zpowers (z s) _)
  have hmulVec_inl : ∀ (v : (s : Fin t) → α → ZMod (orderOf (z s))) (s : Fin t) (k : β),
      ((blockAugExpMatrix r fz).map Int.cast *ᵥ v s) (Sum.inl k) =
        ((relExpMatrix r).map Int.cast *ᵥ v s) k := fun v s k ↦ by
    simp [Matrix.mulVec_apply_eq_sum]
  have hmulVec_inr : ∀ (v : (s : Fin t) → α → ZMod (orderOf (z s))) (s u : Fin t),
      ((blockAugExpMatrix r fz).map Int.cast *ᵥ v s) (Sum.inr u) =
        ∑ j : α, (FreeGroup.expSum j (fz u) : ZMod (orderOf (z s))) * v s j := fun v s u ↦ by
    simp [Matrix.mulVec_apply_eq_sum]
  refine eqv0.trans ?_
  exact
    { toFun := fun ⟨v, hv1, hv2⟩ ↦
        let ψ := eqv0.symm ⟨v, hv1, hv2⟩
        let z' : Fin t → N := fun u ↦ ⟨imgElem v u, imgElem_mem v u⟩
        have hz'u : ∀ u, (ψ : MulAut G) (z u) = imgElem v u := fun u ↦ by
          have hlift := eval_fz_of_lift_directProduct r e N hN_le z hz_gen hz_indep fz hfz φ xbar
            hxbar w hw wm1 hwm1 ψ.toLift u
          have hcomp : (liftEquivDirectProductMatrix r e N hN_le z hz_gen hz_indep
              (φ : G ⧸ N →* G ⧸ N) xbar (fun j ↦ hxbar j) w hw ψ.toLift).1 = v := by
            ext s i
            have h1 := liftEquivDirectProductMatrix_apply r e N hN_le z hz_gen hz_indep
              (φ : G ⧸ N →* G ⧸ N) xbar (fun j ↦ hxbar j) w hw ψ.toLift i
            have h2 := autLiftEquivDirectProductMatrix_symm_apply r e N hN_le z hz_gen hz_indep
              fz hfz φ xbar hxbar w hw wm1 hwm1 ⟨v, hv1, hv2⟩ i
            have heq_prod := mul_left_cancel (h1.trans h2)
            exact (list_prod_zpow_eq_list_prod_zpow_iff z hz_comm hz_indep _ _).mp
              heq_prod s |> fun h ↦ by simpa [ZMod.intCast_zmod_cast] using h
          simpa [imgElem, hcomp] using hlift
        have hord_z' : ∀ u, orderOf (z' u) = orderOf (z u) := fun u ↦ by
          rw [← Subgroup.orderOf_coe (z' u)]; change orderOf (imgElem v u) = orderOf (z u)
          rw [← hz'u u]; exact MulEquiv.orderOf_eq (ψ : MulAut G) (z u)
        ⟨⟨z', hv2, hord_z'⟩, ⟨v, fun s ↦ funext fun row ↦ match row with
          | Sum.inl k => (hmulVec_inl v s k).trans (congrFun (hv1 s) k)
          | Sum.inr u => by
            rw [hmulVec_inr, Sum.elim_inr]
            have hprod := list_prod_zpow_directProductCoord N hN_le z hz_gen (z' u)
            have hmod := (list_prod_zpow_eq_list_prod_zpow_iff z hz_comm hz_indep _ _).mp
              hprod.symm s
            push_cast at hmod
            linear_combination hmod⟩⟩
      invFun := fun ⟨z', v⟩ ↦
        have hv1 := fun s ↦ funext fun k ↦
          (hmulVec_inl v.1 s k).symm.trans (congrFun (v.2 s) (Sum.inl k))
        have himg : ∀ u, imgElem v.1 u = (z'.1 u : G) := fun u ↦ by
          rw [← list_prod_zpow_directProductCoord N hN_le z hz_gen (z'.1 u),
            list_prod_zpow_eq_list_prod_zpow_iff z hz_comm hz_indep]
          intro s
          have hrow := (hmulVec_inr v.1 s u).symm.trans (congrFun (v.2 s) (Sum.inr u))
          rw [Sum.elim_inr] at hrow
          push_cast; linear_combination hrow
        have hv2 : Subgroup.closure (Set.range fun u ↦ imgElem v.1 u) = N := by
          rw [show (fun u ↦ imgElem v.1 u) = ((↑) ∘ z'.1) from funext himg]; exact z'.2.1
        ⟨v.1, hv1, hv2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨z', v⟩ ↦ by
        have himg : ∀ u, imgElem v.1 u = (z'.1 u : G) := fun u ↦ by
          rw [← list_prod_zpow_directProductCoord N hN_le z hz_gen (z'.1 u),
            list_prod_zpow_eq_list_prod_zpow_iff z hz_comm hz_indep]
          intro s
          have hrow := (hmulVec_inr v.1 s u).symm.trans (congrFun (v.2 s) (Sum.inr u))
          rw [Sum.elim_inr] at hrow
          push_cast; linear_combination hrow
        refine sigma_subtype_ext ?_ rfl
        ext u; exact himg u }

/-- Evaluating the inverse of `autLiftEquivDirectProductMatrixSigma` at $e(\mathrm{of}(i))$ yields
$\overline{x}_i \prod_s z_s^{v_{s,i}}$. -/
@[simp, grind =]
theorem autLiftEquivDirectProductMatrixSigma_symm_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (fz : Fin t → FreeGroup α) (hfz : ∀ u, e (PresentedGroup.mk (Set.range r) (fz u)) = z u)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : Fin t → β → ℤ)
    (hw : ∀ k, FreeGroup.lift xbar (r k) = (List.ofFn fun s : Fin t ↦ z s ^ (-w s k)).prod)
    (wm1 : Fin t → Fin t → ℤ)
    (hwm1 : ∀ u, FreeGroup.lift xbar (fz u) = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u)).prod)
    (zv : Σ z' : {z' : Fin t → N //
        Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s)},
      {v : (s : Fin t) → α → ZMod (orderOf (z s)) //
        ∀ s, (blockAugExpMatrix r fz).map Int.cast *ᵥ v s = Sum.elim
          (fun k ↦ (w s k : ZMod (orderOf (z s))))
          (fun u ↦ (wm1 s u : ZMod (orderOf (z s))) +
            directProductCoord N hN_le z hz_gen (z'.1 u) s)}) (i : α) :
    ((autLiftEquivDirectProductMatrixSigma r e N hN_le z hz_gen hz_indep fz hfz φ xbar hxbar w
        hw wm1 hwm1).symm zv : MulAut G) (e (PresentedGroup.of i)) =
      xbar i * (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (zv.2.1 s i) : ℤ)).prod := by
  exact autLiftEquivDirectProductMatrix_symm_apply r e N hN_le z hz_gen hz_indep fz hfz φ xbar
    hxbar w hw wm1 hwm1 _ i

/-- Recovering $\psi(e(\mathrm{of}(i)))$ from `autLiftEquivDirectProductMatrixSigma`. -/
theorem autLiftEquivDirectProductMatrixSigma_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] (hN_le : N ≤ Subgroup.center G)
    {t : ℕ} (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (fz : Fin t → FreeGroup α) (hfz : ∀ u, e (PresentedGroup.mk (Set.range r) (fz u)) = z u)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : Fin t → β → ℤ)
    (hw : ∀ k, FreeGroup.lift xbar (r k) = (List.ofFn fun s : Fin t ↦ z s ^ (-w s k)).prod)
    (wm1 : Fin t → Fin t → ℤ)
    (hwm1 : ∀ u, FreeGroup.lift xbar (fz u) = (List.ofFn fun s : Fin t ↦ z s ^ (-wm1 s u)).prod)
    (ψ : AutLift N φ) (i : α) :
    xbar i * (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast ((autLiftEquivDirectProductMatrixSigma
      r e N hN_le z hz_gen hz_indep fz hfz φ xbar hxbar w hw wm1 hwm1 ψ).2.1 s i) : ℤ)).prod =
      (ψ : MulAut G) (e (PresentedGroup.of i)) := by
  let eqv := autLiftEquivDirectProductMatrixSigma r e N hN_le z hz_gen hz_indep fz hfz φ xbar
    hxbar w hw wm1 hwm1
  have h := autLiftEquivDirectProductMatrixSigma_symm_apply r e N hN_le z hz_gen hz_indep fz hfz
    φ xbar hxbar w hw wm1 hwm1 (eqv ψ) i
  rw [eqv.symm_apply_apply] at h; exact h.symm

private lemma inf_genTuple_family_spec (N : Subgroup G) [IsMulCommutative N] {t : ℕ}
    (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    {s₁ s₂ : Fin t} (hsne : s₁ ≠ s₂) (hord₂ : orderOf (z s₂) = 0) (m : ℤ) :
    let zN : Fin t → N := fun s ↦
      ⟨z s, hz_gen ▸ le_iSup (fun u ↦ Subgroup.zpowers (z u)) s (Subgroup.mem_zpowers (z s))⟩
    let z' : Fin t → N := fun s ↦ if s = s₂ then zN s₂ * zN s₁ ^ m else zN s
    Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s) := by
  classical
  have hz_mem : ∀ s : Fin t, z s ∈ N := fun s ↦
    hz_gen ▸ le_iSup (fun u ↦ Subgroup.zpowers (z u)) s (Subgroup.mem_zpowers (z s))
  let zN : Fin t → N := fun s ↦ ⟨z s, hz_mem s⟩
  let z' : Fin t → N := fun s ↦ if s = s₂ then zN s₂ * zN s₁ ^ m else zN s
  refine ⟨le_antisymm ?_ ?_, fun s ↦ ?_⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    exact (z' s).2
  · refine le_of_eq_of_le hz_gen (iSup_le fun s ↦ Subgroup.zpowers_le.mpr ?_)
    by_cases hs : s = s₂
    · rw [hs]
      have h1 : z s₁ ∈ Subgroup.closure (Set.range ((↑) ∘ z')) :=
        Subgroup.subset_closure ⟨s₁, by simp [z', zN, hsne]⟩
      have h2 : z s₂ * z s₁ ^ m ∈ Subgroup.closure (Set.range ((↑) ∘ z')) :=
        Subgroup.subset_closure ⟨s₂, by simp [z', zN]⟩
      simpa [mul_assoc] using Subgroup.mul_mem _ h2 (Subgroup.inv_mem _ (Subgroup.zpow_mem _ h1 m))
    · exact Subgroup.subset_closure ⟨s, by simp [hs]⟩
  · by_cases hs : s = s₂
    · rw [hs]
      dsimp [z']
      simp only [↓reduceIte]
      change orderOf (zN s₂ * zN s₁ ^ m) = orderOf (z s₂)
      rw [hord₂, orderOf_eq_zero_iff']
      intro k hk hpow
      have hcm : Commute (zN s₂) (zN s₁ ^ m) := mul_comm' _ _
      have hpow' : (zN s₂) ^ k * (zN s₁ ^ m) ^ k = 1 := by simpa [hcm.mul_pow] using hpow
      have hG : z s₂ ^ k * z s₁ ^ (m * (k : ℤ)) = 1 := by
        have hv := congrArg Subtype.val hpow'
        simpa [zN, ← zpow_natCast, ← zpow_mul] using hv
      have heq : z s₂ ^ k = z s₁ ^ (-(m * (k : ℤ))) := by
        rw [zpow_neg]
        exact eq_inv_of_mul_eq_one_left hG
      have hmem_s₂ : z s₂ ^ k ∈ Subgroup.zpowers (z s₂) := Subgroup.npow_mem_zpowers (z s₂) k
      have hmem_other : z s₂ ^ k ∈ ⨆ s' ≠ s₂, Subgroup.zpowers (z s') := by
        rw [heq]
        exact le_iSup₂ (f := fun s' _ ↦ Subgroup.zpowers (z s')) s₁ hsne
          (Subgroup.zpow_mem_zpowers (z s₁) _)
      have hbot : z s₂ ^ k ∈ (⊥ : Subgroup G) :=
        (iSupIndep_def.mp hz_indep s₂).eq_bot ▸ Subgroup.mem_inf.mpr ⟨hmem_s₂, hmem_other⟩
      exact orderOf_eq_zero_iff'.mp hord₂ k hk hbot
    · dsimp [z', zN]
      simp only [hs, ↓reduceIte]
      exact (Subgroup.orderOf_coe ⟨z s, hz_mem s⟩).symm

/-- In an abelian internal direct product $N = \prod_{s} \langle z_s \rangle$ with at least two
infinite-order generators $z_{s_1}, z_{s_2}$, there are infinitely many order-preserving
generating tuples of $N$. -/
theorem autLift_remark_infinite_genPairs (N : Subgroup G) [IsMulCommutative N] {t : ℕ}
    (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (htwo : ∃ s₁ s₂ : Fin t, s₁ ≠ s₂ ∧ orderOf (z s₁) = 0 ∧ orderOf (z s₂) = 0) :
    Infinite {z' : Fin t → N //
      Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s)} := by
  classical
  obtain ⟨s₁, s₂, hsne, hord₁, hord₂⟩ := htwo
  let zN : Fin t → N := fun s ↦
    ⟨z s, hz_gen ▸ le_iSup (fun u ↦ Subgroup.zpowers (z u)) s (Subgroup.mem_zpowers (z s))⟩
  let f : ℤ → {z' : Fin t → N //
      Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s)} :=
    fun m ↦ ⟨fun s ↦ if s = s₂ then zN s₂ * zN s₁ ^ m else zN s,
      inf_genTuple_family_spec N z hz_gen hz_indep hsne hord₂ m⟩
  refine Infinite.of_injective f fun m₁ m₂ hm ↦ ?_
  have hval := congrArg (fun w ↦ (w.1 s₂ : G)) hm
  dsimp only [f] at hval
  simp only [↓reduceIte, Subgroup.coe_mul, zN, Subgroup.coe_zpow] at hval
  have hpow : z s₁ ^ (m₁ - m₂) = 1 := by rw [zpow_sub, mul_left_cancel hval, mul_inv_cancel]
  have hdvd : ((orderOf (z s₁) : ℕ) : ℤ) ∣ m₁ - m₂ := orderOf_dvd_iff_zpow_eq_one.mpr hpow
  rw [hord₁, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hdvd
  exact hdvd

/-- In a central internal direct product $N = \prod_{s} \langle z_s \rangle$ with at least two
infinite-order generators $z_{s_1}, z_{s_2}$, the order-preserving generating tuples induce
infinitely many distinct coordinate tuples in $\prod_{u, s} \mathbb{Z}/(\mathrm{orderOf}(z_s))
\mathbb{Z}$. -/
theorem autLift_remark_infinite_rhs (N : Subgroup G) (hN_le : N ≤ Subgroup.center G) {t : ℕ}
    (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (htwo : ∃ s₁ s₂ : Fin t, s₁ ≠ s₂ ∧ orderOf (z s₁) = 0 ∧ orderOf (z s₂) = 0) :
    Infinite (Set.range fun (z' : {z' : Fin t → N //
        Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s)}) ↦
      fun u s ↦ directProductCoord N hN_le z hz_gen (z'.1 u) s) := by
  classical
  have hz_comm : ∀ s, z s ∈ Subgroup.center G := fun s ↦
    hN_le (hz_gen ▸ le_iSup (fun s' ↦ Subgroup.zpowers (z s')) s (Subgroup.mem_zpowers (z s)))
  obtain ⟨hcomm, _⟩ := isMulCommutative_and_fg_of_directProduct z hz_comm hz_gen
  obtain ⟨s₁, s₂, hsne, hord₁, hord₂⟩ := htwo
  let zN : Fin t → N := fun s ↦
    ⟨z s, hz_gen ▸ le_iSup (fun u ↦ Subgroup.zpowers (z u)) s (Subgroup.mem_zpowers (z s))⟩
  let f : ℤ → {z' : Fin t → N //
      Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s)} :=
    fun m ↦ ⟨fun s ↦ if s = s₂ then zN s₂ * zN s₁ ^ m else zN s,
      inf_genTuple_family_spec N z hz_gen hz_indep hsne hord₂ m⟩
  let g : ℤ → Set.range (fun (z' : {z' : Fin t → N //
      Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s)}) ↦
      fun u s ↦ directProductCoord N hN_le z hz_gen (z'.1 u) s) :=
    fun m ↦ ⟨_, ⟨f m, rfl⟩⟩
  refine Infinite.of_injective g fun m₁ m₂ hm ↦ ?_
  have hcoord := congrArg (fun x ↦ x.1 s₂ s₁) hm
  dsimp only [g] at hcoord
  have heval : ∀ m : ℤ, directProductCoord N hN_le z hz_gen ((f m).1 s₂) s₁ =
      (m : ZMod (orderOf (z s₁))) := fun m ↦ by
    let c : (s : Fin t) → ZMod (orderOf (z s)) := fun s ↦
      if s = s₁ then (m : ZMod (orderOf (z s))) else if s = s₂ then 1 else 0
    have hprod : (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (c s) : ℤ)).prod =
        ((f m).1 s₂ : G) := by
      let c₁ : (s : Fin t) → ZMod (orderOf (z s)) := fun s ↦
        if s = s₁ then (m : ZMod (orderOf (z s))) else 0
      let c₂ : (s : Fin t) → ZMod (orderOf (z s)) := fun s ↦
        if s = s₂ then 1 else 0
      have hp1 : (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (c₁ s) : ℤ)).prod = z s₁ ^ m := by
        rw [list_ofFn_prod_eq_single _ s₁]
        · simpa [c₁] using zpow_cast_zmod_eq (z s₁) rfl m
        · intro s hs
          simp [c₁, hs]
      have hp2 : (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (c₂ s) : ℤ)).prod = z s₂ := by
        rw [list_ofFn_prod_eq_single _ s₂]
        · simpa [c₂] using zpow_cast_zmod_eq (z s₂) rfl 1
        · intro s hs
          simp [c₂, hs]
      have hmul := list_prod_zpow_mul_list_prod_zpow z hz_comm
        (fun s ↦ (ZMod.cast (c₂ s) : ℤ)) (fun s ↦ (ZMod.cast (c₁ s) : ℤ))
      rw [hp2, hp1] at hmul
      have hfun : (fun s : Fin t ↦ z s ^ (ZMod.cast (c s) : ℤ)) =
          fun s : Fin t ↦ z s ^ ((ZMod.cast (c₂ s) : ℤ) + (ZMod.cast (c₁ s) : ℤ)) :=
        funext fun s ↦ by
          by_cases h1 : s = s₁
          · rw [h1]; simp [c, c₁, c₂, hsne]
          · by_cases h2 : s = s₂
            · rw [h2]; simp [c, c₁, c₂, Ne.symm hsne]
            · simp [c, c₁, c₂, h1, h2]
      rw [hfun, ← hmul]
      simp [f, zN]
    have hmem : (List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (c s) : ℤ)).prod ∈ N :=
      hprod.symm ▸ ((f m).1 s₂).2
    have hsub : (⟨(List.ofFn fun s : Fin t ↦ z s ^ (ZMod.cast (c s) : ℤ)).prod, hmem⟩ : N) =
        (f m).1 s₂ := Subtype.ext hprod
    rw [← hsub, directProductCoord_list_prod_zpow N hN_le z hz_gen hz_indep c hmem s₁]
    simp [c]
  rw [heval m₁, heval m₂, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    hord₁, Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at hcoord
  exact hcoord

private lemma finite_orderPresGenTuples_commGroup {N : Type*} [CommGroup N] {t : ℕ}
    (z : Fin t → N) (hz_gen : Subgroup.closure (Set.range z) = ⊤)
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (hatmost : ∀ s₁ s₂ : Fin t, orderOf (z s₁) = 0 → orderOf (z s₂) = 0 → s₁ = s₂) :
    Finite {z' : Fin t → N //
      Subgroup.closure (Set.range z') = ⊤ ∧ ∀ s, orderOf (z' s) = orderOf (z s)} := by
  have hprod_surj : ∀ y : N, ∃ c : Fin t → ℤ, y = ∏ s : Fin t, z s ^ c s := by
    let S : Subgroup N :=
      { carrier := {y : N | ∃ c : Fin t → ℤ, y = ∏ s : Fin t, z s ^ c s}
        one_mem' := ⟨fun _ ↦ 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          refine ⟨fun s ↦ c₁ s + c₂ s, ?_⟩
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun s _ ↦ (zpow_add (z s) _ _).symm
        inv_mem' := by
          rintro _ ⟨c, rfl⟩
          refine ⟨fun s ↦ -c s, inv_eq_of_mul_eq_one_right ?_⟩
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun s _ ↦ by rw [← zpow_add, add_neg_cancel, zpow_zero] }
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← hz_gen, Subgroup.closure_le]; rintro _ ⟨s₀, rfl⟩; classical
      exact ⟨fun s ↦ if s = s₀ then 1 else 0, by
        rw [Finset.prod_eq_single s₀ (fun s _ hs ↦ by simp [hs]) (by simp)]; simp⟩
    intro y
    have hy : y ∈ S := by rw [htop]; exact Subgroup.mem_top y
    exact hy
  have hprod_inj : ∀ c : Fin t → ℤ, (∏ s : Fin t, z s ^ c s) = 1 →
      ∀ s : Fin t, z s ^ c s = 1 := fun c hc s ↦ by
    have hcomm : Set.Pairwise (Finset.univ : Finset (Fin t))
        (Function.onFun Commute fun s' : Fin t ↦ z s' ^ c s') := fun i _ j _ _ ↦ Commute.all _ _
    have hnoncomm : (Finset.univ : Finset (Fin t)).noncommProd
        (fun s' ↦ z s' ^ c s') hcomm = 1 := by simpa [Finset.noncommProd_eq_prod] using hc
    exact Subgroup.eq_one_of_noncommProd_eq_one_of_iSupIndep Finset.univ _ hcomm
      (fun s' ↦ Subgroup.zpowers (z s')) hz_indep
      (fun s' _ ↦ Subgroup.zpow_mem_zpowers (z s') (c s')) hnoncomm s (Finset.mem_univ s)
  let fromCoord : ((s : Fin t) → ZMod (orderOf (z s))) →+ Additive N :=
    { toFun := fun c ↦ Additive.ofMul (∏ s : Fin t, z s ^ (ZMod.cast (c s) : ℤ))
      map_zero' := by apply Additive.toMul.injective; simp
      map_add' := fun a b ↦ by
        apply Additive.toMul.injective
        change (∏ s : Fin t, z s ^ (ZMod.cast (a s + b s) : ℤ)) =
          (∏ s : Fin t, z s ^ (ZMod.cast (a s) : ℤ)) *
            (∏ s : Fin t, z s ^ (ZMod.cast (b s) : ℤ))
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [← zpow_add, zpow_eq_zpow_iff_zmod (z s) rfl]; push_cast; simp }
  have hfc_surj : Function.Surjective fromCoord := fun y ↦ by
    obtain ⟨c, hc⟩ := hprod_surj (Additive.toMul y)
    refine ⟨fun s ↦ (c s : ZMod (orderOf (z s))), ?_⟩
    apply Additive.toMul.injective
    change (∏ s : Fin t, z s ^ (ZMod.cast (c s : ZMod (orderOf (z s))) : ℤ)) = Additive.toMul y
    rw [hc]
    exact Finset.prod_congr rfl fun s _ ↦ zpow_cast_zmod_eq (z s) rfl _
  have hfc_inj : Function.Injective fromCoord := fun a b hab ↦ by
    have hdiff : fromCoord (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hprod1 : (∏ s : Fin t, z s ^ (ZMod.cast ((a - b) s) : ℤ)) = 1 :=
      congrArg Additive.toMul hdiff
    ext s
    have hs1 := hprod_inj _ hprod1 s
    rw [← zpow_zero (z s), zpow_eq_zpow_iff_zmod (z s) rfl] at hs1
    simp only [ZMod.intCast_zmod_cast, Int.cast_zero, Pi.sub_apply, sub_eq_zero] at hs1
    exact hs1
  let eN : Additive N ≃+ ((s : Fin t) → ZMod (orderOf (z s))) :=
    (AddEquiv.ofBijective fromCoord ⟨hfc_inj, hfc_surj⟩).symm
  by_cases hall : ∀ s : Fin t, orderOf (z s) ≠ 0
  · have : ∀ s : Fin t, NeZero (orderOf (z s)) := fun s ↦ ⟨hall s⟩
    have : Finite N := Finite.of_surjective (fun c ↦ Additive.toMul (fromCoord c)) fun y ↦
      let ⟨c, hc⟩ := hfc_surj (Additive.ofMul y); ⟨c, congrArg Additive.toMul hc⟩
    exact inferInstance
  · push Not at hall; obtain ⟨s₀, hs₀⟩ := hall
    have hnz : ∀ s : {s : Fin t // s ≠ s₀}, NeZero (orderOf (z s.1)) := fun s ↦
      ⟨fun h0 ↦ s.2 (hatmost s.1 s₀ h0 hs₀)⟩
    let e0 : ZMod (orderOf (z s₀)) ≃+* ℤ := ZMod.ringEquivCongr hs₀
    let proj0 : Additive N →+ ℤ :=
      (e0.toAddEquiv.toAddMonoidHom).comp ((Pi.evalAddMonoidHom _ s₀).comp eN.toAddMonoidHom)
    have hproj_surj : Function.Surjective proj0 :=
      e0.surjective.comp ((Function.surjective_eval s₀).comp eN.surjective)
    let cod := ((Fin t → (s : {s : Fin t // s ≠ s₀}) → ZMod (orderOf (z s.1))) × Bool)
    let enc : {z' : Fin t → N //
        Subgroup.closure (Set.range z') = ⊤ ∧ ∀ s, orderOf (z' s) = orderOf (z s)} → cod :=
      fun z' ↦ (fun u s ↦ eN (Additive.ofMul (z'.1 u)) s.1,
        decide (proj0 (Additive.ofMul (z'.1 s₀)) = 1))
    have hz'_torsion : ∀ (z' : {z' : Fin t → N //
        Subgroup.closure (Set.range z') = ⊤ ∧ ∀ s, orderOf (z' s) = orderOf (z s)})
        {u : Fin t} (hu : u ≠ s₀), proj0 (Additive.ofMul (z'.1 u)) = 0 := fun z' {u} hu ↦ by
      have hord_pos : orderOf (z u) ≠ 0 := fun h0 ↦ hu (hatmost u s₀ h0 hs₀)
      have hpow : z'.1 u ^ orderOf (z u) = 1 := by rw [← z'.2.2 u, pow_orderOf_eq_one]
      have hsmul : orderOf (z u) • proj0 (Additive.ofMul (z'.1 u)) = 0 := by
        rw [← map_nsmul, show orderOf (z u) • Additive.ofMul (z'.1 u) = 0 from by
          apply Additive.toMul.injective; simpa using hpow, map_zero]
      rw [nsmul_eq_mul, mul_eq_zero] at hsmul
      exact hsmul.resolve_left (Nat.cast_ne_zero.mpr hord_pos)
    have hz'_unit : ∀ z' : {z' : Fin t → N //
        Subgroup.closure (Set.range z') = ⊤ ∧ ∀ s, orderOf (z' s) = orderOf (z s)},
        proj0 (Additive.ofMul (z'.1 s₀)) = 1 ∨ proj0 (Additive.ofMul (z'.1 s₀)) = -1 := fun z' ↦ by
      have hadd_top : AddSubgroup.closure (Set.range fun u ↦ Additive.ofMul (z'.1 u)) = ⊤ := by
        rw [eq_top_iff]; intro a _
        suffices ∀ b : N, b ∈ Subgroup.closure (Set.range z'.1) →
            Additive.ofMul b ∈ AddSubgroup.closure (Set.range fun u ↦ Additive.ofMul (z'.1 u)) from
          Additive.ofMul.apply_symm_apply a ▸
            this (Additive.toMul a) (by rw [z'.2.1]; exact Subgroup.mem_top _)
        intro b hb
        induction hb using Subgroup.closure_induction with
        | mem x hx => obtain ⟨u, rfl⟩ := hx; exact AddSubgroup.subset_closure ⟨u, rfl⟩
        | one => exact zero_mem _
        | mul _ _ _ _ hx hy => exact add_mem hx hy
        | inv _ _ hx => exact neg_mem hx
      have hmap_top : AddSubgroup.closure (Set.range fun u ↦ proj0 (Additive.ofMul (z'.1 u))) =
          ⊤ := by
        rw [show (fun u ↦ proj0 (Additive.ofMul (z'.1 u))) =
            proj0 ∘ (fun u ↦ Additive.ofMul (z'.1 u)) from rfl,
          Set.range_comp, ← AddMonoidHom.map_closure, hadd_top, AddSubgroup.map_top]
        exact AddMonoidHom.range_eq_top.mpr hproj_surj
      have hrange_sub : Set.range (fun u ↦ proj0 (Additive.ofMul (z'.1 u))) ⊆
          {proj0 (Additive.ofMul (z'.1 s₀)), 0} := by
        rintro _ ⟨u, rfl⟩
        dsimp only
        by_cases hu : u = s₀
        · rw [hu]; exact Set.mem_insert _ _
        · rw [hz'_torsion z' hu]; exact Set.mem_insert_of_mem _ rfl
      have hcl_sing : AddSubgroup.closure {proj0 (Additive.ofMul (z'.1 s₀))} = ⊤ := by
        have hle := AddSubgroup.closure_mono hrange_sub
        rw [hmap_top] at hle
        have hcl_eq : AddSubgroup.closure {proj0 (Additive.ofMul (z'.1 s₀)), (0 : ℤ)} =
            AddSubgroup.closure {proj0 (Additive.ofMul (z'.1 s₀))} := by
          refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_)
            (AddSubgroup.closure_mono fun x hx ↦ by
              rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_insert _ _)
          rintro y (rfl | rfl)
          · exact AddSubgroup.subset_closure rfl
          · exact zero_mem _
        rw [eq_top_iff]; intro x _
        rw [← hcl_eq]; exact hle (AddSubgroup.mem_top x)
      have h1 : (1 : ℤ) ∈ AddSubgroup.closure {proj0 (Additive.ofMul (z'.1 s₀))} := by
        rw [hcl_sing]; exact AddSubgroup.mem_top 1
      rw [AddSubgroup.mem_closure_singleton] at h1
      obtain ⟨m, hm⟩ := h1
      rw [zsmul_eq_mul, mul_comm] at hm
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    refine Finite.of_injective enc fun z₁ z₂ henc ↦ ?_
    ext u
    apply Additive.ofMul.injective
    apply eN.injective
    ext s
    by_cases hs : s = s₀
    · rw [hs]
      have hproj_eq : proj0 (Additive.ofMul (z₁.1 u)) = proj0 (Additive.ofMul (z₂.1 u)) := by
        by_cases hu : u = s₀
        · rw [hu]
          have hsnd := congrArg Prod.snd henc
          rcases hz'_unit z₁ with h1 | h1 <;> rcases hz'_unit z₂ with h2 | h2 <;>
            simp [enc, h1, h2] at hsnd ⊢
        · rw [hz'_torsion z₁ hu, hz'_torsion z₂ hu]
      exact e0.injective hproj_eq
    · exact congrFun (congrFun (congrArg Prod.fst henc) u) ⟨s, hs⟩

/-- In an abelian internal direct product $N = \prod_{s} \langle z_s \rangle$ with at most one
infinite-order generator $z_s$, there are only finitely many order-preserving generating tuples
of $N$. -/
theorem autLift_remark_finite_genPairs (N : Subgroup G) [IsMulCommutative N] {t : ℕ}
    (z : Fin t → G) (hz_gen : N = ⨆ s : Fin t, Subgroup.zpowers (z s))
    (hz_indep : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (z s)))
    (hatmost : ∀ s₁ s₂ : Fin t, orderOf (z s₁) = 0 → orderOf (z s₂) = 0 → s₁ = s₂) :
    Finite {z' : Fin t → N //
      Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s)} := by
  let grpN : Group N := inferInstance
  let _ : CommGroup N := { grpN with mul_comm := fun a b ↦ mul_comm' a b }
  let zN : Fin t → N := fun s ↦
    ⟨z s, hz_gen ▸ le_iSup (fun u ↦ Subgroup.zpowers (z u)) s (Subgroup.mem_zpowers (z s))⟩
  have hclG : Subgroup.closure (Set.range z) = N := by
    rw [hz_gen]
    refine le_antisymm ?_
      (iSup_le fun s ↦ Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨s, rfl⟩))
    rw [Subgroup.closure_le]; rintro _ ⟨s, rfl⟩
    exact le_iSup (fun u ↦ Subgroup.zpowers (z u)) s (Subgroup.mem_zpowers (z s))
  have hcl_N : Subgroup.closure (Set.range zN) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, hy⟩ _
    have hmap : Subgroup.map N.subtype (Subgroup.closure (Set.range zN)) =
        Subgroup.closure (Set.range z) := by
      rw [MonoidHom.map_closure]; congr 1; ext x; simp [zN]
    have hy' : y ∈ Subgroup.map N.subtype (Subgroup.closure (Set.range zN)) := by
      rw [hmap, hclG]; exact hy
    obtain ⟨⟨x, hx⟩, hxS, hxy⟩ := hy'; obtain rfl : x = y := hxy; exact hxS
  have hindep_N : iSupIndep (fun s : Fin t ↦ Subgroup.zpowers (zN s)) := by
    rw [iSupIndep_def]
    intro s; rw [disjoint_iff]; ext ⟨x, hx⟩
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by rw [h]; exact ⟨one_mem _, one_mem _⟩⟩
    have h1' : x ∈ Subgroup.zpowers (z s) := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h1
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    have h2' : x ∈ ⨆ s' ≠ s, Subgroup.zpowers (z s') := by
      have hmap : Subgroup.map N.subtype (⨆ s' ≠ s, Subgroup.zpowers (zN s')) =
          ⨆ s' ≠ s, Subgroup.zpowers (z s') := by
        simp [Subgroup.map_iSup, MonoidHom.map_zpowers, zN]
      rw [← hmap]; exact ⟨⟨x, hx⟩, h2, rfl⟩
    have hinf : x ∈ Subgroup.zpowers (z s) ⊓ ⨆ s' ≠ s, Subgroup.zpowers (z s') := ⟨h1', h2'⟩
    rw [(iSupIndep_def.mp hz_indep s).eq_bot] at hinf
    exact Subtype.ext hinf
  have hatmost_N : ∀ s₁ s₂, orderOf (zN s₁) = 0 → orderOf (zN s₂) = 0 → s₁ = s₂ := by
    intro s₁ s₂ h₁ h₂
    rw [← Subgroup.orderOf_coe (zN s₁)] at h₁; rw [← Subgroup.orderOf_coe (zN s₂)] at h₂
    exact hatmost s₁ s₂ h₁ h₂
  have hfin := finite_orderPresGenTuples_commGroup zN hcl_N hindep_N hatmost_N
  let emb : {z' : Fin t → N //
      Subgroup.closure (Set.range ((↑) ∘ z')) = N ∧ ∀ s, orderOf (z' s) = orderOf (z s)} →
      {z' : Fin t → N //
        Subgroup.closure (Set.range z') = ⊤ ∧ ∀ s, orderOf (z' s) = orderOf (zN s)} :=
    fun z' ↦ ⟨z'.1, by
      rw [eq_top_iff]; rintro ⟨y, hy⟩ _
      have hmap : Subgroup.map N.subtype (Subgroup.closure (Set.range z'.1)) =
          Subgroup.closure (Set.range ((↑) ∘ z'.1)) := by
        rw [MonoidHom.map_closure]; congr 1; ext x; simp
      have hy' : y ∈ Subgroup.map N.subtype (Subgroup.closure (Set.range z'.1)) := by
        rw [hmap, z'.2.1]; exact hy
      obtain ⟨⟨x, hx⟩, hxS, hxy⟩ := hy'; obtain rfl : x = y := hxy; exact hxS,
    fun s ↦ by rw [z'.2.2 s, ← Subgroup.orderOf_coe (zN s)]⟩
  exact Finite.of_injective emb fun z₁ z₂ h ↦ Subtype.ext (congrArg (fun w ↦ w.1) h)

end DirectProductAndRemark

end

end Papers.arxiv_1304_4632
