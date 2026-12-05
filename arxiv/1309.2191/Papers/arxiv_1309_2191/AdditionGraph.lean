module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Murphy, Eyvindur Ari Palsson, and
   Giorgis Petridis, "The Cardinality of Sumsets: Different Summands", arXiv:1309.2191 (v3),
   https://arxiv.org/abs/1309.2191. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_2191.GraphCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Addition Graphs, Forward-Reach Subgraphs, and Channels of Hypercube Graphs

This module formalizes addition graphs `G_+(A, B_1, ..., B_h)` (Example 5.2 and Proposition 5.7
that they are square commutative), forward-reach subgraphs `forwardReach`, and channels of
hypercube graphs (Example 5.4 and Lemma 5.8).

## Main declarations

* `Papers.«arxiv-1309.2191».HypercubeGraph.additionGraph`: the addition graph
  `G_+(A, B_1, ..., B_h)` in an abelian group (Example 5.2).
* `Papers.«arxiv-1309.2191».HypercubeGraph.isSquareCommutative_additionGraph`: Proposition 5.7
  (Ruzsa) that `additionGraph A B` is square commutative.
* `Papers.«arxiv-1309.2191».HypercubeGraph.forwardReach`: forward-reachability induced hypercube
  subgraph preserving square commutativity.
* `Papers.«arxiv-1309.2191».HypercubeGraph.channel`,
  `Papers.«arxiv-1309.2191».HypercubeGraph.IsSquareCommutative.channel`,
  `Papers.«arxiv-1309.2191».HypercubeGraph.channelHypercube`,
  `Papers.«arxiv-1309.2191».HypercubeGraph.IsSquareCommutative.channelHypercube`:
  general channels, Example 5.4, and Lemma 5.8.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Sections 5.1–5.2:
  Example 5.2 (`main.tex:451–457`), Example 5.4 (`main.tex:464–476`), Proposition 5.7
  (`main.tex:507–510`), and Lemma 5.8 (`main.tex:512–519`).
-/

@[expose] public section

open Finset
open scoped Pointwise BigOperators

namespace Papers.arxiv_1309_2191

namespace HypercubeGraph

/-! ### Addition graphs (Example 5.2 and Proposition 5.7) -/

/-- The addition graph `G_+(A, B_1, ..., B_h)` in an abelian group `M`
(Example 5.2, `main.tex:451–457`). -/
def additionGraph {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    (A : Finset M) (B : Fin h → Finset M) : HypercubeGraph h where
  V := Σ I : Finset (Fin h), ↥(A + I.sum B)
  digraph := ⟨fun u v ↦ ∃ i : Fin h, ∃ (_ : i ∉ u.1), v.1 = insert i u.1 ∧
    ∃ b ∈ B i, v.2.1 = u.2.1 + b⟩
  idx u := u.1
  adj_idx := by rintro u v ⟨i, hi, hv, _⟩; exact ⟨i, hi, hv⟩

/-- Constructor for vertices of `additionGraph A B`. -/
def additionGraphMk {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    {A : Finset M} {B : Fin h → Finset M} (I : Finset (Fin h)) (x : M)
    (hx : x ∈ A + I.sum B) : (additionGraph A B).V :=
  ⟨I, ⟨x, hx⟩⟩

/-- Canonical `0`-layer vertex of `additionGraph A B` (requires `0 ∈ A`). -/
def additionGraphZero {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    (A : Finset M) (B : Fin h → Finset M) (h0 : (0 : M) ∈ A) : (additionGraph A B).V :=
  ⟨∅, ⟨0, by simpa using h0⟩⟩

/-- Hypercube index of a vertex in `additionGraph A B`. -/
@[simp]
theorem additionGraph_idx {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    {A : Finset M} {B : Fin h → Finset M} (v : (additionGraph A B).V) :
    (additionGraph A B).idx v = v.1 :=
  rfl

/-- Index and ambient group value determine a vertex of `additionGraph A B`. -/
theorem additionGraph_ext {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    {A : Finset M} {B : Fin h → Finset M} {u v : (additionGraph A B).V}
    (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1) : u = v := by
  rcases u with ⟨Iu, ⟨xu, hxu⟩⟩
  rcases v with ⟨Iv, ⟨xv, hxv⟩⟩
  dsimp only at h1 h2
  subst h1 h2
  rfl

/-- Constructor projection equations for `additionGraphMk`. -/
@[simp]
theorem additionGraphMk_fst {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    {A : Finset M} {B : Fin h → Finset M} (I : Finset (Fin h)) (x : M)
    (hx : x ∈ A + I.sum B) :
    (additionGraphMk (A := A) (B := B) I x hx).1 = I :=
  rfl

/-- Ambient value projection for `additionGraphMk`. -/
@[simp]
theorem additionGraphMk_val {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    {A : Finset M} {B : Fin h → Finset M} (I : Finset (Fin h)) (x : M)
    (hx : x ∈ A + I.sum B) :
    (additionGraphMk (A := A) (B := B) I x hx).2.1 = x :=
  rfl

/-- Projection equations for `additionGraphZero`. -/
@[simp]
theorem additionGraphZero_fst {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    (A : Finset M) (B : Fin h → Finset M) (h0 : (0 : M) ∈ A) :
    (additionGraphZero A B h0).1 = ∅ :=
  rfl

/-- Ambient value of `additionGraphZero` is `0`. -/
@[simp]
theorem additionGraphZero_val {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    (A : Finset M) (B : Fin h → Finset M) (h0 : (0 : M) ∈ A) :
    (additionGraphZero A B h0).2.1 = 0 :=
  rfl

/-- `additionGraphZero` lies in layer `0` of `additionGraph A B`. -/
theorem additionGraphZero_mem_layerSet_zero {M : Type*} [AddCommGroup M] [DecidableEq M]
    {h : ℕ} (A : Finset M) (B : Fin h → Finset M) (h0 : (0 : M) ∈ A) :
    additionGraphZero A B h0 ∈ (additionGraph A B).toLayeredGraph.layerSet 0 :=
  mem_layerSet_toLayeredGraph_zero.mpr rfl

/-- In `additionGraph {0} B`, layer `0` is the singleton `{additionGraphZero {0} B _}`. -/
theorem layerSet_additionGraph_singleton_zero {M : Type*} [AddCommGroup M] [DecidableEq M]
    {h : ℕ} (B : Fin h → Finset M) :
    (additionGraph ({(0 : M)} : Finset M) B).toLayeredGraph.layerSet 0 =
      ({additionGraphZero ({(0 : M)} : Finset M) B (Finset.mem_singleton_self 0)} :
        Finset (additionGraph ({(0 : M)} : Finset M) B).V) := by
  rw [layerSet_toLayeredGraph_zero]
  ext v
  rw [mem_piece_iff, additionGraph_idx, Finset.mem_singleton]
  constructor
  · intro hv
    have hx : v.2.1 ∈ ({(0 : M)} : Finset M) := by simpa [hv] using v.2.2
    rw [Finset.mem_singleton] at hx
    exact additionGraph_ext hv hx
  · intro hv
    subst hv
    rfl

/-- The `I`-th piece of `additionGraph A B` has cardinality `|A + ∑_{i ∈ I} B_i|`. -/
theorem additionGraph_piece_card {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    (A : Finset M) (B : Fin h → Finset M) (I : Finset (Fin h)) :
    ((additionGraph A B).piece I).card = (A + I.sum B).card := by
  classical
  let e : ↥(A + I.sum B) ≃ ((additionGraph A B).piece I) :=
    { toFun := fun x ↦ ⟨⟨I, x⟩, mem_piece_iff.mpr rfl⟩
      invFun := fun v ↦ ⟨v.1.2.1, by
        have hI : v.1.1 = I := mem_piece_iff.mp v.2
        simpa [hI] using v.1.2.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨I', ⟨x, hx⟩⟩, hv⟩ ↦ by
        have hI : I' = I := mem_piece_iff.mp hv
        subst hI
        rfl }
  rw [← Fintype.card_coe ((additionGraph A B).piece I), ← Fintype.card_congr e, Fintype.card_coe]

/-- Reachability in `additionGraph A B` from `u ∈ U_I` to `v ∈ U_{I'}` (with `I ⊆ I'`) is
equivalent to `v.val - u.val ∈ ∑_{i ∈ I' \ I} B_i`. -/
theorem reachable_additionGraph_iff {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    {A : Finset M} {B : Fin h → Finset M} {u v : (additionGraph A B).V} :
    (additionGraph A B).Reachable u v ↔
      u.1 ⊆ v.1 ∧ v.2.1 - u.2.1 ∈ (v.1 \ u.1).sum B := by
  classical
  constructor
  · intro huv
    induction huv with
    | refl => exact ⟨Subset.rfl, by simp⟩
    | @tail b c hub hbc ih =>
      obtain ⟨hsub, hmem⟩ := ih
      obtain ⟨i, hi_not, hci, x, hxB, hcx⟩ := hbc
      have hsub' : u.1 ⊆ c.1 := hsub.trans (by rw [hci]; exact Finset.subset_insert i _)
      refine ⟨hsub', ?_⟩
      have hsdiff : c.1 \ u.1 = insert i (b.1 \ u.1) := by
        have hi_not_u : i ∉ u.1 := fun hu ↦ hi_not (hsub hu)
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert, hci]
        by_cases ha : a = i
        · subst ha; simp [hi_not_u]
        · simp [ha]
      have hi_not_sdiff : i ∉ b.1 \ u.1 := fun hmem_s ↦ hi_not (Finset.mem_sdiff.mp hmem_s).1
      rw [hsdiff, Finset.sum_insert hi_not_sdiff]
      have heq : c.2.1 - u.2.1 = x + (b.2.1 - u.2.1) := by rw [hcx]; abel
      rw [heq]
      exact Finset.add_mem_add hxB hmem
  · rintro ⟨hsub, hmem⟩
    have hcard : ∀ (n : ℕ) (w : (additionGraph A B).V),
        u.1 ⊆ w.1 → (w.1 \ u.1).card = n → w.2.1 - u.2.1 ∈ (w.1 \ u.1).sum B →
        (additionGraph A B).Reachable u w := by
      intro n
      induction n with
      | zero =>
        intro w hwu h0 hdiff
        have hsdiff_emp : w.1 \ u.1 = ∅ := Finset.card_eq_zero.mp h0
        have hw_eq : w.1 = u.1 := by
          ext a
          constructor
          · intro ha
            by_contra ha_not
            have : a ∈ w.1 \ u.1 := Finset.mem_sdiff.mpr ⟨ha, ha_not⟩
            rw [hsdiff_emp] at this
            exact Finset.notMem_empty _ this
          · exact fun ha ↦ hwu ha
        rw [hsdiff_emp, Finset.sum_empty] at hdiff
        have hdiff0 : w.2.1 - u.2.1 = 0 := Finset.mem_singleton.mp hdiff
        have hw_val : w.2.1 = u.2.1 := sub_eq_zero.mp hdiff0
        have : w = u := by
          rcases w with ⟨w1, ⟨w2, hw2⟩⟩
          rcases u with ⟨u1, ⟨u2, hu2⟩⟩
          dsimp only at hw_eq hw_val
          subst hw_eq hw_val
          rfl
        rw [this]
        exact DirectedGraph.reachable_refl _ _
      | succ n ih =>
        intro w hwu hcard_succ hdiff
        have hsdiff_ne : (w.1 \ u.1).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hi_mem⟩ := hsdiff_ne
        have hi_w : i ∈ w.1 := (Finset.mem_sdiff.mp hi_mem).1
        have hi_u : i ∉ u.1 := (Finset.mem_sdiff.mp hi_mem).2
        let J : Finset (Fin h) := w.1.erase i
        have hi_not_J : i ∉ J := Finset.notMem_erase i w.1
        have hJ_ins : insert i J = w.1 := Finset.insert_erase hi_w
        have hsdiff_eq : w.1 \ u.1 = insert i (J \ u.1) := by
          rw [← hJ_ins, Finset.insert_sdiff_of_notMem _ hi_u]
        have hi_not_Jsdiff : i ∉ J \ u.1 := fun h ↦ hi_not_J (Finset.mem_sdiff.mp h).1
        rw [hsdiff_eq, Finset.sum_insert hi_not_Jsdiff] at hdiff
        obtain ⟨b, hbB, r, hr_sum, hsum_eq⟩ := Finset.mem_add.mp hdiff
        have h_mid_mem : w.2.1 - b ∈ A + J.sum B := by
          have hwb : w.2.1 - b = u.2.1 + r := by
            rw [eq_sub_iff_add_eq] at hsum_eq
            rw [← hsum_eq]
            abel
          have huJ : u.1 ⊆ J := fun a ha ↦ Finset.mem_erase.mpr
            ⟨fun heq ↦ hi_u (heq ▸ ha), hwu ha⟩
          have hJ_split : J = u.1 ∪ (J \ u.1) := (Finset.union_sdiff_of_subset huJ).symm
          have hJ_sum : J.sum B = u.1.sum B + (J \ u.1).sum B := by
            conv_lhs => rw [hJ_split]
            exact Finset.sum_union disjoint_sdiff_self_right
          rw [hwb, hJ_sum, ← add_assoc]
          exact Finset.add_mem_add u.2.2 hr_sum
        let v_mid : (additionGraph A B).V := ⟨J, ⟨w.2.1 - b, h_mid_mem⟩⟩
        have h_step : (additionGraph A B).adj v_mid w :=
          ⟨i, hi_not_J, hJ_ins.symm, b, hbB, by simp [v_mid]⟩
        have huv_sub : u.1 ⊆ v_mid.1 := fun a ha ↦ Finset.mem_erase.mpr
          ⟨fun heq ↦ hi_u (heq ▸ ha), hwu ha⟩
        have hcard_J : (v_mid.1 \ u.1).card = n := by
          have h1 := Finset.card_insert_of_notMem hi_not_Jsdiff
          rw [← hsdiff_eq, hcard_succ] at h1
          exact Nat.succ.inj h1.symm
        have hdiff_J : v_mid.2.1 - u.2.1 ∈ (v_mid.1 \ u.1).sum B := by
          have : v_mid.2.1 - u.2.1 = r := by
            dsimp [v_mid]
            rw [eq_sub_iff_add_eq] at hsum_eq
            rw [← hsum_eq]
            abel
          rw [this]
          exact hr_sum
        exact DirectedGraph.reachable_trans (ih v_mid huv_sub hcard_J hdiff_J)
          (DirectedGraph.reachable_single h_step)
    exact hcard (v.1 \ u.1).card v hsub rfl hmem

/-- **Proposition 5.7 (Ruzsa)** (`main.tex:507–510`): every addition graph
`G_+(A, B_1, ..., B_h)` is square commutative. -/
theorem isSquareCommutative_additionGraph {M : Type*} [AddCommGroup M] [DecidableEq M] {h : ℕ}
    (A : Finset M) (B : Fin h → Finset M) :
    (additionGraph A B).IsSquareCommutative := by
  have h_ext : ∀ {u₁ u₂ : (additionGraph A B).V}, u₁.1 = u₂.1 → u₁.2.1 = u₂.2.1 → u₁ = u₂ := by
    rintro ⟨I₁, ⟨x₁, hx₁⟩⟩ ⟨I₂, ⟨x₂, hx₂⟩⟩ rfl rfl
    rfl
  refine ⟨?_, ?_⟩
  · -- Upward square commutativity
    rintro I I' I'' h1 h2 v v' hv hv' hvv' n v'' hinj hv'' hv'v''
    obtain ⟨i₁, hi₁_not, rfl⟩ := h1
    obtain ⟨i₂, hi₂_not, rfl⟩ := h2
    have hcomp : cubeComplement I (insert i₁ I) (insert i₂ (insert i₁ I)) = insert i₂ I :=
      cubeComplement_insert I hi₂_not
    have hne : i₂ ≠ i₁ := fun heq ↦ hi₂_not (by simp [heq])
    have hi₂_notI : i₂ ∉ I := fun hmem ↦ hi₂_not (Finset.mem_insert_of_mem hmem)
    have hv_idx : v.1 = I := mem_piece_iff.mp hv
    have hv'_idx : v'.1 = insert i₁ I := mem_piece_iff.mp hv'
    obtain ⟨j₁, hj₁_not, hj₁_ins, b₁, hb₁, hvb₁⟩ := hvv'
    have hj₁_eq : j₁ = i₁ := by
      have h1 : j₁ ∈ insert i₁ I := by
        rw [← hv'_idx, hj₁_ins, hv_idx]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp h1 with rfl | hbad
      · rfl
      · exact absurd hbad (by rwa [hv_idx] at hj₁_not)
    obtain rfl := hj₁_eq
    have hb₂_ex : ∀ k : Fin n, ∃ b₂ ∈ B i₂, (v'' k).2.1 = v'.2.1 + b₂ := by
      intro k
      obtain ⟨j₂, hj₂_not, hj₂_ins, b₂, hb₂, hvk⟩ := hv'v'' k
      have hvk_idx : (v'' k).1 = insert i₂ (insert j₁ I) := mem_piece_iff.mp (hv'' k)
      have hj₂_eq : j₂ = i₂ := by
        have hmem : j₂ ∈ insert i₂ (insert j₁ I) := by
          rw [← hvk_idx, hj₂_ins, hv'_idx]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with rfl | hbad
        · rfl
        · exact absurd hbad (by rwa [hv'_idx] at hj₂_not)
      obtain rfl := hj₂_eq
      exact ⟨b₂, hb₂, hvk⟩
    choose b₂ hb₂_mem hb₂_eq using hb₂_ex
    have hw_mem : ∀ k : Fin n, v.2.1 + b₂ k ∈ A + (insert i₂ I).sum B := by
      intro k
      rw [Finset.sum_insert hi₂_notI, add_comm (B i₂), ← add_assoc]
      have hv_sum : v.2.1 ∈ A + I.sum B := by rw [← hv_idx]; exact v.2.2
      exact Finset.add_mem_add hv_sum (hb₂_mem k)
    let w : Fin n → (additionGraph A B).V := fun k ↦ ⟨insert i₂ I, ⟨v.2.1 + b₂ k, hw_mem k⟩⟩
    refine ⟨w, ?_, ?_, ?_⟩
    · intro k₁ k₂ heq
      have hval : v.2.1 + b₂ k₁ = v.2.1 + b₂ k₂ := congrArg (fun x ↦ x.2.1) heq
      have hb_eq : b₂ k₁ = b₂ k₂ := add_left_cancel hval
      have hv''_val : (v'' k₁).2.1 = (v'' k₂).2.1 := by
        rw [hb₂_eq k₁, hb₂_eq k₂, hb_eq]
      have hv''_idx : (v'' k₁).1 = (v'' k₂).1 :=
        (mem_piece_iff.mp (hv'' k₁)).trans (mem_piece_iff.mp (hv'' k₂)).symm
      exact hinj (h_ext hv''_idx hv''_val)
    · intro k
      rw [hcomp, mem_piece_iff]
      rfl
    · intro k
      refine ⟨⟨i₂, by rw [hv_idx]; exact hi₂_notI, by rw [hv_idx], b₂ k, hb₂_mem k, rfl⟩, ?_⟩
      have hi₁_not2 : j₁ ∉ insert i₂ I := by simp [hne.symm, hi₁_not]
      refine ⟨j₁, hi₁_not2, ?_, b₁, hb₁, ?_⟩
      · have hk_idx : (v'' k).1 = insert i₂ (insert j₁ I) := mem_piece_iff.mp (hv'' k)
        rw [hk_idx, Finset.insert_comm]
      · rw [hb₂_eq k, hvb₁, add_right_comm]
  · -- Downward square commutativity
    rintro I I' I'' h1 h2 n v hinj v' v'' hv' hv'' hv hvv' hv'v''
    obtain ⟨i₁, hi₁_not, rfl⟩ := h1
    obtain ⟨i₂, hi₂_not, rfl⟩ := h2
    have hcomp : cubeComplement I (insert i₁ I) (insert i₂ (insert i₁ I)) = insert i₂ I :=
      cubeComplement_insert I hi₂_not
    have hne : i₂ ≠ i₁ := fun heq ↦ hi₂_not (by simp [heq])
    have hi₂_notI : i₂ ∉ I := fun hmem ↦ hi₂_not (Finset.mem_insert_of_mem hmem)
    have hv'_idx : v'.1 = insert i₁ I := mem_piece_iff.mp hv'
    have hv''_idx : v''.1 = insert i₂ (insert i₁ I) := mem_piece_iff.mp hv''
    obtain ⟨j₂, hj₂_not, hj₂_ins, b₂, hb₂, hv''_eq⟩ := hv'v''
    have hj₂_eq : j₂ = i₂ := by
      have hmem : j₂ ∈ insert i₂ (insert i₁ I) := by
        rw [← hv''_idx, hj₂_ins, hv'_idx]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with rfl | hbad
      · rfl
      · exact absurd hbad (by rwa [hv'_idx] at hj₂_not)
    obtain rfl := hj₂_eq
    have hb₁_ex : ∀ k : Fin n, ∃ b₁ ∈ B i₁, v'.2.1 = (v k).2.1 + b₁ := by
      intro k
      obtain ⟨j₁, hj₁_not, hj₁_ins, b₁, hb₁, hvk⟩ := hvv' k
      have hvk_idx : (v k).1 = I := mem_piece_iff.mp (hv k)
      have hj₁_eq : j₁ = i₁ := by
        have hmem : j₁ ∈ insert i₁ I := by
          rw [← hv'_idx, hj₁_ins, hvk_idx]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with rfl | hbad
        · rfl
        · exact absurd hbad (by rwa [hvk_idx] at hj₁_not)
      obtain rfl := hj₁_eq
      exact ⟨b₁, hb₁, hvk⟩
    choose b₁ hb₁_mem hb₁_eq using hb₁_ex
    have hw_mem : ∀ k : Fin n, (v k).2.1 + b₂ ∈ A + (insert j₂ I).sum B := by
      intro k
      rw [Finset.sum_insert hi₂_notI, add_comm (B j₂), ← add_assoc]
      have hvk_idx : (v k).1 = I := mem_piece_iff.mp (hv k)
      have hv_sum : (v k).2.1 ∈ A + I.sum B := by rw [← hvk_idx]; exact (v k).2.2
      exact Finset.add_mem_add hv_sum hb₂
    let w : Fin n → (additionGraph A B).V := fun k ↦ ⟨insert j₂ I, ⟨(v k).2.1 + b₂, hw_mem k⟩⟩
    refine ⟨w, ?_, ?_, ?_⟩
    · intro k₁ k₂ heq
      have hval : (v k₁).2.1 + b₂ = (v k₂).2.1 + b₂ := congrArg (fun x ↦ x.2.1) heq
      have hv_val : (v k₁).2.1 = (v k₂).2.1 := add_right_cancel hval
      have hv_idx : (v k₁).1 = (v k₂).1 :=
        (mem_piece_iff.mp (hv k₁)).trans (mem_piece_iff.mp (hv k₂)).symm
      exact hinj (h_ext hv_idx hv_val)
    · intro k
      rw [hcomp, mem_piece_iff]
      rfl
    · intro k
      have hvk_idx : (v k).1 = I := mem_piece_iff.mp (hv k)
      refine ⟨⟨j₂, by rw [hvk_idx]; exact hi₂_notI, by rw [hvk_idx], b₂, hb₂, rfl⟩, ?_⟩
      have hi₁_not2 : i₁ ∉ insert j₂ I := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hbad
        · exact hne rfl
        · exact hi₁_not hbad
      refine ⟨i₁, hi₁_not2, ?_, b₁ k, hb₁_mem k, ?_⟩
      · rw [hv''_idx, Finset.insert_comm]
      · rw [hv''_eq, hb₁_eq k, add_right_comm]

/-! ### Channels and forward-reach subgraphs of hypercube graphs (Example 5.4, Lemma 5.8) -/

/-- The finset of vertices reachable from `X` in `G`. -/
noncomputable def forwardReachVerts {h : ℕ} (G : HypercubeGraph h) (X : Finset G.V) :
    Finset G.V := by
  classical exact Finset.univ.filter fun v ↦ ∃ x ∈ X, G.Reachable x v

/-- Membership characterization for `forwardReachVerts`. -/
@[simp]
theorem mem_forwardReachVerts_iff {h : ℕ} {G : HypercubeGraph h} {X : Finset G.V} {v : G.V} :
    v ∈ G.forwardReachVerts X ↔ ∃ x ∈ X, G.Reachable x v := by
  classical simp [forwardReachVerts]

/-- The forward-reachability subgraph `G_X` of a `Q_h`-hypercube graph `G` from `X ⊆ V_0(G)`,
induced on all vertices reachable from `X`. -/
noncomputable def forwardReach {h : ℕ} (G : HypercubeGraph h) (X : Finset G.V) :
    HypercubeGraph h where
  V := {v : G.V // v ∈ G.forwardReachVerts X}
  digraph := ⟨fun u v ↦ G.adj u.1 v.1⟩
  idx v := G.idx v.1
  adj_idx h := G.adj_idx h

/-- Piece membership in `forwardReach G X` coincides with piece membership in `G`. -/
theorem mem_piece_forwardReach_iff {h : ℕ} {G : HypercubeGraph h} {X : Finset G.V}
    {I : Finset (Fin h)} {v : (G.forwardReach X).V} :
    v ∈ (G.forwardReach X).piece I ↔ v.1 ∈ G.piece I := by
  rw [mem_piece_iff, mem_piece_iff]
  rfl

/-- Reachability in `forwardReach G X` coincides with reachability in `G`. -/
@[simp]
theorem reachable_forwardReach_iff {h : ℕ} {G : HypercubeGraph h} {X : Finset G.V}
    {u v : (G.forwardReach X).V} :
    (G.forwardReach X).Reachable u v ↔ G.Reachable u.1 v.1 := by
  constructor
  · intro huv
    induction huv with
    | refl => exact G.reachable_refl u.1
    | @tail _ _ _ hbc ih => exact G.reachable_trans ih (G.reachable_single hbc)
  · intro huv
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    dsimp only at huv
    induction huv with
    | refl => exact (G.forwardReach X).reachable_refl ⟨u, hu⟩
    | @tail b c hub hbc ih =>
      have hb_in : b ∈ G.forwardReachVerts X := by
        obtain ⟨x, hx, hxu⟩ := mem_forwardReachVerts_iff.mp hu
        exact mem_forwardReachVerts_iff.mpr ⟨x, hx, G.reachable_trans hxu hub⟩
      exact (G.forwardReach X).reachable_trans (ih hb_in)
        ((G.forwardReach X).reachable_single (u := ⟨b, hb_in⟩) (v := ⟨c, hv⟩) hbc)

/-- `forwardReach G X` inherits square commutativity from `G`. -/
theorem IsSquareCommutative.forwardReach {h : ℕ} {G : HypercubeGraph h} (X : Finset G.V)
    (hsq : G.IsSquareCommutative) : (G.forwardReach X).IsSquareCommutative := by
  refine ⟨?_, ?_⟩
  · rintro I I' I'' h1 h2 v v' hv hv' hvv' n v'' hinj hv'' hv'v''
    obtain ⟨w, hw_inj, hw_mem, hw_adj⟩ :=
      hsq.1 h1 h2 (mem_piece_forwardReach_iff.mp hv) (mem_piece_forwardReach_iff.mp hv') hvv'
        n (fun k ↦ (v'' k).1) (fun a b hab ↦ hinj (Subtype.ext hab))
        (fun k ↦ mem_piece_forwardReach_iff.mp (hv'' k)) (fun k ↦ hv'v'' k)
    have hw_reach : ∀ k, w k ∈ G.forwardReachVerts X := by
      intro k
      obtain ⟨x, hx, hxv⟩ := mem_forwardReachVerts_iff.mp v.2
      exact mem_forwardReachVerts_iff.mpr
        ⟨x, hx, G.reachable_trans hxv (G.reachable_single (hw_adj k).1)⟩
    refine ⟨fun k ↦ ⟨w k, hw_reach k⟩, fun a b hab ↦ hw_inj (congrArg Subtype.val hab),
      fun k ↦ mem_piece_forwardReach_iff.mpr (hw_mem k), hw_adj⟩
  · rintro I I' I'' h1 h2 n v hinj v' v'' hv' hv'' hv hvv' hv'v''
    obtain ⟨w, hw_inj, hw_mem, hw_adj⟩ :=
      hsq.2 h1 h2 n (fun k ↦ (v k).1) (fun a b hab ↦ hinj (Subtype.ext hab))
        (mem_piece_forwardReach_iff.mp hv') (mem_piece_forwardReach_iff.mp hv'')
        (fun k ↦ mem_piece_forwardReach_iff.mp (hv k)) (fun k ↦ hvv' k) hv'v''
    have hw_reach : ∀ k, w k ∈ G.forwardReachVerts X := by
      intro k
      obtain ⟨x, hx, hxv⟩ := mem_forwardReachVerts_iff.mp (v k).2
      exact mem_forwardReachVerts_iff.mpr
        ⟨x, hx, G.reachable_trans hxv (G.reachable_single (hw_adj k).1)⟩
    refine ⟨fun k ↦ ⟨w k, hw_reach k⟩, fun a b hab ↦ hw_inj (congrArg Subtype.val hab),
      fun k ↦ mem_piece_forwardReach_iff.mpr (hw_mem k), hw_adj⟩

/-- General channel of a `Q_h`-hypercube graph `G` between arbitrary vertex subsets `X, Y`, viewed
as a `Q_h`-hypercube graph induced on `channelVerts G X Y` (Definition 5.3, Lemma 5.8,
`main.tex:461–463, 512–514`). -/
noncomputable def channel {h : ℕ} (G : HypercubeGraph h) (X Y : Finset G.V) :
    HypercubeGraph h where
  toDirectedGraph := G.toDirectedGraph.channel X Y
  idx v := G.idx v.1
  adj_idx h := G.adj_idx h

/-- Definitional unfolding of `HypercubeGraph.channel`. -/
theorem channel_def {h : ℕ} (G : HypercubeGraph h) (X Y : Finset G.V) :
    G.channel X Y =
      { toDirectedGraph := G.toDirectedGraph.channel X Y
        idx := fun v ↦ G.idx v.1
        adj_idx := fun h ↦ G.adj_idx h } :=
  rfl

/-- Index of a vertex in `G.channel X Y` is `G.idx v.1`. -/
@[simp]
theorem channel_idx {h : ℕ} (G : HypercubeGraph h) (X Y : Finset G.V)
    (v : (G.channel X Y).V) : (G.channel X Y).idx v = G.idx v.1 :=
  rfl

/-- Piece membership in `G.channel X Y` coincides with piece membership in `G`. -/
theorem mem_piece_channel_iff {h : ℕ} {G : HypercubeGraph h} {X Y : Finset G.V}
    {I : Finset (Fin h)} {v : (G.channel X Y).V} :
    v ∈ (G.channel X Y).piece I ↔ v.1 ∈ G.piece I := by
  rw [mem_piece_iff, mem_piece_iff]
  rfl

/-- Reachability in `G.channel X Y` coincides with reachability in `G`. -/
@[simp]
theorem reachable_channel_iff {h : ℕ} {G : HypercubeGraph h} {X Y : Finset G.V}
    {u v : (G.channel X Y).V} :
    (G.channel X Y).Reachable u v ↔ G.Reachable u.1 v.1 :=
  DirectedGraph.reachable_channel_iff

/-- **Lemma 5.8** (general part, `main.tex:512–514`): any channel `G.channel X Y` of a
square commutative `Q_h`-hypercube graph `G` is square commutative as a `Q_h`-hypercube graph. -/
theorem IsSquareCommutative.channel {h : ℕ} {G : HypercubeGraph h}
    (hsq : G.IsSquareCommutative) (X Y : Finset G.V) :
    (G.channel X Y).IsSquareCommutative := by
  refine ⟨?_, ?_⟩
  · rintro I I' I'' h1 h2 v v' hv hv' hvv' n v'' hinj hv'' hv'v''
    obtain ⟨w, hw_inj, hw_mem, hw_adj⟩ :=
      hsq.1 h1 h2 (mem_piece_channel_iff.mp hv) (mem_piece_channel_iff.mp hv') hvv'
        n (fun k ↦ (v'' k).1) (fun a b hab ↦ hinj (Subtype.ext hab))
        (fun k ↦ mem_piece_channel_iff.mp (hv'' k)) (fun k ↦ hv'v'' k)
    have hw_in : ∀ k, w k ∈ G.toDirectedGraph.channelVerts X Y := by
      intro k
      obtain ⟨⟨x, hx, hxv⟩, _⟩ := DirectedGraph.mem_channelVerts_iff.mp v.2
      obtain ⟨_, ⟨y, hy, hvy⟩⟩ := DirectedGraph.mem_channelVerts_iff.mp (v'' k).2
      exact DirectedGraph.mem_channelVerts_iff.mpr
        ⟨⟨x, hx, G.reachable_trans hxv (G.reachable_single (hw_adj k).1)⟩,
          ⟨y, hy, G.reachable_trans (G.reachable_single (hw_adj k).2) hvy⟩⟩
    refine ⟨fun k ↦ ⟨w k, hw_in k⟩, fun a b hab ↦ hw_inj (congrArg Subtype.val hab),
      fun k ↦ mem_piece_channel_iff.mpr (hw_mem k), hw_adj⟩
  · rintro I I' I'' h1 h2 n v hinj v' v'' hv' hv'' hv hvv' hv'v''
    obtain ⟨w, hw_inj, hw_mem, hw_adj⟩ :=
      hsq.2 h1 h2 n (fun k ↦ (v k).1) (fun a b hab ↦ hinj (Subtype.ext hab))
        (mem_piece_channel_iff.mp hv') (mem_piece_channel_iff.mp hv'')
        (fun k ↦ mem_piece_channel_iff.mp (hv k)) (fun k ↦ hvv' k) hv'v''
    have hw_in : ∀ k, w k ∈ G.toDirectedGraph.channelVerts X Y := by
      intro k
      obtain ⟨⟨x, hx, hxv⟩, _⟩ := DirectedGraph.mem_channelVerts_iff.mp (v k).2
      obtain ⟨_, ⟨y, hy, hvy⟩⟩ := DirectedGraph.mem_channelVerts_iff.mp v''.2
      exact DirectedGraph.mem_channelVerts_iff.mpr
        ⟨⟨x, hx, G.reachable_trans hxv (G.reachable_single (hw_adj k).1)⟩,
          ⟨y, hy, G.reachable_trans (G.reachable_single (hw_adj k).2) hvy⟩⟩
    refine ⟨fun k ↦ ⟨w k, hw_in k⟩, fun a b hab ↦ hw_inj (congrArg Subtype.val hab),
      fun k ↦ mem_piece_channel_iff.mpr (hw_mem k), hw_adj⟩

/-- The canonical index equivalence between `I' \ I` and `Fin (I' \ I).card` used to view a
channel `channel(X, Y)` between `X ⊆ U_I` and `Y ⊆ U_{I'}` as a `Q_j`-hypercube graph. -/
noncomputable def channelDiffEquiv {h : ℕ} (I I' : Finset (Fin h)) :
    {k : Fin h // k ∈ I' \ I} ≃ Fin (I' \ I).card := by
  classical exact Fintype.equivFinOfCardEq (Fintype.card_coe (I' \ I))

/-- Every vertex in `channel(X, Y)` (with `X ⊆ U_I`, `Y ⊆ U_{I'}`) has index `I ⊆ idx v ⊆ I'`. -/
theorem channelVerts_idx_between {h : ℕ} {G : HypercubeGraph h}
    {I I' : Finset (Fin h)} {X Y : Finset G.V}
    (hX : X ⊆ G.piece I) (hY : Y ⊆ G.piece I')
    {v : G.V} (hv : v ∈ G.toDirectedGraph.channelVerts X Y) :
    I ⊆ G.idx v ∧ G.idx v ⊆ I' := by
  obtain ⟨⟨x, hx, hxv⟩, ⟨y, hy, hvy⟩⟩ := DirectedGraph.mem_channelVerts_iff.mp hv
  have hx_idx : G.idx x = I := mem_piece_iff.mp (hX hx)
  have hy_idx : G.idx y = I' := mem_piece_iff.mp (hY hy)
  exact ⟨hx_idx ▸ idx_subset_of_reachable hxv, hy_idx ▸ idx_subset_of_reachable hvy⟩

/-- **Example 5.4** (`main.tex:464–476`): for `I ⊆ I'` in `Q_h`, `X ⊆ U_I`, and `Y ⊆ U_{I'}`,
the channel `channel(X, Y)` is a hypercube graph indexed by `Q_j` where `j = |I' \ I|`. -/
noncomputable def channelHypercube {h : ℕ} (G : HypercubeGraph h)
    {I I' : Finset (Fin h)} (X Y : Finset G.V)
    (hX : X ⊆ G.piece I) (hY : Y ⊆ G.piece I') :
    HypercubeGraph (I' \ I).card where
  toDirectedGraph := G.toDirectedGraph.channel X Y
  idx v := by
    classical
    exact Finset.univ.filter fun m : Fin (I' \ I).card ↦
      ((channelDiffEquiv I I').symm m).1 ∈ G.idx v.1
  adj_idx {u v} huv := by
    classical
    obtain ⟨i, hi_not, hi_ins⟩ := G.adj_idx huv
    have hu_btwn := channelVerts_idx_between hX hY u.2
    have hv_btwn := channelVerts_idx_between hX hY v.2
    have hi_notI : i ∉ I := fun hmem ↦ hi_not (hu_btwn.1 hmem)
    have hi_inI' : i ∈ I' := hv_btwn.2 (by rw [hi_ins]; exact Finset.mem_insert_self _ _)
    let e := channelDiffEquiv I I'
    let m : Fin (I' \ I).card := e ⟨i, Finset.mem_sdiff.mpr ⟨hi_inI', hi_notI⟩⟩
    have hm_val : (e.symm m).1 = i := congrArg Subtype.val (e.symm_apply_apply _)
    refine ⟨m, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hm_val]
    · ext k
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hi_ins]
      constructor
      · rintro (rfl | hk)
        · left
          exact e.symm.injective (Subtype.ext hm_val.symm)
        · right; exact hk
      · rintro (rfl | hk)
        · left; exact hm_val
        · right; exact hk

/-- **Lemma 5.8** (reindexed `Q_j`-channel part, `main.tex:514–519`): for `X ⊆ U_I` and
`Y ⊆ U_{I'}`, the reindexed channel `G.channelHypercube X Y hX hY` is a square commutative
`Q_j`-hypercube graph (`j = |I' \ I|`). -/
theorem IsSquareCommutative.channelHypercube {h : ℕ} {G : HypercubeGraph h}
    (hsq : G.IsSquareCommutative) {I I' : Finset (Fin h)} (X Y : Finset G.V)
    (hX : X ⊆ G.piece I) (hY : Y ⊆ G.piece I') :
    (G.channelHypercube X Y hX hY).IsSquareCommutative := by
  classical
  let e := channelDiffEquiv I I'
  let lift : Finset (Fin (I' \ I).card) → Finset (Fin h) :=
    fun J ↦ I ∪ J.image fun m ↦ (e.symm m).1
  have h_mem_idx : ∀ (v : (G.channelHypercube X Y hX hY).V) (m : Fin (I' \ I).card),
      m ∈ (G.channelHypercube X Y hX hY).idx v ↔ (e.symm m).1 ∈ G.idx v.1 := by
    intro v m
    exact (Finset.mem_filter).trans (by simp [e])
  have h_idx_lift : ∀ v : (G.channelHypercube X Y hX hY).V,
      G.idx v.1 = lift ((G.channelHypercube X Y hX hY).idx v) := by
    intro v
    have hv_btwn := channelVerts_idx_between hX hY v.2
    ext a
    simp only [lift, Finset.mem_union, Finset.mem_image, h_mem_idx]
    constructor
    · intro ha
      by_cases haI : a ∈ I
      · exact Or.inl haI
      · right
        have ha_diff : a ∈ I' \ I := Finset.mem_sdiff.mpr ⟨hv_btwn.2 ha, haI⟩
        refine ⟨e ⟨a, ha_diff⟩, ?_, by simp⟩
        simpa using ha
    · rintro (haI | ⟨m, hm, rfl⟩)
      · exact hv_btwn.1 haI
      · exact hm
  have h_lift_edge : ∀ {J J' : Finset (Fin (I' \ I).card)},
      CubeEdge J J' → CubeEdge (lift J) (lift J') := by
    rintro J J' ⟨m, hm_not, rfl⟩
    let a : Fin h := (e.symm m).1
    have ha_diff : a ∈ I' \ I := (e.symm m).2
    have ha_notI : a ∉ I := (Finset.mem_sdiff.mp ha_diff).2
    refine ⟨a, ?_, ?_⟩
    · simp only [lift, Finset.mem_union, Finset.mem_image, ha_notI, false_or, not_exists, not_and]
      intro m' hm' hval
      have hm_eq : m' = m := e.symm.injective (Subtype.ext hval)
      exact hm_not (hm_eq ▸ hm')
    · simp only [lift, Finset.image_insert]
      ext x; simp [Finset.mem_union, Finset.mem_insert]; tauto
  have h_unlift_comp : ∀ {J J' J'' : Finset (Fin (I' \ I).card)},
      CubeEdge J J' → CubeEdge J' J'' →
      lift (cubeComplement J J' J'') = cubeComplement (lift J) (lift J') (lift J'') := by
    rintro J J' J'' ⟨m₁, hm₁_not, rfl⟩ ⟨m₂, hm₂_not, rfl⟩
    have hc1 : cubeComplement J (insert m₁ J) (insert m₂ (insert m₁ J)) = insert m₂ J :=
      cubeComplement_insert J hm₂_not
    have ha₂_not : (e.symm m₂).1 ∉ lift (insert m₁ J) := by
      simp only [lift, Finset.mem_union, Finset.mem_image,
        (Finset.mem_sdiff.mp (e.symm m₂).2).2, false_or, not_exists, not_and]
      intro m' hm' hval
      have : m' = m₂ := e.symm.injective (Subtype.ext hval)
      exact hm₂_not (this ▸ hm')
    have hc2 : cubeComplement (lift J) (lift (insert m₁ J)) (lift (insert m₂ (insert m₁ J))) =
        insert (e.symm m₂).1 (lift J) := by
      have hl₁ : lift (insert m₁ J) = insert (e.symm m₁).1 (lift J) := by
        simp only [lift, Finset.image_insert]
        ext x; simp [Finset.mem_union, Finset.mem_insert]
      have hl₂ : lift (insert m₂ (insert m₁ J)) = insert (e.symm m₂).1 (lift (insert m₁ J)) := by
        simp only [lift, Finset.image_insert]
        ext x; simp [Finset.mem_union, Finset.mem_insert]
      rw [hl₂, hl₁]
      exact cubeComplement_insert (lift J) (by rwa [← hl₁])
    rw [hc1, hc2]
    simp only [lift, Finset.image_insert]
    ext x; simp [Finset.mem_union, Finset.mem_insert]
  have h_idx_from_lift : ∀ (v : G.V) (hv : v ∈ G.toDirectedGraph.channelVerts X Y)
      (K : Finset (Fin (I' \ I).card)), G.idx v = lift K →
      (G.channelHypercube X Y hX hY).idx ⟨v, hv⟩ = K := by
    intro v hv K hK
    let v' : (G.channelHypercube X Y hX hY).V := ⟨v, hv⟩
    change (G.channelHypercube X Y hX hY).idx v' = K
    ext m
    rw [h_mem_idx v' m]
    simp only [v', hK, lift, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hI | ⟨m', hm', hval⟩)
      · exact absurd hI (Finset.mem_sdiff.mp (e.symm m).2).2
      · have : m' = m := e.symm.injective (Subtype.ext hval)
        exact this ▸ hm'
    · intro hm
      exact Or.inr ⟨m, hm, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro J J' J'' h1 h2 v v' hv hv' hvv' n v'' hinj hv'' hv'v''
    have h1' := h_lift_edge h1
    have h2' := h_lift_edge h2
    have hv_G : v.1 ∈ G.piece (lift J) := mem_piece_iff.mpr (by
      rw [h_idx_lift v, mem_piece_iff.mp hv])
    have hv'_G : v'.1 ∈ G.piece (lift J') := mem_piece_iff.mpr (by
      rw [h_idx_lift v', mem_piece_iff.mp hv'])
    have hv''_G : ∀ k, (v'' k).1 ∈ G.piece (lift J'') := fun k ↦ mem_piece_iff.mpr (by
      rw [h_idx_lift (v'' k), mem_piece_iff.mp (hv'' k)])
    obtain ⟨w, hw_inj, hw_mem, hw_adj⟩ :=
      hsq.1 h1' h2' hv_G hv'_G hvv' n (fun k ↦ (v'' k).1)
        (fun a b hab ↦ hinj (Subtype.ext hab)) hv''_G (fun k ↦ hv'v'' k)
    have hw_in : ∀ k, w k ∈ G.toDirectedGraph.channelVerts X Y := by
      intro k
      obtain ⟨⟨x, hx, hxv⟩, _⟩ := DirectedGraph.mem_channelVerts_iff.mp v.2
      obtain ⟨_, ⟨y, hy, hvy⟩⟩ := DirectedGraph.mem_channelVerts_iff.mp (v'' k).2
      exact DirectedGraph.mem_channelVerts_iff.mpr
        ⟨⟨x, hx, G.reachable_trans hxv (G.reachable_single (hw_adj k).1)⟩,
          ⟨y, hy, G.reachable_trans (G.reachable_single (hw_adj k).2) hvy⟩⟩
    refine ⟨fun k ↦ ⟨w k, hw_in k⟩, fun a b hab ↦ hw_inj (congrArg Subtype.val hab), ?_, hw_adj⟩
    intro k
    exact mem_piece_iff.mpr (h_idx_from_lift (w k) (hw_in k) _
      ((mem_piece_iff.mp (hw_mem k)).trans (h_unlift_comp h1 h2).symm))
  · rintro J J' J'' h1 h2 n v hinj v' v'' hv' hv'' hv hvv' hv'v''
    have h1' := h_lift_edge h1
    have h2' := h_lift_edge h2
    have hv'_G : v'.1 ∈ G.piece (lift J') := mem_piece_iff.mpr (by
      rw [h_idx_lift v', mem_piece_iff.mp hv'])
    have hv''_G : v''.1 ∈ G.piece (lift J'') := mem_piece_iff.mpr (by
      rw [h_idx_lift v'', mem_piece_iff.mp hv''])
    have hv_G : ∀ k, (v k).1 ∈ G.piece (lift J) := fun k ↦ mem_piece_iff.mpr (by
      rw [h_idx_lift (v k), mem_piece_iff.mp (hv k)])
    obtain ⟨w, hw_inj, hw_mem, hw_adj⟩ :=
      hsq.2 h1' h2' n (fun k ↦ (v k).1) (fun a b hab ↦ hinj (Subtype.ext hab))
        hv'_G hv''_G hv_G (fun k ↦ hvv' k) hv'v''
    have hw_in : ∀ k, w k ∈ G.toDirectedGraph.channelVerts X Y := by
      intro k
      obtain ⟨⟨x, hx, hxv⟩, _⟩ := DirectedGraph.mem_channelVerts_iff.mp (v k).2
      obtain ⟨_, ⟨y, hy, hvy⟩⟩ := DirectedGraph.mem_channelVerts_iff.mp v''.2
      exact DirectedGraph.mem_channelVerts_iff.mpr
        ⟨⟨x, hx, G.reachable_trans hxv (G.reachable_single (hw_adj k).1)⟩,
          ⟨y, hy, G.reachable_trans (G.reachable_single (hw_adj k).2) hvy⟩⟩
    refine ⟨fun k ↦ ⟨w k, hw_in k⟩, fun a b hab ↦ hw_inj (congrArg Subtype.val hab), ?_, hw_adj⟩
    intro k
    exact mem_piece_iff.mpr (h_idx_from_lift (w k) (hw_in k) _
      ((mem_piece_iff.mp (hw_mem k)).trans (h_unlift_comp h1 h2).symm))

end HypercubeGraph

end Papers.arxiv_1309_2191
