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

public import Papers.arxiv_1309_2191.StrongerPlunnecke
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricted Sumset Bound (Corollary 5.18 and Lemma 3.2)

This module formalizes Section 5.5 (Corollary 5.18) and Section 3 (Lemma 3.2) of
`main.tex` (`arXiv:1309.2191v3`):

* `restrictedAdditionGraph`: direct complement subgraph of `additionGraph A B` with pieces
  `U_I = (A + ∑_{i ∈ I} B_i) \ (E + ∑_{i ∈ I} B_i)`, shown to be square commutative.
* Corollary 5.18 / Lemma 3.2: for finite sets `A, E, B_1, ..., B_h` in a commutative group, any
  nonempty `X ⊆ A \ E` minimizing `∑_{i=1}^h |(Z + B_i) \ (E + B_i)| / |Z|` over nonempty
  `Z ⊆ A \ E` satisfies `|(X + B_1 + ... + B_h) \ (E + B_1 + ... + B_h)| ≤ μ^h * |X|`, where
  `μ = (1 / h) * ∑_{i=1}^h |(X + B_i) \ (E + B_i)| / |X|` (generalizing the source statement,
  which assumes `E ⊆ A`).

## Main declarations

* `Papers.«arxiv-1309.2191».HypercubeGraph.restrictedAdditionGraph`: direct complement subgraph
  of `additionGraph A B` with pieces `U_I = (A + ∑_{i ∈ I} B_i) \ (E + ∑_{i ∈ I} B_i)`.
* `Papers.«arxiv-1309.2191».HypercubeGraph.isSquareCommutative_restrictedAdditionGraph`:
  square commutativity of `restrictedAdditionGraph A E B`.
* `Papers.«arxiv-1309.2191».card_sum_sdiff_le_of_minimizes_removed_sumset`:
  Corollary 5.18 / Lemma 3.2.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 3 (Lemma 3.2,
  `main.tex:238–253`) and Section 5.5 (Corollary 5.18, `main.tex:821–863`).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1309_2191

/-! ### Corollary 5.18 and Lemma 3.2 (`main.tex:238–253, 821–863`) -/

section RestrictedSumset

/-- Direct complement hypercube subgraph `U_I = (A + ∑_{i ∈ I} B_i) \ (E + ∑_{i ∈ I} B_i)`
of `additionGraph A B`, retaining every vertex outside `E + ∑_{i ∈ I} B_i` regardless of
whether paths reach layer `h`. -/
noncomputable def HypercubeGraph.restrictedAdditionGraph {M : Type*} [AddCommGroup M]
    [DecidableEq M] {h : ℕ} (A E : Finset M) (B : Fin h → Finset M) :
    HypercubeGraph h where
  V := (I : Finset (Fin h)) × ↥((A + I.sum B) \ (E + I.sum B))
  digraph := ⟨fun u v ↦ ∃ (i : Fin h) (_ : i ∉ u.1) (_ : v.1 = insert i u.1)
    (b : M) (_ : b ∈ B i), v.2.1 = u.2.1 + b⟩
  idx u := u.1
  adj_idx {_ _} huv := by
    obtain ⟨i, hi_not, hvi, _⟩ := huv
    exact ⟨i, hi_not, hvi⟩

/-- `restrictedAdditionGraph A E B` is square commutative whenever `E ⊆ A` (in fact for any `A, E`,
since complementary intermediate vertices `u + b₂` lying in `E + I'_c.sum B` cannot reach
`u + b₁ + b₂ ∉ E + I''.sum B`). -/
theorem HypercubeGraph.isSquareCommutative_restrictedAdditionGraph {M : Type*} [AddCommGroup M]
    [DecidableEq M] {h : ℕ} (A E : Finset M) (B : Fin h → Finset M) :
    (HypercubeGraph.restrictedAdditionGraph A E B).IsSquareCommutative := by
  classical
  let G := HypercubeGraph.restrictedAdditionGraph A E B
  have h_ext : ∀ {u₁ u₂ : G.V}, u₁.1 = u₂.1 → u₁.2.1 = u₂.2.1 → u₁ = u₂ := by
    rintro ⟨I₁, ⟨x₁, hx₁⟩⟩ ⟨I₂, ⟨x₂, hx₂⟩⟩ rfl rfl; rfl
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
      have hmem : j₁ ∈ insert i₁ I := by
        rw [← hv'_idx, hj₁_ins, hv_idx]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem with rfl | hbad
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
    have hw_mem : ∀ k : Fin n,
        v.2.1 + b₂ k ∈ (A + (insert i₂ I).sum B) \ (E + (insert i₂ I).sum B) := by
      intro k
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [Finset.sum_insert hi₂_notI, add_comm (B i₂), ← add_assoc]
        have hv_sum : v.2.1 ∈ A + I.sum B := (Finset.mem_sdiff.mp (by rw [← hv_idx]; exact v.2.2)).1
        exact Finset.add_mem_add hv_sum (hb₂_mem k)
      · intro hbad
        have hi₁_not2 : j₁ ∉ insert i₂ I := by simp [hne.symm, hi₁_not]
        have hvk_val : (v'' k).2.1 = (v.2.1 + b₂ k) + b₁ := by
          rw [hb₂_eq k, hvb₁, add_right_comm]
        have hvk_in_E : (v'' k).2.1 ∈ E + (insert i₂ (insert j₁ I)).sum B := by
          rw [Finset.insert_comm, Finset.sum_insert hi₁_not2, add_comm (B j₁), ← add_assoc,
            hvk_val]
          exact Finset.add_mem_add hbad hb₁
        have hvk_idx : (v'' k).1 = insert i₂ (insert j₁ I) := mem_piece_iff.mp (hv'' k)
        exact (Finset.mem_sdiff.mp (by rw [← hvk_idx]; exact (v'' k).2.2)).2 hvk_in_E
    let w : Fin n → G.V := fun k ↦ ⟨insert i₂ I, ⟨v.2.1 + b₂ k, hw_mem k⟩⟩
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
    have hw_mem : ∀ k : Fin n,
        (v k).2.1 + b₂ ∈ (A + (insert j₂ I).sum B) \ (E + (insert j₂ I).sum B) := by
      intro k
      have hvk_idx : (v k).1 = I := mem_piece_iff.mp (hv k)
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [Finset.sum_insert hi₂_notI, add_comm (B j₂), ← add_assoc]
        have hv_sum : (v k).2.1 ∈ A + I.sum B :=
          (Finset.mem_sdiff.mp (by rw [← hvk_idx]; exact (v k).2.2)).1
        exact Finset.add_mem_add hv_sum hb₂
      · intro hbad
        have hi₁_not2 : i₁ ∉ insert j₂ I := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hbad'
          · exact hne rfl
          · exact hi₁_not hbad'
        have hv''_val : v''.2.1 = ((v k).2.1 + b₂) + b₁ k := by
          rw [hv''_eq, hb₁_eq k, add_right_comm]
        have hv''_in_E : v''.2.1 ∈ E + (insert j₂ (insert i₁ I)).sum B := by
          rw [Finset.insert_comm, Finset.sum_insert hi₁_not2, add_comm (B i₁), ← add_assoc,
            hv''_val]
          exact Finset.add_mem_add hbad (hb₁_mem k)
        exact (Finset.mem_sdiff.mp (by rw [← hv''_idx]; exact v''.2.2)).2 hv''_in_E
    let w : Fin n → G.V := fun k ↦ ⟨insert j₂ I, ⟨(v k).2.1 + b₂, hw_mem k⟩⟩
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

/-- Reachability characterization in `restrictedAdditionGraph A E B`: a vertex `v` is reachable
from `u` iff `u.1 ⊆ v.1` and `v.val - u.val ∈ ∑_{i ∈ v.1 \ u.1} B_i`. -/
private theorem reachable_restrictedAdditionGraph_iff {M : Type*} [AddCommGroup M] [DecidableEq M]
    {h : ℕ} {A E : Finset M} {B : Fin h → Finset M}
    {u v : (HypercubeGraph.restrictedAdditionGraph A E B).V} :
    (HypercubeGraph.restrictedAdditionGraph A E B).Reachable u v ↔
      u.1 ⊆ v.1 ∧ v.2.1 - u.2.1 ∈ (v.1 \ u.1).sum B := by
  classical
  let G := HypercubeGraph.restrictedAdditionGraph A E B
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
    have hcard : ∀ (n : ℕ) (w : G.V),
        u.1 ⊆ w.1 → (w.1 \ u.1).card = n → w.2.1 - u.2.1 ∈ (w.1 \ u.1).sum B →
        G.Reachable u w := by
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
        have huJ : u.1 ⊆ J := fun a ha ↦ Finset.mem_erase.mpr
          ⟨fun heq ↦ hi_u (heq ▸ ha), hwu ha⟩
        have hJ_split : J = u.1 ∪ (J \ u.1) := (Finset.union_sdiff_of_subset huJ).symm
        have hJ_sum : J.sum B = u.1.sum B + (J \ u.1).sum B := by
          conv_lhs => rw [hJ_split]
          exact Finset.sum_union disjoint_sdiff_self_right
        have h_mid_mem : w.2.1 - b ∈ (A + J.sum B) \ (E + J.sum B) := by
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · have hwb : w.2.1 - b = u.2.1 + r := by
              rw [eq_sub_iff_add_eq] at hsum_eq
              rw [← hsum_eq]; abel
            rw [hwb, hJ_sum, ← add_assoc]
            exact Finset.add_mem_add (Finset.mem_sdiff.mp u.2.2).1 hr_sum
          · intro hbad
            have hw_sum_B : w.1.sum B = B i + J.sum B := by
              rw [← hJ_ins]; exact Finset.sum_insert hi_not_J
            have hw_in_E : w.2.1 ∈ E + (B i + J.sum B) := by
              have hw_eq : w.2.1 = (w.2.1 - b) + b := (sub_add_cancel w.2.1 b).symm
              rw [add_comm (B i), ← add_assoc, hw_eq]
              exact Finset.add_mem_add hbad hbB
            have hw_not : w.2.1 ∉ E + w.1.sum B := (Finset.mem_sdiff.mp w.2.2).2
            rcases w with ⟨w1, ⟨w2, hw2⟩⟩
            dsimp only at hw_in_E hw_sum_B hw_not
            have hw2_not : w2 ∉ E + (B i + J.sum B) := by
              simpa only [hw_sum_B] using (Finset.mem_sdiff.mp hw2).2
            exact hw2_not hw_in_E
        let v_mid : G.V := ⟨J, ⟨w.2.1 - b, h_mid_mem⟩⟩
        have h_step : G.adj v_mid w := ⟨i, hi_not_J, hJ_ins.symm, b, hbB, by simp [v_mid]⟩
        have huv_sub : u.1 ⊆ v_mid.1 := huJ
        have hcard_J : (v_mid.1 \ u.1).card = n := by
          have h1 := Finset.card_insert_of_notMem hi_not_Jsdiff
          rw [← hsdiff_eq, hcard_succ] at h1
          exact Nat.succ.inj h1.symm
        have hdiff_J : v_mid.2.1 - u.2.1 ∈ (v_mid.1 \ u.1).sum B := by
          have : v_mid.2.1 - u.2.1 = r := by
            dsimp [v_mid]
            rw [eq_sub_iff_add_eq] at hsum_eq
            rw [← hsum_eq]; abel
          rw [this]; exact hr_sum
        exact DirectedGraph.reachable_trans (ih v_mid huv_sub hcard_J hdiff_J)
          (DirectedGraph.reachable_single h_step)
    exact hcard (v.1 \ u.1).card v hsub rfl hmem

/-- **Corollary 5.18** and **Lemma 3.2** (`main.tex:238–253, 821–863`, slightly generalized by
omitting the unused inclusion `E ⊆ A`): for `1 ≤ h`, finite subsets `A, E, B_1, ..., B_h` of a
commutative group `M`, and a nonempty subset `X ⊆ A \ E` minimizing
`∑_{i : Fin h} |(Z + B_i) \ (E + B_i)| / |Z|` over all nonempty `Z ⊆ A \ E`,
`|(X + ∑ i, B_i) \ (E + ∑ i, B_i)| ≤ μ^h * |X|`
where `μ = (1 / h) * ∑ i, |(X + B_i) \ (E + B_i)| / |X|`. -/
theorem card_sum_sdiff_le_of_minimizes_removed_sumset {M : Type*} [AddCommGroup M]
    [DecidableEq M] {h : ℕ} (hh : 1 ≤ h) (A E : Finset M) (B : Fin h → Finset M)
    {X : Finset M} (hX_ne : X.Nonempty) (hX_sub : X ⊆ A \ E)
    (hX_min : ∀ Z ⊆ A \ E, Z.Nonempty →
      (∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ) / (X.card : ℝ)) ≤
        (∑ i : Fin h, (((Z + B i) \ (E + B i)).card : ℝ) / (Z.card : ℝ))) :
    (((X + Finset.univ.sum B) \ (E + Finset.univ.sum B)).card : ℝ) ≤
      (((1 / (h : ℝ)) *
        ∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ) / (X.card : ℝ))) ^ h *
        (X.card : ℝ) := by
  classical
  let G := HypercubeGraph.restrictedAdditionGraph A E B
  have hsq : G.IsSquareCommutative :=
    HypercubeGraph.isSquareCommutative_restrictedAdditionGraph A E B
  have h_ext : ∀ {u₁ u₂ : G.V}, u₁.1 = u₂.1 → u₁.2.1 = u₂.2.1 → u₁ = u₂ := by
    rintro ⟨I₁, ⟨x₁, hx₁⟩⟩ ⟨I₂, ⟨x₂, hx₂⟩⟩ rfl rfl; rfl
  let toV : ∀ z ∈ A \ E, G.V := fun z hz ↦
    ⟨∅, ⟨z, by simpa using hz⟩⟩
  have h_toV_inj : ∀ z₁ (hz₁ : z₁ ∈ A \ E) z₂ (hz₂ : z₂ ∈ A \ E),
      toV z₁ hz₁ = toV z₂ hz₂ → z₁ = z₂ := by
    intro z₁ _ z₂ _ heq
    exact congrArg (fun v : G.V ↦ v.2.1) heq
  let liftZ : ∀ {Z : Finset M}, Z ⊆ A \ E → Finset G.V := fun {Z} hZ ↦
    Z.attach.image fun z ↦ toV z.1 (hZ z.2)
  have h_lift_sub : ∀ {Z : Finset M} (hZ : Z ⊆ A \ E),
      liftZ hZ ⊆ G.toLayeredGraph.layerSet 0 := by
    intro Z hZ v hv
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
    exact HypercubeGraph.mem_layerSet_toLayeredGraph_zero.mpr rfl
  have h_lift_card : ∀ {Z : Finset M} (hZ : Z ⊆ A \ E), (liftZ hZ).card = Z.card := by
    intro Z hZ
    have hinj : Function.Injective (fun z : ↥Z ↦ toV z.1 (hZ z.2)) := by
      intro a b hab
      exact Subtype.ext (h_toV_inj a.1 (hZ a.2) b.1 (hZ b.2) hab)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have h_im_piece : ∀ {Z : Finset M} (hZ : Z ⊆ A \ E) (I : Finset (Fin h)),
      (G.im (liftZ hZ) (G.piece I)).card = ((Z + I.sum B) \ (E + I.sum B)).card := by
    intro Z hZ I
    let sL := G.im (liftZ hZ) (G.piece I)
    let sR := (Z + I.sum B) \ (E + I.sum B)
    let f : sL → sR := fun v ↦
      ⟨v.1.2.1, by
        obtain ⟨hv_piece, u, hu_lift, huv⟩ := DirectedGraph.mem_im_iff.mp v.2
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hu_lift
        have hv_idx : v.1.1 = I := HypercubeGraph.mem_piece_iff.mp hv_piece
        obtain ⟨_, hdiff⟩ := reachable_restrictedAdditionGraph_iff.mp huv
        have hsdiff : v.1.1 \ (toV z.1 (hZ z.2)).1 = I := by simp [toV, hv_idx]
        rw [hsdiff] at hdiff
        have hz_val : (toV z.1 (hZ z.2)).2.1 = z.1 := rfl
        rw [hz_val] at hdiff
        have hv_in_Z : v.1.2.1 ∈ Z + I.sum B := by
          have hv_eq : v.1.2.1 = z.1 + (v.1.2.1 - z.1) := (add_sub_cancel z.1 v.1.2.1).symm
          rw [hv_eq]
          exact Finset.add_mem_add z.2 hdiff
        have hv_not_E : v.1.2.1 ∉ E + I.sum B := by
          have hv2 : v.1.2.1 ∉ E + v.1.1.sum B := (Finset.mem_sdiff.mp v.1.2.2).2
          exact (congrArg (fun J : Finset (Fin h) ↦ v.1.2.1 ∉ E + J.sum B) hv_idx).mp hv2
        exact Finset.mem_sdiff.mpr ⟨hv_in_Z, hv_not_E⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have ha_idx : a.1.1 = I :=
          HypercubeGraph.mem_piece_iff.mp (DirectedGraph.mem_im_iff.mp a.2).1
        have hb_idx : b.1.1 = I :=
          HypercubeGraph.mem_piece_iff.mp (DirectedGraph.mem_im_iff.mp b.2).1
        have h_val : a.1.2.1 = b.1.2.1 := congrArg Subtype.val hab
        exact Subtype.ext (h_ext (ha_idx.trans hb_idx.symm) h_val)
      · rintro ⟨x, hx⟩
        have hv_ex : ∃ v ∈ sL, v.2.1 = x := by
          obtain ⟨hx_Zsum, hx_not_Esum⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨z, hzZ, s, hs_sum, hzs⟩ := Finset.mem_add.mp hx_Zsum
          have hz_AE : z ∈ A \ E := hZ hzZ
          have hx_A : x ∈ (A + I.sum B) \ (E + I.sum B) := by
            refine Finset.mem_sdiff.mpr ⟨?_, hx_not_Esum⟩
            rw [← hzs]
            exact Finset.add_mem_add (Finset.mem_sdiff.mp hz_AE).1 hs_sum
          let v : G.V := ⟨I, ⟨x, hx_A⟩⟩
          have hv_piece : v ∈ G.piece I := HypercubeGraph.mem_piece_iff.mpr rfl
          let u : G.V := toV z hz_AE
          have hu_lift : u ∈ liftZ hZ :=
            Finset.mem_image.mpr ⟨⟨z, hzZ⟩, Finset.mem_attach Z _, rfl⟩
          have huv : G.Reachable u v := by
            rw [reachable_restrictedAdditionGraph_iff]
            refine ⟨by simp [u, toV], ?_⟩
            have hsdiff : v.1 \ u.1 = I := by simp [u, toV, v]
            rw [hsdiff]
            have hdiff : v.2.1 - u.2.1 = s := by
              dsimp [v, u, toV]
              rw [← hzs, add_sub_cancel_left]
            rw [hdiff]
            exact hs_sum
          exact ⟨v, DirectedGraph.mem_im_iff.mpr ⟨hv_piece, u, hu_lift, huv⟩, rfl⟩
        obtain ⟨v, hv_im, hv_eq⟩ := hv_ex
        exact ⟨⟨v, hv_im⟩, Subtype.ext hv_eq⟩
    rw [← Fintype.card_coe sL, ← Fintype.card_coe sR]
    exact Fintype.card_of_bijective hf_bij
  -- Relate `im_G(Z_G, V_1)` and `∑ i, |(Z + B_i) \ (E + B_i)| / |Z|`.
  have h_im_layer1 : ∀ {Z : Finset M} (hZ : Z ⊆ A \ E),
      ((G.im (liftZ hZ) (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card : ℝ) /
        ((liftZ hZ).card : ℝ) =
        ∑ i : Fin h, (((Z + B i) \ (E + B i)).card : ℝ) / (Z.card : ℝ) := by
    intro Z hZ
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin h)) : Set (Fin h))
        (fun i ↦ G.im (liftZ hZ) (G.piece {i})) := by
      intro i₁ _ i₂ _ hne
      exact Disjoint.mono (DirectedGraph.im_subset _ _ _) (DirectedGraph.im_subset _ _ _)
        (G.disjoint_piece (by simpa [Finset.singleton_injective.ne_iff] using hne))
    have him1 : G.im (liftZ hZ) (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩) =
        (Finset.univ : Finset (Fin h)).biUnion fun i ↦ G.im (liftZ hZ) (G.piece {i}) := by
      rw [G.layerSet_toLayeredGraph_one_eq_biUnion hh]
      ext v
      simp only [DirectedGraph.mem_im_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, hv_p⟩, u, hu, huv⟩
        exact ⟨i, hv_p, u, hu, huv⟩
      · rintro ⟨i, hv_p, u, hu, huv⟩
        exact ⟨⟨i, hv_p⟩, u, hu, huv⟩
    rw [him1, Finset.card_biUnion hdisj, h_lift_card hZ]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := h_im_piece hZ {i}
    simp only [Finset.sum_singleton] at h1
    rw [h1]
  let XG := liftZ hX_sub
  have hXG_ne : XG.Nonempty := by
    rw [← Finset.card_pos, h_lift_card hX_sub]; exact hX_ne.card_pos
  have hXG_sub : XG ⊆ G.toLayeredGraph.layerSet 0 := h_lift_sub hX_sub
  have hXG_ach : G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ =
      ((G.im XG (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card : ℝ) /
        (XG.card : ℝ) := by
    refine (G.toLayeredGraph.magRatio_eq_iff_le
      (i := ⟨1, Nat.succ_le_succ hh⟩) hXG_ne hXG_sub).mpr fun ZG hZG_sub hZG_ne ↦ ?_
    let Z : Finset M := ZG.image fun v : G.V ↦ v.2.1
    have hZ_sub : Z ⊆ A \ E := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv0 : v.1 = ∅ := HypercubeGraph.mem_layerSet_toLayeredGraph_zero.mp (hZG_sub hv)
      simpa [hv0] using v.2.2
    have hZ_ne : Z.Nonempty := hZG_ne.image _
    have hZG_eq : ZG = liftZ hZ_sub := by
      ext v
      constructor
      · intro hv
        have hv0 : v.1 = ∅ := HypercubeGraph.mem_layerSet_toLayeredGraph_zero.mp (hZG_sub hv)
        refine Finset.mem_image.mpr
          ⟨⟨v.2.1, Finset.mem_image_of_mem _ hv⟩, Finset.mem_attach _ _, ?_⟩
        apply h_ext
        · exact hv0.symm
        · rfl
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨z, _, rfl⟩
        obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp z.2
        have hw0 : w.1 = ∅ := HypercubeGraph.mem_layerSet_toLayeredGraph_zero.mp (hZG_sub hw)
        have hweq : toV z.1 (hZ_sub z.2) = w := h_ext hw0.symm hwz.symm
        rwa [hweq]
    have h_lhs := h_im_layer1 hX_sub
    have h_rhs := h_im_layer1 hZ_sub
    have h_min_Z := hX_min Z hZ_sub hZ_ne
    rw [← h_lhs, ← h_rhs] at h_min_Z
    change ((G.toDirectedGraph.im XG (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card :
        ℝ) / (XG.card : ℝ) ≤
      ((G.toDirectedGraph.im ZG (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card :
        ℝ) / (ZG.card : ℝ)
    change ((G.toDirectedGraph.im (liftZ hX_sub)
        (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card : ℝ) /
        ((liftZ hX_sub).card : ℝ) ≤
      ((G.toDirectedGraph.im (liftZ hZ_sub)
        (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card : ℝ) /
        ((liftZ hZ_sub).card : ℝ) at h_min_Z
    exact (congrArg (fun S : Finset G.V ↦
      ((G.toDirectedGraph.im S (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card :
        ℝ) / (S.card : ℝ)) hZG_eq) ▸ h_min_Z
  have h_strong := HypercubeGraph.card_im_top_le_of_achieving_magRatio_one hh G hsq hXG_ne hXG_sub
    hXG_ach
  have h_top_im : (G.im XG (G.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩)).card =
      ((X + Finset.univ.sum B) \ (E + Finset.univ.sum B)).card := by
    rw [HypercubeGraph.layerSet_toLayeredGraph_top]
    exact h_im_piece hX_sub Finset.univ
  have hD1_val : G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ =
      ∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ) / (X.card : ℝ) := by
    rw [hXG_ach]
    exact h_im_layer1 hX_sub
  rw [h_top_im, h_lift_card hX_sub, hD1_val] at h_strong
  have hrhs_eq :
      (∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ) / (X.card : ℝ)) / (h : ℝ) =
      (1 / (h : ℝ)) * ∑ i : Fin h, (((X + B i) \ (E + B i)).card : ℝ) / (X.card : ℝ) := by
    ring
  rwa [hrhs_eq] at h_strong

end RestrictedSumset

end Papers.arxiv_1309_2191
