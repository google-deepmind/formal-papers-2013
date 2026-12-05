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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_1309_2191.PlunneckeSquare
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Tactic.Positivity

/-!
# Ruzsa's Sumset Theorem and the Balister–Bollobás Inequality (Theorems 2.1 and 2.2)

This module formalizes Section 2 (Theorem 2.1 and Theorem 2.2) of
`main.tex` (`arXiv:1309.2191v3`):

* Ruzsa's sumset theorem (Theorem 2.2) and its parameter-free helper `exists_subset_sum_card_le`,
  deduced from `HypercubeGraph.magRatio_top_le_prod_betaSingle` applied to the addition graph
  `HypercubeGraph.additionGraph A B`.
* The Balister–Bollobás inequality (Theorem 2.1), proved from `exists_subset_sum_card_le` via
  iterative peeling, a Bernoulli telescoping sum, and the `n`-fold Cartesian product trick in
  `Fin (n + 1) → M`.

## Main declarations

* `Papers.«arxiv-1309.2191».exists_subset_sum_card_le`: parameter-free Ruzsa sumset subset bound.
* `Papers.«arxiv-1309.2191».exists_subset_add_sum_card_le`: Theorem 2.2.
* `Papers.«arxiv-1309.2191».card_add_subset_sum_le`: Theorem 2.1.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 2:
  Theorem 2.1 (`main.tex:154–159`) and Theorem 2.2 (`main.tex:170–179`).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1309_2191

/-! ### Elementary cardinality, telescoping, and product-sumset helpers -/

private lemma card_add_le_mul {M : Type*} [AddCommGroup M] [DecidableEq M]
    (X Y : Finset M) : (X + Y).card ≤ X.card * Y.card := by
  rw [← Finset.card_product]
  have himg : X + Y = (X ×ˢ Y).image fun p : M × M ↦ p.1 + p.2 := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
  rw [himg]
  exact Finset.card_image_le

private lemma card_le_card_add_left {M : Type*} [AddCommGroup M] [DecidableEq M]
    {X Y : Finset M} (hX : X.Nonempty) : Y.card ≤ (X + Y).card := by
  obtain ⟨x, hx⟩ := hX
  have hsub : ({x} : Finset M) + Y ⊆ X + Y :=
    Finset.add_subset_add_right (Finset.singleton_subset_iff.mpr hx)
  simpa [Finset.card_singleton_add] using Finset.card_le_card hsub

private lemma card_sum_le_prod_card {M ι : Type*} [AddCommGroup M] [DecidableEq M]
    (s : Finset ι) (B : ι → Finset M) : (s.sum B).card ≤ ∏ i ∈ s, (B i).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (card_add_le_mul (B i) (s.sum B)).trans (Nat.mul_le_mul_left _ ih)

private lemma inv_pow_le_telescoping {h u : ℕ} (hh : 2 ≤ h) (hu : 2 ≤ u) :
    (1 : ℝ) / (u : ℝ) ^ h ≤
      (1 / ((h : ℝ) - 1)) *
        (1 / ((u - 1 : ℕ) : ℝ) ^ (h - 1) - 1 / (u : ℝ) ^ (h - 1)) := by
  have hu_pos : (0 : ℝ) < u := by positivity
  have hu1_pos : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u - 1)
  have hu_cast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  let t : ℝ := 1 / ((u - 1 : ℕ) : ℝ)
  have ht_ge : -2 ≤ t := by
    have ht0 : 0 ≤ t := by positivity
    linarith
  have hu1_sub_ne : (u : ℝ) - 1 ≠ 0 := by linarith
  have h1t : 1 + t = (u : ℝ) / ((u - 1 : ℕ) : ℝ) := by
    dsimp [t]
    rw [hu_cast]
    field_simp
    ring
  have hbern := one_add_mul_le_pow ht_ge (h - 1)
  rw [h1t, div_pow] at hbern
  have ht_ge_u : 1 / (u : ℝ) ≤ t := by
    dsimp [t]
    rw [one_div_le_one_div hu_pos hu1_pos, hu_cast]
    linarith
  have hm1_nonneg : (0 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by positivity
  have hbern' : 1 + ((h - 1 : ℕ) : ℝ) / (u : ℝ) ≤
      (u : ℝ) ^ (h - 1) / ((u - 1 : ℕ) : ℝ) ^ (h - 1) := by
    have hmul : ((h - 1 : ℕ) : ℝ) / (u : ℝ) ≤ ((h - 1 : ℕ) : ℝ) * t := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ht_ge_u hm1_nonneg
    linarith
  have hu_pow_pos : (0 : ℝ) < (u : ℝ) ^ (h - 1) := pow_pos hu_pos _
  have hdiv := div_le_div_of_nonneg_right hbern' hu_pow_pos.le
  have hpow_h : (u : ℝ) ^ (h - 1) * (u : ℝ) = (u : ℝ) ^ h := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have h_lhs : (1 + ((h - 1 : ℕ) : ℝ) / (u : ℝ)) / (u : ℝ) ^ (h - 1) =
      1 / (u : ℝ) ^ (h - 1) + ((h - 1 : ℕ) : ℝ) / (u : ℝ) ^ h := by
    rw [add_div, div_div, mul_comm (u : ℝ) ((u : ℝ) ^ (h - 1)), hpow_h]
  have h_rhs : ((u : ℝ) ^ (h - 1) / ((u - 1 : ℕ) : ℝ) ^ (h - 1)) / (u : ℝ) ^ (h - 1) =
      1 / ((u - 1 : ℕ) : ℝ) ^ (h - 1) := by
    field_simp
  rw [h_lhs, h_rhs] at hdiv
  have hm1_cast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  have hm1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  rw [hm1_cast] at hdiv
  have hdiff : ((h : ℝ) - 1) / (u : ℝ) ^ h ≤
      1 / ((u - 1 : ℕ) : ℝ) ^ (h - 1) - 1 / (u : ℝ) ^ (h - 1) := by linarith
  have hdiv2 := div_le_div_of_nonneg_right hdiff hm1_pos.le
  have h_lhs2 : (((h : ℝ) - 1) / (u : ℝ) ^ h) / ((h : ℝ) - 1) = (1 : ℝ) / (u : ℝ) ^ h := by
    field_simp
  calc (1 : ℝ) / (u : ℝ) ^ h
      ≤ (1 / ((u - 1 : ℕ) : ℝ) ^ (h - 1) - 1 / (u : ℝ) ^ (h - 1)) / ((h : ℝ) - 1) :=
        h_lhs2 ▸ hdiv2
    _ = (1 / ((h : ℝ) - 1)) *
          (1 / ((u - 1 : ℕ) : ℝ) ^ (h - 1) - 1 / (u : ℝ) ^ (h - 1)) := by ring

/-- Telescoping upper bound
`∑_{u = N+1}^M 1 / u^h ≤ (1 / (h - 1)) * (1 / N^{h - 1} - 1 / M^{h - 1})`. -/
theorem sum_Icc_inv_pow_le {h N M : ℕ} (hh : 2 ≤ h) (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ u ∈ Finset.Icc (N + 1) M, (1 : ℝ) / (u : ℝ) ^ h ≤
      (1 / ((h : ℝ) - 1)) * (1 / (N : ℝ) ^ (h - 1) - 1 / (M : ℝ) ^ (h - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = N + k := ⟨M - N, by omega⟩
  clear hNM
  induction k with
  | zero => simp
  | succ k ih =>
      have hsplit : Finset.Icc (N + 1) (N + (k + 1)) =
          insert (N + k + 1) (Finset.Icc (N + 1) (N + k)) := by
        ext u
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : N + k + 1 ∉ Finset.Icc (N + 1) (N + k) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnot]
      have hterm := inv_pow_le_telescoping hh (by omega : 2 ≤ N + k + 1)
      have hpred : N + k + 1 - 1 = N + k := by omega
      rw [hpred] at hterm
      have hsum_eq :
          (1 / ((h : ℝ) - 1)) * (1 / ((N + k : ℕ) : ℝ) ^ (h - 1) -
              1 / ((N + k + 1 : ℕ) : ℝ) ^ (h - 1)) +
            (1 / ((h : ℝ) - 1)) * (1 / (N : ℝ) ^ (h - 1) -
              1 / ((N + k : ℕ) : ℝ) ^ (h - 1)) =
          (1 / ((h : ℝ) - 1)) * (1 / (N : ℝ) ^ (h - 1) -
            1 / ((N + (k + 1) : ℕ) : ℝ) ^ (h - 1)) := by
        have hcast : ((N + (k + 1) : ℕ) : ℝ) = ((N + k + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        ring
      linarith [ih, hterm, hsum_eq]

private lemma piFinset_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommGroup M] [DecidableEq M] (S T : ι → Finset M) :
    Fintype.piFinset S + Fintype.piFinset T = Fintype.piFinset (fun i ↦ S i + T i) := by
  ext f
  rw [Finset.mem_add]
  constructor
  · rintro ⟨g, hg, k, hk, rfl⟩
    rw [Fintype.mem_piFinset] at hg hk ⊢
    intro i
    exact Finset.add_mem_add (hg i) (hk i)
  · intro hf
    rw [Fintype.mem_piFinset] at hf
    have hex : ∀ i : ι, ∃ x ∈ S i, ∃ y ∈ T i, x + y = f i := fun i ↦ Finset.mem_add.mp (hf i)
    choose x hx y hy hxy using hex
    refine ⟨x, Fintype.mem_piFinset.mpr hx, y, Fintype.mem_piFinset.mpr hy, ?_⟩
    ext i
    exact hxy i

private lemma sum_piFinset_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type*} [AddCommGroup M] [DecidableEq M] {κ : Type*}
    (s : Finset κ) (B : κ → Finset M) :
    s.sum (fun k ↦ Fintype.piFinset (fun _ : ι ↦ B k)) =
      Fintype.piFinset (fun _ : ι ↦ s.sum B) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext f
    simp [Fintype.mem_piFinset, funext_iff]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ih, piFinset_add]

/-! ### Theorem 2.2 (`main.tex:170–179`) -/

/-- Parameter-free form of Ruzsa's sumset theorem: for `1 ≤ h` and a nonempty finite set `A`,
there exists a nonempty subset `X ⊆ A` with
`|X + ∑ i, B i| ≤ (∏ i, |A + B i| / |A|) * |X|`. -/
theorem exists_subset_sum_card_le {h : ℕ} (hh : 1 ≤ h) {M : Type*} [AddCommGroup M]
    [DecidableEq M] {A : Finset M} (hA_ne : A.Nonempty) (B : Fin h → Finset M) :
    ∃ X ⊆ A, X.Nonempty ∧
      ((X + Finset.univ.sum B).card : ℝ) ≤
        (∏ i : Fin h, ((A + B i).card : ℝ) / (A.card : ℝ)) * (X.card : ℝ) := by
  classical
  let G := HypercubeGraph.additionGraph A B
  have hsq : G.IsSquareCommutative := HypercubeGraph.isSquareCommutative_additionGraph A B
  have h_ext : ∀ {u₁ u₂ : G.V}, u₁.1 = u₂.1 → u₁.2.1 = u₂.2.1 → u₁ = u₂ :=
    HypercubeGraph.additionGraph_ext
  let toV : ∀ z ∈ A, G.V := fun z hz ↦
    HypercubeGraph.additionGraphMk (A := A) (B := B) ∅ z (by simpa using hz)
  have h_toV_inj : ∀ z₁ (hz₁ : z₁ ∈ A) z₂ (hz₂ : z₂ ∈ A),
      toV z₁ hz₁ = toV z₂ hz₂ → z₁ = z₂ := by
    intro z₁ _ z₂ _ heq
    exact congrArg (fun v : G.V ↦ v.2.1) heq
  let liftZ : ∀ {Z : Finset M}, Z ⊆ A → Finset G.V := fun {Z} hZ ↦
    Z.attach.image fun z ↦ toV z.1 (hZ z.2)
  have h_lift_sub : ∀ {Z : Finset M} (hZ : Z ⊆ A),
      liftZ hZ ⊆ G.toLayeredGraph.layerSet 0 := by
    intro Z hZ v hv
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
    exact HypercubeGraph.mem_layerSet_toLayeredGraph_zero.mpr rfl
  have h_lift_card : ∀ {Z : Finset M} (hZ : Z ⊆ A), (liftZ hZ).card = Z.card := by
    intro Z hZ
    have hinj : Function.Injective (fun z : ↥Z ↦ toV z.1 (hZ z.2)) := by
      intro a b hab
      exact Subtype.ext (h_toV_inj a.1 (hZ a.2) b.1 (hZ b.2) hab)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have h_im_piece : ∀ {Z : Finset M} (hZ : Z ⊆ A) (I : Finset (Fin h)),
      (G.im (liftZ hZ) (G.piece I)).card = (Z + I.sum B).card := by
    intro Z hZ I
    let sL := G.im (liftZ hZ) (G.piece I)
    let sR := Z + I.sum B
    let f : sL → sR := fun v ↦
      ⟨v.1.2.1, by
        obtain ⟨hv_piece, u, hu_lift, huv⟩ := DirectedGraph.mem_im_iff.mp v.2
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hu_lift
        have hv_idx : v.1.1 = I := HypercubeGraph.mem_piece_iff.mp hv_piece
        obtain ⟨_, hdiff⟩ := HypercubeGraph.reachable_additionGraph_iff.mp huv
        have hsdiff : v.1.1 \ (toV z.1 (hZ z.2)).1 = I := by simp [toV, hv_idx]
        rw [hsdiff] at hdiff
        have hz_val : (toV z.1 (hZ z.2)).2.1 = z.1 := rfl
        rw [hz_val] at hdiff
        have hv_eq : v.1.2.1 = z.1 + (v.1.2.1 - z.1) := (add_sub_cancel z.1 v.1.2.1).symm
        rw [hv_eq]
        exact Finset.add_mem_add z.2 hdiff⟩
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
        obtain ⟨z, hzZ, s, hs_sum, hzs⟩ := Finset.mem_add.mp hx
        have hzA : z ∈ A := hZ hzZ
        have hxA : x ∈ A + I.sum B := by
          rw [← hzs]
          exact Finset.add_mem_add hzA hs_sum
        let v : G.V := HypercubeGraph.additionGraphMk (A := A) (B := B) I x hxA
        have hv_piece : v ∈ G.piece I := HypercubeGraph.mem_piece_iff.mpr rfl
        let u : G.V := toV z hzA
        have hu_lift : u ∈ liftZ hZ :=
          Finset.mem_image.mpr ⟨⟨z, hzZ⟩, Finset.mem_attach Z _, rfl⟩
        have huv : G.Reachable u v := by
          rw [HypercubeGraph.reachable_additionGraph_iff]
          refine ⟨by simp [u, toV], ?_⟩
          have hsdiff : v.1 \ u.1 = I := by simp [u, toV, v]
          rw [hsdiff]
          have hdiff : v.2.1 - u.2.1 = s := by
            dsimp [v, u, toV]
            rw [← hzs, add_sub_cancel_left]
          rw [hdiff]
          exact hs_sum
        refine ⟨⟨v, DirectedGraph.mem_im_iff.mpr ⟨hv_piece, u, hu_lift, huv⟩⟩, ?_⟩
        exact Subtype.ext rfl
    rw [← Fintype.card_coe sL, ← Fintype.card_coe sR]
    exact Fintype.card_of_bijective hf_bij
  let ZA := liftZ (Subset.rfl : A ⊆ A)
  have hZA_sub : ZA ⊆ G.toLayeredGraph.layerSet 0 := h_lift_sub Subset.rfl
  have hZA_card : ZA.card = A.card := h_lift_card Subset.rfl
  have hZA_ne : ZA.Nonempty := by
    rw [← Finset.card_pos, hZA_card]
    exact hA_ne.card_pos
  have hV0_ne : (G.toLayeredGraph.layerSet 0).Nonempty :=
    ⟨hZA_ne.choose, hZA_sub hZA_ne.choose_spec⟩
  let ih : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
  obtain ⟨ZG, hZG_sub, hZG_ne, hZG_eq⟩ := G.toLayeredGraph.exists_achieving_magRatio ih hV0_ne
  let X : Finset M := ZG.image fun v : G.V ↦ v.2.1
  have hX_sub : X ⊆ A := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have hv0 : v.1 = ∅ := HypercubeGraph.mem_layerSet_toLayeredGraph_zero.mp (hZG_sub hv)
    simpa [hv0] using v.2.2
  have hX_ne : X.Nonempty := hZG_ne.image _
  have hZG_eq_lift : ZG = liftZ hX_sub := by
    ext v
    constructor
    · intro hv
      have hv0 : v.1 = ∅ := HypercubeGraph.mem_layerSet_toLayeredGraph_zero.mp (hZG_sub hv)
      refine Finset.mem_image.mpr
        ⟨⟨v.2.1, Finset.mem_image_of_mem _ hv⟩, Finset.mem_attach _ _, ?_⟩
      exact h_ext hv0.symm rfl
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨z, _, rfl⟩
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp z.2
      have hw0 : w.1 = ∅ := HypercubeGraph.mem_layerSet_toLayeredGraph_zero.mp (hZG_sub hw)
      have hweq : toV z.1 (hX_sub z.2) = w := h_ext hw0.symm hwz.symm
      rwa [hweq]
  have hX_card : X.card = ZG.card :=
    (h_lift_card hX_sub).symm.trans (congrArg Finset.card hZG_eq_lift.symm)
  have h_top_card : (G.im ZG (G.toLayeredGraph.layerSet ih)).card =
      (X + Finset.univ.sum B).card := by
    rw [HypercubeGraph.layerSet_toLayeredGraph_top]
    exact (congrArg (fun S : Finset G.V ↦ (G.toDirectedGraph.im S (G.piece Finset.univ)).card)
      hZG_eq_lift).trans (h_im_piece hX_sub Finset.univ)
  have h_beta_eq : ∀ i : Fin h, G.betaSingle i ZA = ((A + B i).card : ℝ) / (A.card : ℝ) := by
    intro i
    rw [HypercubeGraph.betaSingle_def, HypercubeGraph.beta_def, h_im_piece Subset.rfl {i},
      Finset.sum_singleton, hZA_card]
  have h_mag := HypercubeGraph.magRatio_top_le_prod_betaSingle hh G hsq hZA_ne hZA_sub
  rw [hZG_eq] at h_mag
  change ((G.toDirectedGraph.im ZG (G.toLayeredGraph.layerSet ih)).card : ℝ) / (ZG.card : ℝ) ≤
      ∏ i : Fin h, G.betaSingle i ZA at h_mag
  rw [h_top_card, ← hX_card] at h_mag
  have hX_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX_ne.card_pos
  have h_mag' : ((X + Finset.univ.sum B).card : ℝ) / (X.card : ℝ) ≤
      ∏ i : Fin h, ((A + B i).card : ℝ) / (A.card : ℝ) := by
    refine h_mag.trans_eq ?_
    exact Finset.prod_congr rfl fun i _ ↦ h_beta_eq i
  exact ⟨X, hX_sub, hX_ne, (div_le_iff₀ hX_pos).mp h_mag'⟩

/-- **Ruzsa's sumset theorem** (Theorem 2.2, `main.tex:170–179`):
for `1 ≤ h`, `1 ≤ m`, positive reals `α_1, ..., α_h`, and finite sets `A, B_1, ..., B_h` in an
abelian group `M` with `|A| = m` and `|A + B_i| ≤ α_i m` for all `i`, there exists a nonempty
subset `X ⊆ A` satisfying `|X + ∑ i, B_i| ≤ (∏ i, α_i) |X|`, and in particular
`|∑ i, B_i| ≤ |X + ∑ i, B_i| ≤ (∏ i, α_i) |X| ≤ (∏ i, α_i) m`. -/
theorem exists_subset_add_sum_card_le {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) {α : Fin h → ℝ}
    (hα : ∀ i, 0 < α i) {M : Type*} [AddCommGroup M] [DecidableEq M]
    (A : Finset M) (B : Fin h → Finset M) (hA : A.card = m)
    (hAB : ∀ i, ((A + B i).card : ℝ) ≤ α i * (m : ℝ)) :
    ∃ X ⊆ A, X.Nonempty ∧
      ((X + Finset.univ.sum B).card : ℝ) ≤ (∏ i : Fin h, α i) * (X.card : ℝ) ∧
      ((Finset.univ.sum B).card : ℝ) ≤ ((X + Finset.univ.sum B).card : ℝ) ∧
      (∏ i : Fin h, α i) * (X.card : ℝ) ≤ (∏ i : Fin h, α i) * (m : ℝ) := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨X, hXA, hX_ne, hX_bound⟩ := exists_subset_sum_card_le hh hA_ne B
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hprod_le : (∏ i : Fin h, ((A + B i).card : ℝ) / (A.card : ℝ)) ≤ ∏ i : Fin h, α i := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    rw [hA, div_le_iff₀ hm_pos]
    exact hAB i
  have hX_main : ((X + Finset.univ.sum B).card : ℝ) ≤ (∏ i : Fin h, α i) * (X.card : ℝ) :=
    hX_bound.trans (mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg _))
  have h_sum_le : ((Finset.univ.sum B).card : ℝ) ≤ ((X + Finset.univ.sum B).card : ℝ) := by
    exact_mod_cast card_le_card_add_left hX_ne
  have hprod_nn : 0 ≤ ∏ i : Fin h, α i := Finset.prod_nonneg fun i _ ↦ (hα i).le
  have hX_le_m : (X.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_card hXA).trans_eq hA
  have h_tail : (∏ i : Fin h, α i) * (X.card : ℝ) ≤ (∏ i : Fin h, α i) * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hX_le_m hprod_nn
  exact ⟨X, hXA, hX_ne, hX_main, h_sum_le, h_tail⟩

/-! ### Theorem 2.1 (`main.tex:154–159`) -/

private lemma card_add_subset_sum_peeling {h : ℕ} (hh : 1 ≤ h) {M : Type*} [AddCommGroup M]
    [DecidableEq M] (B : Fin h → Finset M) {C : Finset M} (hC : C ⊆ Finset.univ.sum B) :
    ∀ n : ℕ, ∀ A : Finset M, A.card = n →
      ((A + C).card : ℝ) ≤
        ∑ u ∈ Finset.Icc 1 A.card,
          min (C.card : ℝ) ((∏ i : Fin h, ((A + B i).card : ℝ)) / (u : ℝ) ^ h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hA_ne
    · simp
    · obtain ⟨X, hXA, hX_ne, hX_bound⟩ := exists_subset_sum_card_le hh hA_ne B
      let P : ℝ := ∏ i : Fin h, ((A + B i).card : ℝ)
      have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
      have hprod_div : (∏ i : Fin h, ((A + B i).card : ℝ) / (A.card : ℝ)) =
          P / (A.card : ℝ) ^ h := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hXC_sub : X + C ⊆ X + Finset.univ.sum B := Finset.add_subset_add_left hC
      have hXC_le_P : ((X + C).card : ℝ) ≤ (P / (A.card : ℝ) ^ h) * (X.card : ℝ) := by
        have h1 : ((X + C).card : ℝ) ≤ ((X + Finset.univ.sum B).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hXC_sub
        rw [hprod_div] at hX_bound
        exact h1.trans hX_bound
      have hXC_le_C : ((X + C).card : ℝ) ≤ (C.card : ℝ) * (X.card : ℝ) := by
        have h1 : (X + C).card ≤ X.card * C.card := card_add_le_mul X C
        have h2 : ((X + C).card : ℝ) ≤ (X.card : ℝ) * (C.card : ℝ) := by exact_mod_cast h1
        linarith
      have hXC_min : ((X + C).card : ℝ) ≤
          (X.card : ℝ) * min (C.card : ℝ) (P / (A.card : ℝ) ^ h) := by
        rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
        exact le_min (by linarith) (by linarith)
      let A' : Finset M := A \ X
      have hcard_split : A'.card + X.card = A.card := Finset.card_sdiff_add_card_eq_card hXA
      have hA'_lt : A'.card < n := by
        have hX_pos : 0 < X.card := hX_ne.card_pos
        omega
      have hA'_ih := ih A'.card hA'_lt A' rfl
      have hP'_le : (∏ i : Fin h, ((A' + B i).card : ℝ)) ≤ P := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
        exact_mod_cast Finset.card_le_card (Finset.add_subset_add_right Finset.sdiff_subset)
      have hA'_sum : (((A' + C).card : ℝ)) ≤
          ∑ u ∈ Finset.Icc 1 A'.card, min (C.card : ℝ) (P / (u : ℝ) ^ h) := by
        refine hA'_ih.trans (Finset.sum_le_sum fun u hu ↦ ?_)
        have hu_pos : (0 : ℝ) < (u : ℝ) ^ h := by
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
          positivity
        exact min_le_min le_rfl (div_le_div_of_nonneg_right hP'_le hu_pos.le)
      have hX_sum : (X.card : ℝ) * min (C.card : ℝ) (P / (A.card : ℝ) ^ h) ≤
          ∑ u ∈ Finset.Icc (A'.card + 1) A.card, min (C.card : ℝ) (P / (u : ℝ) ^ h) := by
        have hcard_Icc : (Finset.Icc (A'.card + 1) A.card).card = X.card := by
          rw [Nat.card_Icc]
          omega
        calc (X.card : ℝ) * min (C.card : ℝ) (P / (A.card : ℝ) ^ h)
            = ∑ _ ∈ Finset.Icc (A'.card + 1) A.card, min (C.card : ℝ) (P / (A.card : ℝ) ^ h) := by
              rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul]
          _ ≤ ∑ u ∈ Finset.Icc (A'.card + 1) A.card, min (C.card : ℝ) (P / (u : ℝ) ^ h) := by
              refine Finset.sum_le_sum fun u hu ↦ min_le_min le_rfl ?_
              have hu_pos : (0 : ℝ) < (u : ℝ) ^ h := by
                have hu1 : 1 ≤ u := by
                  have := (Finset.mem_Icc.mp hu).1
                  omega
                positivity
              have hu_le_A : (u : ℝ) ^ h ≤ (A.card : ℝ) ^ h := by
                have hu_le : (u : ℝ) ≤ (A.card : ℝ) := by
                  exact_mod_cast (Finset.mem_Icc.mp hu).2
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) hu_le h
              exact div_le_div_of_nonneg_left hP_nonneg hu_pos hu_le_A
      have hAC_split : (A + C).card ≤ (A' + C).card + (X + C).card := by
        have hA_eq : A = A' ∪ X := (Finset.sdiff_union_of_subset hXA).symm
        conv_lhs => rw [hA_eq, Finset.union_add]
        exact Finset.card_union_le _ _
      have hIcc_split : Finset.Icc 1 A.card =
          Finset.Icc 1 A'.card ∪ Finset.Icc (A'.card + 1) A.card := by
        ext u
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hIcc_disj : Disjoint (Finset.Icc 1 A'.card) (Finset.Icc (A'.card + 1) A.card) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_Icc] at hu1 hu2
        omega
      have hAC_real : ((A + C).card : ℝ) ≤ ((A' + C).card : ℝ) + ((X + C).card : ℝ) := by
        exact_mod_cast hAC_split
      calc ((A + C).card : ℝ) ≤ ((A' + C).card : ℝ) + ((X + C).card : ℝ) := hAC_real
        _ ≤ ∑ u ∈ Finset.Icc 1 A'.card, min (C.card : ℝ) (P / (u : ℝ) ^ h) +
              ∑ u ∈ Finset.Icc (A'.card + 1) A.card, min (C.card : ℝ) (P / (u : ℝ) ^ h) :=
            add_le_add hA'_sum (hXC_min.trans hX_sum)
        _ = ∑ u ∈ Finset.Icc 1 A.card, min (C.card : ℝ) (P / (u : ℝ) ^ h) := by
            rw [hIcc_split, Finset.sum_union hIcc_disj]

private lemma card_add_subset_sum_coarse {h : ℕ} (hh : 2 ≤ h) {M : Type*} [AddCommGroup M]
    [DecidableEq M] {A : Finset M} (hA_ne : A.Nonempty) (B : Fin h → Finset M)
    {C : Finset M} (hC_ne : C.Nonempty) (hC : C ⊆ Finset.univ.sum B) :
    ((A + C).card : ℝ) ≤
      (1 + (2 : ℝ) ^ (h - 1) / ((h : ℝ) - 1)) *
        (∏ i : Fin h, ((A + B i).card : ℝ)) ^ ((1 : ℝ) / (h : ℝ)) *
          (C.card : ℝ) ^ (1 - (1 : ℝ) / (h : ℝ)) := by
  let P : ℝ := ∏ i : Fin h, ((A + B i).card : ℝ)
  let c : ℝ := C.card
  have hc_ge1 : (1 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC_ne.card_pos
  have hc_pos : 0 < c := by linarith
  have hC_le_P : (C.card : ℝ) ≤ P := by
    have h1 : C.card ≤ (Finset.univ.sum B).card := Finset.card_le_card hC
    have h2 : (Finset.univ.sum B).card ≤ ∏ i : Fin h, (B i).card :=
      card_sum_le_prod_card Finset.univ B
    have h3 : ∏ i : Fin h, (B i).card ≤ ∏ i : Fin h, (A + B i).card :=
      Finset.prod_le_prod fun i _ ↦ card_le_card_add_left hA_ne
    dsimp [P]
    exact_mod_cast h1.trans (h2.trans h3)
  have hP_pos : 0 < P := lt_of_lt_of_le hc_pos hC_le_P
  have hh_pos : (0 : ℝ) < h := by positivity
  have hPc_ge1 : 1 ≤ P / c := (one_le_div hc_pos).mpr hC_le_P
  let x : ℝ := (P / c) ^ ((1 : ℝ) / (h : ℝ))
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow hPc_ge1 (by positivity)
  have hx_pos : 0 < x := by linarith
  have hx_pow_h : x ^ h = P / c := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : ((1 : ℝ) / (h : ℝ)) * (h : ℝ) = 1 := one_div_mul_cancel hh_pos.ne'
    rw [hexp, Real.rpow_one]
  let N : ℕ := Nat.floor x
  have hN_ge1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx_ge1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx_lt_2N : x < 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge1
    linarith
  have hinv_N_le : 1 / (N : ℝ) ≤ 2 / x := by
    rw [div_le_div_iff₀ hN_pos hx_pos]
    linarith
  have hpeel := card_add_subset_sum_peeling (by omega : 1 ≤ h) B hC A.card A rfl
  let S1 := (Finset.Icc 1 A.card).filter (· ≤ N)
  let S2 := (Finset.Icc 1 A.card).filter (fun u ↦ ¬ u ≤ N)
  have hsplit : ∑ u ∈ Finset.Icc 1 A.card, min c (P / (u : ℝ) ^ h) =
      (∑ u ∈ S1, min c (P / (u : ℝ) ^ h)) + ∑ u ∈ S2, min c (P / (u : ℝ) ^ h) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 A.card) (· ≤ N)
      (fun u ↦ min c (P / (u : ℝ) ^ h))).symm
  have hS1_le : ∑ u ∈ S1, min c (P / (u : ℝ) ^ h) ≤ c * x := by
    have hS1_sub : S1 ⊆ Finset.Icc 1 N := by
      intro u hu
      obtain ⟨hu_Icc, hu_le⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu_Icc).1, hu_le⟩
    have hS1_card : (S1.card : ℝ) ≤ (N : ℝ) := by
      have h1 : S1.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS1_sub
      rw [Nat.card_Icc] at h1
      exact_mod_cast h1.trans (by omega : N + 1 - 1 ≤ N)
    calc ∑ u ∈ S1, min c (P / (u : ℝ) ^ h)
        ≤ ∑ _ ∈ S1, c := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
      _ = (S1.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * c := mul_le_mul_of_nonneg_right hS1_card hc_pos.le
      _ ≤ x * c := mul_le_mul_of_nonneg_right hN_le_x hc_pos.le
      _ = c * x := mul_comm _ _
  have hm1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hP_eq : P = c * x * x ^ (h - 1) := by
    have hx_split : x ^ h = x * x ^ (h - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]
    have h1 : P = c * x ^ h := by
      rw [hx_pow_h]
      field_simp
    rw [h1, hx_split, mul_assoc]
  have hS2_le : ∑ u ∈ S2, min c (P / (u : ℝ) ^ h) ≤
      ((2 : ℝ) ^ (h - 1) / ((h : ℝ) - 1)) * (c * x) := by
    have hS2_sub : S2 ⊆ Finset.Icc (N + 1) (max N A.card) := by
      intro u hu
      obtain ⟨hu_Icc, hu_gt⟩ := Finset.mem_filter.mp hu
      have hu_le := (Finset.mem_Icc.mp hu_Icc).2
      exact Finset.mem_Icc.mpr ⟨by omega, le_trans hu_le (le_max_right _ _)⟩
    have hS2_1 : ∑ u ∈ S2, min c (P / (u : ℝ) ^ h) ≤
        ∑ u ∈ Finset.Icc (N + 1) (max N A.card), P * ((1 : ℝ) / (u : ℝ) ^ h) := by
      calc ∑ u ∈ S2, min c (P / (u : ℝ) ^ h)
          ≤ ∑ u ∈ S2, P * ((1 : ℝ) / (u : ℝ) ^ h) := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rw [← mul_one_div]
            exact min_le_right _ _
        _ ≤ ∑ u ∈ Finset.Icc (N + 1) (max N A.card), P * ((1 : ℝ) / (u : ℝ) ^ h) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS2_sub fun u _ _ ↦
              mul_nonneg hP_pos.le (one_div_nonneg.mpr (pow_nonneg (Nat.cast_nonneg u) h))
    rw [← Finset.mul_sum] at hS2_1
    have htel := sum_Icc_inv_pow_le hh hN_ge1 (le_max_left N A.card)
    have htel_drop : (1 / ((h : ℝ) - 1)) *
          (1 / (N : ℝ) ^ (h - 1) - 1 / ((max N A.card : ℕ) : ℝ) ^ (h - 1)) ≤
        (1 / ((h : ℝ) - 1)) * (1 / (N : ℝ) ^ (h - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [show (0 : ℝ) ≤ 1 / ((max N A.card : ℕ) : ℝ) ^ (h - 1) by positivity]
    have hN_pow_le : (1 : ℝ) / (N : ℝ) ^ (h - 1) ≤ (2 / x) ^ (h - 1) := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) hinv_N_le (h - 1)
    have hS2_2 : P * ∑ u ∈ Finset.Icc (N + 1) (max N A.card), (1 : ℝ) / (u : ℝ) ^ h ≤
        P * ((1 / ((h : ℝ) - 1)) * (2 / x) ^ (h - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hP_pos.le
      exact htel.trans (htel_drop.trans (mul_le_mul_of_nonneg_left hN_pow_le (by positivity)))
    refine hS2_1.trans (hS2_2.trans_eq ?_)
    rw [hP_eq, div_pow]
    have hx_pow_ne : x ^ (h - 1) ≠ 0 := pow_ne_zero _ hx_pos.ne'
    field_simp
  have hcx_eq : c * x = P ^ ((1 : ℝ) / (h : ℝ)) * c ^ (1 - (1 : ℝ) / (h : ℝ)) := by
    dsimp [x]
    rw [Real.div_rpow hP_pos.le hc_pos.le, Real.rpow_sub hc_pos, Real.rpow_one]
    field_simp
  calc ((A + C).card : ℝ)
      ≤ ∑ u ∈ Finset.Icc 1 A.card, min c (P / (u : ℝ) ^ h) := hpeel
    _ = (∑ u ∈ S1, min c (P / (u : ℝ) ^ h)) + ∑ u ∈ S2, min c (P / (u : ℝ) ^ h) := hsplit
    _ ≤ c * x + ((2 : ℝ) ^ (h - 1) / ((h : ℝ) - 1)) * (c * x) := add_le_add hS1_le hS2_le
    _ = (1 + (2 : ℝ) ^ (h - 1) / ((h : ℝ) - 1)) * (c * x) := by ring
    _ = (1 + (2 : ℝ) ^ (h - 1) / ((h : ℝ) - 1)) *
          P ^ ((1 : ℝ) / (h : ℝ)) * c ^ (1 - (1 : ℝ) / (h : ℝ)) := by rw [hcx_eq]; ring

private lemma card_add_subset_sum_sharp_aux {h : ℕ} (hh : 2 ≤ h) {M : Type*} [AddCommGroup M]
    [DecidableEq M] {A : Finset M} (hA_ne : A.Nonempty) (B : Fin h → Finset M)
    {C : Finset M} (hC_ne : C.Nonempty) (hC : C ⊆ Finset.univ.sum B) :
    ((A + C).card : ℝ) ≤
      (∏ i : Fin h, ((A + B i).card : ℝ)) ^ ((1 : ℝ) / (h : ℝ)) *
        (C.card : ℝ) ^ (1 - (1 : ℝ) / (h : ℝ)) := by
  let P : ℝ := ∏ i : Fin h, ((A + B i).card : ℝ)
  let c : ℝ := C.card
  let R : ℝ := P ^ ((1 : ℝ) / (h : ℝ)) * c ^ (1 - (1 : ℝ) / (h : ℝ))
  have hc_pos : 0 < c := Nat.cast_pos.mpr hC_ne.card_pos
  have hC_le_P : (C.card : ℝ) ≤ P := by
    have h1 : C.card ≤ (Finset.univ.sum B).card := Finset.card_le_card hC
    have h2 : (Finset.univ.sum B).card ≤ ∏ i : Fin h, (B i).card :=
      card_sum_le_prod_card Finset.univ B
    have h3 : ∏ i : Fin h, (B i).card ≤ ∏ i : Fin h, (A + B i).card :=
      Finset.prod_le_prod fun i _ ↦ card_le_card_add_left hA_ne
    dsimp [P]
    exact_mod_cast h1.trans (h2.trans h3)
  have hP_pos : 0 < P := lt_of_lt_of_le hc_pos hC_le_P
  have hR_pos : 0 < R := mul_pos (Real.rpow_pos_of_pos hP_pos _) (Real.rpow_pos_of_pos hc_pos _)
  let K : ℝ := 1 + (2 : ℝ) ^ (h - 1) / ((h : ℝ) - 1)
  have h_pow_bound : ∀ n : ℕ, ((A + C).card : ℝ) ^ (n + 1) ≤ K * R ^ (n + 1) := by
    intro n
    let An : Finset (Fin (n + 1) → M) := Fintype.piFinset fun _ ↦ A
    let Bn : Fin h → Finset (Fin (n + 1) → M) := fun i ↦ Fintype.piFinset fun _ ↦ B i
    let Cn : Finset (Fin (n + 1) → M) := Fintype.piFinset fun _ ↦ C
    have hAn_card : An.card = A.card ^ (n + 1) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hCn_card : Cn.card = C.card ^ (n + 1) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hAn_ne : An.Nonempty := by
      rw [← Finset.card_pos, hAn_card]
      exact pow_pos hA_ne.card_pos _
    have hCn_ne : Cn.Nonempty := by
      rw [← Finset.card_pos, hCn_card]
      exact pow_pos hC_ne.card_pos _
    have hCn_sub : Cn ⊆ Finset.univ.sum Bn := by
      rw [show Finset.univ.sum Bn = Fintype.piFinset (fun _ : Fin (n + 1) ↦ Finset.univ.sum B)
        from sum_piFinset_const Finset.univ B]
      intro f hf
      rw [Fintype.mem_piFinset] at hf ⊢
      exact fun j ↦ hC (hf j)
    have hcoarse := card_add_subset_sum_coarse hh hAn_ne Bn hCn_ne hCn_sub
    have hAnCn_card : ((An + Cn).card : ℝ) = ((A + C).card : ℝ) ^ (n + 1) := by
      dsimp [An, Cn]
      rw [piFinset_add, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      push_cast
      rfl
    have hPn_eq : (∏ i : Fin h, ((An + Bn i).card : ℝ)) = P ^ (n + 1) := by
      have hterm : ∀ i : Fin h, ((An + Bn i).card : ℝ) = ((A + B i).card : ℝ) ^ (n + 1) := by
        intro i
        dsimp [An, Bn]
        rw [piFinset_add, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        push_cast
        rfl
      simp_rw [hterm, Finset.prod_pow]
      rfl
    have hP_rpow : (P ^ (n + 1)) ^ ((1 : ℝ) / (h : ℝ)) =
        (P ^ ((1 : ℝ) / (h : ℝ))) ^ (n + 1) := by
      rw [← Real.rpow_natCast P, ← Real.rpow_natCast (P ^ ((1 : ℝ) / (h : ℝ))),
        ← Real.rpow_mul hP_pos.le, ← Real.rpow_mul hP_pos.le, mul_comm]
    have hc_rpow : ((Cn.card : ℝ)) ^ (1 - (1 : ℝ) / (h : ℝ)) =
        (c ^ (1 - (1 : ℝ) / (h : ℝ))) ^ (n + 1) := by
      rw [hCn_card]
      push_cast
      rw [← Real.rpow_natCast c, ← Real.rpow_natCast (c ^ (1 - (1 : ℝ) / (h : ℝ))),
        ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hc_pos.le, mul_comm]
    rw [hAnCn_card, hPn_eq, hP_rpow, hc_rpow] at hcoarse
    calc ((A + C).card : ℝ) ^ (n + 1)
        ≤ K * (P ^ ((1 : ℝ) / (h : ℝ))) ^ (n + 1) *
            (c ^ (1 - (1 : ℝ) / (h : ℝ))) ^ (n + 1) := hcoarse
      _ = K * R ^ (n + 1) := by dsimp [R]; rw [mul_pow]; ring
  by_contra hgt
  push Not at hgt
  have hratio_gt : 1 < ((A + C).card : ℝ) / R := (one_lt_div hR_pos).mpr hgt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K hratio_gt
  have h_bound_n : (((A + C).card : ℝ) / R) ^ (n + 1) ≤ K := by
    rw [div_pow, div_le_iff₀ (pow_pos hR_pos (n + 1))]
    exact h_pow_bound n
  have h_mono : (((A + C).card : ℝ) / R) ^ n < (((A + C).card : ℝ) / R) ^ (n + 1) :=
    pow_lt_pow_right₀ hratio_gt (Nat.lt_succ_self n)
  linarith

/-- **Balister–Bollobás sumset inequality** (Theorem 2.1, `main.tex:154–159`):
for `1 ≤ h`, `1 ≤ m`, positive reals `α_1, ..., α_h`, finite sets `A, B_1, ..., B_h` in an
abelian group `M` with `|A| = m` and `|A + B_i| ≤ α_i m`, and any subset `C ⊆ ∑ i, B_i`,
`|A + C| ≤ (∏ i, α_i)^{1/h} m |C|^{1 - 1/h}`. -/
theorem card_add_subset_sum_le {h m : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) {α : Fin h → ℝ}
    (hα : ∀ i, 0 < α i) {M : Type*} [AddCommGroup M] [DecidableEq M]
    (A : Finset M) (B : Fin h → Finset M) (hA : A.card = m)
    (hAB : ∀ i, ((A + B i).card : ℝ) ≤ α i * (m : ℝ))
    {C : Finset M} (hC : C ⊆ Finset.univ.sum B) :
    ((A + C).card : ℝ) ≤
      (∏ i : Fin h, α i) ^ ((1 : ℝ) / h) * (m : ℝ) * (C.card : ℝ) ^ (1 - (1 : ℝ) / h) := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · have hprod_nn : 0 ≤ ∏ i : Fin h, α i := Finset.prod_nonneg fun i _ ↦ (hα i).le
    simp only [Finset.add_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · rcases eq_or_lt_of_le hh with rfl | hh2
    · have hC_sub0 : C ⊆ B 0 := by simpa using hC
      have hAC_sub : A + C ⊆ A + B 0 := Finset.add_subset_add_left hC_sub0
      have hAC_le : ((A + C).card : ℝ) ≤ ((A + B 0).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hAC_sub
      simpa using hAC_le.trans (hAB 0)
    · have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hsharp := card_add_subset_sum_sharp_aux hh2 hA_ne B hC_ne hC
      have hP_le : (∏ i : Fin h, ((A + B i).card : ℝ)) ≤
          (∏ i : Fin h, α i) * (m : ℝ) ^ h := by
        calc ∏ i : Fin h, ((A + B i).card : ℝ)
            ≤ ∏ i : Fin h, (α i * (m : ℝ)) :=
              Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ hAB i
          _ = (∏ i : Fin h, α i) * (m : ℝ) ^ h := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod_nn : 0 ≤ ∏ i : Fin h, α i := Finset.prod_nonneg fun i _ ↦ (hα i).le
      have hh_pos : (0 : ℝ) < h := by positivity
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hm_rpow : ((m : ℝ) ^ h) ^ ((1 : ℝ) / h) = (m : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_nn]
        have hexp : (h : ℝ) * ((1 : ℝ) / h) = 1 := mul_one_div_cancel hh_pos.ne'
        rw [hexp, Real.rpow_one]
      have hP_rpow : (∏ i : Fin h, ((A + B i).card : ℝ)) ^ ((1 : ℝ) / h) ≤
          (∏ i : Fin h, α i) ^ ((1 : ℝ) / h) * (m : ℝ) := by
        have h1 := Real.rpow_le_rpow
          (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) hP_le (by positivity : 0 ≤ (1 : ℝ) / h)
        rwa [Real.mul_rpow hprod_nn (pow_nonneg hm_nn h), hm_rpow] at h1
      have hC_rpow_nn : 0 ≤ (C.card : ℝ) ^ (1 - (1 : ℝ) / h) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact hsharp.trans (mul_le_mul_of_nonneg_right hP_rpow hC_rpow_nn)

end Papers.arxiv_1309_2191
