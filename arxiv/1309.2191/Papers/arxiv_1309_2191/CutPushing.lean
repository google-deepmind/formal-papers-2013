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

public import Papers.arxiv_1309_2191.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Layer Plünnecke-Commutative Cut-Pushing Lemma

This module proves the three-layer magnification inequality and weighted vertex-cut pushing lemma
on finite Plünnecke-commutative bipartite pairs `(G₁, G₂)`:

* `Papers.«arxiv-1309.2191».isPlunneckeCommutative_restrict`: restriction of Plünnecke
  commutativity to vertex subsets closed under two-step paths.
* `Papers.«arxiv-1309.2191».exists_cut_push_three_layer`: for coprime `p, q > |A₁|` and any
  two-step path `a₀ → a₁ → a₂`, there exist `R ⊆ A₀` and `Z₁ ⊆ A₂` separating `A₀` from `A₂`
  with `p ^ 2 * #R + q ^ 2 * #Z₁ < p * q * #A₁`.

## Main declarations

* `Papers.«arxiv-1309.2191».isPlunneckeCommutative_restrict`
* `Papers.«arxiv-1309.2191».exists_cut_push_three_layer`

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 5.3:
  the cut-pushing induction step in the proof of Theorem 5.10 (`main.tex:556–561`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_1309_2191

/-! ### Three-layer Plünnecke magnification inequality -/

section ThreeLayerMagnification

variable {A₀ A₁ A₂ : Type*}

/-- Along any edge `(a₁, a₂) ∈ G₂`, the forward diamond property guarantees that any subset
`S ⊆ {x | G₁ x a₁}` injects into `{b | G₂ b a₂}` via edges from `S` in `G₁`. -/
private theorem exists_inj_of_hasForwardDiamonds {G₁ : A₀ → A₁ → Prop} {G₂ : A₁ → A₂ → Prop}
    (hfd : HasForwardDiamonds G₁ G₂) {a₁ : A₁} {a₂ : A₂} (ha₁₂ : G₂ a₁ a₂)
    (S : Finset A₀) (hS : ∀ x ∈ S, G₁ x a₁) :
    ∃ f : S ↪ A₁, (∀ x : S, G₁ x.1 (f x)) ∧ (∀ x : S, G₂ (f x) a₂) := by
  classical
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let a₀ : Fin #S → A₀ := fun i ↦ (e i).1
  have hinj : Function.Injective a₀ := Subtype.val_injective.comp e.injective
  have ha₀ : ∀ i, G₁ (a₀ i) a₁ := fun i ↦ hS _ (e i).2
  obtain ⟨b, hb_inj, hb₁, hb₂⟩ := hfd ha₁₂ #S a₀ hinj ha₀
  refine ⟨⟨fun x ↦ b (e.symm x), hb_inj.comp e.symm.injective⟩, ?_, ?_⟩
  · intro x
    simpa [a₀] using hb₁ (e.symm x)
  · intro x
    exact hb₂ (e.symm x)

/-- Discrete layer-cake identity in `ℕ`: summing superlevel set sizes over `k ∈ Icc 1 B` recovers
`∑ i ∈ s, f i` whenever `∀ i ∈ s, f i ≤ B`. -/
private theorem sum_card_filter_le_eq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (B : ℕ)
    (hf : ∀ i ∈ s, f i ≤ B) :
    ∑ k ∈ Finset.Icc 1 B, #(s.filter fun i ↦ k ≤ f i) = ∑ i ∈ s, f i := by
  calc
    ∑ k ∈ Finset.Icc 1 B, #(s.filter fun i ↦ k ≤ f i)
      = ∑ k ∈ Finset.Icc 1 B, ∑ i ∈ s, if k ≤ f i then 1 else 0 := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [card_filter]
    _ = ∑ i ∈ s, ∑ k ∈ Finset.Icc 1 B, if k ≤ f i then 1 else 0 := sum_comm
    _ = ∑ i ∈ s, f i := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [← card_filter]
      have hset : (Finset.Icc 1 B).filter (fun k ↦ k ≤ f i) = Finset.Icc 1 (f i) := by
        ext k
        simp only [mem_filter, mem_Icc]
        have hle := hf i hi
        omega
      rw [hset, Nat.card_Icc]
      omega

/-- Superlevel cardinality comparison under magnification minimality: if `W₂ a₁ ≤ W₁ x` along
every `G₁`-edge from `X` and `X` minimizes `|G₁(S)| / |S|` among its subsets `S ⊆ X`, then for
every threshold `k`, `|{a₁ ∈ G₁(X) | k ≤ W₂ a₁}| * |X| ≤ |G₁(X)| * |{x ∈ X | k ≤ W₁ x}|`. -/
private theorem card_superlevel_mul_le [Fintype A₁] {G₁ : A₀ → A₁ → Prop} [DecidableRel G₁]
    {X : Finset A₀} {W₁ : A₀ → ℕ} {W₂ : A₁ → ℕ}
    (hmin_sub : ∀ S ⊆ X, #(forwardImage G₁ X) * #S ≤ #(forwardImage G₁ S) * #X)
    (hW_le : ∀ {x : A₀} {a₁ : A₁}, x ∈ X → G₁ x a₁ → W₂ a₁ ≤ W₁ x) (k : ℕ) :
    #((forwardImage G₁ X).filter fun a₁ ↦ k ≤ W₂ a₁) * #X ≤
      #(forwardImage G₁ X) * #(X.filter fun x ↦ k ≤ W₁ x) := by
  classical
  let Y₁ : Finset A₁ := forwardImage G₁ X
  let U : Finset A₀ := X.filter fun x ↦ k ≤ W₁ x
  let V : Finset A₁ := Y₁.filter fun a₁ ↦ k ≤ W₂ a₁
  have hdisj : forwardImage G₁ (X \ U) ⊆ Y₁ \ V := by
    intro a₁ ha₁
    obtain ⟨x, hx, hG₁⟩ := mem_forwardImage_iff.mp ha₁
    rw [mem_sdiff] at hx
    refine mem_sdiff.mpr ⟨mem_forwardImage_iff.mpr ⟨x, hx.1, hG₁⟩, ?_⟩
    intro ha₁V
    apply hx.2
    refine mem_filter.mpr ⟨hx.1, ?_⟩
    exact (mem_filter.mp ha₁V).2.trans (hW_le hx.1 hG₁)
  have hcard_img : #(forwardImage G₁ (X \ U)) + #V ≤ #Y₁ := by
    have hle := card_le_card hdisj
    have hVsub : V ⊆ Y₁ := filter_subset _ _
    have hadd := card_sdiff_add_card_eq_card hVsub
    omega
  have hX_split : #(X \ U) + #U = #X := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hmin_sdiff : #Y₁ * #(X \ U) ≤ #(forwardImage G₁ (X \ U)) * #X :=
    hmin_sub (X \ U) sdiff_subset
  have h1 : #Y₁ * #(X \ U) + #V * #X ≤ #Y₁ * #X := by
    calc
      #Y₁ * #(X \ U) + #V * #X ≤ #(forwardImage G₁ (X \ U)) * #X + #V * #X :=
        Nat.add_le_add_right hmin_sdiff _
      _ = (#(forwardImage G₁ (X \ U)) + #V) * #X := (Nat.add_mul _ _ _).symm
      _ ≤ #Y₁ * #X := Nat.mul_le_mul_right _ hcard_img
  have h2 : #Y₁ * #(X \ U) + #Y₁ * #U = #Y₁ * #X := by
    rw [← Nat.mul_add, hX_split]
  rw [← h2] at h1
  exact Nat.le_of_add_le_add_left h1

/-- Core magnification step: if `X ⊆ A₀` minimizes `|G₁(S)| / |S|` among its own subsets `S ⊆ X`,
then `|G₂(G₁(X))| * |X| ≤ |G₁(X)| ^ 2`. -/
private theorem card_forwardImage_two_mul_le_sq
    [Fintype A₁] [Fintype A₂]
    {G₁ : A₀ → A₁ → Prop} {G₂ : A₁ → A₂ → Prop} [DecidableRel G₁] [DecidableRel G₂]
    (hcomm : IsPlunneckeCommutative G₁ G₂) {X : Finset A₀}
    (hmin_sub : ∀ S ⊆ X, #(forwardImage G₁ X) * #S ≤ #(forwardImage G₁ S) * #X) :
    #(forwardImage G₂ (forwardImage G₁ X)) * #X ≤ #(forwardImage G₁ X) ^ 2 := by
  classical
  let Y₁ : Finset A₁ := forwardImage G₁ X
  let Y₂ : Finset A₂ := forwardImage G₂ Y₁
  let d₁ : A₁ → ℕ := fun a₁ ↦ #(X.filter fun x ↦ G₁ x a₁)
  let d₂ : A₂ → ℕ := fun a₂ ↦ #(Y₁.filter fun a₁ ↦ G₂ a₁ a₂)
  have hd₁_pos : ∀ a₁ ∈ Y₁, 0 < d₁ a₁ := by
    intro a₁ ha₁
    obtain ⟨x, hxX, hG₁⟩ := mem_forwardImage_iff.mp ha₁
    exact Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hxX, hG₁⟩⟩
  have hd₂_pos : ∀ a₂ ∈ Y₂, 0 < d₂ a₂ := by
    intro a₂ ha₂
    obtain ⟨a₁, ha₁Y₁, hG₂⟩ := mem_forwardImage_iff.mp ha₂
    exact Finset.card_pos.mpr ⟨a₁, mem_filter.mpr ⟨ha₁Y₁, hG₂⟩⟩
  have hd_mono : ∀ {a₁ : A₁} {a₂ : A₂}, G₂ a₁ a₂ → d₁ a₁ ≤ d₂ a₂ := by
    intro a₁ a₂ ha₁₂
    let S₁ : Finset A₀ := X.filter fun x ↦ G₁ x a₁
    obtain ⟨f, hf₁, hf₂⟩ := exists_inj_of_hasForwardDiamonds hcomm.1 ha₁₂ S₁
      fun x hx ↦ (mem_filter.mp hx).2
    have hsub : (Finset.univ.image fun x : S₁ ↦ f x) ⊆ Y₁.filter fun b ↦ G₂ b a₂ := by
      intro b hb
      rcases mem_image.mp hb with ⟨x, _, rfl⟩
      exact mem_filter.mpr
        ⟨mem_forwardImage_iff.mpr ⟨x.1, (mem_filter.mp x.2).1, hf₁ x⟩, hf₂ x⟩
    calc
      d₁ a₁ = Fintype.card S₁ := (Fintype.card_coe S₁).symm
      _ = #(Finset.univ.image fun x : S₁ ↦ f x) := by
        rw [card_image_of_injective _ f.injective, card_univ]
      _ ≤ d₂ a₂ := card_le_card hsub
  let D : ℕ := (∏ a₁ ∈ Y₁, d₁ a₁) * (∏ a₂ ∈ Y₂, d₂ a₂)
  have hD_pos : 0 < D := Nat.mul_pos
    (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun a₁ ha₁ ↦ (hd₁_pos a₁ ha₁).ne'))
    (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun a₂ ha₂ ↦ (hd₂_pos a₂ ha₂).ne'))
  have hd₁_dvd : ∀ a₁ ∈ Y₁, d₁ a₁ ∣ D := fun a₁ ha₁ ↦
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem d₁ ha₁) _
  have hd₂_dvd : ∀ a₂ ∈ Y₂, d₂ a₂ ∣ D := fun a₂ ha₂ ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem d₂ ha₂) _
  let W₁ : A₀ → ℕ := fun x ↦ ∑ a₁ ∈ outNeighbors G₁ x, D / d₁ a₁
  let W₂ : A₁ → ℕ := fun a₁ ↦ ∑ a₂ ∈ outNeighbors G₂ a₁, D / d₂ a₂
  have hsum_W₁ : ∑ x ∈ X, W₁ x = #Y₁ * D := by
    calc
      ∑ x ∈ X, W₁ x = ∑ x ∈ X, ∑ a₁ ∈ Y₁, if G₁ x a₁ then D / d₁ a₁ else 0 := by
        refine sum_congr rfl fun x hx ↦ ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext a₁
        simp only [mem_outNeighbors_iff, mem_filter]
        exact ⟨fun h ↦ ⟨mem_forwardImage_iff.mpr ⟨x, hx, h⟩, h⟩, fun h ↦ h.2⟩
      _ = ∑ a₁ ∈ Y₁, ∑ x ∈ X, if G₁ x a₁ then D / d₁ a₁ else 0 := sum_comm
      _ = ∑ a₁ ∈ Y₁, d₁ a₁ * (D / d₁ a₁) := by
        refine sum_congr rfl fun a₁ _ ↦ ?_
        rw [sum_ite, sum_const, smul_eq_mul, sum_const_zero, add_zero]
      _ = ∑ _a₁ ∈ Y₁, D :=
        sum_congr rfl fun a₁ ha₁ ↦ Nat.mul_div_cancel' (hd₁_dvd a₁ ha₁)
      _ = #Y₁ * D := by simp
  have hsum_W₂ : ∑ a₁ ∈ Y₁, W₂ a₁ = #Y₂ * D := by
    calc
      ∑ a₁ ∈ Y₁, W₂ a₁ = ∑ a₁ ∈ Y₁, ∑ a₂ ∈ Y₂, if G₂ a₁ a₂ then D / d₂ a₂ else 0 := by
        refine sum_congr rfl fun a₁ ha₁ ↦ ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext a₂
        simp only [mem_outNeighbors_iff, mem_filter]
        exact ⟨fun h ↦ ⟨mem_forwardImage_iff.mpr ⟨a₁, ha₁, h⟩, h⟩, fun h ↦ h.2⟩
      _ = ∑ a₂ ∈ Y₂, ∑ a₁ ∈ Y₁, if G₂ a₁ a₂ then D / d₂ a₂ else 0 := sum_comm
      _ = ∑ a₂ ∈ Y₂, d₂ a₂ * (D / d₂ a₂) := by
        refine sum_congr rfl fun a₂ _ ↦ ?_
        rw [sum_ite, sum_const, smul_eq_mul, sum_const_zero, add_zero]
      _ = ∑ _a₂ ∈ Y₂, D :=
        sum_congr rfl fun a₂ ha₂ ↦ Nat.mul_div_cancel' (hd₂_dvd a₂ ha₂)
      _ = #Y₂ * D := by simp
  have hW_le : ∀ {x : A₀} {a₁ : A₁}, x ∈ X → G₁ x a₁ → W₂ a₁ ≤ W₁ x := by
    intro x a₁ hxX ha₀₁
    let S₂ : Finset A₂ := outNeighbors G₂ a₁
    obtain ⟨f, hf₂, hf₁⟩ := exists_inj_of_hasForwardDiamonds hcomm.2 ha₀₁ S₂
      fun a₂ ha₂ ↦ (mem_outNeighbors_iff (G := G₂)).mp ha₂
    calc
      W₂ a₁ = ∑ a₂ : S₂, D / d₂ a₂.1 := (Finset.sum_coe_sort S₂ fun a₂ ↦ D / d₂ a₂).symm
      _ ≤ ∑ a₂ : S₂, D / d₁ (f a₂) := by
        refine sum_le_sum fun a₂ _ ↦ ?_
        have hfa₁_Y₁ : f a₂ ∈ Y₁ := mem_forwardImage_iff.mpr ⟨x, hxX, hf₁ a₂⟩
        exact Nat.div_le_div_left (hd_mono (hf₂ a₂)) (hd₁_pos (f a₂) hfa₁_Y₁)
      _ = ∑ b ∈ Finset.univ.map f, D / d₁ b :=
        (Finset.sum_map Finset.univ f (fun b ↦ D / d₁ b)).symm
      _ ≤ ∑ b ∈ outNeighbors G₁ x, D / d₁ b := by
        refine Finset.sum_le_sum_of_subset ?_
        intro b hb
        rcases mem_map.mp hb with ⟨a₂, _, rfl⟩
        exact mem_outNeighbors_iff.mpr (hf₁ a₂)
  let B : ℕ := #Y₁ * D + #Y₂ * D
  have hW₁_le_B : ∀ x ∈ X, W₁ x ≤ B := fun x hx ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx).trans (by rw [hsum_W₁]; omega)
  have hW₂_le_B : ∀ a₁ ∈ Y₁, W₂ a₁ ≤ B := fun a₁ ha₁ ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha₁).trans (by rw [hsum_W₂]; omega)
  have hsum_ineq :
      (∑ k ∈ Finset.Icc 1 B, #(Y₁.filter fun a₁ ↦ k ≤ W₂ a₁)) * #X ≤
        #Y₁ * ∑ k ∈ Finset.Icc 1 B, #(X.filter fun x ↦ k ≤ W₁ x) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ card_superlevel_mul_le hmin_sub hW_le k
  rw [sum_card_filter_le_eq_sum Y₁ W₂ B hW₂_le_B,
    sum_card_filter_le_eq_sum X W₁ B hW₁_le_B, hsum_W₁, hsum_W₂] at hsum_ineq
  have hmul_D : #Y₂ * #X * D ≤ #Y₁ ^ 2 * D := by
    calc
      #Y₂ * #X * D = #Y₂ * D * #X := by ring
      _ ≤ #Y₁ * (#Y₁ * D) := hsum_ineq
      _ = #Y₁ ^ 2 * D := by ring
  exact Nat.le_of_mul_le_mul_right hmul_D hD_pos

/-- Plünnecke's magnification inequality for three-layer Plünnecke-commutative graphs. -/
private theorem exists_subset_magnification_le
    [Fintype A₁] [Fintype A₂]
    {G₁ : A₀ → A₁ → Prop} {G₂ : A₁ → A₂ → Prop} [DecidableRel G₁] [DecidableRel G₂]
    (hcomm : IsPlunneckeCommutative G₁ G₂) {X₀ : Finset A₀} (hX₀ : X₀.Nonempty) :
    ∃ X ⊆ X₀, X.Nonempty ∧
      (∀ S ⊆ X₀, #(forwardImage G₁ X) * #S ≤ #(forwardImage G₁ S) * #X) ∧
      #(forwardImage G₂ (forwardImage G₁ X)) * #X ≤ #(forwardImage G₁ X) ^ 2 ∧
      #(forwardImage G₂ (forwardImage G₁ X)) * #X₀ ^ 2 ≤ #X * #(forwardImage G₁ X₀) ^ 2 := by
  classical
  let nonempSubs : Finset (Finset A₀) := X₀.powerset.filter Finset.Nonempty
  have hX₀_mem : X₀ ∈ nonempSubs := by
    simp [nonempSubs, hX₀]
  obtain ⟨X, hX_mem, hX_min⟩ :=
    Finset.exists_min_image nonempSubs
      (fun S ↦ (#(forwardImage G₁ S) : ℚ) / (#S : ℚ)) ⟨X₀, hX₀_mem⟩
  simp only [nonempSubs, mem_filter, mem_powerset] at hX_mem
  obtain ⟨hXX₀, hX_ne⟩ := hX_mem
  have hmin_all : ∀ S ⊆ X₀, #(forwardImage G₁ X) * #S ≤ #(forwardImage G₁ S) * #X := by
    intro S hSX₀
    rcases S.eq_empty_or_nonempty with rfl | hS_ne
    · simp
    · have hS_mem : S ∈ nonempSubs := by
        simp [nonempSubs, hSX₀, hS_ne]
      have hq := hX_min S hS_mem
      have hX_pos : (0 : ℚ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
      have hS_pos : (0 : ℚ) < #S := Nat.cast_pos.mpr hS_ne.card_pos
      have hmul : (#(forwardImage G₁ X) : ℚ) * #S ≤ (#(forwardImage G₁ S) : ℚ) * #X := by
        rwa [div_le_div_iff₀ hX_pos hS_pos] at hq
      exact_mod_cast hmul
  have hmain : #(forwardImage G₂ (forwardImage G₁ X)) * #X ≤ #(forwardImage G₁ X) ^ 2 :=
    card_forwardImage_two_mul_le_sq hcomm fun S hSX ↦ hmin_all S (hSX.trans hXX₀)
  have hX₀_bound :
      #(forwardImage G₂ (forwardImage G₁ X)) * #X₀ ^ 2 ≤ #X * #(forwardImage G₁ X₀) ^ 2 := by
    have hratio : #(forwardImage G₁ X) * #X₀ ≤ #(forwardImage G₁ X₀) * #X :=
      hmin_all X₀ Subset.rfl
    have hsq : (#(forwardImage G₁ X) * #X₀) ^ 2 ≤ (#(forwardImage G₁ X₀) * #X) ^ 2 :=
      Nat.pow_le_pow_left hratio 2
    have hcomb :
        (#(forwardImage G₂ (forwardImage G₁ X)) * #X₀ ^ 2) * #X ≤
          (#X * #(forwardImage G₁ X₀) ^ 2) * #X := by
      calc
        (#(forwardImage G₂ (forwardImage G₁ X)) * #X₀ ^ 2) * #X
          = (#(forwardImage G₂ (forwardImage G₁ X)) * #X) * #X₀ ^ 2 := by ring
        _ ≤ #(forwardImage G₁ X) ^ 2 * #X₀ ^ 2 := Nat.mul_le_mul_right _ hmain
        _ = (#(forwardImage G₁ X) * #X₀) ^ 2 := by ring
        _ ≤ (#(forwardImage G₁ X₀) * #X) ^ 2 := hsq
        _ = (#X * #(forwardImage G₁ X₀) ^ 2) * #X := by ring
    exact Nat.le_of_mul_le_mul_right hcomb hX_ne.card_pos
  exact ⟨X, hXX₀, hX_ne, hmin_all, hmain, hX₀_bound⟩

/-- Ratio form of Plünnecke's three-layer magnification inequality: on any finite
Plünnecke-commutative three-layer graph with nonempty `A₀`, there exists a nonempty `X ⊆ A₀`
with `|G₂(G₁(X))| / |X| ≤ (|A₁| / |A₀|) ^ 2`. -/
private theorem exists_nonempty_magnification_ratio_le
    [Fintype A₀] [Fintype A₁] [Fintype A₂] [Nonempty A₀]
    {G₁ : A₀ → A₁ → Prop} {G₂ : A₁ → A₂ → Prop} [DecidableRel G₁] [DecidableRel G₂]
    (hcomm : IsPlunneckeCommutative G₁ G₂) :
    ∃ X : Finset A₀, X.Nonempty ∧
      (#(forwardImage G₂ (forwardImage G₁ X)) : ℝ) / (#X : ℝ) ≤
        ((Fintype.card A₁ : ℝ) / (Fintype.card A₀ : ℝ)) ^ 2 := by
  obtain ⟨X, _, hX_ne, _, _, hbound⟩ :=
    exists_subset_magnification_le hcomm (X₀ := Finset.univ) Finset.univ_nonempty
  refine ⟨X, hX_ne, ?_⟩
  have himg_le : #(forwardImage G₁ Finset.univ) ≤ Fintype.card A₁ :=
    Finset.card_le_univ _
  have hnat : #(forwardImage G₂ (forwardImage G₁ X)) * (Fintype.card A₀) ^ 2 ≤
      #X * (Fintype.card A₁) ^ 2 := by
    calc
      #(forwardImage G₂ (forwardImage G₁ X)) * (Fintype.card A₀) ^ 2
        = #(forwardImage G₂ (forwardImage G₁ X)) * #(Finset.univ : Finset A₀) ^ 2 := by
          rw [Finset.card_univ]
      _ ≤ #X * #(forwardImage G₁ Finset.univ) ^ 2 := hbound
      _ ≤ #X * (Fintype.card A₁) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left himg_le 2)
  have hreal : (#(forwardImage G₂ (forwardImage G₁ X)) : ℝ) * (Fintype.card A₀ : ℝ) ^ 2 ≤
      (#X : ℝ) * (Fintype.card A₁ : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hX_pos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX_ne.card_pos
  have hA₀_pos : (0 : ℝ) < Fintype.card A₀ := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_pow, div_le_div_iff₀ hX_pos (pow_pos hA₀_pos 2), mul_comm ((Fintype.card A₁ : ℝ) ^ 2)]
  exact hreal

end ThreeLayerMagnification

/-! ### Restriction and three-layer weighted cut pushing -/

/-- Subgraph restriction of `IsPlunneckeCommutative` when `M` contains all two-step paths
between `X ⊆ A₀` and `Z ⊆ A₂`. -/
theorem isPlunneckeCommutative_restrict
    {A₀ A₁ A₂ : Type*} {G₁ : A₀ → A₁ → Prop} {G₂ : A₁ → A₂ → Prop}
    (hcomm : IsPlunneckeCommutative G₁ G₂)
    {X : Set A₀} {M : Set A₁} {Z : Set A₂}
    (hM : ∀ x ∈ X, ∀ m : A₁, ∀ z ∈ Z, G₁ x m → G₂ m z → m ∈ M) :
    IsPlunneckeCommutative
      (fun (x : X) (m : M) ↦ G₁ x.1 m.1) (fun (m : M) (z : Z) ↦ G₂ m.1 z.1) := by
  refine ⟨?_, ?_⟩
  · intro m z hmz n x hinj hx
    have hinj' : Function.Injective (fun i ↦ (x i).1) :=
      fun i j hij ↦ hinj (Subtype.ext hij)
    obtain ⟨b, hb_inj, hb₁, hb₂⟩ := hcomm.1 hmz n (fun i ↦ (x i).1) hinj' hx
    refine ⟨fun i ↦ ⟨b i, hM _ (x i).2 _ _ z.2 (hb₁ i) (hb₂ i)⟩, ?_, hb₁, hb₂⟩
    intro i j hij
    exact hb_inj (congrArg Subtype.val hij)
  · intro m x hxm n z hinj hz
    have hinj' : Function.Injective (fun i ↦ (z i).1) :=
      fun i j hij ↦ hinj (Subtype.ext hij)
    obtain ⟨b, hb_inj, hb₂, hb₁⟩ := hcomm.2 hxm n (fun i ↦ (z i).1) hinj' hz
    refine ⟨fun i ↦ ⟨b i, hM _ x.2 _ _ (z i).2 (hb₁ i) (hb₂ i)⟩, ?_, hb₂, hb₁⟩
    intro i j hij
    exact hb_inj (congrArg Subtype.val hij)

/-- **3-Layer Commutative Cut-Pushing Lemma**: in any finite Plünnecke-commutative 3-layer graph
`(A₀, A₁, A₂)`, for any coprime positive integers `p, q > #A₁` and any 2-step path
`a₀ → a₁ → a₂`, there exist subsets `R ⊆ A₀` and `Z₁ ⊆ A₂` separating `A₀` from `A₂`
with `p ^ 2 * #R + q ^ 2 * #Z₁ < p * q * #A₁`. -/
theorem exists_cut_push_three_layer
    {A₀ A₁ A₂ : Type*} [Finite A₀] [Fintype A₁] [Finite A₂]
    {G₁ : A₀ → A₁ → Prop} {G₂ : A₁ → A₂ → Prop}
    (hcomm : IsPlunneckeCommutative G₁ G₂)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hp_coprime : Nat.Coprime p q)
    (hp_gt : Fintype.card A₁ < p)
    (hq_gt : Fintype.card A₁ < q)
    (hne_path : ∃ a₀ : A₀, ∃ a₁ : A₁, ∃ a₂ : A₂, G₁ a₀ a₁ ∧ G₂ a₁ a₂) :
    ∃ (R : Finset A₀) (Z₁ : Finset A₂),
      (∀ a₀ a₁ a₂, G₁ a₀ a₁ → G₂ a₁ a₂ → a₀ ∈ R ∨ a₂ ∈ Z₁) ∧
      p ^ 2 * R.card + q ^ 2 * Z₁.card < p * q * Fintype.card A₁ := by
  classical
  have : Fintype A₀ := Fintype.ofFinite A₀
  have : Fintype A₂ := Fintype.ofFinite A₂
  let img₂ : Finset A₀ → Finset A₂ :=
    fun T ↦ forwardImage G₂ (forwardImage G₁ T)
  let cost : Finset A₀ → ℕ := fun T ↦ p ^ 2 * (Finset.univ \ T).card + q ^ 2 * (img₂ T).card
  obtain ⟨T, -, hT_min⟩ := Finset.exists_min_image (Finset.univ : Finset A₀).powerset cost
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  let R : Finset A₀ := Finset.univ \ T
  let Z₁ : Finset A₂ := img₂ T
  let Z' : Finset A₂ := Finset.univ \ Z₁
  let M₁ : Finset A₁ := forwardImage G₁ T
  let M₂ : Finset A₁ := Finset.univ.filter fun m ↦ ∃ z ∈ Z', G₂ m z
  have hdisj : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    obtain ⟨t, ht, htm⟩ := mem_forwardImage_iff.mp hm₁
    obtain ⟨z, hz, hmz⟩ := (Finset.mem_filter.mp hm₂).2
    have hz_in : z ∈ Z₁ := mem_forwardImage_iff.mpr
      ⟨m, mem_forwardImage_iff.mpr ⟨t, ht, htm⟩, hmz⟩
    exact (Finset.mem_sdiff.mp hz).2 hz_in
  have hM_sum : M₁.card + M₂.card ≤ Fintype.card A₁ := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsep : ∀ a₀ a₁ a₂, G₁ a₀ a₁ → G₂ a₁ a₂ → a₀ ∈ R ∨ a₂ ∈ Z₁ := by
    intro a₀ a₁ a₂ h₁ h₂
    by_cases ha₀ : a₀ ∈ T
    · right
      exact mem_forwardImage_iff.mpr
        ⟨a₁, mem_forwardImage_iff.mpr ⟨a₀, ha₀, h₁⟩, h₂⟩
    · left
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha₀⟩
  have hR_bound : p ^ 2 * R.card ≤ p * q * M₂.card ∧
      (R.Nonempty → p ^ 2 * R.card < p * q * M₂.card) := by
    rcases R.eq_empty_or_nonempty with hR_emp | hR_ne
    · simp [hR_emp]
    · have : Nonempty R := hR_ne.to_subtype
      have hcommR : IsPlunneckeCommutative
          (fun (x : R) (m : M₂) ↦ G₁ x.1 m.1) (fun (m : M₂) (z : Z') ↦ G₂ m.1 z.1) :=
        isPlunneckeCommutative_restrict hcomm fun x _ m z hz _ hmz ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hmz⟩
      obtain ⟨S, hS_ne, hS_ratio⟩ := exists_nonempty_magnification_ratio_le hcommR
      let S₀ : Finset A₀ := S.image Subtype.val
      have hS₀_card : S₀.card = S.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hS₀_sub_R : S₀ ⊆ R := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact y.2
      have hmin_S : cost T ≤ cost (T ∪ S₀) :=
        hT_min (T ∪ S₀) (Finset.mem_powerset.mpr (Finset.subset_univ _))
      have hsdiff_eq : Finset.univ \ (T ∪ S₀) = R \ S₀ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, R]
        tauto
      have himg_union : img₂ (T ∪ S₀) = Z₁ ∪ img₂ S₀ := by
        ext z
        simp only [img₂, mem_forwardImage_iff, Finset.mem_union, Z₁]
        constructor
        · rintro ⟨m, ⟨a, haT | haS, ham⟩, hmz⟩
          · exact Or.inl ⟨m, ⟨a, haT, ham⟩, hmz⟩
          · exact Or.inr ⟨m, ⟨a, haS, ham⟩, hmz⟩
        · rintro (⟨m, ⟨a, haT, ham⟩, hmz⟩ | ⟨m, ⟨a, haS, ham⟩, hmz⟩)
          · exact ⟨m, ⟨a, Or.inl haT, ham⟩, hmz⟩
          · exact ⟨m, ⟨a, Or.inr haS, ham⟩, hmz⟩
      have hsdiff_card : (Finset.univ \ (T ∪ S₀)).card + S₀.card = R.card := by
        rw [hsdiff_eq]
        exact Finset.card_sdiff_add_card_eq_card hS₀_sub_R
      have himg_card : (img₂ (T ∪ S₀)).card = Z₁.card + (img₂ S₀ \ Z₁).card := by
        rw [himg_union, Finset.union_sdiff_self_eq_union.symm, Finset.card_union_of_disjoint]
        exact disjoint_sdiff_self_right
      have hnat_R : p ^ 2 * S.card ≤ q ^ 2 * (img₂ S₀ \ Z₁).card := by
        have h1 : p ^ 2 * R.card + q ^ 2 * Z₁.card ≤
            p ^ 2 * (Finset.univ \ (T ∪ S₀)).card + q ^ 2 * (Z₁.card + (img₂ S₀ \ Z₁).card) := by
          simpa [cost, R, Z₁, himg_card] using hmin_S
        have h2 : p ^ 2 * R.card = p ^ 2 * (Finset.univ \ (T ∪ S₀)).card + p ^ 2 * S.card := by
          rw [← hS₀_card, ← Nat.mul_add, hsdiff_card]
        zify at h1 h2 ⊢
        linarith
      let imgR := forwardImage (fun (m : M₂) (z : Z') ↦ G₂ m.1 z.1)
        (forwardImage (fun (x : R) (m : M₂) ↦ G₁ x.1 m.1) S)
      have himgR_eq : (img₂ S₀ \ Z₁).card = imgR.card := by
        have himg_eq : imgR.image Subtype.val = img₂ S₀ \ Z₁ := by
          ext z
          simp only [Finset.mem_image, imgR, mem_forwardImage_iff, Finset.mem_sdiff,
            img₂, S₀]
          constructor
          · rintro ⟨z', ⟨m, ⟨x, hxS, hxm⟩, hmz⟩, rfl⟩
            have hz'_not : (z' : A₂) ∉ Z₁ := (Finset.mem_sdiff.mp z'.2).2
            exact ⟨⟨m.1, ⟨x.1, ⟨x, hxS, rfl⟩, hxm⟩, hmz⟩, hz'_not⟩
          · rintro ⟨⟨m, ⟨a, ⟨x, hxS, rfl⟩, ham⟩, hmz⟩, hzZ₁⟩
            have hzZ' : z ∈ Z' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzZ₁⟩
            have hmM₂ : m ∈ M₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzZ', hmz⟩
            exact ⟨⟨z, hzZ'⟩, ⟨⟨m, hmM₂⟩, ⟨x, hxS, ham⟩, hmz⟩, rfl⟩
        rw [← himg_eq, Finset.card_image_of_injective _ Subtype.val_injective]
      have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hR_pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr hR_ne.card_pos
      have h_ineq1 : ((p : ℝ) / q) ^ 2 ≤ (imgR.card : ℝ) / S.card := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hq_pos 2) hS_pos]
        have hnat' : p ^ 2 * S.card ≤ imgR.card * q ^ 2 := by
          rw [mul_comm imgR.card, ← himgR_eq]
          exact hnat_R
        exact_mod_cast hnat'
      have h_ineq2 : (imgR.card : ℝ) / S.card ≤ ((M₂.card : ℝ) / R.card) ^ 2 := by
        simpa [imgR, Fintype.card_coe] using hS_ratio
      have h_sq_le : ((p : ℝ) / q) ^ 2 ≤ ((M₂.card : ℝ) / R.card) ^ 2 := h_ineq1.trans h_ineq2
      have h_le_real : (p : ℝ) / q ≤ (M₂.card : ℝ) / R.card := by
        nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) q),
          div_nonneg (Nat.cast_nonneg (α := ℝ) M₂.card) (Nat.cast_nonneg (α := ℝ) R.card)]
      have h_le_nat : p * R.card ≤ q * M₂.card := by
        have h1 : (p : ℝ) * R.card ≤ M₂.card * q := (div_le_div_iff₀ hq_pos hR_pos).mp h_le_real
        rw [mul_comm (M₂.card : ℝ) q] at h1
        exact_mod_cast h1
      have h_lt_nat : p * R.card < q * M₂.card := by
        refine lt_of_le_of_ne h_le_nat fun heq ↦ ?_
        have hdvd : p ∣ M₂.card := hp_coprime.dvd_of_dvd_mul_left ⟨R.card, heq.symm⟩
        have hM₂_lt : M₂.card < p := lt_of_le_of_lt (Finset.card_le_univ _) hp_gt
        have hM₂_zero : M₂.card = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hM₂_lt
        rw [hM₂_zero, mul_zero] at heq
        have : 0 < p * R.card := Nat.mul_pos hp hR_ne.card_pos
        omega
      refine ⟨?_, fun _ ↦ ?_⟩
      · calc p ^ 2 * R.card = p * (p * R.card) := by ring
          _ ≤ p * (q * M₂.card) := Nat.mul_le_mul_left p h_le_nat
          _ = p * q * M₂.card := by ring
      · calc p ^ 2 * R.card = p * (p * R.card) := by ring
          _ < p * (q * M₂.card) := Nat.mul_lt_mul_of_pos_left h_lt_nat hp
          _ = p * q * M₂.card := by ring
  have hZ_bound : q ^ 2 * Z₁.card ≤ p * q * M₁.card ∧
      (Z₁.Nonempty → q ^ 2 * Z₁.card < p * q * M₁.card) := by
    rcases Z₁.eq_empty_or_nonempty with hZ_emp | hZ_ne
    · simp [hZ_emp]
    · have : Nonempty Z₁ := hZ_ne.to_subtype
      have hcommZ : IsPlunneckeCommutative
          (fun (z : Z₁) (m : M₁) ↦ G₂ m.1 z.1) (fun (m : M₁) (t : T) ↦ G₁ t.1 m.1) :=
        isPlunneckeCommutative_restrict hcomm.symm fun _ _ m t ht _ htm ↦
          mem_forwardImage_iff.mpr ⟨t, ht, htm⟩
      obtain ⟨W, hW_ne, hW_ratio⟩ := exists_nonempty_magnification_ratio_le hcommZ
      let imgW := forwardImage (fun (m : M₁) (t : T) ↦ G₁ t.1 m.1)
        (forwardImage (fun (z : Z₁) (m : M₁) ↦ G₂ m.1 z.1) W)
      let W₂ : Finset A₂ := W.image Subtype.val
      let T_W : Finset A₀ := imgW.image Subtype.val
      have hW₂_card : W₂.card = W.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hT_W_card : T_W.card = imgW.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hW₂_sub : W₂ ⊆ Z₁ := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
        exact y.2
      have hT_W_sub : T_W ⊆ T := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨y, _, rfl⟩
        exact y.2
      have hmin_W : cost T ≤ cost (T \ T_W) :=
        hT_min (T \ T_W) (Finset.mem_powerset.mpr (Finset.subset_univ _))
      have hsdiff_W : Finset.univ \ (T \ T_W) = R ∪ T_W := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, R]
        by_cases hx : x ∈ T
        · simp [hx]
        · have hx' : x ∉ T_W := fun h ↦ hx (hT_W_sub h)
          simp [hx, hx']
      have hR_disj_TW : Disjoint R T_W := by
        rw [Finset.disjoint_left]
        intro x hxR hxT
        exact (Finset.mem_sdiff.mp hxR).2 (hT_W_sub hxT)
      have hsdiff_W_card : (Finset.univ \ (T \ T_W)).card = R.card + T_W.card := by
        rw [hsdiff_W, Finset.card_union_of_disjoint hR_disj_TW]
      have himg_W_sub : img₂ (T \ T_W) ⊆ Z₁ \ W₂ := by
        intro z hz
        obtain ⟨m, hm_fwd, hmz⟩ := mem_forwardImage_iff.mp hz
        obtain ⟨t, ht, htm⟩ := mem_forwardImage_iff.mp hm_fwd
        obtain ⟨htT, htTW⟩ := Finset.mem_sdiff.mp ht
        have hzZ₁ : z ∈ Z₁ := mem_forwardImage_iff.mpr
          ⟨m, mem_forwardImage_iff.mpr ⟨t, htT, htm⟩, hmz⟩
        refine Finset.mem_sdiff.mpr ⟨hzZ₁, fun hzW₂ ↦ htTW ?_⟩
        rcases Finset.mem_image.mp hzW₂ with ⟨w, hwW, hw_eq⟩
        have hmM₁ : m ∈ M₁ := mem_forwardImage_iff.mpr ⟨t, htT, htm⟩
        have ht_imgW : ⟨t, htT⟩ ∈ imgW := mem_forwardImage_iff.mpr
          ⟨⟨m, hmM₁⟩, mem_forwardImage_iff.mpr ⟨w, hwW, by simpa [hw_eq] using hmz⟩, htm⟩
        exact Finset.mem_image.mpr ⟨⟨t, htT⟩, ht_imgW, rfl⟩
      have himg_W_card : (img₂ (T \ T_W)).card ≤ Z₁.card - W₂.card := by
        rw [← Finset.card_sdiff_of_subset hW₂_sub]
        exact Finset.card_le_card himg_W_sub
      have hW₂_le : W₂.card ≤ Z₁.card := Finset.card_le_card hW₂_sub
      have hnat_Z : q ^ 2 * W.card ≤ p ^ 2 * imgW.card := by
        have h1 : p ^ 2 * R.card + q ^ 2 * Z₁.card ≤
            p ^ 2 * (R.card + T_W.card) + q ^ 2 * (Z₁.card - W₂.card) := by
          calc p ^ 2 * R.card + q ^ 2 * Z₁.card = cost T := rfl
            _ ≤ cost (T \ T_W) := hmin_W
            _ = p ^ 2 * (Finset.univ \ (T \ T_W)).card + q ^ 2 * (img₂ (T \ T_W)).card := rfl
            _ ≤ p ^ 2 * (R.card + T_W.card) + q ^ 2 * (Z₁.card - W₂.card) := by
              rw [hsdiff_W_card]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ himg_W_card) _
        have h2 : q ^ 2 * (Z₁.card - W₂.card) + q ^ 2 * W₂.card = q ^ 2 * Z₁.card := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hW₂_le]
        rw [← hW₂_card, ← hT_W_card]
        zify at h1 h2 ⊢
        linarith
      have hW_pos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW_ne.card_pos
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hZ_pos : (0 : ℝ) < Z₁.card := Nat.cast_pos.mpr hZ_ne.card_pos
      have h_ineq1 : ((q : ℝ) / p) ^ 2 ≤ (imgW.card : ℝ) / W.card := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hp_pos 2) hW_pos]
        have hnat' : q ^ 2 * W.card ≤ imgW.card * p ^ 2 := by
          rw [mul_comm imgW.card]
          exact hnat_Z
        exact_mod_cast hnat'
      have h_ineq2 : (imgW.card : ℝ) / W.card ≤ ((M₁.card : ℝ) / Z₁.card) ^ 2 := by
        simpa [imgW, Fintype.card_coe] using hW_ratio
      have h_sq_le : ((q : ℝ) / p) ^ 2 ≤ ((M₁.card : ℝ) / Z₁.card) ^ 2 := h_ineq1.trans h_ineq2
      have h_le_real : (q : ℝ) / p ≤ (M₁.card : ℝ) / Z₁.card := by
        nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) p),
          div_nonneg (Nat.cast_nonneg (α := ℝ) M₁.card) (Nat.cast_nonneg (α := ℝ) Z₁.card)]
      have h_le_nat : q * Z₁.card ≤ p * M₁.card := by
        have h1 : (q : ℝ) * Z₁.card ≤ M₁.card * p := (div_le_div_iff₀ hp_pos hZ_pos).mp h_le_real
        rw [mul_comm (M₁.card : ℝ) p] at h1
        exact_mod_cast h1
      have h_lt_nat : q * Z₁.card < p * M₁.card := by
        refine lt_of_le_of_ne h_le_nat fun heq ↦ ?_
        have hdvd : q ∣ M₁.card := hp_coprime.symm.dvd_of_dvd_mul_left ⟨Z₁.card, heq.symm⟩
        have hM₁_lt : M₁.card < q := lt_of_le_of_lt (Finset.card_le_univ _) hq_gt
        have hM₁_zero : M₁.card = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hM₁_lt
        rw [hM₁_zero, mul_zero] at heq
        have : 0 < q * Z₁.card := Nat.mul_pos hq hZ_ne.card_pos
        omega
      refine ⟨?_, fun _ ↦ ?_⟩
      · calc q ^ 2 * Z₁.card = q * (q * Z₁.card) := by ring
          _ ≤ q * (p * M₁.card) := Nat.mul_le_mul_left q h_le_nat
          _ = p * q * M₁.card := by ring
      · calc q ^ 2 * Z₁.card = q * (q * Z₁.card) := by ring
          _ < q * (p * M₁.card) := Nat.mul_lt_mul_of_pos_left h_lt_nat hq
          _ = p * q * M₁.card := by ring
  obtain ⟨a₀, a₁, a₂, h₁, h₂⟩ := hne_path
  have hstrict_sum : p ^ 2 * R.card + q ^ 2 * Z₁.card < p * q * (M₁.card + M₂.card) := by
    rcases hsep a₀ a₁ a₂ h₁ h₂ with ha₀R | ha₂Z₁
    · have hlt := hR_bound.2 ⟨a₀, ha₀R⟩
      have hle := hZ_bound.1
      rw [mul_add]
      omega
    · have hle := hR_bound.1
      have hlt := hZ_bound.2 ⟨a₂, ha₂Z₁⟩
      rw [mul_add]
      omega
  refine ⟨R, Z₁, hsep, ?_⟩
  exact lt_of_lt_of_le hstrict_sum (Nat.mul_le_mul_left _ hM_sum)

end Papers.arxiv_1309_2191
