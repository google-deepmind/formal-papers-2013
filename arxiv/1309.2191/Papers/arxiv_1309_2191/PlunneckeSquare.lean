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

public import Papers.arxiv_1309_2191.AdditionGraph
public import Papers.arxiv_1309_2191.TopLevelMag
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plünnecke-Type Inequalities for Square Commutative Hypercube Graphs (Theorem 5.15, Claim 5.16)

This module formalizes Section 5.3 of `main.tex`
(`arXiv:1309.2191v3`):

* Iterated `(n + 1)`-fold hypercube powers `G^⊗(n+1)`, their square commutativity, `β_i`, and
  top-level magnification `μ_h(G^⊗(n+1)) = μ_h(G)^(n+1)` via Lemma 5.13.
* Claim 5.16 / Eq. (5.1): `μ_h(G) ≤ (max_i β_i(Z))^h` via the tensor product trick (`n → ∞`).
* Theorem 5.15: `μ_h(G) ≤ ∏_i β_i(Z)` and `μ_h(G) ≤ (μ_1(G) / h)^h` for every
  square commutative `Q_h`-hypercube graph `G` (`1 ≤ h`).

## Main declarations

* `Papers.«arxiv-1309.2191».HypercubeGraph.pow`: iterated `(n + 1)`-fold hypercube product
  (`n + 1 ≥ 1`).
* `Papers.«arxiv-1309.2191».HypercubeGraph.magRatio_top_le_max_betaSingle_pow`:
  Claim 5.16 / Eq. (5.1).
* `Papers.«arxiv-1309.2191».HypercubeGraph.magRatio_top_le_prod_betaSingle`:
  Theorem 5.15 (product bound).
* `Papers.«arxiv-1309.2191».HypercubeGraph.magRatio_top_le_magRatio_one_div_pow`:
  Theorem 5.15 (`(μ_1(G) / h)^h` bound).

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 5.3:
  Theorem 5.15 (`main.tex:665–734`) and Claim 5.16 / Eq. (5.1) (`main.tex:685–702`).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1309_2191

namespace HypercubeGraph

universe u

/-! ### Iterated hypercube powers `G^⊗(n+1)` and Claim 5.16 -/

/-- `pow G n` is the `(n + 1)`-fold hypercube product `G ⊗ ... ⊗ G` (`n + 1 ≥ 1` factors). -/
def pow {h : ℕ} (G : HypercubeGraph.{u} h) : ℕ → HypercubeGraph.{u} h
  | 0 => G
  | n + 1 => (G.pow n).prod G

/-- Definitional base case for `HypercubeGraph.pow`. -/
@[simp]
theorem pow_zero {h : ℕ} (G : HypercubeGraph.{u} h) : G.pow 0 = G :=
  rfl

/-- Definitional successor case for `HypercubeGraph.pow`. -/
@[simp]
theorem pow_succ_eq {h : ℕ} (G : HypercubeGraph.{u} h) (n : ℕ) :
    G.pow (n + 1) = (G.pow n).prod G :=
  rfl

/-- `pow G n` inherits square commutativity from `G` (Lemma 5.9). -/
theorem IsSquareCommutative.pow {h : ℕ} {G : HypercubeGraph.{u} h}
    (hsq : G.IsSquareCommutative) (n : ℕ) :
    (G.pow n).IsSquareCommutative := by
  induction n with
  | zero => exact hsq
  | succ k ih => exact ih.prod hsq

/-- Top-level magnification of the `(n + 1)`-fold hypercube power:
`μ_h(G^⊗(n + 1)) = μ_h(G) ^ (n + 1)`. -/
theorem magRatio_top_pow {h : ℕ} {G : HypercubeGraph.{u} h}
    (hsq : G.IsSquareCommutative) (n : ℕ) :
    (G.pow n).toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ =
      G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    change ((G.pow k).prod G).toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ = _
    rw [magRatio_top_prod (G.pow k) G (hsq.pow k) hsq, ih, pow_succ]
    rfl

/-- Iterated layer-0 power subset `Z^(n+1) ⊆ V_0(G^⊗(n+1))`. -/
noncomputable def powLayerZero {h : ℕ} {G : HypercubeGraph.{u} h}
    (Z : Finset G.V) : (n : ℕ) → Finset (G.pow n).V
  | 0 => Z
  | n + 1 => prodLayerZero (powLayerZero Z n) Z

/-- Base case for `powLayerZero`. -/
@[simp]
theorem powLayerZero_zero {h : ℕ} {G : HypercubeGraph.{u} h} (Z : Finset G.V) :
    powLayerZero Z 0 = Z :=
  rfl

/-- Successor case for `powLayerZero`. -/
@[simp]
theorem powLayerZero_succ {h : ℕ} {G : HypercubeGraph.{u} h} (Z : Finset G.V) (n : ℕ) :
    powLayerZero Z (n + 1) = prodLayerZero (powLayerZero Z n) Z :=
  rfl

/-- If `Z ⊆ V_0(G)`, then `powLayerZero Z n ⊆ V_0(G.pow n)`. -/
theorem powLayerZero_subset {h : ℕ} {G : HypercubeGraph.{u} h} {Z : Finset G.V}
    (hZ : Z ⊆ G.toLayeredGraph.layerSet 0) :
    ∀ n : ℕ, powLayerZero Z n ⊆ (G.pow n).toLayeredGraph.layerSet 0
  | 0 => hZ
  | _ + 1 => prodLayerZero_subset _ _

/-- If `Z ⊆ V_0(G)` is nonempty, then `powLayerZero Z n` is nonempty. -/
theorem powLayerZero_nonempty {h : ℕ} {G : HypercubeGraph.{u} h} {Z : Finset G.V}
    (hZ_ne : Z.Nonempty) (hZ : Z ⊆ G.toLayeredGraph.layerSet 0) :
    ∀ n : ℕ, (powLayerZero Z n).Nonempty
  | 0 => hZ_ne
  | n + 1 =>
    prodLayerZero_nonempty (powLayerZero_nonempty hZ_ne hZ n) hZ_ne
      (powLayerZero_subset hZ n) hZ

/-- `β_i(Z^(n+1)) = β_i(Z)^(n+1)` by induction on `n` via Lemma 5.12. -/
theorem betaSingle_pow {h : ℕ} (G : HypercubeGraph.{u} h) (i : Fin h)
    {Z : Finset G.V} (hZ : Z ⊆ G.toLayeredGraph.layerSet 0) (n : ℕ) :
    (G.pow n).betaSingle i (powLayerZero Z n) = G.betaSingle i Z ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    change ((G.pow k).prod G).betaSingle i (prodLayerZero (powLayerZero Z k) Z) =
      G.betaSingle i Z ^ (k + 1 + 1)
    rw [betaSingle_prod (G.pow k) G i (powLayerZero_subset hZ k) hZ, ih, pow_succ]
    rfl

/-- **Claim 5.16** (Eq. (5.1), `main.tex:685–702`): for any square commutative `Q_h`-hypercube
graph (`1 ≤ h`) and nonempty `Z ⊆ V_0(G)`, `μ_h(G) ≤ (max_i β_i(Z))^h`. -/
theorem magRatio_top_le_max_betaSingle_pow {h : ℕ} (hh : 1 ≤ h) (G : HypercubeGraph.{u} h)
    (hsq : G.IsSquareCommutative) {Z : Finset G.V} (hZ_ne : Z.Nonempty)
    (hZ_sub : Z ⊆ G.toLayeredGraph.layerSet 0) :
    G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ≤
      (Finset.univ.sup' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ (fun i : Fin h ↦ G.betaSingle i Z)) ^ h := by
  have huniv_ne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' huniv_ne fun i : Fin h ↦ G.betaSingle i Z
  have hM_nonneg : 0 ≤ M :=
    (G.betaSingle_nonneg ⟨0, hh⟩ Z).trans
      (Finset.le_sup' (fun i : Fin h ↦ G.betaSingle i Z) (b := (⟨0, hh⟩ : Fin h))
        (Finset.mem_univ (⟨0, hh⟩ : Fin h)))
  have hpow_bound : ∀ n : ℕ,
      G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ^ (n + 1) ≤
        (h : ℝ) ^ h * (M ^ h) ^ (n + 1) := by
    intro n
    have hZn_ne : (powLayerZero Z n).Nonempty := powLayerZero_nonempty hZ_ne hZ_sub n
    have hZn_sub : powLayerZero Z n ⊆ (G.pow n).toLayeredGraph.layerSet 0 :=
      powLayerZero_subset hZ_sub n
    have hGn_sq : (G.pow n).IsSquareCommutative := hsq.pow n
    have h1 := magRatio_top_pow hsq n
    have h2 := (G.pow n).toLayeredGraph.magRatio_top_le_pow hh hGn_sq.isCommutative
    have h3 := magRatio_one_le_sum_betaSingle hh (G.pow n) hZn_ne hZn_sub
    have h3_pow : (G.pow n).toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ ^ h ≤
        (∑ i : Fin h, (G.pow n).betaSingle i (powLayerZero Z n)) ^ h :=
      pow_le_pow_left₀ ((G.pow n).toLayeredGraph.magRatio_nonneg _) h3 h
    have hsum_le : ∑ i : Fin h, (G.pow n).betaSingle i (powLayerZero Z n) ≤
        (h : ℝ) * M ^ (n + 1) := by
      calc ∑ i : Fin h, (G.pow n).betaSingle i (powLayerZero Z n)
          = ∑ i : Fin h, G.betaSingle i Z ^ (n + 1) :=
            Finset.sum_congr rfl fun i _ ↦ G.betaSingle_pow i hZ_sub n
        _ ≤ ∑ _ : Fin h, M ^ (n + 1) :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (G.betaSingle_nonneg i Z)
              (Finset.le_sup' (fun j : Fin h ↦ G.betaSingle j Z) (b := i) (Finset.mem_univ i))
              (n + 1)
        _ = (h : ℝ) * M ^ (n + 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have h4 : (∑ i : Fin h, (G.pow n).betaSingle i (powLayerZero Z n)) ^ h ≤
        ((h : ℝ) * M ^ (n + 1)) ^ h :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ (G.pow n).betaSingle_nonneg i _) hsum_le h
    calc G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ^ (n + 1)
        = (G.pow n).toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ := h1.symm
      _ ≤ (G.pow n).toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ ^ h := h2
      _ ≤ (∑ i : Fin h, (G.pow n).betaSingle i (powLayerZero Z n)) ^ h := h3_pow
      _ ≤ ((h : ℝ) * M ^ (n + 1)) ^ h := h4
      _ = (h : ℝ) ^ h * (M ^ h) ^ (n + 1) := by ring
  by_cases hM0 : M ^ h = 0
  · have h_zero : G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ^ 1 ≤ 0 := by
      simpa [hM0] using hpow_bound 0
    have h_le : G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ≤ 0 := by simpa using h_zero
    exact h_le.trans (pow_nonneg hM_nonneg h)
  · have hM_pos : 0 < M ^ h := lt_of_le_of_ne (pow_nonneg hM_nonneg h) (Ne.symm hM0)
    by_contra hgt
    push Not at hgt
    have hratio_gt : 1 < G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ / M ^ h :=
      (one_lt_div hM_pos).mpr hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((h : ℝ) ^ h) hratio_gt
    have h_bound_n : (G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ / M ^ h) ^ (n + 1) ≤
        (h : ℝ) ^ h := by
      rw [div_pow, div_le_iff₀ (pow_pos hM_pos (n + 1))]
      exact hpow_bound n
    have h_mono : (G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ / M ^ h) ^ n <
        (G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ / M ^ h) ^ (n + 1) :=
      pow_lt_pow_right₀ hratio_gt (Nat.lt_succ_self n)
    linarith

/-! ### Theorem 5.15 (`main.tex:665–734`) -/

private theorem mem_sum_finset_iff {α ι : Type*} [AddCommMonoid α] [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (a : α) :
    a ∈ s.sum f ↔ ∃ g : ι → α, (∀ i ∈ s, g i ∈ f i) ∧ s.sum g = a := by
  classical
  induction s using Finset.induction generalizing a with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, false_implies, implies_true, true_and,
      exists_const]
    change a ∈ ({(0 : α)} : Finset α) ↔ 0 = a
    simp [eq_comm]
  | insert i s hi ih =>
    have h1 : (insert i s).sum f = f i + s.sum f := Finset.sum_insert hi
    have h2 : ∀ g : ι → α, (insert i s).sum g = g i + s.sum g := fun g ↦ Finset.sum_insert hi
    rw [h1, Finset.mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (ih y).mp hy
      refine ⟨fun j ↦ if j = i then x else g j, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simp [hx]
        · have hjne : j ≠ i := fun h ↦ hi (h ▸ hjs)
          simp [hjne, hg j hjs]
      · rw [h2]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjne : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [hjne]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g i, hg i (Finset.mem_insert_self i s), s.sum g, ?_, (h2 g).symm⟩
      exact (ih (s.sum g)).mpr ⟨g, fun j hj ↦ hg j (Finset.mem_insert_of_mem hj), rfl⟩

/-- Auxiliary finite coordinate generator sets in `Fin h → ℤ`: `coordGen h n i` maps `t ∈ [1..n i]`
to `Pi.single i t`, which has cardinality `n i`, while the Minkowski sum over `Fin h` has
cardinality `∏ i, n i`. -/
private noncomputable def coordGen (h : ℕ) (n : Fin h → ℕ) (i : Fin h) : Finset (Fin h → ℤ) := by
  classical exact (Finset.Icc (1 : ℤ) (n i)).image (Pi.single i)

private theorem card_coordGen {h : ℕ} (n : Fin h → ℕ) (i : Fin h) :
    (coordGen h n i).card = n i := by
  classical
  rw [coordGen, Finset.card_image_of_injective _ (Pi.single_injective i), Int.card_Icc]
  omega

private theorem sum_coordGen_eq_card {h : ℕ} (n : Fin h → ℕ) :
    (Finset.univ.sum fun i : Fin h ↦ coordGen h n i).card = ∏ i : Fin h, n i := by
  classical
  let box : Finset (Fin h → ℤ) :=
    Fintype.piFinset fun i ↦ Finset.Icc (1 : ℤ) (n i)
  have heq : (Finset.univ.sum fun i : Fin h ↦ coordGen h n i) = box := by
    ext f
    rw [mem_sum_finset_iff]
    constructor
    · rintro ⟨c, hc, hcf⟩
      have hc_mem : ∀ i : Fin h, c i ∈ coordGen h n i := fun i ↦ hc i (Finset.mem_univ i)
      choose t ht using fun i ↦ Finset.mem_image.mp (hc_mem i)
      refine Fintype.mem_piFinset.mpr fun i ↦ ?_
      have hfi : f i = ∑ j : Fin h, Pi.single j (t j) i := by
        rw [← hcf, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact congrArg (fun g : Fin h → ℤ ↦ g i) (ht j).2.symm
      rw [hfi, Finset.sum_eq_single i]
      · simp [(ht i).1]
      · intro j _ hji
        simp [hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨fun i ↦ Pi.single i (f i), ?_, ?_⟩
      · intro i _
        rw [coordGen]
        exact Finset.mem_image.mpr ⟨f i, hf i, rfl⟩
      · ext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji.symm]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
  rw [heq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  omega

/-- Top-level magnification ratio of `additionGraph ({0} : Finset (Fin h → ℤ)) (coordGen h n)` is
`∏ i, n i`. -/
private theorem magRatio_top_additionGraph_coordGen {h : ℕ} (n : Fin h → ℕ) :
    (additionGraph ({(0 : Fin h → ℤ)} : Finset (Fin h → ℤ)) (coordGen h n)).toLayeredGraph.magRatio
        ⟨h, Nat.lt_succ_self h⟩ = ∏ i : Fin h, (n i : ℝ) := by
  classical
  let A : Finset (Fin h → ℤ) := {(0 : Fin h → ℤ)}
  let B := coordGen h n
  let G := additionGraph A B
  let u₀ : G.V := additionGraphZero A B (Finset.mem_singleton_self 0)
  have hV0_eq : G.toLayeredGraph.layerSet 0 = {u₀} :=
    layerSet_additionGraph_singleton_zero B
  let target : Finset G.V := G.piece Finset.univ
  have htarget_card : target.card = ∏ i : Fin h, n i := by
    rw [additionGraph_piece_card]
    have hcard_eq : (A + Finset.univ.sum B).card = (Finset.univ.sum B).card := by
      dsimp only [A]
      rw [Finset.card_singleton_add]
    rw [hcard_eq, sum_coordGen_eq_card]
  have him : G.im {u₀} (G.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩) = target := by
    rw [layerSet_toLayeredGraph_top]
    ext v
    rw [DirectedGraph.mem_im_iff]
    constructor
    · rintro ⟨hv, _⟩; exact hv
    · intro hv
      refine ⟨hv, u₀, Finset.mem_singleton_self _, ?_⟩
      rw [reachable_additionGraph_iff]
      have hv_idx : v.1 = Finset.univ := by rw [← additionGraph_idx v]; exact mem_piece_iff.mp hv
      have hu₀_idx : u₀.1 = ∅ := additionGraphZero_fst A B _
      have hu₀_val : u₀.2.1 = 0 := additionGraphZero_val A B _
      have hsub : u₀.1 ⊆ v.1 := by rw [hu₀_idx]; exact Finset.empty_subset _
      refine ⟨hsub, ?_⟩
      have hsdiff : v.1 \ u₀.1 = Finset.univ := by rw [hv_idx, hu₀_idx, Finset.sdiff_empty]
      have hmem : v.2.1 ∈ A + Finset.univ.sum B := by
        simpa [hv_idx] using v.2.2
      have hmem' : v.2.1 ∈ Finset.univ.sum B := by
        dsimp only [A] at hmem
        rwa [Finset.singleton_add, zero_vadd] at hmem
      have hdiff_eq : v.2.1 - u₀.2.1 = v.2.1 := by rw [hu₀_val, sub_zero]
      change v.2.1 - u₀.2.1 ∈ (v.1 \ u₀.1).sum B
      rw [hsdiff, hdiff_eq]
      exact hmem'
  have hne : (G.toLayeredGraph.layerSet 0).Nonempty := by
    rw [hV0_eq]; exact Finset.singleton_nonempty u₀
  obtain ⟨Z, hZ_sub, hZ_ne, hZ_eq⟩ :=
    G.toLayeredGraph.exists_achieving_magRatio ⟨h, Nat.lt_succ_self h⟩ hne
  rw [hV0_eq] at hZ_sub
  obtain rfl : Z = {u₀} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨hZ_ne, fun x hx ↦ Finset.mem_singleton.mp (hZ_sub hx)⟩
  have him_card :
      ((G.im {u₀} (G.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩)).card : ℝ) =
        (target.card : ℝ) :=
    congrArg (fun s : Finset G.V ↦ (s.card : ℝ)) him
  change G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ = _
  rw [hZ_eq]
  change ((G.im {u₀} (G.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩)).card : ℝ) /
      (({u₀} : Finset G.V).card : ℝ) = _
  rw [him_card, htarget_card, Finset.card_singleton, Nat.cast_one, div_one, Nat.cast_prod]

private theorem betaSingle_additionGraph_coordGen {h : ℕ} (n : Fin h → ℕ) (i : Fin h) :
    let A : Finset (Fin h → ℤ) := {(0 : Fin h → ℤ)}
    let G := additionGraph A (coordGen h n)
    let u₀ : G.V := additionGraphZero A (coordGen h n) (Finset.mem_singleton_self 0)
    G.betaSingle i ({u₀} : Finset G.V) = (n i : ℝ) := by
  classical
  intro A G u₀
  have him_eq : G.im {u₀} (G.piece {i}) = G.piece {i} := by
    ext v
    rw [DirectedGraph.mem_im_iff]
    constructor
    · rintro ⟨hv, _⟩; exact hv
    · intro hv
      refine ⟨hv, u₀, Finset.mem_singleton_self _, ?_⟩
      rw [reachable_additionGraph_iff]
      have hv_idx : v.1 = {i} := by rw [← additionGraph_idx v]; exact mem_piece_iff.mp hv
      have hu₀_idx : u₀.1 = ∅ := additionGraphZero_fst A _ _
      have hu₀_val : u₀.2.1 = 0 := additionGraphZero_val A _ _
      refine ⟨by rw [hu₀_idx]; exact Finset.empty_subset _, ?_⟩
      have hsdiff : v.1 \ u₀.1 = {i} := by rw [hv_idx, hu₀_idx, Finset.sdiff_empty]
      have hmem : v.2.1 ∈ A + ({i} : Finset (Fin h)).sum (coordGen h n) := by
        simpa [hv_idx] using v.2.2
      have hmem' : v.2.1 ∈ ({i} : Finset (Fin h)).sum (coordGen h n) := by
        dsimp only [A] at hmem
        rwa [Finset.singleton_add, zero_vadd] at hmem
      have hdiff_eq : v.2.1 - u₀.2.1 = v.2.1 := by rw [hu₀_val, sub_zero]
      change v.2.1 - u₀.2.1 ∈ (v.1 \ u₀.1).sum (coordGen h n)
      rw [hsdiff, hdiff_eq]
      exact hmem'
  rw [betaSingle_def, beta_def, him_eq, additionGraph_piece_card]
  have h0_card : (A + ({i} : Finset (Fin h)).sum (coordGen h n)).card = (coordGen h n i).card := by
    dsimp only [A]
    rw [Finset.card_singleton_add, Finset.sum_singleton]
  rw [h0_card, card_coordGen, Finset.card_singleton, Nat.cast_one, div_one]

/-- **Theorem 5.15 (first inequality)** (`main.tex:665–728`):
for any square commutative `Q_h`-hypercube graph `G` (`1 ≤ h`) and nonempty `Z ⊆ V_0(G)`,
`μ_h(G) ≤ ∏ i, β_i(Z)`. -/
theorem magRatio_top_le_prod_betaSingle {h : ℕ} (hh : 1 ≤ h) (G : HypercubeGraph.{u} h)
    (hsq : G.IsSquareCommutative) {Z : Finset G.V} (hZ_ne : Z.Nonempty)
    (hZ_sub : Z ⊆ G.toLayeredGraph.layerSet 0) :
    G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ≤ ∏ i : Fin h, G.betaSingle i Z := by
  classical
  let num : Fin h → ℕ := fun i ↦ (G.im Z (G.piece {i})).card
  let d : ℕ := Z.card
  have hbeta_eq : ∀ i : Fin h, G.betaSingle i Z = (num i : ℝ) / d := by
    intro i
    rw [betaSingle_def, beta_def]
  by_cases hzero : ∃ i : Fin h, num i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hprod0 : (∏ i : Fin h, G.betaSingle i Z) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hbeta_eq i₀, hi₀, Nat.cast_zero, zero_div]
    rw [hprod0]
    let S : ℝ := ∑ i : Fin h, G.betaSingle i Z
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ G.betaSingle_nonneg i Z
    have hD_le_div : ∀ K : ℕ, 1 ≤ K →
        G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ≤ S ^ h / (K : ℝ) := by
      intro K hK
      let n : Fin h → ℕ := fun j ↦ if j = i₀ then K else 1
      let A : Finset (Fin h → ℤ) := {(0 : Fin h → ℤ)}
      let GT := additionGraph A (coordGen h n)
      let u₀ : GT.V := additionGraphZero A (coordGen h n) (Finset.mem_singleton_self 0)
      have hu₀_sub : ({u₀} : Finset GT.V) ⊆ GT.toLayeredGraph.layerSet 0 :=
        Finset.singleton_subset_iff.mpr (additionGraphZero_mem_layerSet_zero _ _ _)
      let GP := G.prod GT
      have hGP_sq : GP.IsSquareCommutative := hsq.prod (isSquareCommutative_additionGraph _ _)
      have hclaim := magRatio_top_le_max_betaSingle_pow hh GP hGP_sq
        (prodLayerZero_nonempty hZ_ne (Finset.singleton_nonempty u₀) hZ_sub hu₀_sub)
        (prodLayerZero_subset Z {u₀})
      have h_top_eq : GP.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ =
          G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ * (K : ℝ) := by
        rw [magRatio_top_prod G GT hsq (isSquareCommutative_additionGraph _ _),
          magRatio_top_additionGraph_coordGen n]
        have hprod_n : (∏ j : Fin h, (n j : ℝ)) = (K : ℝ) := by
          rw [Finset.prod_eq_single i₀]
          · simp [n]
          · intro j _ hj; simp [n, hj]
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        rw [hprod_n]
      have h_beta_le : ∀ j : Fin h,
          GP.betaSingle j (prodLayerZero Z {u₀}) ≤ S := by
        intro j
        rw [betaSingle_prod G GT j hZ_sub hu₀_sub, betaSingle_additionGraph_coordGen n j]
        by_cases hj : j = i₀
        · subst hj
          have hbj0 : G.betaSingle j Z = 0 := by rw [hbeta_eq j, hi₀, Nat.cast_zero, zero_div]
          rw [hbj0, zero_mul]
          exact hS_nonneg
        · have hn_eq : n j = 1 := by simp [n, hj]
          rw [hn_eq, Nat.cast_one, mul_one]
          exact Finset.single_le_sum (fun k _ ↦ G.betaSingle_nonneg k Z) (Finset.mem_univ j)
      have hmax_le :
          Finset.univ.sup' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ (fun j : Fin h ↦ GP.betaSingle j
            (prodLayerZero Z {u₀})) ≤ S :=
        Finset.sup'_le _ _ fun j _ ↦ h_beta_le j
      have hmax_pow :
          (Finset.univ.sup' ⟨⟨0, hh⟩, Finset.mem_univ _⟩ (fun j : Fin h ↦ GP.betaSingle j
            (prodLayerZero Z {u₀}))) ^ h ≤ S ^ h := by
        refine pow_le_pow_left₀ ?_ hmax_le h
        exact (GP.betaSingle_nonneg ⟨0, hh⟩ _).trans
          (Finset.le_sup' (fun j : Fin h ↦ GP.betaSingle j (prodLayerZero Z {u₀}))
            (b := (⟨0, hh⟩ : Fin h)) (Finset.mem_univ (⟨0, hh⟩ : Fin h)))
      have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      rw [le_div_iff₀ hK_pos, ← h_top_eq]
      exact hclaim.trans hmax_pow
    by_contra hpos
    push Not at hpos
    obtain ⟨K, hK⟩ := exists_nat_gt (S ^ h / G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩)
    have hK1 : 1 ≤ max K 1 := le_max_right K 1
    have hK_real : S ^ h / G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ < (max K 1 : ℕ) :=
      lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
    have hK_pos : (0 : ℝ) < (max K 1 : ℕ) := by exact_mod_cast (by omega : 0 < max K 1)
    have hbound := hD_le_div (max K 1) hK1
    have hdiv_lt : S ^ h / ((max K 1 : ℕ) : ℝ) <
        G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ := by
      rw [div_lt_iff₀ hK_pos]
      have := (div_lt_iff₀ hpos).mp hK_real
      linarith
    linarith
  · push Not at hzero
    have hnum_pos : ∀ i : Fin h, 0 < num i := fun i ↦ Nat.pos_of_ne_zero (hzero i)
    let n : Fin h → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, num j
    have hn_pos : ∀ i : Fin h, 0 < n i := fun i ↦
      Finset.prod_pos fun j _ ↦ hnum_pos j
    let A : Finset (Fin h → ℤ) := {(0 : Fin h → ℤ)}
    let GT := additionGraph A (coordGen h n)
    let u₀ : GT.V := additionGraphZero A (coordGen h n) (Finset.mem_singleton_self 0)
    have hu₀_sub : ({u₀} : Finset GT.V) ⊆ GT.toLayeredGraph.layerSet 0 :=
      Finset.singleton_subset_iff.mpr (additionGraphZero_mem_layerSet_zero _ _ _)
    let GP := G.prod GT
    have hGP_sq : GP.IsSquareCommutative := hsq.prod (isSquareCommutative_additionGraph _ _)
    have hclaim := magRatio_top_le_max_betaSingle_pow hh GP hGP_sq
      (prodLayerZero_nonempty hZ_ne (Finset.singleton_nonempty u₀) hZ_sub hu₀_sub)
      (prodLayerZero_subset Z {u₀})
    let C : ℝ := (∏ j : Fin h, (num j : ℝ)) / d
    have hbeta_GP : ∀ i : Fin h, GP.betaSingle i (prodLayerZero Z {u₀}) = C := by
      intro i
      rw [betaSingle_prod G GT i hZ_sub hu₀_sub, betaSingle_additionGraph_coordGen n i, hbeta_eq i]
      have hprod_split : (∏ j : Fin h, (num j : ℝ)) =
          (num i : ℝ) * ∏ j ∈ Finset.univ.erase i, (num j : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (num j : ℝ)) (Finset.mem_univ i)]
      have hn_cast : (n i : ℝ) = ∏ j ∈ Finset.univ.erase i, (num j : ℝ) := by
        dsimp only [n]; push_cast; rfl
      rw [hn_cast, div_mul_eq_mul_div, ← hprod_split]
    have hsup_eq : Finset.univ.sup' ⟨⟨0, hh⟩, Finset.mem_univ _⟩
        (fun i : Fin h ↦ GP.betaSingle i (prodLayerZero Z {u₀})) = C := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ ↦ (hbeta_GP i).le
      · rw [← hbeta_GP ⟨0, hh⟩]
        exact Finset.le_sup' (fun i : Fin h ↦ GP.betaSingle i (prodLayerZero Z {u₀}))
          (b := (⟨0, hh⟩ : Fin h)) (Finset.mem_univ (⟨0, hh⟩ : Fin h))
    rw [hsup_eq] at hclaim
    have h_top_eq : GP.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ =
        G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ * ∏ i : Fin h, (n i : ℝ) := by
      rw [magRatio_top_prod G GT hsq (isSquareCommutative_additionGraph _ _),
        magRatio_top_additionGraph_coordGen n]
    have hprod_n_pos : 0 < ∏ i : Fin h, (n i : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hn_pos i)
    have hC_pow : C ^ h = (∏ i : Fin h, G.betaSingle i Z) * ∏ i : Fin h, (n i : ℝ) := by
      calc C ^ h = ∏ _ : Fin h, C := by simp [Finset.prod_const]
        _ = ∏ i : Fin h, (G.betaSingle i Z * (n i : ℝ)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have h1 := hbeta_GP i
            rw [betaSingle_prod G GT i hZ_sub hu₀_sub, betaSingle_additionGraph_coordGen n i] at h1
            exact h1.symm
        _ = (∏ i : Fin h, G.betaSingle i Z) * ∏ i : Fin h, (n i : ℝ) := Finset.prod_mul_distrib
    rw [h_top_eq, hC_pow] at hclaim
    exact le_of_mul_le_mul_right hclaim hprod_n_pos

/-- **Theorem 5.15 (second inequality)** (`main.tex:671–675, 729–734`):
for every square commutative `Q_h`-hypercube graph `G` (`1 ≤ h`),
`μ_h(G) ≤ (μ_1(G) / h)^h`. -/
theorem magRatio_top_le_magRatio_one_div_pow {h : ℕ} (hh : 1 ≤ h) (G : HypercubeGraph.{u} h)
    (hsq : G.IsSquareCommutative) :
    G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ≤
      (G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ / (h : ℝ)) ^ h := by
  by_cases hV0 : (G.toLayeredGraph.layerSet 0).Nonempty
  · obtain ⟨X, hX_sub, hX_ne, hX_eq⟩ :=
      G.toLayeredGraph.exists_achieving_magRatio ⟨1, Nat.succ_le_succ hh⟩ hV0
    have hD1_eq : G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ =
        ∑ i : Fin h, G.betaSingle i X :=
      G.magRatio_one_eq_sum_betaSingle_of_achieving hh hX_eq
    have hprod_le : G.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ ≤
        ∏ i : Fin h, G.betaSingle i X :=
      G.magRatio_top_le_prod_betaSingle hh hsq hX_ne hX_sub
    have hsum1 : ∑ _ : Fin h, (h : ℝ)⁻¹ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_inv_cancel₀ hh_ne
    have ham_raw := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin h ↦ (h : ℝ)⁻¹)
      (fun i ↦ G.betaSingle i X) (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg h)) hsum1
      (fun i _ ↦ G.betaSingle_nonneg i X)
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (G.betaSingle_nonneg i X) _) ham_raw h
    have hl : (∏ i : Fin h, G.betaSingle i X ^ (h : ℝ)⁻¹) ^ h =
        ∏ i : Fin h, G.betaSingle i X := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (G.betaSingle_nonneg i X)]
      have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [inv_mul_cancel₀ hh_ne, Real.rpow_one]
    have hr : ∑ i : Fin h, (h : ℝ)⁻¹ * G.betaSingle i X =
        G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ / (h : ℝ) := by
      rw [← Finset.mul_sum, ← hD1_eq, inv_mul_eq_div]
    rw [hl, hr] at hpow
    exact hprod_le.trans hpow
  · have htop0 := G.toLayeredGraph.magRatio_eq_zero_of_not_nonempty ⟨h, Nat.lt_succ_self h⟩ hV0
    have hone0 := G.toLayeredGraph.magRatio_eq_zero_of_not_nonempty ⟨1, Nat.succ_le_succ hh⟩ hV0
    rw [htop0, hone0, zero_div]
    exact pow_nonneg le_rfl h

end HypercubeGraph

end Papers.arxiv_1309_2191
