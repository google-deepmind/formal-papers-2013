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

import Papers.arxiv_1309_2191.CutPushing
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plünnecke's Magnification Inequality (Theorem 5.10)

This module proves Plünnecke's general-`h` magnification inequality `μ_h(G) ≤ μ_1(G) ^ h` for
finite Plünnecke-commutative `(h + 1)`-layer directed graphs (Theorem 5.10, `main.tex:556–561`)
by combining `exists_cut_push_three_layer` with weighted vertex separators.

## Main declarations

* `Papers.«arxiv-1309.2191».LayeredGraph.magRatio_top_le_pow`: Plünnecke's magnification
  inequality `μ_h(G) ≤ μ_1(G) ^ h` for commutative `(h + 1)`-layer directed graphs.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 5.3:
  Theorem 5.10 (`main.tex:556–561`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1309_2191

/-! ### Directed paths avoiding a vertex separator -/

/-- Directed path reachability in `G` avoiding a vertex finset `S`. -/
private inductive ReachAvoiding {G : DirectedGraph} (S : Finset G.V) : G.V → G.V → Prop
  | refl {u : G.V} (hu : u ∉ S) : ReachAvoiding S u u
  | tail {u v w : G.V} (huv : ReachAvoiding S u v) (hvw : G.adj v w) (hw : w ∉ S) :
      ReachAvoiding S u w

private theorem reachAvoiding_start_notMem {G : DirectedGraph} {S : Finset G.V} {u v : G.V}
    (huv : ReachAvoiding S u v) : u ∉ S := by
  induction huv with
  | refl hu => exact hu
  | tail _ _ _ ih => exact ih

private theorem reachAvoiding_end_notMem {G : DirectedGraph} {S : Finset G.V} {u v : G.V}
    (huv : ReachAvoiding S u v) : v ∉ S := by
  induction huv with
  | refl hu => exact hu
  | tail _ _ hw _ => exact hw

private theorem reachAvoiding_reachable {G : DirectedGraph} {S : Finset G.V} {u v : G.V}
    (huv : ReachAvoiding S u v) : G.Reachable u v := by
  induction huv with
  | refl => exact G.reachable_refl _
  | tail _ hvw _ ih => exact G.reachable_trans ih (G.reachable_single hvw)

private theorem reachAvoiding_trans {G : DirectedGraph} {S : Finset G.V} {u v w : G.V}
    (huv : ReachAvoiding S u v) (hvw : ReachAvoiding S v w) : ReachAvoiding S u w := by
  induction hvw with
  | refl => exact huv
  | tail _ hbc hc ih => exact ReachAvoiding.tail ih hbc hc

private theorem reachAvoiding_step {G : DirectedGraph} {S : Finset G.V} {u v : G.V}
    (hu : u ∉ S) (huv : G.adj u v) (hv : v ∉ S) : ReachAvoiding S u v :=
  ReachAvoiding.tail (ReachAvoiding.refl hu) huv hv

private theorem reachAvoiding_split_layer {h : ℕ} {G : LayeredGraph h} {S : Finset G.V}
    {u w : G.V} (huw : ReachAvoiding S u w) {k : ℕ}
    (huk : (G.layer u).val ≤ k) (hkw : k ≤ (G.layer w).val) :
    ∃ v : G.V, (G.layer v).val = k ∧ ReachAvoiding S u v ∧ ReachAvoiding S v w := by
  induction huw with
  | refl hu =>
    have hk : (G.layer u).val = k := by omega
    exact ⟨u, hk, ReachAvoiding.refl hu, ReachAvoiding.refl hu⟩
  | @tail b c hub hbc hc ih =>
    have hstep := G.adj_layer hbc
    by_cases hk : k = (G.layer c).val
    · exact ⟨c, hk.symm, ReachAvoiding.tail hub hbc hc, ReachAvoiding.refl hc⟩
    · have hkb : k ≤ (G.layer b).val := by omega
      obtain ⟨v, hv_l, huv, hvb⟩ := ih hkb
      exact ⟨v, hv_l, huv, ReachAvoiding.tail hvb hbc hc⟩

private theorem reachAvoiding_mono {G : DirectedGraph} {S₁ S₂ : Finset G.V} (hsub : S₁ ⊆ S₂)
    {u v : G.V} (huv : ReachAvoiding S₂ u v) : ReachAvoiding S₁ u v := by
  induction huv with
  | refl hu => exact ReachAvoiding.refl fun h ↦ hu (hsub h)
  | tail _ hbc hc ih => exact ReachAvoiding.tail ih hbc fun h ↦ hc (hsub h)

private theorem reachAvoiding_of_sdiff_lt_layer {h : ℕ} {G : LayeredGraph h} [DecidableEq G.V]
    {S M : Finset G.V} {i : ℕ} (hM : ∀ m ∈ M, (G.layer m).val = i)
    {a b : G.V} (hab : ReachAvoiding (S \ M) a b) (hb : (G.layer b).val < i) :
    ReachAvoiding S a b := by
  induction hab with
  | refl ha =>
    refine ReachAvoiding.refl fun haS ↦ ha (Finset.mem_sdiff.mpr ⟨haS, fun haM ↦ ?_⟩)
    have := hM _ haM
    omega
  | tail _ hvw hw ih =>
    have hstep := G.adj_layer hvw
    refine ReachAvoiding.tail (ih (by omega)) hvw fun hwS ↦ ?_
    exact hw (Finset.mem_sdiff.mpr ⟨hwS, fun hwM ↦ by have := hM _ hwM; omega⟩)

private theorem reachAvoiding_of_sdiff_gt_layer {h : ℕ} {G : LayeredGraph h} [DecidableEq G.V]
    {S M : Finset G.V} {i : ℕ} (hM : ∀ m ∈ M, (G.layer m).val = i)
    {a b : G.V} (hab : ReachAvoiding (S \ M) a b) (ha : i < (G.layer a).val) :
    ReachAvoiding S a b := by
  induction hab with
  | refl ha_not =>
    refine ReachAvoiding.refl fun haS ↦ ha_not (Finset.mem_sdiff.mpr ⟨haS, fun haM ↦ ?_⟩)
    have := hM _ haM
    omega
  | tail huv hvw hw ih =>
    have hle := G.layer_le_of_reachable (reachAvoiding_reachable huv)
    have hstep := G.adj_layer hvw
    refine ReachAvoiding.tail ih hvw fun hwS ↦ ?_
    exact hw (Finset.mem_sdiff.mpr ⟨hwS, fun hwM ↦ by have := hM _ hwM; omega⟩)

private theorem reachAvoiding_head_of_lt_layer {h : ℕ} {G : LayeredGraph h}
    {T : Finset G.V} {a b : G.V} (hab : ReachAvoiding T a b)
    (hlt : (G.layer a).val < (G.layer b).val) :
    ∃ z : G.V, G.adj a z ∧ ReachAvoiding T z b := by
  induction hab with
  | refl => omega
  | tail huv hvw hw ih =>
    have hle := G.layer_le_of_reachable (reachAvoiding_reachable huv)
    rcases eq_or_lt_of_le hle with heq | hlt'
    · obtain rfl := G.eq_of_reachable_same_layer (reachAvoiding_reachable huv) (Fin.ext heq)
      exact ⟨_, hvw, ReachAvoiding.refl hw⟩
    · obtain ⟨z, haz, hzv⟩ := ih hlt'
      exact ⟨z, haz, ReachAvoiding.tail hzv hvw hw⟩

private theorem reachAvoiding_split_layer_set {h : ℕ} {G : LayeredGraph h} [DecidableEq G.V]
    {S S' M : Finset G.V} {li : Fin (h + 1)}
    (hsub : S \ M ⊆ S') (hM_sub : M ⊆ G.layerSet li)
    {u v : G.V} (hu_lt : (G.layer u).val < li.val) (hv_gt : li.val < (G.layer v).val)
    (hpath : ReachAvoiding S' u v) (hfail : ¬ ReachAvoiding S u v) :
    ∃ x m z : G.V,
      ReachAvoiding S u x ∧ G.adj x m ∧ m ∈ M ∩ S ∧ G.adj m z ∧ ReachAvoiding S z v ∧
        x ∉ S' ∧ z ∉ S' := by
  have hM_layer : ∀ m ∈ M, (G.layer m).val = li.val :=
    fun m hm ↦ congrArg Fin.val (LayeredGraph.mem_layerSet_iff.mp (hM_sub hm))
  obtain ⟨m, hm_l, hum, hmv⟩ := reachAvoiding_split_layer hpath hu_lt.le hv_gt.le
  have hm_not_refl : ∃ x : G.V, ReachAvoiding S' u x ∧ G.adj x m ∧ m ∉ S' := by
    cases hum with
    | refl => omega
    | tail hux hxm hm => exact ⟨_, hux, hxm, hm⟩
  obtain ⟨x, hux', hxm, hmS'⟩ := hm_not_refl
  obtain ⟨z, hmz, hzv'⟩ := reachAvoiding_head_of_lt_layer hmv (by omega)
  have hstep_xm := G.adj_layer hxm
  have hstep_mz := G.adj_layer hmz
  have hux : ReachAvoiding S u x :=
    reachAvoiding_of_sdiff_lt_layer hM_layer (reachAvoiding_mono hsub hux') (by omega)
  have hzv : ReachAvoiding S z v :=
    reachAvoiding_of_sdiff_gt_layer hM_layer (reachAvoiding_mono hsub hzv') (by omega)
  have hmS : m ∈ S := by
    by_contra hm_notS
    have hxm_av : ReachAvoiding S x m :=
      reachAvoiding_step (reachAvoiding_end_notMem hux) hxm hm_notS
    have hmz_av : ReachAvoiding S m z :=
      reachAvoiding_step hm_notS hmz (reachAvoiding_start_notMem hzv)
    exact hfail
      (reachAvoiding_trans (reachAvoiding_trans hux hxm_av) (reachAvoiding_trans hmz_av hzv))
  have hmM : m ∈ M := by
    by_contra hm_notM
    exact hmS' (hsub (Finset.mem_sdiff.mpr ⟨hmS, hm_notM⟩))
  exact ⟨x, m, z, hux, hxm, Finset.mem_inter.mpr ⟨hmM, hmS⟩, hmz, hzv,
    reachAvoiding_end_notMem hux', reachAvoiding_start_notMem hzv'⟩

private theorem add_pow_le_add_mul {a d : ℝ} (ha : 0 ≤ a) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ∀ n : ℕ, (a + d) ^ n ≤ a ^ n + d * ((n : ℝ) * (a + 1) ^ n)
  | 0 => by simp
  | n + 1 => by
    have ih := add_pow_le_add_mul ha hd0 hd1 n
    have h1 : (a + d) ^ (n + 1) = (a + d) ^ n * a + (a + d) ^ n * d := by ring
    have h2 : (a + d) ^ n * a ≤ (a ^ n + d * ((n : ℝ) * (a + 1) ^ n)) * a :=
      mul_le_mul_of_nonneg_right ih ha
    have h3 : (a + d) ^ n * d ≤ (a + 1) ^ n * d :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) n) hd0
    have h4 : (n : ℝ) * (a + 1) ^ n * a ≤ (n : ℝ) * (a + 1) ^ (n + 1) := by
      calc (n : ℝ) * (a + 1) ^ n * a ≤ (n : ℝ) * (a + 1) ^ n * (a + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (n : ℝ) * (a + 1) ^ (n + 1) := by rw [pow_succ]; ring
    have h6 : (a + 1) ^ n ≤ (a + 1) ^ (n + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ n)
    calc (a + d) ^ (n + 1)
        = (a + d) ^ n * a + (a + d) ^ n * d := h1
      _ ≤ (a ^ n + d * ((n : ℝ) * (a + 1) ^ n)) * a + (a + 1) ^ n * d := add_le_add h2 h3
      _ = a ^ (n + 1) + d * ((n : ℝ) * (a + 1) ^ n * a + (a + 1) ^ n) := by ring
      _ ≤ a ^ (n + 1) + d * ((n : ℝ) * (a + 1) ^ (n + 1) + (a + 1) ^ (n + 1)) := by
        gcongr
      _ = a ^ (n + 1) + d * (((n + 1 : ℕ) : ℝ) * (a + 1) ^ (n + 1)) := by
        push_cast; ring

namespace LayeredGraph

/-- **Plünnecke's Magnification Inequality (Theorem 5.10)**: for every positive integer `h ≥ 1`
and every finite Plünnecke-commutative `(h + 1)`-layer directed graph `G`, `μ_h(G) ≤ μ_1(G) ^ h`. -/
theorem magRatio_top_le_pow {h : ℕ} (hh : 1 ≤ h) (G : LayeredGraph h) (hcomm : G.IsCommutative) :
    G.magRatio ⟨h, Nat.lt_succ_self h⟩ ≤ G.magRatio ⟨1, Nat.succ_le_succ hh⟩ ^ h := by
  classical
  let i1 : Fin (h + 1) := ⟨1, Nat.succ_le_succ hh⟩
  let ih : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
  by_cases hV0_ne : (G.layerSet 0).Nonempty
  swap
  · have hDh : G.magRatio ih = 0 := G.magRatio_eq_zero_of_not_nonempty ih hV0_ne
    rw [hDh]
    exact pow_nonneg (G.magRatio_nonneg i1) h
  rcases eq_or_lt_of_le (G.magRatio_nonneg i1) with hD1_zero | hD1_pos
  · obtain ⟨X, hX_sub, hX_ne, hX_eq⟩ := G.exists_achieving_magRatio i1 hV0_ne
    rw [← hD1_zero] at hX_eq
    have hX_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX_ne.card_pos
    have him1_zero : (G.im X (G.layerSet i1)).card = 0 := by
      have : ((G.im X (G.layerSet i1)).card : ℝ) = 0 := by
        have := (div_eq_zero_iff.mp hX_eq.symm).resolve_right hX_pos.ne'
        exact this
      exact_mod_cast this
    have him1_emp : G.im X (G.layerSet i1) = ∅ := Finset.card_eq_zero.mp him1_zero
    have himh_emp : G.im X (G.layerSet ih) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hw_l, x, hx, hxw⟩ := DirectedGraph.mem_im_iff.mp hw
      have hxl : (G.layer x).val = 0 := congrArg Fin.val (mem_layerSet_iff.mp (hX_sub hx))
      have hwl : (G.layer w).val = h := congrArg Fin.val (mem_layerSet_iff.mp hw_l)
      obtain ⟨v, hv_l, hxv, _⟩ :=
        G.exists_mem_layer_of_reachable hxw (k := 1) (by omega) (by omega)
      have hv_mem : v ∈ G.im X (G.layerSet i1) :=
        DirectedGraph.mem_im_iff.mpr ⟨mem_layerSet_iff.mpr (Fin.ext hv_l), x, hx, hxv⟩
      rw [him1_emp] at hv_mem
      exact Finset.notMem_empty _ hv_mem
    have hDh_le : G.magRatio ih ≤ 0 := by
      calc G.magRatio ih ≤ ((G.im X (G.layerSet ih)).card : ℝ) / X.card :=
            magRatio_le_div hX_ne hX_sub
        _ = 0 := by simp [himh_emp]
    have hDh_eq : G.magRatio ih = 0 := le_antisymm hDh_le (G.magRatio_nonneg ih)
    rw [hDh_eq, ← hD1_zero]
    simp [Nat.pos_iff_ne_zero.mp hh]
  · by_contra! hlt
    have hD1_pow_lt : G.magRatio i1 ^ h < G.magRatio ih := hlt
    let L : ℝ := (h : ℝ) * (G.magRatio i1 + 1) ^ h + 1
    have hL_pos : 0 < L := by positivity
    let δ : ℝ := min 1 ((G.magRatio ih - G.magRatio i1 ^ h) / (2 * L))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos (sub_pos.mpr hD1_pow_lt) (by positivity))
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hr1_ex : ∃ r₁ : ℚ, G.magRatio i1 < r₁ ∧ (r₁ : ℝ) < G.magRatio i1 + δ :=
      exists_rat_btwn (lt_add_of_pos_right _ hδ_pos)
    obtain ⟨r₁, hr1_gt, hr1_lt⟩ := hr1_ex
    have hr2_ex : ∃ r₂ : ℚ, (r₁ : ℝ) < r₂ ∧ (r₂ : ℝ) < G.magRatio i1 + δ :=
      exists_rat_btwn hr1_lt
    obtain ⟨r₂, hr2_gt, hr2_lt⟩ := hr2_ex
    have hr2_pow_lt : (r₂ : ℝ) ^ h < G.magRatio ih := by
      have hr2_nn : 0 ≤ (r₂ : ℝ) := (hD1_pos.le.trans hr1_gt.le).trans hr2_gt.le
      have hpow_lt : (r₂ : ℝ) ^ h < (G.magRatio i1 + δ) ^ h :=
        pow_lt_pow_left₀ hr2_lt hr2_nn (Nat.pos_iff_ne_zero.mp hh)
      have hpoly := add_pow_le_add_mul (G.magRatio_nonneg i1) hδ_pos.le hδ_le_one h
      have hδ_mul : δ * L < G.magRatio ih - G.magRatio i1 ^ h := by
        have h1 : δ ≤ (G.magRatio ih - G.magRatio i1 ^ h) / (2 * L) := min_le_right _ _
        have h2 : δ * (2 * L) ≤ G.magRatio ih - G.magRatio i1 ^ h :=
          (le_div_iff₀ (by positivity)).mp h1
        have h3 : 0 < δ * L := mul_pos hδ_pos hL_pos
        linarith
      have hL_ge : (h : ℝ) * (G.magRatio i1 + 1) ^ h ≤ L := le_add_of_nonneg_right zero_le_one
      have hmul_le : δ * ((h : ℝ) * (G.magRatio i1 + 1) ^ h) ≤ δ * L :=
        mul_le_mul_of_nonneg_left hL_ge hδ_pos.le
      linarith
    have hr1_pos : (0 : ℝ) < r₁ := hD1_pos.trans hr1_gt
    obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt
      (max ((Fintype.card G.V : ℝ) / G.magRatio i1) (2 / ((r₂ : ℝ) - r₁)) + Fintype.card G.V + 2)
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes M_nat
    have hq_pos : 0 < q := hq_prime.pos
    have hmax_nn :
        0 ≤ max ((Fintype.card G.V : ℝ) / G.magRatio i1) (2 / ((r₂ : ℝ) - r₁)) :=
      le_max_of_le_left (by positivity)
    have hq_gt_card : Fintype.card G.V < q := by
      have : (Fintype.card G.V : ℝ) < q := by
        have h1 : (Fintype.card G.V : ℝ) < M_nat := by linarith [hM_nat, hmax_nn]
        exact lt_of_lt_of_le h1 (by exact_mod_cast hq_ge)
      exact_mod_cast this
    have hq_gap : 2 < (q : ℝ) * ((r₂ : ℝ) - r₁) := by
      have hdiff_pos : 0 < (r₂ : ℝ) - r₁ := sub_pos.mpr hr2_gt
      have hq_gt_bound : 2 / ((r₂ : ℝ) - r₁) < q := by
        have h1 : 2 / ((r₂ : ℝ) - r₁) < M_nat := by
          have := le_max_right ((Fintype.card G.V : ℝ) / G.magRatio i1) (2 / ((r₂ : ℝ) - r₁))
          linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card G.V)]
        exact lt_of_lt_of_le h1 (by exact_mod_cast hq_ge)
      exact (div_lt_iff₀ hdiff_pos).mp hq_gt_bound
    have hq_D1 : (Fintype.card G.V : ℝ) < (q : ℝ) * G.magRatio i1 := by
      have hq_gt_bound : (Fintype.card G.V : ℝ) / G.magRatio i1 < q := by
        have h1 : (Fintype.card G.V : ℝ) / G.magRatio i1 < M_nat := by
          have := le_max_left ((Fintype.card G.V : ℝ) / G.magRatio i1) (2 / ((r₂ : ℝ) - r₁))
          linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card G.V)]
        exact lt_of_lt_of_le h1 (by exact_mod_cast hq_ge)
      exact (div_lt_iff₀ hD1_pos).mp hq_gt_bound
    let k : ℕ := Nat.floor ((q : ℝ) * r₁) + 1
    have hk_gt : (q : ℝ) * r₁ < k := by
      simpa [k] using Nat.lt_floor_add_one ((q : ℝ) * r₁)
    have hk_le : (k : ℝ) ≤ (q : ℝ) * r₁ + 1 := by
      have : (Nat.floor ((q : ℝ) * r₁) : ℝ) ≤ (q : ℝ) * r₁ :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) hr1_pos.le)
      push_cast [k]
      linarith
    have hk1_lt : ((k + 1 : ℕ) : ℝ) < (q : ℝ) * r₂ := by
      push_cast
      linarith [hq_gap]
    obtain ⟨p, hp_range, hp_ndvd⟩ : ∃ p : ℕ, (p = k ∨ p = k + 1) ∧ ¬ q ∣ p := by
      by_cases hqk : q ∣ k
      · refine ⟨k + 1, Or.inr rfl, fun hqdvd ↦ ?_⟩
        have hdvd1 : q ∣ 1 := (Nat.dvd_add_right hqk).mp hqdvd
        exact absurd (Nat.le_of_dvd Nat.one_pos hdvd1) (by have := hq_prime.two_le; omega)
      · exact ⟨k, Or.inl rfl, hqk⟩
    have hp_coprime : Nat.Coprime p q := (hq_prime.coprime_iff_not_dvd.mpr hp_ndvd).symm
    have hp_gt_r1 : (q : ℝ) * r₁ < p := by
      rcases hp_range with rfl | rfl
      · exact hk_gt
      · push_cast; linarith
    have hp_lt_r2 : (p : ℝ) < (q : ℝ) * r₂ := by
      rcases hp_range with rfl | rfl
      · push_cast at hk1_lt; linarith
      · exact hk1_lt
    have hp_gt_card : Fintype.card G.V < p := by
      have : (Fintype.card G.V : ℝ) < p := by
        calc (Fintype.card G.V : ℝ) < (q : ℝ) * G.magRatio i1 := hq_D1
          _ < (q : ℝ) * r₁ := mul_lt_mul_of_pos_left hr1_gt (Nat.cast_pos.mpr hq_pos)
          _ < p := hp_gt_r1
      exact_mod_cast this
    have hp_pos : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp_gt_card
    have hD1_lt_pq : G.magRatio i1 < (p : ℝ) / q := by
      have : (r₁ : ℝ) < (p : ℝ) / q := (lt_div_iff₀ (Nat.cast_pos.mpr hq_pos)).mpr (by linarith)
      exact hr1_gt.trans this
    have hpq_pow_lt_Dh : ((p : ℝ) / q) ^ h < G.magRatio ih := by
      have hpq_lt_r2 : (p : ℝ) / q < r₂ := (div_lt_iff₀ (Nat.cast_pos.mpr hq_pos)).mpr (by linarith)
      have hpq_nn : 0 ≤ (p : ℝ) / q := by positivity
      exact (pow_lt_pow_left₀ hpq_lt_r2 hpq_nn (Nat.pos_iff_ne_zero.mp hh)).trans hr2_pow_lt
    let c : G.V → ℕ := fun v ↦ p ^ (h - (G.layer v).val) * q ^ (G.layer v).val
    let isSep : Finset G.V → Prop := fun S ↦
      ∀ ⦃u₀ uₕ : G.V⦄, u₀ ∈ G.layerSet 0 → uₕ ∈ G.layerSet ih → ¬ ReachAvoiding S u₀ uₕ
    let seps : Finset (Finset G.V) := (Finset.univ : Finset G.V).powerset.filter isSep
    obtain ⟨X₀, hX₀_sub, hX₀_ne, hX₀_eq⟩ := G.exists_achieving_magRatio i1 hV0_ne
    let S₀ : Finset G.V := (G.layerSet 0 \ X₀) ∪ G.im X₀ (G.layerSet i1)
    have hS₀_sep : isSep S₀ := by
      intro u₀ uₕ hu₀ huₕ hpath
      have hu₀_not : u₀ ∉ S₀ := reachAvoiding_start_notMem hpath
      have hu₀_X₀ : u₀ ∈ X₀ := by
        by_contra hnot
        exact hu₀_not (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu₀, hnot⟩))
      have hl₀ : (G.layer u₀).val = 0 := congrArg Fin.val (mem_layerSet_iff.mp hu₀)
      have hlₕ : (G.layer uₕ).val = h := congrArg Fin.val (mem_layerSet_iff.mp huₕ)
      obtain ⟨u₁, hu₁_l, hu₀₁, _⟩ :=
        reachAvoiding_split_layer hpath (k := 1) (by omega) (by omega)
      have hu₁_not : u₁ ∉ S₀ := reachAvoiding_end_notMem hu₀₁
      have hu₁_im : u₁ ∈ G.im X₀ (G.layerSet i1) := DirectedGraph.mem_im_iff.mpr
        ⟨mem_layerSet_iff.mpr (Fin.ext hu₁_l), u₀, hu₀_X₀, reachAvoiding_reachable hu₀₁⟩
      exact hu₁_not (Finset.mem_union_right _ hu₁_im)
    have hS₀_mem : S₀ ∈ seps :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS₀_sep⟩
    let weight : Finset G.V → ℕ := fun S ↦ ∑ v ∈ S, c v
    have hS₀_weight : weight S₀ < p ^ h * (G.layerSet 0).card := by
      have hdisj01 : Disjoint (G.layerSet 0 \ X₀) (G.im X₀ (G.layerSet i1)) := by
        rw [Finset.disjoint_left]
        intro v hv0 hv1
        have hl0 : (G.layer v).val = 0 :=
          congrArg Fin.val (mem_layerSet_iff.mp (Finset.mem_sdiff.mp hv0).1)
        have hl1 : (G.layer v).val = 1 :=
          congrArg Fin.val (mem_layerSet_iff.mp (DirectedGraph.im_subset _ _ _ hv1))
        omega
      have hw_split : weight S₀ =
          p ^ h * (G.layerSet 0 \ X₀).card + p ^ (h - 1) * q * (G.im X₀ (G.layerSet i1)).card := by
        simp only [weight, S₀, Finset.sum_union hdisj01]
        have hsum0 : ∑ v ∈ G.layerSet 0 \ X₀, c v = p ^ h * (G.layerSet 0 \ X₀).card := by
          calc ∑ v ∈ G.layerSet 0 \ X₀, c v
              = ∑ _ ∈ G.layerSet 0 \ X₀, p ^ h := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                have hl0 : (G.layer v).val = 0 :=
                  congrArg Fin.val (mem_layerSet_iff.mp (Finset.mem_sdiff.mp hv).1)
                simp [c, hl0]
            _ = p ^ h * (G.layerSet 0 \ X₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hsum1 : ∑ v ∈ G.im X₀ (G.layerSet i1), c v =
            p ^ (h - 1) * q * (G.im X₀ (G.layerSet i1)).card := by
          calc ∑ v ∈ G.im X₀ (G.layerSet i1), c v
              = ∑ _ ∈ G.im X₀ (G.layerSet i1), p ^ (h - 1) * q := by
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                have hl1 : (G.layer v).val = 1 :=
                  congrArg Fin.val (mem_layerSet_iff.mp (DirectedGraph.im_subset _ _ _ hv))
                simp [c, hl1]
            _ = p ^ (h - 1) * q * (G.im X₀ (G.layerSet i1)).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum0, hsum1]
      have him_lt : q * (G.im X₀ (G.layerSet i1)).card < p * X₀.card := by
        have hratio_lt : ((G.im X₀ (G.layerSet i1)).card : ℝ) / X₀.card < (p : ℝ) / q := by
          rw [← hX₀_eq]; exact hD1_lt_pq
        have hX₀_pos : (0 : ℝ) < X₀.card := Nat.cast_pos.mpr hX₀_ne.card_pos
        have h1 : ((G.im X₀ (G.layerSet i1)).card : ℝ) * q < p * X₀.card :=
          (div_lt_div_iff₀ hX₀_pos (Nat.cast_pos.mpr hq_pos)).mp hratio_lt
        rw [mul_comm] at h1
        exact_mod_cast h1
      have hmul_lt : p ^ (h - 1) * q * (G.im X₀ (G.layerSet i1)).card < p ^ h * X₀.card := by
        have h1 :
            p ^ (h - 1) * (q * (G.im X₀ (G.layerSet i1)).card) < p ^ (h - 1) * (p * X₀.card) :=
          Nat.mul_lt_mul_of_pos_left him_lt (pow_pos hp_pos _)
        have hp_pow : p ^ (h - 1) * p = p ^ h := by
          rw [← pow_succ, Nat.sub_add_cancel hh]
        calc p ^ (h - 1) * q * (G.im X₀ (G.layerSet i1)).card
            = p ^ (h - 1) * (q * (G.im X₀ (G.layerSet i1)).card) := by ring
          _ < p ^ (h - 1) * (p * X₀.card) := h1
          _ = p ^ h * X₀.card := by rw [← mul_assoc, hp_pow]
      have hcard0 : (G.layerSet 0 \ X₀).card + X₀.card = (G.layerSet 0).card :=
        Finset.card_sdiff_add_card_eq_card hX₀_sub
      rw [hw_split]
      calc p ^ h * (G.layerSet 0 \ X₀).card + p ^ (h - 1) * q * (G.im X₀ (G.layerSet i1)).card
          < p ^ h * (G.layerSet 0 \ X₀).card + p ^ h * X₀.card := Nat.add_lt_add_left hmul_lt _
        _ = p ^ h * (G.layerSet 0).card := by rw [← Nat.mul_add, hcard0]
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image seps weight ⟨S₀, hS₀_mem⟩
    have hS_sep : isSep S := (Finset.mem_filter.mp hS_mem).2
    have hS_weight_lt : weight S < p ^ h * (G.layerSet 0).card :=
      lt_of_le_of_lt (hS_min S₀ hS₀_mem) hS₀_weight
    have hS_no_mid : ∀ (i : ℕ), 1 ≤ i → ∀ (hih : i < h), Disjoint S (G.layerSet ⟨i, by omega⟩) := by
      intro i hi1 hih
      cases i with
      | zero => omega
      | succ j =>
      rw [Finset.disjoint_left]
      intro m_bad hmS hm_layer
      let li_prev : Fin (h + 1) := (⟨j, by omega⟩ : Fin h).castSucc
      let li : Fin (h + 1) := (⟨j, by omega⟩ : Fin h).succ
      let li_next : Fin (h + 1) := (⟨j + 1, by omega⟩ : Fin h).succ
      let X : Finset G.V :=
        (G.layerSet li_prev).filter fun x ↦ ∃ a₀ ∈ G.layerSet 0, ReachAvoiding S a₀ x
      let Z : Finset G.V :=
        (G.layerSet li_next).filter fun z ↦ ∃ aₕ ∈ G.layerSet ih, ReachAvoiding S z aₕ
      let M : Finset G.V := (S ∩ G.layerSet li).filter fun m ↦
        (∃ x ∈ X, G.adj x m) ∧ (∃ z ∈ Z, G.adj m z)
      have hM_sub_S : M ⊆ S := (Finset.filter_subset _ _).trans Finset.inter_subset_left
      have hM_sub_Vi : M ⊆ G.layerSet li :=
        (Finset.filter_subset _ _).trans Finset.inter_subset_right
      have hM_ne : M.Nonempty := by
        by_contra hM_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hM_emp
        have hm_notM : m_bad ∉ M := by rw [hM_emp]; exact Finset.notMem_empty _
        have hS'_sep : isSep (S \ {m_bad}) := by
          intro a₀ aₕ ha₀ haₕ hpath
          have hla₀ : (G.layer a₀).val = 0 := congrArg Fin.val (mem_layerSet_iff.mp ha₀)
          have hlaₕ : (G.layer aₕ).val = h := congrArg Fin.val (mem_layerSet_iff.mp haₕ)
          have hsub_bad : S \ {m_bad} ⊆ S \ {m_bad} := Subset.rfl
          have hm_bad_sub : ({m_bad} : Finset G.V) ⊆ G.layerSet li :=
            Finset.singleton_subset_iff.mpr hm_layer
          obtain ⟨x, m, z, hux, hxm, hm_in, hmz, hzv, _, _⟩ :=
            reachAvoiding_split_layer_set hsub_bad hm_bad_sub (by dsimp [li]; omega)
              (by dsimp [li]; omega) hpath (hS_sep ha₀ haₕ)
          obtain ⟨hm_eq, hmS'⟩ := Finset.mem_inter.mp hm_in
          rw [Finset.mem_singleton] at hm_eq
          subst hm_eq
          have hlm : (G.layer m).val = j + 1 := congrArg Fin.val (mem_layerSet_iff.mp hm_layer)
          have hstep_xm := G.adj_layer hxm
          have hstep_mz := G.adj_layer hmz
          have hxX : x ∈ X := Finset.mem_filter.mpr
            ⟨mem_layerSet_iff.mpr (Fin.ext (by dsimp [li_prev]; omega)), a₀, ha₀, hux⟩
          have hzZ : z ∈ Z := Finset.mem_filter.mpr
            ⟨mem_layerSet_iff.mpr (Fin.ext (by dsimp [li_next]; omega)), aₕ, haₕ, hzv⟩
          have hmM : m ∈ M := Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨hmS', hm_layer⟩, ⟨x, hxX, hxm⟩, ⟨z, hzZ, hmz⟩⟩
          exact hm_notM hmM
        have hS'_mem : S \ {m_bad} ∈ seps :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS'_sep⟩
        have hw_lt : weight (S \ {m_bad}) < weight S := by
          have hc_pos : 0 < c m_bad := Nat.mul_pos (pow_pos hp_pos _) (pow_pos hq_pos _)
          have hadd := Finset.add_sum_erase S c hmS
          have hsub : S \ {m_bad} = S.erase m_bad := Finset.sdiff_singleton_eq_erase m_bad S
          rw [hsub]
          dsimp only [weight]
          omega
        exact absurd (hS_min _ hS'_mem) (not_le_of_gt hw_lt)
      obtain ⟨m₀, hm₀M⟩ := hM_ne
      obtain ⟨_, ⟨x₀, hx₀X, hx₀m₀⟩, ⟨z₀, hz₀Z, hm₀z₀⟩⟩ := Finset.mem_filter.mp hm₀M
      have hcomm_layer : IsPlunneckeCommutative
          (G.layerRel ⟨j, by omega⟩) (G.layerRel ⟨j + 1, by omega⟩) := hcomm j (by omega)
      have hX_sub_V : ∀ x ∈ X, x ∈ G.layerSet li_prev := fun x hx ↦ (Finset.mem_filter.mp hx).1
      have hM_sub_V : ∀ m ∈ M, m ∈ G.layerSet li := fun m hm ↦ hM_sub_Vi hm
      have hZ_sub_V : ∀ z ∈ Z, z ∈ G.layerSet li_next := fun z hz ↦ (Finset.mem_filter.mp hz).1
      let X_sub : Set {v : G.V // v ∈ G.layerSet li_prev} := {x | x.1 ∈ X}
      let M_sub : Set {v : G.V // v ∈ G.layerSet li} := {m | m.1 ∈ M}
      let Z_sub : Set {v : G.V // v ∈ G.layerSet li_next} := {z | z.1 ∈ Z}
      have hM_closed : ∀ x ∈ X_sub, ∀ m : {v : G.V // v ∈ G.layerSet li}, ∀ z ∈ Z_sub,
          G.layerRel ⟨j, by omega⟩ x m → G.layerRel ⟨j + 1, by omega⟩ m z → m ∈ M_sub := by
        intro x hx m z hz hxm hmz
        obtain ⟨a₀, ha₀, ha₀x⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨aₕ, haₕ, hzaₕ⟩ := (Finset.mem_filter.mp hz).2
        have hmS : m.1 ∈ S := by
          by_contra hm_notS
          have ha₀m := ReachAvoiding.tail ha₀x hxm hm_notS
          have hmzh := reachAvoiding_step hm_notS hmz (reachAvoiding_start_notMem hzaₕ)
          exact hS_sep ha₀ haₕ (reachAvoiding_trans ha₀m (reachAvoiding_trans hmzh hzaₕ))
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hmS, m.2⟩, ⟨x.1, hx, hxm⟩, ⟨z.1, hz, hmz⟩⟩
      have hcomm_XMZ : IsPlunneckeCommutative
          (fun (x : X) (m : M) ↦ G.adj x.1 m.1) (fun (m : M) (z : Z) ↦ G.adj m.1 z.1) := by
        have hres := isPlunneckeCommutative_restrict hcomm_layer hM_closed
        let eX : X ≃ X_sub :=
          { toFun := fun x ↦ ⟨⟨x.1, hX_sub_V x.1 x.2⟩, x.2⟩
            invFun := fun x ↦ ⟨x.1.1, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let eM : M ≃ M_sub :=
          { toFun := fun m ↦ ⟨⟨m.1, hM_sub_V m.1 m.2⟩, m.2⟩
            invFun := fun m ↦ ⟨m.1.1, m.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let eZ : Z ≃ Z_sub :=
          { toFun := fun z ↦ ⟨⟨z.1, hZ_sub_V z.1 z.2⟩, z.2⟩
            invFun := fun z ↦ ⟨z.1.1, z.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        refine ⟨?_, ?_⟩
        · intro m z hmz n x hinj hx
          have hmz' : G.layerRel ⟨j + 1, by omega⟩ (eM m).1 (eZ z).1 := hmz
          obtain ⟨b, hb_inj, hb₁, hb₂⟩ := hres.1 hmz' n (fun k ↦ eX (x k))
            (fun a b hab ↦ hinj (eX.injective hab)) hx
          refine ⟨fun k ↦ eM.symm (b k), fun a b hab ↦ hb_inj (eM.symm.injective hab), hb₁, hb₂⟩
        · intro m x hxm n z hinj hz
          have hxm' : G.layerRel ⟨j, by omega⟩ (eX x).1 (eM m).1 := hxm
          obtain ⟨b, hb_inj, hb₂, hb₁⟩ := hres.2 hxm' n (fun k ↦ eZ (z k))
            (fun a b hab ↦ hinj (eZ.injective hab)) hz
          refine ⟨fun k ↦ eM.symm (b k), fun a b hab ↦ hb_inj (eM.symm.injective hab), hb₂, hb₁⟩
      have hp_gt_M : Fintype.card M < p := by
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ M).trans_lt hp_gt_card
      have hq_gt_M : Fintype.card M < q := by
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ M).trans_lt hq_gt_card
      obtain ⟨R_sub, Z_sub', hRZ_sep, hRZ_lt⟩ := exists_cut_push_three_layer hcomm_XMZ hp_pos hq_pos
        hp_coprime hp_gt_M hq_gt_M ⟨⟨x₀, hx₀X⟩, ⟨m₀, hm₀M⟩, ⟨z₀, hz₀Z⟩, hx₀m₀, hm₀z₀⟩
      let R₀ : Finset G.V := R_sub.image Subtype.val
      let Z₀ : Finset G.V := Z_sub'.image Subtype.val
      have hR₀_card : R₀.card = R_sub.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hZ₀_card : Z₀.card = Z_sub'.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hM_card : Fintype.card M = M.card := Fintype.card_coe M
      let S' : Finset G.V := (S \ M) ∪ R₀ ∪ Z₀
      have hS'_sep : isSep S' := by
        intro a₀ aₕ ha₀ haₕ hpath
        have hla₀ : (G.layer a₀).val = 0 := congrArg Fin.val (mem_layerSet_iff.mp ha₀)
        have hlaₕ : (G.layer aₕ).val = h := congrArg Fin.val (mem_layerSet_iff.mp haₕ)
        have hsub_S' : S \ M ⊆ S' :=
          Finset.subset_union_left.trans Finset.subset_union_left
        obtain ⟨x, m, z, hux, hxm, hm_in, hmz, hzv, hx_not, hz_not⟩ :=
          reachAvoiding_split_layer_set hsub_S' hM_sub_Vi (by dsimp [li]; omega)
            (by dsimp [li]; omega) hpath (hS_sep ha₀ haₕ)
        obtain ⟨hmM, _⟩ := Finset.mem_inter.mp hm_in
        have hlm : (G.layer m).val = j + 1 := congrArg Fin.val (mem_layerSet_iff.mp (hM_sub_Vi hmM))
        have hstep_xm := G.adj_layer hxm
        have hstep_mz := G.adj_layer hmz
        have hxX : x ∈ X := Finset.mem_filter.mpr
          ⟨mem_layerSet_iff.mpr (Fin.ext (by dsimp [li_prev]; omega)), a₀, ha₀, hux⟩
        have hzZ : z ∈ Z := Finset.mem_filter.mpr
          ⟨mem_layerSet_iff.mpr (Fin.ext (by dsimp [li_next]; omega)), aₕ, haₕ, hzv⟩
        rcases hRZ_sep ⟨x, hxX⟩ ⟨m, hmM⟩ ⟨z, hzZ⟩ hxm hmz with hxR | hzZ'
        · exact hx_not (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨x, hxX⟩, hxR, rfl⟩)))
        · exact hz_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨z, hzZ⟩, hzZ', rfl⟩))
      have hS'_mem : S' ∈ seps :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS'_sep⟩
      have hw_R₀ : weight R₀ = p ^ (h - j) * q ^ j * R₀.card := by
        calc weight R₀ = ∑ _ ∈ R₀, p ^ (h - j) * q ^ j := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
              have hly : (G.layer y.1).val = j :=
                congrArg Fin.val (mem_layerSet_iff.mp (hX_sub_V y.1 y.2))
              simp [c, hly]
          _ = p ^ (h - j) * q ^ j * R₀.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hw_Z₀ : weight Z₀ = p ^ (h - (j + 2)) * q ^ (j + 2) * Z₀.card := by
        calc weight Z₀ = ∑ _ ∈ Z₀, p ^ (h - (j + 2)) * q ^ (j + 2) := by
              refine Finset.sum_congr rfl fun z hz ↦ ?_
              rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
              have hly : (G.layer y.1).val = j + 2 :=
                congrArg Fin.val (mem_layerSet_iff.mp (hZ_sub_V y.1 y.2))
              simp [c, hly]
          _ = p ^ (h - (j + 2)) * q ^ (j + 2) * Z₀.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hw_M : weight M = p ^ (h - (j + 1)) * q ^ (j + 1) * M.card := by
        calc weight M = ∑ _ ∈ M, p ^ (h - (j + 1)) * q ^ (j + 1) := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hlm : (G.layer m).val = j + 1 :=
                congrArg Fin.val (mem_layerSet_iff.mp (hM_sub_Vi hm))
              simp [c, hlm]
          _ = p ^ (h - (j + 1)) * q ^ (j + 1) * M.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hw_RZ_lt_M : weight R₀ + weight Z₀ < weight M := by
        let fac : ℕ := p ^ (h - (j + 2)) * q ^ j
        have hfac_pos : 0 < fac := Nat.mul_pos (pow_pos hp_pos _) (pow_pos hq_pos _)
        have hpow_R : p ^ (h - j) * q ^ j = fac * p ^ 2 := by
          have h1 : h - j = (h - (j + 2)) + 2 := by omega
          rw [h1, pow_add]; ring
        have hpow_Z : p ^ (h - (j + 2)) * q ^ (j + 2) = fac * q ^ 2 := by
          rw [show j + 2 = j + 2 from rfl, pow_add]; ring
        have hpow_M : p ^ (h - (j + 1)) * q ^ (j + 1) = fac * (p * q) := by
          have h1 : h - (j + 1) = (h - (j + 2)) + 1 := by omega
          rw [h1, pow_succ, pow_succ]; ring
        rw [hw_R₀, hw_Z₀, hw_M, hpow_R, hpow_Z, hpow_M, hR₀_card, hZ₀_card]
        rw [hM_card] at hRZ_lt
        calc fac * p ^ 2 * R_sub.card + fac * q ^ 2 * Z_sub'.card
            = fac * (p ^ 2 * R_sub.card + q ^ 2 * Z_sub'.card) := by ring
          _ < fac * (p * q * M.card) := Nat.mul_lt_mul_of_pos_left hRZ_lt hfac_pos
          _ = fac * (p * q) * M.card := by ring
      have hw_S'_lt : weight S' < weight S := by
        have hw_sdiff : weight (S \ M) + weight M = weight S := by
          dsimp only [weight]
          rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hM_sub_S]
        have hw_union_le : ∀ A B : Finset G.V, weight (A ∪ B) ≤ weight A + weight B := by
          intro A B
          dsimp only [weight]
          rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
          exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _
        have h1 : weight S' ≤ weight ((S \ M) ∪ R₀) + weight Z₀ :=
          hw_union_le ((S \ M) ∪ R₀) Z₀
        have h2 : weight ((S \ M) ∪ R₀) ≤ weight (S \ M) + weight R₀ :=
          hw_union_le (S \ M) R₀
        omega
      exact absurd (hS_min S' hS'_mem) (not_le_of_gt hw_S'_lt)
    let S₀' : Finset G.V := S ∩ G.layerSet 0
    let Sₕ' : Finset G.V := S ∩ G.layerSet ih
    have hS_split : S = S₀' ∪ Sₕ' := by
      ext v
      simp only [S₀', Sₕ', Finset.mem_union, Finset.mem_inter, mem_layerSet_iff]
      constructor
      · intro hvS
        have hlayer : G.layer v = 0 ∨ G.layer v = ih := by
          by_contra hnot
          push Not at hnot
          have hlt_h : (G.layer v).val < h := by
            have := (G.layer v).isLt
            have hne_h : (G.layer v).val ≠ h := fun heq ↦ hnot.2 (Fin.ext heq)
            omega
          have hge_1 : 1 ≤ (G.layer v).val := by
            have hne_0 : (G.layer v).val ≠ 0 := fun heq ↦ hnot.1 (Fin.ext heq)
            omega
          have hdisj := hS_no_mid (G.layer v).val hge_1 hlt_h
          exact (Finset.disjoint_left.mp hdisj hvS) (mem_layerSet_iff.mpr (Fin.ext rfl))
        rcases hlayer with h0 | hh'
        · exact Or.inl ⟨hvS, h0⟩
        · exact Or.inr ⟨hvS, hh'⟩
      · rintro (⟨hvS, _⟩ | ⟨hvS, _⟩) <;> exact hvS
    have hS_disj : Disjoint S₀' Sₕ' := by
      rw [Finset.disjoint_left]
      intro v hv0 hvh
      have hl0 : (G.layer v).val = 0 :=
        congrArg Fin.val (mem_layerSet_iff.mp (Finset.mem_inter.mp hv0).2)
      have hlh : (G.layer v).val = h :=
        congrArg Fin.val (mem_layerSet_iff.mp (Finset.mem_inter.mp hvh).2)
      omega
    have hw_S_eq : weight S = p ^ h * S₀'.card + q ^ h * Sₕ'.card := by
      simp only [weight, hS_split, Finset.sum_union hS_disj]
      have hsum0 : ∑ v ∈ S₀', c v = p ^ h * S₀'.card := by
        calc ∑ v ∈ S₀', c v = ∑ _ ∈ S₀', p ^ h := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              have hl0 : (G.layer v).val = 0 :=
                congrArg Fin.val (mem_layerSet_iff.mp (Finset.mem_inter.mp hv).2)
              simp [c, hl0]
          _ = p ^ h * S₀'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hsumh : ∑ v ∈ Sₕ', c v = q ^ h * Sₕ'.card := by
        calc ∑ v ∈ Sₕ', c v = ∑ _ ∈ Sₕ', q ^ h := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              have hlh : (G.layer v).val = h :=
                congrArg Fin.val (mem_layerSet_iff.mp (Finset.mem_inter.mp hv).2)
              simp [c, hlh]
          _ = q ^ h * Sₕ'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum0, hsumh]
    let X : Finset G.V := G.layerSet 0 \ S₀'
    have hX_sub : X ⊆ G.layerSet 0 := Finset.sdiff_subset
    have hS₀'_sub : S₀' ⊆ G.layerSet 0 := Finset.inter_subset_right
    have hcard_split : S₀'.card + X.card = (G.layerSet 0).card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card hS₀'_sub
    have hX_ne : X.Nonempty := by
      by_contra hX_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hX_emp
      have hcard0 : S₀'.card = (G.layerSet 0).card := by
        rw [hX_emp, Finset.card_empty, add_zero] at hcard_split
        exact hcard_split
      rw [hw_S_eq, hcard0] at hS_weight_lt
      linarith [Nat.zero_le (q ^ h * Sₕ'.card)]
    have him_sub_Sh : G.im X (G.layerSet ih) ⊆ Sₕ' := by
      intro w hw
      obtain ⟨hw_l, x, hx, hxw⟩ := DirectedGraph.mem_im_iff.mp hw
      have hx0 : x ∈ G.layerSet 0 := hX_sub hx
      have hx_notS : x ∉ S := fun hxS ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hxS, hx0⟩)
      by_contra hw_notSh
      have hw_notS : w ∉ S := fun hwS ↦ hw_notSh (Finset.mem_inter.mpr ⟨hwS, hw_l⟩)
      have hreach_av : ReachAvoiding S x w := by
        have hxl : (G.layer x).val = 0 := congrArg Fin.val (mem_layerSet_iff.mp hx0)
        have hwl : (G.layer w).val = h := congrArg Fin.val (mem_layerSet_iff.mp hw_l)
        have hhelper : ∀ {u v : G.V}, G.Reachable u v → u ∉ S →
            (∀ y : G.V, G.Reachable u y → G.Reachable y v → y = u ∨ y = v ∨ y ∉ S) →
            v ∉ S → ReachAvoiding S u v := by
          intro u v huv huS hmid hvS
          induction huv with
          | refl => exact ReachAvoiding.refl huS
          | @tail b c hub hbc ih_ind =>
            have hb_notS : b ∉ S := by
              rcases hmid b hub (G.reachable_single hbc) with rfl | hbc_eq | hbS
              · exact huS
              · have := G.adj_layer hbc; rw [hbc_eq] at this; omega
              · exact hbS
            refine ReachAvoiding.tail (ih_ind (fun y huy hyb ↦ ?_) hb_notS) hbc hvS
            rcases hmid y huy (G.reachable_trans hyb (G.reachable_single hbc)) with rfl | hyc | hyS
            · exact Or.inl rfl
            · have := G.layer_le_of_reachable hyb
              have := G.adj_layer hbc
              rw [hyc] at *
              omega
            · exact Or.inr (Or.inr hyS)
        refine hhelper hxw hx_notS (fun y hxy hyw ↦ ?_) hw_notS
        have hly_ge := G.layer_le_of_reachable hxy
        have hly_le := G.layer_le_of_reachable hyw
        rcases eq_or_lt_of_le hly_ge with h0 | hpos
        · exact Or.inl (G.eq_of_reachable_same_layer hxy (Fin.ext h0)).symm
        · rcases eq_or_lt_of_le hly_le with hh' | hlt'
          · exact Or.inr (Or.inl (G.eq_of_reachable_same_layer hyw (Fin.ext hh')))
          · right; right
            intro hyS
            exact (Finset.disjoint_left.mp (hS_no_mid (G.layer y).val (by omega) (by omega)) hyS)
              (mem_layerSet_iff.mpr (Fin.ext rfl))
      exact hS_sep hx0 hw_l hreach_av
    have hlt_pow : q ^ h * (G.im X (G.layerSet ih)).card < p ^ h * X.card := by
      have hcard_le : (G.im X (G.layerSet ih)).card ≤ Sₕ'.card := Finset.card_le_card him_sub_Sh
      have h1 : p ^ h * S₀'.card + q ^ h * (G.im X (G.layerSet ih)).card ≤ weight S := by
        rw [hw_S_eq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcard_le) _
      have h2 : weight S < p ^ h * S₀'.card + p ^ h * X.card := by
        rw [← Nat.mul_add, hcard_split]
        exact hS_weight_lt
      linarith
    have hratio_lt : ((G.im X (G.layerSet ih)).card : ℝ) / X.card < ((p : ℝ) / q) ^ h := by
      have hX_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX_ne.card_pos
      have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ h := pow_pos (Nat.cast_pos.mpr hq_pos) h
      rw [div_pow, div_lt_div_iff₀ hX_pos hq_pow_pos]
      exact_mod_cast (by simpa [mul_comm] using hlt_pow :
        (G.im X (G.layerSet ih)).card * q ^ h < p ^ h * X.card)
    have hcontra := (G.magRatio_le_div hX_ne hX_sub).trans_lt (hratio_lt.trans hpq_pow_lt_Dh)
    exact lt_irrefl _ hcontra

end LayeredGraph

end Papers.arxiv_1309_2191
