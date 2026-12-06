module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingqing Zhai, Huiqiu Lin, Shicai Gong, "Spectral conditions for the existence of specified paths
and cycles in graphs", arXiv:1309.6700 (v1, 2013-09-25), https://arxiv.org/abs/1309.6700.
Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1309_6700.LayerLemmas
public import PaperLib.Combinatorics.SpectralGraph.CaoHong

/-!
# Bipartite Spectral Radius Theorems (Theorems 2.1 and 2.2) for `arXiv:1309.6700`

This module formalizes the bipartite spectral radius bounds and extremal characterizations of
Zhai--Lin--Gong (`arXiv:1309.6700v1`), Section 2 (under `namespace Papers.arxiv_1309_6700`):

1. **General bipartite extremal characterization (disconnected graphs included)**:
   `IsBipartite.adjSpectralRadius_eq_sqrt_div_two_mul_iff`.
2. **Theorem 2.1 (`main.tex:324-331`, `C_t`-free bipartite graphs)**:
   `IsBipartite.adjSpectralRadius_of_free_cycleGraph`.
3. **Theorem 2.2 (`main.tex:369-377`, `P_t`-free bipartite graphs)**:
   `IsBipartite.adjSpectralRadius_of_free_pathGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1309.6700v1`), Section 2:
Theorem 2.1 (lines 324--367) and Theorem 2.2 (lines 369--407).

## Formalization Notes

1. In the proof of Theorem 2.1(ii) (`main.tex`, lines 342--343), the claim that `G` contains no
   copy of `P_{2k+1}` with both endpoints in `N(u)` holds inside the `u`-avoiding induced subgraph
   `G[N(u) ∪ N^2(u)]` (`not_hasPathEndpointsIn_induce_of_free_cycleGraph`), though not
   necessarily in `G` itself when the path passes through `u`.
2. In Theorem 2.2(ii) (`main.tex`, lines 374--376), at `t = 3` (`k = ⌊(3 - 2) / 2⌋ = 0`), the
   `3`-vertex `P_3`-free bipartite graph `K_2 ⊕ K_1` has spectral radius `1 > 0 = √(0 · 3)`.
   Accordingly, Theorem 2.2(ii) carries the sharp guard `t ≠ 3` (which covers `t = 2` and all
   `t ≥ 4`, while `t = 0, 1` are vacuous under `P_t`-freeness on `n ≥ t` vertices).
-/

public section

namespace Papers.arxiv_1309_6700

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. General Bipartite Extremal Equivalence and Algebraic Helpers -/

section Helpers

private lemma iso_completeBipartiteGraph_zero_of_eq_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G = ⊥) {m : ℕ} (hm : Fintype.card V = m) :
    Nonempty (G ≃g _root_.completeBipartiteGraph (Fin 0) (Fin m)) := by
  let e : V ≃ Fin 0 ⊕ Fin m := Fintype.equivOfCardEq (by simp [hm])
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  rw [hG, bot_adj, iff_false]
  intro hadj
  rcases hea : e a with x | y <;> rcases heb : e b with x' | y'
  · exact x.elim0
  · exact x.elim0
  · exact x'.elim0
  · simp [hea, heb] at hadj

private lemma eq_bot_of_free_pathGraph_two {V : Type*} {G : SimpleGraph V}
    (hfree : (SimpleGraph.pathGraph 2).Free G) : G = ⊥ := by
  classical
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  refine hfree ⟨{
    toHom := ⟨fun i ↦ if i = 0 then u else v, fun {a b} hab ↦ ?_⟩
    injective' := fun a b heq ↦ ?_ }⟩
  · fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] at hab
    · exact hadj
    · exact hadj.symm
  · fin_cases a <;> fin_cases b <;> simp_all [hadj.ne, hadj.ne.symm]

private lemma mul_div_two_mono {m n : ℕ} (hmn : m ≤ n) :
    (m / 2) * ((m + 1) / 2) ≤ (n / 2) * ((n + 1) / 2) :=
  Nat.mul_le_mul (Nat.div_le_div_right hmn) (Nat.div_le_div_right (by omega))

private lemma mul_div_two_strictMono {m n : ℕ} (hn : 2 ≤ n) (hmn : m < n) :
    (m / 2) * ((m + 1) / 2) < (n / 2) * ((n + 1) / 2) := by
  have hm1 : (m / 2) * ((m + 1) / 2) ≤ ((n - 1) / 2) * (((n - 1) + 1) / 2) :=
    mul_div_two_mono (by omega)
  let b := n - 1
  have hb : b = 2 * (b / 2) ∨ b = 2 * (b / 2) + 1 := by omega
  rcases hb with hb0 | hb1
  · have hq : 1 ≤ b / 2 ∨ b / 2 = 0 := by omega
    have h1 : (b + 1) / 2 = b / 2 := by omega
    have h2 : n / 2 = b / 2 := by omega
    have h3 : (n + 1) / 2 = b / 2 + 1 := by omega
    rw [h1] at hm1
    rw [h2, h3]
    rcases hq with hq1 | hq0
    · nlinarith
    · omega
  · have h1 : (b + 1) / 2 = b / 2 + 1 := by omega
    have h2 : n / 2 = b / 2 + 1 := by omega
    have h3 : (n + 1) / 2 = b / 2 + 1 := by omega
    rw [h1] at hm1
    rw [h2, h3]
    nlinarith

private lemma connected_of_connectedComponent_card_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (c : G.ConnectedComponent) [Fintype c.supp]
    (hc : Fintype.card c.supp = Fintype.card V) : G.Connected := by
  classical
  have hcard : (Finset.univ.filter fun v : V ↦ v ∈ c.supp).card = Fintype.card c.supp := by
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩
  have huniv : Finset.univ.filter (fun v : V ↦ v ∈ c.supp) = Finset.univ :=
    Finset.eq_univ_of_card _ (hcard.trans hc)
  have hall : ∀ v : V, v ∈ c.supp := fun v ↦
    (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ v)).2
  obtain ⟨v₀, _⟩ := c.nonempty_supp
  have : Nonempty V := ⟨v₀⟩
  exact ⟨fun u v ↦ ConnectedComponent.exact (((c.mem_supp_iff u).mp (hall u)).trans
    ((c.mem_supp_iff v).mp (hall v)).symm)⟩

/-- For any finite bipartite simple graph `G` (connected or not),
`G.adjSpectralRadius = √(⌊n / 2⌋ · ⌈n / 2⌉)` holds if and only if
`G ≃g K_{⌊n / 2⌋, ⌈n / 2⌉}`. -/
theorem IsBipartite.adjSpectralRadius_eq_sqrt_div_two_mul_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    G.adjSpectralRadius =
      Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ↔
      Nonempty (G ≃g _root_.completeBipartiteGraph (Fin (Fintype.card V / 2))
        (Fin ((Fintype.card V + 1) / 2))) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · by_cases hcard0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
      have hbot : G = ⊥ := Subsingleton.elim G ⊥
      have h0 : Fintype.card V / 2 = 0 := by omega
      have h1 : (Fintype.card V + 1) / 2 = 0 := by omega
      rw [h0, h1]
      exact iso_completeBipartiteGraph_zero_of_eq_bot hbot hcard0
    · by_cases hcard1 : Fintype.card V = 1
      · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
        have hbot : G = ⊥ := by
          ext u v; simp only [bot_adj, iff_false]; intro hadj
          exact hadj.ne (Subsingleton.elim u v)
        have h0 : Fintype.card V / 2 = 0 := by omega
        have h1 : (Fintype.card V + 1) / 2 = 1 := by omega
        rw [h0, h1]
        exact iso_completeBipartiteGraph_zero_of_eq_bot hbot hcard1
      · have hn2 : 2 ≤ Fintype.card V := by omega
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨c, hc⟩ := exists_connectedComponent_adjSpectralRadius_eq G
        have hceq : c.toSimpleGraph.adjSpectralRadius = G.adjSpectralRadius :=
          (adjSpectralRadius_congr _ _).trans hc
        have hcbip : c.toSimpleGraph.IsBipartite :=
          hbip.elim fun f ↦ ⟨f.comp c.toSimpleGraph_hom⟩
        have hcm : Fintype.card c.supp = Fintype.card V := by
          by_contra hne
          have hlt : Fintype.card c < Fintype.card V :=
            lt_of_le_of_ne (Fintype.card_subtype_le _) hne
          have hcle := hcbip.adjSpectralRadius_le_sqrt_div_two_mul
          rw [hceq] at hcle
          have hmul_lt : (Fintype.card c / 2) * ((Fintype.card c + 1) / 2) <
              (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) :=
            mul_div_two_strictMono hn2 hlt
          have hsqrt_lt : Real.sqrt (((Fintype.card c / 2 : ℕ) : ℝ) *
                (((Fintype.card c + 1) / 2 : ℕ) : ℝ)) <
              Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) *
                (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) :=
            Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hmul_lt)
          linarith
        have hconn := connected_of_connectedComponent_card_eq c hcm
        exact (hconn.adjSpectralRadius_eq_sqrt_div_two_mul_iff_nonempty_iso hbip).mp heq
  · rw [φ.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin]

private lemma adjSpectralRadius_le_and_eq_completeBipartite_of_crossEdgeCount_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ Fintype.card V)
    (hbound : ∀ u : V, k ≤ (G.neighborFinset u).card → k - 1 ≤ (G.metricSphereFinset u 2).card →
      crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) ≤
        (k - 1) * (G.neighborFinset u).card + k * (G.metricSphereFinset u 2).card -
          k * (k - 1)) :
    G.adjSpectralRadius ≤ Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ∧
      (G.adjSpectralRadius = Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ↔
        Nonempty (G ≃g _root_.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))) := by
  classical
  let n := Fintype.card V
  have hkn : k ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  let d₁ : V → ℕ := fun u ↦ (G.neighborFinset u).card
  let d₂ : V → ℕ := fun u ↦ (G.metricSphereFinset u 2).card
  let e : V → ℕ := fun u ↦ crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2)
  let bZ : V → ℤ := fun u ↦ (d₁ u : ℤ) + (e u : ℤ) - (k : ℤ) * ((n - k : ℕ) : ℤ)
  have hbZ : ∀ u : V, bZ u ≤ 0 ∧ (bZ u = 0 → d₁ u + d₂ u = n - 1) := by
    intro u
    have hd12 : d₁ u + d₂ u ≤ n - 1 :=
      card_neighborFinset_add_card_metricSphereFinset_two_le G u
    have he_mul : e u ≤ d₁ u * d₂ u := crossEdgeCount_le_card_mul_card G _ _
    by_cases h1 : k ≤ d₁ u
    · by_cases h2 : k - 1 ≤ d₂ u
      · have hb : e u ≤ (k - 1) * d₁ u + k * d₂ u - k * (k - 1) := hbound u h1 h2
        have hge : k * (k - 1) ≤ (k - 1) * d₁ u + k * d₂ u := by nlinarith
        have hb_z : (e u : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * (d₁ u : ℤ) + (k : ℤ) * (d₂ u : ℤ) -
            (k : ℤ) * ((k - 1 : ℕ) : ℤ) := by
          zify [hge] at hb; exact hb
        have hle_z : bZ u ≤ (k : ℤ) * ((d₁ u : ℤ) + (d₂ u : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
          dsimp only [bZ]
          zify [hk, hkn, hn1] at hb_z ⊢; nlinarith
        have hdiff_nonpos : (d₁ u : ℤ) + (d₂ u : ℤ) - ((n - 1 : ℕ) : ℤ) ≤ 0 := by
          zify [hn1] at hd12 ⊢; omega
        have hk_pos : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        refine ⟨hle_z.trans (mul_nonpos_of_nonneg_of_nonpos (by omega) hdiff_nonpos), fun heq ↦ ?_⟩
        rw [heq] at hle_z
        have h1' : 0 ≤ (d₁ u : ℤ) + (d₂ u : ℤ) - ((n - 1 : ℕ) : ℤ) := by nlinarith
        zify [hn1]; omega
      · have hlt2 : d₂ u + 1 ≤ k - 1 := by omega
        have hk2 : 2 ≤ k := by omega
        have hsum_le : d₁ u + (d₂ u + 1) ≤ n := by omega
        have hb_mul : d₁ u + e u ≤ d₁ u * (d₂ u + 1) := by nlinarith
        have hnb_mul : d₁ u * (d₂ u + 1) ≤ (n - (d₂ u + 1)) * (d₂ u + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hstrict : bZ u ≤ -3 := by
          dsimp only [bZ]
          have h1z : (d₁ u : ℤ) + (e u : ℤ) ≤ ((n : ℤ) - ((d₂ u : ℤ) + 1)) * ((d₂ u : ℤ) + 1) := by
            have hle := hb_mul.trans hnb_mul
            zify [show d₂ u + 1 ≤ n by omega] at hle; exact hle
          have h2z : (d₂ u : ℤ) + 1 ≤ (k : ℤ) - 1 := by omega
          have h3z : (2 : ℤ) * (k : ℤ) + 2 ≤ (n : ℤ) := by exact_mod_cast hn
          zify [hkn]; nlinarith
        exact ⟨by omega, fun heq ↦ by omega⟩
    · have hlt1 : d₁ u + 1 ≤ k := by omega
      have h1_le : 1 + d₂ u ≤ n - d₁ u := by omega
      have hmul1 : d₁ u + e u ≤ d₁ u * (1 + d₂ u) := by nlinarith
      have hmul2 : d₁ u * (1 + d₂ u) ≤ d₁ u * (n - d₁ u) := Nat.mul_le_mul_left _ h1_le
      have hstrict : bZ u ≤ -3 := by
        dsimp only [bZ]
        have h1z : (d₁ u : ℤ) + (e u : ℤ) ≤ (d₁ u : ℤ) * ((n : ℤ) - (d₁ u : ℤ)) := by
          have hle := hmul1.trans hmul2
          zify [show d₁ u ≤ n by omega] at hle; exact hle
        have h2z : (d₁ u : ℤ) ≤ (k : ℤ) - 1 := by omega
        have h3z : (2 : ℤ) * (k : ℤ) + 2 ≤ (n : ℤ) := by exact_mod_cast hn
        zify [hkn]; nlinarith
      exact ⟨by omega, fun heq ↦ by omega⟩
  have hrow_eq : ∀ u : V,
      ((∑ w : V, (G.adjMatrix ℝ ^ 2) u w) - (k : ℝ) * ((n - k : ℕ) : ℝ)) = (bZ u : ℝ) := by
    intro u
    rw [sum_adjMatrix_sq_row_eq_of_isBipartite hbip u]
    dsimp only [bZ, d₁, e]; push_cast; ring
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨u₀, hu₀_ne⟩ := Function.ne_iff.mp hx_ne
  have hu₀_pos : 0 < x u₀ := (hx_nn u₀).lt_of_ne' hu₀_ne
  have hx_sum_pos : 0 < ∑ u : V, x u :=
    lt_of_lt_of_le hu₀_pos (Finset.single_le_sum (fun u _ ↦ hx_nn u) (Finset.mem_univ u₀))
  have hid := adjSpectralRadius_sq_sub_mul_sum_eq heig ((k : ℝ) * ((n - k : ℕ) : ℝ))
  simp_rw [hrow_eq] at hid
  have hsum_nonpos : ∑ u : V, (bZ u : ℝ) * x u ≤ 0 :=
    Finset.sum_nonpos fun u _ ↦
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (hbZ u).1) (hx_nn u)
  have hsq_le : G.adjSpectralRadius ^ 2 ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) := by
    have hmul_le : (G.adjSpectralRadius ^ 2 - (k : ℝ) * ((n - k : ℕ) : ℝ)) * ∑ u : V, x u ≤ 0 :=
      hid.symm ▸ hsum_nonpos
    nlinarith [nonpos_of_mul_nonpos_left hmul_le hx_sum_pos]
  refine ⟨Real.le_sqrt_of_sq_le hsq_le, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩⟩
  · have hsq_eq : G.adjSpectralRadius ^ 2 = (k : ℝ) * ((n - k : ℕ) : ℝ) := by
      rw [heq, Real.sq_sqrt (by positivity)]
    have hsum_zero : ∑ u : V, (-(bZ u : ℝ)) * x u = 0 := by
      have h0 : ∑ u : V, (bZ u : ℝ) * x u = 0 := by rw [← hid, hsq_eq, sub_self, zero_mul]
      calc ∑ u : V, (-(bZ u : ℝ)) * x u = -∑ u : V, (bZ u : ℝ) * x u := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [h0, neg_zero]
    have hterm_zero : ∀ u ∈ (Finset.univ : Finset V), (-(bZ u : ℝ)) * x u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        mul_nonneg (neg_nonneg.mpr (by exact_mod_cast (hbZ u).1)) (hx_nn u)).mp hsum_zero
    have hu₀_bZ : bZ u₀ = 0 := by
      have h0 := (mul_eq_zero.mp (hterm_zero u₀ (Finset.mem_univ u₀))).resolve_right hu₀_pos.ne'
      exact_mod_cast neg_eq_zero.mp h0
    have hu₀_deg : d₁ u₀ + d₂ u₀ = n - 1 := (hbZ u₀).2 hu₀_bZ
    have hreach : ∀ v : V, G.Reachable u₀ v := fun v ↦ by
      rcases (card_neighborFinset_add_card_metricSphereFinset_two_eq_iff G u₀).mp hu₀_deg v with
        rfl | hv1 | hv2
      · exact Reachable.refl _
      · exact ((mem_neighborFinset G u₀ v).mp hv1).reachable
      · exact exists_walk_of_edist_eq_coe (mem_metricSphereFinset_iff.mp hv2) |>.elim
          fun p _ ↦ p.reachable
    have hconn : G.Connected := ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
    have hx_pos : ∀ u : V, 0 < x u := hconn.pos_of_adjMatrix_mulVec_eq_smul hx_nn hx_ne heig
    have hall_deg : ∀ u : V, d₁ u + d₂ u = n - 1 := fun u ↦ by
      have h0 := (mul_eq_zero.mp (hterm_zero u (Finset.mem_univ u))).resolve_right (hx_pos u).ne'
      exact (hbZ u).2 (by exact_mod_cast neg_eq_zero.mp h0)
    obtain ⟨f⟩ := hbip
    let A : Finset V := Finset.univ.filter fun v ↦ f v = 0
    let B : Finset V := Finset.univ.filter fun v ↦ f v = 1
    have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
      simp only [A, B, Finset.mem_filter] at hvA hvB; omega
    have hcovAB : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
      have : f v = 0 ∨ f v = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hAB : G.IsBipartiteWith (A : Set V) (B : Set V) := by
      refine ⟨Finset.disjoint_coe.mpr hdisjAB, fun {a b} hab ↦ ?_⟩
      have hne : f a ≠ f b := f.valid hab
      rcases hcovAB a with ha | ha <;> rcases hcovAB b with hb | hb
      · simp only [A, Finset.mem_filter] at ha hb; exact absurd (ha.2.trans hb.2.symm) hne
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · simp only [B, Finset.mem_filter] at ha hb; exact absurd (ha.2.trans hb.2.symm) hne
    have hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ by
      rcases (card_neighborFinset_add_card_metricSphereFinset_two_eq_iff G a).mp (hall_deg a) b with
        hba | hb1 | hb2
      · exact False.elim (Finset.disjoint_left.mp hdisjAB ha (hba ▸ hb))
      · exact (mem_neighborFinset G a b).mp hb1
      · obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (mem_metricSphereFinset_iff.mp hb2)
        have hbA := ((IsBipartiteWith.walk_mem_parts hAB p).1 ha).1 ⟨1, by omega⟩
        exact absurd hbA (Finset.disjoint_right.mp hdisjAB hb)
    obtain ⟨ψ⟩ := completeBipartiteGraph_iso_of_forall_adj hAB hcovAB hall
    have hAB_sum : A.card + B.card = n := by
      have huniv : A ∪ B = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦
        (hcovAB v).elim (fun h ↦ Finset.mem_union_left B h) (fun h ↦ Finset.mem_union_right A h)
      rw [← Finset.card_union_of_disjoint hdisjAB, huniv, Finset.card_univ]
    have hAB_mul_real : (A.card : ℝ) * (B.card : ℝ) = (k : ℝ) * ((n - k : ℕ) : ℝ) := by
      have hψ := ψ.adjSpectralRadius_eq
      rw [adjSpectralRadius_completeBipartiteGraph_fin, heq] at hψ
      exact (Real.sqrt_inj (by positivity) (by positivity)).mp hψ.symm
    have hAB_mul : A.card * B.card = k * (n - k) := by exact_mod_cast hAB_mul_real
    have hroot : (A.card : ℤ) = k ∨ (A.card : ℤ) = (n - k : ℕ) := by
      have hfact : ((A.card : ℤ) - k) * ((A.card : ℤ) - ((n - k : ℕ) : ℤ)) = 0 := by
        zify [hkn] at hAB_sum hAB_mul ⊢; nlinarith
      exact (mul_eq_zero.mp hfact).elim (fun h ↦ Or.inl (sub_eq_zero.mp h))
        (fun h ↦ Or.inr (sub_eq_zero.mp h))
    rcases hroot with hAk | hAnk
    · have hA : A.card = k := by omega
      have hB : B.card = n - k := by omega
      exact ⟨ψ.trans (completeBipartiteGraphCongr (finCongr hA) (finCongr hB))⟩
    · have hA : A.card = n - k := by omega
      have hB : B.card = k := by omega
      let symm : _root_.completeBipartiteGraph (Fin A.card) (Fin B.card) ≃g
          _root_.completeBipartiteGraph (Fin B.card) (Fin A.card) :=
        { toEquiv := Equiv.sumComm _ _, map_rel_iff' := by rintro (a | b) (a' | b') <;> simp }
      exact ⟨(ψ.trans symm).trans (completeBipartiteGraphCongr (finCongr hB) (finCongr hA))⟩
  · rw [φ.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin]

end Helpers

/-! ### 2. Theorem 2.1 (`main.tex:324-331`): `C_t`-Free Bipartite Spectral Radius -/

section TheoremTwoOne

/-- **Theorem 2.1** (`main.tex:324-331`, source label `th3`): for any finite `C_t`-free bipartite
simple graph `G` on `n` vertices:
(i) if `t` is odd or `n < t`, then `G.adjSpectralRadius ≤ √(⌊n / 2⌋ · ⌈n / 2⌉)`, with equality
if and only if `G ≃g K_{⌊n / 2⌋, ⌈n / 2⌉}`;
(ii) if `t = 2 * k + 2` and `t ≤ n`, then `G.adjSpectralRadius ≤ √(k · (n - k))`, with equality
if and only if `G ≃g K_{k, n - k}`. -/
theorem IsBipartite.adjSpectralRadius_of_free_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {t : ℕ}
    (hfree : (SimpleGraph.cycleGraph t).Free G) :
    ((Odd t ∨ Fintype.card V < t) →
      G.adjSpectralRadius ≤
        Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ∧
        (G.adjSpectralRadius =
          Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ↔
          Nonempty (G ≃g _root_.completeBipartiteGraph (Fin (Fintype.card V / 2))
            (Fin ((Fintype.card V + 1) / 2))))) ∧
    (∀ {k : ℕ}, t = 2 * k + 2 → t ≤ Fintype.card V →
      G.adjSpectralRadius ≤ Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ∧
        (G.adjSpectralRadius = Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ↔
          Nonempty (G ≃g _root_.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))))) := by
  refine ⟨fun _ ↦ ⟨hbip.adjSpectralRadius_le_sqrt_div_two_mul,
      IsBipartite.adjSpectralRadius_eq_sqrt_div_two_mul_iff hbip⟩, fun {k} ht hn ↦ ?_⟩
  subst ht
  by_cases hk0 : k = 0
  · subst hk0
    classical
    have hle2 : SimpleGraph.cycleGraph 2 ≤ SimpleGraph.pathGraph 2 := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj, cycleGraph_adj]
    have hfreeP2 : (SimpleGraph.pathGraph 2).Free G := fun ⟨f⟩ ↦
      hfree ⟨f.comp (Copy.ofLE _ _ hle2)⟩
    have hbot : G = ⊥ := eq_bot_of_free_pathGraph_two hfreeP2
    have hbot_iso : Nonempty (G ≃g _root_.completeBipartiteGraph (Fin 0) (Fin (Fintype.card V))) :=
      iso_completeBipartiteGraph_zero_of_eq_bot hbot rfl
    have hrho : G.adjSpectralRadius = 0 := by
      obtain ⟨φ⟩ := hbot_iso
      rw [φ.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin]
      simp
    simp [hrho, hbot_iso]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    refine adjSpectralRadius_le_and_eq_completeBipartite_of_crossEdgeCount_le hbip hk1 hn
      fun u hkN1 hkN2 ↦ ?_
    classical
    let N₁ := G.neighborFinset u
    let N₂ := G.metricSphereFinset u 2
    let S : Finset V := N₁ ∪ N₂
    let H := G.induce (S : Set V)
    let X : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ N₁
    let Y : Finset S := Finset.univ.filter fun x ↦ x.1 ∈ N₂
    have hdisjN : Disjoint N₁ N₂ := by
      dsimp only [N₁, N₂]; rw [← metricSphereFinset_one]
      exact G.disjoint_metricSphereFinset (by decide)
    have hN₁_indep : G.IsIndepSet (N₁ : Set V) := by
      dsimp only [N₁]; rw [← metricSphereFinset_one]
      exact isIndepSet_metricSphereFinset_of_isBipartite hbip u 1
    have hXY : H.IsBipartiteWith (X : Set S) (Y : Set S) := by
      simpa [X, Y, S, H] using isBipartiteWith_induce_union_of_isIndepSet G hdisjN hN₁_indep
        (isIndepSet_metricSphereFinset_of_isBipartite hbip u 2)
    have hcov : ∀ x : S, x ∈ X ∨ x ∈ Y := fun x ↦ by
      rcases Finset.mem_union.mp x.2 with hx1 | hx2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩)
    have hXcard : X.card = N₁.card := by
      refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
        ⟨⟨v, Finset.mem_union_left N₂ hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hYcard : Y.card = N₂.card := by
      refine Finset.card_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
        ⟨⟨v, Finset.mem_union_right N₁ hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hE : H.edgeFinset.card = crossEdgeCount G N₁ N₂ :=
      card_edgeFinset_induce_union_eq_crossEdgeCount G hdisjN hN₁_indep
        (isIndepSet_metricSphereFinset_of_isBipartite hbip u 2)
    have hu_nS : u ∉ (S : Set V) := by
      intro hu; simp only [S, Finset.mem_coe, Finset.mem_union, N₁, N₂, mem_neighborFinset,
        mem_metricSphereFinset_iff] at hu
      rcases hu with huu | hu2
      · exact G.loopless.irrefl u huu
      · simp at hu2
    have hpath : ¬ HasPathEndpointsIn H (2 * k + 1) (X : Set S) := by
      have hnp := not_hasPathEndpointsIn_induce_of_free_cycleGraph hk1 hfree hu_nS
      convert hnp using 2
      ext x; simp [X, N₁]
    have hle := IsBipartiteWith.card_edgeFinset_le_of_not_hasPathEndpointsIn hXY hcov hk1
      (by rw [hXcard]; exact hkN1) (by rw [hYcard]; exact hkN2) hpath
    rwa [hE, hXcard, hYcard] at hle

end TheoremTwoOne

/-! ### 3. Theorem 2.2 (`main.tex:369-377`): `P_t`-Free Bipartite Spectral Radius -/

section TheoremTwoTwo

private noncomputable def iso_connectedComponent_sum_induce_compl {V : Type*}
    (G : SimpleGraph V) (c : G.ConnectedComponent) :
    G ≃g c.toSimpleGraph ⊕g G.induce (c.suppᶜ : Set V) := by
  classical
  let e : V ≃ c.supp ⊕ (c.suppᶜ : Set V) := (Equiv.Set.sumCompl c.supp).symm
  refine { toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }
  change (c.toSimpleGraph ⊕g G.induce (c.suppᶜ : Set V)).Adj (e u) (e v) ↔ G.Adj u v
  by_cases hu : u ∈ c.supp <;> by_cases hv : v ∈ c.supp
  · simp [e, Equiv.Set.sumCompl_symm_apply_of_mem, hu, hv, ConnectedComponent.toSimpleGraph]
  · simp only [e, Equiv.Set.sumCompl_symm_apply_of_mem hu,
      Equiv.Set.sumCompl_symm_apply_of_notMem hv, sum_adj]
    exact iff_of_false not_false fun hadj ↦ hv (c.mem_supp_of_adj_mem_supp hu hadj)
  · simp only [e, Equiv.Set.sumCompl_symm_apply_of_notMem hu,
      Equiv.Set.sumCompl_symm_apply_of_mem hv, sum_adj]
    exact iff_of_false not_false fun hadj ↦ hu (c.mem_supp_of_adj_mem_supp hv hadj.symm)
  · simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem, hu, hv]

private lemma pathGraph_five_case_of_component {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) {t k : ℕ} (hk : 1 ≤ k)
    (ht : t = 2 * k + 3) (htn : t ≤ Fintype.card V) (hfree : (SimpleGraph.pathGraph t).Free G)
    (hcomp : ∃ c : G.ConnectedComponent,
      Nonempty (c.toSimpleGraph ≃g _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1)))) :
    G.adjSpectralRadius ≤ Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ∧
      (G.adjSpectralRadius = Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ↔
        Nonempty (G ≃g _root_.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))) ∨
          (Fintype.card V = 5 ∧ t = 5 ∧
            Nonempty (G ≃g
              _root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g
                (⊥ : SimpleGraph (Fin 1))))) := by
  classical
  obtain ⟨c₀, ⟨φ₀⟩⟩ := hcomp
  have hc₀_card : Fintype.card c₀ = 2 * k + 2 := by
    have hc := Fintype.card_congr φ₀.toEquiv
    simp only [Fintype.card_sum, Fintype.card_fin] at hc; omega
  have hn_ge' : 2 * k + 3 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c_max, hc_max⟩ := exists_connectedComponent_adjSpectralRadius_eq G
  have hcm_eq : c_max.toSimpleGraph.adjSpectralRadius = G.adjSpectralRadius :=
    (adjSpectralRadius_congr _ _).trans hc_max
  have hk_ineq : (k + 1) ^ 2 ≤ k * (Fintype.card V - k) := by
    zify [show k ≤ Fintype.card V by omega]; nlinarith
  have hk_ineq_r : ((k : ℝ) + 1) ^ 2 ≤ (k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ) := by
    have h : ((k + 1 : ℕ) ^ 2 : ℝ) ≤ ((k * (Fintype.card V - k) : ℕ) : ℝ) := by
      exact_mod_cast hk_ineq
    push_cast at h; exact h
  have hk_eq_iff : (k + 1) ^ 2 = k * (Fintype.card V - k) ↔ k = 1 ∧ Fintype.card V = 5 := by
    constructor
    · intro heq
      have h1 : k = 1 := by zify [show k ≤ Fintype.card V by omega] at heq; nlinarith
      subst h1; omega
    · rintro ⟨rfl, hn5⟩; rw [hn5]; norm_num
  by_cases hcm_iso : Nonempty (c_max.toSimpleGraph ≃g
      _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1)))
  · obtain ⟨φ_max⟩ := hcm_iso
    have hrho_eq : G.adjSpectralRadius = (k : ℝ) + 1 := by
      rw [← hcm_eq, φ_max.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin]
      have : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k : ℝ) + 1) ^ 2 := by push_cast; ring
      rw [this, Real.sqrt_sq (by positivity)]
    have hle : G.adjSpectralRadius ≤ Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) := by
      rw [hrho_eq]
      exact Real.le_sqrt_of_sq_le hk_ineq_r
    refine ⟨hle, ⟨fun heq ↦ ?_, ?_⟩⟩
    · rw [hrho_eq] at heq
      have hsq : ((k : ℝ) + 1) ^ 2 = (k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ) := by
        have := congrArg (· ^ 2) heq
        rwa [Real.sq_sqrt (by positivity)] at this
      have hsq_nat : (k + 1) ^ 2 = k * (Fintype.card V - k) := by
        exact_mod_cast (show ((k + 1 : ℕ) ^ 2 : ℝ) = (k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ) by
          push_cast; exact hsq)
      obtain ⟨rfl, hn5⟩ := hk_eq_iff.mp hsq_nat
      right
      refine ⟨hn5, by omega, ?_⟩
      have hcm_card : Fintype.card c_max = 4 := by
        have hc := Fintype.card_congr φ_max.toEquiv
        simpa [Fintype.card_sum, Fintype.card_fin] using hc
      have hcompl_card : Fintype.card (c_max.suppᶜ : Set V) = 1 := by
        have hsum := Fintype.card_congr (Equiv.Set.sumCompl c_max.supp)
        rw [Fintype.card_sum] at hsum
        change Fintype.card c_max + Fintype.card (c_max.suppᶜ : Set V) = Fintype.card V at hsum
        omega
      have : Subsingleton (c_max.suppᶜ : Set V) :=
        Fintype.card_le_one_iff_subsingleton.mp hcompl_card.le
      let e1 : G.induce (c_max.suppᶜ : Set V) ≃g (⊥ : SimpleGraph (Fin 1)) :=
        { toEquiv := Fintype.equivFinOfCardEq hcompl_card
          map_rel_iff' := fun {a b} ↦ by
            have hab : a = b := Subsingleton.elim a b
            subst hab; simp }
      exact ⟨(iso_connectedComponent_sum_induce_compl G c_max).trans
        (Iso.sumCongr (φ_max.trans (completeBipartiteGraphCongr (Equiv.refl _) (Equiv.refl _)))
          e1)⟩
    · rintro (h | ⟨hn5, _, h⟩)
      · obtain ⟨φ⟩ := h; rw [φ.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin]
      · obtain ⟨φ⟩ := h
        rw [hn5, show k = 1 by omega, φ.adjSpectralRadius_eq, adjSpectralRadius_sum,
          adjSpectralRadius_completeBipartiteGraph_fin, adjSpectralRadius_bot]
        norm_num [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num]
  · have hc_ne : c_max ≠ c₀ := fun heq ↦ hcm_iso ⟨heq ▸ φ₀⟩
    let S₁ : Finset V := Finset.univ.filter fun v ↦ v ∈ c_max.supp
    let S₂ : Finset V := Finset.univ.filter fun v ↦ v ∈ c₀.supp
    have hS_disj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      simp only [S₁, S₂, Finset.mem_filter] at hv1 hv2
      exact hc_ne ((c_max.mem_supp_iff v).mp hv1.2 |>.symm.trans ((c₀.mem_supp_iff v).mp hv2.2))
    have hS₁_card : S₁.card = Fintype.card c_max := by
      refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩
    have hS₂_card : S₂.card = Fintype.card c₀ := by
      refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩
    have hm_le : Fintype.card c_max + (2 * k + 2) ≤ Fintype.card V := by
      have hle := Finset.card_le_univ (S₁ ∪ S₂)
      rw [Finset.card_union_of_disjoint hS_disj, hS₁_card, hS₂_card, hc₀_card] at hle
      exact hle
    have hcbip : c_max.toSimpleGraph.IsBipartite :=
      hbip.elim fun f ↦ ⟨f.comp c_max.toSimpleGraph_hom⟩
    have hlt_rho : G.adjSpectralRadius <
        Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) := by
      rw [← hcm_eq]
      by_cases hm_lt : Fintype.card c_max < 2 * k + 3
      · have hle_m := hcbip.adjSpectralRadius_le_sqrt_div_two_mul
        have hlt_k1 : c_max.toSimpleGraph.adjSpectralRadius < (k : ℝ) + 1 := by
          by_cases hm_eq : Fintype.card c_max = 2 * k + 2
          · have ha : Fintype.card c_max / 2 = k + 1 := by omega
            have hb : (Fintype.card c_max + 1) / 2 = k + 1 := by omega
            have hle_k1 : c_max.toSimpleGraph.adjSpectralRadius ≤ (k : ℝ) + 1 := by
              rw [ha, hb] at hle_m
              have hsq : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k : ℝ) + 1) ^ 2 := by
                push_cast; ring
              rw [hsq, Real.sqrt_sq (by positivity)] at hle_m
              exact hle_m
            refine hle_k1.lt_of_ne fun heq_k1 ↦ hcm_iso ?_
            have hsq_m : c_max.toSimpleGraph.adjSpectralRadius =
                Real.sqrt (((Fintype.card c_max / 2 : ℕ) : ℝ) *
                  (((Fintype.card c_max + 1) / 2 : ℕ) : ℝ)) := by
              rw [ha, hb, heq_k1]
              have : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k : ℝ) + 1) ^ 2 := by
                push_cast; ring
              rw [this, Real.sqrt_sq (by positivity)]
            obtain ⟨ψ⟩ :=
              (c_max.connected_toSimpleGraph.adjSpectralRadius_eq_sqrt_div_two_mul_iff_nonempty_iso
                hcbip).mp hsq_m
            exact ⟨ψ.trans (completeBipartiteGraphCongr (finCongr ha) (finCongr hb))⟩
          · have hm_lt2 : Fintype.card c_max < 2 * k + 2 := by omega
            have hm_strict := mul_div_two_strictMono (show 2 ≤ 2 * k + 2 by omega) hm_lt2
            have h1 : (2 * k + 2) / 2 = k + 1 := by omega
            have h2 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
            rw [h1, h2] at hm_strict
            have hsqrt_lt : Real.sqrt (((Fintype.card c_max / 2 : ℕ) : ℝ) *
                  (((Fintype.card c_max + 1) / 2 : ℕ) : ℝ)) < (k : ℝ) + 1 := by
              have hr : Real.sqrt (((k : ℝ) + 1) ^ 2) = (k : ℝ) + 1 :=
                Real.sqrt_sq (by positivity)
              rw [← hr]
              have hlt_r : ((Fintype.card c_max / 2 : ℕ) : ℝ) *
                  (((Fintype.card c_max + 1) / 2 : ℕ) : ℝ) < ((k : ℝ) + 1) ^ 2 := by
                have hcast : ((Fintype.card c_max / 2 * ((Fintype.card c_max + 1) / 2) : ℕ) :
                    ℝ) < (((k + 1) * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hm_strict
                push_cast at hcast; linarith [show ((k : ℝ) + 1) * ((k : ℝ) + 1) =
                  ((k : ℝ) + 1) ^ 2 by ring]
              exact Real.sqrt_lt_sqrt (by positivity) hlt_r
            exact hle_m.trans_lt hsqrt_lt
        exact hlt_k1.trans_le (Real.le_sqrt_of_sq_le hk_ineq_r)
      · have hm_ge : 2 * k + 2 ≤ Fintype.card c_max := by omega
        have hc_free : (SimpleGraph.pathGraph (2 * k + 3)).Free c_max.toSimpleGraph := by
          rintro ⟨f⟩
          let emb : Copy c_max.toSimpleGraph G :=
            { toHom := c_max.toSimpleGraph_hom, injective' := Subtype.val_injective }
          exact hfree (ht ▸ ⟨emb.comp f⟩)
        have hc_nocomp : ∀ c' : c_max.toSimpleGraph.ConnectedComponent,
            IsEmpty (c'.toSimpleGraph ≃g
              _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1))) := by
          intro c'
          refine ⟨fun φ ↦ hcm_iso ?_⟩
          have hall_c' : ∀ x : c_max, x ∈ c'.supp := by
            obtain ⟨x₀, hx₀⟩ := c'.nonempty_supp
            exact fun x ↦ (c'.mem_supp_iff x).mpr
              ((ConnectedComponent.sound (c_max.connected_toSimpleGraph x₀ x)).symm.trans
                ((c'.mem_supp_iff x₀).mp hx₀))
          let ψ : c_max.toSimpleGraph ≃g c'.toSimpleGraph :=
            { toEquiv := (Equiv.subtypeUnivEquiv hall_c').symm
              map_rel_iff' := Iff.rfl }
          exact ⟨ψ.trans φ⟩
        have hcm_bound := (adjSpectralRadius_le_and_eq_completeBipartite_of_crossEdgeCount_le
          hcbip hk hm_ge fun u hkN1 hkN2 ↦
            IsBipartite.crossEdgeCount_neighbor_sphere_two_le hcbip hk hc_free hc_nocomp u hkN1
              hkN2).1
        have hmul_lt : k * (Fintype.card c_max - k) < k * (Fintype.card V - k) := by
          have h1 : Fintype.card c_max - k < Fintype.card V - k := by omega
          exact Nat.mul_lt_mul_of_pos_left h1 hk
        have hsqrt_lt : Real.sqrt ((k : ℝ) * ((Fintype.card c_max - k : ℕ) : ℝ)) <
            Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) :=
          Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hmul_lt)
        exact hcm_bound.trans_lt hsqrt_lt
    refine ⟨hlt_rho.le, ⟨fun heq ↦ absurd heq hlt_rho.ne, ?_⟩⟩
    rintro (h | ⟨hn5, _, h⟩)
    · obtain ⟨φ⟩ := h
      rw [φ.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin] at hlt_rho
      exact absurd hlt_rho (lt_irrefl _)
    · obtain ⟨φ⟩ := h
      rw [hn5, show k = 1 by omega, φ.adjSpectralRadius_eq, adjSpectralRadius_sum,
        adjSpectralRadius_completeBipartiteGraph_fin, adjSpectralRadius_bot] at hlt_rho
      norm_num [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num] at hlt_rho

/-- **Theorem 2.2** (`main.tex:369-377`, source label `th4`): for any finite `P_t`-free bipartite
simple graph `G` on `n` vertices:
(i) if `n < t`, then `G.adjSpectralRadius ≤ √(⌊n / 2⌋ · ⌈n / 2⌉)`, with equality if and only if
`G ≃g K_{⌊n / 2⌋, ⌈n / 2⌉}`;
(ii) if `t ≠ 3` and `t ≤ n`, letting `k = (t - 2) / 2`, then
`G.adjSpectralRadius ≤ √(k · (n - k))`, with equality if and only if `G ≃g K_{k, n - k}` or
`(n = 5 ∧ t = 5 ∧ G ≃g K_{2,2} ⊕g K_1)`. -/
theorem IsBipartite.adjSpectralRadius_of_free_pathGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) {t : ℕ}
    (hfree : (SimpleGraph.pathGraph t).Free G) :
    (Fintype.card V < t →
      G.adjSpectralRadius ≤
        Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ∧
        (G.adjSpectralRadius =
          Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ↔
          Nonempty (G ≃g _root_.completeBipartiteGraph (Fin (Fintype.card V / 2))
            (Fin ((Fintype.card V + 1) / 2))))) ∧
    (t ≠ 3 → t ≤ Fintype.card V →
      G.adjSpectralRadius ≤
        Real.sqrt ((((t - 2) / 2 : ℕ) : ℝ) * ((Fintype.card V - (t - 2) / 2 : ℕ) : ℝ)) ∧
        (G.adjSpectralRadius =
          Real.sqrt ((((t - 2) / 2 : ℕ) : ℝ) * ((Fintype.card V - (t - 2) / 2 : ℕ) : ℝ)) ↔
          Nonempty (G ≃g _root_.completeBipartiteGraph (Fin ((t - 2) / 2))
            (Fin (Fintype.card V - (t - 2) / 2))) ∨
            (Fintype.card V = 5 ∧ t = 5 ∧
              Nonempty (G ≃g
                _root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g
                  (⊥ : SimpleGraph (Fin 1)))))) := by
  refine ⟨fun _ ↦ ⟨hbip.adjSpectralRadius_le_sqrt_div_two_mul,
      IsBipartite.adjSpectralRadius_eq_sqrt_div_two_mul_iff hbip⟩, fun ht3 htn ↦ ?_⟩
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 4 ≤ t) with rfl | rfl | rfl | ht4
  · exact False.elim (hfree ⟨Copy.mk ⟨Fin.elim0, fun {a} ↦ a.elim0⟩ fun a ↦ a.elim0⟩)
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    exact False.elim (hfree ⟨Copy.mk
      ⟨fun _ ↦ v, fun {a b} h ↦ absurd (Subsingleton.elim a b) h.ne⟩
      fun a b _ ↦ Subsingleton.elim a b⟩)
  · classical
    have hbot : G = ⊥ := eq_bot_of_free_pathGraph_two hfree
    have hbot_iso : Nonempty (G ≃g _root_.completeBipartiteGraph (Fin 0) (Fin (Fintype.card V))) :=
      iso_completeBipartiteGraph_zero_of_eq_bot hbot rfl
    have hrho : G.adjSpectralRadius = 0 := by
      obtain ⟨φ⟩ := hbot_iso
      rw [φ.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin]
      simp
    simp [hrho, hbot_iso]
  · set k := (t - 2) / 2
    have hk : 1 ≤ k := by omega
    by_cases hev : t % 2 = 0
    · have ht_eq : t = 2 * k + 2 := by omega
      have hfreeC : (SimpleGraph.cycleGraph t).Free G := fun h ↦
        hfree ((IsContained.of_le pathGraph_le_cycleGraph).trans h)
      obtain ⟨hle, heq_iff⟩ :=
        (IsBipartite.adjSpectralRadius_of_free_cycleGraph hbip hfreeC).2 ht_eq htn
      refine ⟨hle, heq_iff.trans ⟨Or.inl, ?_⟩⟩
      rintro (hiso | ⟨_, ht5, _⟩)
      · exact hiso
      · omega
    · have ht_eq : t = 2 * k + 3 := by omega
      have hfree_k : (SimpleGraph.pathGraph (2 * k + 3)).Free G := ht_eq ▸ hfree
      by_cases hcomp : ∃ c : G.ConnectedComponent,
          Nonempty (c.toSimpleGraph ≃g _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1)))
      · exact pathGraph_five_case_of_component hbip hk ht_eq htn hfree hcomp
      · push Not at hcomp
        classical
        obtain ⟨hle, heq_iff⟩ := adjSpectralRadius_le_and_eq_completeBipartite_of_crossEdgeCount_le
          hbip hk (by omega) fun u hkN1 hkN2 ↦
            IsBipartite.crossEdgeCount_neighbor_sphere_two_le hbip hk hfree_k hcomp u hkN1 hkN2
        refine ⟨hle, ⟨fun heq ↦ Or.inl (heq_iff.mp heq), ?_⟩⟩
        rintro (h | ⟨hn5, ht5, h⟩)
        · obtain ⟨φ⟩ := h; rw [φ.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph_fin]
        · obtain ⟨φ⟩ := h
          rw [hn5, show k = 1 by omega, φ.adjSpectralRadius_eq, adjSpectralRadius_sum,
            adjSpectralRadius_completeBipartiteGraph_fin, adjSpectralRadius_bot]
          norm_num [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num]

end TheoremTwoTwo

end Papers.arxiv_1309_6700
