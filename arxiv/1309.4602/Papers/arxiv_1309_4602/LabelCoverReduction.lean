module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Parinya Chalermsook,
   Kurt Mehlhorn, Adrian Neumann, "New Approximability Results for the Robust k-Median Problem",
   arXiv:1309.4602, https://arxiv.org/abs/1309.4602. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_4602.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reductions from `r`-Hypergraph Label Cover to MCSP and Line-Metric Robust `k`-Median

This module formalizes Sections 3.2, 3.3, and 4 of `arXiv:1309.4602`, reducing `r`-Hypergraph
Label Cover (via an `(r, C)`-partition system) to Minimum Congestion Set Packing (MCSP) and to
line-metric Robust `k`-Median, strictly under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1309_4602.LabelCoverSetIdx`: set index type `Σ v : H.Vertex, H.L v.1` for the
  MCSP sets `X(v, ℓ)`.
* `Papers.arxiv_1309_4602.mcspOfLabelCover`: Section 3.2 reduction producing an MCSP instance
  `(U, X, t)` on universe `H.E × Z` with `t = |V|`.
* `Papers.arxiv_1309_4602.labelPalette`, `Papers.arxiv_1309_4602.edgeSets`,
  `Papers.arxiv_1309_4602.edgeWeight`, `Papers.arxiv_1309_4602.IsColliding`: Section 3.3
  analysis structures (`L_v`, `Λ_h`, `λ(h)`, and colliding edges `def:colliding`).
* `Papers.arxiv_1309_4602.lineEmbed`, `Papers.arxiv_1309_4602.lineMedianOfLabelCover`:
  Section 4 isometric line embedding and Robust `k`-Median reduction.

## Main results

* `Papers.arxiv_1309_4602.mcspOfLabelCover_yes`: Lemma 8 (`lm:YES`) — strongly satisfiable
  instances admit an MCSP solution where every element has congestion `1`.
* `Papers.arxiv_1309_4602.card_labelPalette_lt`, `Papers.arxiv_1309_4602.edgeWeight_lt`:
  Claim 1 (`cl:1`) — congestion `< r` implies `|L_v| < r²` and `λ(h) < r³`.
* `Papers.arxiv_1309_4602.exists_labeling_weaklySatisfies_of_colliding`,
  `Papers.arxiv_1309_4602.exists_labeling_weaklySatisfies_frac_of_colliding`: Claim 2
  (`cl:colliding`, Algorithm 2) — colliding edges yield a labeling weakly satisfying at least a
  `|E'| / (r⁴ |E|)` fraction of hyperedges.
* `Papers.arxiv_1309_4602.sum_edgeWeight_eq`: Claim 3 (`cl:counting`) — `∑_h λ(h) = r |E|`.
* `Papers.arxiv_1309_4602.mcspOfLabelCover_no`: Lemma 9 (`lm:NO`) — weak soundness `≤ α` with
  `r⁷ α < 1` forces congestion `≥ r`.
* `Papers.arxiv_1309_4602.lineMedianOfLabelCover_yes`,
  `Papers.arxiv_1309_4602.lineMedianOfLabelCover_no`: Lemmas 12 & 13 (`lm:reduction:line1`,
  `lm:reduction:line2`) — YES-cost `1` and NO-cost `≥ r` on line metrics.
-/

public section

namespace Papers.arxiv_1309_4602

open Finset

/-! ### Section 3.2: Reduction from `r`-Hypergraph Label Cover to MCSP -/

/-- Index type `{(v, ℓ) | v ∈ V, ℓ ∈ L_{j(v)}}` of the candidate sets `X(v, ℓ)` in Section 3.2. -/
abbrev LabelCoverSetIdx {r : ℕ} (H : HypergraphLabelCover r) : Type _ :=
  Σ v : H.Vertex, H.L v.1

/-- Section 3.2 (`subsec:reduction`): MCSP instance `(U, X, t)` constructed from an
`r`-Hypergraph Label Cover instance `H` and an `(r, H.C)`-partition system `P` on `Z`. -/
def mcspOfLabelCover {r : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) :
    MCSPInstance (H.E × Z) (LabelCoverSetIdx H) where
  sets x := Finset.univ.filter fun e : H.E × Z =>
    H.edgeVertex e.1 x.1.1 = x.1.2 ∧ P.part e.2 (H.proj e.1 x.1.1 x.2) = x.1.1
  t := Fintype.card H.Vertex
  ht := by
    have hcard : Fintype.card (LabelCoverSetIdx H) = ∑ v : H.Vertex, Fintype.card (H.L v.1) :=
      Fintype.card_sigma (α := fun v : H.Vertex => H.L v.1)
    rw [hcard]
    calc Fintype.card H.Vertex
        = ∑ _v : H.Vertex, 1 := by simp
      _ ≤ ∑ v : H.Vertex, Fintype.card (H.L v.1) := by
          refine Finset.sum_le_sum fun v _ => ?_
          exact @Fintype.card_pos _ _ (hL v.1)

/-- Target selection size `t = |V|` of `mcspOfLabelCover`. -/
theorem mcspOfLabelCover_t {r : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) :
    (mcspOfLabelCover H P hL).t = Fintype.card H.Vertex := by rfl

/-- Membership characterization for the sets `X(v, ℓ)` of `mcspOfLabelCover`. -/
theorem mem_mcspOfLabelCover_sets {r : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j))
    (x : LabelCoverSetIdx H) (e : H.E × Z) :
    e ∈ (mcspOfLabelCover H P hL).sets x ↔
      H.edgeVertex e.1 x.1.1 = x.1.2 ∧ P.part e.2 (H.proj e.1 x.1.1 x.2) = x.1.1 := by
  simp [mcspOfLabelCover]

/-! ### Section 3.3: Analysis of the MCSP Reduction (Lemmas 8 & 9, Claims 1–3) -/

/-- **Lemma 8 (`lm:YES`)**: if `H` admits a labeling `σ` that strongly satisfies every hyperedge,
then `mcspOfLabelCover H P hL` admits a feasible selection `X'` of size `t = |V|` where every
element `e ∈ H.E × Z` has congestion **exactly 1** (and hence `optCongestion ≤ 1`). -/
theorem mcspOfLabelCover_yes {r : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) (hr : 1 ≤ r)
    {σ : H.Labeling} (hσ : H.StronglySatisfiesAll σ) :
    ∃ X' : Finset (LabelCoverSetIdx H),
      X'.card = (mcspOfLabelCover H P hL).t ∧
      (∀ e : H.E × Z, (mcspOfLabelCover H P hL).congestionAt X' e = 1) ∧
      (mcspOfLabelCover H P hL).congestion X' ≤ 1 := by
  classical
  let f : H.Vertex → LabelCoverSetIdx H := fun v => ⟨v, σ v.1 v.2⟩
  have hf_inj : Function.Injective f := fun a b h => congrArg Sigma.fst h
  let X' : Finset (LabelCoverSetIdx H) := Finset.univ.image f
  have hcard : X'.card = (mcspOfLabelCover H P hL).t := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    rfl
  have hcongAt : ∀ e : H.E × Z, (mcspOfLabelCover H P hL).congestionAt X' e = 1 := by
    intro ⟨h, z⟩
    rw [MCSPInstance.congestionAt_eq_card_filter]
    let j₀ : Fin r := ⟨0, hr⟩
    let c : H.C := H.proj h j₀ (σ j₀ (H.edgeVertex h j₀))
    let jstar : Fin r := P.part z c
    let xstar : LabelCoverSetIdx H := f ⟨jstar, H.edgeVertex h jstar⟩
    have hfilt : (X'.filter fun x => (h, z) ∈ (mcspOfLabelCover H P hL).sets x) = {xstar} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and, mem_mcspOfLabelCover_sets, X', xstar, f]
      constructor
      · rintro ⟨⟨⟨j, v⟩, rfl⟩, hv, hpart⟩
        dsimp only at hv hpart
        subst hv
        have hproj : H.proj h j (σ j (H.edgeVertex h j)) = c :=
          ((H.stronglySatisfies_iff σ h).mp ((H.stronglySatisfiesAll_iff σ).mp hσ h)) j j₀
        rw [hproj] at hpart
        have hj : j = jstar := hpart.symm
        subst hj
        rfl
      · rintro rfl
        refine ⟨⟨⟨jstar, H.edgeVertex h jstar⟩, rfl⟩, rfl, ?_⟩
        have hproj : H.proj h jstar (σ jstar (H.edgeVertex h jstar)) = c :=
          ((H.stronglySatisfies_iff σ h).mp ((H.stronglySatisfiesAll_iff σ).mp hσ h)) jstar j₀
        rw [hproj]
    rw [hfilt, Finset.card_singleton]
  refine ⟨X', hcard, hcongAt, ?_⟩
  rw [MCSPInstance.congestion_le_iff]
  intro e
  rw [hcongAt e]

/-- Corollary of Lemma 8: on a strongly satisfiable instance, `optCongestion ≤ 1`. -/
theorem mcspOfLabelCover_optCongestion_le_one {r : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) (hr : 1 ≤ r)
    {σ : H.Labeling} (hσ : H.StronglySatisfiesAll σ) :
    (mcspOfLabelCover H P hL).optCongestion ≤ 1 := by
  obtain ⟨X', hcard, -, hcong⟩ := mcspOfLabelCover_yes H P hL hr hσ
  exact ((mcspOfLabelCover H P hL).optCongestion_le hcard).trans hcong

/-- Label palette `L_v = {ℓ ∈ L_{j(v)} | X(v, ℓ) ∈ X'}` of vertex `v` under selection `X'`
(`main.tex` §3.3, Claim 1, L398). -/
def labelPalette {r : ℕ} (H : HypergraphLabelCover r) (X' : Finset (LabelCoverSetIdx H))
    (v : H.Vertex) : Finset (H.L v.1) :=
  Finset.univ.filter fun ℓ => (⟨v, ℓ⟩ : LabelCoverSetIdx H) ∈ X'

/-- Sets `Λ_h = {X(v, ℓ) ∈ X' | v ∈ h}` incident to hyperedge `h` (`main.tex` L398). -/
def edgeSets {r : ℕ} (H : HypergraphLabelCover r) (X' : Finset (LabelCoverSetIdx H))
    (h : H.E) : Finset (LabelCoverSetIdx H) :=
  X'.filter fun x => H.edgeVertex h x.1.1 = x.1.2

/-- Edge weight `λ(h) = |Λ_h|` (`main.tex` L398). -/
def edgeWeight {r : ℕ} (H : HypergraphLabelCover r) (X' : Finset (LabelCoverSetIdx H))
    (h : H.E) : ℕ :=
  (edgeSets H X' h).card

/-- **Definition (`def:colliding`, L410)**: a hyperedge `h ∈ E` is *colliding* under `X'` iff
there exist two sets `X(v, ℓ), X(v', ℓ') ∈ Λ_h` with `v ≠ v'` and `π_h^{j(v)}(ℓ) = π_h^{j(v')}(ℓ')`.
-/
def IsColliding {r : ℕ} (H : HypergraphLabelCover r) (X' : Finset (LabelCoverSetIdx H))
    (h : H.E) : Prop :=
  ∃ x ∈ edgeSets H X' h, ∃ x' ∈ edgeSets H X' h,
    x.1 ≠ x'.1 ∧ H.proj h x.1.1 x.2 = H.proj h x'.1.1 x'.2

/-- `edgeWeight H X' h` equals the sum of palette sizes across the `r` vertices of `h`. -/
theorem edgeWeight_eq_sum_card_labelPalette {r : ℕ} (H : HypergraphLabelCover r)
    (X' : Finset (LabelCoverSetIdx H)) (h : H.E) :
    edgeWeight H X' h = ∑ j : Fin r, (labelPalette H X' ⟨j, H.edgeVertex h j⟩).card := by
  unfold edgeWeight
  have hbi : edgeSets H X' h =
      (Finset.univ : Finset (Fin r)).biUnion fun j =>
        (labelPalette H X' ⟨j, H.edgeVertex h j⟩).map
          ⟨fun ℓ => ⟨⟨j, H.edgeVertex h j⟩, ℓ⟩, fun a b hab => by cases hab; rfl⟩ := by
    ext ⟨⟨j, v⟩, ℓ⟩
    simp only [edgeSets, labelPalette, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_map]
    constructor
    · rintro ⟨hx, hv⟩
      refine ⟨j, ℓ, ?_, ?_⟩
      · cases hv; exact hx
      · cases hv; rfl
    · rintro ⟨j', ℓ', hmem, heq⟩
      cases heq
      exact ⟨hmem, rfl⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_map]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨ℓ₁, -, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨ℓ₂, -, h2⟩ := Finset.mem_map.mp hx₂
    have hj : j₂ = j₁ := congrArg (fun y : LabelCoverSetIdx H => y.1.1) h2
    exact hne hj.symm

/-- **Claim 1 (`cl:1`, part 1)**: if selection `X'` has congestion `< r` and vertex `v` belongs to
at least one hyperedge, then `|L_v| < r²`. -/
theorem card_labelPalette_lt {r : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) (hr : 1 ≤ r)
    {X' : Finset (LabelCoverSetIdx H)}
    (hcong : (mcspOfLabelCover H P hL).congestion X' < r)
    {v : H.Vertex} (hdeg : 0 < H.vertexDegree v) :
    (labelPalette H X' v).card < r ^ 2 := by
  classical
  by_contra hge
  push Not at hge
  have hv_edge : ∃ h : H.E, H.edgeVertex h v.1 = v.2 := by
    rw [H.vertexDegree_eq v] at hdeg
    have hne : (Finset.univ.filter (fun h : H.E => H.edgeVertex h v.1 = v.2)).Nonempty :=
      Finset.card_pos.mp hdeg
    obtain ⟨h, hh⟩ := hne
    exact ⟨h, (Finset.mem_filter.mp hh).2⟩
  obtain ⟨h, hv⟩ := hv_edge
  let S : Finset H.C := (labelPalette H X' v).image (H.proj h v.1)
  by_cases hS : r ≤ S.card
  · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
    obtain ⟨z, hz⟩ := P.rIntersecting T hTcard.le (fun _ => v.1)
    have hchoose : ∀ c ∈ T, ∃ ℓ ∈ labelPalette H X' v, H.proj h v.1 ℓ = c := fun c hc =>
      Finset.mem_image.mp (hTS hc)
    let pick : ∀ c : H.C, c ∈ T → LabelCoverSetIdx H := fun c hc =>
      ⟨v, Classical.choose (hchoose c hc)⟩
    let hit : Finset (LabelCoverSetIdx H) := T.attach.image fun c => pick c.1 c.2
    have hhit_inj : Function.Injective (fun c : {c // c ∈ T} => pick c.1 c.2) := by
      intro c₁ c₂ heq
      have hℓ : Classical.choose (hchoose c₁.1 c₁.2) = Classical.choose (hchoose c₂.1 c₂.2) :=
        eq_of_heq (Sigma.mk.inj heq).2
      have hc1 := (Classical.choose_spec (hchoose c₁.1 c₁.2)).2
      have hc2 := (Classical.choose_spec (hchoose c₂.1 c₂.2)).2
      apply Subtype.ext
      rw [← hc1, ← hc2, hℓ]
    have hhit_sub : hit ⊆ X'.filter (fun x => (h, z) ∈ (mcspOfLabelCover H P hL).sets x) := by
      intro x hx
      obtain ⟨⟨c, hc⟩, -, rfl⟩ := Finset.mem_image.mp hx
      have hspec := Classical.choose_spec (hchoose c hc)
      rw [Finset.mem_filter, mem_mcspOfLabelCover_sets]
      refine ⟨(Finset.mem_filter.mp hspec.1).2, hv, ?_⟩
      dsimp only [pick]
      rw [hspec.2]
      exact hz c hc
    have hle_cong : r ≤ (mcspOfLabelCover H P hL).congestionAt X' (h, z) := by
      rw [MCSPInstance.congestionAt_eq_card_filter]
      calc r = T.card := hTcard.symm
        _ = T.attach.card := Finset.card_attach.symm
        _ = hit.card := (Finset.card_image_of_injective _ hhit_inj).symm
        _ ≤ _ := Finset.card_le_card hhit_sub
    have hle := hle_cong.trans ((mcspOfLabelCover H P hL).congestionAt_le_congestion X' (h, z))
    omega
  · push Not at hS
    have hfiber : ∃ c ∈ S, r ≤ ((labelPalette H X' v).filter fun ℓ => H.proj h v.1 ℓ = c).card := by
      by_contra hsmall
      push Not at hsmall
      have hsum : (labelPalette H X' v).card =
          ∑ c ∈ S, ((labelPalette H X' v).filter fun ℓ => H.proj h v.1 ℓ = c).card :=
        Finset.card_eq_sum_card_fiberwise fun ℓ hℓ => Finset.mem_image_of_mem _ hℓ
      have hbound : (labelPalette H X' v).card ≤ S.card * (r - 1) := by
        rw [hsum]
        calc ∑ c ∈ S, ((labelPalette H X' v).filter fun ℓ => H.proj h v.1 ℓ = c).card
            ≤ ∑ _c ∈ S, (r - 1) := Finset.sum_le_sum fun c hc => Nat.le_sub_one_of_lt (hsmall c hc)
          _ = S.card * (r - 1) := by simp
      have hlt : S.card * (r - 1) < r ^ 2 := by
        have h1 : S.card ≤ r - 1 := Nat.le_sub_one_of_lt hS
        have h2 : (r - 1) * (r - 1) < r * r := Nat.mul_lt_mul'' (by omega) (by omega)
        rw [sq]
        exact (Nat.mul_le_mul_right (r - 1) h1).trans_lt h2
      omega
    obtain ⟨c, -, hc_big⟩ := hfiber
    obtain ⟨z, hz⟩ := P.block_nonempty hr c v.1
    let F : Finset (H.L v.1) := (labelPalette H X' v).filter fun ℓ => H.proj h v.1 ℓ = c
    let hit : Finset (LabelCoverSetIdx H) := F.image fun ℓ => ⟨v, ℓ⟩
    have hhit_inj : Function.Injective (fun ℓ : H.L v.1 => (⟨v, ℓ⟩ : LabelCoverSetIdx H)) :=
      fun _ _ h => by cases h; rfl
    have hhit_sub : hit ⊆ X'.filter (fun x => (h, z) ∈ (mcspOfLabelCover H P hL).sets x) := by
      intro x hx
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hℓP, hproj⟩ := Finset.mem_filter.mp hℓ
      rw [Finset.mem_filter, mem_mcspOfLabelCover_sets]
      refine ⟨(Finset.mem_filter.mp hℓP).2, hv, ?_⟩
      rw [hproj]
      exact (P.mem_block_iff c v.1 z).mp hz
    have hle_cong : r ≤ (mcspOfLabelCover H P hL).congestionAt X' (h, z) := by
      rw [MCSPInstance.congestionAt_eq_card_filter]
      calc r ≤ F.card := hc_big
        _ = hit.card := (Finset.card_image_of_injective _ hhit_inj).symm
        _ ≤ _ := Finset.card_le_card hhit_sub
    have hle := hle_cong.trans ((mcspOfLabelCover H P hL).congestionAt_le_congestion X' (h, z))
    omega

/-- **Claim 1 (`cl:1`, part 2)**: if selection `X'` has congestion `< r` and every vertex has
positive degree, then `λ(h) < r³` for every hyperedge `h ∈ E`. -/
theorem edgeWeight_lt {r : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) (hr : 1 ≤ r)
    {X' : Finset (LabelCoverSetIdx H)}
    (hcong : (mcspOfLabelCover H P hL).congestion X' < r)
    (hdeg : ∀ v : H.Vertex, 0 < H.vertexDegree v) (h : H.E) :
    edgeWeight H X' h < r ^ 3 := by
  rw [edgeWeight_eq_sum_card_labelPalette]
  have hlt : ∀ j : Fin r, (labelPalette H X' ⟨j, H.edgeVertex h j⟩).card ≤ r ^ 2 - 1 := fun j =>
    Nat.le_sub_one_of_lt (card_labelPalette_lt H P hL hr hcong (hdeg _))
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  calc ∑ j : Fin r, (labelPalette H X' ⟨j, H.edgeVertex h j⟩).card
      ≤ ∑ _j : Fin r, (r ^ 2 - 1) := Finset.sum_le_sum fun j _ => hlt j
    _ = r * (r ^ 2 - 1) := by simp
    _ < r * r ^ 2 := Nat.mul_lt_mul_of_pos_left (by omega) hr
    _ = r ^ 3 := by ring

/-- Palette choice set of Algorithm 2 (`alg:labeling function`): `L_v` if nonempty, else an
arbitrary singleton from `L_{j(v)}`. -/
private noncomputable def alg2Palette {r : ℕ} (H : HypergraphLabelCover r)
    (X' : Finset (LabelCoverSetIdx H)) (hL : ∀ j : Fin r, Nonempty (H.L j))
    (v : H.Vertex) : Finset (H.L v.1) :=
  if (labelPalette H X' v).Nonempty then labelPalette H X' v
  else {Classical.choice (hL v.1)}

private theorem alg2Palette_nonempty {r : ℕ} (H : HypergraphLabelCover r)
    (X' : Finset (LabelCoverSetIdx H)) (hL : ∀ j : Fin r, Nonempty (H.L j))
    (v : H.Vertex) : (alg2Palette H X' hL v).Nonempty := by
  unfold alg2Palette
  split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty _

private theorem card_alg2Palette_le {r : ℕ} (H : HypergraphLabelCover r)
    (X' : Finset (LabelCoverSetIdx H)) (hL : ∀ j : Fin r, Nonempty (H.L j))
    (v : H.Vertex) (hsmall : (labelPalette H X' v).card < r ^ 2) :
    (alg2Palette H X' hL v).card ≤ r ^ 2 := by
  unfold alg2Palette
  split_ifs
  · exact hsmall.le
  · rw [Finset.card_singleton]
    omega

/-- **Claim 2 (`cl:colliding`, exact counting form via Algorithm 2)**: if selection `X'` has
congestion `< r` and every vertex has positive degree, then there exists a labeling `σ` for `H`
whose number of weakly satisfied hyperedges satisfies `|E_colliding| ≤ r⁴ * weaklySatisfiedCount σ`.
-/
theorem exists_labeling_weaklySatisfies_of_colliding {r : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) (hr : 1 ≤ r)
    {X' : Finset (LabelCoverSetIdx H)} [DecidablePred (IsColliding H X')]
    (hcong : (mcspOfLabelCover H P hL).congestion X' < r)
    (hdeg : ∀ v : H.Vertex, 0 < H.vertexDegree v) :
    ∃ σ : H.Labeling,
      (Finset.univ.filter (IsColliding H X')).card ≤ r ^ 4 * H.weaklySatisfiedCount σ := by
  classical
  let pal := alg2Palette H X' hL
  let Ω : Finset (∀ v : H.Vertex, H.L v.1) := Fintype.piFinset pal
  have hΩ_card : Ω.card = ∏ v : H.Vertex, (pal v).card := Fintype.card_piFinset pal
  have hΩ_pos : 0 < Ω.card := by
    rw [hΩ_card]
    exact Finset.prod_pos fun v _ => Finset.card_pos.mpr (alg2Palette_nonempty H X' hL v)
  let toLab : (∀ v : H.Vertex, H.L v.1) → H.Labeling := fun ω j u => ω ⟨j, u⟩
  have hcoll_bound : ∀ h : H.E, IsColliding H X' h →
      Ω.card ≤ r ^ 4 * (Ω.filter fun ω => H.WeaklySatisfies (toLab ω) h).card := by
    intro h ⟨x, hx, x', hx', hvne, hproj⟩
    have hxX : x ∈ X' := (Finset.mem_filter.mp hx).1
    have hx'X : x' ∈ X' := (Finset.mem_filter.mp hx').1
    have hxv : H.edgeVertex h x.1.1 = x.1.2 := (Finset.mem_filter.mp hx).2
    have hx'v : H.edgeVertex h x'.1.1 = x'.1.2 := (Finset.mem_filter.mp hx').2
    have hjne : x.1.1 ≠ x'.1.1 := by
      intro hj
      apply hvne
      cases x with
      | mk v₁ ℓ₁ =>
        cases x' with
        | mk v₂ ℓ₂ =>
          cases v₁ with
          | mk j₁ u₁ =>
            cases v₂ with
            | mk j₂ u₂ =>
              dsimp only at hj hxv hx'v
              subst hj
              rw [← hxv, ← hx'v]
    have hx_pal : x.2 ∈ pal x.1 := by
      have hmem : x.2 ∈ labelPalette H X' x.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX⟩
      unfold pal alg2Palette
      rw [ite_eq_left ⟨x.2, hmem⟩]
      exact hmem
    have hx'_pal : x'.2 ∈ pal x'.1 := by
      have hmem : x'.2 ∈ labelPalette H X' x'.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'X⟩
      unfold pal alg2Palette
      rw [ite_eq_left ⟨x'.2, hmem⟩]
      exact hmem
    let subPal : ∀ v : H.Vertex, Finset (H.L v.1) := fun v =>
      if h1 : v = x.1 then {h1 ▸ x.2}
      else if h2 : v = x'.1 then {h2 ▸ x'.2}
      else pal v
    let Ωh : Finset (∀ v : H.Vertex, H.L v.1) := Fintype.piFinset subPal
    have hΩh_sub : Ωh ⊆ Ω.filter (fun ω => H.WeaklySatisfies (toLab ω) h) := by
      intro ω hω
      have hω' := Fintype.mem_piFinset.mp hω
      rw [Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun v => ?_, ?_⟩
      · have hv := hω' v
        dsimp only [subPal] at hv
        split_ifs at hv with h1 h2
        · subst h1
          simpa using Finset.mem_singleton.mp hv ▸ hx_pal
        · subst h2
          simpa using Finset.mem_singleton.mp hv ▸ hx'_pal
        · exact hv
      · have hωx : ω x.1 = x.2 := by
          have := hω' x.1
          simpa [subPal] using this
        have hωx' : ω x'.1 = x'.2 := by
          have := hω' x'.1
          simpa [subPal, hvne.symm] using this
        rw [H.weaklySatisfies_iff]
        refine ⟨x.1.1, x'.1.1, hjne, ?_⟩
        dsimp only [toLab]
        have h1 : ω ⟨x.1.1, H.edgeVertex h x.1.1⟩ = x.2 := by
          cases x with
          | mk v₁ ℓ₁ => cases v₁; dsimp only at hxv hωx; rw [hxv]; exact hωx
        have h2 : ω ⟨x'.1.1, H.edgeVertex h x'.1.1⟩ = x'.2 := by
          cases x' with
          | mk v₂ ℓ₂ => cases v₂; dsimp only at hx'v hωx'; rw [hx'v]; exact hωx'
        rw [h1, h2, hproj]
    have hprod_eq : Ω.card = (pal x.1).card * (pal x'.1).card * Ωh.card := by
      rw [hΩ_card, Fintype.card_piFinset]
      have h1 : ∏ v : H.Vertex, (pal v).card =
          (pal x.1).card * ∏ v ∈ Finset.univ.erase x.1, (pal v).card :=
        (Finset.mul_prod_erase Finset.univ (fun v => (pal v).card) (Finset.mem_univ x.1)).symm
      have hx'mem : x'.1 ∈ (Finset.univ : Finset H.Vertex).erase x.1 :=
        Finset.mem_erase.mpr ⟨hvne.symm, Finset.mem_univ _⟩
      have h2 : ∏ v ∈ Finset.univ.erase x.1, (pal v).card =
          (pal x'.1).card * ∏ v ∈ (Finset.univ.erase x.1).erase x'.1, (pal v).card :=
        (Finset.mul_prod_erase _ (fun v => (pal v).card) hx'mem).symm
      have h3 : ∏ v : H.Vertex, (subPal v).card =
          (subPal x.1).card * ∏ v ∈ Finset.univ.erase x.1, (subPal v).card :=
        (Finset.mul_prod_erase Finset.univ (fun v => (subPal v).card) (Finset.mem_univ x.1)).symm
      have h4 : ∏ v ∈ Finset.univ.erase x.1, (subPal v).card =
          (subPal x'.1).card * ∏ v ∈ (Finset.univ.erase x.1).erase x'.1, (subPal v).card :=
        (Finset.mul_prod_erase _ (fun v => (subPal v).card) hx'mem).symm
      have hc1 : (subPal x.1).card = 1 := by simp [subPal]
      have hc2 : (subPal x'.1).card = 1 := by simp [subPal, hvne.symm]
      have hrest : ∏ v ∈ (Finset.univ.erase x.1).erase x'.1, (subPal v).card =
          ∏ v ∈ (Finset.univ.erase x.1).erase x'.1, (pal v).card := by
        refine Finset.prod_congr rfl fun v hv => ?_
        have hne2 : v ≠ x'.1 := (Finset.mem_erase.mp hv).1
        have hne1 : v ≠ x.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        simp [subPal, hne1, hne2]
      rw [h1, h2, h3, h4, hc1, hc2, hrest]
      ring
    have hpx1 : (pal x.1).card ≤ r ^ 2 :=
      card_alg2Palette_le H X' hL x.1 (card_labelPalette_lt H P hL hr hcong (hdeg x.1))
    have hpx2 : (pal x'.1).card ≤ r ^ 2 :=
      card_alg2Palette_le H X' hL x'.1 (card_labelPalette_lt H P hL hr hcong (hdeg x'.1))
    have hmul : (pal x.1).card * (pal x'.1).card ≤ r ^ 4 := by
      calc (pal x.1).card * (pal x'.1).card
          ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul hpx1 hpx2
        _ = r ^ 4 := by ring
    calc Ω.card = (pal x.1).card * (pal x'.1).card * Ωh.card := hprod_eq
      _ ≤ r ^ 4 * Ωh.card := Nat.mul_le_mul_right _ hmul
      _ ≤ r ^ 4 * (Ω.filter fun ω => H.WeaklySatisfies (toLab ω) h).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hΩh_sub)
  let E' : Finset H.E := Finset.univ.filter (IsColliding H X')
  have hsum_le : E'.card * Ω.card ≤
      r ^ 4 * ∑ ω ∈ Ω, H.weaklySatisfiedCount (toLab ω) := by
    have hstep1 : E'.card * Ω.card ≤
        r ^ 4 * ∑ h ∈ E', (Ω.filter fun ω => H.WeaklySatisfies (toLab ω) h).card := by
      rw [Finset.mul_sum]
      calc E'.card * Ω.card = ∑ _h ∈ E', Ω.card := by simp
        _ ≤ ∑ h ∈ E', r ^ 4 * (Ω.filter fun ω => H.WeaklySatisfies (toLab ω) h).card :=
            Finset.sum_le_sum fun h hh => hcoll_bound h (Finset.mem_filter.mp hh).2
    have hstep2 : ∑ h ∈ E', (Ω.filter fun ω => H.WeaklySatisfies (toLab ω) h).card ≤
        ∑ h : H.E, (Ω.filter fun ω => H.WeaklySatisfies (toLab ω) h).card :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hswap : ∑ h : H.E, (Ω.filter fun ω => H.WeaklySatisfies (toLab ω) h).card =
        ∑ ω ∈ Ω, H.weaklySatisfiedCount (toLab ω) := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [H.weaklySatisfiedCount_eq (toLab ω), Finset.card_filter]
    exact hstep1.trans (Nat.mul_le_mul_left _ (hstep2.trans_eq hswap))
  by_contra hnone
  push Not at hnone
  have hlt_sum : ∑ ω ∈ Ω, r ^ 4 * H.weaklySatisfiedCount (toLab ω) < E'.card * Ω.card := by
    have hlt_each : ∀ ω ∈ Ω, r ^ 4 * H.weaklySatisfiedCount (toLab ω) < E'.card := fun ω _ =>
      hnone (toLab ω)
    calc ∑ ω ∈ Ω, r ^ 4 * H.weaklySatisfiedCount (toLab ω)
        < ∑ _ω ∈ Ω, E'.card := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hΩ_pos) hlt_each
      _ = E'.card * Ω.card := by simp [Nat.mul_comm]
  rw [← Finset.mul_sum] at hlt_sum
  omega

/-- **Claim 2 (`cl:colliding`, fractional form)**: if more than an `r⁴ α` fraction of hyperedges
are colliding under a selection `X'` of congestion `< r`, then some labeling weakly satisfies
strictly more than an `α` fraction of hyperedges. -/
theorem exists_labeling_weaklySatisfies_frac_of_colliding {r : ℕ} {Z : Type*}
    [Fintype Z] (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) (hr : 1 ≤ r) (hE : 0 < Fintype.card H.E)
    {X' : Finset (LabelCoverSetIdx H)} [DecidablePred (IsColliding H X')]
    (hcong : (mcspOfLabelCover H P hL).congestion X' < r)
    (hdeg : ∀ v : H.Vertex, 0 < H.vertexDegree v) {α : ℝ}
    (hfrac : (r : ℝ) ^ 4 * α <
      ((Finset.univ.filter (IsColliding H X')).card : ℝ) / (Fintype.card H.E : ℝ)) :
    ∃ σ : H.Labeling, α < H.weaklySatisfiedFrac σ := by
  obtain ⟨σ, hσ⟩ := exists_labeling_weaklySatisfies_of_colliding H P hL hr hcong hdeg
  refine ⟨σ, ?_⟩
  have hE_pos : (0 : ℝ) < Fintype.card H.E := by exact_mod_cast hE
  have hr4_pos : (0 : ℝ) < (r : ℝ) ^ 4 := by positivity
  have hreal : ((Finset.univ.filter (IsColliding H X')).card : ℝ) ≤
      (r : ℝ) ^ 4 * (H.weaklySatisfiedCount σ : ℝ) := by exact_mod_cast hσ
  have hdiv : ((Finset.univ.filter (IsColliding H X')).card : ℝ) / (Fintype.card H.E : ℝ) ≤
      (r : ℝ) ^ 4 * H.weaklySatisfiedFrac σ := by
    rw [H.weaklySatisfiedFrac_eq σ, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hreal hE_pos.le
  have hlt : (r : ℝ) ^ 4 * α < (r : ℝ) ^ 4 * H.weaklySatisfiedFrac σ := hfrac.trans_le hdiv
  exact lt_of_mul_lt_mul_left hlt hr4_pos.le

/-- **Claim 3 (`cl:counting`)**: in a `d₀`-regular `r`-Hypergraph Label Cover instance, for any
selection `X'` of size `t = |V|`, the sum of edge weights satisfies `∑_h λ(h) = r |E|`. -/
theorem sum_edgeWeight_eq {r d₀ : ℕ} (H : HypergraphLabelCover r)
    (hreg : H.IsRegular d₀) {X' : Finset (LabelCoverSetIdx H)}
    (hX' : X'.card = Fintype.card H.Vertex) :
    ∑ h : H.E, edgeWeight H X' h = r * Fintype.card H.E := by
  have hswap : ∑ h : H.E, edgeWeight H X' h = ∑ x ∈ X', H.vertexDegree x.1 := by
    simp only [edgeWeight, edgeSets, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [H.vertexDegree_eq x.1, Finset.card_filter]
  rw [hswap, Finset.sum_congr rfl fun x _ => hreg.degree_eq x.1, Finset.sum_const, smul_eq_mul, hX']
  exact H.card_vertex_mul_degree_of_isRegular hreg

/-- **Lemma 9 (`lm:NO`)**: if `H` is `d₀`-regular with `0 < d₀`, `0 < |E|`, every labeling weakly
satisfies at most an `α` fraction of hyperedges, and `r⁷ α < 1`, then every feasible selection `X'`
of `mcspOfLabelCover H P hL` incurs congestion at least `r` (and hence `optCongestion ≥ r`). -/
theorem mcspOfLabelCover_no {r d₀ : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) (hr : 1 ≤ r) (hd₀ : 0 < d₀)
    (hreg : H.IsRegular d₀) (hE : 0 < Fintype.card H.E)
    {α : ℝ} (hsound : ∀ σ : H.Labeling, H.weaklySatisfiedFrac σ ≤ α)
    (hgap : (r : ℝ) ^ 7 * α < 1)
    {X' : Finset (LabelCoverSetIdx H)} (hX' : X'.card = (mcspOfLabelCover H P hL).t) :
    r ≤ (mcspOfLabelCover H P hL).congestion X' := by
  classical
  have hdeg : ∀ v : H.Vertex, 0 < H.vertexDegree v := fun v => (hreg.degree_eq v).symm ▸ hd₀
  by_contra hcong
  push Not at hcong
  let E' : Finset H.E := Finset.univ.filter (IsColliding H X')
  let E'' : Finset H.E := Finset.univ.filter fun h => ¬ IsColliding H X' h
  have hE_pos : (0 : ℝ) < Fintype.card H.E := by exact_mod_cast hE
  -- Bound the number of colliding edges using Claim 2.
  have hE'_card : (E'.card : ℝ) ≤ (r : ℝ) ^ 4 * α * (Fintype.card H.E : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hfrac : (r : ℝ) ^ 4 * α < (E'.card : ℝ) / (Fintype.card H.E : ℝ) :=
      (lt_div_iff₀ hE_pos).mpr hgt
    obtain ⟨σ, hσ⟩ :=
      exists_labeling_weaklySatisfies_frac_of_colliding H P hL hr hE hcong hdeg hfrac
    linarith [hsound σ]
  -- Bound the total weight on colliding edges using Claim 1 and `r⁷ α < 1`.
  have hsum_E' : (∑ h ∈ E', edgeWeight H X' h : ℝ) < (Fintype.card H.E : ℝ) := by
    have hle1 : (∑ h ∈ E', edgeWeight H X' h : ℝ) ≤ (E'.card : ℝ) * (r : ℝ) ^ 3 := by
      have hnat : ∑ h ∈ E', edgeWeight H X' h ≤ E'.card * r ^ 3 := by
        calc ∑ h ∈ E', edgeWeight H X' h
            ≤ ∑ _h ∈ E', r ^ 3 :=
              Finset.sum_le_sum fun h _ => (edgeWeight_lt H P hL hr hcong hdeg h).le
          _ = E'.card * r ^ 3 := by simp
      exact_mod_cast hnat
    have hle2 : (E'.card : ℝ) * (r : ℝ) ^ 3 ≤
        (r : ℝ) ^ 7 * α * (Fintype.card H.E : ℝ) := by
      calc (E'.card : ℝ) * (r : ℝ) ^ 3
          ≤ ((r : ℝ) ^ 4 * α * (Fintype.card H.E : ℝ)) * (r : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hE'_card (by positivity)
        _ = (r : ℝ) ^ 7 * α * (Fintype.card H.E : ℝ) := by ring
    have hlt3 : (r : ℝ) ^ 7 * α * (Fintype.card H.E : ℝ) < (Fintype.card H.E : ℝ) := by
      nlinarith
    exact (hle1.trans hle2).trans_lt hlt3
  -- Apply Claim 3 to find a non-colliding hyperedge `h` with `λ(h) ≥ r`.
  have hsplit : ∑ h ∈ E', edgeWeight H X' h + ∑ h ∈ E'', edgeWeight H X' h =
      r * Fintype.card H.E := by
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ (IsColliding H X')]
    exact sum_edgeWeight_eq H hreg hX'
  have hsum_E'' : ((r - 1 : ℕ) : ℝ) * (Fintype.card H.E : ℝ) <
      (∑ h ∈ E'', edgeWeight H X' h : ℝ) := by
    have hsplitR : (∑ h ∈ E', edgeWeight H X' h : ℝ) + (∑ h ∈ E'', edgeWeight H X' h : ℝ) =
        (r : ℝ) * (Fintype.card H.E : ℝ) := by exact_mod_cast hsplit
    have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
    rw [hsub]
    linarith
  have hex_heavy : ∃ h ∈ E'', r ≤ edgeWeight H X' h := by
    by_contra hnone
    push Not at hnone
    have hbound : ∑ h ∈ E'', edgeWeight H X' h ≤ (r - 1) * Fintype.card H.E := by
      calc ∑ h ∈ E'', edgeWeight H X' h
          ≤ ∑ _h ∈ E'', (r - 1) := Finset.sum_le_sum fun h hh => Nat.le_sub_one_of_lt (hnone h hh)
        _ = E''.card * (r - 1) := by simp
        _ ≤ Fintype.card H.E * (r - 1) := Nat.mul_le_mul_right _ (Finset.card_le_univ E'')
        _ = (r - 1) * Fintype.card H.E := Nat.mul_comm _ _
    have hboundR : (∑ h ∈ E'', edgeWeight H X' h : ℝ) ≤
        ((r - 1 : ℕ) : ℝ) * (Fintype.card H.E : ℝ) := by exact_mod_cast hbound
    linarith
  obtain ⟨h, hhE'', hheavy⟩ := hex_heavy
  have hnot_coll : ¬ IsColliding H X' h := (Finset.mem_filter.mp hhE'').2
  -- Extract colors projected by `Λ_h` and apply `P.rIntersecting`.
  let Ch : Finset H.C := (edgeSets H X' h).image fun x => H.proj h x.1.1 x.2
  have hpart_unique : ∀ x ∈ edgeSets H X' h, ∀ x' ∈ edgeSets H X' h,
      H.proj h x.1.1 x.2 = H.proj h x'.1.1 x'.2 → x.1.1 = x'.1.1 := by
    intro x hx x' hx' hpeq
    by_contra hjne
    apply hnot_coll
    exact ⟨x, hx, x', hx', fun hv => hjne (congrArg Sigma.fst hv), hpeq⟩
  let jOf : H.C → Fin r := fun c =>
    if hc : c ∈ Ch then (Classical.choose (Finset.mem_image.mp hc)).1.1
    else ⟨0, hr⟩
  have hjOf_eq : ∀ x ∈ edgeSets H X' h, jOf (H.proj h x.1.1 x.2) = x.1.1 := by
    intro x hx
    have hc : H.proj h x.1.1 x.2 ∈ Ch := Finset.mem_image_of_mem _ hx
    dsimp only [jOf]
    rw [dite_eq_left hc]
    have hspec := Classical.choose_spec (Finset.mem_image.mp hc)
    exact hpart_unique _ hspec.1 x hx hspec.2
  by_cases hCh : Ch.card ≤ r
  · obtain ⟨z, hz⟩ := P.rIntersecting Ch hCh jOf
    have hsub : edgeSets H X' h ⊆
        X'.filter (fun x => (h, z) ∈ (mcspOfLabelCover H P hL).sets x) := by
      intro x hx
      rw [Finset.mem_filter, mem_mcspOfLabelCover_sets]
      refine ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, ?_⟩
      have hzc := hz (H.proj h x.1.1 x.2) (Finset.mem_image_of_mem _ hx)
      rw [hjOf_eq x hx] at hzc
      exact hzc
    have hle_cong : r ≤ (mcspOfLabelCover H P hL).congestionAt X' (h, z) := by
      rw [MCSPInstance.congestionAt_eq_card_filter]
      exact hheavy.trans (Finset.card_le_card hsub)
    have hle := hle_cong.trans ((mcspOfLabelCover H P hL).congestionAt_le_congestion X' (h, z))
    omega
  · push Not at hCh
    obtain ⟨T, hTCh, hTcard⟩ := Finset.exists_subset_card_eq hCh.le
    obtain ⟨z, hz⟩ := P.rIntersecting T hTcard.le jOf
    let pick : ∀ c : H.C, c ∈ T → LabelCoverSetIdx H := fun c hc =>
      Classical.choose (Finset.mem_image.mp (hTCh hc))
    let hit : Finset (LabelCoverSetIdx H) := T.attach.image fun c => pick c.1 c.2
    have hhit_inj : Function.Injective (fun c : {c // c ∈ T} => pick c.1 c.2) := by
      intro c₁ c₂ heq
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (hTCh c₁.2))).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (hTCh c₂.2))).2
      apply Subtype.ext
      rw [← h1, ← h2]
      exact congrArg (fun x : LabelCoverSetIdx H => H.proj h x.1.1 x.2) heq
    have hhit_sub : hit ⊆ X'.filter (fun x => (h, z) ∈ (mcspOfLabelCover H P hL).sets x) := by
      intro x hx
      obtain ⟨⟨c, hc⟩, -, rfl⟩ := Finset.mem_image.mp hx
      have hspec := Classical.choose_spec (Finset.mem_image.mp (hTCh hc))
      rw [Finset.mem_filter, mem_mcspOfLabelCover_sets]
      refine ⟨(Finset.mem_filter.mp hspec.1).1, (Finset.mem_filter.mp hspec.1).2, ?_⟩
      have hzc := hz c hc
      have hjeq := hjOf_eq (pick c hc) hspec.1
      rw [hspec.2] at hjeq ⊢
      exact hzc.trans hjeq
    have hle_cong : r ≤ (mcspOfLabelCover H P hL).congestionAt X' (h, z) := by
      rw [MCSPInstance.congestionAt_eq_card_filter]
      calc r = T.card := hTcard.symm
        _ = T.attach.card := Finset.card_attach.symm
        _ = hit.card := (Finset.card_image_of_injective _ hhit_inj).symm
        _ ≤ _ := Finset.card_le_card hhit_sub
    have hle := hle_cong.trans ((mcspOfLabelCover H P hL).congestionAt_le_congestion X' (h, z))
    omega

/-- Corollary of Lemma 9: on a sound NO-instance, `r ≤ optCongestion`. -/
theorem mcspOfLabelCover_optCongestion_ge {r d₀ : ℕ} {Z : Type*} [Fintype Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hL : ∀ j : Fin r, Nonempty (H.L j)) (hr : 1 ≤ r) (hd₀ : 0 < d₀)
    (hreg : H.IsRegular d₀) (hE : 0 < Fintype.card H.E)
    {α : ℝ} (hsound : ∀ σ : H.Labeling, H.weaklySatisfiedFrac σ ≤ α)
    (hgap : (r : ℝ) ^ 7 * α < 1) :
    r ≤ (mcspOfLabelCover H P hL).optCongestion := by
  obtain ⟨X', hcard, hopt⟩ := (mcspOfLabelCover H P hL).exists_opt
  rw [← hopt]
  exact mcspOfLabelCover_no H P hL hr hd₀ hreg hE hsound hgap hcard

/-! ### Section 4: Reduction to Robust `k`-Median on Line Metrics (Lemmas 12 & 13) -/

/-- Maximum label-set cardinality across all parts `j ∈ Fin r`. -/
noncomputable def maxLabelCard {r : ℕ} (H : HypergraphLabelCover r) : ℕ :=
  (Finset.univ : Finset (Fin r)).sup fun j => Fintype.card (H.L j)

/-- Integer coordinate on the real line (`main.tex` §4, L546): vertex `v` gets block
`a * (maxLabelCard H + 2)` and label `ℓ ∈ L_{j(v)}` gets offset `0, …, |L_{j(v)}| - 1`. -/
noncomputable def lineCoord {r : ℕ} (H : HypergraphLabelCover r) (x : LabelCoverSetIdx H) : ℕ :=
  (Fintype.equivFin H.Vertex x.1 : ℕ) * (maxLabelCard H + 2) +
    (Fintype.equivFin (H.L x.1.1) x.2 : ℕ)

/-- Real-line embedding `φ : LabelCoverSetIdx H → ℝ` of Section 4 (`main.tex` L546). -/
noncomputable def lineEmbed {r : ℕ} (H : HypergraphLabelCover r) (x : LabelCoverSetIdx H) : ℝ :=
  (lineCoord H x : ℝ)

/-- `lineCoord H` is injective: distinct `(v, ℓ)` receive distinct integer positions. -/
theorem lineCoord_injective {r : ℕ} (H : HypergraphLabelCover r) :
    Function.Injective (lineCoord H) := by
  intro x y hxy
  unfold lineCoord at hxy
  set B := maxLabelCard H + 2
  have hx_lt : (Fintype.equivFin (H.L x.1.1) x.2 : ℕ) < B := by
    have h1 : (Fintype.equivFin (H.L x.1.1) x.2 : ℕ) < Fintype.card (H.L x.1.1) :=
      (Fintype.equivFin (H.L x.1.1) x.2).2
    have h2 : Fintype.card (H.L x.1.1) ≤ maxLabelCard H :=
      Finset.le_sup (f := fun j => Fintype.card (H.L j)) (Finset.mem_univ x.1.1)
    omega
  have hy_lt : (Fintype.equivFin (H.L y.1.1) y.2 : ℕ) < B := by
    have h1 : (Fintype.equivFin (H.L y.1.1) y.2 : ℕ) < Fintype.card (H.L y.1.1) :=
      (Fintype.equivFin (H.L y.1.1) y.2).2
    have h2 : Fintype.card (H.L y.1.1) ≤ maxLabelCard H :=
      Finset.le_sup (f := fun j => Fintype.card (H.L j)) (Finset.mem_univ y.1.1)
    omega
  have hB_pos : 0 < B := by omega
  have hdiv : (Fintype.equivFin H.Vertex x.1 : ℕ) = (Fintype.equivFin H.Vertex y.1 : ℕ) := by
    have h1 := congrArg (· / B) hxy
    rw [Nat.mul_comm _ B, Nat.mul_comm _ B, Nat.mul_add_div hB_pos, Nat.mul_add_div hB_pos,
      Nat.div_eq_of_lt hx_lt, Nat.div_eq_of_lt hy_lt] at h1
    omega
  have hv : x.1 = y.1 := (Fintype.equivFin H.Vertex).injective (Fin.ext hdiv)
  cases x with
  | mk vx ℓx =>
    cases y with
    | mk vy ℓy =>
      dsimp only at hv hxy hdiv
      subst hv
      have hℓ_val :
          (Fintype.equivFin (H.L vx.1) ℓx : ℕ) = (Fintype.equivFin (H.L vx.1) ℓy : ℕ) := by
        omega
      have hℓ : ℓx = ℓy := (Fintype.equivFin (H.L vx.1)).injective (Fin.ext hℓ_val)
      subst hℓ
      rfl

/-- `lineEmbed H` is injective. -/
theorem lineEmbed_injective {r : ℕ} (H : HypergraphLabelCover r) :
    Function.Injective (lineEmbed H) := fun _ _ h =>
  lineCoord_injective H (Nat.cast_injective h)

/-- Within the same vertex `v`, `lineEmbed` places labels at unit integer spacing (`main.tex` L546).
-/
theorem dist_lineEmbed_same_vertex {r : ℕ} (H : HypergraphLabelCover r)
    (v : H.Vertex) (ℓ ℓ' : H.L v.1) :
    |lineEmbed H ⟨v, ℓ⟩ - lineEmbed H ⟨v, ℓ'⟩| =
      |((Fintype.equivFin (H.L v.1) ℓ : ℕ) : ℝ) - ((Fintype.equivFin (H.L v.1) ℓ' : ℕ) : ℝ)| := by
  simp only [lineEmbed, lineCoord, Nat.cast_add, Nat.cast_mul]
  ring_nf

/-- Between distinct vertices `v ≠ v'`, `lineEmbed` separates all locations by at least `2`
(`main.tex` L546). -/
theorem two_le_dist_lineEmbed_of_ne_vertex {r : ℕ} (H : HypergraphLabelCover r)
    {x y : LabelCoverSetIdx H} (hne : x.1 ≠ y.1) :
    2 ≤ |lineEmbed H x - lineEmbed H y| := by
  set B := maxLabelCard H + 2
  have hx_lt : (Fintype.equivFin (H.L x.1.1) x.2 : ℕ) ≤ maxLabelCard H :=
    (Fintype.equivFin (H.L x.1.1) x.2).2.le.trans
      (Finset.le_sup (f := fun j => Fintype.card (H.L j)) (Finset.mem_univ x.1.1))
  have hy_lt : (Fintype.equivFin (H.L y.1.1) y.2 : ℕ) ≤ maxLabelCard H :=
    (Fintype.equivFin (H.L y.1.1) y.2).2.le.trans
      (Finset.le_sup (f := fun j => Fintype.card (H.L j)) (Finset.mem_univ y.1.1))
  have hane : (Fintype.equivFin H.Vertex x.1 : ℕ) ≠ (Fintype.equivFin H.Vertex y.1 : ℕ) :=
    fun h => hne ((Fintype.equivFin H.Vertex).injective (Fin.ext h))
  unfold lineEmbed
  rcases lt_or_gt_of_ne hane with hlt | hgt
  · have hdiff : lineCoord H x + 2 ≤ lineCoord H y := by
      unfold lineCoord
      have h1 : (Fintype.equivFin H.Vertex x.1 : ℕ) + 1 ≤ (Fintype.equivFin H.Vertex y.1 : ℕ) := hlt
      have h2 : ((Fintype.equivFin H.Vertex x.1 : ℕ) + 1) * B ≤
          (Fintype.equivFin H.Vertex y.1 : ℕ) * B := Nat.mul_le_mul_right B h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      dsimp only [B] at h2
      omega
    have hdiffR : (lineCoord H x : ℝ) + 2 ≤ (lineCoord H y : ℝ) := by exact_mod_cast hdiff
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hdiff : lineCoord H y + 2 ≤ lineCoord H x := by
      unfold lineCoord
      have h1 : (Fintype.equivFin H.Vertex y.1 : ℕ) + 1 ≤ (Fintype.equivFin H.Vertex x.1 : ℕ) := hgt
      have h2 : ((Fintype.equivFin H.Vertex y.1 : ℕ) + 1) * B ≤
          (Fintype.equivFin H.Vertex x.1 : ℕ) * B := Nat.mul_le_mul_right B h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      dsimp only [B] at h2
      omega
    have hdiffR : (lineCoord H y : ℝ) + 2 ≤ (lineCoord H x : ℝ) := by exact_mod_cast hdiff
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Any two distinct locations in `lineEmbed H` are at distance at least `1` (`main.tex` L571). -/
theorem one_le_dist_lineEmbed_of_ne {r : ℕ} (H : HypergraphLabelCover r)
    {x y : LabelCoverSetIdx H} (hne : x ≠ y) :
    1 ≤ |lineEmbed H x - lineEmbed H y| := by
  have hcne : lineCoord H x ≠ lineCoord H y := fun h => hne (lineCoord_injective H h)
  unfold lineEmbed
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · have hle : (lineCoord H x : ℝ) + 1 ≤ (lineCoord H y : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hle : (lineCoord H y : ℝ) + 1 ≤ (lineCoord H x : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Section 4 (`subsec:hard:line`): Robust `k`-Median instance on the line metric
`LineMetric (lineEmbed H) (lineEmbed_injective H)` constructed from `H` and `P`, assuming
`0 < |V|` and `2 ≤ |L_j|` for every part `j` so `k = |X| - |V| ≥ 1`. -/
noncomputable def lineMedianOfLabelCover {r : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hV : 0 < Fintype.card H.Vertex) (hL2 : ∀ j : Fin r, 2 ≤ Fintype.card (H.L j)) :
    RobustKMedianInstance (LineMetric (lineEmbed H) (lineEmbed_injective H)) (H.E × Z) where
  clientSets e :=
    let hL : ∀ j : Fin r, Nonempty (H.L j) := fun j =>
      Fintype.card_pos_iff.mp (by have := hL2 j; omega : 0 < Fintype.card (H.L j))
    Finset.univ.filter fun u => e ∈ (mcspOfLabelCover H P hL).sets u.val
  k := Fintype.card (LabelCoverSetIdx H) - Fintype.card H.Vertex
  hk_pos := by
    apply Nat.sub_pos_of_lt
    have hcard : Fintype.card (LabelCoverSetIdx H) = ∑ v : H.Vertex, Fintype.card (H.L v.1) :=
      Fintype.card_sigma (α := fun v : H.Vertex => H.L v.1)
    rw [hcard]
    have hsum : 2 * Fintype.card H.Vertex ≤ ∑ v : H.Vertex, Fintype.card (H.L v.1) := by
      calc 2 * Fintype.card H.Vertex
          = ∑ _v : H.Vertex, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ v : H.Vertex, Fintype.card (H.L v.1) := Finset.sum_le_sum fun v _ => hL2 v.1
    omega
  hk_le := by
    rw [Fintype.card_congr (LineMetric.equiv (lineEmbed H) (lineEmbed_injective H))]
    exact Nat.sub_le _ _

/-- **Lemma 12 (`lm:reduction:line1`)**: if `H` admits a labeling `σ` that strongly satisfies every
hyperedge, then `lineMedianOfLabelCover H P hV hL2` admits a feasible facility set `F` of size `k`
with objective at most `1` (and equal to `1` whenever `H.E` and `Z` are nonempty), so `optCost ≤ 1`.
-/
theorem lineMedianOfLabelCover_yes {r : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hV : 0 < Fintype.card H.Vertex) (hL2 : ∀ j : Fin r, 2 ≤ Fintype.card (H.L j))
    (hr : 1 ≤ r) {σ : H.Labeling} (hσ : H.StronglySatisfiesAll σ) :
    ∃ (F : Finset (LineMetric (lineEmbed H) (lineEmbed_injective H)))
      (hcard : F.card = (lineMedianOfLabelCover H P hV hL2).k),
      (lineMedianOfLabelCover H P hV hL2).objective F
        (Finset.card_pos.mp (hcard ▸ (lineMedianOfLabelCover H P hV hL2).hk_pos)) ≤ 1 ∧
      (Nonempty (H.E × Z) →
        (lineMedianOfLabelCover H P hV hL2).objective F
          (Finset.card_pos.mp (hcard ▸ (lineMedianOfLabelCover H P hV hL2).hk_pos)) = 1) := by
  let f : H.Vertex → LabelCoverSetIdx H := fun v => ⟨v, σ v.1 v.2⟩
  have hf_inj : Function.Injective f := fun _ _ h => congrArg Sigma.fst h
  let X' : Finset (LabelCoverSetIdx H) := Finset.univ.image f
  have hX'_card : X'.card = Fintype.card H.Vertex := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  let F : Finset (LineMetric (lineEmbed H) (lineEmbed_injective H)) :=
    Finset.univ.filter fun u => u.val ∉ X'
  have hval_inj : Function.Injective
      (LineMetric.val (φ := lineEmbed H) (hφ := lineEmbed_injective H)) :=
    fun a b h => by cases a; cases b; cases h; rfl
  have hF_card : F.card = (lineMedianOfLabelCover H P hV hL2).k := by
    have hmap : F.image LineMetric.val = X'ᶜ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        F]
      exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ hu, fun hx => ⟨LineMetric.mk x, hx, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ hval_inj, hmap, Finset.card_compl, hX'_card]
    rfl
  have hF_ne : F.Nonempty :=
    Finset.card_pos.mp (hF_card ▸ (lineMedianOfLabelCover H P hV hL2).hk_pos)
  -- Every location `u ∉ F` has an adjacent sibling at distance 1 inside `F`.
  have hdist_not_mem : ∀ u : LineMetric (lineEmbed H) (lineEmbed_injective H),
      u ∉ F → RobustKMedianInstance.clientDist u F hF_ne = 1 := by
    intro u huF
    have huX : u.val ∈ X' := by
      by_contra hnot
      exact huF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    obtain ⟨v, -, hvu⟩ := Finset.mem_image.mp huX
    let idx := (Fintype.equivFin (H.L v.1) (σ v.1 v.2)).1
    have hidx_lt : idx < Fintype.card (H.L v.1) := (Fintype.equivFin (H.L v.1) (σ v.1 v.2)).2
    have hcard_ge2 : 2 ≤ Fintype.card (H.L v.1) := hL2 v.1
    obtain ⟨idx', hidx'_lt, hdiff1⟩ :
        ∃ idx' < Fintype.card (H.L v.1), |(idx : ℝ) - (idx' : ℝ)| = 1 := by
      by_cases htop : idx + 1 < Fintype.card (H.L v.1)
      · refine ⟨idx + 1, htop, ?_⟩
        push_cast
        rw [show (idx : ℝ) - ((idx : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
      · refine ⟨idx - 1, by omega, ?_⟩
        have hpos : 1 ≤ idx := by omega
        rw [Nat.cast_sub hpos, Nat.cast_one, show (idx : ℝ) - ((idx : ℝ) - 1) = 1 by ring, abs_one]
    let ℓ' : H.L v.1 := (Fintype.equivFin (H.L v.1)).symm ⟨idx', hidx'_lt⟩
    have hℓ'_ne : ℓ' ≠ σ v.1 v.2 := by
      intro heq
      have hval : idx' = idx := by
        have := congrArg (fun a => (Fintype.equivFin (H.L v.1) a).1) heq
        simpa [ℓ', idx] using this
      rw [hval, sub_self, abs_zero] at hdiff1
      norm_num at hdiff1
    let w : LineMetric (lineEmbed H) (lineEmbed_injective H) := LineMetric.mk ⟨v, ℓ'⟩
    have hwF : w ∈ F := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
      obtain ⟨v', -, hv'⟩ := Finset.mem_image.mp hmem
      have hv_eq : v' = v := congrArg Sigma.fst hv'
      subst hv_eq
      have hℓ_eq : σ v'.1 v'.2 = ℓ' := eq_of_heq (Sigma.mk.inj hv').2
      exact hℓ'_ne hℓ_eq.symm
    have hdist_uw : dist u w = 1 := by
      rw [LineMetric.dist_eq]
      have hu_eq : u.val = ⟨v, σ v.1 v.2⟩ := hvu.symm
      rw [hu_eq]
      change |lineEmbed H ⟨v, σ v.1 v.2⟩ - lineEmbed H ⟨v, ℓ'⟩| = 1
      rw [dist_lineEmbed_same_vertex]
      simpa [ℓ', idx] using hdiff1
    refine le_antisymm ?_ ?_
    · exact (RobustKMedianInstance.clientDist_le hF_ne hwF).trans_eq hdist_uw
    · rw [RobustKMedianInstance.le_clientDist_iff]
      intro w' hw'
      have hne : u.val ≠ w'.val := fun h => huF (by cases u; cases w'; cases h; exact hw')
      rw [LineMetric.dist_eq]
      exact one_le_dist_lineEmbed_of_ne H hne
  -- Every client set `S(e)` contains a unique element outside `F`, so its cost is exactly `1`.
  have hcset_eq : ∀ e : H.E × Z,
      (lineMedianOfLabelCover H P hV hL2).clientSetCost F hF_ne e = 1 := by
    intro ⟨h, z⟩
    rw [RobustKMedianInstance.clientSetCost_eq_sum]
    let j₀ : Fin r := ⟨0, hr⟩
    let c : H.C := H.proj h j₀ (σ j₀ (H.edgeVertex h j₀))
    let jstar : Fin r := P.part z c
    let ustar : LineMetric (lineEmbed H) (lineEmbed_injective H) :=
      LineMetric.mk (f ⟨jstar, H.edgeVertex h jstar⟩)
    have hustar_mem : ustar ∈ (lineMedianOfLabelCover H P hV hL2).clientSets (h, z) := by
      simp only [lineMedianOfLabelCover, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_mcspOfLabelCover_sets, ustar, f]
      have hproj : H.proj h jstar (σ jstar (H.edgeVertex h jstar)) = c :=
        ((H.stronglySatisfies_iff σ h).mp ((H.stronglySatisfiesAll_iff σ).mp hσ h)) jstar j₀
      rw [hproj]
    have hustar_notF : ustar ∉ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_not, X', Finset.mem_image,
        ustar]
      exact ⟨⟨jstar, H.edgeVertex h jstar⟩, rfl⟩
    have hother_zero : ∀ u ∈ (lineMedianOfLabelCover H P hV hL2).clientSets (h, z),
        u ≠ ustar → RobustKMedianInstance.clientDist u F hF_ne = 0 := by
      intro u hu hne
      apply RobustKMedianInstance.clientDist_eq_zero_of_mem hF_ne
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun huX => hne ?_⟩
      obtain ⟨⟨j, v⟩, -, hvu⟩ := Finset.mem_image.mp huX
      have hu_in := (Finset.mem_filter.mp hu).2
      rw [mem_mcspOfLabelCover_sets] at hu_in
      rw [← hvu] at hu_in
      obtain ⟨hv, hpart⟩ := hu_in
      dsimp only [f] at hv hpart
      subst hv
      have hproj : H.proj h j (σ j (H.edgeVertex h j)) = c :=
        ((H.stronglySatisfies_iff σ h).mp ((H.stronglySatisfiesAll_iff σ).mp hσ h)) j j₀
      rw [hproj] at hpart
      have hj : j = jstar := hpart.symm
      subst hj
      cases u
      dsimp only at hvu
      subst hvu
      rfl
    rw [Finset.sum_eq_single ustar (fun u hu hne => hother_zero u hu hne)
      (fun hnot => absurd hustar_mem hnot)]
    exact hdist_not_mem ustar hustar_notF
  refine ⟨F, hF_card, ?_, ?_⟩
  · by_cases hne : (Finset.univ : Finset (H.E × Z)).Nonempty
    · rw [(lineMedianOfLabelCover H P hV hL2).objective_eq_max' F hF_ne hne, Finset.max'_le_iff]
      intro y hy
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hy
      rw [hcset_eq e]
    · rw [(lineMedianOfLabelCover H P hV hL2).objective_eq_zero_of_isEmpty F hF_ne hne]
      norm_num
  · intro ⟨e⟩
    have hne : (Finset.univ : Finset (H.E × Z)).Nonempty := ⟨e, Finset.mem_univ e⟩
    rw [(lineMedianOfLabelCover H P hV hL2).objective_eq_max' F hF_ne hne]
    refine le_antisymm ?_ ?_
    · rw [Finset.max'_le_iff]
      intro y hy
      obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp hy
      rw [hcset_eq e']
    · rw [← hcset_eq e]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))

/-- **Lemma 13 (`lm:reduction:line2`)**: on a sound NO-instance with `r⁷ α < 1`, every feasible
facility set `F` of `lineMedianOfLabelCover H P hV hL2` incurs objective at least `r` (and hence
`(r : ℝ) ≤ optCost`). -/
theorem lineMedianOfLabelCover_no {r d₀ : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hV : 0 < Fintype.card H.Vertex) (hL2 : ∀ j : Fin r, 2 ≤ Fintype.card (H.L j))
    (hr : 1 ≤ r) (hd₀ : 0 < d₀) (hreg : H.IsRegular d₀) (hE : 0 < Fintype.card H.E)
    {α : ℝ} (hsound : ∀ σ : H.Labeling, H.weaklySatisfiedFrac σ ≤ α)
    (hgap : (r : ℝ) ^ 7 * α < 1)
    {F : Finset (LineMetric (lineEmbed H) (lineEmbed_injective H))}
    (hcard : F.card = (lineMedianOfLabelCover H P hV hL2).k) :
    (r : ℝ) ≤ (lineMedianOfLabelCover H P hV hL2).objective F
      (Finset.card_pos.mp (hcard ▸ (lineMedianOfLabelCover H P hV hL2).hk_pos)) := by
  let hL : ∀ j : Fin r, Nonempty (H.L j) := fun j =>
    Fintype.card_pos_iff.mp (by have := hL2 j; omega : 0 < Fintype.card (H.L j))
  have hF_ne : F.Nonempty :=
    Finset.card_pos.mp (hcard ▸ (lineMedianOfLabelCover H P hV hL2).hk_pos)
  let X' : Finset (LabelCoverSetIdx H) := Finset.univ.filter fun x => LineMetric.mk x ∉ F
  have hval_inj : Function.Injective
      (LineMetric.val (φ := lineEmbed H) (hφ := lineEmbed_injective H)) :=
    fun a b h => by cases a; cases b; cases h; rfl
  have hX'_card : X'.card = (mcspOfLabelCover H P hL).t := by
    have hFval : (F.image LineMetric.val).card =
        Fintype.card (LabelCoverSetIdx H) - Fintype.card H.Vertex := by
      rw [Finset.card_image_of_injective _ hval_inj, hcard]
      rfl
    have hcompl : X' = (F.image LineMetric.val)ᶜ := by
      ext x
      simp only [X', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_image]
      exact ⟨fun hx ⟨u, hu, hux⟩ => hx (by cases u; dsimp only at hux; subst hux; exact hu),
        fun hx hmem => hx ⟨LineMetric.mk x, hmem, rfl⟩⟩
    have hle : Fintype.card H.Vertex ≤ Fintype.card (LabelCoverSetIdx H) :=
      (mcspOfLabelCover H P hL).ht
    rw [hcompl, Finset.card_compl, hFval]
    change Fintype.card (LabelCoverSetIdx H) -
        (Fintype.card (LabelCoverSetIdx H) - Fintype.card H.Vertex) = Fintype.card H.Vertex
    omega
  have hcong_ge : r ≤ (mcspOfLabelCover H P hL).congestion X' :=
    mcspOfLabelCover_no H P hL hr hd₀ hreg hE hsound hgap hX'_card
  obtain ⟨e, he⟩ := (MCSPInstance.le_congestion_iff_exists hr).mp hcong_ge
  rw [MCSPInstance.congestionAt_eq_card_filter] at he
  let missed : Finset (LineMetric (lineEmbed H) (lineEmbed_injective H)) :=
    (X'.filter fun x => e ∈ (mcspOfLabelCover H P hL).sets x).image LineMetric.mk
  have hmk_inj : Function.Injective
      (LineMetric.mk (φ := lineEmbed H) (hφ := lineEmbed_injective H)) :=
    fun _ _ h => congrArg LineMetric.val h
  have hmissed_sub : missed ⊆ (lineMedianOfLabelCover H P hV hL2).clientSets e := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hdist_ge1 : ∀ u ∈ missed, 1 ≤ RobustKMedianInstance.clientDist u F hF_ne := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have hxnotF : LineMetric.mk x ∉ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    rw [RobustKMedianInstance.le_clientDist_iff]
    intro w hw
    have hne : x ≠ w.val := fun h => hxnotF (by cases w; dsimp only at h; subst h; exact hw)
    rw [LineMetric.dist_eq]
    exact one_le_dist_lineEmbed_of_ne H hne
  have hcost_ge : (r : ℝ) ≤ (lineMedianOfLabelCover H P hV hL2).clientSetCost F hF_ne e := by
    rw [RobustKMedianInstance.clientSetCost_eq_sum]
    calc (r : ℝ)
        ≤ ((X'.filter fun x => e ∈ (mcspOfLabelCover H P hL).sets x).card : ℝ) := by
          exact_mod_cast he
      _ = (missed.card : ℝ) := by rw [Finset.card_image_of_injective _ hmk_inj]
      _ = ∑ _u ∈ missed, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ missed, RobustKMedianInstance.clientDist u F hF_ne :=
          Finset.sum_le_sum hdist_ge1
      _ ≤ ∑ u ∈ (lineMedianOfLabelCover H P hV hL2).clientSets e,
            RobustKMedianInstance.clientDist u F hF_ne :=
          Finset.sum_le_sum_of_subset_of_nonneg hmissed_sub fun u _ _ =>
            RobustKMedianInstance.clientDist_nonneg u F hF_ne
  exact hcost_ge.trans ((lineMedianOfLabelCover H P hV hL2).clientSetCost_le_objective F hF_ne e)

/-- Corollary of Lemmas 12 & 13: optimal cost bounds for `lineMedianOfLabelCover`. -/
theorem lineMedianOfLabelCover_optCost_no {r d₀ : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (H : HypergraphLabelCover r) (P : PartitionSystem r H.C Z)
    (hV : 0 < Fintype.card H.Vertex) (hL2 : ∀ j : Fin r, 2 ≤ Fintype.card (H.L j))
    (hr : 1 ≤ r) (hd₀ : 0 < d₀) (hreg : H.IsRegular d₀) (hE : 0 < Fintype.card H.E)
    {α : ℝ} (hsound : ∀ σ : H.Labeling, H.weaklySatisfiedFrac σ ≤ α)
    (hgap : (r : ℝ) ^ 7 * α < 1) :
    (r : ℝ) ≤ (lineMedianOfLabelCover H P hV hL2).optCost := by
  obtain ⟨F, hcard, hopt⟩ := (lineMedianOfLabelCover H P hV hL2).exists_opt
  rw [← hopt]
  exact lineMedianOfLabelCover_no H P hV hL2 hr hd₀ hreg hE hsound hgap hcard

end Papers.arxiv_1309_4602
