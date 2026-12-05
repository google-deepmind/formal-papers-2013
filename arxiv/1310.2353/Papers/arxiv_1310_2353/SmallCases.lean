module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Liu, Yumei Hu, "A note on the
   3-rainbow index of $K_{2,t}$", arXiv:1310.2353v1, https://arxiv.org/abs/1310.2353v1. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1310_2353.ColorCodes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Small Cases for the $3$-Rainbow Index of $K_{2,t}$ ($3 \le t \le 20$)

Formalization of the chessboard isolated-rook characterization, explicit small-palette color
codes, and exact values of $\mathrm{rx}_3(K_{2,t})$ for $3 \le t \le 20$ in Tingting Liu and
Yumei Hu, *"A note on the $3$-rainbow index of $K_{2,t}$"*, `arXiv:1310.2353v1`:

1. **Isolated rook configurations, Lemma 2.3, and Claim 3**: defines `IsIsolateRookFamily`,
   proves the $3 \times 3$ isolated-rook upper bound $|W| \le 4$ (and its ambient triple-isolated
   generalization), establishes `lemma_2_3` ($\mathrm{rx}_3(K_{2,3}) = \mathrm{rx}_3(K_{2,4}) = 3$
   and $\mathrm{rx}_3(K_{2,t}) \ge 4$ for $t \ge 5$) using `figOneCodes`, and proves `claim_three`
   ($\beta_B = 4$ whenever $|B| = 3$).
2. **Lemma 2.4 ($5 \le t \le 8$)**: proves the ambient $4$-palette bound $|Y| \le 4$ on every
   $3$-color-limited subset, derives $|W| \le 8$ by double counting across the four $3$-color
   subpalettes of `Fin 4`, constructs the $8$-rook $4 \times 4$ coloring `figTwoCodes`, and
   establishes `lemma_2_4` ($\mathrm{rx}_3(K_{2,t}) = 4$ for $5 \le t \le 8$ and
   $\mathrm{rx}_3(K_{2,t}) \ge 5$ for $t \ge 9$) together with $\beta_B = 8$ when $|B| = 4$.
3. **Lemma 2.5 ($9 \le t \le 20$)**: constructs the $20$-code $5 \times 5$ assignment
   `figFourACodes`, verifies $3$-rainbow colorability via the $5$-edge helper criterion for
   $10 \le t \le 20$ and the $\{1,2,3\}$-star check at $t = 9$, and establishes `lemma_2_5`
   ($\mathrm{rx}_3(K_{2,t}) = 5$ for $9 \le t \le 20$ and $\mathrm{rx}_3(K_{2,t}) \ge 6$ for
   $t \ge 21$).

## Main declarations

- `Papers.arxiv_1310_2353.IsIsolateRookFamily`,
  `Papers.arxiv_1310_2353.card_le_four_of_triple_isolate`,
  `Papers.arxiv_1310_2353.card_le_four_of_isIsolateRookFamily`,
  `Papers.arxiv_1310_2353.isIsolateRookFamily_colorCode_of_card_three`.
- `Papers.arxiv_1310_2353.figOneCodes`, `Papers.arxiv_1310_2353.lemma_2_3`,
  `Papers.arxiv_1310_2353.claim_three`, `Papers.arxiv_1310_2353.claim_three_finset`.
- `Papers.arxiv_1310_2353.figTwoCodes`, `Papers.arxiv_1310_2353.lemma_2_4`,
  `Papers.arxiv_1310_2353.betaB_eq_eight_of_encard_eq_four`.
- `Papers.arxiv_1310_2353.figFourACodes`, `Papers.arxiv_1310_2353.lemma_2_5`.

## Source correspondence

Corresponds to `bipartite_graph_.tex` lines 191–279:
- Lemma 2.3 (`lines 191–220`): `IsIsolateRookFamily`,
  `card_le_four_of_isIsolateRookFamily`, `isIsolateRookFamily_colorCode_of_card_three`,
  `figOneCodes`, `rainbowIndex_completeBipartite_two_three`,
  `rainbowIndex_completeBipartite_two_four`, `four_le_rainbowIndex_completeBipartite_two`,
  `lemma_2_3`.
- Claim 3 (`lines 221–224`): `claim_three`, `claim_three_finset`.
- Lemma 2.4 (`lines 226–248`): `card_le_four_of_isBLimited_card_four`,
  `fintypeCard_le_eight_of_isRainbowColoring_card_four`,
  `five_le_rainbowIndex_completeBipartite_two`, `figTwoCodes`, `lemma_2_4`,
  `betaB_eq_eight_of_encard_eq_four`.
- Lemma 2.5 (`lines 250–279`): `six_le_rainbowIndex_completeBipartite_two`,
  `figFourACodes`, `isRainbowColoring_three_figFourACodes`, `lemma_2_5`.
-/

@[expose] public section

namespace Papers.arxiv_1310_2353

open SimpleGraph

/-! ### Isolated Rook Configurations, Lemma 2.3, and Claim 3 -/

section IsolatedRooksAndLemma23

variable {W α : Type*}

/-- A rook placement `f : W → α × α` forms an *isolated rook family* if `f` is injective and any
three distinct elements of `W` either have pairwise distinct first coordinates or have pairwise
distinct second coordinates. -/
def IsIsolateRookFamily (f : W → α × α) : Prop :=
  Function.Injective f ∧
    ∀ w₁ w₂ w₃ : W, w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      ((f w₁).1 ≠ (f w₂).1 ∧ (f w₁).1 ≠ (f w₃).1 ∧ (f w₂).1 ≠ (f w₃).1) ∨
        ((f w₁).2 ≠ (f w₂).2 ∧ (f w₁).2 ≠ (f w₃).2 ∧ (f w₂).2 ≠ (f w₃).2)

/-- Definitional expansion of `IsIsolateRookFamily`. -/
lemma isIsolateRookFamily_def (f : W → α × α) :
    IsIsolateRookFamily f =
      (Function.Injective f ∧
        ∀ w₁ w₂ w₃ : W, w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
          ((f w₁).1 ≠ (f w₂).1 ∧ (f w₁).1 ≠ (f w₃).1 ∧ (f w₂).1 ≠ (f w₃).1) ∨
            ((f w₁).2 ≠ (f w₂).2 ∧ (f w₁).2 ≠ (f w₃).2 ∧ (f w₂).2 ≠ (f w₃).2)) :=
  rfl

/-- Characterization of `IsIsolateRookFamily`. -/
@[simp, grind =]
theorem isIsolateRookFamily_iff {f : W → α × α} :
    IsIsolateRookFamily f ↔
      Function.Injective f ∧
        ∀ w₁ w₂ w₃ : W, w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
          ((f w₁).1 ≠ (f w₂).1 ∧ (f w₁).1 ≠ (f w₃).1 ∧ (f w₂).1 ≠ (f w₃).1) ∨
            ((f w₁).2 ≠ (f w₂).2 ∧ (f w₁).2 ≠ (f w₃).2 ∧ (f w₂).2 ≠ (f w₃).2) :=
  Iff.rfl

private lemma no_l_tromino_of_triple_isolate {f : W → α × α} {Y : Finset W}
    (hiso : ∀ w₁ ∈ Y, ∀ w₂ ∈ Y, ∀ w₃ ∈ Y, w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      ((f w₁).1 ≠ (f w₂).1 ∧ (f w₁).1 ≠ (f w₃).1 ∧ (f w₂).1 ≠ (f w₃).1) ∨
        ((f w₁).2 ≠ (f w₂).2 ∧ (f w₁).2 ≠ (f w₃).2 ∧ (f w₂).2 ≠ (f w₃).2))
    {i₀ i' j₁ j₂ : α} {w₁ w₂ w₃ : W} (hw₁ : w₁ ∈ Y) (hw₂ : w₂ ∈ Y) (hw₃ : w₃ ∈ Y)
    (hf₁ : f w₁ = (i₀, j₁)) (hf₂ : f w₂ = (i₀, j₂)) (hf₃ : f w₃ = (i', j₁))
    (hj : j₁ ≠ j₂) (hi : i' ≠ i₀) : False := by
  have h12 : w₁ ≠ w₂ := by
    intro h; subst h; exact hj (congrArg Prod.snd (hf₁.symm.trans hf₂))
  have h13 : w₁ ≠ w₃ := by
    intro h; subst h; exact hi (congrArg Prod.fst (hf₁.symm.trans hf₃)).symm
  have h23 : w₂ ≠ w₃ := by
    intro h; subst h; exact hi (congrArg Prod.fst (hf₂.symm.trans hf₃)).symm
  rcases hiso w₁ hw₁ w₂ hw₂ w₃ hw₃ h12 h13 h23 with ⟨hrow, _⟩ | ⟨_, hcol, _⟩
  · exact hrow (by simp [hf₁, hf₂])
  · exact hcol (by simp [hf₁, hf₃])

/-- On a $3 \times 3$ subboard `B × B`, any subset `Y : Finset W` whose color codes satisfy the
isolated-triple condition has size at most `4`. -/
theorem card_le_four_of_triple_isolate {B : Finset α} (hB : B.card = 3)
    {f : W → α × α} {Y : Finset W} (hlim : IsBLimited (B : Set α) f Y)
    (hiso : ∀ w₁ ∈ Y, ∀ w₂ ∈ Y, ∀ w₃ ∈ Y, w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      ((f w₁).1 ≠ (f w₂).1 ∧ (f w₁).1 ≠ (f w₃).1 ∧ (f w₂).1 ≠ (f w₃).1) ∨
        ((f w₁).2 ≠ (f w₂).2 ∧ (f w₁).2 ≠ (f w₃).2 ∧ (f w₂).2 ≠ (f w₃).2)) :
    Y.card ≤ 4 := by
  classical
  by_contra hlt
  have h5 : 5 ≤ Y.card := by omega
  have hinjOn : Set.InjOn f (Y : Set W) := by
    intro w₁ hw₁ w₂ hw₂ hfeq
    by_contra hne
    have hcard_er : 1 ≤ ((Y.erase w₁).erase w₂).card := by
      have h1 : 4 ≤ (Y.erase w₁).card := by rw [Finset.card_erase_of_mem hw₁]; omega
      by_cases hw₂' : w₂ ∈ Y.erase w₁
      · rw [Finset.card_erase_of_mem hw₂']; omega
      · rw [Finset.erase_eq_of_notMem hw₂']; omega
    obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp hcard_er
    have h32 : w₃ ≠ w₂ := (Finset.mem_erase.mp hw₃).1
    have h31 : w₃ ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₃).2).1
    have hw₃Y : w₃ ∈ Y := Finset.erase_subset _ _ (Finset.erase_subset _ _ hw₃)
    rcases hiso w₁ hw₁ w₂ hw₂ w₃ hw₃Y hne h31.symm h32.symm with ⟨hrow, _⟩ | ⟨hcol, _⟩
    · exact hrow (congrArg Prod.fst hfeq)
    · exact hcol (congrArg Prod.snd hfeq)
  let S : Finset (α × α) := Y.image f
  have hScard : 5 ≤ S.card := by rwa [Finset.card_image_of_injOn hinjOn]
  have hSsub : S ⊆ B ×ˢ B := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨(hlim w hw).1, (hlim w hw).2⟩
  let row : α → Finset (α × α) := fun i ↦ S.filter (fun p ↦ p.1 = i)
  have hS_eq : S = B.biUnion row := by
    ext p
    simp only [Finset.mem_biUnion, row, Finset.mem_filter]
    refine ⟨fun hp ↦ ⟨p.1, (Finset.mem_product.mp (hSsub hp)).1, hp, rfl⟩,
      fun ⟨_, _, hp, _⟩ ↦ hp⟩
  have hdisj : Set.PairwiseDisjoint (B : Set α) row := by
    intro i _ j _ hij
    change Disjoint (row i) (row j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    exact hij ((Finset.mem_filter.mp hpi).2.symm.trans (Finset.mem_filter.mp hpj).2)
  have hsum : S.card = ∑ i ∈ B, (row i).card := by
    rw [hS_eq, Finset.card_biUnion hdisj]
  have hex_row : ∃ i₀ ∈ B, 2 ≤ (row i₀).card := by
    by_contra hno
    push Not at hno
    have hle3 : S.card ≤ 3 := by
      calc S.card = ∑ i ∈ B, (row i).card := hsum
        _ ≤ ∑ _i ∈ B, 1 := Finset.sum_le_sum fun i hi ↦ Nat.lt_succ_iff.mp (hno i hi)
        _ = 3 := by simp [hB]
    omega
  obtain ⟨i₀, hi₀B, hrow_ge⟩ := hex_row
  let S_in := S.filter (fun p ↦ p.1 = i₀)
  let S_out := S.filter (fun p ↦ p.1 ≠ i₀)
  have hpart : S.card = S_in.card + S_out.card := by
    simpa [S_in, S_out] using (Finset.card_filter_add_card_filter_not (s := S) (·.1 = i₀)).symm
  have hSin_sub : S_in ⊆ ({i₀} : Finset α) ×ˢ B := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpi : p.1 = i₀ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_singleton.mpr hpi, (Finset.mem_product.mp (hSsub hpS)).2⟩
  have hSin_le3 : S_in.card ≤ 3 := by
    have h := Finset.card_le_card hSin_sub
    simpa [hB] using h
  have hnot3 : S_in.card ≠ 3 := by
    intro hSin3
    have hSin_eq : S_in = ({i₀} : Finset α) ×ˢ B :=
      Finset.eq_of_subset_of_card_le hSin_sub (by simp [hSin3, hB])
    have hSout_empty : S_out = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨a, b⟩ hab
      have habS : (a, b) ∈ S := (Finset.mem_filter.mp hab).1
      have hai : a ≠ i₀ := (Finset.mem_filter.mp hab).2
      have hbB : b ∈ B := (Finset.mem_product.mp (hSsub habS)).2
      have hber_pos : 0 < (B.erase b).card := by rw [Finset.card_erase_of_mem hbB, hB]; omega
      obtain ⟨b', hb'⟩ := Finset.card_pos.mp hber_pos
      have hb'ne : b' ≠ b := (Finset.mem_erase.mp hb').1
      have hb'B : b' ∈ B := Finset.erase_subset _ _ hb'
      have h1S : (i₀, b) ∈ S :=
        (Finset.mem_filter.mp (hSin_eq ▸ Finset.mem_product.mpr ⟨by simp, hbB⟩)).1
      have h2S : (i₀, b') ∈ S :=
        (Finset.mem_filter.mp (hSin_eq ▸ Finset.mem_product.mpr ⟨by simp, hb'B⟩)).1
      obtain ⟨w₁, hw₁, hf₁⟩ := Finset.mem_image.mp h1S
      obtain ⟨w₂, hw₂, hf₂⟩ := Finset.mem_image.mp h2S
      obtain ⟨w₃, hw₃, hf₃⟩ := Finset.mem_image.mp habS
      exact no_l_tromino_of_triple_isolate hiso hw₁ hw₂ hw₃ hf₁ hf₂ hf₃ hb'ne.symm hai
    rw [hSin3, hSout_empty, Finset.card_empty] at hpart
    omega
  have hSin_ge2 : 2 ≤ S_in.card := hrow_ge
  have hSin_eq2 : S_in.card = 2 := by omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < S_in.card)
  rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
  have hi₁ : i₁ = i₀ := (Finset.mem_filter.mp hp₁).2
  have hi₂ : i₂ = i₀ := (Finset.mem_filter.mp hp₂).2
  have hj12 : j₁ ≠ j₂ := fun h ↦ hp12 (by rw [hi₁, hi₂, h])
  have hp₁S : (i₀, j₁) ∈ S := hi₁ ▸ (Finset.mem_filter.mp hp₁).1
  have hp₂S : (i₀, j₂) ∈ S := hi₂ ▸ (Finset.mem_filter.mp hp₂).1
  have hj₁B : j₁ ∈ B := (Finset.mem_product.mp (hSsub hp₁S)).2
  have hj₂B : j₂ ∈ B := (Finset.mem_product.mp (hSsub hp₂S)).2
  have hSout_sub : S_out ⊆ B.erase i₀ ×ˢ (B.erase j₁).erase j₂ := by
    rintro ⟨a, b⟩ hab
    have habS : (a, b) ∈ S := (Finset.mem_filter.mp hab).1
    have hai : a ≠ i₀ := (Finset.mem_filter.mp hab).2
    have haB : a ∈ B := (Finset.mem_product.mp (hSsub habS)).1
    have hbB : b ∈ B := (Finset.mem_product.mp (hSsub habS)).2
    have hbj₁ : b ≠ j₁ := by
      intro h; subst h
      obtain ⟨w₁, hw₁, hf₁⟩ := Finset.mem_image.mp hp₁S
      obtain ⟨w₂, hw₂, hf₂⟩ := Finset.mem_image.mp hp₂S
      obtain ⟨w₃, hw₃, hf₃⟩ := Finset.mem_image.mp habS
      exact no_l_tromino_of_triple_isolate hiso hw₁ hw₂ hw₃ hf₁ hf₂ hf₃ hj12 hai
    have hbj₂ : b ≠ j₂ := by
      intro h; subst h
      obtain ⟨w₁, hw₁, hf₁⟩ := Finset.mem_image.mp hp₂S
      obtain ⟨w₂, hw₂, hf₂⟩ := Finset.mem_image.mp hp₁S
      obtain ⟨w₃, hw₃, hf₃⟩ := Finset.mem_image.mp habS
      exact no_l_tromino_of_triple_isolate hiso hw₁ hw₂ hw₃ hf₁ hf₂ hf₃ hj12.symm hai
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hai, haB⟩,
      Finset.mem_erase.mpr ⟨hbj₂, Finset.mem_erase.mpr ⟨hbj₁, hbB⟩⟩⟩
  have hSout_le2 : S_out.card ≤ 2 := by
    have hle := Finset.card_le_card hSout_sub
    rw [Finset.card_product, Finset.card_erase_of_mem hi₀B,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj12.symm, hj₂B⟩),
      Finset.card_erase_of_mem hj₁B, hB] at hle
    exact hle
  omega

/-- Chessboard upper bound: an isolated rook family on a $3 \times 3$ board has at most `4`
elements. -/
theorem card_le_four_of_isIsolateRookFamily [Fintype W] [Fintype α] (hα : Fintype.card α = 3)
    {f : W → α × α} (hf : IsIsolateRookFamily f) : Fintype.card W ≤ 4 := by
  classical
  simpa using card_le_four_of_triple_isolate (B := (Finset.univ : Finset α))
    (by simpa using hα) (f := f) (Y := Finset.univ)
    (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun w₁ _ w₂ _ w₃ _ h12 h13 h23 ↦ hf.2 w₁ w₂ w₃ h12 h13 h23)

/-- Any $3$-rainbow edge labeling of $K_{2,W}$ using a $3$-element color palette induces an
isolated rook family `colorCode c : W → α × α`. -/
theorem isIsolateRookFamily_colorCode_of_card_three [Fintype α] (hα : Fintype.card α = 3)
    {c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α}
    (hc : (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 c) :
    IsIsolateRookFamily (colorCode c) := by
  classical
  refine ⟨?_, ?_⟩
  · intro w₁ w₂ heq
    by_contra hne
    let S : Finset (Fin 2 ⊕ W) := {.inl 0, .inr w₁, .inr w₂}
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (fun h ↦ hne (Sum.inr.inj h))]
    obtain ⟨T, hT⟩ := hc S hScard
    have hfin : T.verts.Finite := hT.isRainbowTree.finite_verts
    have hle4 : T.verts.ncard ≤ 4 := by
      simpa [hα] using hT.isRainbowTree.ncard_verts_le_fintypeCard_add_one
    have hl0 : (.inl 0 : Fin 2 ⊕ W) ∈ T.verts := hT.subset_verts (by simp [S])
    have hw₁ : (.inr w₁ : Fin 2 ⊕ W) ∈ T.verts := hT.subset_verts (by simp [S])
    have hw₂ : (.inr w₂ : Fin 2 ⊕ W) ∈ T.verts := hT.subset_verts (by simp [S])
    by_cases hl1 : (.inl 1 : Fin 2 ⊕ W) ∈ T.verts
    · have hsub : ({.inl 0, .inl 1, .inr w₁, .inr w₂} : Set (Fin 2 ⊕ W)) ⊆ T.verts := by
        intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have h4_eq : ({.inl 0, .inl 1, .inr w₁, .inr w₂} : Set (Fin 2 ⊕ W)).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
          Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
      have hverts_eq : T.verts = ({.inl 0, .inl 1, .inr w₁, .inr w₂} : Set (Fin 2 ⊕ W)) :=
        (Set.eq_of_subset_of_ncard_le hsub (h4_eq ▸ hle4) hfin).symm
      have hE3 : T.edgeSet.ncard = 3 := by
        have := hT.isRainbowTree.ncard_edgeSet_add_one
        rw [hverts_eq, h4_eq] at this; omega
      let colSet : Set α := {(colorCode c w₁).1, (colorCode c w₁).2}
      have hcol_le2 : colSet.ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by simp)
      let g : T.edgeSet → colSet := fun ⟨e, he⟩ ↦
        ⟨c ⟨e, T.edgeSet_subset he⟩, by
          induction e using Sym2.ind with | _ x y =>
          have hadjT : T.Adj x y := T.mem_edgeSet.mp he
          have hadjG := T.adj_sub hadjT
          have hx : x ∈ T.verts := T.edge_vert hadjT
          have hy : y ∈ T.verts := T.edge_vert hadjT.symm
          rw [hverts_eq] at hx hy
          have hpair : ∀ w : W,
              (.inr w : Fin 2 ⊕ W) ∈ ({.inl 0, .inl 1, .inr w₁, .inr w₂} : Set (Fin 2 ⊕ W)) →
              w = w₁ ∨ w = w₂ := fun w hwV ↦ by
            rcases hwV with h | h | h | h
            · exact False.elim (Sum.inl_ne_inr h.symm)
            · exact False.elim (Sum.inl_ne_inr h.symm)
            · exact Or.inl (Sum.inr.inj h)
            · exact Or.inr (Sum.inr.inj h)
          have hcol_in : ∀ (i : Fin 2) (w : W)
              (h : (completeBipartiteGraph (Fin 2) W).Adj (.inl i) (.inr w)),
              w = w₁ ∨ w = w₂ → c ⟨s(.inl i, .inr w), h⟩ ∈ colSet := by
            intro i w h hw_or
            have hcode : c ⟨s(.inl i, .inr w), h⟩ =
                if i = 0 then (colorCode c w).1 else (colorCode c w).2 := by
              fin_cases i <;> rfl
            rw [hcode]
            rcases hw_or with hw | hw
            · rw [hw]; fin_cases i <;> simp [colSet]
            · rw [hw, ← heq]; fin_cases i <;> simp [colSet]
          rcases x with i | w <;> rcases y with j | w'
          · exact False.elim (by simp at hadjG)
          · exact hcol_in i w' hadjG (hpair w' hy)
          · have hsw : s(Sum.inr w, Sum.inl j) = s(Sum.inl j, Sum.inr w) := Sym2.eq_swap
            have : c ⟨s(.inr w, .inl j), hadjG⟩ = c ⟨s(.inl j, .inr w), hadjG.symm⟩ :=
              congrArg c (Subtype.ext hsw)
            rw [this]
            exact hcol_in j w hadjG.symm (hpair w hx)
          · exact False.elim (by simp at hadjG)⟩
      have hginj : Function.Injective g := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hg ↦
        Subtype.ext (hT.isRainbow he₁ he₂ (congrArg Subtype.val hg))
      have hTfin : Finite T.edgeSet := hT.isRainbow.finite_edgeSet.to_subtype
      have hcfin : Finite colSet := (Set.toFinite colSet).to_subtype
      have hle_nc : T.edgeSet.ncard ≤ colSet.ncard := by
        rw [← Nat.card_coe_set_eq T.edgeSet, ← Nat.card_coe_set_eq colSet]
        exact Nat.card_le_card_of_injective g hginj
      omega
    · have hadj_zero : ∀ w : W, (.inr w : Fin 2 ⊕ W) ∈ T.verts → T.Adj (.inl 0) (.inr w) := by
        intro w hw
        obtain ⟨p⟩ := hT.connected.coe ⟨.inr w, hw⟩ ⟨.inl 0, hl0⟩
        cases p with
        | @cons _ z _ hadj _ =>
          have hadjG := T.adj_sub hadj
          rcases z with ⟨i | w', hz⟩
          · fin_cases i
            · exact hadj.symm
            · exact False.elim (hl1 hz)
          · exact False.elim (by simp at hadjG)
      have heq0 : c ⟨s(.inl 0, .inr w₁), hadj_inl_inr 0 w₁⟩ =
          c ⟨s(.inl 0, .inr w₂), hadj_inl_inr 0 w₂⟩ := congrArg Prod.fst heq
      have hseg := hT.isRainbow.eq_of_adj (hadj_zero w₁ hw₁) (hadj_zero w₂ hw₂) heq0
      rcases Sym2.eq_iff.mp hseg with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne (Sum.inr.inj h)
      · exact False.elim (Sum.inl_ne_inr h)
  · intro w₁ w₂ w₃ h12 h13 h23
    let S : Finset (Fin 2 ⊕ W) := {.inr w₁, .inr w₂, .inr w₃}
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair (fun h ↦ h23 (Sum.inr.inj h))]
    obtain ⟨T, hT⟩ := hc S hScard
    have hex : ∃ i : Fin 2,
        c ⟨s(.inl i, .inr w₁), hadj_inl_inr i w₁⟩ ≠
          c ⟨s(.inl i, .inr w₂), hadj_inl_inr i w₂⟩ ∧
        c ⟨s(.inl i, .inr w₁), hadj_inl_inr i w₁⟩ ≠
          c ⟨s(.inl i, .inr w₃), hadj_inl_inr i w₃⟩ ∧
        c ⟨s(.inl i, .inr w₂), hadj_inl_inr i w₂⟩ ≠
          c ⟨s(.inl i, .inr w₃), hadj_inl_inr i w₃⟩ :=
      (exists_rainbowSteinerTree_three_right_iff_of_card_three hα c h12 h13 h23).mp
        ⟨T, by simpa [S] using hT⟩
    obtain ⟨i, h⟩ := hex
    fin_cases i
    · left; simpa [colorCode_def] using h
    · right; simpa [colorCode_def] using h

/-- Lower bound $\mathrm{rx}_3(K_{2,t}) \ge 4$ for every `t ≥ 5`. -/
theorem four_le_rainbowIndex_completeBipartite_two {t : ℕ} (ht : 5 ≤ t) :
    (4 : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 := by
  change ((3 : ℕ) : ℕ∞) + 1 ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3
  refine SimpleGraph.add_one_le_rainbowIndex_of_not_isRainbowColorable ?_
  rintro ⟨c, hc⟩
  have hle := card_le_four_of_isIsolateRookFamily (Fintype.card_fin 3)
    (isIsolateRookFamily_colorCode_of_card_three (Fintype.card_fin 3) hc)
  rw [Fintype.card_fin] at hle
  omega

/-- Explicit $4$-rook isolated family on a $3 \times 3$ board:
`(0, 1), (1, 0), (0, 2), (2, 0)`. -/
def figOneCodes : Fin 4 → Fin 3 × Fin 3 :=
  ![(0, 1), (1, 0), (0, 2), (2, 0)]

/-- Definitional formula for `figOneCodes`. -/
lemma figOneCodes_def :
    figOneCodes = ![(0, 1), (1, 0), (0, 2), (2, 0)] := rfl

private lemma figOneCodes_offDiag (w : Fin 4) : (figOneCodes w).1 ≠ (figOneCodes w).2 := by
  fin_cases w <;> decide

private lemma figOneCodes_injective : Function.Injective figOneCodes := by
  have hdec : ∀ p : Fin 4 × Fin 4, figOneCodes p.1 = figOneCodes p.2 → p.1 = p.2 := by decide
  intro x y hxy
  exact hdec (x, y) hxy

/-- `figOneCodes` is an isolated rook family on `Fin 3 × Fin 3`. -/
theorem isIsolateRookFamily_figOneCodes : IsIsolateRookFamily figOneCodes := by
  refine ⟨figOneCodes_injective, fun w₁ w₂ w₃ h12 h13 h23 ↦ ?_⟩
  have hdec : ∀ t : Fin 4 × Fin 4 × Fin 4, t.1 ≠ t.2.1 → t.1 ≠ t.2.2 → t.2.1 ≠ t.2.2 →
      ((figOneCodes t.1).1 ≠ (figOneCodes t.2.1).1 ∧
        (figOneCodes t.1).1 ≠ (figOneCodes t.2.2).1 ∧
        (figOneCodes t.2.1).1 ≠ (figOneCodes t.2.2).1) ∨
      ((figOneCodes t.1).2 ≠ (figOneCodes t.2.1).2 ∧
        (figOneCodes t.1).2 ≠ (figOneCodes t.2.2).2 ∧
        (figOneCodes t.2.1).2 ≠ (figOneCodes t.2.2).2) := by
    decide
  exact hdec (w₁, w₂, w₃) h12 h13 h23

/-- Every restriction of `figOneCodes` to `t ≤ 4` vertices defines a $3$-rainbow edge coloring
of $K_{2,t}$ with `3` colors. -/
theorem isRainbowColoring_three_figOneCodes_le {t : ℕ} (ht : t ≤ 4) :
    (completeBipartiteGraph (Fin 2) (Fin t)).IsRainbowColoring 3
      (coloringOfCode (fun i : Fin t ↦ figOneCodes (Fin.castLE ht i))) := by
  refine isRainbowColoring_three_of_codes (fun w ↦ figOneCodes_offDiag (Fin.castLE ht w))
    (figOneCodes_injective.comp (Fin.castLE_injective ht))
    fun v₁ v₂ v₃ h12 h13 h23 ↦ ?_
  have hne12 : Fin.castLE ht v₁ ≠ Fin.castLE ht v₂ := fun h ↦ h12 (Fin.castLE_injective ht h)
  have hne13 : Fin.castLE ht v₁ ≠ Fin.castLE ht v₃ := fun h ↦ h13 (Fin.castLE_injective ht h)
  have hne23 : Fin.castLE ht v₂ ≠ Fin.castLE ht v₃ := fun h ↦ h23 (Fin.castLE_injective ht h)
  rcases isIsolateRookFamily_figOneCodes.2 _ _ _ hne12 hne13 hne23 with
      ⟨h01, h02, h12'⟩ | ⟨h01, h02, h12'⟩
  · exact exists_rainbowSteinerTree_star_three _ 0 (by simp [h01, h02, h12'])
  · exact exists_rainbowSteinerTree_star_three _ 1 (by simp [h01, h02, h12'])

/-- Exact value $\mathrm{rx}_3(K_{2,3}) = 3$. -/
theorem rainbowIndex_completeBipartite_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).rainbowIndex 3 = 3 :=
  rainbowIndex_completeBipartite_three_eq_of_codes (by decide) (by decide)
    (isRainbowColoring_three_figOneCodes_le (t := 3) (by decide))

/-- Exact value $\mathrm{rx}_3(K_{2,4}) = 3$. -/
theorem rainbowIndex_completeBipartite_two_four :
    (completeBipartiteGraph (Fin 2) (Fin 4)).rainbowIndex 3 = 3 :=
  rainbowIndex_completeBipartite_three_eq_of_codes (by decide) (by decide)
    (isRainbowColoring_three_figOneCodes_le (t := 4) (by decide))

/-- Exact evaluation $\mathrm{rx}_3(K_{2,t}) = 3$ for `t = 3, 4` and lower bound
$\mathrm{rx}_3(K_{2,t}) \ge 4$ for `t ≥ 5`. -/
theorem lemma_2_3 (t : ℕ) :
    (t = 3 ∨ t = 4 → (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = 3) ∧
      (5 ≤ t → (4 : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3) :=
  ⟨by rintro (rfl | rfl) <;> [exact rainbowIndex_completeBipartite_two_three;
    exact rainbowIndex_completeBipartite_two_four], four_le_rainbowIndex_completeBipartite_two⟩

private lemma coloringOfCode_comp {W' α' β' : Type*} (f : W' → α' × α') (ι : α' → β') :
    coloringOfCode (fun w ↦ (ι (f w).1, ι (f w).2)) = (coloringOfCode f).compRight ι := by
  rw [← coloringOfCode_colorCode ((coloringOfCode f).compRight ι)]
  rfl

/-- Exact value of $\beta_B$ for a $3$-element color set: if `B.encard = 3`, then `betaB B = 4`. -/
theorem claim_three {B : Set α} (hB : B.encard = 3) : betaB B = 4 := by
  classical
  have hBfin : B.Finite := Set.encard_lt_top_iff.mp (hB.symm ▸ ENat.natCast_lt_top 3)
  let Bf : Finset α := hBfin.toFinset
  have hBf_card : Bf.card = 3 := by
    have hnc : (B.ncard : ℕ∞) = 3 := hBfin.cast_ncard_eq ▸ hB
    have hnc3 : B.ncard = 3 := by exact_mod_cast hnc
    simpa [Bf, Set.ncard_eq_toFinset_card B hBfin] using hnc3
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t ↦ iSup_le fun ⟨f, hlim, hacc⟩ ↦ Nat.cast_le.mpr ?_
    let g : Fin t → Bf × Bf := fun w ↦
      (⟨(f w).1, hBfin.mem_toFinset.mpr (hlim w (Finset.mem_univ w)).1⟩,
       ⟨(f w).2, hBfin.mem_toFinset.mpr (hlim w (Finset.mem_univ w)).2⟩)
    have hcomp : coloringOfCode f = (coloringOfCode g).compRight (Subtype.val : Bf → α) := by
      simpa using coloringOfCode_comp g (Subtype.val : Bf → α)
    have hc_g :
        (completeBipartiteGraph (Fin 2) (Fin t)).IsRainbowColoring 3 (coloringOfCode g) := by
      rw [isAcceptable_univ_iff, hcomp,
        SimpleGraph.isRainbowColoring_compRight_iff_of_injective Subtype.coe_injective] at hacc
      exact hacc
    have hBf_ft : Fintype.card Bf = 3 := by simpa using hBf_card
    have hle := card_le_four_of_isIsolateRookFamily hBf_ft
      (isIsolateRookFamily_colorCode_of_card_three hBf_ft hc_g)
    simpa using hle
  · let e : Fin 3 ≃ Bf := (Fintype.equivFinOfCardEq (by simpa using hBf_card)).symm
    let ι : Fin 3 → α := fun i ↦ (e i).1
    have hι_inj : Function.Injective ι := Subtype.coe_injective.comp e.injective
    let f : Fin 4 → α × α := fun w ↦ (ι (figOneCodes w).1, ι (figOneCodes w).2)
    refine le_betaB_of_exists (t := 4) ⟨f, fun w _ ↦ ?_, ?_⟩
    · exact ⟨hBfin.mem_toFinset.mp (e (figOneCodes w).1).2,
        hBfin.mem_toFinset.mp (e (figOneCodes w).2).2⟩
    · rw [isAcceptable_univ_iff, show coloringOfCode f = (coloringOfCode figOneCodes).compRight ι
          from coloringOfCode_comp figOneCodes ι,
        SimpleGraph.isRainbowColoring_compRight_iff_of_injective hι_inj]
      simpa using isRainbowColoring_three_figOneCodes_le (t := 4) le_rfl

/-- `Finset` version of the $3$-color maximum acceptable count: if `B.card = 3`, then
`maxAcceptableCount B = 4`. -/
theorem claim_three_finset {B : Finset α} (hB : B.card = 3) : maxAcceptableCount B = 4 := by
  have h4 : betaB (B : Set α) = 4 := claim_three (by simp [hB])
  rw [betaB_eq_coe_maxAcceptableCount] at h4
  exact_mod_cast h4

end IsolatedRooksAndLemma23

/-! ### Lemma 2.4 ($5 \le t \le 8$) -/

section Lemma24

variable {W α : Type*}

/-- Ambient $4$-color subpalette bound: in any $3$-rainbow edge labeling of $K_{2,W}$ using at
most `4` colors, every `B`-limited subset `Y : Finset W` with `B.card = 3` has `Y.card ≤ 4`. -/
theorem card_le_four_of_isBLimited_card_four [Fintype α] (hα : Fintype.card α ≤ 4)
    {c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α}
    (hc : (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 c)
    {B : Finset α} (hBcard : B.card = 3) {Y : Finset W}
    (hlim : IsBLimited (B : Set α) (colorCode c) Y) : Y.card ≤ 4 := by
  classical
  refine card_le_four_of_triple_isolate hBcard hlim fun w₁ hw₁ w₂ hw₂ w₃ hw₃ h12 h13 h23 ↦ ?_
  let S : Finset (Fin 2 ⊕ W) := {.inr w₁, .inr w₂, .inr w₃}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_pair (fun h ↦ h23 (Sum.inr.inj h))]
  obtain ⟨T, hT⟩ := hc S hScard
  have hS_nontriv : (S : Set (Fin 2 ⊕ W)).Nontrivial :=
    ⟨.inr w₁, by simp [S], .inr w₂, by simp [S], fun h ↦ h12 (Sum.inr.inj h)⟩
  have hS_ind : (completeBipartiteGraph (Fin 2) W).IsIndepSet (S : Set (Fin 2 ⊕ W)) := by
    simpa [S, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      using isIndepSet_inr_image ({w₁, w₂, w₃} : Set W)
  obtain ⟨u, hadj, _, _, hinj_col⟩ := hT.exists_inj_adj_of_isIndepSet hS_nontriv hS_ind
  let x₁ : (S : Set (Fin 2 ⊕ W)) := ⟨.inr w₁, by simp [S]⟩
  let x₂ : (S : Set (Fin 2 ⊕ W)) := ⟨.inr w₂, by simp [S]⟩
  let x₃ : (S : Set (Fin 2 ⊕ W)) := ⟨.inr w₃, by simp [S]⟩
  have get_inl : ∀ x : (S : Set (Fin 2 ⊕ W)), ∃ r : Fin 2, u x = .inl r := fun x ↦ by
    have hxS : x.1 ∈ S := x.2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
    have hadjG := T.adj_sub (hadj x)
    rcases hxS with h | h | h <;> rw [h] at hadjG <;>
      rcases hux : u x with r | w <;> rw [hux] at hadjG
    · exact ⟨r, rfl⟩
    · exact False.elim (by simp at hadjG)
    · exact ⟨r, rfl⟩
    · exact False.elim (by simp at hadjG)
    · exact ⟨r, rfl⟩
    · exact False.elim (by simp at hadjG)
  obtain ⟨r₁, hr₁⟩ := get_inl x₁
  obtain ⟨r₂, hr₂⟩ := get_inl x₂
  obtain ⟨r₃, hr₃⟩ := get_inl x₃
  have hsame : r₁ = r₂ ∧ r₂ = r₃ := by
    by_contra hnot
    have h_inl_mem : ∀ (k : Fin 2) {x : (S : Set (Fin 2 ⊕ W))} {r : Fin 2},
        u x = .inl r → r = k → (.inl k : Fin 2 ⊕ W) ∈ T.verts := fun k {x r} hu hr ↦ by
      have hTadj := (hadj x).symm
      rw [hu, hr] at hTadj
      exact T.edge_vert hTadj
    have h0_mem : (.inl 0 : Fin 2 ⊕ W) ∈ T.verts := by
      have h0 : r₁ = 0 ∨ r₂ = 0 ∨ r₃ = 0 := by
        fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> simp_all
      rcases h0 with h | h | h
      · exact h_inl_mem 0 hr₁ h
      · exact h_inl_mem 0 hr₂ h
      · exact h_inl_mem 0 hr₃ h
    have h1_mem : (.inl 1 : Fin 2 ⊕ W) ∈ T.verts := by
      have h1 : r₁ = 1 ∨ r₂ = 1 ∨ r₃ = 1 := by
        fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> simp_all
      rcases h1 with h | h | h
      · exact h_inl_mem 1 hr₁ h
      · exact h_inl_mem 1 hr₂ h
      · exact h_inl_mem 1 hr₃ h
    let V5 : Set (Fin 2 ⊕ W) := {.inl 0, .inl 1, .inr w₁, .inr w₂, .inr w₃}
    have hV5_sub : V5 ⊆ T.verts := fun z hz ↦ by
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact h0_mem
      · exact h1_mem
      · exact hT.subset_verts (by simp [S])
      · exact hT.subset_verts (by simp [S])
      · exact hT.subset_verts (by simp [S])
    have hV5_card : V5.ncard = 5 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp [h12, h13]),
        Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
    have hTfin : T.verts.Finite := hT.isRainbowTree.finite_verts
    have hTle5 : T.verts.ncard ≤ 5 :=
      hT.isRainbowTree.ncard_verts_le_fintypeCard_add_one.trans (by omega)
    have hverts_eq : T.verts = V5 :=
      (Set.eq_of_subset_of_ncard_le hV5_sub (hV5_card ▸ hTle5) hTfin).symm
    have hE4 : T.edgeSet.ncard = 4 := by
      have := hT.isRainbowTree.ncard_edgeSet_add_one
      rw [hverts_eq, hV5_card] at this; omega
    let g : T.edgeSet → B := fun ⟨e, he⟩ ↦
      ⟨c ⟨e, T.edgeSet_subset he⟩, by
        induction e using Sym2.ind with | _ a b =>
        have hadjT : T.Adj a b := T.mem_edgeSet.mp he
        have hadjG := T.adj_sub hadjT
        have ha : a ∈ T.verts := T.edge_vert hadjT
        have hb : b ∈ T.verts := T.edge_vert hadjT.symm
        rw [hverts_eq] at ha hb
        have mem_Y : ∀ w : W, (.inr w : Fin 2 ⊕ W) ∈ V5 → w ∈ Y := fun w hwV ↦ by
          rcases hwV with h | h | h | h | h
          · exact False.elim (Sum.inl_ne_inr h.symm)
          · exact False.elim (Sum.inl_ne_inr h.symm)
          · exact (Sum.inr.inj h) ▸ hw₁
          · exact (Sum.inr.inj h) ▸ hw₂
          · exact (Sum.inr.inj h) ▸ hw₃
        rcases a with i | w <;> rcases b with j | w'
        · exact False.elim (by simp at hadjG)
        · have hsw : s(Sum.inl i, Sum.inr w') = s(Sum.inr w', Sum.inl i) := Sym2.eq_swap
          have hmem := mem_Y w' hb
          have : c ⟨s(.inl i, .inr w'), hadjG⟩ = c ⟨s(.inr w', .inl i), hadjG.symm⟩ :=
            congrArg c (Subtype.ext hsw)
          rw [this]
          fin_cases i
          · simpa [Sym2.eq_swap, colorCode_def] using (hlim w' hmem).1
          · simpa [Sym2.eq_swap, colorCode_def] using (hlim w' hmem).2
        · have hmem := mem_Y w ha
          fin_cases j
          · simpa [Sym2.eq_swap, colorCode_def] using (hlim w hmem).1
          · simpa [Sym2.eq_swap, colorCode_def] using (hlim w hmem).2
        · exact False.elim (by simp at hadjG)⟩
    have hginj : Function.Injective g := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hg ↦
      Subtype.ext (hT.isRainbow he₁ he₂ (congrArg Subtype.val hg))
    have hEfin : Finite T.edgeSet := hT.isRainbow.finite_edgeSet.to_subtype
    have hleB : T.edgeSet.ncard ≤ B.card := by
      rw [← Nat.card_coe_set_eq T.edgeSet, ← Fintype.card_coe B, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective g hginj
    omega
  obtain ⟨rfl, rfl⟩ := hsame
  have hne12 : c ⟨s(.inr w₁, .inl r₁), T.adj_sub (hr₁ ▸ hadj x₁)⟩ ≠
      c ⟨s(.inr w₂, .inl r₁), T.adj_sub (hr₂ ▸ hadj x₂)⟩ := by
    intro hc_eq
    have hxeq := hinj_col (a₁ := x₁) (a₂ := x₂) (by simpa [hr₁, hr₂] using hc_eq)
    exact h12 (Sum.inr.inj (congrArg Subtype.val hxeq))
  have hne13 : c ⟨s(.inr w₁, .inl r₁), T.adj_sub (hr₁ ▸ hadj x₁)⟩ ≠
      c ⟨s(.inr w₃, .inl r₁), T.adj_sub (hr₃ ▸ hadj x₃)⟩ := by
    intro hc_eq
    have hxeq := hinj_col (a₁ := x₁) (a₂ := x₃) (by simpa [hr₁, hr₃] using hc_eq)
    exact h13 (Sum.inr.inj (congrArg Subtype.val hxeq))
  have hne23 : c ⟨s(.inr w₂, .inl r₁), T.adj_sub (hr₂ ▸ hadj x₂)⟩ ≠
      c ⟨s(.inr w₃, .inl r₁), T.adj_sub (hr₃ ▸ hadj x₃)⟩ := by
    intro hc_eq
    have hxeq := hinj_col (a₁ := x₂) (a₂ := x₃) (by simpa [hr₂, hr₃] using hc_eq)
    exact h23 (Sum.inr.inj (congrArg Subtype.val hxeq))
  have hswap : ∀ (w : W) (h : (completeBipartiteGraph (Fin 2) W).Adj (.inr w) (.inl r₁)),
      c ⟨s(.inr w, .inl r₁), h⟩ = c ⟨s(.inl r₁, .inr w), hadj_inl_inr r₁ w⟩ :=
    fun w h ↦ congrArg c (Subtype.ext Sym2.eq_swap)
  rw [hswap w₁, hswap w₂] at hne12
  rw [hswap w₁, hswap w₃] at hne13
  rw [hswap w₂, hswap w₃] at hne23
  fin_cases r₁
  · left; exact ⟨hne12, hne13, hne23⟩
  · right; exact ⟨hne12, hne13, hne23⟩

/-- Double-counting bound: any $3$-rainbow edge labeling of $K_{2,W}$ with `4` colors forces
`Fintype.card W ≤ 8`. -/
theorem fintypeCard_le_eight_of_isRainbowColoring_card_four [Fintype W] [Fintype α]
    (hα : Fintype.card α = 4) {c : (completeBipartiteGraph (Fin 2) W).EdgeLabeling α}
    (hc : (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 c) : Fintype.card W ≤ 8 := by
  classical
  let Y : α → Finset W := fun i ↦
    Finset.univ.filter (fun w ↦ (colorCode c w).1 ≠ i ∧ (colorCode c w).2 ≠ i)
  have hY_le : ∀ i : α, (Y i).card ≤ 4 := fun i ↦ by
    refine card_le_four_of_isBLimited_card_four hα.le hc (B := ({i} : Finset α)ᶜ) ?_ ?_
    · rw [Finset.card_compl, Finset.card_singleton, hα]
    · intro w hw
      simpa [Y] using hw
  have hsum_le : ∑ i : α, (Y i).card ≤ 16 := by
    calc ∑ i : α, (Y i).card ≤ ∑ _i : α, 4 := Finset.sum_le_sum fun i _ ↦ hY_le i
      _ = 16 := by simp [hα]
  have hsum_ge : 2 * Fintype.card W ≤ ∑ i : α, (Y i).card := by
    have hterm : ∀ w : W, 2 ≤ ∑ i : α,
        (if (colorCode c w).1 ≠ i ∧ (colorCode c w).2 ≠ i then 1 else 0) := fun w ↦ by
      let P : Finset α := {(colorCode c w).1, (colorCode c w).2}
      have heq : ∑ i : α, (if (colorCode c w).1 ≠ i ∧ (colorCode c w).2 ≠ i then 1 else 0) =
          (Pᶜ : Finset α).card := by
        rw [← Finset.card_filter]
        congr 1
        ext i
        simp [P, ne_comm]
      rw [heq, Finset.card_compl, hα]
      have hPle : P.card ≤ 2 := Finset.card_le_two
      omega
    calc 2 * Fintype.card W = ∑ _w : W, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ w : W, ∑ i : α, (if (colorCode c w).1 ≠ i ∧ (colorCode c w).2 ≠ i then 1 else 0) :=
          Finset.sum_le_sum fun w _ ↦ hterm w
      _ = ∑ i : α, ∑ w : W, (if (colorCode c w).1 ≠ i ∧ (colorCode c w).2 ≠ i then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ i : α, (Y i).card := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm
  omega

/-- Lower bound $\mathrm{rx}_3(K_{2,t}) \ge 5$ for every `t ≥ 9`. -/
theorem five_le_rainbowIndex_completeBipartite_two {t : ℕ} (ht : 9 ≤ t) :
    (5 : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 := by
  change ((4 : ℕ) : ℕ∞) + 1 ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3
  refine SimpleGraph.add_one_le_rainbowIndex_of_not_isRainbowColorable ?_
  rintro ⟨c, hc⟩
  have hle := fintypeCard_le_eight_of_isRainbowColoring_card_four (Fintype.card_fin 4) hc
  rw [Fintype.card_fin] at hle
  omega

/-- Symmetric $8$-rook placement on a $4 \times 4$ board:
`(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)`. -/
def figTwoCodes : Fin 8 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)]

/-- Definitional formula for `figTwoCodes`. -/
lemma figTwoCodes_def :
    figTwoCodes = ![(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)] := rfl

private lemma figTwoCodes_offDiag (w : Fin 8) : (figTwoCodes w).1 ≠ (figTwoCodes w).2 := by
  fin_cases w <;> decide

private lemma figTwoCodes_injective : Function.Injective figTwoCodes := by
  have hdec : ∀ p : Fin 8 × Fin 8, figTwoCodes p.1 = figTwoCodes p.2 → p.1 = p.2 := by decide
  intro x y hxy
  exact hdec (x, y) hxy

private lemma figTwoCodes_triple_isolated {v₁ v₂ v₃ : Fin 8}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (h3 : ({(figTwoCodes v₁).1, (figTwoCodes v₁).2, (figTwoCodes v₂).1,
      (figTwoCodes v₂).2, (figTwoCodes v₃).1, (figTwoCodes v₃).2} : Set (Fin 4)).ncard = 3) :
    ((figTwoCodes v₁).1 ≠ (figTwoCodes v₂).1 ∧
      (figTwoCodes v₁).1 ≠ (figTwoCodes v₃).1 ∧
      (figTwoCodes v₂).1 ≠ (figTwoCodes v₃).1) ∨
    ((figTwoCodes v₁).2 ≠ (figTwoCodes v₂).2 ∧
      (figTwoCodes v₁).2 ≠ (figTwoCodes v₃).2 ∧
      (figTwoCodes v₂).2 ≠ (figTwoCodes v₃).2) := by
  let s : Finset (Fin 4) := {(figTwoCodes v₁).1, (figTwoCodes v₁).2, (figTwoCodes v₂).1,
    (figTwoCodes v₂).2, (figTwoCodes v₃).1, (figTwoCodes v₃).2}
  have hscard : s.card = 3 := by
    rw [← Set.ncard_coe_finset s]
    simpa [s] using h3
  have hnot3 : ∀ w : Fin 8, (figTwoCodes w).1.val + (figTwoCodes w).2.val ≠ 3 := by decide
  have hrow : ∀ p : Fin 8 × Fin 8, p.1 ≠ p.2 → (figTwoCodes p.1).1 = (figTwoCodes p.2).1 →
      (figTwoCodes p.1).2.val + (figTwoCodes p.2).2.val = 3 := by decide
  have hcol : ∀ p : Fin 8 × Fin 8, p.1 ≠ p.2 → (figTwoCodes p.1).2 = (figTwoCodes p.2).2 →
      (figTwoCodes p.1).1.val + (figTwoCodes p.2).1.val = 3 := by decide
  have hl_trom : ∀ {u v w : Fin 8}, u ∈ ({v₁, v₂, v₃} : Finset (Fin 8)) →
      v ∈ ({v₁, v₂, v₃} : Finset (Fin 8)) → w ∈ ({v₁, v₂, v₃} : Finset (Fin 8)) →
      u ≠ v → u ≠ w → (figTwoCodes u).1 = (figTwoCodes v).1 →
      (figTwoCodes u).2 = (figTwoCodes w).2 → False := by
    intro u v w hu hv hw huv huw h1 h2
    have hsum_b : (figTwoCodes u).2.val + (figTwoCodes v).2.val = 3 := hrow (u, v) huv h1
    have hsum_a : (figTwoCodes u).1.val + (figTwoCodes w).1.val = 3 := hcol (u, w) huw h2
    have hne_ab : (figTwoCodes u).1.val ≠ (figTwoCodes u).2.val :=
      Fin.val_ne_of_ne (figTwoCodes_offDiag u)
    have hne3 : (figTwoCodes u).1.val + (figTwoCodes u).2.val ≠ 3 := hnot3 u
    have hu_mem : (figTwoCodes u).1 ∈ s ∧ (figTwoCodes u).2 ∈ s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact ⟨by simp [s], by simp [s]⟩
    have hv_mem : (figTwoCodes v).2 ∈ s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [s]
    have hw_mem : (figTwoCodes w).1 ∈ s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [s]
    have hall : s = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro z
      have hdisj : z = (figTwoCodes u).1 ∨ z = (figTwoCodes u).2 ∨
          z = (figTwoCodes v).2 ∨ z = (figTwoCodes w).1 := by
        have hz : z.val < 4 := z.isLt
        have ha : (figTwoCodes u).1.val < 4 := (figTwoCodes u).1.isLt
        have hb : (figTwoCodes u).2.val < 4 := (figTwoCodes u).2.isLt
        have hc : (figTwoCodes v).2.val < 4 := (figTwoCodes v).2.isLt
        have hd : (figTwoCodes w).1.val < 4 := (figTwoCodes w).1.isLt
        simp only [Fin.ext_iff]
        omega
      rcases hdisj with rfl | rfl | rfl | rfl <;> [exact hu_mem.1; exact hu_mem.2;
        exact hv_mem; exact hw_mem]
    rw [hall, Finset.card_univ, Fintype.card_fin] at hscard
    omega
  by_contra hnot
  push Not at hnot
  have hr : (figTwoCodes v₁).1 = (figTwoCodes v₂).1 ∨
      (figTwoCodes v₁).1 = (figTwoCodes v₃).1 ∨ (figTwoCodes v₂).1 = (figTwoCodes v₃).1 := by
    by_contra h; push Not at h; exact h.2.2 (hnot.1 h.1 h.2.1)
  have hc : (figTwoCodes v₁).2 = (figTwoCodes v₂).2 ∨
      (figTwoCodes v₁).2 = (figTwoCodes v₃).2 ∨ (figTwoCodes v₂).2 = (figTwoCodes v₃).2 := by
    by_contra h; push Not at h; exact h.2.2 (hnot.2 h.1 h.2.1)
  rcases hr with hr12 | hr13 | hr23 <;> rcases hc with hc12 | hc13 | hc23
  · exact h12 (figTwoCodes_injective (Prod.ext hr12 hc12))
  · exact hl_trom (by simp) (by simp) (by simp) h12 h13 hr12 hc13
  · exact hl_trom (by simp) (by simp) (by simp) h12.symm h23 hr12.symm hc23
  · exact hl_trom (by simp) (by simp) (by simp) h13 h12 hr13 hc12
  · exact h13 (figTwoCodes_injective (Prod.ext hr13 hc13))
  · exact hl_trom (by simp) (by simp) (by simp) h13.symm h23.symm hr13.symm hc23.symm
  · exact hl_trom (by simp) (by simp) (by simp) h23 h12.symm hr23 hc12.symm
  · exact hl_trom (by simp) (by simp) (by simp) h23.symm h13.symm hr23.symm hc13.symm
  · exact h23 (figTwoCodes_injective (Prod.ext hr23 hc23))

/-- Every restriction of `figTwoCodes` to `t ≤ 8` vertices defines a $3$-rainbow edge coloring
of $K_{2,t}$ with `4` colors. -/
theorem isRainbowColoring_three_figTwoCodes_le {t : ℕ} (ht : t ≤ 8) :
    (completeBipartiteGraph (Fin 2) (Fin t)).IsRainbowColoring 3
      (coloringOfCode (fun i : Fin t ↦ figTwoCodes (Fin.castLE ht i))) := by
  refine isRainbowColoring_three_of_codes_le_three_colors
    (fun w ↦ figTwoCodes_offDiag (Fin.castLE ht w))
    (figTwoCodes_injective.comp (Fin.castLE_injective ht))
    fun v₁ v₂ v₃ h12 h13 h23 h3 ↦ ?_
  have hne12 : Fin.castLE ht v₁ ≠ Fin.castLE ht v₂ := fun h ↦ h12 (Fin.castLE_injective ht h)
  have hne13 : Fin.castLE ht v₁ ≠ Fin.castLE ht v₃ := fun h ↦ h13 (Fin.castLE_injective ht h)
  have hne23 : Fin.castLE ht v₂ ≠ Fin.castLE ht v₃ := fun h ↦ h23 (Fin.castLE_injective ht h)
  rcases figTwoCodes_triple_isolated hne12 hne13 hne23 h3 with
      ⟨h01, h02, h12'⟩ | ⟨h01, h02, h12'⟩
  · exact exists_rainbowSteinerTree_star_three _ 0 (by simp [h01, h02, h12'])
  · exact exists_rainbowSteinerTree_star_three _ 1 (by simp [h01, h02, h12'])

/-- Upper bound $\mathrm{rx}_3(K_{2,t}) \le 4$ for every `t ≤ 8`. -/
theorem rainbowIndex_completeBipartite_three_le_four_of_le_eight {t : ℕ} (ht : t ≤ 8) :
    (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 ≤ 4 :=
  rainbowIndex_completeBipartite_three_le_of_codes (isRainbowColoring_three_figTwoCodes_le ht)

/-- Exact evaluation $\mathrm{rx}_3(K_{2,t}) = 4$ for `5 ≤ t ≤ 8` and lower bound
$\mathrm{rx}_3(K_{2,t}) \ge 5$ for `t ≥ 9`. -/
theorem lemma_2_4 (t : ℕ) :
    (5 ≤ t ∧ t ≤ 8 → (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = 4) ∧
      (9 ≤ t → (5 : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3) :=
  ⟨fun ⟨ht5, ht8⟩ ↦ le_antisymm (rainbowIndex_completeBipartite_three_le_four_of_le_eight ht8)
    (four_le_rainbowIndex_completeBipartite_two ht5), five_le_rainbowIndex_completeBipartite_two⟩

/-- Exact value of $\beta_B$ for a $4$-element color set: if `B.encard = 4`, then `betaB B = 8`. -/
theorem betaB_eq_eight_of_encard_eq_four {B : Set α} (hB : B.encard = 4) : betaB B = 8 := by
  classical
  have hBfin : B.Finite := Set.encard_lt_top_iff.mp (hB.symm ▸ ENat.natCast_lt_top 4)
  let Bf : Finset α := hBfin.toFinset
  have hBf_card : Bf.card = 4 := by
    have hnc : (B.ncard : ℕ∞) = 4 := hBfin.cast_ncard_eq ▸ hB
    have hnc4 : B.ncard = 4 := by exact_mod_cast hnc
    simpa [Bf, Set.ncard_eq_toFinset_card B hBfin] using hnc4
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t ↦ iSup_le fun ⟨f, hlim, hacc⟩ ↦ Nat.cast_le.mpr ?_
    let g : Fin t → Bf × Bf := fun w ↦
      (⟨(f w).1, hBfin.mem_toFinset.mpr (hlim w (Finset.mem_univ w)).1⟩,
       ⟨(f w).2, hBfin.mem_toFinset.mpr (hlim w (Finset.mem_univ w)).2⟩)
    have hcomp : coloringOfCode f = (coloringOfCode g).compRight (Subtype.val : Bf → α) := by
      simpa using coloringOfCode_comp g (Subtype.val : Bf → α)
    have hc_g :
        (completeBipartiteGraph (Fin 2) (Fin t)).IsRainbowColoring 3 (coloringOfCode g) := by
      rw [isAcceptable_univ_iff, hcomp,
        SimpleGraph.isRainbowColoring_compRight_iff_of_injective Subtype.coe_injective] at hacc
      exact hacc
    have hBf_ft : Fintype.card Bf = 4 := by simpa using hBf_card
    have hle := fintypeCard_le_eight_of_isRainbowColoring_card_four hBf_ft hc_g
    simpa using hle
  · let e : Fin 4 ≃ Bf := (Fintype.equivFinOfCardEq (by simpa using hBf_card)).symm
    let ι : Fin 4 → α := fun i ↦ (e i).1
    have hι_inj : Function.Injective ι := Subtype.coe_injective.comp e.injective
    let f : Fin 8 → α × α := fun w ↦ (ι (figTwoCodes w).1, ι (figTwoCodes w).2)
    refine le_betaB_of_exists (t := 8) ⟨f, fun w _ ↦ ?_, ?_⟩
    · exact ⟨hBfin.mem_toFinset.mp (e (figTwoCodes w).1).2,
        hBfin.mem_toFinset.mp (e (figTwoCodes w).2).2⟩
    · rw [isAcceptable_univ_iff, show coloringOfCode f = (coloringOfCode figTwoCodes).compRight ι
          from coloringOfCode_comp figTwoCodes ι,
        SimpleGraph.isRainbowColoring_compRight_iff_of_injective hι_inj]
      simpa using isRainbowColoring_three_figTwoCodes_le (t := 8) le_rfl

/-- `Finset` version of the $4$-color maximum acceptable count: if `B.card = 4`, then
`maxAcceptableCount B = 8`. -/
theorem maxAcceptableCount_eq_eight_of_card_eq_four {B : Finset α} (hB : B.card = 4) :
    maxAcceptableCount B = 8 := by
  have h8 : betaB (B : Set α) = 8 := betaB_eq_eight_of_encard_eq_four (by simp [hB])
  rw [betaB_eq_coe_maxAcceptableCount] at h8
  exact_mod_cast h8

end Lemma24

/-! ### Lemma 2.5 ($9 \le t \le 20$) -/

section Lemma25

/-- Lower bound $\mathrm{rx}_3(K_{2,t}) \ge 6$ for every `t ≥ 21`. -/
theorem six_le_rainbowIndex_completeBipartite_two {t : ℕ} (ht : 21 ≤ t) :
    (6 : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 :=
  rainbowIndex_three_ge_of_mul_pred_lt (k := 6) (by decide) (by omega)

/-- Explicit $20$-code assignment on a $5 \times 5$ board whose first `10` entries cover every
unordered pair in `Fin 5` and whose remaining `10` entries complete all off-diagonal pairs. -/
def figFourACodes : Fin 20 → Fin 5 × Fin 5 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (2, 0), (3, 1), (4, 2), (0, 3), (1, 4), (4, 0),
    (1, 0), (2, 1), (3, 2), (4, 3), (0, 2), (1, 3), (2, 4), (3, 0), (4, 1), (0, 4)]

/-- Definitional formula for `figFourACodes`. -/
lemma figFourACodes_def :
    figFourACodes =
      ![(0, 1), (1, 2), (2, 3), (3, 4), (2, 0), (3, 1), (4, 2), (0, 3), (1, 4), (4, 0),
        (1, 0), (2, 1), (3, 2), (4, 3), (0, 2), (1, 3), (2, 4), (3, 0), (4, 1), (0, 4)] :=
  rfl

private def figFourAInv : Fin 5 × Fin 5 → Fin 20 := fun p ↦
  ![![0, 0, 14, 7, 19],
    ![10, 0, 1, 15, 8],
    ![4, 11, 0, 2, 16],
    ![17, 5, 12, 0, 3],
    ![9, 18, 6, 13, 0]] p.1 p.2

private lemma figFourACodes_offDiag (w : Fin 20) : (figFourACodes w).1 ≠ (figFourACodes w).2 := by
  have hdec : ∀ i : Fin 20, (figFourACodes i).1 ≠ (figFourACodes i).2 := by decide
  exact hdec w

private lemma figFourACodes_injective : Function.Injective figFourACodes := by
  have hleft : ∀ i : Fin 20, figFourAInv (figFourACodes i) = i := by decide
  intro i j hij
  simpa [hleft i, hleft j] using congrArg figFourAInv hij

/-- For `9 ≤ t ≤ 20`, restricting `figFourACodes` to `Fin t` yields a $3$-rainbow edge coloring
of $K_{2,t}$ with `5` colors. -/
theorem isRainbowColoring_three_figFourACodes {t : ℕ} (ht9 : 9 ≤ t) (ht20 : t ≤ 20) :
    (completeBipartiteGraph (Fin 2) (Fin t)).IsRainbowColoring 3
      (coloringOfCode (fun i : Fin t ↦ figFourACodes (Fin.castLE ht20 i))) := by
  let f : Fin t → Fin 5 × Fin 5 := fun i ↦ figFourACodes (Fin.castLE ht20 i)
  refine isRainbowColoring_three_of_codes_of_exists_helper
    (fun w ↦ figFourACodes_offDiag (Fin.castLE ht20 w))
    (figFourACodes_injective.comp (Fin.castLE_injective ht20))
    fun v₁ v₂ v₃ h12 h13 h23 h3 ↦ ?_
  let s : Finset (Fin 5) := {(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2, (f v₃).1, (f v₃).2}
  have hscard : s.card = 3 := by
    rw [← Set.ncard_coe_finset s]
    simpa [s] using h3
  have hcompl : (sᶜ : Finset (Fin 5)).card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hscard]
  obtain ⟨d₁, d₂, hd12, hd_eq⟩ := Finset.card_eq_two.mp hcompl
  have hdisj_of : ∀ w_h : Fin t,
      ((f w_h).1 = d₁ ∧ (f w_h).2 = d₂) ∨ ((f w_h).1 = d₂ ∧ (f w_h).2 = d₁) →
      (f w_h).1 ≠ (f w_h).2 ∧
        ∀ x ∈ ({(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2,
          (f v₃).1, (f v₃).2} : Set (Fin 5)), x ≠ (f w_h).1 ∧ x ≠ (f w_h).2 := by
    intro w_h hw_eq
    have hd1_not : d₁ ∉ s := by
      have h1 : d₁ ∈ sᶜ := hd_eq ▸ by simp
      simpa using h1
    have hd2_not : d₂ ∉ s := by
      have h2 : d₂ ∈ sᶜ := hd_eq ▸ by simp
      simpa using h2
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rcases hw_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hd12
      · exact h1 ▸ h2 ▸ hd12.symm
    · have hxs : x ∈ s := by simpa [s] using hx
      rcases hw_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ fun heq ↦ hd1_not (heq ▸ hxs), h2 ▸ fun heq ↦ hd2_not (heq ▸ hxs)⟩
      · exact ⟨h1 ▸ fun heq ↦ hd2_not (heq ▸ hxs), h2 ▸ fun heq ↦ hd1_not (heq ▸ hxs)⟩
  rcases Nat.eq_or_lt_of_le ht9 with rfl | ht10
  · by_cases h04 : (d₁ = 4 ∧ d₂ = 0) ∨ (d₁ = 0 ∧ d₂ = 4)
    · right
      have hs_eq : s = ({1, 2, 3} : Finset (Fin 5)) := by
        have hc_eq : sᶜ = ({0, 4} : Finset (Fin 5)) := by
          rw [hd_eq]
          rcases h04 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · ext x; simp [or_comm]
          · rfl
        have : s = ({0, 4} : Finset (Fin 5))ᶜ := by rw [← hc_eq, compl_compl]
        rw [this]
        decide
      have hv_in : ∀ v : Fin 9, v = v₁ ∨ v = v₂ ∨ v = v₃ →
          (f v).1 ∈ ({1, 2, 3} : Finset (Fin 5)) ∧ (f v).2 ∈ ({1, 2, 3} : Finset (Fin 5)) := by
        intro v hv
        rw [← hs_eq]
        rcases hv with rfl | rfl | rfl <;> exact ⟨by simp [s], by simp [s]⟩
      let g9 : Fin 9 → Fin 5 × Fin 5 := fun i ↦ figFourACodes (Fin.castLE (by decide) i)
      have hstar : ∀ p : Fin 9 × Fin 9, p.1 ≠ p.2 →
          (g9 p.1).1 ∈ ({1, 2, 3} : Finset (Fin 5)) →
          (g9 p.1).2 ∈ ({1, 2, 3} : Finset (Fin 5)) →
          (g9 p.2).1 ∈ ({1, 2, 3} : Finset (Fin 5)) →
          (g9 p.2).2 ∈ ({1, 2, 3} : Finset (Fin 5)) →
          (g9 p.1).1 ≠ (g9 p.2).1 := by
        decide
      have h1 : (g9 v₁).1 ∈ ({1, 2, 3} : Finset (Fin 5)) ∧
          (g9 v₁).2 ∈ ({1, 2, 3} : Finset (Fin 5)) := hv_in v₁ (Or.inl rfl)
      have h2 : (g9 v₂).1 ∈ ({1, 2, 3} : Finset (Fin 5)) ∧
          (g9 v₂).2 ∈ ({1, 2, 3} : Finset (Fin 5)) := hv_in v₂ (Or.inr (Or.inl rfl))
      have h3' : (g9 v₃).1 ∈ ({1, 2, 3} : Finset (Fin 5)) ∧
          (g9 v₃).2 ∈ ({1, 2, 3} : Finset (Fin 5)) := hv_in v₃ (Or.inr (Or.inr rfl))
      have hf_eq : f = g9 := rfl
      refine exists_rainbowSteinerTree_star_three (coloringOfCode f) 0 ?_
      simp [hf_eq, hstar (v₁, v₂) h12 h1.1 h1.2 h2.1 h2.2,
        hstar (v₁, v₃) h13 h1.1 h1.2 h3'.1 h3'.2,
        hstar (v₂, v₃) h23 h2.1 h2.2 h3'.1 h3'.2]
    · left
      have hdec : ∀ p : Fin 5 × Fin 5, p.1 ≠ p.2 →
          ¬ ((p.1 = 4 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 4)) →
          ∃ h : Fin 9,
            ((figFourACodes (Fin.castLE (by decide) h)).1 = p.1 ∧
              (figFourACodes (Fin.castLE (by decide) h)).2 = p.2) ∨
            ((figFourACodes (Fin.castLE (by decide) h)).1 = p.2 ∧
              (figFourACodes (Fin.castLE (by decide) h)).2 = p.1) := by
        decide
      obtain ⟨h, hh⟩ := hdec (d₁, d₂) hd12 h04
      exact ⟨h, hdisj_of h hh⟩
  · left
    have hdec : ∀ p : Fin 5 × Fin 5, p.1 ≠ p.2 →
        ∃ h : Fin 10,
          ((figFourACodes (Fin.castLE (by decide) h)).1 = p.1 ∧
            (figFourACodes (Fin.castLE (by decide) h)).2 = p.2) ∨
          ((figFourACodes (Fin.castLE (by decide) h)).1 = p.2 ∧
            (figFourACodes (Fin.castLE (by decide) h)).2 = p.1) := by
      decide
    obtain ⟨h, hh⟩ := hdec (d₁, d₂) hd12
    have h10 : 10 ≤ t := ht10
    exact ⟨Fin.castLE h10 h, hdisj_of (Fin.castLE h10 h) (by simpa [f] using hh)⟩

/-- Upper bound $\mathrm{rx}_3(K_{2,t}) \le 5$ for every `9 ≤ t ≤ 20`. -/
theorem rainbowIndex_completeBipartite_three_le_five_of_le_twenty {t : ℕ}
    (ht9 : 9 ≤ t) (ht20 : t ≤ 20) :
    (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 ≤ 5 :=
  rainbowIndex_completeBipartite_three_le_of_codes (isRainbowColoring_three_figFourACodes ht9 ht20)

/-- Exact evaluation $\mathrm{rx}_3(K_{2,t}) = 5$ for `9 ≤ t ≤ 20` and lower bound
$\mathrm{rx}_3(K_{2,t}) \ge 6$ for `t ≥ 21`. -/
theorem lemma_2_5 (t : ℕ) :
    (9 ≤ t ∧ t ≤ 20 → (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = 5) ∧
      (21 ≤ t → (6 : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3) :=
  ⟨fun ⟨ht9, ht20⟩ ↦ le_antisymm
    (rainbowIndex_completeBipartite_three_le_five_of_le_twenty ht9 ht20)
    (five_le_rainbowIndex_completeBipartite_two ht9), six_le_rainbowIndex_completeBipartite_two⟩

end Lemma25

end Papers.arxiv_1310_2353
