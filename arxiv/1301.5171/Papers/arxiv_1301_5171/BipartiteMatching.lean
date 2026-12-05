module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorin Popescu, Andrei Zarojanu, "Depth of
   some special monomial ideals", arXiv:1301.5171, https://arxiv.org/abs/1301.5171. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.Hall.Finite

/-!
# Combinatorial Hall-Descent Bipartite Matching Lemma

This module proves the pure bipartite matching lemma underlying Section 1 of
Popescu--Zarojanu (*Depth of some special monomial ideals*): given disjoint partitions
$B = B_f \sqcup B_E$ and $C = C_f \sqcup C_E$ where $C_f \neq \emptyset$, every $c \in C_f$ has
exactly two neighbors $u \neq v$ in $B_f$, and all neighbors of $B_f$ lie in $C_f$, if every
$u \in B_f$ admits an injective matching $B \setminus \{u\} \hookrightarrow C$, then some
$c \in C_f$ with $B_f$-neighbors $\{u, v\}$ admits an injective matching
$B \setminus \{u, v\} \hookrightarrow C \setminus \{c\}$.
-/

public section

namespace Papers.arxiv_1301_5171

open Finset

private lemma mem_biUnion_filter_iff {β γ : Type*} [DecidableEq γ]
    (adj : β → γ → Prop) [DecidableRel adj] (T : Finset β) (C : Finset γ) (c : γ) :
    c ∈ T.biUnion (fun b ↦ C.filter (adj b ·)) ↔ c ∈ C ∧ ∃ b ∈ T, adj b c := by
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨fun ⟨b, hbT, hcC, hadj⟩ ↦ ⟨hcC, b, hbT, hadj⟩,
    fun ⟨hcC, b, hbT, hadj⟩ ↦ ⟨b, hbT, hcC, hadj⟩⟩

private lemma exists_tight_hall_set {β γ : Type*} [DecidableEq γ] [Nonempty γ]
    (adj : β → γ → Prop) [DecidableRel adj] (B' : Finset β) (C' : Finset γ)
    (hno : ¬ ∃ M : β → γ, Set.InjOn M ↑B' ∧ ∀ b ∈ B', M b ∈ C' ∧ adj b (M b)) :
    ∃ T ⊆ B', (T.biUnion (fun b ↦ C'.filter (adj b ·))).card < T.card := by
  classical
  let t : ↥B' → Finset γ := fun b ↦ C'.filter (adj b.1 ·)
  have hhall : ¬ ∀ s : Finset ↥B', s.card ≤ (s.biUnion t).card := by
    intro hall
    obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
    refine hno ⟨fun b ↦ if hb : b ∈ B' then f ⟨b, hb⟩ else Classical.arbitrary γ, ?_, ?_⟩
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁ ∈ B' := hb₁
      have h2 : b₂ ∈ B' := hb₂
      simp only [h1, ↓reduceDIte, h2] at heq
      exact congrArg Subtype.val (hfinj heq)
    · intro b hb
      simpa [hb, t] using (Finset.mem_filter.mp (hfmem ⟨b, hb⟩))
  push Not at hhall
  obtain ⟨s, hs⟩ := hhall
  refine ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, fun b hb ↦ ?_, ?_⟩
  · obtain ⟨⟨b', hb'⟩, _, rfl⟩ := Finset.mem_map.mp hb
    exact hb'
  · have hcard : (s.map ⟨Subtype.val, Subtype.val_injective⟩).card = s.card := Finset.card_map _
    have hbi : (s.map ⟨Subtype.val, Subtype.val_injective⟩).biUnion
        (fun b ↦ C'.filter (adj b ·)) = s.biUnion t := by
      ext c; simp [t]
    rw [hcard, hbi]
    exact hs

/-- **Hall-descent bipartite matching theorem**: if $B = B_f \sqcup B_E$ and
$C = C_f \sqcup C_E$ with $C_f \neq \emptyset$ satisfy:
- every $c \in C_f$ has exactly two neighbors $u \neq v$ in $B_f$,
- every neighbor of any $u \in B_f$ in $C$ lies in $C_f$, and
- for every $u \in B_f$ there is an injective matching $B \setminus \{u\} \hookrightarrow C$,
then there exist $c \in C_f$ and distinct neighbors $u, v \in B_f$ of $c$ together with an
injective matching $B \setminus \{u, v\} \hookrightarrow C \setminus \{c\}$. -/
theorem hall_descent_matching {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (adj : β → γ → Prop) :
    ∀ (n : ℕ) (B_f B_E : Finset β) (C_f C_E : Finset γ),
      (B_f ∪ B_E).card = n →
      Disjoint B_f B_E → Disjoint C_f C_E → C_f.Nonempty →
      (∀ c ∈ C_f, ∃ u ∈ B_f, ∃ v ∈ B_f, u ≠ v ∧
        ∀ b ∈ B_f, adj b c ↔ b = u ∨ b = v) →
      (∀ b ∈ B_f, ∀ c ∈ C_E, ¬ adj b c) →
      (∀ u ∈ B_f, ∃ M : β → γ, Set.InjOn M ↑((B_f ∪ B_E).erase u) ∧
        ∀ b ∈ (B_f ∪ B_E).erase u, M b ∈ C_f ∪ C_E ∧ adj b (M b)) →
      ∃ c ∈ C_f, ∃ u ∈ B_f, ∃ v ∈ B_f, u ≠ v ∧ adj u c ∧ adj v c ∧
        ∃ M' : β → γ, Set.InjOn M' ↑(((B_f ∪ B_E).erase u).erase v) ∧
          ∀ b ∈ ((B_f ∪ B_E).erase u).erase v,
            M' b ∈ (C_f ∪ C_E).erase c ∧ adj b (M' b) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B_f B_E C_f C_E hcard hdisjB hdisjC hCf_ne hCf_pair hBf_adj hM
    by_contra hnone
    obtain ⟨c₀, hc₀⟩ := hCf_ne
    let _ : Nonempty γ := ⟨c₀⟩
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀, hc₀_pair⟩ := hCf_pair c₀ hc₀
    have hadj_u₀ : adj u₀ c₀ := (hc₀_pair u₀ hu₀).mpr (Or.inl rfl)
    have hadj_v₀ : adj v₀ c₀ := (hc₀_pair v₀ hv₀).mpr (Or.inr rfl)
    let B : Finset β := B_f ∪ B_E
    let C : Finset γ := C_f ∪ C_E
    let B' : Finset β := (B.erase u₀).erase v₀
    let C' : Finset γ := C.erase c₀
    have hno₀ : ¬ ∃ M' : β → γ, Set.InjOn M' ↑B' ∧
        ∀ b ∈ B', M' b ∈ C' ∧ adj b (M' b) := by
      rintro ⟨M', hMinj, hMmem⟩
      exact hnone ⟨c₀, hc₀, u₀, hu₀, v₀, hv₀, huv₀, hadj_u₀, hadj_v₀, M', hMinj, hMmem⟩
    obtain ⟨T, hTB', hTlt⟩ := exists_tight_hall_set adj B' C' hno₀
    let N : β → Finset γ := fun b ↦ C.filter (adj b ·)
    let Y : Finset γ := T.biUnion N
    have hTsub_u₀ : T ⊆ B.erase u₀ := by
      intro b hbT
      exact Finset.erase_subset v₀ _ (hTB' hbT)
    have hTsub_B : T ⊆ B := fun b hbT ↦ Finset.erase_subset u₀ B (hTsub_u₀ hbT)
    obtain ⟨Mu₀, hMu₀_inj, hMu₀_mem⟩ := hM u₀ hu₀
    have hMu₀_img_sub : T.image Mu₀ ⊆ Y := by
      intro c hc
      obtain ⟨b, hbT, rfl⟩ := Finset.mem_image.mp hc
      have hb_mem := hMu₀_mem b (hTsub_u₀ hbT)
      exact Finset.mem_biUnion.mpr ⟨b, hbT, Finset.mem_filter.mpr hb_mem⟩
    have hT_le_Y : T.card ≤ Y.card := by
      rw [← Finset.card_image_of_injOn (hMu₀_inj.mono (by
        intro b hb; exact hTsub_u₀ hb))]
      exact Finset.card_le_card hMu₀_img_sub
    have hbi_eq : T.biUnion (fun b ↦ C'.filter (adj b ·)) = Y.erase c₀ := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, N, Y, C']
      refine ⟨?_, ?_⟩
      · rintro ⟨b, hbT, ⟨hcne, hcC⟩, hadj⟩
        exact ⟨hcne, b, hbT, hcC, hadj⟩
      · rintro ⟨hcne, b, hbT, hcC, hadj⟩
        exact ⟨b, hbT, ⟨hcne, hcC⟩, hadj⟩
    rw [hbi_eq] at hTlt
    have hc₀Y : c₀ ∈ Y := by
      by_contra hnot
      rw [Finset.erase_eq_of_notMem hnot] at hTlt
      omega
    have hYcard : Y.card = T.card := by
      have her := Finset.card_erase_of_mem hc₀Y
      omega
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos]
      have hpos : 0 < Y.card := Finset.card_pos.mpr ⟨c₀, hc₀Y⟩
      omega
    let B_f1 : Finset β := B_f \ T
    let B_E1 : Finset β := B_E \ T
    let C_f1 : Finset γ := C_f \ Y
    let C_E1 : Finset γ := C_E \ Y
    have hB1_eq : B_f1 ∪ B_E1 = B \ T := by
      ext b; simp [B_f1, B_E1, B, mem_sdiff, mem_union]; tauto
    have hC1_eq : C_f1 ∪ C_E1 = C \ Y := by
      ext c; simp [C_f1, C_E1, C, mem_sdiff, mem_union]; tauto
    have hcard1 : (B_f1 ∪ B_E1).card < n := by
      rw [hB1_eq, ← hcard]
      obtain ⟨t₀, ht₀⟩ := hTne
      have hsub : B \ T ⊂ B := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq ↦ by
          have htB : t₀ ∈ B \ T := by rw [heq]; exact hTsub_B ht₀
          exact (Finset.mem_sdiff.mp htB).2 ht₀⟩
      exact Finset.card_lt_card hsub
    have hdisjB1 : Disjoint B_f1 B_E1 :=
      hdisjB.mono Finset.sdiff_subset Finset.sdiff_subset
    have hdisjC1 : Disjoint C_f1 C_E1 :=
      hdisjC.mono Finset.sdiff_subset Finset.sdiff_subset
    have hu₀_not_T : u₀ ∉ T := fun huT ↦
      Finset.notMem_erase u₀ B (hTsub_u₀ huT)
    have hv₀_not_T : v₀ ∉ T := fun hvT ↦
      Finset.notMem_erase v₀ (B.erase u₀) (hTB' hvT)
    have hu₀1 : u₀ ∈ B_f1 := Finset.mem_sdiff.mpr ⟨hu₀, hu₀_not_T⟩
    have hv₀1 : v₀ ∈ B_f1 := Finset.mem_sdiff.mpr ⟨hv₀, hv₀_not_T⟩
    have hM1 : ∀ z ∈ B_f1, ∃ M : β → γ, Set.InjOn M ↑((B_f1 ∪ B_E1).erase z) ∧
        ∀ b ∈ (B_f1 ∪ B_E1).erase z, M b ∈ C_f1 ∪ C_E1 ∧ adj b (M b) := by
      intro z hz1
      have hzBf : z ∈ B_f := (Finset.mem_sdiff.mp hz1).1
      have hzT : z ∉ T := (Finset.mem_sdiff.mp hz1).2
      obtain ⟨Mz, hMz_inj, hMz_mem⟩ := hM z hzBf
      have hT_sub_z : T ⊆ B.erase z := fun b hbT ↦
        Finset.mem_erase.mpr ⟨fun hbz ↦ hzT (hbz ▸ hbT), hTsub_B hbT⟩
      have hMz_img_sub : T.image Mz ⊆ Y := by
        intro c hc
        obtain ⟨b, hbT, rfl⟩ := Finset.mem_image.mp hc
        exact Finset.mem_biUnion.mpr ⟨b, hbT, Finset.mem_filter.mpr (hMz_mem b (hT_sub_z hbT))⟩
      have hMz_inj_T : Set.InjOn Mz ↑T := hMz_inj.mono fun b hb ↦ hT_sub_z hb
      have hMz_img_eq : T.image Mz = Y := Finset.eq_of_subset_of_card_le hMz_img_sub (by
        rw [Finset.card_image_of_injOn hMz_inj_T, hYcard])
      refine ⟨Mz, hMz_inj.mono ?_, fun b hb ↦ ?_⟩
      · intro b hb
        rw [Finset.mem_coe, hB1_eq, Finset.mem_erase, Finset.mem_sdiff] at hb
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hb.1, hb.2.1⟩)
      · rw [hB1_eq, Finset.mem_erase, Finset.mem_sdiff] at hb
        have hb' : b ∈ B.erase z := Finset.mem_erase.mpr ⟨hb.1, hb.2.1⟩
        have hm := hMz_mem b hb'
        refine ⟨?_, hm.2⟩
        rw [hC1_eq, Finset.mem_sdiff]
        refine ⟨hm.1, fun hcY ↦ ?_⟩
        rw [← hMz_img_eq, Finset.mem_image] at hcY
        obtain ⟨t, htT, hteq⟩ := hcY
        have hbt : t = b := hMz_inj (hT_sub_z htT) hb' hteq
        exact hb.2.2 (hbt ▸ htT)
    have hCf1_ne : C_f1.Nonempty := by
      obtain ⟨Mu₀', _, hMu₀'_mem⟩ := hM1 u₀ hu₀1
      have hv₀_mem : v₀ ∈ (B_f1 ∪ B_E1).erase u₀ := by
        rw [Finset.mem_erase]
        refine ⟨huv₀.symm, Finset.mem_union_left B_E1 hv₀1⟩
      obtain ⟨hc1C, hadj1⟩ := hMu₀'_mem v₀ hv₀_mem
      rw [hC1_eq, Finset.mem_sdiff] at hc1C
      rcases Finset.mem_union.mp hc1C.1 with hc1Cf | hc1CE
      · exact ⟨Mu₀' v₀, Finset.mem_sdiff.mpr ⟨hc1Cf, hc1C.2⟩⟩
      · exact absurd hadj1 (hBf_adj v₀ hv₀ (Mu₀' v₀) hc1CE)
    have hCf1_pair : ∀ c ∈ C_f1, ∃ u ∈ B_f1, ∃ v ∈ B_f1, u ≠ v ∧
        ∀ b ∈ B_f1, adj b c ↔ b = u ∨ b = v := by
      intro c hc1
      have hcCf : c ∈ C_f := (Finset.mem_sdiff.mp hc1).1
      have hcY : c ∉ Y := (Finset.mem_sdiff.mp hc1).2
      obtain ⟨u, hu, v, hv, huv, hpair⟩ := hCf_pair c hcCf
      have hnotT : ∀ b ∈ B_f, adj b c → b ∉ T := fun b _ hadj hbT ↦ hcY <|
        Finset.mem_biUnion.mpr
          ⟨b, hbT, Finset.mem_filter.mpr ⟨Finset.mem_union_left C_E hcCf, hadj⟩⟩
      have hu1 : u ∈ B_f1 :=
        Finset.mem_sdiff.mpr ⟨hu, hnotT u hu ((hpair u hu).mpr (Or.inl rfl))⟩
      have hv1 : v ∈ B_f1 :=
        Finset.mem_sdiff.mpr ⟨hv, hnotT v hv ((hpair v hv).mpr (Or.inr rfl))⟩
      exact ⟨u, hu1, v, hv1, huv, fun b hb1 ↦ hpair b (Finset.mem_sdiff.mp hb1).1⟩
    have hBf1_adj : ∀ b ∈ B_f1, ∀ c ∈ C_E1, ¬ adj b c := fun b hb1 c hc1 ↦
      hBf_adj b (Finset.mem_sdiff.mp hb1).1 c (Finset.mem_sdiff.mp hc1).1
    obtain ⟨c₁, hc₁, u₁, hu₁, v₁, hv₁, huv₁, hadj_u₁, hadj_v₁, M₁, hM₁_inj, hM₁_mem⟩ :=
      ih (B_f1 ∪ B_E1).card hcard1 B_f1 B_E1 C_f1 C_E1 rfl hdisjB1 hdisjC1
        hCf1_ne hCf1_pair hBf1_adj hM1
    have hu₁Bf : u₁ ∈ B_f := (Finset.mem_sdiff.mp hu₁).1
    have hu₁T : u₁ ∉ T := (Finset.mem_sdiff.mp hu₁).2
    have hv₁T : v₁ ∉ T := (Finset.mem_sdiff.mp hv₁).2
    have hc₁C : c₁ ∈ C := Finset.mem_union_left C_E (Finset.mem_sdiff.mp hc₁).1
    have hc₁Y : c₁ ∉ Y := (Finset.mem_sdiff.mp hc₁).2
    obtain ⟨Mu₁, hMu₁_inj, hMu₁_mem⟩ := hM u₁ hu₁Bf
    have hT_sub_u₁ : T ⊆ B.erase u₁ := fun b hbT ↦
      Finset.mem_erase.mpr ⟨fun hbu ↦ hu₁T (hbu ▸ hbT), hTsub_B hbT⟩
    let Mstar : β → γ := fun b ↦ if b ∈ T then Mu₁ b else M₁ b
    refine hnone ⟨c₁, (Finset.mem_sdiff.mp hc₁).1, u₁, hu₁Bf, v₁, (Finset.mem_sdiff.mp hv₁).1,
      huv₁, hadj_u₁, hadj_v₁, Mstar, ?_, ?_⟩
    · intro b₁ hb₁ b₂ hb₂ heq
      have hb₁' : b₁ ∈ (B.erase u₁).erase v₁ := hb₁
      have hb₂' : b₂ ∈ (B.erase u₁).erase v₁ := hb₂
      have hb_not_uv : ∀ b ∈ (B.erase u₁).erase v₁, b ≠ u₁ ∧ b ≠ v₁ ∧ b ∈ B := by
        intro b hb
        rw [Finset.mem_erase, Finset.mem_erase] at hb
        exact ⟨hb.2.1, hb.1, hb.2.2⟩
      by_cases h1T : b₁ ∈ T <;> by_cases h2T : b₂ ∈ T
      · simp only [Mstar, h1T, ↓reduceIte, h2T] at heq
        exact hMu₁_inj (hT_sub_u₁ h1T) (hT_sub_u₁ h2T) heq
      · exfalso
        simp only [Mstar, h1T, ↓reduceIte, h2T] at heq
        obtain ⟨hbu, hbv, hbB⟩ := hb_not_uv b₂ hb₂'
        have hb₂_mem1 : b₂ ∈ ((B_f1 ∪ B_E1).erase u₁).erase v₁ := by
          rw [hB1_eq, Finset.mem_erase, Finset.mem_erase, Finset.mem_sdiff]
          exact ⟨hbv, hbu, hbB, h2T⟩
        have hcY1 : Mu₁ b₁ ∈ Y := Finset.mem_biUnion.mpr
          ⟨b₁, h1T, Finset.mem_filter.mpr (hMu₁_mem b₁ (hT_sub_u₁ h1T))⟩
        have hcY2 : M₁ b₂ ∉ Y := by
          have hm := (hM₁_mem b₂ hb₂_mem1).1
          rw [Finset.mem_erase, hC1_eq, Finset.mem_sdiff] at hm
          exact hm.2.2
        exact hcY2 (heq ▸ hcY1)
      · exfalso
        simp only [Mstar, h1T, ↓reduceIte, h2T] at heq
        obtain ⟨hbu, hbv, hbB⟩ := hb_not_uv b₁ hb₁'
        have hb₁_mem1 : b₁ ∈ ((B_f1 ∪ B_E1).erase u₁).erase v₁ := by
          rw [hB1_eq, Finset.mem_erase, Finset.mem_erase, Finset.mem_sdiff]
          exact ⟨hbv, hbu, hbB, h1T⟩
        have hcY2 : Mu₁ b₂ ∈ Y := Finset.mem_biUnion.mpr
          ⟨b₂, h2T, Finset.mem_filter.mpr (hMu₁_mem b₂ (hT_sub_u₁ h2T))⟩
        have hcY1 : M₁ b₁ ∉ Y := by
          have hm := (hM₁_mem b₁ hb₁_mem1).1
          rw [Finset.mem_erase, hC1_eq, Finset.mem_sdiff] at hm
          exact hm.2.2
        exact hcY1 (heq.symm ▸ hcY2)
      · simp only [Mstar, h1T, ↓reduceIte, h2T] at heq
        obtain ⟨hbu1, hbv1, hbB1⟩ := hb_not_uv b₁ hb₁'
        obtain ⟨hbu2, hbv2, hbB2⟩ := hb_not_uv b₂ hb₂'
        have hb₁_mem1 : b₁ ∈ ((B_f1 ∪ B_E1).erase u₁).erase v₁ := by
          rw [hB1_eq, Finset.mem_erase, Finset.mem_erase, Finset.mem_sdiff]
          exact ⟨hbv1, hbu1, hbB1, h1T⟩
        have hb₂_mem1 : b₂ ∈ ((B_f1 ∪ B_E1).erase u₁).erase v₁ := by
          rw [hB1_eq, Finset.mem_erase, Finset.mem_erase, Finset.mem_sdiff]
          exact ⟨hbv2, hbu2, hbB2, h2T⟩
        exact hM₁_inj hb₁_mem1 hb₂_mem1 heq
    · intro b hb
      by_cases hbT : b ∈ T
      · simp only [Mstar, hbT, ↓reduceIte]
        have hm := hMu₁_mem b (hT_sub_u₁ hbT)
        refine ⟨Finset.mem_erase.mpr ⟨fun heq ↦ hc₁Y ?_, hm.1⟩, hm.2⟩
        exact heq ▸ Finset.mem_biUnion.mpr ⟨b, hbT, Finset.mem_filter.mpr hm⟩
      · simp only [Mstar, hbT, ↓reduceIte]
        rw [Finset.mem_erase, Finset.mem_erase] at hb
        have hb1 : b ∈ ((B_f1 ∪ B_E1).erase u₁).erase v₁ := by
          rw [hB1_eq, Finset.mem_erase, Finset.mem_erase, Finset.mem_sdiff]
          exact ⟨hb.1, hb.2.1, hb.2.2, hbT⟩
        have hm := hM₁_mem b hb1
        rw [Finset.mem_erase, hC1_eq, Finset.mem_sdiff] at hm
        exact ⟨Finset.mem_erase.mpr ⟨hm.1.1, hm.1.2.1⟩, hm.2⟩

end Papers.arxiv_1301_5171
