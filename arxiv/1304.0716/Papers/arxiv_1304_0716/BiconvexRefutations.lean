module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Fixed point theorems for
   nonconvex valued correspondences and applications in game theory", arXiv:1304.0716,
   https://arxiv.org/abs/1304.0716. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1304_0716.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strictness of the Biconvex Hull Inclusion, Counterexamples to Theorems 8 and 12 and Corollary 2,
and Non-Vacuity of Theorem 11

This module formalizes:
- A strictness witness for Lemma 1 (`main.tex:193-196`): the L-shaped three-point set
  $\{(0, 0), (1, 0), (0, 1)\} \subset \mathbb{R}^2$ satisfies
  $\mathrm{biconv}(A) \subsetneq \mathrm{conv}(A)$ (`biconvexHull_ssubset_convexHull_lShape`).
- A disproof of Theorem 8 (`main.tex:506-514`): a compact-convex-valued weakly biconvex
  correspondence on the unit square $\mathrm{biconv}(\{0, 1\}^2) = [0, 1]^2$ admitting no
  continuous selection (`theorem8_counterexample`).
- A disproof of Corollary 2 (`main.tex:638-664`): a pair of correspondences satisfying every
  hypothesis of Corollary 2 with no quasi fixed point (`corollary2_counterexample`).
- A disproof of Theorem 12 (`main.tex:812-842`): a 2-agent generalized quasi-game satisfying all
  hypotheses (1)–(5) of Theorem 12 that admits no equilibrium (`theorem12_counterexample`).
- A non-vacuity witness for the standing hypotheses (1)–(5) of Theorem 11 (`main.tex:742-771`),
  exhibiting a 1-agent generalized quasi-game whose active set closure is a 2-simplex and which
  possesses an explicit equilibrium (`theorem11_hypotheses_nonvacuous`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_1304_0716

open Set Filter Topology

/-! ## Section 1: Strictness Witness for Lemma 1 (`main.tex:193-196`) -/

/-- Strictness witness for Lemma 1 (`main.tex:193-196`): for the L-shaped three-point set
$A = \{(0, 0), (1, 0), (0, 1)\} \subset \mathbb{R}^2$, the inclusion
$\mathrm{biconv}(A) \subsetneq \mathrm{conv}(A)$ is strict. -/
theorem biconvexHull_ssubset_convexHull_lShape :
    biconvexHull ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) ⊂
      convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
  let A : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
  let L : Set (ℝ × ℝ) :=
    ({(0 : ℝ)} ×ˢ Set.Icc (0 : ℝ) 1) ∪ (Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)})
  have hL_slice : ∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ L} := fun x ↦ by
    by_cases hx0 : x = 0
    · have hsec : {y : ℝ | (x, y) ∈ L} = Set.Icc (0 : ℝ) 1 := by
        ext y
        simp only [mem_ofPred_eq, L, hx0, mem_union, mem_prod, mem_singleton_iff, mem_Icc, true_and]
        exact ⟨fun h ↦ h.elim id fun ⟨_, hy⟩ ↦ by rw [hy]; norm_num, Or.inl⟩
      rw [hsec]; exact convex_Icc 0 1
    · by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
      · have hsec : {y : ℝ | (x, y) ∈ L} = {(0 : ℝ)} := by ext y; simp [L, hx0, hxI]
        rw [hsec]; exact convex_singleton 0
      · have hsec : {y : ℝ | (x, y) ∈ L} = ∅ := by ext y; simp [L, hx0, hxI]
        rw [hsec]; exact convex_empty
  have hL_biconv : IsBiconvexSet L := by
    rw [isBiconvexSet_iff]
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [fstSection_def]; exact hL_slice x
    · have heq : sndSection L y = {x : ℝ | (y, x) ∈ L} := by
        ext x
        simp only [mem_sndSection_iff, L, mem_union, mem_prod, mem_singleton_iff, mem_Icc,
          mem_ofPred_eq]
        tauto
      rw [heq]; exact hL_slice y
  have hAL : A ⊆ L := by
    rintro p (rfl | rfl | rfl)
    · exact Or.inl ⟨rfl, by norm_num⟩
    · exact Or.inr ⟨by norm_num, rfl⟩
    · exact Or.inl ⟨rfl, by norm_num⟩
  have hmid_conv : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ convexHull ℝ A := by
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ A := subset_convexHull ℝ A (by simp [A])
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ A := subset_convexHull ℝ A (by simp [A])
    have hcomb := (convex_convexHull ℝ A) h10 h01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hcomb using 1
    ext <;> norm_num
  rw [Set.ssubset_iff_exists]
  refine ⟨biconvexHull_subset_convexHull A, ((1 / 2 : ℝ), (1 / 2 : ℝ)), hmid_conv, fun hmem ↦ ?_⟩
  have hnot : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∉ L := by simp [L]
  exact hnot (biconvexHull_minimal hAL hL_biconv hmem)

/-! ## Section 2: Counterexample to Theorem 8 (`main.tex:506-514`) -/

private lemma mem_convex_affine_Icc {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} (hS : Convex ℝ S) {f : ℝ → V}
    (hf : ∀ a b t : ℝ, f ((1 - t) * a + t * b) = (1 - t) • f a + t • f b)
    {a b x : ℝ} (ha : f a ∈ S) (hb : f b ∈ S) (hx : x ∈ Set.Icc a b) :
    f x ∈ S := by
  by_cases hab : a = b
  · have hxa : x = a := by linarith [hx.1, hx.2]
    rwa [hxa]
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (le_trans hx.1 hx.2) hab)
    let t : ℝ := (x - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one hpos).mpr (by linarith [hx.2])
      linarith
    have hx_eq : (1 - t) * a + t * b = x := by
      dsimp [t]; field_simp [hpos.ne']; ring
    rw [← hx_eq, hf a b t]
    exact hS ha hb ht1 ht0 (by ring)

/-- Disproof of Theorem 8 (`main.tex:506-514`): there exist four vertices
$a_1, a_2, a_3, a_4 \in \mathbb{R}^2$, a nonempty compact convex set
$Y = [0, 1] \subset \mathbb{R}$, and a nonempty compact convex-valued weakly biconvex
correspondence $T : \mathrm{biconv}(\{a_1, a_2, a_3, a_4\}) \to 2^Y$ admitting no continuous
selection on $\mathrm{biconv}(\{a_1, a_2, a_3, a_4\}) = [0, 1]^2$. -/
theorem theorem8_counterexample :
    ∃ (a : Fin 4 → ℝ × ℝ) (Y : Set ℝ) (T : ℝ × ℝ → Set ℝ),
      Y.Nonempty ∧ Convex ℝ Y ∧ IsCompact Y ∧
      biconvexHull (Set.range a) = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
      (∀ p ∈ biconvexHull (Set.range a),
        (T p).Nonempty ∧ IsCompact (T p) ∧ Convex ℝ (T p) ∧ T p ⊆ Y) ∧
      IsWeaklyBiconvexOn (biconvexHull (Set.range a)) Y T ∧
      ¬ ∃ f : ℝ × ℝ → ℝ, ContinuousOn f (biconvexHull (Set.range a)) ∧
          ∀ p ∈ biconvexHull (Set.range a), f p ∈ T p := by
  classical
  let a : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1), (1, 1)]
  let Y : Set ℝ := Set.Icc (0 : ℝ) 1
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let T : ℝ × ℝ → Set ℝ := fun p ↦
    if p = (0, 0) then {(0 : ℝ)} else if 0 < p.1 ∧ 0 < p.2 then {(1 : ℝ)} else Set.Icc 0 1
  have hY_ne : Y.Nonempty := ⟨0, by norm_num [Y]⟩
  have hK_eq : biconvexHull (Set.range a) = K := by
    apply Subset.antisymm
    · refine biconvexHull_minimal ?_
        (Convex.isBiconvexSet ((convex_Icc (0 : ℝ) 1).prod (convex_Icc 0 1)))
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [a, K]
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [mem_biconvexHull_iff]
      intro B hAB hB
      rcases isBiconvexSet_iff.mp hB with ⟨hB1, hB2⟩
      have hx0 : (0 : ℝ) ∈ fstSection B x := mem_fstSection_iff.mpr <| mem_sndSection_iff.mp <|
        mem_convex_affine_Icc (hB2 0) (f := id) (fun _ _ _ ↦ by simp [smul_eq_mul])
          (mem_sndSection_iff.mpr (hAB ⟨0, rfl⟩)) (mem_sndSection_iff.mpr (hAB ⟨1, rfl⟩)) hx
      have hx1 : (1 : ℝ) ∈ fstSection B x := mem_fstSection_iff.mpr <| mem_sndSection_iff.mp <|
        mem_convex_affine_Icc (hB2 1) (f := id) (fun _ _ _ ↦ by simp [smul_eq_mul])
          (mem_sndSection_iff.mpr (hAB ⟨2, rfl⟩)) (mem_sndSection_iff.mpr (hAB ⟨3, rfl⟩)) hx
      exact mem_fstSection_iff.mp <| mem_convex_affine_Icc (hB1 x) (f := id)
        (fun _ _ _ ↦ by simp [smul_eq_mul]) hx0 hx1 hy
  have hT_vals : ∀ p ∈ K, (T p).Nonempty ∧ IsCompact (T p) ∧ Convex ℝ (T p) ∧ T p ⊆ Y := by
    intro p _; dsimp [T]; split_ifs
    · exact ⟨⟨0, rfl⟩, isCompact_singleton, convex_singleton 0, by simp [Y]⟩
    · exact ⟨⟨1, rfl⟩, isCompact_singleton, convex_singleton 1, by simp [Y]⟩
    · exact ⟨hY_ne, isCompact_Icc, convex_Icc 0 1, Subset.rfl⟩
  have hT_wb : IsWeaklyBiconvexOn K Y T := by
    rw [isWeaklyBiconvexOn_iff]
    intro m p hp
    let z : Fin (m + 1) → ℝ := fun i ↦ if p i = (0, 0) then 0 else 1
    refine ⟨z, fun i ↦ ?_, fun w q hcomb _ ↦ ?_⟩
    · dsimp [z, T]; split_ifs
      · exact ⟨rfl, by simp [Y]⟩
      · exact ⟨rfl, by simp [Y]⟩
      · exact ⟨by norm_num, by simp [Y]⟩
    · rw [isBiconvexCombination_iff] at hcomb
      rcases hcomb with ⟨⟨hw0, hw1⟩, hq_eq, hslice⟩
      have hsum_Icc : ∑ i, w i • z i ∈ Set.Icc (0 : ℝ) 1 :=
        (convex_Icc (0 : ℝ) 1).sum_mem (fun i _ ↦ hw0 i) hw1 fun i _ ↦ by
          dsimp [z]; split_ifs <;> norm_num
      have hfinish : (q = (0, 0) → ∑ i, w i • z i = 0) →
          (0 < q.1 ∧ 0 < q.2 → ∑ i, w i • z i = 1) → ∑ i, w i • z i ∈ T q := by
        intro h00 hpos; dsimp [T]; split_ifs with h1 h2
        · exact h00 h1
        · exact hpos h2
        · exact hsum_Icc
      rcases hslice with hfst | hsnd
      · refine hfinish (fun hq0 ↦ ?_) (fun hqpos ↦ ?_)
        · have hsum_snd : ∑ i, w i * (p i).2 = 0 := by
            have h := congrArg Prod.snd hq_eq
            simp only [hq0, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h
            exact h.symm
          have htz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            mul_nonneg (hw0 i) (hp i).2.1).mp hsum_snd
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hwi : w i = 0
          · simp [hwi]
          · have hp2 : (p i).2 = 0 := (mul_eq_zero.mp (htz i (Finset.mem_univ i))).resolve_left hwi
            have hp0 : p i = (0, 0) := Prod.ext ((hfst i).trans (congrArg Prod.fst hq0)) hp2
            simp [z, hp0]
        · have hz1 : ∀ i, z i = 1 := fun i ↦ by
            have hne : p i ≠ (0, 0) := fun hpi ↦ by
              have := congrArg Prod.fst hpi; linarith [hfst i, hqpos.1]
            simp [z, hne]
          simp [hz1, hw1]
      · refine hfinish (fun hq0 ↦ ?_) (fun hqpos ↦ ?_)
        · have hsum_fst : ∑ i, w i * (p i).1 = 0 := by
            have h := congrArg Prod.fst hq_eq
            simp only [hq0, Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at h
            exact h.symm
          have htz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            mul_nonneg (hw0 i) (hp i).1.1).mp hsum_fst
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hwi : w i = 0
          · simp [hwi]
          · have hp1 : (p i).1 = 0 := (mul_eq_zero.mp (htz i (Finset.mem_univ i))).resolve_left hwi
            have hp0 : p i = (0, 0) := Prod.ext hp1 ((hsnd i).trans (congrArg Prod.snd hq0))
            simp [z, hp0]
        · have hz1 : ∀ i, z i = 1 := fun i ↦ by
            have hne : p i ≠ (0, 0) := fun hpi ↦ by
              have := congrArg Prod.snd hpi; linarith [hsnd i, hqpos.2]
            simp [z, hne]
          simp [hz1, hw1]
  have hno_sel : ¬ ∃ f : ℝ × ℝ → ℝ, ContinuousOn f K ∧ ∀ p ∈ K, f p ∈ T p := by
    rintro ⟨f, hf_cont, hf_mem⟩
    let u : ℕ → ℝ × ℝ := fun n ↦ (1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1))
    have hu_mem : ∀ n, u n ∈ K := fun n ↦ by
      have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact ⟨⟨by positivity, hle⟩, ⟨by positivity, hle⟩⟩
    have hu_lim : Tendsto u atTop (𝓝[K] ((0 : ℝ), (0 : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (Eventually.of_forall hu_mem)
    have h00K : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨by norm_num, by norm_num⟩
    have hf_lim : Tendsto (f ∘ u) atTop (𝓝 (f (0, 0))) :=
      (hf_cont (0, 0) h00K).tendsto.comp hu_lim
    have hfu_eq : f ∘ u = fun _ ↦ (1 : ℝ) := by
      funext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hne : u n ≠ (0, 0) := fun h ↦ by have := congrArg Prod.fst h; dsimp [u] at this; linarith
      have hmem := hf_mem (u n) (hu_mem n)
      dsimp [T] at hmem
      split_ifs at hmem with h1 h2
      · exact False.elim (hne h1)
      · exact hmem
      · exact False.elim (h2 ⟨hpos, hpos⟩)
    rw [hfu_eq] at hf_lim
    have hf1 : f (0, 0) = 1 := tendsto_nhds_unique hf_lim tendsto_const_nhds
    have hf0 : f (0, 0) = 0 := by simpa [T] using hf_mem (0, 0) h00K
    linarith
  exact ⟨a, Y, T, hY_ne, convex_Icc 0 1, isCompact_Icc, hK_eq,
    by rwa [hK_eq], by rwa [hK_eq], by rwa [hK_eq]⟩

/-- Universal-negation form of the disproof of Theorem 8 (`main.tex:506-514`): the selection
claim for weakly biconvex correspondences on finitely generated biconvex hulls is false even on
$E_1 = E_2 = F = \mathbb{R}$ with compact convex target $Y$ and compact convex values. -/
theorem not_theorem8 :
    ¬ ∀ (n : ℕ) (a : Fin (n + 1) → ℝ × ℝ) (Y : Set ℝ) (T : ℝ × ℝ → Set ℝ),
      Y.Nonempty → Convex ℝ Y → IsCompact Y →
      (∀ p ∈ biconvexHull (Set.range a),
        (T p).Nonempty ∧ IsCompact (T p) ∧ Convex ℝ (T p) ∧ T p ⊆ Y) →
      IsWeaklyBiconvexOn (biconvexHull (Set.range a)) Y T →
      ∃ f : ℝ × ℝ → ℝ, ContinuousOn f (biconvexHull (Set.range a)) ∧
        ∀ p ∈ biconvexHull (Set.range a), f p ∈ T p := by
  intro h
  rcases theorem8_counterexample with ⟨a, Y, T, hY_ne, hY_conv, hY_cpt, _, hT_vals, hT_wb, hno⟩
  exact hno (h 3 a Y T hY_ne hY_conv hY_cpt hT_vals hT_wb)

/-! ## Section 3: Counterexample to Corollary 2 (`main.tex:638-664`) -/

/-- Disproof of Corollary 2 (`main.tex:638-664`): on $X_0 = Y_0 = [0, 1] \subset \mathbb{R}$,
there exist four vertices $a_1, a_2, a_3, a_4 \in Z = X \times Y$ with
$\mathrm{int}_Z(\mathrm{biconv}(\{a_1, a_2, a_3, a_4\})) = Z$, a weakly biconvex correspondence
$S_0 : Z \to 2^{X_0}$ with active set $W_0 = Z$, and an upper semicontinuous nonempty closed
convex-valued correspondence $T_0 : Z \to 2^{Y_0}$ admitting no point $(x^*, y^*) \in Z$ with
$x^*_0 \in S_0(x^*, y^*)$ and $y^*_0 \in T_0(x^*, y^*)$. -/
theorem corollary2_counterexample :
    ∃ (X Y : Fin 1 → Set ℝ)
      (a : Fin 4 → (Fin 1 → ℝ) × (Fin 1 → ℝ))
      (S T : Fin 1 → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → Set ℝ),
      let Z : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := (univ.pi X) ×ˢ (univ.pi Y)
      (∀ i, (X i).Nonempty ∧ IsCompact (X i) ∧ Convex ℝ (X i)) ∧
      (∀ j, (Y j).Nonempty ∧ IsCompact (Y j) ∧ Convex ℝ (Y j)) ∧
      (∀ k, a k ∈ Z) ∧
      (∀ i, ∀ z ∈ Z, S i z ⊆ X i) ∧
      (∀ i, {z ∈ Z | (S i z).Nonempty} =
        Subtype.val '' interior ((Subtype.val : Z → _) ⁻¹' biconvexHull (Set.range a))) ∧
      (∀ i, IsBiconvexSet {z ∈ Z | (S i z).Nonempty} ∧
        IsWeaklyBiconvexOn {z ∈ Z | (S i z).Nonempty} (X i) (S i)) ∧
      (∀ j, (∀ z ∈ Z,
        (T j z).Nonempty ∧ IsClosed (T j z) ∧ Convex ℝ (T j z) ∧ T j z ⊆ Y j) ∧
        IsUpperSemicontinuousOn Z (T j)) ∧
      ¬ ∃ zStar ∈ Z,
        (∀ i, S i zStar = ∅ ∨ zStar.1 i ∈ S i zStar) ∧
        ∀ j, zStar.2 j ∈ T j zStar := by
  classical
  let X : Fin 1 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
  let Y : Fin 1 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
  let Z : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := (univ.pi X) ×ˢ (univ.pi Y)
  let c0 : Fin 1 → ℝ := fun _ ↦ 0
  let c1 : Fin 1 → ℝ := fun _ ↦ 1
  let a : Fin 4 → (Fin 1 → ℝ) × (Fin 1 → ℝ) := ![(c0, c0), (c1, c0), (c0, c1), (c1, c1)]
  let S : Fin 1 → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → Set ℝ := fun _ p ↦
    if p.1 0 ≤ 1 / 2 ∧ p.2 0 ≤ 1 / 2 then {(1 : ℝ)}
    else if 1 / 2 < p.1 0 ∧ 1 / 2 < p.2 0 then {(0 : ℝ)}
    else Set.Icc 0 1
  let T : Fin 1 → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → Set ℝ := fun _ p ↦ {p.1 0}
  have hZ_conv : Convex ℝ Z :=
    (convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1).prod (convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1)
  have ha_mem : ∀ k, a k ∈ Z := fun k ↦ by
    fin_cases k
    · exact ⟨fun _ _ ↦ by simp [a, X, c0], fun _ _ ↦ by simp [a, Y, c0]⟩
    · exact ⟨fun _ _ ↦ by simp [a, X, c1], fun _ _ ↦ by simp [a, Y, c0]⟩
    · exact ⟨fun _ _ ↦ by simp [a, X, c0], fun _ _ ↦ by simp [a, Y, c1]⟩
    · exact ⟨fun _ _ ↦ by simp [a, X, c1], fun _ _ ↦ by simp [a, Y, c1]⟩
  have hbiconv_eq : biconvexHull (Set.range a) = Z := by
    apply Subset.antisymm
    · refine biconvexHull_minimal ?_ (Convex.isBiconvexSet hZ_conv)
      rintro _ ⟨k, rfl⟩; exact ha_mem k
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [mem_biconvexHull_iff]
      intro B hAB hB
      rcases isBiconvexSet_iff.mp hB with ⟨hB1, hB2⟩
      have haff : ∀ r s t : ℝ, (fun (_ : Fin 1) ↦ (1 - t) * r + t * s) =
          (1 - t) • (fun _ ↦ r) + t • (fun _ ↦ s) := fun r s t ↦ by
        funext i; simp [smul_eq_mul]
      have hx_eq : x = fun _ ↦ x 0 := by funext i; rw [Fin.eq_zero i]
      have hy_eq : y = fun _ ↦ y 0 := by funext i; rw [Fin.eq_zero i]
      have hx0 : c0 ∈ fstSection B x := by
        have h := mem_convex_affine_Icc (hB2 c0) (f := fun r _ ↦ r) haff
          (mem_sndSection_iff.mpr (hAB ⟨0, rfl⟩)) (mem_sndSection_iff.mpr (hAB ⟨1, rfl⟩))
          (hx 0 (mem_univ 0))
        rw [← hx_eq] at h; exact mem_fstSection_iff.mpr (mem_sndSection_iff.mp h)
      have hx1 : c1 ∈ fstSection B x := by
        have h := mem_convex_affine_Icc (hB2 c1) (f := fun r _ ↦ r) haff
          (mem_sndSection_iff.mpr (hAB ⟨2, rfl⟩)) (mem_sndSection_iff.mpr (hAB ⟨3, rfl⟩))
          (hx 0 (mem_univ 0))
        rw [← hx_eq] at h; exact mem_fstSection_iff.mpr (mem_sndSection_iff.mp h)
      have hxy := mem_convex_affine_Icc (hB1 x) (f := fun r _ ↦ r) haff hx0 hx1 (hy 0 (mem_univ 0))
      rw [← hy_eq] at hxy; exact mem_fstSection_iff.mp hxy
  have hW_eq : ∀ i, {z ∈ Z | (S i z).Nonempty} = Z := fun i ↦ by
    ext z
    simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    intro _; dsimp [S]; split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨0, by norm_num⟩
  have hint_eq :
      Subtype.val '' interior ((Subtype.val : Z → _) ⁻¹' biconvexHull (Set.range a)) = Z := by
    rw [hbiconv_eq]
    have hpre : (Subtype.val : Z → _) ⁻¹' Z = Set.univ := by ext ⟨z, hz⟩; simp
    rw [hpre, interior_univ, image_univ, Subtype.range_coe]
  have hS_val : ∀ i p (v : ℝ),
      ((v = 1 ∧ (p.1 0 ≤ 1 / 2 ∨ p.2 0 ≤ 1 / 2)) ∨
        (v = 0 ∧ (1 / 2 < p.1 0 ∨ 1 / 2 < p.2 0))) → v ∈ S i p ∧ v ∈ X i := by
    rintro i p v (⟨rfl, hle⟩ | ⟨rfl, hgt⟩)
    · dsimp [S, X]; split_ifs with h1 h2
      · exact ⟨rfl, by norm_num⟩
      · rcases hle with h | h <;> linarith [h2.1, h2.2]
      · exact ⟨by norm_num, by norm_num⟩
    · dsimp [S, X]; split_ifs with h1 h2
      · rcases hgt with h | h <;> linarith [h1.1, h1.2]
      · exact ⟨rfl, by norm_num⟩
      · exact ⟨by norm_num, by norm_num⟩
  have hS_wb : ∀ i, IsWeaklyBiconvexOn Z (X i) (S i) := by
    intro i; rw [isWeaklyBiconvexOn_iff]; intro m p _
    by_cases h1 : ∀ k, (p k).1 = (p 0).1
    · let v : ℝ := if (p 0).1 0 ≤ 1 / 2 then 1 else 0
      have hv_ok : ∀ q : (Fin 1 → ℝ) × (Fin 1 → ℝ), q.1 = (p 0).1 → v ∈ S i q ∧ v ∈ X i := by
        intro q hq; dsimp [v]; split_ifs with hle
        · exact hS_val i q 1 (Or.inl ⟨rfl, Or.inl (by rw [hq]; exact hle)⟩)
        · exact hS_val i q 0 (Or.inr ⟨rfl, Or.inl (by rw [hq]; exact lt_of_not_ge hle)⟩)
      refine ⟨fun _ ↦ v, fun k ↦ hv_ok (p k) (h1 k), fun w q hcomb _ ↦ ?_⟩
      rw [isBiconvexCombination_iff] at hcomb
      rcases hcomb with ⟨⟨_, hw1⟩, hq_eq, _⟩
      have hq1 : q.1 = (p 0).1 := by
        have h := congrArg Prod.fst hq_eq
        simpa [Prod.fst_sum, Prod.smul_fst, h1, ← Finset.sum_smul, hw1] using h
      rw [← Finset.sum_smul, hw1, one_smul]
      exact (hv_ok q hq1).1
    · by_cases h2 : ∀ k, (p k).2 = (p 0).2
      · let v : ℝ := if (p 0).2 0 ≤ 1 / 2 then 1 else 0
        have hv_ok : ∀ q : (Fin 1 → ℝ) × (Fin 1 → ℝ), q.2 = (p 0).2 → v ∈ S i q ∧ v ∈ X i := by
          intro q hq; dsimp [v]; split_ifs with hle
          · exact hS_val i q 1 (Or.inl ⟨rfl, Or.inr (by rw [hq]; exact hle)⟩)
          · exact hS_val i q 0 (Or.inr ⟨rfl, Or.inr (by rw [hq]; exact lt_of_not_ge hle)⟩)
        refine ⟨fun _ ↦ v, fun k ↦ hv_ok (p k) (h2 k), fun w q hcomb _ ↦ ?_⟩
        rw [isBiconvexCombination_iff] at hcomb
        rcases hcomb with ⟨⟨_, hw1⟩, hq_eq, _⟩
        have hq2 : q.2 = (p 0).2 := by
          have h := congrArg Prod.snd hq_eq
          simpa [Prod.snd_sum, Prod.smul_snd, h2, ← Finset.sum_smul, hw1] using h
        rw [← Finset.sum_smul, hw1, one_smul]
        exact (hv_ok q hq2).1
      · refine ⟨fun k ↦ if (p k).1 0 ≤ 1 / 2 ∧ (p k).2 0 ≤ 1 / 2 then 1 else 0,
          fun k ↦ ?_, fun w q hcomb _ ↦ ?_⟩
        · dsimp [S, X]; split_ifs
          · exact ⟨rfl, by norm_num⟩
          · exact ⟨rfl, by norm_num⟩
          · exact ⟨by norm_num, by norm_num⟩
        · rw [isBiconvexCombination_iff] at hcomb
          exfalso; rcases hcomb.2.2 with hfst | hsnd
          · exact h1 fun k ↦ (hfst k).trans (hfst 0).symm
          · exact h2 fun k ↦ (hsnd k).trans (hsnd 0).symm
  refine ⟨X, Y, a, S, T,
    fun i ↦ ⟨⟨0, by norm_num [X]⟩, isCompact_Icc, convex_Icc 0 1⟩,
    fun j ↦ ⟨⟨0, by norm_num [Y]⟩, isCompact_Icc, convex_Icc 0 1⟩,
    ha_mem,
    fun i z _ ↦ by dsimp [S, X]; split_ifs <;> simp,
    fun i ↦ by rw [hW_eq i, hint_eq],
    fun i ↦ by rw [hW_eq i]; exact ⟨Convex.isBiconvexSet hZ_conv, hS_wb i⟩,
    fun j ↦ ⟨fun z hz ↦ ⟨⟨z.1 0, rfl⟩, isClosed_singleton, convex_singleton _,
      fun _ h ↦ h ▸ hz.1 0 (mem_univ 0)⟩, ?_⟩,
    ?_⟩
  · rw [isUpperSemicontinuousOn_iff]
    intro z _ V hVo hTV
    refine ⟨(fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) ⁻¹' V,
      hVo.preimage ((continuous_apply 0).comp continuous_fst), hTV rfl, fun w _ hwV ↦ by
        simpa [T] using hwV⟩
  · rintro ⟨⟨x, y⟩, _, hS_fix, hT_fix⟩
    have hyx : y 0 = x 0 := hT_fix 0
    rcases hS_fix 0 with hEmpty | hxS
    · have hne : (S 0 (x, y)).Nonempty := by
        dsimp [S]; split_ifs
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨0, by norm_num⟩
      rw [hEmpty] at hne; exact hne.ne_empty rfl
    · dsimp [S] at hxS; split_ifs at hxS with h1 h2
      · have : x 0 = 1 := hxS; linarith [h1.1]
      · have : x 0 = 0 := hxS; linarith [h2.1]
      · by_cases hle : x 0 ≤ 1 / 2
        · exact h1 ⟨hle, by linarith⟩
        · exact h2 ⟨by linarith, by linarith⟩

/-- Universal-negation form of the disproof of Corollary 2 (`main.tex:638-664`): the weakly
biconvex quasi fixed-point claim is false even for $I = J = \mathrm{Fin}\,1$ on $\mathbb{R}$. -/
theorem not_corollary2 :
    ¬ ∀ (X Y : Fin 1 → Set ℝ)
      (n : ℕ) (a : Fin (n + 1) → (Fin 1 → ℝ) × (Fin 1 → ℝ))
      (S T : Fin 1 → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → Set ℝ),
      let Z : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := (univ.pi X) ×ˢ (univ.pi Y)
      (∀ i, (X i).Nonempty ∧ IsCompact (X i) ∧ Convex ℝ (X i)) →
      (∀ j, (Y j).Nonempty ∧ IsCompact (Y j) ∧ Convex ℝ (Y j)) →
      (∀ k, a k ∈ Z) →
      (∀ i, ∀ z ∈ Z, S i z ⊆ X i) →
      (∀ i, {z ∈ Z | (S i z).Nonempty} =
        Subtype.val '' interior ((Subtype.val : Z → _) ⁻¹' biconvexHull (Set.range a))) →
      (∀ i, IsBiconvexSet {z ∈ Z | (S i z).Nonempty} ∧
        IsWeaklyBiconvexOn {z ∈ Z | (S i z).Nonempty} (X i) (S i)) →
      (∀ j, (∀ z ∈ Z,
        (T j z).Nonempty ∧ IsClosed (T j z) ∧ Convex ℝ (T j z) ∧ T j z ⊆ Y j) ∧
        IsUpperSemicontinuousOn Z (T j)) →
      ∃ zStar ∈ Z,
        (∀ i, S i zStar = ∅ ∨ zStar.1 i ∈ S i zStar) ∧
        ∀ j, zStar.2 j ∈ T j zStar := by
  intro h
  rcases corollary2_counterexample with
    ⟨X, Y, a, S, T, hX, hY, ha, hSsub, hW, hSwb, hT, hno⟩
  exact hno (h X Y 3 a S T hX hY ha hSsub hW hSwb hT)

/-! ## Section 4: Counterexample to Theorem 12 (`main.tex:812-842`) -/

private abbrev QGState := (Fin 2 → ℝ × ℝ) × (Fin 2 → ℝ × ℝ)

private def mkQGState (x01 x02 x11 y01 y02 y11 : ℝ) : QGState :=
  (![(x01, x02), (x11, 0)], ![(y01, y02), (y11, 0)])

private noncomputable def qgK1 : Set (ℝ × ℝ) :=
  (Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (-1 : ℝ) 0) ∪
  (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ∪
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

private noncomputable def qgU1Amb : Set (ℝ × ℝ) :=
  (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) ∪
  (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∪
  (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))

private noncomputable def qgC (s : ℝ) : ℝ × ℝ := if s ≤ 0 then (1, 0) else (-1, 0)

private noncomputable def qgD (p : ℝ × ℝ) : ℝ × ℝ := if p.2 ≤ 0 then (0, 1) else (0, -1)

private def qgX0 : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

private def qgX1 : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ {(0 : ℝ)}

private noncomputable def qgGame : GeneralizedQuasiGame (Fin 2) (fun _ ↦ ℝ × ℝ) where
  X := fun i ↦ if i = 0 then qgX0 else qgX1
  A := fun i z ↦ if i = 0 then qgX0 else {((z.1 0).1, (0 : ℝ))}
  B := fun i z ↦ if i = 0 then qgX0 else {((z.1 0).1, (0 : ℝ))}
  P := fun i z ↦
    if i = 0 then
      @ite _ (((z.1 0).1, (z.2 1).1) ∈ qgU1Amb) (Classical.propDecidable _)
        {qgC (z.2 1).1, qgD (z.1 0)} ∅
    else ∅

private lemma qgK1_swap {u s : ℝ} (h : (u, s) ∈ qgK1) : (s, u) ∈ qgK1 := by
  rcases h with (⟨hu, hs⟩ | ⟨hu, hs⟩) | ⟨hu, hs⟩
  · exact Or.inl (Or.inl ⟨hs, hu⟩)
  · exact Or.inl (Or.inr ⟨hs, hu⟩)
  · exact Or.inr ⟨hs, hu⟩

private lemma qgU1Amb_swap {u s : ℝ} (h : (u, s) ∈ qgU1Amb) : (s, u) ∈ qgU1Amb := by
  rcases h with (⟨hu, hs⟩ | ⟨hu, hs⟩) | ⟨hu, hs⟩
  · exact Or.inl (Or.inl ⟨hs, hu⟩)
  · exact Or.inl (Or.inr ⟨hs, hu⟩)
  · exact Or.inr ⟨hs, hu⟩

private lemma convex_comb_le {a b x y r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ r) (hy : y ≤ r) : a * x + b * y ≤ r := by
  calc a * x + b * y ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

private lemma convex_comb_ge {a b x y r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : r ≤ x) (hy : r ≤ y) : r ≤ a * x + b * y := by
  calc r = a * r + b * r := by rw [← add_mul, hab, one_mul]
    _ ≤ a * x + b * y :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma convex_comb_lt {a b x y r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < r) (hy : y < r) : a * x + b * y < r := by
  have h1 : a * x + b * y < a * r + b * r := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : 0 < b := by linarith
      simpa using mul_lt_mul_of_pos_left hy hb'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
        (mul_le_mul_of_nonneg_left hy.le hb)
  linarith [show a * r + b * r = r by rw [← add_mul, hab, one_mul]]

private lemma convex_comb_gt {a b x y r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : r < x) (hy : r < y) : r < a * x + b * y := by
  have h1 : a * r + b * r < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : 0 < b := by linarith
      simpa using mul_lt_mul_of_pos_left hy hb'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
        (mul_le_mul_of_nonneg_left hy.le hb)
  linarith [show a * r + b * r = r by rw [← add_mul, hab, one_mul]]

private lemma convex_qgK1_slice (u : ℝ) : Convex ℝ {s : ℝ | (u, s) ∈ qgK1} := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  change (u, a * s₁ + b * s₂) ∈ qgK1
  have hle := fun {x y r} hx hy ↦ convex_comb_le ha hb hab (x := x) (y := y) (r := r) hx hy
  have hge := fun {x y r} hx hy ↦ convex_comb_ge ha hb hab (x := x) (y := y) (r := r) hx hy
  rcases hs₁ with (⟨⟨hu1, hu2⟩, ⟨hs1a, hs1b⟩⟩ | ⟨⟨hu1, hu2⟩, ⟨hs1a, hs1b⟩⟩) |
      ⟨⟨hu1, hu2⟩, ⟨hs1a, hs1b⟩⟩ <;>
    rcases hs₂ with (⟨⟨hu3, hu4⟩, ⟨hs2a, hs2b⟩⟩ | ⟨⟨hu3, hu4⟩, ⟨hs2a, hs2b⟩⟩) |
        ⟨⟨hu3, hu4⟩, ⟨hs2a, hs2b⟩⟩
  · exact Or.inl (Or.inl ⟨⟨hu1, hu2⟩, ⟨hge hs1a hs2a, hle hs1b hs2b⟩⟩)
  · by_cases hs : a * s₁ + b * s₂ ≤ 0
    · exact Or.inl (Or.inl ⟨⟨hu1, hu2⟩, ⟨hge hs1a (by linarith), hs⟩⟩)
    · exact Or.inl (Or.inr ⟨⟨hu3, hu4⟩, ⟨by linarith, hle (by linarith) hs2b⟩⟩)
  · by_cases hs : a * s₁ + b * s₂ ≤ 0
    · exact Or.inl (Or.inl ⟨⟨hu1, hu2⟩, ⟨hge hs1a (by linarith), hs⟩⟩)
    · exact Or.inr ⟨⟨hu3, hu4⟩, ⟨by linarith, hle (by linarith) hs2b⟩⟩
  · by_cases hs : a * s₁ + b * s₂ ≤ 0
    · exact Or.inl (Or.inl ⟨⟨hu3, hu4⟩, ⟨hge (by linarith) hs2a, hs⟩⟩)
    · exact Or.inl (Or.inr ⟨⟨hu1, hu2⟩, ⟨by linarith, hle hs1b (by linarith)⟩⟩)
  · exact Or.inl (Or.inr ⟨⟨hu1, hu2⟩, ⟨hge hs1a hs2a, hle hs1b hs2b⟩⟩)
  · by_cases hs : a * s₁ + b * s₂ ≤ 0
    · exact Or.inl (Or.inr ⟨⟨hu1, hu2⟩, ⟨hge hs1a (by linarith), by linarith⟩⟩)
    · exact Or.inr ⟨⟨hu3, hu4⟩, ⟨by linarith, hle (by linarith) hs2b⟩⟩
  · by_cases hs : a * s₁ + b * s₂ ≤ 0
    · exact Or.inl (Or.inl ⟨⟨hu3, hu4⟩, ⟨hge (by linarith) hs2a, hs⟩⟩)
    · exact Or.inr ⟨⟨hu1, hu2⟩, ⟨by linarith, hle hs1b (by linarith)⟩⟩
  · by_cases hs : a * s₁ + b * s₂ ≤ 0
    · exact Or.inl (Or.inr ⟨⟨hu3, hu4⟩, ⟨hge (by linarith) hs2a, by linarith⟩⟩)
    · exact Or.inr ⟨⟨hu1, hu2⟩, ⟨by linarith, hle hs1b (by linarith)⟩⟩
  · exact Or.inr ⟨⟨hu1, hu2⟩, ⟨hge hs1a hs2a, hle hs1b hs2b⟩⟩

private lemma convex_qgU1Amb_slice (u : ℝ) : Convex ℝ {s : ℝ | (u, s) ∈ qgU1Amb} := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  change (u, a * s₁ + b * s₂) ∈ qgU1Amb
  have hlt := fun {x y r} hx hy ↦ convex_comb_lt ha hb hab (x := x) (y := y) (r := r) hx hy
  have hgt := fun {x y r} hx hy ↦ convex_comb_gt ha hb hab (x := x) (y := y) (r := r) hx hy
  rcases hs₁ with (⟨hu1, hs1⟩ | ⟨⟨hu1, hu2⟩, ⟨hs1a, hs1b⟩⟩) | ⟨hu1, hs1⟩ <;>
    rcases hs₂ with (⟨hu3, hs2⟩ | ⟨⟨hu3, hu4⟩, ⟨hs2a, hs2b⟩⟩) | ⟨hu3, hs2⟩
  · exact Or.inl (Or.inl ⟨hu1, hlt hs1 hs2⟩)
  · simp only [mem_Iio] at hu1 hs1
    by_cases hs : a * s₁ + b * s₂ < 0
    · exact Or.inl (Or.inl ⟨hu1, hs⟩)
    · exact Or.inl (Or.inr ⟨⟨hu3, hu4⟩, ⟨by linarith, hlt (by linarith) hs2b⟩⟩)
  · simp only [mem_Iio, mem_Ioi] at hu1 hu3; linarith
  · simp only [mem_Iio] at hu3 hs2
    by_cases hs : a * s₁ + b * s₂ < 0
    · exact Or.inl (Or.inl ⟨hu3, hs⟩)
    · exact Or.inl (Or.inr ⟨⟨hu1, hu2⟩, ⟨by linarith, hlt hs1b (by linarith)⟩⟩)
  · exact Or.inl (Or.inr ⟨⟨hu1, hu2⟩, ⟨hgt hs1a hs2a, hlt hs1b hs2b⟩⟩)
  · simp only [mem_Ioi] at hu3 hs2
    by_cases hs : 0 < a * s₁ + b * s₂
    · exact Or.inr ⟨hu3, hs⟩
    · exact Or.inl (Or.inr ⟨⟨hu1, hu2⟩, ⟨hgt hs1a (by linarith), by linarith⟩⟩)
  · simp only [mem_Iio, mem_Ioi] at hu1 hu3; linarith
  · simp only [mem_Ioi] at hu1 hs1
    by_cases hs : 0 < a * s₁ + b * s₂
    · exact Or.inr ⟨hu1, hs⟩
    · exact Or.inl (Or.inr ⟨⟨hu3, hu4⟩, ⟨hgt (by linarith) hs2a, by linarith⟩⟩)
  · exact Or.inr ⟨hu1, hgt hs1 hs2⟩

private lemma qgState_eq_mk {z : QGState} (hz : z ∈ qgGame.stateSpace) :
    z = mkQGState (z.1 0).1 (z.1 0).2 (z.1 1).1 (z.2 0).1 (z.2 0).2 (z.2 1).1 := by
  rw [GeneralizedQuasiGame.mem_stateSpace_iff] at hz
  have hz1 : (z.1 1).2 = 0 := by
    have h := hz.1 1
    simp only [qgGame, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, qgX1, mem_prod,
      mem_singleton_iff] at h
    exact h.2
  have hz2 : (z.2 1).2 = 0 := by
    have h := hz.2 1
    simp only [qgGame, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, qgX1, mem_prod,
      mem_singleton_iff] at h
    exact h.2
  rcases z with ⟨x, y⟩
  dsimp only at hz1 hz2
  ext i <;> fin_cases i <;> simp [mkQGState, hz1, hz2]

private lemma isBiconvexSet_lift {R : Set (ℝ × ℝ)}
    (hState : IsBiconvexSet qgGame.stateSpace)
    (hSwap : ∀ {u s}, (u, s) ∈ R → (s, u) ∈ R)
    (hSlice : ∀ u, Convex ℝ {s : ℝ | (u, s) ∈ R}) :
    IsBiconvexSet {z ∈ qgGame.stateSpace | ((z.1 0).1, (z.2 1).1) ∈ R} := by
  rcases isBiconvexSet_iff.mp hState with ⟨hS1, hS2⟩
  rw [isBiconvexSet_iff]
  refine ⟨fun x y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_, fun y x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  · rw [mem_fstSection_iff] at hy₁ hy₂ ⊢
    exact ⟨mem_fstSection_iff.mp <| hS1 x (mem_fstSection_iff.mpr hy₁.1)
      (mem_fstSection_iff.mpr hy₂.1) ha hb hab,
      by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        hSlice (x 0).1 hy₁.2 hy₂.2 ha hb hab⟩
  · rw [mem_sndSection_iff] at hx₁ hx₂ ⊢
    have hmem := hSlice (y 1).1 (hSwap hx₁.2) (hSwap hx₂.2) ha hb hab
    exact ⟨mem_sndSection_iff.mp <| hS2 y (mem_sndSection_iff.mpr hx₁.1)
      (mem_sndSection_iff.mpr hx₂.1) ha hb hab,
      hSwap (by simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hmem)⟩

private lemma box_subset_of_corners_mem {B : Set QGState} (hB : IsBiconvexSet B)
    {a1 b1 a2 b2 a3 b3 c1 d1 c2 d2 c3 d3 : ℝ}
    (hcorners : ∀ i1 i2 i3 j1 j2 j3 : Bool,
      mkQGState (if i1 then a1 else b1) (if i2 then a2 else b2) (if i3 then a3 else b3)
        (if j1 then c1 else d1) (if j2 then c2 else d2) (if j3 then c3 else d3) ∈ B)
    {x1 x2 x3 y1 y2 y3 : ℝ}
    (hx1 : x1 ∈ Set.Icc a1 b1) (hx2 : x2 ∈ Set.Icc a2 b2) (hx3 : x3 ∈ Set.Icc a3 b3)
    (hy1 : y1 ∈ Set.Icc c1 d1) (hy2 : y2 ∈ Set.Icc c2 d2) (hy3 : y3 ∈ Set.Icc c3 d3) :
    mkQGState x1 x2 x3 y1 y2 y3 ∈ B := by
  rcases isBiconvexSet_iff.mp hB with ⟨hB1, hB2⟩
  have hlin1 : ∀ v w : ℝ, ∀ r s t : ℝ,
      (![((1 - t) * r + t * s, v), (w, (0 : ℝ))] : Fin 2 → ℝ × ℝ) =
        (1 - t) • ![(r, v), (w, 0)] + t • ![(s, v), (w, 0)] := fun _ _ _ _ _ ↦ by
    funext i; fin_cases i <;> ext <;> simp [smul_eq_mul] <;> ring
  have hlin2 : ∀ u w : ℝ, ∀ r s t : ℝ,
      (![(u, (1 - t) * r + t * s), (w, (0 : ℝ))] : Fin 2 → ℝ × ℝ) =
        (1 - t) • ![(u, r), (w, 0)] + t • ![(u, s), (w, 0)] := fun _ _ _ _ _ ↦ by
    funext i; fin_cases i <;> ext <;> simp [smul_eq_mul] <;> ring
  have hlin3 : ∀ u v : ℝ, ∀ r s t : ℝ,
      (![(u, v), ((1 - t) * r + t * s, (0 : ℝ))] : Fin 2 → ℝ × ℝ) =
        (1 - t) • ![(u, v), (r, 0)] + t • ![(u, v), (s, 0)] := fun _ _ _ _ _ ↦ by
    funext i; fin_cases i <;> ext <;> simp [smul_eq_mul] <;> ring
  have h1 : ∀ i1 i2 i3 j2 j3 : Bool,
      mkQGState (if i1 then a1 else b1) (if i2 then a2 else b2) (if i3 then a3 else b3)
        y1 (if j2 then c2 else d2) (if j3 then c3 else d3) ∈ B := fun i1 i2 i3 j2 j3 ↦
    mem_fstSection_iff.mp <| mem_convex_affine_Icc (hB1 _)
      (f := fun r ↦ ![(r, if j2 then c2 else d2), (if j3 then c3 else d3, 0)])
      (hlin1 _ _)
      (mem_fstSection_iff.mpr (hcorners i1 i2 i3 true j2 j3))
      (mem_fstSection_iff.mpr (hcorners i1 i2 i3 false j2 j3)) hy1
  have h2 : ∀ i1 i2 i3 j3 : Bool,
      mkQGState (if i1 then a1 else b1) (if i2 then a2 else b2) (if i3 then a3 else b3)
        y1 y2 (if j3 then c3 else d3) ∈ B := fun i1 i2 i3 j3 ↦
    mem_fstSection_iff.mp <| mem_convex_affine_Icc (hB1 _)
      (f := fun r ↦ ![(y1, r), (if j3 then c3 else d3, 0)])
      (hlin2 y1 _)
      (mem_fstSection_iff.mpr (h1 i1 i2 i3 true j3))
      (mem_fstSection_iff.mpr (h1 i1 i2 i3 false j3)) hy2
  have h3 : ∀ i1 i2 i3 : Bool,
      mkQGState (if i1 then a1 else b1) (if i2 then a2 else b2) (if i3 then a3 else b3)
        y1 y2 y3 ∈ B := fun i1 i2 i3 ↦
    mem_fstSection_iff.mp <| mem_convex_affine_Icc (hB1 _)
      (f := fun r ↦ ![(y1, y2), (r, 0)])
      (hlin3 y1 y2)
      (mem_fstSection_iff.mpr (h2 i1 i2 i3 true))
      (mem_fstSection_iff.mpr (h2 i1 i2 i3 false)) hy3
  have h4 : ∀ i2 i3 : Bool,
      mkQGState x1 (if i2 then a2 else b2) (if i3 then a3 else b3) y1 y2 y3 ∈ B := fun i2 i3 ↦
    mem_sndSection_iff.mp <| mem_convex_affine_Icc (hB2 _)
      (f := fun r ↦ ![(r, if i2 then a2 else b2), (if i3 then a3 else b3, 0)])
      (hlin1 _ _)
      (mem_sndSection_iff.mpr (h3 true i2 i3))
      (mem_sndSection_iff.mpr (h3 false i2 i3)) hx1
  have h5 : ∀ i3 : Bool,
      mkQGState x1 x2 (if i3 then a3 else b3) y1 y2 y3 ∈ B := fun i3 ↦
    mem_sndSection_iff.mp <| mem_convex_affine_Icc (hB2 _)
      (f := fun r ↦ ![(x1, r), (if i3 then a3 else b3, 0)])
      (hlin2 x1 _)
      (mem_sndSection_iff.mpr (h4 true i3))
      (mem_sndSection_iff.mpr (h4 false i3)) hx2
  exact mem_sndSection_iff.mp <| mem_convex_affine_Icc (hB2 _)
    (f := fun r ↦ ![(x1, x2), (r, 0)])
    (hlin3 x1 x2)
    (mem_sndSection_iff.mpr (h5 true)) (mem_sndSection_iff.mpr (h5 false)) hx3

private lemma qg_not_mem_U1Amb_escape_ul {u s δ : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu0 : u ≤ 0) (hs0 : 0 ≤ s) (hnotU : (u, s) ∉ qgU1Amb) (hδ0 : 0 < δ) :
    ∃ u' s' : ℝ,
      u' ∈ Set.Icc (-1 : ℝ) 1 ∧ s' ∈ Set.Icc (-1 : ℝ) 1 ∧
      |u' - u| ≤ δ ∧ |s' - s| ≤ δ ∧ (u', s') ∉ qgK1 := by
  let u' : ℝ := max (-1) (u - δ)
  let s' : ℝ := min 1 (s + δ)
  have hu'_dist : |u' - u| ≤ δ := by
    rw [abs_le]; exact ⟨by linarith [le_max_right (-1 : ℝ) (u - δ)],
      by linarith [max_le hu.1 (show u - δ ≤ u by linarith)]⟩
  have hs'_dist : |s' - s| ≤ δ := by
    rw [abs_le]; exact ⟨by linarith [le_min hs.2 (show s ≤ s + δ by linarith)],
      by linarith [min_le_right (1 : ℝ) (s + δ)]⟩
  have hbd : u ≤ -(1 / 2 : ℝ) ∨ 1 / 2 ≤ s := by
    by_contra h; push Not at h
    exact hnotU (Or.inl (Or.inr ⟨⟨h.1, by linarith⟩, ⟨by linarith, h.2⟩⟩))
  have hnotK : (u', s') ∉ qgK1 := by
    have hu'_neg : u' < 0 := max_lt (by norm_num) (by linarith)
    have hs'_pos : 0 < s' := lt_min (by norm_num) (by linarith)
    rintro ((⟨_, ⟨_, hs'0⟩⟩ | ⟨⟨hu'lo, _⟩, ⟨_, hs'hi⟩⟩) | ⟨⟨hu'0, _⟩, _⟩)
    · linarith
    · rcases hbd with h1 | h2
      · linarith [max_lt (by norm_num : (-1 : ℝ) < -(1 / 2)) (by linarith : u - δ < -(1 / 2))]
      · linarith [lt_min (by norm_num : (1 / 2 : ℝ) < 1) (by linarith : (1 / 2 : ℝ) < s + δ)]
    · linarith
  exact ⟨u', s', ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩,
    ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩, hu'_dist, hs'_dist, hnotK⟩

private lemma qg_not_mem_U1Amb_escape {u s δ : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hnotU : (u, s) ∉ qgU1Amb) (hδ0 : 0 < δ) :
    ∃ u' s' : ℝ,
      u' ∈ Set.Icc (-1 : ℝ) 1 ∧ s' ∈ Set.Icc (-1 : ℝ) 1 ∧
      |u' - u| ≤ δ ∧ |s' - s| ≤ δ ∧ (u', s') ∉ qgK1 := by
  have hquad : (u ≤ 0 ∧ 0 ≤ s) ∨ (0 ≤ u ∧ s ≤ 0) := by
    by_contra h; push Not at h
    rcases lt_or_ge u 0 with hu_neg | hu_nonneg
    · exact hnotU (Or.inl (Or.inl ⟨hu_neg, h.1 hu_neg.le⟩))
    · have hs_pos : 0 < s := h.2 hu_nonneg
      by_cases hu0 : u = 0
      · exact (h.1 (le_of_eq hu0)).not_ge hs_pos.le
      · exact hnotU (Or.inr ⟨lt_of_le_of_ne hu_nonneg (Ne.symm hu0), hs_pos⟩)
  rcases hquad with ⟨hu0, hs0⟩ | ⟨hu0, hs0⟩
  · exact qg_not_mem_U1Amb_escape_ul hu hs hu0 hs0 hnotU hδ0
  · obtain ⟨s', u', hs', hu', hds, hdu, hnotK⟩ :=
      qg_not_mem_U1Amb_escape_ul hs hu hs0 hu0 (fun h ↦ hnotU (qgU1Amb_swap h)) hδ0
    exact ⟨u', s', hu', hs', hdu, hds, fun h ↦ hnotK (qgK1_swap h)⟩

private lemma tendsto_of_abs_sub_le_inv {seq : ℕ → ℝ} {c : ℝ}
    (hd : ∀ n : ℕ, |seq n - c| ≤ 1 / ((n : ℝ) + 4)) : Tendsto seq atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : 1 / ((n : ℝ) + 4) < ε := by
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    rw [div_lt_iff₀ (by positivity)]
    have : 1 / ε < (n : ℝ) + 4 := by linarith
    rwa [div_lt_iff₀ hε, mul_comm] at this
  exact lt_of_le_of_lt (hd n) h1

/-- Disproof of Theorem 12 (`main.tex:812-842`): there exists a 2-agent generalized quasi-game
$\Gamma$ over $\mathbb{R}^2$ satisfying all hypotheses (1)–(5) of Theorem 12 (including biconvex
active sets equal to the relative interiors of finitely generated biconvex hulls, weak biconvexity
of $A_i \cap P_i$ on $W_i$, and $x_i \notin \mathrm{co}\,P_i(x, y)$ on $W_i$) that admits no
equilibrium point. -/
theorem theorem12_counterexample :
    ∃ Γ : GeneralizedQuasiGame (Fin 2) (fun _ ↦ ℝ × ℝ),
      (∀ i, (Γ.X i).Nonempty ∧ IsCompact (Γ.X i) ∧ Convex ℝ (Γ.X i)) ∧
      (∀ i, (∀ z ∈ Γ.stateSpace,
        (Γ.B i z).Nonempty ∧ Convex ℝ (Γ.B i z) ∧ Γ.B i z ⊆ Γ.X i ∧
        Γ.A i z ⊆ Γ.B i z ∧ Γ.P i z ⊆ Γ.X i) ∧
        IsUpperSemicontinuousOn Γ.stateSpace (fun z ↦ closure (Γ.B i z))) ∧
      (∀ i, IsBiconvexSet (Γ.activeSet i) ∧
        IsWeaklyBiconvexOn (Γ.activeSet i) (Γ.X i) (correspondenceInter (Γ.A i) (Γ.P i))) ∧
      (∀ i, ∃ (m : ℕ) (a : Fin (m + 1) → ((Fin 2 → ℝ × ℝ) × (Fin 2 → ℝ × ℝ))),
        (∀ k, a k ∈ Γ.stateSpace) ∧
        Γ.activeSet i =
          Subtype.val ''
            interior ((Subtype.val : Γ.stateSpace → _) ⁻¹' biconvexHull (Set.range a))) ∧
      (∀ i, ∀ z ∈ Γ.activeSet i, z.1 i ∉ convexHull ℝ (Γ.P i z)) ∧
      ¬ ∃ zStar, Γ.IsEquilibrium zStar := by
  classical
  let K0 : Set QGState := {z ∈ qgGame.stateSpace | ((z.1 0).1, (z.2 1).1) ∈ qgK1}
  let W0 : Set QGState := {z ∈ qgGame.stateSpace | ((z.1 0).1, (z.2 1).1) ∈ qgU1Amb}
  have hqgC_mem : ∀ s, qgC s ∈ qgX0 := fun s ↦ by dsimp [qgC, qgX0]; split_ifs <;> norm_num
  have hqgD_mem : ∀ p, qgD p ∈ qgX0 := fun p ↦ by dsimp [qgD, qgX0]; split_ifs <;> norm_num
  have hState_biconv : IsBiconvexSet qgGame.stateSpace := by
    apply Convex.isBiconvexSet
    rw [GeneralizedQuasiGame.stateSpace_def, GeneralizedQuasiGame.strategyProfiles_def]
    have hXconv : ∀ i : Fin 2, Convex ℝ (qgGame.X i) := fun i ↦ by
      fin_cases i
      · exact (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)
      · exact (convex_Icc (-1 : ℝ) 1).prod (convex_singleton 0)
    exact (convex_pi fun i _ ↦ hXconv i).prod (convex_pi fun i _ ↦ hXconv i)
  have hW0_eq : qgGame.activeSet 0 = W0 := by
    ext z
    simp only [GeneralizedQuasiGame.mem_activeSet_iff, W0, mem_ofPred_eq, qgGame, ↓reduceIte]
    constructor
    · rintro ⟨hz, y, _, hyP⟩
      refine ⟨hz, ?_⟩
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hyP
      exact hyP
    · rintro ⟨hz, hzU⟩
      refine ⟨hz, qgC (z.2 1).1, hqgC_mem _, ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hzU)]
      exact Or.inl rfl
  have hW1_eq : qgGame.activeSet 1 = ∅ := by
    ext z; simp [GeneralizedQuasiGame.mem_activeSet_iff, qgGame]
  have hK0_biconv : IsBiconvexSet K0 :=
    isBiconvexSet_lift hState_biconv qgK1_swap convex_qgK1_slice
  have hW0_biconv : IsBiconvexSet W0 :=
    isBiconvexSet_lift hState_biconv qgU1Amb_swap convex_qgU1Amb_slice
  have hK0_gen : ∃ (m : ℕ) (a : Fin (m + 1) → QGState),
      (∀ k, a k ∈ qgGame.stateSpace) ∧ biconvexHull (Set.range a) = K0 := by
    let Idx := Fin 3 × Bool × Bool × Bool × Bool × Bool × Bool
    let lo : Fin 3 → ℝ := ![-1, -(1 / 2), 0]
    let hi : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let corner : Idx → QGState := fun ⟨r, i1, i2, i3, j1, j2, j3⟩ ↦
      mkQGState (if i1 then lo r else hi r) (if i2 then -1 else 1) (if i3 then -1 else 1)
        (if j1 then -1 else 1) (if j2 then -1 else 1) (if j3 then lo r else hi r)
    let e : Idx ≃ Fin (191 + 1) := Fintype.equivFinOfCardEq (by simp [Idx, Fintype.card_prod])
    let a : Fin (191 + 1) → QGState := corner ∘ e.symm
    have hcorner_K0 : ∀ idx : Idx, corner idx ∈ K0 := by
      rintro ⟨r, i1, i2, i3, j1, j2, j3⟩
      refine ⟨?_, ?_⟩
      · rw [GeneralizedQuasiGame.mem_stateSpace_iff]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
        · fin_cases r <;> cases i1 <;> cases i2 <;>
            simp [corner, mkQGState, qgGame, qgX0, lo, hi] <;> norm_num
        · cases i3 <;> simp [corner, mkQGState, qgGame, qgX1]
        · cases j1 <;> cases j2 <;> simp [corner, mkQGState, qgGame, qgX0]
        · fin_cases r <;> cases j3 <;>
            simp [corner, mkQGState, qgGame, qgX1, lo, hi] <;> norm_num
      · fin_cases r
        · left; left; cases i1 <;> cases j3 <;> simp [corner, mkQGState, lo, hi]
        · left; right; cases i1 <;> cases j3 <;> simp [corner, mkQGState, lo, hi]
        · right; cases i1 <;> cases j3 <;> simp [corner, mkQGState, lo, hi]
    refine ⟨191, a, fun k ↦ (hcorner_K0 (e.symm k)).1, Subset.antisymm ?_ ?_⟩
    · refine biconvexHull_minimal ?_ hK0_biconv
      rintro _ ⟨k, rfl⟩; exact hcorner_K0 (e.symm k)
    · intro z ⟨hz_state, hzK1⟩
      rw [mem_biconvexHull_iff]
      intro B hAB hB
      have hBc : ∀ idx : Idx, corner idx ∈ B := fun idx ↦ hAB ⟨e idx, by simp [a]⟩
      have hz_st := GeneralizedQuasiGame.mem_stateSpace_iff.mp hz_state
      have hx02 : (z.1 0).2 ∈ Set.Icc (-1 : ℝ) 1 := by simpa [qgGame, qgX0] using (hz_st.1 0).2
      have hx11 : (z.1 1).1 ∈ Set.Icc (-1 : ℝ) 1 := by simpa [qgGame, qgX1] using (hz_st.1 1).1
      have hy01 : (z.2 0).1 ∈ Set.Icc (-1 : ℝ) 1 := by simpa [qgGame, qgX0] using (hz_st.2 0).1
      have hy02 : (z.2 0).2 ∈ Set.Icc (-1 : ℝ) 1 := by simpa [qgGame, qgX0] using (hz_st.2 0).2
      rw [qgState_eq_mk hz_state]
      rcases hzK1 with (⟨hu, hs⟩ | ⟨hu, hs⟩) | ⟨hu, hs⟩
      · exact box_subset_of_corners_mem hB (fun i1 i2 i3 j1 j2 j3 ↦ hBc (0, i1, i2, i3, j1, j2, j3))
          hu hx02 hx11 hy01 hy02 hs
      · exact box_subset_of_corners_mem hB (fun i1 i2 i3 j1 j2 j3 ↦ hBc (1, i1, i2, i3, j1, j2, j3))
          hu hx02 hx11 hy01 hy02 hs
      · exact box_subset_of_corners_mem hB (fun i1 i2 i3 j1 j2 j3 ↦ hBc (2, i1, i2, i3, j1, j2, j3))
          hu hx02 hx11 hy01 hy02 hs
  have hW0_int :
      W0 = Subtype.val '' interior ((Subtype.val : qgGame.stateSpace → _) ⁻¹' K0) := by
    apply Subset.antisymm
    · intro z ⟨hz_state, hzU⟩
      refine ⟨⟨z, hz_state⟩, ?_, rfl⟩
      have hU_open : IsOpen ((Subtype.val : qgGame.stateSpace → _) ⁻¹' W0) := by
        have hproj : Continuous (fun p : QGState ↦ ((p.1 0).1, (p.2 1).1)) :=
          (continuous_fst.comp ((continuous_apply 0).comp continuous_fst)).prodMk
            (continuous_fst.comp ((continuous_apply 1).comp continuous_snd))
        have hUamb : IsOpen qgU1Amb :=
          ((isOpen_Iio.prod isOpen_Iio).union (isOpen_Ioo.prod isOpen_Ioo)).union
            (isOpen_Ioi.prod isOpen_Ioi)
        have hpre : (Subtype.val : qgGame.stateSpace → _) ⁻¹' W0 =
            (Subtype.val : qgGame.stateSpace → _) ⁻¹'
              ((fun p : QGState ↦ ((p.1 0).1, (p.2 1).1)) ⁻¹' qgU1Amb) := by
          ext ⟨p, hp⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp, h⟩⟩
        rw [hpre]; exact (hUamb.preimage hproj).preimage continuous_subtype_val
      have hsub : (Subtype.val : qgGame.stateSpace → _) ⁻¹' W0 ⊆
          (Subtype.val : qgGame.stateSpace → _) ⁻¹' K0 := by
        rintro ⟨p, hp⟩ ⟨_, hpU⟩
        have hp_st := GeneralizedQuasiGame.mem_stateSpace_iff.mp hp
        have hu : (p.1 0).1 ∈ Set.Icc (-1 : ℝ) 1 := by simpa [qgGame, qgX0] using (hp_st.1 0).1
        have hs : (p.2 1).1 ∈ Set.Icc (-1 : ℝ) 1 := by simpa [qgGame, qgX1] using (hp_st.2 1).1
        refine ⟨hp, ?_⟩
        rcases hpU with (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩) | ⟨h1, h2⟩
        · exact Or.inl (Or.inl ⟨⟨hu.1, le_of_lt h1⟩, ⟨hs.1, le_of_lt h2⟩⟩)
        · exact Or.inl (Or.inr ⟨⟨le_of_lt h1, le_of_lt h2⟩, ⟨le_of_lt h3, le_of_lt h4⟩⟩)
        · exact Or.inr ⟨⟨le_of_lt h1, hu.2⟩, ⟨le_of_lt h2, hs.2⟩⟩
      exact interior_maximal hsub hU_open ⟨hz_state, hzU⟩
    · rintro _ ⟨⟨z, hz_state⟩, hz_int, rfl⟩
      refine ⟨hz_state, ?_⟩
      by_contra hnotU
      have hz_st := GeneralizedQuasiGame.mem_stateSpace_iff.mp hz_state
      have hu : (z.1 0).1 ∈ Set.Icc (-1 : ℝ) 1 := by simpa [qgGame, qgX0] using (hz_st.1 0).1
      have hs : (z.2 1).1 ∈ Set.Icc (-1 : ℝ) 1 := by simpa [qgGame, qgX1] using (hz_st.2 1).1
      choose uSeq sSeq huSeq hsSeq hdu hds hnotK using fun n : ℕ ↦
        qg_not_mem_U1Amb_escape hu hs hnotU (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 4))
      let wSeq : ℕ → QGState := fun n ↦
        mkQGState (uSeq n) (z.1 0).2 (z.1 1).1 (z.2 0).1 (z.2 0).2 (sSeq n)
      have hw_state : ∀ n, wSeq n ∈ qgGame.stateSpace := fun n ↦ by
        rw [GeneralizedQuasiGame.mem_stateSpace_iff]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
        · exact ⟨huSeq n, by simpa [wSeq, mkQGState, qgGame, qgX0] using (hz_st.1 0).2⟩
        · exact ⟨by simpa [wSeq, mkQGState, qgGame, qgX1] using (hz_st.1 1).1, rfl⟩
        · exact hz_st.2 0
        · exact ⟨hsSeq n, rfl⟩
      have hw_lim : Tendsto (fun n ↦ (⟨wSeq n, hw_state n⟩ : qgGame.stateSpace))
          atTop (𝓝 ⟨z, hz_state⟩) := by
        rw [tendsto_subtype_rng]
        have hmk : Tendsto wSeq atTop
            (𝓝 (mkQGState (z.1 0).1 (z.1 0).2 (z.1 1).1 (z.2 0).1 (z.2 0).2 (z.2 1).1)) := by
          refine Tendsto.prodMk_nhds ?_ ?_
          · rw [tendsto_pi_nhds]; intro i; fin_cases i
            · exact (tendsto_of_abs_sub_le_inv hdu).prodMk_nhds tendsto_const_nhds
            · exact tendsto_const_nhds
          · rw [tendsto_pi_nhds]; intro i; fin_cases i
            · exact tendsto_const_nhds
            · exact (tendsto_of_abs_sub_le_inv hds).prodMk_nhds tendsto_const_nhds
        rwa [← qgState_eq_mk hz_state] at hmk
      have hev : ∀ᶠ n in atTop, wSeq n ∈ K0 := hw_lim (mem_interior_iff_mem_nhds.mp hz_int)
      rcases hev.exists with ⟨n, hn⟩
      exact hnotK n hn.2
  have hW0_wb : IsWeaklyBiconvexOn W0 (qgGame.X 0)
      (correspondenceInter (qgGame.A 0) (qgGame.P 0)) := by
    rw [isWeaklyBiconvexOn_iff]
    intro m p hp
    by_cases h1 : ∀ k, (p k).1 = (p 0).1
    · refine ⟨fun _ ↦ qgD ((p 0).1 0), fun k ↦ ?_, fun w q hcomb hqW ↦ ?_⟩
      · rw [mem_correspondenceInter_iff]
        refine ⟨⟨hqgD_mem _, ?_⟩, hqgD_mem _⟩
        dsimp [qgGame]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hp k).2), h1 k]
        exact Or.inr rfl
      · rw [isBiconvexCombination_iff] at hcomb
        rcases hcomb with ⟨⟨_, hw1⟩, hq_eq, _⟩
        have hq1 : q.1 = (p 0).1 := by
          have h := congrArg Prod.fst hq_eq
          simpa [Prod.fst_sum, Prod.smul_fst, h1, ← Finset.sum_smul, hw1] using h
        rw [← Finset.sum_smul, hw1, one_smul, mem_correspondenceInter_iff]
        refine ⟨hqgD_mem _, ?_⟩
        dsimp [qgGame]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hqW.2), hq1]
        exact Or.inr rfl
    · by_cases h2 : ∀ k, (p k).2 = (p 0).2
      · refine ⟨fun _ ↦ qgC (((p 0).2 1).1), fun k ↦ ?_, fun w q hcomb hqW ↦ ?_⟩
        · rw [mem_correspondenceInter_iff]
          refine ⟨⟨hqgC_mem _, ?_⟩, hqgC_mem _⟩
          dsimp [qgGame]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hp k).2), h2 k]
          exact Or.inl rfl
        · rw [isBiconvexCombination_iff] at hcomb
          rcases hcomb with ⟨⟨_, hw1⟩, hq_eq, _⟩
          have hq2 : q.2 = (p 0).2 := by
            have h := congrArg Prod.snd hq_eq
            simpa [Prod.snd_sum, Prod.smul_snd, h2, ← Finset.sum_smul, hw1] using h
          rw [← Finset.sum_smul, hw1, one_smul, mem_correspondenceInter_iff]
          refine ⟨hqgC_mem _, ?_⟩
          dsimp [qgGame]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hqW.2), hq2]
          exact Or.inl rfl
      · refine ⟨fun k ↦ qgD ((p k).1 0), fun k ↦ ?_, fun w q hcomb _ ↦ ?_⟩
        · rw [mem_correspondenceInter_iff]
          refine ⟨⟨hqgD_mem _, ?_⟩, hqgD_mem _⟩
          dsimp [qgGame]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hp k).2)]
          exact Or.inr rfl
        · rw [isBiconvexCombination_iff] at hcomb
          exfalso; rcases hcomb.2.2 with hfst | hsnd
          · exact h1 fun k ↦ (hfst k).trans (hfst 0).symm
          · exact h2 fun k ↦ (hsnd k).trans (hsnd 0).symm
  refine ⟨qgGame, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨⟨(0, 0), by simp [qgGame, qgX0]⟩, isCompact_Icc.prod isCompact_Icc,
        (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)⟩
    · exact ⟨⟨(0, 0), by simp [qgGame, qgX1]⟩, isCompact_Icc.prod isCompact_singleton,
        (convex_Icc (-1 : ℝ) 1).prod (convex_singleton 0)⟩
  · intro i; fin_cases i
    · refine ⟨fun z _ ↦ ⟨⟨(0, 0), by simp [qgGame, qgX0]⟩,
        (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1), Subset.rfl, Subset.rfl, ?_⟩, ?_⟩
      · dsimp [qgGame]; split_ifs
        · rintro p (rfl | rfl)
          · exact hqgC_mem _
          · exact hqgD_mem _
        · exact empty_subset _
      · rw [isUpperSemicontinuousOn_iff]
        exact fun z _ V _ hclV ↦ ⟨univ, isOpen_univ, mem_univ z, fun _ _ _ ↦ hclV⟩
    · refine ⟨fun z hz ↦ ⟨⟨((z.1 0).1, 0), rfl⟩, convex_singleton _, ?_, Subset.rfl,
        empty_subset _⟩, ?_⟩
      · rintro _ rfl
        have h0 := ((GeneralizedQuasiGame.mem_stateSpace_iff.mp hz).1 0).1
        exact ⟨by simpa [qgGame, qgX0] using h0, rfl⟩
      · rw [isUpperSemicontinuousOn_iff]
        intro z _ V hVo hclV
        have hzV : ((z.1 0).1, (0 : ℝ)) ∈ V := by
          dsimp [qgGame] at hclV; rw [isClosed_singleton.closure_eq] at hclV; exact hclV rfl
        let φ : QGState → ℝ × ℝ := fun p ↦ ((p.1 0).1, 0)
        refine ⟨φ ⁻¹' V, hVo.preimage ((continuous_fst.comp
          ((continuous_apply 0).comp continuous_fst)).prodMk continuous_const), hzV,
          fun w _ hwV ↦ by dsimp [qgGame]; rw [isClosed_singleton.closure_eq]; simpa [φ] using hwV⟩
  · intro i; fin_cases i
    · change IsBiconvexSet (qgGame.activeSet 0) ∧
        IsWeaklyBiconvexOn (qgGame.activeSet 0) (qgGame.X 0)
          (correspondenceInter (qgGame.A 0) (qgGame.P 0))
      rw [hW0_eq]; exact ⟨hW0_biconv, hW0_wb⟩
    · change IsBiconvexSet (qgGame.activeSet 1) ∧
        IsWeaklyBiconvexOn (qgGame.activeSet 1) (qgGame.X 1)
          (correspondenceInter (qgGame.A 1) (qgGame.P 1))
      rw [hW1_eq, isWeaklyBiconvexOn_iff]
      exact ⟨Convex.isBiconvexSet convex_empty, fun _ _ hp ↦ False.elim (hp 0)⟩
  · intro i; fin_cases i
    · change ∃ (m : ℕ) (a : Fin (m + 1) → QGState), (∀ k, a k ∈ qgGame.stateSpace) ∧
        qgGame.activeSet 0 =
          Subtype.val ''
            interior ((Subtype.val : qgGame.stateSpace → _) ⁻¹' biconvexHull (Set.range a))
      rcases hK0_gen with ⟨m, a, ha_mem, ha_eq⟩
      exact ⟨m, a, ha_mem, by rw [hW0_eq, hW0_int, ha_eq]⟩
    · change ∃ (m : ℕ) (a : Fin (m + 1) → QGState), (∀ k, a k ∈ qgGame.stateSpace) ∧
        qgGame.activeSet 1 =
          Subtype.val ''
            interior ((Subtype.val : qgGame.stateSpace → _) ⁻¹' biconvexHull (Set.range a))
      let z0 : QGState := mkQGState 0 0 0 0 0 0
      have hz0_state : z0 ∈ qgGame.stateSpace := by
        rw [GeneralizedQuasiGame.mem_stateSpace_iff]
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;>
          simp [z0, mkQGState, qgGame, qgX0, qgX1]
      refine ⟨0, fun _ ↦ z0, fun _ ↦ hz0_state, ?_⟩
      rw [hW1_eq]
      have hrange : Set.range (fun _ : Fin 1 ↦ z0) = {z0} := by ext p; simp
      rw [hrange, biconvexHull_eq_self (Convex.isBiconvexSet (convex_singleton z0))]
      symm; rw [image_eq_empty]
      ext ⟨z, hz⟩
      simp only [mem_empty_iff_false, iff_false]
      intro hz_int
      have hz_eq : z = z0 := interior_subset hz_int
      subst hz_eq
      let uSeq : ℕ → QGState := fun n ↦ mkQGState (1 / ((n : ℝ) + 2)) 0 0 0 0 0
      have hu_state : ∀ n, uSeq n ∈ qgGame.stateSpace := fun n ↦ by
        have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith
        rw [GeneralizedQuasiGame.mem_stateSpace_iff]
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j
        · change (1 / ((n : ℝ) + 2), (0 : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
          exact ⟨⟨by rw [one_div]; linarith, by rw [one_div]; exact hle⟩, by norm_num⟩
        · simp [uSeq, mkQGState, qgGame, qgX1]
        · simp [uSeq, mkQGState, qgGame, qgX0]
        · simp [uSeq, mkQGState, qgGame, qgX1]
      have hu_lim : Tendsto (fun n ↦ (⟨uSeq n, hu_state n⟩ : qgGame.stateSpace))
          atTop (𝓝 ⟨z0, hz0_state⟩) := by
        rw [tendsto_subtype_rng]
        refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
        rw [tendsto_pi_nhds]; intro j; fin_cases j
        · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using this
          exact h0.prodMk_nhds tendsto_const_nhds
        · exact tendsto_const_nhds
      have hev : ∀ᶠ n in atTop, uSeq n ∈ ({z0} : Set QGState) :=
        hu_lim (mem_interior_iff_mem_nhds.mp hz_int)
      rcases hev.exists with ⟨n, hn⟩
      have h1 : 1 / ((n : ℝ) + 2) = 0 := by
        simpa [uSeq, z0, mkQGState] using
          congrArg (fun p : QGState ↦ (p.1 0).1) (mem_singleton_iff.mp hn)
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  · intro i z hz; fin_cases i
    · change z ∈ qgGame.activeSet 0 at hz
      change z.1 0 ∉ convexHull ℝ (qgGame.P 0 z)
      rw [hW0_eq] at hz
      have hP : qgGame.P 0 z = {qgC (z.2 1).1, qgD (z.1 0)} := by
        dsimp [qgGame]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz.2)]
      rw [hP, convexHull_pair]
      rintro ⟨a, b, ha, hb, hab, hcomb⟩
      have hfst : a * (qgC (z.2 1).1).1 + b * (qgD (z.1 0)).1 = (z.1 0).1 := by
        simpa [smul_eq_mul] using congrArg Prod.fst hcomb
      have hsnd : a * (qgC (z.2 1).1).2 + b * (qgD (z.1 0)).2 = (z.1 0).2 := by
        simpa [smul_eq_mul] using congrArg Prod.snd hcomb
      have hc2 : (qgC (z.2 1).1).2 = 0 := by dsimp [qgC]; split_ifs <;> rfl
      have hd1 : (qgD (z.1 0)).1 = 0 := by dsimp [qgD]; split_ifs <;> rfl
      rw [hc2, mul_zero, zero_add] at hsnd
      rw [hd1, mul_zero, add_zero] at hfst
      by_cases hp2 : (z.1 0).2 ≤ 0
      · have hd2 : (qgD (z.1 0)).2 = 1 := by simp [qgD, hp2]
        rw [hd2, mul_one] at hsnd
        have ha1 : a = 1 := by linarith
        rw [ha1, one_mul] at hfst
        by_cases hs : (z.2 1).1 ≤ 0
        · have hc1 : (qgC (z.2 1).1).1 = 1 := by simp [qgC, hs]
          rw [hc1] at hfst
          rcases hz.2 with (⟨h1, _⟩ | ⟨⟨_, h2⟩, _⟩) | ⟨_, h2⟩ <;>
            (simp only [mem_Iio, mem_Ioi] at *; linarith)
        · have hc1 : (qgC (z.2 1).1).1 = -1 := by simp [qgC, hs]
          rw [hc1] at hfst
          rcases hz.2 with (⟨_, h2⟩ | ⟨⟨h1, _⟩, _⟩) | ⟨h1, _⟩ <;>
            (simp only [mem_Iio, mem_Ioi] at *; linarith)
      · have hd2 : (qgD (z.1 0)).2 = -1 := by simp [qgD, hp2]
        rw [hd2] at hsnd; linarith
    · change z ∈ qgGame.activeSet 1 at hz; rw [hW1_eq] at hz; exact False.elim hz
  · rintro ⟨zStar, hEq_full⟩
    rw [GeneralizedQuasiGame.isEquilibrium_iff] at hEq_full
    rcases hEq_full with ⟨_, hEq⟩
    have h1 := (hEq 1).1
    dsimp [qgGame] at h1
    rw [isClosed_singleton.closure_eq] at h1
    have h1_eq : zStar.2 1 = ((zStar.1 0).1, 0) := mem_singleton_iff.mp h1
    have hdiag : (zStar.2 1).1 = (zStar.1 0).1 := by rw [h1_eq]
    have hzU : ((zStar.1 0).1, (zStar.2 1).1) ∈ qgU1Amb := by
      rw [hdiag]
      rcases lt_trichotomy (zStar.1 0).1 0 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hlt, hlt⟩)
      · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      · exact Or.inr ⟨hgt, hgt⟩
    have hmem : qgC (zStar.2 1).1 ∈ qgGame.A 0 zStar ∩ qgGame.P 0 zStar := by
      refine ⟨hqgC_mem _, ?_⟩
      dsimp [qgGame]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hzU)]; exact Or.inl rfl
    rw [(hEq 0).2] at hmem; exact hmem

/-- Universal-negation form of the disproof of Theorem 12 (`main.tex:812-842`): the equilibrium
existence claim for weakly biconvex generalized quasi-games is false even for a 2-agent game over
$\mathbb{R}^2$. -/
theorem not_theorem12 :
    ¬ ∀ Γ : GeneralizedQuasiGame (Fin 2) (fun _ ↦ ℝ × ℝ),
      (∀ i, (Γ.X i).Nonempty ∧ IsCompact (Γ.X i) ∧ Convex ℝ (Γ.X i)) →
      (∀ i, (∀ z ∈ Γ.stateSpace,
        (Γ.B i z).Nonempty ∧ Convex ℝ (Γ.B i z) ∧ Γ.B i z ⊆ Γ.X i ∧
        Γ.A i z ⊆ Γ.B i z ∧ Γ.P i z ⊆ Γ.X i) ∧
        IsUpperSemicontinuousOn Γ.stateSpace (fun z ↦ closure (Γ.B i z))) →
      (∀ i, IsBiconvexSet (Γ.activeSet i) ∧
        IsWeaklyBiconvexOn (Γ.activeSet i) (Γ.X i) (correspondenceInter (Γ.A i) (Γ.P i))) →
      (∀ i, ∃ (m : ℕ) (a : Fin (m + 1) → ((Fin 2 → ℝ × ℝ) × (Fin 2 → ℝ × ℝ))),
        (∀ k, a k ∈ Γ.stateSpace) ∧
        Γ.activeSet i =
          Subtype.val ''
            interior ((Subtype.val : Γ.stateSpace → _) ⁻¹' biconvexHull (Set.range a))) →
      (∀ i, ∀ z ∈ Γ.activeSet i, z.1 i ∉ convexHull ℝ (Γ.P i z)) →
      ∃ zStar, Γ.IsEquilibrium zStar := by
  intro h
  rcases theorem12_counterexample with ⟨Γ, h1, h2, h3, h4, h5, hno⟩
  exact hno (h Γ h1 h2 h3 h4 h5)

/-! ## Section 5: Non-Vacuity Witness for Theorem 11 (`main.tex:742-771`) -/

/-- Non-vacuity witness for Theorem 11 (`main.tex:742-771`): there exists a 1-agent generalized
quasi-game $\Gamma$ over $\mathbb{R}$ satisfying all standing hypotheses (1)–(5) of Theorem 11
(with active set $W_0 = \{(x, y) \in [0, 1]^2 \mid x + y < 1/2\}$, whose closure is the 2-simplex
with vertices $(0, 0), (1/2, 0), (0, 1/2)$) and possessing an explicit equilibrium point
$((1), (1))$. -/
theorem theorem11_hypotheses_nonvacuous :
    ∃ (Γ : GeneralizedQuasiGame (Fin 1) (fun _ ↦ ℝ))
      (s : Affine.Simplex ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) 2)
      (zStar : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      (∀ i, (Γ.X i).Nonempty ∧ IsCompact (Γ.X i) ∧ Convex ℝ (Γ.X i)) ∧
      (∀ i, (∀ z ∈ Γ.stateSpace,
        (Γ.B i z).Nonempty ∧ Convex ℝ (Γ.B i z) ∧ Γ.B i z ⊆ Γ.X i ∧
        Γ.A i z ⊆ Γ.B i z ∧ Γ.P i z ⊆ Γ.X i) ∧
        IsUpperSemicontinuousOn Γ.stateSpace (fun z ↦ closure (Γ.B i z))) ∧
      (∀ i, IsWeaklyNaturallyQuasiconvexOn (Γ.activeSet i) (Γ.X i)
        (correspondenceInter (Γ.A i) (Γ.P i))) ∧
      (∀ i, IsOpen ((Subtype.val : Γ.stateSpace → _) ⁻¹' Γ.activeSet i) ∧
        closure (Γ.activeSet i) = s.closedInterior ∧ s.closedInterior ⊆ Γ.stateSpace) ∧
      (∀ i, ∀ z ∈ Γ.activeSet i, z.1 i ∉ Γ.P i z) ∧
      Γ.IsEquilibrium zStar := by
  classical
  let X : Fin 1 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
  let Z : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := (univ.pi X) ×ˢ (univ.pi X)
  let W0 : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {z ∈ Z | z.1 0 + z.2 0 < 1 / 2}
  let Γ : GeneralizedQuasiGame (Fin 1) (fun _ ↦ ℝ) := {
    X := X
    A := fun _ _ ↦ Set.Icc (0 : ℝ) 1
    B := fun _ _ ↦ Set.Icc (0 : ℝ) 1
    P := fun _ z ↦ if z ∈ W0 then {(1 : ℝ)} else ∅
  }
  have hZ_eq : Γ.stateSpace = Z := by
    rw [GeneralizedQuasiGame.stateSpace_def, GeneralizedQuasiGame.strategyProfiles_def]
  have hW_eq : ∀ i, Γ.activeSet i = W0 := fun i ↦ by
    ext z
    rw [GeneralizedQuasiGame.mem_activeSet_iff, hZ_eq]
    constructor
    · rintro ⟨hz, y, _, hyP⟩
      refine ⟨hz, ?_⟩
      by_contra hlt
      have hnot : z ∉ W0 := fun h ↦ hlt h.2
      dsimp [Γ] at hyP
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hyP
      exact hyP
    · rintro ⟨hz, hsum⟩
      have hzW : z ∈ W0 := ⟨hz, hsum⟩
      refine ⟨hz, 1, by norm_num [Γ], ?_⟩
      dsimp [Γ]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hzW)]; rfl
  let pts : Fin 3 → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    ![(fun _ ↦ 0, fun _ ↦ 0), (fun _ ↦ 1 / 2, fun _ ↦ 0), (fun _ ↦ 0, fun _ ↦ 1 / 2)]
  have hpts_indep : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_comb i
    have hfst : (0 : ℝ) = (Finset.univ.weightedVSub pts w).1 0 := by rw [hw_comb]; rfl
    have hsnd : (0 : ℝ) = (Finset.univ.weightedVSub pts w).2 0 := by rw [hw_comb]; rfl
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum] at hfst hsnd
    simp only [Fin.sum_univ_three, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, mul_zero, zero_add, add_zero] at hfst hsnd
    rw [Fin.sum_univ_three] at hw_sum
    have hw1 : w 1 = 0 := by linarith
    have hw2 : w 2 = 0 := by linarith
    have hw0 : w 0 = 0 := by linarith
    fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
  let s : Affine.Simplex ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ)) 2 := ⟨pts, hpts_indep⟩
  let Ttri : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    {z | 0 ≤ z.1 0 ∧ 0 ≤ z.2 0 ∧ z.1 0 + z.2 0 ≤ 1 / 2}
  have hs_eq : s.closedInterior = Ttri := by
    ext z
    constructor
    · rintro ⟨w, hw1, hw01, rfl⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      rw [Fin.sum_univ_three] at hw1
      have h0 : 0 ≤ w 0 := (hw01 0).1
      have h1 : 0 ≤ w 1 := (hw01 1).1
      have h2 : 0 ≤ w 2 := (hw01 2).1
      simp only [Ttri, mem_ofPred_eq, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
        Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [s, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, zero_add, add_zero]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx0, hy0, hxy⟩
      let w : Fin 3 → ℝ := ![1 - 2 * z.1 0 - 2 * z.2 0, 2 * z.1 0, 2 * z.2 0]
      have hw1 : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
      refine ⟨w, hw1, fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [w] <;> constructor <;> linarith
      · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
        ext i <;> rw [Fin.eq_zero i] <;>
          simp [s, pts, w, Fin.sum_univ_three, smul_eq_mul] <;> ring
  have hcl_W0 : closure W0 = Ttri := by
    apply Subset.antisymm
    · have hTtri_closed : IsClosed Ttri :=
        (isClosed_le continuous_const ((continuous_apply 0).comp continuous_fst)).inter <|
          (isClosed_le continuous_const ((continuous_apply 0).comp continuous_snd)).inter
            (isClosed_le (((continuous_apply 0).comp continuous_fst).add
              ((continuous_apply 0).comp continuous_snd)) continuous_const)
      exact closure_minimal (fun z ⟨hzZ, hsum⟩ ↦
        ⟨(hzZ.1 0 (mem_univ 0)).1, (hzZ.2 0 (mem_univ 0)).1, hsum.le⟩) hTtri_closed
    · rintro z ⟨hx0, hy0, hxy⟩
      let tSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
      have hzSeq_mem : ∀ k, tSeq k • z ∈ W0 := fun k ↦ by
        have ht_pos : 0 < tSeq k := by
          dsimp [tSeq]
          have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        have ht_lt1 : tSeq k < 1 := by
          dsimp [tSeq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
        refine ⟨⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩, ?_⟩
        · rw [Fin.eq_zero i]; simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, X, mem_Icc]
          exact ⟨mul_nonneg ht_pos.le hx0, by nlinarith⟩
        · rw [Fin.eq_zero i]; simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, X, mem_Icc]
          exact ⟨mul_nonneg ht_pos.le hy0, by nlinarith⟩
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; nlinarith
      have ht_lim : Tendsto tSeq atTop (𝓝 (1 : ℝ)) := by
        have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using this
        simpa [tSeq] using tendsto_const_nhds.sub h0
      have hlim : Tendsto (fun k ↦ tSeq k • z) atTop (𝓝 z) := by
        simpa [one_smul] using ht_lim.smul (tendsto_const_nhds (x := z))
      exact mem_closure_of_tendsto hlim (Eventually.of_forall hzSeq_mem)
  have hW0_conv : Convex ℝ W0 := by
    have hZ_conv : Convex ℝ Z :=
      (convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1).prod (convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1)
    intro x hx y hy a b ha hb hab
    refine ⟨hZ_conv hx.1 hy.1 ha hb hab, ?_⟩
    change (a * x.1 0 + b * y.1 0) + (a * x.2 0 + b * y.2 0) < 1 / 2
    linarith [convex_comb_lt ha hb hab hx.2 hy.2]
  let zStar : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1, fun _ ↦ 1)
  refine ⟨Γ, s, zStar,
    fun i ↦ ⟨⟨0, by norm_num [Γ, X]⟩, isCompact_Icc, convex_Icc 0 1⟩,
    fun i ↦ ⟨fun z _ ↦ ⟨⟨0, by norm_num [Γ]⟩, convex_Icc 0 1, Subset.rfl, Subset.rfl, by
      dsimp [Γ, X]; split_ifs <;> simp⟩, by
      rw [isUpperSemicontinuousOn_iff]
      exact fun z _ V _ hclV ↦ ⟨univ, isOpen_univ, mem_univ z, fun _ _ _ ↦ hclV⟩⟩,
    fun i ↦ ?_, fun i ↦ ?_, fun i z hz ↦ ?_, ?_⟩
  · rw [hW_eq i]
    have hinter : (⋂ z ∈ W0, correspondenceInter (Γ.A i) (Γ.P i) z ∩ Γ.X i).Nonempty := by
      refine ⟨1, mem_iInter₂.mpr fun z hz ↦ ?_⟩
      simp only [correspondenceInter_apply, mem_inter_iff, Γ, X,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hz), mem_singleton_iff]
      exact ⟨⟨by norm_num, trivial⟩, by norm_num⟩
    exact
      (hasWeaklyConvexGraphOn_of_nonempty_biInter hW0_conv hinter).isWeaklyNaturallyQuasiconvexOn
  · rw [hW_eq i, hcl_W0, hs_eq]
    refine ⟨?_, rfl, ?_⟩
    · have hopen : IsOpen {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | z.1 0 + z.2 0 < 1 / 2} :=
        isOpen_lt (((continuous_apply 0).comp continuous_fst).add
          ((continuous_apply 0).comp continuous_snd)) continuous_const
      have hpre : (Subtype.val : Γ.stateSpace → _) ⁻¹' W0 =
          (Subtype.val : Γ.stateSpace → _) ⁻¹'
            {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | z.1 0 + z.2 0 < 1 / 2} := by
        ext ⟨z, hz⟩; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hZ_eq ▸ hz, h⟩⟩
      rw [hpre]; exact hopen.preimage continuous_subtype_val
    · rw [hZ_eq]; rintro z ⟨hx0, hy0, hxy⟩
      refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩ <;> rw [Fin.eq_zero j]
      · exact ⟨hx0, by linarith⟩
      · exact ⟨hy0, by linarith⟩
  · rw [hW_eq i] at hz
    have hy0 : 0 ≤ z.2 0 := (hz.1.2 0 (mem_univ 0)).1
    dsimp [Γ]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz), Fin.eq_zero i]
    intro h; have : z.1 0 = 1 := h; linarith [hz.2]
  · rw [GeneralizedQuasiGame.isEquilibrium_iff, hZ_eq]
    refine ⟨⟨fun _ _ ↦ by norm_num [Γ, X], fun _ _ ↦ by norm_num [Γ, X]⟩, fun i ↦ ?_⟩
    refine ⟨by dsimp [Γ, zStar]; rw [isClosed_Icc.closure_eq]; norm_num, ?_⟩
    have hnot : zStar ∉ W0 := fun ⟨_, hlt⟩ ↦ by dsimp [zStar] at hlt; linarith
    dsimp [Γ]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), inter_empty]

end Papers.arxiv_1304_0716
