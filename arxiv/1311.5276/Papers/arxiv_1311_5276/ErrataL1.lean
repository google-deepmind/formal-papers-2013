module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanfang Zhang, Jinchuan Hou, Xiaofei Qi,
   "Characterizing derivations for any nest algebras on Banach spaces by their behaviors at an
   injective operator", arXiv:1311.5276 (v1), https://arxiv.org/abs/1311.5276. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NestAlgebra.BanachNest
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_1311_5276.Defs

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Order-Truncation Nests and `ℓ¹(ℤ)` Counterexample (`arXiv:1311.5276v1`)

This module develops shared order-truncation nest helpers on `lp (fun _ : ι ↦ ℂ) p` and
constructs the first Section 2 / Lemma 2.4 remark counterexample from
`main.tex` (`main.tex:191-192,486-487`), showing that on `ℓ¹(ℤ)`
the bilateral coordinate nest satisfies `X₋ = X` and `{0}₊ = {0}` while `𝒟₂(𝒩)` is not
norm-dense in `X*`.

## Main declarations

- `Papers.«arxiv-1311.5276».leTruncSubspace`, `Papers.«arxiv-1311.5276».ltTruncSubspace`: closed
  coordinate-truncation subspaces of `lp (fun _ : ι ↦ ℂ) p`.
- `Papers.«arxiv-1311.5276».l1IntNest`: bilateral coordinate nest on `lp (fun _ : ℤ ↦ ℂ) 1`.
- `Papers.«arxiv-1311.5276».errata_rightAnnihilatorSubspace_not_dense_l1_int`: disproof of norm
  density of `𝒟₂(𝒩)` when `X₋ = X` and `{0}₊ = {0}`.

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Section 2 (`main.tex:191-192`) & Lemma 2.4 proof opening (`main.tex:486-487`): informal claim
  that `𝒟₂(𝒩)` is norm-dense in `X*` for every nest (and when `X₋ = X`, `{0}₊ = {0}`).

## Formalization notes

See `Papers/arxiv-1311.5276/README.md` (`## Formalization Notes`) for full details on all
Section 2 remark counterexamples.
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap
open scoped ENNReal

section OrderLpHelpers

/-- Closed subspace `{x ∈ ℓᵖ(ι, ℂ) | ∀ j, i ≤ j → x j = 0}` for a preordered index type `ι`. -/
noncomputable def leTruncSubspace {ι : Type*} [LE ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ι) :
    ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p) where
  toSubmodule :=
    { carrier := {x | ∀ j, i ≤ j → x j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy j hj ↦ by simp [hx j hj, hy j hj]
      smul_mem' := fun c _ hx j hj ↦ by simp [hx j hj] }
  isClosed' := by
    have hEq : {x : lp (fun _ : ι ↦ ℂ) p | ∀ j, i ≤ j → x j = 0} =
        ⋂ (j : ι) (_ : i ≤ j), (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) p j) ⁻¹' {0} := by
      ext x; simp [lp.evalCLM_apply]
    rw [hEq]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) p j).continuous

@[simp]
lemma mem_leTruncSubspace_iff {ι : Type*} [LE ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {i : ι}
    {x : lp (fun _ : ι ↦ ℂ) p} :
    x ∈ leTruncSubspace p i ↔ ∀ j, i ≤ j → x j = 0 := Iff.rfl

/-- Closed subspace `{x ∈ ℓᵖ(ι, ℂ) | ∀ j, i < j → x j = 0}` for a preordered index type `ι`. -/
noncomputable def ltTruncSubspace {ι : Type*} [LT ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ι) :
    ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p) where
  toSubmodule :=
    { carrier := {x | ∀ j, i < j → x j = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy j hj ↦ by simp [hx j hj, hy j hj]
      smul_mem' := fun c _ hx j hj ↦ by simp [hx j hj] }
  isClosed' := by
    have hEq : {x : lp (fun _ : ι ↦ ℂ) p | ∀ j, i < j → x j = 0} =
        ⋂ (j : ι) (_ : i < j), (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) p j) ⁻¹' {0} := by
      ext x; simp [lp.evalCLM_apply]
    rw [hEq]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) p j).continuous

@[simp]
lemma mem_ltTruncSubspace_iff {ι : Type*} [LT ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {i : ι}
    {x : lp (fun _ : ι ↦ ℂ) p} :
    x ∈ ltTruncSubspace p i ↔ ∀ j, i < j → x j = 0 := Iff.rfl

lemma two_le_rank_lp {ι : Type*} (hpair : ∃ i j : ι, i ≠ j) {p : ℝ≥0∞} :
    2 ≤ Module.rank ℂ (lp (fun _ : ι ↦ ℂ) p) := by
  classical
  obtain ⟨i, j, hij⟩ := hpair
  let v : Fin 2 → lp (fun _ : ι ↦ ℂ) p := ![lp.single p i (1 : ℂ), lp.single p j (1 : ℂ)]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hi := congrArg (fun x : lp (fun _ : ι ↦ ℂ) p ↦ x i) hc
    have hj := congrArg (fun x : lp (fun _ : ι ↦ ℂ) p ↦ x j) hc
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      lp.coeFn_add, lp.coeFn_smul, lp.coeFn_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hij, mul_one, mul_zero,
      add_zero, zero_add, lp.coeFn_zero, Pi.zero_apply, v] at hi hj
    fin_cases k
    · exact hi
    · exact hj
  simpa using hli.cardinal_lift_le_rank

lemma leTrunc_mono {ι : Type*} [Preorder ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Monotone (leTruncSubspace (ι := ι) p) :=
  fun _ _ hab _ hx j hbj ↦ mem_leTruncSubspace_iff.mp hx j (hab.trans hbj)

lemma ltTrunc_mono {ι : Type*} [Preorder ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Monotone (ltTruncSubspace (ι := ι) p) :=
  fun _ _ hab _ hx j hbj ↦ mem_ltTruncSubspace_iff.mp hx j (lt_of_le_of_lt hab hbj)

lemma single_mem_leTrunc_of_lt {ι : Type*} [DecidableEq ι] [Preorder ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {i j : ι} (hji : j < i) (c : ℂ) :
    lp.single p j c ∈ leTruncSubspace p i := mem_leTruncSubspace_iff.mpr fun k hik ↦ by
  have hjk : j ≠ k := (lt_of_lt_of_le hji hik).ne
  simp [hjk]

lemma single_mem_ltTrunc_of_le {ι : Type*} [DecidableEq ι] [Preorder ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {i j : ι} (hji : j ≤ i) (c : ℂ) :
    lp.single p j c ∈ ltTruncSubspace p i := mem_ltTruncSubspace_iff.mpr fun k hik ↦ by
  have hjk : j ≠ k := (lt_of_le_of_lt hji hik).ne
  simp [hjk]

lemma mem_sSup_of_forall_single {ι : Type*} [DecidableEq ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (M : ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p))
    (x : lp (fun _ : ι ↦ ℂ) p) (h : ∀ j : ι, x j ≠ 0 → lp.single p j (x j) ∈ M) :
    x ∈ M := by
  refine M.isClosed.mem_of_tendsto (lp.hasSum_single hp x) (Filter.Eventually.of_forall fun s ↦ ?_)
  refine M.sum_mem fun j _ ↦ ?_
  by_cases hj : x j = 0
  · simp [hj]
  · exact h j hj

lemma isChain_truncRange {ι : Type*} [LinearOrder ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : ι → ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p)) (hf : Monotone f) :
    IsChain (· ≤ ·) ({⊥, ⊤} ∪ Set.range f) := by
  intro A hA B hB _
  rcases hA with (rfl | rfl) | ⟨i, rfl⟩ <;> rcases hB with (rfl | rfl) | ⟨j, rfl⟩
  · exact Or.inl le_rfl
  · exact Or.inl bot_le
  · exact Or.inl bot_le
  · exact Or.inr bot_le
  · exact Or.inl le_rfl
  · exact Or.inr le_top
  · exact Or.inr bot_le
  · exact Or.inl le_top
  · rcases le_total i j with h | h
    · exact Or.inl (hf h)
    · exact Or.inr (hf h)

lemma sSup_truncRange_eq_top_of_unbounded {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (S : Set (ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p)))
    (f : ι → ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p))
    (hf : ∀ (j : ι) (c : ℂ), ∀ i : ι, j < i → lp.single p j c ∈ f i)
    (hunb : ∀ j : ι, ∃ i : ι, f i ∈ S ∧ j < i) :
    sSup S = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ mem_sSup_of_forall_single hp (sSup S) x fun j _ ↦ ?_
  obtain ⟨i, hiS, hji⟩ := hunb j
  exact le_sSup hiS (hf j (x j) i hji)

lemma sInf_truncRange_eq_bot_of_unbounded {ι : Type*} [LinearOrder ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (S : Set (ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p)))
    (f : ι → ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p))
    (hf : ∀ (x : lp (fun _ : ι ↦ ℂ) p) (i : ι), x ∈ f i → ∀ j, i < j → x j = 0)
    (hunb : ∀ j : ι, ∃ i : ι, f i ∈ S ∧ i < j) :
    sInf S = ⊥ := by
  refine le_bot_iff.mp fun x hx ↦ ClosedSubmodule.mem_bot.mpr ?_
  ext j
  obtain ⟨i, hiS, hij⟩ := hunb j
  exact hf x i (sInf_le hiS hx) j hij

lemma sSup_eq_mem_of_upper {ι : Type*} [LinearOrder ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set (ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p))}
    {f : ι → ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p)} (hf : Monotone f)
    (hS : S ⊆ {⊥, ⊤} ∪ Set.range f) (htop : ⊤ ∉ S)
    {i₀ : ι} (hi₀ : f i₀ ∈ S) (hmax : ∀ i : ι, f i ∈ S → i ≤ i₀) :
    sSup S = f i₀ := by
  refine le_antisymm (sSup_le fun K hK ↦ ?_) (le_sSup hi₀)
  rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
  · exact bot_le
  · exact absurd hK htop
  · exact hf (hmax i hK)

lemma sInf_eq_mem_of_lower {ι : Type*} [LinearOrder ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set (ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p))}
    {f : ι → ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) p)} (hf : Monotone f)
    (hS : S ⊆ {⊥, ⊤} ∪ Set.range f) (hbot : ⊥ ∉ S)
    {i₀ : ι} (hi₀ : f i₀ ∈ S) (hmin : ∀ i : ι, f i ∈ S → i₀ ≤ i) :
    sInf S = f i₀ := by
  refine le_antisymm (sInf_le hi₀) (le_sInf fun K hK ↦ ?_)
  rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
  · exact absurd hK hbot
  · exact le_top
  · exact hf (hmin i hK)

lemma exists_max_of_bddAbove_int {A : Set ℤ} (hne : A.Nonempty) (hbdd : BddAbove A) :
    ∃ n₀ ∈ A, ∀ n ∈ A, n ≤ n₀ := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨a, ha⟩ := hne
  have hfin : (A ∩ Set.Icc a B).Finite := (Set.finite_Icc a B).subset Set.inter_subset_right
  let s : Finset ℤ := hfin.toFinset
  have hsne : s.Nonempty := ⟨a, hfin.mem_toFinset.mpr ⟨ha, le_rfl, hB ha⟩⟩
  have hn₀ : s.max' hsne ∈ A ∩ Set.Icc a B := hfin.mem_toFinset.mp (Finset.max'_mem s hsne)
  refine ⟨s.max' hsne, hn₀.1, fun n hn ↦ ?_⟩
  by_cases hna : a ≤ n
  · exact Finset.le_max' s n (hfin.mem_toFinset.mpr ⟨hn, hna, hB hn⟩)
  · exact le_trans (le_of_not_ge hna) hn₀.2.1

lemma exists_min_of_bddBelow_int {A : Set ℤ} (hne : A.Nonempty) (hbdd : BddBelow A) :
    ∃ n₀ ∈ A, ∀ n ∈ A, n₀ ≤ n := by
  obtain ⟨b, hb⟩ := hbdd
  have hbdd' : BddAbove (Neg.neg '' A) :=
    ⟨-b, by rintro _ ⟨n, hn, rfl⟩; exact neg_le_neg (hb hn)⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_of_bddAbove_int (hne.image _) hbdd'
  obtain ⟨n₀, hn₀, rfl⟩ := hm
  refine ⟨n₀, hn₀, fun n hn ↦ ?_⟩
  have h := hmax (-n) ⟨n, hn, rfl⟩
  linarith

end OrderLpHelpers

section L1IntCounterexample

/-- Bilateral coordinate nest on `lp (fun _ : ℤ ↦ ℂ) 1` with subspaces
`M n = {x | ∀ k, n ≤ k → x k = 0}`. -/
noncomputable def l1IntNest : Set (ClosedSubmodule ℂ (lp (fun _ : ℤ ↦ ℂ) 1)) :=
  {⊥, ⊤} ∪ Set.range (leTruncSubspace (ι := ℤ) 1)

lemma l1IntNest_def :
    l1IntNest = ({⊥, ⊤} ∪ Set.range (leTruncSubspace (ι := ℤ) 1) :
      Set (ClosedSubmodule ℂ (lp (fun _ : ℤ ↦ ℂ) 1))) := by
  unfold l1IntNest
  rfl

@[simp]
lemma mem_l1IntNest_iff {M : ClosedSubmodule ℂ (lp (fun _ : ℤ ↦ ℂ) 1)} :
    M ∈ l1IntNest ↔ M = ⊥ ∨ M = ⊤ ∨ ∃ n : ℤ, leTruncSubspace 1 n = M := by
  rw [l1IntNest_def]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, or_assoc]

private lemma l1Int_trunc_strictMono : StrictMono (leTruncSubspace (ι := ℤ) 1) := by
  intro m n hmn
  refine lt_of_le_of_ne (leTrunc_mono hmn.le) fun heq ↦ ?_
  have h1 : lp.single (1 : ℝ≥0∞) m (1 : ℂ) ∈ leTruncSubspace 1 n := by
    rw [mem_leTruncSubspace_iff]
    intro k hnk
    have : m ≠ k := (lt_of_lt_of_le hmn hnk).ne
    simp [this]
  have h2 : lp.single (1 : ℝ≥0∞) m (1 : ℂ) ∉ leTruncSubspace 1 m := fun hmem' ↦ by
    have h0 := mem_leTruncSubspace_iff.mp hmem' m le_rfl
    simp at h0
  exact h2 (heq ▸ h1)

private lemma l1Int_trunc_bot_lt (n : ℤ) : ⊥ < leTruncSubspace (ι := ℤ) 1 n := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : lp.single (1 : ℝ≥0∞) (n - 1) (1 : ℂ) ∈ leTruncSubspace 1 n :=
    single_mem_leTrunc_of_lt (sub_one_lt n) 1
  rw [← h, ClosedSubmodule.mem_bot] at hmem
  have h0 := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 1 ↦ x (n - 1)) hmem
  simp at h0

private lemma l1Int_trunc_lt_top (n : ℤ) : leTruncSubspace (ι := ℤ) 1 n < ⊤ := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hmem : lp.single (1 : ℝ≥0∞) n (1 : ℂ) ∈ leTruncSubspace 1 n := by
    rw [h]; trivial
  have h0 := mem_leTruncSubspace_iff.mp hmem n le_rfl
  simp at h0

private lemma isNest_l1IntNest : BanachNest.IsNest l1IntNest := by
  rw [BanachNest.isNest_iff]
  refine ⟨by simp [l1IntNest], by simp [l1IntNest], fun S hS ↦ ?_, fun S hS ↦ ?_,
    isChain_truncRange _ leTrunc_mono⟩
  · by_cases htop : (⊤ : ClosedSubmodule ℂ (lp (fun _ : ℤ ↦ ℂ) 1)) ∈ S
    · exact Or.inl (Or.inr (top_le_iff.mp (le_sSup htop)))
    · let A : Set ℤ := {n : ℤ | leTruncSubspace 1 n ∈ S}
      by_cases hne : A.Nonempty
      · by_cases hbdd : BddAbove A
        · obtain ⟨n₀, hn₀, hmax⟩ := exists_max_of_bddAbove_int hne hbdd
          exact Or.inr ⟨n₀, (sSup_eq_mem_of_upper leTrunc_mono hS htop hn₀ hmax).symm⟩
        · rw [not_bddAbove_iff] at hbdd
          have htop_eq : sSup S = ⊤ := sSup_truncRange_eq_top_of_unbounded (p := 1)
            (by norm_num) S (leTruncSubspace 1)
            (fun j c i hji ↦ single_mem_leTrunc_of_lt hji c) hbdd
          exact Or.inl (Or.inr htop_eq)
      · have hle : sSup S ≤ ⊥ := sSup_le fun K hK ↦ by
          rcases hS hK with (rfl | rfl) | ⟨n, rfl⟩
          · exact le_rfl
          · exact absurd hK htop
          · exact absurd ⟨n, hK⟩ hne
        exact Or.inl (Or.inl (le_bot_iff.mp hle))
  · by_cases hbot : (⊥ : ClosedSubmodule ℂ (lp (fun _ : ℤ ↦ ℂ) 1)) ∈ S
    · exact Or.inl (Or.inl (le_bot_iff.mp (sInf_le hbot)))
    · let A : Set ℤ := {n : ℤ | leTruncSubspace 1 n ∈ S}
      by_cases hne : A.Nonempty
      · by_cases hbdd : BddBelow A
        · obtain ⟨n₀, hn₀, hmin⟩ := exists_min_of_bddBelow_int hne hbdd
          exact Or.inr ⟨n₀, (sInf_eq_mem_of_lower leTrunc_mono hS hbot hn₀ hmin).symm⟩
        · rw [not_bddBelow_iff] at hbdd
          have hbot_eq : sInf S = ⊥ := sInf_truncRange_eq_bot_of_unbounded S (leTruncSubspace 1)
            (fun x i hx j hij ↦ mem_leTruncSubspace_iff.mp hx j hij.le) hbdd
          exact Or.inl (Or.inl hbot_eq)
      · have hle : ⊤ ≤ sInf S := le_sInf fun K hK ↦ by
          rcases hS hK with (rfl | rfl) | ⟨n, rfl⟩
          · exact absurd hK hbot
          · exact le_rfl
          · exact absurd ⟨n, hK⟩ hne
        exact Or.inl (Or.inr (top_le_iff.mp hle))

private lemma predSubspace_top_l1IntNest : BanachNest.predSubspace l1IntNest ⊤ = ⊤ := by
  rw [BanachNest.predSubspace_def]
  exact sSup_truncRange_eq_top_of_unbounded (p := 1) (by norm_num)
    {M ∈ l1IntNest | M < ⊤} (leTruncSubspace 1)
    (fun j c i hji ↦ single_mem_leTrunc_of_lt hji c)
    fun j ↦ ⟨j + 1, ⟨Or.inr ⟨j + 1, rfl⟩, l1Int_trunc_lt_top (j + 1)⟩, lt_add_one j⟩

private lemma succSubspace_bot_l1IntNest : BanachNest.succSubspace l1IntNest ⊥ = ⊥ := by
  rw [BanachNest.succSubspace_def]
  exact sInf_truncRange_eq_bot_of_unbounded {M ∈ l1IntNest | ⊥ < M} (leTruncSubspace 1)
    (fun x i hx j hij ↦ mem_leTruncSubspace_iff.mp hx j hij.le)
    fun j ↦ ⟨j - 1, ⟨Or.inr ⟨j - 1, rfl⟩, l1Int_trunc_bot_lt (j - 1)⟩, sub_one_lt j⟩

private noncomputable def l1SumFunctional : StrongDual ℂ (lp (fun _ : ℤ ↦ ℂ) 1) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' k : ℤ, x k
      map_add' := fun x y ↦ by
        have hx : Summable (fun k : ℤ ↦ x k) :=
          Summable.of_norm (lp.hasSum_norm_one x).summable
        have hy : Summable (fun k : ℤ ↦ y k) :=
          Summable.of_norm (lp.hasSum_norm_one y).summable
        exact hx.tsum_add hy
      map_smul' := fun c x ↦ tsum_mul_left }
    1
    fun x ↦ by
      rw [one_mul]
      calc ‖∑' k : ℤ, x k‖ ≤ ∑' k : ℤ, ‖x k‖ :=
            norm_tsum_le_tsum_norm (lp.hasSum_norm_one x).summable
        _ = ‖x‖ := (lp.hasSum_norm_one x).tsum_eq

private lemma not_dense_rightAnnihilatorSubspace_l1Int :
    ¬ Dense (BanachNest.rightAnnihilatorSubspace l1IntNest :
      Set (StrongDual ℂ (lp (fun _ : ℤ ↦ ℂ) 1))) := by
  intro hd
  have hmem := Metric.mem_closure_iff.mp (hd l1SumFunctional) (1 : ℝ) zero_lt_one
  obtain ⟨g, hg, hdist⟩ := hmem
  have hnontriv : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 1) :=
    nontrivial_of_two_le_rank (two_le_rank_lp ⟨(0 : ℤ), 1, by decide⟩)
  obtain ⟨N, hN, hN0, hgN⟩ :=
    (BanachNest.mem_rightAnnihilatorSubspace_iff isNest_l1IntNest).mp hg
  have hk_ex : ∃ k : ℤ, g (lp.single (1 : ℝ≥0∞) k (1 : ℂ)) = 0 := by
    rcases hN with (rfl | rfl) | ⟨n, rfl⟩
    · exact absurd rfl hN0
    · rw [predSubspace_top_l1IntNest, BanachNest.dualAnnihilator_top] at hgN
      have hg0 : g = 0 := ClosedSubmodule.mem_bot.mp hgN
      exact ⟨0, by rw [hg0, zero_apply]⟩
    · refine ⟨n - 2, BanachNest.mem_dualAnnihilator_iff.mp hgN _ ?_⟩
      have hle : leTruncSubspace (ι := ℤ) 1 (n - 1) ≤
          BanachNest.predSubspace l1IntNest (leTruncSubspace 1 n) := by
        rw [BanachNest.predSubspace_def]
        exact le_sSup ⟨Or.inr ⟨n - 1, rfl⟩, l1Int_trunc_strictMono (sub_one_lt n)⟩
      exact hle (single_mem_leTrunc_of_lt (by omega : n - 2 < n - 1) 1)
  obtain ⟨k, hk⟩ := hk_ex
  let ek : lp (fun _ : ℤ ↦ ℂ) 1 := lp.single (1 : ℝ≥0∞) k (1 : ℂ)
  have hnorm1 : ‖ek‖ = 1 := by
    dsimp only [ek]
    rw [lp.norm_single (by norm_num)]; simp
  have hval : (l1SumFunctional - g) ek = 1 := by
    have hsum1 : l1SumFunctional ek = 1 := by
      change ∑' j : ℤ, ek j = 1
      rw [tsum_eq_single k]
      · simp [ek]
      · intro j hj; simp [ek, hj]
    have hk' : g ek = 0 := hk
    simp only [sub_apply, hsum1, hk', sub_zero]
  have hle : 1 ≤ ‖l1SumFunctional - g‖ := by
    calc (1 : ℝ) = ‖(l1SumFunctional - g) ek‖ := by rw [hval, norm_one]
      _ ≤ ‖l1SumFunctional - g‖ * ‖ek‖ := (l1SumFunctional - g).le_opNorm _
      _ = ‖l1SumFunctional - g‖ := by rw [hnorm1, mul_one]
  rw [dist_eq_norm] at hdist
  linarith

/-- **Section 2 & Lemma 2.4 Erratum 1** (`main.tex:191-192,486-487`): the bilateral coordinate
nest `l1IntNest` on `ℓ¹(ℤ)` satisfies `X₋ = X` and `{0}₊ = {0}`, yet `𝒟₂(𝒩)` is not
norm-dense in `X*`. -/
theorem errata_rightAnnihilatorSubspace_not_dense_l1_int :
    BanachNest.IsNest l1IntNest ∧
      2 ≤ Module.rank ℂ (lp (fun _ : ℤ ↦ ℂ) 1) ∧
      BanachNest.predSubspace l1IntNest ⊤ = ⊤ ∧
      BanachNest.succSubspace l1IntNest ⊥ = ⊥ ∧
      ¬ Dense (BanachNest.rightAnnihilatorSubspace l1IntNest :
        Set (StrongDual ℂ (lp (fun _ : ℤ ↦ ℂ) 1))) :=
  ⟨isNest_l1IntNest, two_le_rank_lp ⟨(0 : ℤ), 1, by decide⟩,
    predSubspace_top_l1IntNest, succSubspace_bot_l1IntNest,
    not_dense_rightAnnihilatorSubspace_l1Int⟩

end L1IntCounterexample

end Papers.arxiv_1311_5276
