module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Existence of equilibrium
   for an abstract economy with private information and a countable space of actions",
   arXiv:1304.0375, https://arxiv.org/abs/1304.0375. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bollobás–Varopoulos Measurable Representation on Atomless Probability Spaces

This module proves the finite and countable Bollobás–Varopoulos measurable representation theorems
on atomless probability spaces (B. Bollobás and N. T. Varopoulos, *Representation of systems of
measurable sets*, Math. Proc. Cambridge Philos. Soc. **78** (1975), 323–325; H. Yu and Z. Zhang,
*Pure strategy equilibria in games with countable actions*, J. Math. Econom. **43** (2007),
192–200), which underlie Lemmas 3–5 of Monica Patriche, *Existence of equilibrium for an abstract
economy with private information and a countable space of actions* (`arXiv:1304.0375`).

## Main declarations

- `Papers.«arxiv-1304.0375».exists_fin_disjoint_subset_measure_eq`: finite Bollobás–Varopoulos
  theorem on an atomless finite measure space.
- `Papers.«arxiv-1304.0375».exists_nat_disjoint_subset_measure_eq`: countable Bollobás–Varopoulos
  theorem on an atomless probability space.
-/

@[expose] public section

namespace Papers.arxiv_1304_0375

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section FiniteBollobasVaropoulos

/-- Integer bipartite capacity realization via Hall's Marriage Theorem: if `p : Fin N → ℕ` and
`q : α → ℕ` satisfy `∑ k ∈ J, p k ≤ ∑ σ ∈ J.biUnion nbr, q σ` for every `J : Finset (Fin N)`,
then there exist integers `m : Fin N → α → ℕ` supported on `σ ∈ nbr k` with row sums `p k` and
column sums `≤ q σ`. -/
private lemma exists_nat_bipartite_flow {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (nbr : Fin N → Finset α) (p : Fin N → ℕ) (q : α → ℕ)
    (hhall : ∀ J : Finset (Fin N), ∑ k ∈ J, p k ≤ ∑ σ ∈ J.biUnion nbr, q σ) :
    ∃ m : Fin N → α → ℕ,
      (∀ k σ, m k σ ≠ 0 → σ ∈ nbr k) ∧
      (∀ k, ∑ σ : α, m k σ = p k) ∧
      (∀ σ, ∑ k : Fin N, m k σ ≤ q σ) := by
  classical
  let L := Σ k : Fin N, Fin (p k)
  let R := Σ σ : α, Fin (q σ)
  let embL (k : Fin N) : Fin (p k) ↪ L :=
    ⟨fun r ↦ ⟨k, r⟩, fun a b h ↦ by cases h; rfl⟩
  let embR (σ : α) : Fin (q σ) ↪ R :=
    ⟨fun r ↦ ⟨σ, r⟩, fun a b h ↦ by cases h; rfl⟩
  let adj : L → Finset R := fun x ↦
    (nbr x.1).biUnion fun σ ↦ (Finset.univ : Finset (Fin (q σ))).map (embR σ)
  have hhall_LR : ∀ S : Finset L, S.card ≤ (S.biUnion adj).card := by
    intro S
    let J : Finset (Fin N) := S.image Sigma.fst
    have hS_sub : S ⊆ J.biUnion fun k ↦ (Finset.univ : Finset (Fin (p k))).map (embL k) := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨x.1, Finset.mem_image_of_mem _ hx, ?_⟩
      exact Finset.mem_map.mpr ⟨x.2, Finset.mem_univ _, rfl⟩
    have hcard_S : S.card ≤ ∑ k ∈ J, p k := by
      calc S.card
          ≤ (J.biUnion fun k ↦
              (Finset.univ : Finset (Fin (p k))).map (embL k)).card := Finset.card_le_card hS_sub
        _ = ∑ k ∈ J, ((Finset.univ : Finset (Fin (p k))).map (embL k)).card := by
            refine Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr ?_
            intro y hy₁ hy₂
            rcases Finset.mem_map.mp hy₁ with ⟨r₁, _, rfl⟩
            rcases Finset.mem_map.mp hy₂ with ⟨r₂, _, h⟩
            exact hne.symm (congrArg Sigma.fst h)
        _ = ∑ k ∈ J, p k := by simp
    have hR_sub : ((J.biUnion nbr).biUnion fun σ ↦
        (Finset.univ : Finset (Fin (q σ))).map (embR σ)) ⊆ S.biUnion adj := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨σ, hσJ, hyσ⟩
      rcases Finset.mem_biUnion.mp hσJ with ⟨k, hkJ, hσk⟩
      rcases Finset.mem_image.mp hkJ with ⟨x, hxS, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨x, hxS, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨σ, hσk, hyσ⟩
    have hcard_R : ∑ σ ∈ J.biUnion nbr, q σ ≤ (S.biUnion adj).card := by
      calc ∑ σ ∈ J.biUnion nbr, q σ
          = ((J.biUnion nbr).biUnion fun σ ↦
              (Finset.univ : Finset (Fin (q σ))).map (embR σ)).card := by
            symm
            calc ((J.biUnion nbr).biUnion fun σ ↦
                  (Finset.univ : Finset (Fin (q σ))).map (embR σ)).card
                = ∑ σ ∈ J.biUnion nbr,
                    ((Finset.univ : Finset (Fin (q σ))).map (embR σ)).card := by
                  refine Finset.card_biUnion fun σ₁ _ σ₂ _ hne ↦ Finset.disjoint_left.mpr ?_
                  intro y hy₁ hy₂
                  rcases Finset.mem_map.mp hy₁ with ⟨r₁, _, rfl⟩
                  rcases Finset.mem_map.mp hy₂ with ⟨r₂, _, h⟩
                  exact hne.symm (congrArg Sigma.fst h)
              _ = ∑ σ ∈ J.biUnion nbr, q σ := by simp
        _ ≤ (S.biUnion adj).card := Finset.card_le_card hR_sub
    exact hcard_S.trans ((hhall J).trans hcard_R)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective adj).mp hhall_LR
  refine ⟨fun k σ ↦ ((Finset.univ : Finset (Fin (p k))).filter
      fun i ↦ (f ⟨k, i⟩).1 = σ).card, ?_, ?_, ?_⟩
  · intro k σ hne
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hi
    have hmem := Finset.mem_biUnion.mp (hf_mem ⟨k, i⟩)
    rcases hmem with ⟨σ', hσ'k, hmem'⟩
    rcases Finset.mem_map.mp hmem' with ⟨r, _, hr⟩
    have hσσ' : σ' = σ := (congrArg Sigma.fst hr).trans hi.2
    exact hσσ' ▸ hσ'k
  · intro k
    have hpart : ∀ i ∈ (Finset.univ : Finset (Fin (p k))),
        (f ⟨k, i⟩).1 ∈ (Finset.univ : Finset α) := fun _ _ ↦ Finset.mem_univ _
    have hsum := Finset.card_eq_sum_card_fiberwise hpart
    simpa using hsum.symm
  · intro σ
    let injMap : {x : L // (f x).1 = σ} → Fin (q σ) := fun x ↦ by
      rw [← x.2]
      exact (f x.1).2
    have hinj : Function.Injective injMap := by
      intro x₁ x₂ h
      have h1 : f x₁.1 = f x₂.1 := by
        apply Sigma.ext (x₁.2.trans x₂.2.symm)
        have hx₁ := x₁.2
        have hx₂ := x₂.2
        rcases hf₁ : f x₁.1 with ⟨σ₁, r₁⟩
        rcases hf₂ : f x₂.1 with ⟨σ₂, r₂⟩
        rw [hf₁] at hx₁
        rw [hf₂] at hx₂
        dsimp at hx₁ hx₂
        subst σ₁; subst σ₂
        have hheq : injMap x₁ ≍ injMap x₂ := heq_of_eq h
        have h1' : (f ↑x₁).2 ≍ injMap x₁ := by dsimp [injMap]; exact (cast_heq _ _).symm
        have h2' : (f ↑x₂).2 ≍ injMap x₂ := by dsimp [injMap]; exact (cast_heq _ _).symm
        have h3 := (h1'.trans hheq).trans h2'.symm
        rwa [hf₁, hf₂] at h3
      exact Subtype.ext (hf_inj h1)
    calc ∑ k : Fin N, ((Finset.univ : Finset (Fin (p k))).filter fun i ↦ (f ⟨k, i⟩).1 = σ).card
        = ((Finset.univ : Finset (Fin N)).biUnion fun k ↦
            ((Finset.univ : Finset (Fin (p k))).filter fun i ↦ (f ⟨k, i⟩).1 = σ).map
              (embL k)).card := by
          symm
          calc ((Finset.univ : Finset (Fin N)).biUnion fun k ↦
                ((Finset.univ : Finset (Fin (p k))).filter fun i ↦ (f ⟨k, i⟩).1 = σ).map
                  (embL k)).card
              = ∑ k : Fin N, (((Finset.univ : Finset (Fin (p k))).filter
                    fun i ↦ (f ⟨k, i⟩).1 = σ).map (embL k)).card := by
                refine Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr ?_
                intro y hy₁ hy₂
                rcases Finset.mem_map.mp hy₁ with ⟨i₁, _, rfl⟩
                rcases Finset.mem_map.mp hy₂ with ⟨i₂, _, h⟩
                exact hne.symm (congrArg Sigma.fst h)
            _ = ∑ k : Fin N, ((Finset.univ : Finset (Fin (p k))).filter
                  fun i ↦ (f ⟨k, i⟩).1 = σ).card := by simp
      _ ≤ ((Finset.univ : Finset L).filter fun x ↦ (f x).1 = σ).card := by
          refine Finset.card_le_card fun x hx ↦ ?_
          rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
          rcases Finset.mem_map.mp hxk with ⟨i, hi, rfl⟩
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩
      _ = Fintype.card {x : L // (f x).1 = σ} := by
          rw [Fintype.card_subtype]
      _ ≤ Fintype.card (Fin (q σ)) := Fintype.card_le_of_injective injMap hinj
      _ = q σ := by simp

private lemma tendsto_finset_sum_univ {α M : Type*} [Fintype α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {f : ℕ → α → M} {g : α → M}
    (hf : ∀ a : α, Tendsto (fun n ↦ f n a) atTop (𝓝 (g a))) :
    Tendsto (fun n ↦ ∑ a : α, f n a) atTop (𝓝 (∑ a : α, g a)) := by
  classical
  have h : ∀ s : Finset α, Tendsto (fun n ↦ ∑ a ∈ s, f n a) atTop (𝓝 (∑ a ∈ s, g a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

/-- Real bipartite capacity realization by rational approximation and finite-dimensional
compactness: if `w : Fin N → ℝ≥0` and `c : α → ℝ≥0` satisfy
`∑ k ∈ J, w k ≤ ∑ σ ∈ J.biUnion nbr, c σ` for every `J : Finset (Fin N)`, then there exist
`x : Fin N → α → ℝ≥0` supported on `σ ∈ nbr k` with row sums `w k` and column sums `≤ c σ`. -/
private lemma exists_nnreal_bipartite_flow {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (nbr : Fin N → Finset α) (w : Fin N → ℝ≥0) (c : α → ℝ≥0)
    (hhall : ∀ J : Finset (Fin N), ∑ k ∈ J, w k ≤ ∑ σ ∈ J.biUnion nbr, c σ) :
    ∃ x : Fin N → α → ℝ≥0,
      (∀ k σ, x k σ ≠ 0 → σ ∈ nbr k) ∧
      (∀ k, ∑ σ : α, x k σ = w k) ∧
      (∀ σ, ∑ k : Fin N, x k σ ≤ c σ) := by
  classical
  have hstep : ∀ n : ℕ, ∃ x : Fin N → α → ℝ≥0,
      (∀ k σ, x k σ ≠ 0 → σ ∈ nbr k) ∧
      (∀ k σ, x k σ ≤ w k) ∧
      (∀ k, ∑ σ : α, x k σ = (Nat.floor ((n + 1 : ℝ) * (w k : ℝ)) : ℝ≥0) / (n + 1 : ℝ≥0)) ∧
      (∀ σ, ∑ k : Fin N, x k σ ≤ (Nat.ceil ((n + 1 : ℝ) * (c σ : ℝ)) : ℝ≥0) / (n + 1 : ℝ≥0)) := by
    intro n
    let M : ℝ := (n + 1 : ℝ)
    have hM_pos : 0 < M := by positivity
    let p : Fin N → ℕ := fun k ↦ Nat.floor (M * (w k : ℝ))
    let q : α → ℕ := fun σ ↦ Nat.ceil (M * (c σ : ℝ))
    have hhall_nat : ∀ J : Finset (Fin N), ∑ k ∈ J, p k ≤ ∑ σ ∈ J.biUnion nbr, q σ := by
      intro J
      rw [← Nat.cast_le (α := ℝ), Nat.cast_sum, Nat.cast_sum]
      calc (∑ k ∈ J, (p k : ℝ))
          ≤ ∑ k ∈ J, M * (w k : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ Nat.floor_le (by positivity)
        _ = M * (∑ k ∈ J, (w k : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ M * (∑ σ ∈ J.biUnion nbr, (c σ : ℝ)) := by
            gcongr
            exact_mod_cast hhall J
        _ = ∑ σ ∈ J.biUnion nbr, M * (c σ : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ σ ∈ J.biUnion nbr, (q σ : ℝ) :=
            Finset.sum_le_sum fun σ _ ↦ Nat.le_ceil _
    obtain ⟨m, hm_supp, hm_row, hm_col⟩ := exists_nat_bipartite_flow nbr p q hhall_nat
    let x : Fin N → α → ℝ≥0 := fun k σ ↦ (m k σ : ℝ≥0) / (n + 1 : ℝ≥0)
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro k σ hne
      apply hm_supp k σ
      intro h0
      apply hne
      simp [x, h0]
    · intro k σ
      have hm_le : m k σ ≤ p k := by
        rw [← hm_row k]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ σ)
      have hm_le' : (m k σ : ℝ) ≤ M * (w k : ℝ) :=
        (Nat.cast_le.mpr hm_le).trans (Nat.floor_le (by positivity))
      rw [← NNReal.coe_le_coe]
      dsimp [x]
      push_cast
      rw [div_le_iff₀ (by positivity)]
      simpa [M, mul_comm] using hm_le'
    · intro k
      dsimp [x, p]
      rw [← Finset.sum_div, ← Nat.cast_sum, hm_row k]
    · intro σ
      dsimp [x, q]
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hm_col σ)) (by positivity)
  choose seq hseq_supp hseq_bound hseq_row hseq_col using hstep
  let W : ℝ≥0 := ∑ k : Fin N, w k
  have hmem_box : ∀ n : ℕ, (fun pair : Fin N × α ↦ seq n pair.1 pair.2) ∈
      Set.univ.pi (fun _ : Fin N × α ↦ Set.Icc (0 : ℝ≥0) W) := by
    intro n pair _
    refine ⟨zero_le, (hseq_bound n pair.1 pair.2).trans ?_⟩
    exact Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ pair.1)
  have hbox_cpt : IsCompact (Set.univ.pi (fun _ : Fin N × α ↦ Set.Icc (0 : ℝ≥0) W)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨lim, hlim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    hbox_cpt.tendsto_subseq hmem_box
  have hlim_coord : ∀ k σ, Tendsto (fun r ↦ seq (φ r) k σ) atTop (𝓝 (lim (k, σ))) :=
    fun k σ ↦ (continuous_apply (k, σ)).continuousAt.tendsto.comp hφ_tendsto
  have hfloor_lim : ∀ k : Fin N,
      Tendsto (fun n : ℕ ↦ (Nat.floor ((n + 1 : ℝ) * (w k : ℝ)) : ℝ≥0) / (n + 1 : ℝ≥0))
        atTop (𝓝 (w k)) := by
    intro k
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun n : ℕ ↦ ((Nat.floor ((n + 1 : ℝ) * (w k : ℝ)) : ℝ) / (n + 1 : ℝ)))
        atTop (𝓝 (w k : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ (w k : ℝ) - 1 / (n + 1 : ℝ))
        (h := fun _ ↦ (w k : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · simpa using (tendsto_const_nhds (x := (w k : ℝ))).sub
          tendsto_one_div_add_atTop_nhds_zero_nat
      · intro n
        have hpos : (0 : ℝ) < n + 1 := by positivity
        dsimp only
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos, mul_comm]
        exact le_of_lt (Nat.lt_floor_add_one _)
      · intro n
        have hpos : (0 : ℝ) < n + 1 := by positivity
        dsimp only
        rw [div_le_iff₀ hpos, mul_comm]
        exact Nat.floor_le (by positivity)
    simpa [NNReal.coe_div, NNReal.coe_natCast] using h1
  have hceil_lim : ∀ σ : α,
      Tendsto (fun n : ℕ ↦ (Nat.ceil ((n + 1 : ℝ) * (c σ : ℝ)) : ℝ≥0) / (n + 1 : ℝ≥0))
        atTop (𝓝 (c σ)) := by
    intro σ
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun n : ℕ ↦ ((Nat.ceil ((n + 1 : ℝ) * (c σ : ℝ)) : ℝ) / (n + 1 : ℝ)))
        atTop (𝓝 (c σ : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ ↦ (c σ : ℝ))
        (h := fun n : ℕ ↦ (c σ : ℝ) + 1 / (n + 1 : ℝ)) tendsto_const_nhds ?_ ?_ ?_
      · simpa using (tendsto_const_nhds (x := (c σ : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
      · intro n
        have hpos : (0 : ℝ) < n + 1 := by positivity
        dsimp only
        rw [le_div_iff₀ hpos, mul_comm]
        exact Nat.le_ceil _
      · intro n
        have hpos : (0 : ℝ) < n + 1 := by positivity
        dsimp only
        have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) * (c σ : ℝ))
        calc (Nat.ceil ((n + 1 : ℝ) * (c σ : ℝ)) : ℝ) / (n + 1 : ℝ)
            ≤ ((c σ : ℝ) * (n + 1 : ℝ) + 1) / (n + 1 : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hpos.le
              linarith [mul_comm (c σ : ℝ) (n + 1 : ℝ)]
          _ = (c σ : ℝ) + 1 / (n + 1 : ℝ) := by
              rw [add_div, mul_div_cancel_right₀ _ hpos.ne']
    simpa [NNReal.coe_div, NNReal.coe_natCast] using h1
  refine ⟨fun k σ ↦ lim (k, σ), ?_, ?_, ?_⟩
  · intro k σ hne
    by_contra hnot
    have h0 : (fun r ↦ seq (φ r) k σ) = fun _ ↦ 0 := by
      ext r
      by_contra hr0
      exact hnot (hseq_supp (φ r) k σ (NNReal.coe_ne_zero.mp hr0))
    have hlim0 : lim (k, σ) = 0 :=
      tendsto_nhds_unique (hlim_coord k σ) (h0 ▸ tendsto_const_nhds)
    exact hne hlim0
  · intro k
    have hsum1 : Tendsto (fun r ↦ ∑ σ : α, seq (φ r) k σ) atTop (𝓝 (∑ σ : α, lim (k, σ))) :=
      tendsto_finset_sum_univ fun σ ↦ hlim_coord k σ
    have hsum2 : Tendsto (fun r ↦ ∑ σ : α, seq (φ r) k σ) atTop (𝓝 (w k)) := by
      have heq : (fun r ↦ ∑ σ : α, seq (φ r) k σ) =
          fun r ↦ (Nat.floor ((φ r + 1 : ℝ) * (w k : ℝ)) : ℝ≥0) / (φ r + 1 : ℝ≥0) :=
        funext fun r ↦ hseq_row (φ r) k
      rw [heq]
      exact (hfloor_lim k).comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique hsum1 hsum2
  · intro σ
    have hsum1 : Tendsto (fun r ↦ ∑ k : Fin N, seq (φ r) k σ) atTop
        (𝓝 (∑ k : Fin N, lim (k, σ))) :=
      tendsto_finset_sum_univ fun k ↦ hlim_coord k σ
    have hbound_r : ∀ r : ℕ, ∑ k : Fin N, seq (φ r) k σ ≤
        (Nat.ceil ((φ r + 1 : ℝ) * (c σ : ℝ)) : ℝ≥0) / (φ r + 1 : ℝ≥0) :=
      fun r ↦ hseq_col (φ r) σ
    exact le_of_tendsto_of_tendsto' hsum1 ((hceil_lim σ).comp hφ_mono.tendsto_atTop) hbound_r

/-- **Finite Bollobás–Varopoulos theorem**: on an atomless finite measure space $(T, \mathcal{T},
\lambda)$, any finite family of measurable sets $E_0, \dots, E_{N-1} \subseteq T$ and weights
$w_0, \dots, w_{N-1} \in \mathbb{R}_{\ge 0}$ satisfying
$\sum_{k \in J} w_k \le \lambda(\bigcup_{k \in J} E_k)$ for all $J \subseteq \mathrm{Fin}\, N$
admits pairwise disjoint measurable subsets $B_k \subseteq E_k$ with $\lambda(B_k) = w_k$. -/
theorem exists_fin_disjoint_subset_measure_eq {T : Type*} [MeasurableSpace T]
    {lam : Measure T} [IsFiniteMeasure lam] [IsAtomless lam]
    (N : ℕ) (E : Fin N → Set T) (hE : ∀ k : Fin N, MeasurableSet (E k))
    (w : Fin N → ℝ≥0∞)
    (hhall : ∀ J : Finset (Fin N), ∑ k ∈ J, w k ≤ lam (⋃ k ∈ J, E k)) :
    ∃ B : Fin N → Set T, (∀ k : Fin N, MeasurableSet (B k)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) ∧
      (∀ k : Fin N, B k ⊆ E k) ∧ ∀ k : Fin N, lam (B k) = w k := by
  classical
  let α := Fin N → Bool
  let atom : α → Set T := fun σ ↦
    (⋂ (k : Fin N) (_ : σ k = true), E k) ∩ (⋂ (k : Fin N) (_ : σ k = false), (E k)ᶜ)
  have hatom_meas : ∀ σ : α, MeasurableSet (atom σ) := fun σ ↦
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ hE k).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ (hE k).compl)
  have hatom_disj : Pairwise (fun σ₁ σ₂ ↦ Disjoint (atom σ₁) (atom σ₂)) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    apply hne
    ext k
    rcases ht₁ with ⟨ht₁_t, ht₁_f⟩
    rcases ht₂ with ⟨ht₂_t, ht₂_f⟩
    cases h1 : σ₁ k <;> cases h2 : σ₂ k
    · rfl
    · exact absurd (Set.mem_iInter₂.mp ht₂_t k h2) (Set.mem_iInter₂.mp ht₁_f k h1)
    · exact absurd (Set.mem_iInter₂.mp ht₁_t k h1) (Set.mem_iInter₂.mp ht₂_f k h2)
    · rfl
  let nbr : Fin N → Finset α := fun k ↦ Finset.univ.filter fun σ : α ↦ σ k = true
  have hunion_eq : ∀ J : Finset (Fin N),
      (⋃ k ∈ J, E k) = ⋃ σ ∈ J.biUnion nbr, atom σ := by
    intro J
    ext t
    simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, nbr, atom, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨k, hkJ, htk⟩
      classical
      let σ : α := fun j ↦ decide (t ∈ E j)
      refine ⟨σ, ⟨k, hkJ, decide_eq_true htk⟩, ?_, ?_⟩
      · intro j hj
        exact of_decide_eq_true hj
      · intro j hj
        exact of_decide_eq_false hj
    · rintro ⟨σ, ⟨k, hkJ, hσk⟩, ht_t, _⟩
      exact ⟨k, hkJ, ht_t k hσk⟩
  have hw_fin : ∀ k : Fin N, w k ≠ ∞ := by
    intro k
    have h1 := hhall {k}
    simp only [Finset.sum_singleton, Finset.mem_singleton, Set.iUnion_iUnion_eq_left] at h1
    exact (h1.trans_lt (measure_lt_top lam (E k))).ne
  let w' : Fin N → ℝ≥0 := fun k ↦ (w k).toNNReal
  let c' : α → ℝ≥0 := fun σ ↦ (lam (atom σ)).toNNReal
  have hw'_coe : ∀ k, (w' k : ℝ≥0∞) = w k := fun k ↦ ENNReal.coe_toNNReal (hw_fin k)
  have hc'_coe : ∀ σ, (c' σ : ℝ≥0∞) = lam (atom σ) :=
    fun σ ↦ ENNReal.coe_toNNReal (measure_lt_top lam (atom σ)).ne
  have hhall' : ∀ J : Finset (Fin N), ∑ k ∈ J, w' k ≤ ∑ σ ∈ J.biUnion nbr, c' σ := by
    intro J
    rw [← ENNReal.coe_le_coe]
    push_cast
    simp_rw [hw'_coe, hc'_coe]
    calc ∑ k ∈ J, w k
        ≤ lam (⋃ k ∈ J, E k) := hhall J
      _ = lam (⋃ σ ∈ J.biUnion nbr, atom σ) := by rw [hunion_eq J]
      _ = ∑ σ ∈ J.biUnion nbr, lam (atom σ) :=
          measure_biUnion_finset (fun σ₁ _ σ₂ _ hne ↦ hatom_disj hne)
            fun σ _ ↦ hatom_meas σ
  obtain ⟨x, hx_supp, hx_row, hx_col⟩ := exists_nnreal_bipartite_flow nbr w' c' hhall'
  have hsplit_atom : ∀ σ : α, ∃ P : Fin N → Set T,
      (∀ k : Fin N, MeasurableSet (P k)) ∧ Pairwise (fun k₁ k₂ ↦ Disjoint (P k₁) (P k₂)) ∧
      (∀ k : Fin N, P k ⊆ atom σ) ∧ ∀ k : Fin N, lam (P k) = (x k σ : ℝ≥0∞) := by
    intro σ
    let rem : ℝ≥0∞ := lam (atom σ) - ∑ k : Fin N, (x k σ : ℝ≥0∞)
    have hsum_le : ∑ k : Fin N, (x k σ : ℝ≥0∞) ≤ lam (atom σ) := by
      rw [← hc'_coe σ]
      exact_mod_cast hx_col σ
    let ι' := Option (Fin N)
    let t : ι' → ℝ≥0∞ := fun o ↦ match o with
      | none => rem
      | some k => (x k σ : ℝ≥0∞)
    have htsum : ∑ o ∈ (Finset.univ : Finset ι'), t o = lam (atom σ) := by
      rw [Fintype.sum_option]
      dsimp [t, rem]
      exact tsub_add_cancel_of_le hsum_le
    obtain ⟨Q, hQ_meas, hQ_disj, hQ_union, hQ_eq⟩ :=
      IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq (hatom_meas σ)
        (measure_lt_top lam (atom σ)) Finset.univ_nonempty htsum
    refine ⟨fun k ↦ Q (some k), fun k ↦ hQ_meas (some k) (Finset.mem_univ _), ?_, ?_, ?_⟩
    · intro k₁ k₂ hne
      exact hQ_disj (Finset.mem_univ _) (Finset.mem_univ _) (fun h ↦ hne (Option.some.inj h))
    · intro k
      rw [← hQ_union]
      exact Set.subset_biUnion_of_mem (Finset.mem_univ (some k))
    · intro k
      exact hQ_eq (some k) (Finset.mem_univ _)
  choose P hP_meas hP_disj hP_sub hP_eq using hsplit_atom
  let B : Fin N → Set T := fun k ↦ ⋃ σ ∈ nbr k, P σ k
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro k
    exact Finset.measurableSet_biUnion (nbr k) fun σ _ ↦ hP_meas σ k
  · intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases Set.mem_iUnion₂.mp ht₁ with ⟨σ₁, _, htP₁⟩
    rcases Set.mem_iUnion₂.mp ht₂ with ⟨σ₂, _, htP₂⟩
    by_cases hσσ : σ₁ = σ₂
    · subst hσσ
      exact Set.disjoint_left.mp (hP_disj σ₁ hne) htP₁ htP₂
    · exact Set.disjoint_left.mp (hatom_disj hσσ) (hP_sub σ₁ k₁ htP₁) (hP_sub σ₂ k₂ htP₂)
  · intro k t ht
    rcases Set.mem_iUnion₂.mp ht with ⟨σ, hσk, htP⟩
    rw [Finset.mem_filter] at hσk
    exact Set.mem_iInter₂.mp (hP_sub σ k htP).1 k hσk.2
  · intro k
    calc lam (B k)
        = ∑ σ ∈ nbr k, lam (P σ k) :=
          measure_biUnion_finset (fun σ₁ _ σ₂ _ hne ↦
            (hatom_disj hne).mono (hP_sub σ₁ k) (hP_sub σ₂ k))
            fun σ _ ↦ hP_meas σ k
      _ = ∑ σ ∈ nbr k, (x k σ : ℝ≥0∞) :=
          Finset.sum_congr rfl fun σ _ ↦ hP_eq σ k
      _ = ∑ σ : α, (x k σ : ℝ≥0∞) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
          have hx0 : x k σ = 0 := by
            by_contra hne0
            exact hnot (hx_supp k σ hne0)
          simp [hx0]
      _ = ((∑ σ : α, x k σ : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      _ = (w' k : ℝ≥0∞) := by rw [hx_row k]
      _ = w k := hw'_coe k

end FiniteBollobasVaropoulos

section CountableBollobasVaropoulos

variable {T : Type*} [MeasurableSpace T]

/-- Two-step refining sequence of finite measurable partitions of a probability space
`(T, lam)`: at even levels `2 * j`, each atom is split by `E j` and `E jᶜ`; at odd levels
`2 * j + 1`, each atom is bisected into two measurable halves of equal measure. -/
lemma exists_refining_partitions
    {lam : Measure T} [IsProbabilityMeasure lam] [IsAtomless lam]
    (E : ℕ → Set T) (hE : ∀ k : ℕ, MeasurableSet (E k)) :
    ∃ P : ∀ m : ℕ, (Fin m → Bool) → Set T,
      (∀ m σ, MeasurableSet (P m σ)) ∧
      (∀ m, Pairwise (fun σ₁ σ₂ ↦ Disjoint (P m σ₁) (P m σ₂))) ∧
      (∀ m, (⋃ σ, P m σ) = Set.univ) ∧
      (∀ m σ, P (m + 1) (Fin.snoc σ false) ∪ P (m + 1) (Fin.snoc σ true) = P m σ) ∧
      (∀ j σ, P (2 * j + 1) (Fin.snoc σ true) = P (2 * j) σ ∩ E j ∧
        P (2 * j + 1) (Fin.snoc σ false) = P (2 * j) σ \ E j) ∧
      (∀ j σ, lam (P (2 * j + 2) (Fin.snoc σ true)) = lam (P (2 * j + 1) σ) / 2 ∧
        lam (P (2 * j + 2) (Fin.snoc σ false)) = lam (P (2 * j + 1) σ) / 2) := by
  classical
  let StepData (m : ℕ) :=
    { P : (Fin m → Bool) → Set T //
      (∀ σ, MeasurableSet (P σ)) ∧
      Pairwise (fun σ₁ σ₂ ↦ Disjoint (P σ₁) (P σ₂)) ∧
      (⋃ σ, P σ) = Set.univ }
  have hnext : ∀ (m : ℕ) (d : StepData m), ∃ d' : StepData (m + 1),
      (∀ σ, d'.1 (Fin.snoc σ false) ∪ d'.1 (Fin.snoc σ true) = d.1 σ) ∧
      (∀ j (hj : m = 2 * j) σ,
        d'.1 (Fin.snoc (hj ▸ σ) true) = d.1 (hj ▸ σ) ∩ E j ∧
        d'.1 (Fin.snoc (hj ▸ σ) false) = d.1 (hj ▸ σ) \ E j) ∧
      (∀ j (hj : m = 2 * j + 1) σ,
        lam (d'.1 (Fin.snoc (hj ▸ σ) true)) = lam (d.1 (hj ▸ σ)) / 2 ∧
        lam (d'.1 (Fin.snoc (hj ▸ σ) false)) = lam (d.1 (hj ▸ σ)) / 2) := by
    intro m d
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · let P' : (Fin (2 * j + 1) → Bool) → Set T := fun τ ↦
        if τ (Fin.last (2 * j)) then d.1 (Fin.init τ) ∩ E j else d.1 (Fin.init τ) \ E j
      have hP'_meas : ∀ τ, MeasurableSet (P' τ) := fun τ ↦ by
        dsimp [P']
        split_ifs
        · exact (d.2.1 _).inter (hE j)
        · exact (d.2.1 _).diff (hE j)
      have hP'_disj : Pairwise (fun τ₁ τ₂ ↦ Disjoint (P' τ₁) (P' τ₂)) := by
        intro τ₁ τ₂ hne
        by_cases hinit : Fin.init τ₁ = Fin.init τ₂
        · have hlast : τ₁ (Fin.last _) ≠ τ₂ (Fin.last _) := fun hl ↦
            hne (Fin.snoc_init_self τ₁ ▸ Fin.snoc_init_self τ₂ ▸ by rw [hinit, hl])
          dsimp [P']
          rw [hinit]
          cases h1 : τ₁ (Fin.last _) <;> cases h2 : τ₂ (Fin.last _)
          · exact absurd (h1.trans h2.symm) hlast
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact disjoint_sdiff_left.mono_right Set.inter_subset_right
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact disjoint_sdiff_right.mono_left Set.inter_subset_right
          · exact absurd (h1.trans h2.symm) hlast
        · refine (d.2.2.1 hinit).mono ?_ ?_
          · dsimp [P']; split_ifs
            · exact Set.inter_subset_left
            · exact Set.sdiff_subset
          · dsimp [P']; split_ifs
            · exact Set.inter_subset_left
            · exact Set.sdiff_subset
      have hP'_union : (⋃ τ, P' τ) = Set.univ := by
        rw [← d.2.2.2]
        ext t
        simp only [Set.mem_iUnion, P']
        constructor
        · rintro ⟨τ, hτ⟩
          refine ⟨Fin.init τ, ?_⟩
          split_ifs at hτ <;> exact hτ.1
        · rintro ⟨σ, hσ⟩
          by_cases htE : t ∈ E j
          · refine ⟨Fin.snoc σ true, ?_⟩
            simp [Fin.snoc_last, Fin.init_snoc, hσ, htE]
          · refine ⟨Fin.snoc σ false, ?_⟩
            simp [Fin.snoc_last, Fin.init_snoc, hσ, htE]
      refine ⟨⟨P', hP'_meas, hP'_disj, hP'_union⟩, ?_, ?_, ?_⟩
      · intro σ
        ext t
        simp only [P', Set.mem_union, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte,
          Fin.init_snoc, Set.mem_sdiff, Set.mem_inter_iff]
        tauto
      · intro j' hj' σ
        have hjj : j' = j := by omega
        subst hjj
        have heq : hj' = rfl := Subsingleton.elim _ _
        subst heq
        simp [P', Fin.snoc_last, Fin.init_snoc]
      · intro j' hj'
        omega
    · have hhalf : ∀ σ : Fin (2 * j + 1) → Bool, ∃ Q : Set T,
          MeasurableSet Q ∧ Q ⊆ d.1 σ ∧ lam Q = lam (d.1 σ) / 2 := fun σ ↦
        IsAtomless.exists_subset_measure_eq (μ := lam) (d.2.1 σ) ENNReal.half_le_self
      choose Q hQ_meas hQ_sub hQ_eq using hhalf
      let P' : (Fin (2 * j + 1 + 1) → Bool) → Set T := fun τ ↦
        if τ (Fin.last (2 * j + 1)) then Q (Fin.init τ) else d.1 (Fin.init τ) \ Q (Fin.init τ)
      have hP'_meas : ∀ τ, MeasurableSet (P' τ) := fun τ ↦ by
        dsimp [P']
        split_ifs
        · exact hQ_meas _
        · exact (d.2.1 _).diff (hQ_meas _)
      have hP'_disj : Pairwise (fun τ₁ τ₂ ↦ Disjoint (P' τ₁) (P' τ₂)) := by
        intro τ₁ τ₂ hne
        by_cases hinit : Fin.init τ₁ = Fin.init τ₂
        · have hlast : τ₁ (Fin.last _) ≠ τ₂ (Fin.last _) := fun hl ↦
            hne (Fin.snoc_init_self τ₁ ▸ Fin.snoc_init_self τ₂ ▸ by rw [hinit, hl])
          dsimp [P']
          rw [hinit]
          cases h1 : τ₁ (Fin.last _) <;> cases h2 : τ₂ (Fin.last _)
          · exact absurd (h1.trans h2.symm) hlast
          · exact disjoint_sdiff_left
          · exact disjoint_sdiff_right
          · exact absurd (h1.trans h2.symm) hlast
        · refine (d.2.2.1 hinit).mono ?_ ?_
          · dsimp [P']; split_ifs
            · exact hQ_sub _
            · exact Set.sdiff_subset
          · dsimp [P']; split_ifs
            · exact hQ_sub _
            · exact Set.sdiff_subset
      have hP'_union : (⋃ τ, P' τ) = Set.univ := by
        rw [← d.2.2.2]
        ext t
        simp only [Set.mem_iUnion, P']
        constructor
        · rintro ⟨τ, hτ⟩
          refine ⟨Fin.init τ, ?_⟩
          split_ifs at hτ
          · exact hQ_sub _ hτ
          · exact hτ.1
        · rintro ⟨σ, hσ⟩
          by_cases htQ : t ∈ Q σ
          · refine ⟨Fin.snoc σ true, ?_⟩
            simp [Fin.snoc_last, Fin.init_snoc, htQ]
          · refine ⟨Fin.snoc σ false, ?_⟩
            simp [Fin.snoc_last, Fin.init_snoc, hσ, htQ]
      refine ⟨⟨P', hP'_meas, hP'_disj, hP'_union⟩, ?_, ?_, ?_⟩
      · intro σ
        ext t
        simp only [P', Set.mem_union, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte,
          Fin.init_snoc, Set.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hQ_sub σ h2),
          fun h ↦ if ht : t ∈ Q σ then Or.inr ht else Or.inl ⟨h, ht⟩⟩
      · intro j' hj'
        omega
      · intro j' hj' σ
        have hjj : j' = j := by omega
        subst hjj
        have heq : hj' = rfl := Subsingleton.elim _ _
        subst heq
        simp only [P', Fin.snoc_last, ↓reduceIte, Fin.init_snoc, Bool.false_eq_true]
        refine ⟨hQ_eq σ, ?_⟩
        have hfin : lam (d.1 σ) ≠ ∞ := (measure_lt_top lam _).ne
        have hQ_fin : lam (Q σ) ≠ ∞ := (measure_lt_top lam _).ne
        rw [measure_sdiff (hQ_sub σ) (hQ_meas σ).nullMeasurableSet hQ_fin, hQ_eq σ]
        have h2 : lam (d.1 σ) / 2 + lam (d.1 σ) / 2 = lam (d.1 σ) := ENNReal.add_halves _
        exact ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top hfin two_ne_zero) h2.symm
  let d₀ : StepData 0 :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, fun a b h ↦ absurd (Subsingleton.elim a b) h,
      Set.iUnion_const Set.univ⟩
  let seq : ∀ m : ℕ, StepData m := Nat.rec d₀ fun m d ↦ (hnext m d).choose
  have hseq_spec : ∀ m : ℕ, _ := fun m ↦ (hnext m (seq m)).choose_spec
  refine ⟨fun m ↦ (seq m).1, fun m ↦ (seq m).2.1, fun m ↦ (seq m).2.2.1,
    fun m ↦ (seq m).2.2.2, fun m σ ↦ (hseq_spec m).1 σ,
    fun j σ ↦ ?_, fun j σ ↦ ?_⟩
  · have h := (hseq_spec (2 * j)).2.1 j rfl σ
    simpa [seq] using h
  · have h := (hseq_spec (2 * j + 1)).2.2 j rfl σ
    simpa [seq] using h

end CountableBollobasVaropoulos

end Papers.arxiv_1304_0375
