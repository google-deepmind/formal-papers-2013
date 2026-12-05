module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songjian Lu, Xinghua Lu, "An exact
   algorithm with the time complexity of $O^*(1.299^m)$ for the weighed mutually exclusive set
   cover problem", arXiv:1302.5820, https://arxiv.org/abs/1302.5820. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
public import Papers.arxiv_1302_5820.SearchTreeBounds
public import Papers.arxiv_1302_5820.StackEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exactness and $O^*(1.299^m)$ Time Complexity of Algorithm-1 (Theorem 3.4)

Combines the evaluation correspondence `wmescScheme_eval` (`StackEval.lean`) with the leaf and
node bounds of Propositions 3.1–3.3 (`SearchTreeBounds.lean`) and
`StackRecursion.Scheme.certificate_le` to prove Theorem 3.4 (`main_TH_2`, `main.tex:523-572`): the
weighted mutually exclusive set cover problem is solved exactly in multi-tape Turing machine time
$O^*(1.299^m)$ and polynomial space.

## Main results

* `Papers.arxiv_1302_5820.wmescSolve_exact`: `wmescSolve W` returns `none` iff `W` has no
  mutually exclusive set cover, and returns `some idxs` indexing a minimum-weight mutually
  exclusive set cover (`IsMinWeightSetSystemMESC W`) otherwise.
* `Papers.arxiv_1302_5820.wmescDecide_iff`: exact decision correspondence for `wmescDecide`.
* `Papers.arxiv_1302_5820.wmesc_exact_algorithm_time_complexity` (Theorem 3.4, `main_TH_2`):
  `wmescSolve` is computable in multi-tape Turing machine time
  `(1299 ^ W.sets.length / 1000 ^ W.sets.length + 1) * ((encWeightedSetSystem W).length + 1) ^ e`
  and polynomial space `((encWeightedSetSystem W).length + 1) ^ e`.
* `Papers.arxiv_1302_5820.wmescDecide_time_complexity`: the corresponding $O^*(1.299^m)$ time
  and polynomial space bound for `wmescDecide`.
* `Papers.arxiv_1302_5820.nat_exp_factor_le_real`: real-number comparison
  `((1299 ^ m / 1000 ^ m + 1 : ℕ) : ℝ) ≤ 2 * (1.299 : ℝ) ^ m`.
-/

public section

namespace Papers.arxiv_1302_5820

open Cslib.Complexity Cslib.Algorithms.StackRecursion Cslib.GenericRAM
open Turing.MultiTapeTM ComputableInPolyTime
open scoped NNReal

/-! ### Exactness of `wmescSolve` and `wmescDecide` -/

private theorem div_pow_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    1299 ^ m₁ / 1000 ^ m₁ ≤ 1299 ^ m₂ / 1000 ^ m₂ := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have h1 : 1299 ^ m₁ / 1000 ^ m₁ * 1000 ^ m₁ ≤ 1299 ^ m₁ := Nat.div_mul_le_self _ _
  have h2 : 1000 ^ (m₂ - m₁) ≤ 1299 ^ (m₂ - m₁) := Nat.pow_le_pow_left (by omega) _
  have hpow1 : 1000 ^ m₂ = 1000 ^ m₁ * 1000 ^ (m₂ - m₁) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  have hpow2 : 1299 ^ m₂ = 1299 ^ m₁ * 1299 ^ (m₂ - m₁) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hpow1, hpow2, ← Nat.mul_assoc]
  exact Nat.mul_le_mul h1 h2

private theorem wmescRun_eval_exact (W : WeightedSetSystem) :
    ∃ (y : AlgVal) (N H : ℕ),
      wmescScheme.Eval (wmescInv W) (rootNode W) y N H ∧
      wmescRun W = some y ∧
      H ≤ W.sets.length ∧
      2 * N - 1 ≤ wmescFuel W ∧
      ∃ opt, IsExactCoverResult (nodeGround (rootNode W)) (nodeFamily (rootNode W))
          (rootWeight W) opt ∧
        MatchesVal (rootNode W) y opt := by
  have hvalid := validNode_rootNode W
  obtain ⟨t, y, N, H, ht, he, hm, hN, hH⟩ :=
    wmescScheme_eval W (rootNode W) ⟨List.Sublist.refl _, List.Sublist.refl _⟩ hvalid
  have hcard : (nodeFamily (rootNode W)).card = (rootNode W).2.length :=
    nodeFamily_card hvalid
  have hle_m : (nodeFamily (rootNode W)).card ≤ W.sets.length :=
    hcard.le.trans (rootNode_length_le W)
  have hnodes : N ≤ (W.sets.length + 1) * (1299 ^ W.sets.length / 1000 ^ W.sets.length) := by
    have h1 := hN.trans (nodes_le_nat_bound ht (nodeFamily_subset_ground hvalid))
    exact h1.trans (Nat.mul_le_mul (Nat.add_le_add_right hle_m 1) (div_pow_mono hle_m))
  have hfuel : 2 * N - 1 ≤ wmescFuel W := le_wmescFuel_of_le W hnodes
  have hrun : wmescRun W = some y := wmescScheme.run_eq_some he hfuel
  have hdepth : H ≤ W.sets.length := (hH.trans (depth_le ht)).trans hle_m
  have hexact := isAlg1Tree_correct ht (nodeFamily_subset_ground hvalid) (rootWeight W)
  exact ⟨y, N, H, he, hrun, hdepth, hfuel, t.bestCover (rootWeight W), hexact, hm⟩

private theorem cover_from_weightedSetSystem {W : WeightedSetSystem}
    {C : Finset (Fin W.sets.length)} (hC : IsWeightedSetSystemMESC W C) :
    ∃ C' : Finset (Finset ℕ),
      IsMutuallyExclusiveCover (nodeGround (rootNode W)) (nodeFamily (rootNode W)) C' ∧
      coverWeight (rootWeight W) C' ≤ (W.coverWeight C : ℝ≥0) := by
  let Cne := C.filter fun i => W.sets[i].elements ≠ []
  let f : Fin W.sets.length → Finset ℕ := fun i => W.sets[i].elements.toFinset
  have hinj : Set.InjOn f (Cne : Set (Fin W.sets.length)) := by
    intro i hi j hj hEq
    by_contra hne
    have hne_i : W.sets[i].elements ≠ [] := (Finset.mem_filter.mp hi).2
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne_i
    have hEq' : W.sets[i].elements.toFinset = W.sets[j].elements.toFinset := hEq
    have huj : u ∈ W.sets[j].elements :=
      List.mem_toFinset.mp (hEq' ▸ List.mem_toFinset.mpr hu)
    exact hC.2.2 (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hne u hu huj
  refine ⟨Cne.image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    have hif := Finset.mem_filter.mp hi
    obtain ⟨e, he, heS, -⟩ := rootNode_covers_nonempty W i hif.2 (hC.2.1 i hif.1)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, heS⟩)
  · ext u
    rw [Finset.mem_biUnion, rootNode_ground_toFinset, List.mem_toFinset]
    constructor
    · rintro ⟨S, hS, huS⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
      exact hC.2.1 i (Finset.mem_filter.mp hi).1 u (List.mem_toFinset.mp huS)
    · intro huG
      obtain ⟨i, hiC, hui⟩ := hC.1 u huG
      have hne : W.sets[i].elements ≠ [] := fun h => by rw [h] at hui; simp at hui
      exact ⟨f i, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hiC, hne⟩),
        List.mem_toFinset.mpr hui⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
    have hij : i₁ ≠ i₂ := fun h => hne (congrArg f h)
    change Disjoint (f i₁) (f i₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact hC.2.2 (Finset.mem_filter.mp hi₁).1 (Finset.mem_filter.mp hi₂).1 hij u
      (List.mem_toFinset.mp hu₁) (List.mem_toFinset.mp hu₂)
  · rw [coverWeight_image _ hinj, WeightedSetSystem.coverWeight]
    have hsum1 : ∑ i ∈ Cne, rootWeight W (f i) ≤ ∑ i ∈ Cne, (W.sets[i].weight : ℝ≥0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hif := Finset.mem_filter.mp hi
      obtain ⟨e, he, heS, hle⟩ := rootNode_covers_nonempty W i hif.2 (hC.2.1 i hif.1)
      change rootWeight W W.sets[i].elements.toFinset ≤ (W.sets[i].weight : ℝ≥0)
      rw [← heS, rootWeight_of_mem W he]
      exact_mod_cast hle
    have hsum2 : ∑ i ∈ Cne, (W.sets[i].weight : ℝ≥0) ≤ ∑ i ∈ C, (W.sets[i].weight : ℝ≥0) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ C)
    exact (hsum1.trans hsum2).trans_eq (by simp)

private theorem weightedSetSystem_from_matchesVal {W : WeightedSetSystem} {idxs : List ℕ}
    {wt : ℕ} {C : Finset (Finset ℕ)} {sub : List AlgEntry}
    (hsub : sub.Sublist (rootNode W).2) (hperm : idxs.Perm (sub.map fun e => e.1.1))
    (hwt : wt = (sub.map Prod.snd).sum) (hC : (sub.map fun e => e.1.2.toFinset).toFinset = C)
    (hcov : IsMutuallyExclusiveCover (nodeGround (rootNode W)) (nodeFamily (rootNode W)) C) :
    let idxSet : Finset (Fin W.sets.length) :=
      Finset.univ.filter fun i : Fin W.sets.length => (i : ℕ) ∈ idxs.toFinset
    idxs.Nodup ∧ (∀ i ∈ idxs, i < W.sets.length) ∧
      IsWeightedSetSystemMESC W idxSet ∧ W.coverWeight idxSet = wt := by
  have hvalid := validNode_rootNode W
  have hnd_idx : idxs.Nodup :=
    hperm.nodup_iff.mpr (hvalid.2.2.2.sublist (hsub.map _))
  have hlt_idx : ∀ i ∈ idxs, i < W.sets.length := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hi)
    exact (rootNode_entry_spec W (hsub.subset he)).1
  let idxSet : Finset (Fin W.sets.length) :=
    Finset.univ.filter fun i : Fin W.sets.length => (i : ℕ) ∈ idxs.toFinset
  have hmem_idxSet : ∀ i : Fin W.sets.length,
      i ∈ idxSet ↔ ∃ e ∈ sub, e.1.1 = i.1 := by
    intro i
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    rw [hperm.mem_iff, List.mem_map]
  have hsub_elem : ∀ e ∈ sub, ∃ hi : e.1.1 < W.sets.length,
      e.1.2.toFinset = (W.sets[e.1.1]'hi).elements.toFinset ∧
      e.2 = (W.sets[e.1.1]'hi).weight := fun e he => by
    obtain ⟨hi, h1, h2, -⟩ := rootNode_entry_spec W (hsub.subset he)
    exact ⟨hi, h1, h2⟩
  refine ⟨hnd_idx, hlt_idx, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u hu
    have huG : u ∈ nodeGround (rootNode W) := rootNode_ground_toFinset W ▸ List.mem_toFinset.mpr hu
    rw [← hcov.2.1, Finset.mem_biUnion] at huG
    obtain ⟨S, hSC, huS⟩ := huG
    rw [← hC, List.mem_toFinset, List.mem_map] at hSC
    obtain ⟨e, he, rfl⟩ := hSC
    obtain ⟨hi, heEq, -⟩ := hsub_elem e he
    refine ⟨⟨e.1.1, hi⟩, (hmem_idxSet ⟨e.1.1, hi⟩).mpr ⟨e, he, rfl⟩, ?_⟩
    exact List.mem_toFinset.mp (heEq ▸ huS)
  · intro i hi u hu
    obtain ⟨e, he, heIdx⟩ := (hmem_idxSet i).mp hi
    obtain ⟨hi', heEq, -⟩ := hsub_elem e he
    have huE : u ∈ e.1.2 := by
      have : (W.sets[e.1.1]'hi').elements = W.sets[i].elements := by simp [heIdx]
      exact List.mem_toFinset.mp (heEq.symm ▸ this ▸ List.mem_toFinset.mpr hu)
    exact (rootNode_ground_mem W u).mp ((hvalid.2.1 e (hsub.subset he)).2.2 u huE)
  · intro i hi j hj hij u hui huj
    obtain ⟨e₁, he₁, h1⟩ := (hmem_idxSet i).mp (Finset.mem_coe.mp hi)
    obtain ⟨e₂, he₂, h2⟩ := (hmem_idxSet j).mp (Finset.mem_coe.mp hj)
    obtain ⟨hi₁, heEq₁, -⟩ := hsub_elem e₁ he₁
    obtain ⟨hi₂, heEq₂, -⟩ := hsub_elem e₂ he₂
    have hne : e₁.1.2.toFinset ≠ e₂.1.2.toFinset := fun hEq => by
      have heq := node_entry_unique hvalid (hsub.subset he₁) (hsub.subset he₂) hEq
      subst heq; exact hij (Fin.ext (h1.symm.trans h2))
    have h1C : e₁.1.2.toFinset ∈ C := hC ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨e₁, he₁, rfl⟩)
    have h2C : e₂.1.2.toFinset ∈ C := hC ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨e₂, he₂, rfl⟩)
    have hu₁ : u ∈ e₁.1.2.toFinset := by
      have : (W.sets[e₁.1.1]'hi₁).elements = W.sets[i].elements := by simp [h1]
      exact heEq₁.symm ▸ this ▸ List.mem_toFinset.mpr hui
    have hu₂ : u ∈ e₂.1.2.toFinset := by
      have : (W.sets[e₂.1.1]'hi₂).elements = W.sets[j].elements := by simp [h2]
      exact heEq₂.symm ▸ this ▸ List.mem_toFinset.mpr huj
    exact Finset.disjoint_left.mp (hcov.2.2 h1C h2C hne) hu₁ hu₂
  · rw [WeightedSetSystem.coverWeight, hwt]
    have hnd_sub : sub.Nodup :=
      (List.Nodup.of_map (fun e : AlgEntry => e.1.1) hvalid.2.2.2).sublist hsub
    rw [← List.sum_toFinset _ hnd_sub]
    refine Finset.sum_bij (fun i _ => (sub.find? fun e => decide (e.1.1 = i.1)).getD ((0, []), 0))
      ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨e, he, heIdx⟩ := (hmem_idxSet i).mp hi
      cases hf : sub.find? fun e' => decide (e'.1.1 = i.1) with
      | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [heIdx])
      | some e' => exact List.mem_toFinset.mpr (List.mem_of_find?_eq_some hf)
    · intro i hi j hj hEq
      obtain ⟨e₁, he₁, h1⟩ := (hmem_idxSet i).mp hi
      obtain ⟨e₂, he₂, h2⟩ := (hmem_idxSet j).mp hj
      cases hf₁ : sub.find? fun e' => decide (e'.1.1 = i.1) with
      | none => exact absurd (List.find?_eq_none.mp hf₁ e₁ he₁) (by simp [h1])
      | some e₁' =>
        cases hf₂ : sub.find? fun e' => decide (e'.1.1 = j.1) with
        | none => exact absurd (List.find?_eq_none.mp hf₂ e₂ he₂) (by simp [h2])
        | some e₂' =>
          simp only [hf₁, hf₂, Option.getD_some] at hEq
          subst hEq
          have hfs₁ := List.find?_some hf₁
          have hfs₂ := List.find?_some hf₂
          exact Fin.ext ((of_decide_eq_true hfs₁).symm.trans (of_decide_eq_true hfs₂))
    · intro e he
      have heS := List.mem_toFinset.mp he
      obtain ⟨hi, -, -⟩ := hsub_elem e heS
      refine ⟨⟨e.1.1, hi⟩, (hmem_idxSet ⟨e.1.1, hi⟩).mpr ⟨e, heS, rfl⟩, ?_⟩
      cases hf : sub.find? fun e' => decide (e'.1.1 = e.1.1) with
      | none => exact absurd (List.find?_eq_none.mp hf e heS) (by simp)
      | some e' =>
        simp only [Option.getD_some]
        have he' := List.mem_of_find?_eq_some hf
        have hfs := List.find?_some hf
        have hidxEq : e'.1.1 = e.1.1 := of_decide_eq_true hfs
        obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp he'
        obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp heS
        have hnd := hvalid.2.2.2.sublist (hsub.map _)
        rw [List.nodup_iff_injective_getElem] at hnd
        have hk : (⟨k₁, by simpa using hk₁⟩ : Fin (sub.map fun x => x.1.1).length) =
            ⟨k₂, by simpa using hk₂⟩ := hnd (by simpa using hidxEq)
        have hval := congrArg Fin.val hk; subst hval; rfl
    · intro i hi
      obtain ⟨e, he, h1⟩ := (hmem_idxSet i).mp hi
      cases hf : sub.find? fun e' => decide (e'.1.1 = i.1) with
      | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [h1])
      | some e' =>
        simp only [Option.getD_some]
        have he' := List.mem_of_find?_eq_some hf
        have hfs := List.find?_some hf
        have hidxEq : e'.1.1 = i.1 := of_decide_eq_true hfs
        obtain ⟨hi', -, hwtEq⟩ := hsub_elem e' he'
        have : (W.sets[e'.1.1]'hi').weight = W.sets[i].weight := by simp [hidxEq]
        exact (hwtEq.trans this).symm

/-- **Exactness of `wmescSolve`**: for every `WeightedSetSystem` `W`, `wmescSolve W` returns
`none` iff `W` admits no mutually exclusive set cover, and returns `some idxs` containing the
distinct indices of a minimum-weight mutually exclusive set cover (`IsMinWeightSetSystemMESC W`)
otherwise. -/
theorem wmescSolve_exact (W : WeightedSetSystem) :
    match wmescSolve W with
    | none => ¬ ∃ C : Finset (Fin W.sets.length), IsWeightedSetSystemMESC W C
    | some idxs =>
      idxs.Nodup ∧ (∀ i ∈ idxs, i < W.sets.length) ∧
        IsMinWeightSetSystemMESC W
          (Finset.univ.filter fun i : Fin W.sets.length => (i : ℕ) ∈ idxs.toFinset) := by
  obtain ⟨y, N, H, -, hrun, -, -, opt, hexact, hm⟩ := wmescRun_eval_exact W
  rw [wmescSolve_eq_of_run hrun]
  rcases hm with ⟨rfl, rfl⟩ | ⟨idxs, wt, C, sub, rfl, rfl, hsub, hperm, hwt, hC⟩
  · rintro ⟨C', hC'⟩
    obtain ⟨C'', hC'', -⟩ := cover_from_weightedSetSystem hC'
    exact hexact ⟨C'', hC''⟩
  · simp only [Option.map_some]
    obtain ⟨hnd, hlt, hmesc, hcovWt⟩ :=
      weightedSetSystem_from_matchesVal hsub hperm hwt hC hexact.1
    refine ⟨hnd, hlt, hmesc, fun C' hC' => ?_⟩
    obtain ⟨C'', hC'', hle''⟩ := cover_from_weightedSetSystem hC'
    have hopt := hexact.2 C'' hC''
    have hcw := matchesVal_weight_eq (List.Sublist.refl _) hsub hwt hC
    rw [hcovWt]
    have hreal : (wt : ℝ≥0) ≤ (W.coverWeight C' : ℝ≥0) := hcw ▸ hopt.trans hle''
    exact_mod_cast hreal

/-- **Exactness of `wmescDecide`**: `wmescDecide p = true` iff `p` belongs to
`WeightedMutuallyExclusiveSetCover`. -/
theorem wmescDecide_iff (p : WeightedSetSystem × ℕ) :
    wmescDecide p = true ↔ p ∈ WeightedMutuallyExclusiveSetCover := by
  rcases p with ⟨W, B⟩
  obtain ⟨y, N, H, -, hrun, -, -, opt, hexact, hm⟩ := wmescRun_eval_exact W
  rw [wmescDecide_eq_of_run hrun, mem_WeightedMutuallyExclusiveSetCover_iff]
  rcases hm with ⟨rfl, rfl⟩ | ⟨idxs, wt, C, sub, rfl, rfl, hsub, hperm, hwt, hC⟩
  · simp only [Option.elim_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro C' hC' _
    obtain ⟨C'', hC'', -⟩ := cover_from_weightedSetSystem hC'
    exact hexact ⟨C'', hC''⟩
  · simp only [Option.elim_some, decide_eq_true_eq]
    obtain ⟨-, -, hmesc, hcovWt⟩ :=
      weightedSetSystem_from_matchesVal hsub hperm hwt hC hexact.1
    constructor
    · intro hle
      exact ⟨_, hmesc, hcovWt.le.trans hle⟩
    · rintro ⟨C', hC', hle'⟩
      obtain ⟨C'', hC'', hle''⟩ := cover_from_weightedSetSystem hC'
      have hcw := matchesVal_weight_eq (List.Sublist.refl _) hsub hwt hC
      have hreal : (wt : ℝ≥0) ≤ (W.coverWeight C' : ℝ≥0) := hcw ▸ (hexact.2 C'' hC'').trans hle''
      have hnat : wt ≤ W.coverWeight C' := by exact_mod_cast hreal
      exact hnat.trans hle'

/-! ### Encoding Bounds and $O^*(1.299^m)$ Time Complexity (Theorem 3.4) -/

private theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem length_sets_le_encWeightedSetSystem (W : WeightedSetSystem) :
    W.sets.length ≤ (encWeightedSetSystem W).length := by
  have h1 : W.sets.length ≤ (encList encWeightedSet W.sets).length :=
    length_le_length_encList encWeightedSet W.sets
  have h2 : (encList encWeightedSet W.sets).length ≤
      (encPair (encList encNat) (encList encWeightedSet) (W.ground, W.sets)).length := by
    rw [length_encPair]; dsimp only; omega
  exact h1.trans h2

private theorem computableInPolyTime_rootWeightSum :
    ComputableInPolyTime (fun W : WeightedSetSystem => ((rootNode W).2.map Prod.snd).sum)
      encWeightedSetSystem encNat :=
  binary_sum.comp ((map (snd (encPair encNat (encList encNat)) encNat)).comp
    ((snd _ _).comp computableInPolyTime_rootNode))

private theorem factorTimePolySpace_wmescRun :
    let cLeaf := NativeCertificate.ofPolyTime computableInPolyTime_wmescLeaf
    let cFuel := NativeCertificate.ofPolyTime computableInPolyTime_wmescFuel
    let cRoot := NativeCertificate.ofPolyTime computableInPolyTime_rootNode
    (wmescScheme.certificate wmescScheme_polyTime cLeaf cFuel cRoot).FactorTimePolySpace
      (fun W => 1299 ^ W.sets.length / 1000 ^ W.sets.length + 1) := by
  intro cLeaf cFuel cRoot
  obtain ⟨K₀, hK₀⟩ := wmescScheme.certificate_le wmescScheme_polyTime cLeaf
  have hLeafPoly := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_wmescLeaf
  have hFuelPoly := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_wmescFuel
  have hRootPoly := NativeCertificate.ofPolyTime_isPolynomial computableInPolyTime_rootNode
  have hLeafTime : PolyBounded (fun x => (encAlgNode x).length) cLeaf.time := hLeafPoly.1
  have hLeafSpace : PolyBounded (fun x => (encAlgNode x).length) cLeaf.space := hLeafPoly.2
  have hFuelTime : PolyBounded (fun W => (encWeightedSetSystem W).length) cFuel.time := hFuelPoly.1
  have hFuelSpace : PolyBounded (fun W => (encWeightedSetSystem W).length) cFuel.space :=
    hFuelPoly.2
  have hRootTime : PolyBounded (fun W => (encWeightedSetSystem W).length) cRoot.time := hRootPoly.1
  have hRootSpace : PolyBounded (fun W => (encWeightedSetSystem W).length) cRoot.space :=
    hRootPoly.2
  obtain ⟨CLt, hCLt⟩ := hLeafTime.exists_le_succ_pow
  obtain ⟨CLs, hCLs⟩ := hLeafSpace.exists_le_succ_pow
  let CL := CLt + CLs
  have hLeafBnd : ∀ x : AlgNode,
      cLeaf.time x ≤ CL * ((encAlgNode x).length + 1) ^ CL ∧
      cLeaf.space x ≤ CL * ((encAlgNode x).length + 1) ^ CL := fun x =>
    ⟨hCLt CL (Nat.le_add_right CLt CLs) x, hCLs CL (Nat.le_add_left CLs CLt) x⟩
  let Lroot : WeightedSetSystem → ℕ := fun W => (encAlgNode (rootNode W)).length
  let Lwt : WeightedSetSystem → ℕ := fun W =>
    (encNat ((rootNode W).2.map Prod.snd).sum).length
  let Lval : WeightedSetSystem → ℕ := fun W =>
    2 * (Lroot W * (2 * ((encWeightedSetSystem W).length + 1) + 1)) + 1 + Lwt W + 1
  let F : WeightedSetSystem → ℕ := fun W =>
    2 * Lroot W + 1 + (2 * 2 + 1 + Lval W) + 1
  have hLroot : PolyBounded (fun W => (encWeightedSetSystem W).length) Lroot :=
    computableInPolyTime_rootNode.polyBounded_length
  have hLwt : PolyBounded (fun W => (encWeightedSetSystem W).length) Lwt :=
    computableInPolyTime_rootWeightSum.polyBounded_length
  have hLfuel : PolyBounded (fun W => (encWeightedSetSystem W).length)
      (fun W => (encNat (wmescFuel W)).length) :=
    computableInPolyTime_wmescFuel.polyBounded_length
  have hLval : PolyBounded (fun W => (encWeightedSetSystem W).length) Lval :=
    ((((PolyBounded.const 2).mul (hLroot.mul
      (((PolyBounded.const 2).mul (PolyBounded.self.add (.const 1))).add (.const 1)))).add
      (.const 1)).add hLwt).add (.const 1)
  have hF : PolyBounded (fun W => (encWeightedSetSystem W).length) F :=
    ((((PolyBounded.const 2).mul hLroot).add (.const 1)).add
      ((PolyBounded.const 5).add hLval)).add (.const 1)
  let TL : WeightedSetSystem → ℕ := fun W => CL * (F W + 1) ^ CL
  have hTL : PolyBounded (fun W => (encWeightedSetSystem W).length) TL :=
    (PolyBounded.const CL).mul ((hF.add (.const 1)).pow CL)
  let Z : WeightedSetSystem → ℕ := fun W => ((encWeightedSetSystem W).length + 1) * (F W + 1)
  have hZ : PolyBounded (fun W => (encWeightedSetSystem W).length) Z :=
    (PolyBounded.self.add (.const 1)).mul (hF.add (.const 1))
  let StepCost : WeightedSetSystem → ℕ := fun W =>
    K₀ * (Z W) ^ K₀ + TL W + ((encNat (wmescFuel W)).length + 1) ^ 2
  have hStepCost : PolyBounded (fun W => (encWeightedSetSystem W).length) StepCost :=
    (((PolyBounded.const K₀).mul (hZ.pow K₀)).add hTL).add ((hLfuel.add (.const 1)).pow 2)
  let T : WeightedSetSystem → ℕ := fun W =>
    cFuel.time W + cRoot.time W + 2 * (encWeightedSetSystem W).length +
      (2 * ((encWeightedSetSystem W).length + 1) + 1) * StepCost W
  have hT : PolyBounded (fun W => (encWeightedSetSystem W).length) T :=
    (((hFuelTime.add hRootTime).add ((PolyBounded.const 2).mul .self)).add
      ((((PolyBounded.const 2).mul (PolyBounded.self.add (.const 1))).add (.const 1)).mul
        hStepCost))
  let S : WeightedSetSystem → ℕ := fun W =>
    cFuel.space W + cRoot.space W + 2 * (encWeightedSetSystem W).length +
      K₀ * (Z W) ^ K₀ + TL W + (encNat (wmescFuel W)).length
  have hS : PolyBounded (fun W => (encWeightedSetSystem W).length) S :=
    (((((hFuelSpace.add hRootSpace).add ((PolyBounded.const 2).mul .self)).add
      ((PolyBounded.const K₀).mul (hZ.pow K₀))).add hTL).add hLfuel)
  have hMain : ∀ W : WeightedSetSystem,
      (wmescScheme.certificate wmescScheme_polyTime cLeaf cFuel cRoot).time W ≤
          (1299 ^ W.sets.length / 1000 ^ W.sets.length + 1) * T W ∧
        (wmescScheme.certificate wmescScheme_polyTime cLeaf cFuel cRoot).space W ≤ S W := by
    intro W
    obtain ⟨y, N, H, he, -, hH, -, -, -, -⟩ := wmescRun_eval_exact W
    have hnode : ∀ x, (wmescInv W).node x →
        (encAlgNode x).length ≤ F W ∧
          (wmescScheme.isLeaf x = true → cLeaf.time x ≤ TL W ∧ cLeaf.space x ≤ TL W) := by
      intro x hx
      have hlen : (encAlgNode x).length ≤ Lroot W := by
        simp only [Lroot, length_encPair]
        have h1 := length_encList_sublist encNat hx.1
        have h2 := length_encList_sublist encAlgEntry hx.2
        omega
      have hleF : (encAlgNode x).length ≤ F W := by simp only [F]; omega
      refine ⟨hleF, fun _ => ?_⟩
      obtain ⟨htl, hsl⟩ := hLeafBnd x
      have hpow := Nat.mul_le_mul_left CL (Nat.pow_le_pow_left (Nat.add_le_add_right hleF 1) CL)
      exact ⟨htl.trans hpow, hsl.trans hpow⟩
    have hval_len : ∀ v, (wmescInv W).value v → (encAlgVal v).length ≤ Lval W := by
      intro v hv
      cases v with
      | none => simp [Lval, encOption_none]
      | some p =>
        rcases p with ⟨idxs, wt⟩
        obtain ⟨hlen, hlt, hwt⟩ := hv
        have hlenR : idxs.length ≤ Lroot W := by
          have h1 : (rootNode W).2.length ≤ (encList encAlgEntry (rootNode W).2).length :=
            length_le_length_encList encAlgEntry _
          have h2 : (encList encAlgEntry (rootNode W).2).length ≤ Lroot W := by
            simp only [Lroot, length_encPair]; omega
          exact hlen.trans (h1.trans h2)
        have hmem_len : ∀ i ∈ idxs, (encNat i).length ≤ (encWeightedSetSystem W).length + 1 := by
          intro i hi
          have hiL : i ≤ (encWeightedSetSystem W).length :=
            (Nat.le_of_lt (hlt i hi)).trans (length_sets_le_encWeightedSetSystem W)
          exact (length_encNat_le_log2 hiL).trans (Nat.add_le_add_right (Nat.log2_le_self _) 1)
        have hidxs_len : (encList encNat idxs).length ≤
            Lroot W * (2 * ((encWeightedSetSystem W).length + 1) + 1) :=
          (length_encList_le encNat idxs hmem_len).trans (Nat.mul_le_mul_right _ hlenR)
        have hwt_len : (encNat wt).length ≤ Lwt W := length_encNat_mono hwt
        simp only [encOption_some, List.length_cons, length_encPair, Lval]
        omega
    have hframe : ∀ x a, (wmescInv W).frame x a →
        (encPair encAlgNode encAlgAcc (x, a)).length ≤ F W := by
      intro x a hf
      have hxlen : (encAlgNode x).length ≤ Lroot W := by
        simp only [Lroot, length_encPair]
        have h1 := length_encList_sublist encNat hf.1.1
        have h2 := length_encList_sublist encAlgEntry hf.1.2
        omega
      have halen : (encAlgVal a.2).length ≤ Lval W := hval_len a.2 hf.2.2
      have hu : (encUnary a.1).length ≤ 2 := by
        simp only [encUnary_apply, List.length_replicate]; exact hf.2.1
      have hacclen : (encAlgAcc a).length ≤ 2 * 2 + 1 + Lval W := by
        rw [length_encAlgAcc]; omega
      rw [length_encPair]
      dsimp only [F]
      omega
    have hvalue : ∀ v, (wmescInv W).value v → (encAlgVal v).length ≤ F W := fun v hv =>
      (hval_len v hv).trans (by simp only [F]; omega)
    obtain ⟨htime, hspace⟩ :=
      hK₀ cFuel cRoot (wmescInv W) (F W) (TL W) (TL W) hnode hframe hvalue W y N H he
    have hHL : H ≤ (encWeightedSetSystem W).length :=
      hH.trans (length_sets_le_encWeightedSetSystem W)
    have hZle : (H + 1) * (F W + 1) ≤ Z W :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hHL 1)
    have hPowLe : K₀ * ((H + 1) * (F W + 1)) ^ K₀ ≤ K₀ * (Z W) ^ K₀ :=
      Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left hZle K₀)
    have hFuelLe : wmescFuel W + 1 ≤
        (1299 ^ W.sets.length / 1000 ^ W.sets.length + 1) *
          (2 * ((encWeightedSetSystem W).length + 1) + 1) :=
      wmescFuel_succ_le W (length_sets_le_encWeightedSetSystem W)
    refine ⟨?_, hspace.trans (by simp only [S]; omega)⟩
    set K := 1299 ^ W.sets.length / 1000 ^ W.sets.length + 1
    have hK1 : 1 ≤ K := Nat.succ_pos _
    have h1 : (wmescFuel W + 1) *
        (K₀ * ((H + 1) * (F W + 1)) ^ K₀ + TL W + ((encNat (wmescFuel W)).length + 1) ^ 2) ≤
        K * ((2 * ((encWeightedSetSystem W).length + 1) + 1) * StepCost W) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul hFuelLe (by simp only [StepCost]; omega)
    have hpre : cFuel.time W + cRoot.time W + 2 * (encWeightedSetSystem W).length ≤
        K * (cFuel.time W + cRoot.time W + 2 * (encWeightedSetSystem W).length) :=
      Nat.le_mul_of_pos_left _ hK1
    calc (wmescScheme.certificate wmescScheme_polyTime cLeaf cFuel cRoot).time W
        ≤ cFuel.time W + cRoot.time W + 2 * (encWeightedSetSystem W).length +
            K * ((2 * ((encWeightedSetSystem W).length + 1) + 1) * StepCost W) := by omega
      _ ≤ K * (cFuel.time W + cRoot.time W + 2 * (encWeightedSetSystem W).length) +
            K * ((2 * ((encWeightedSetSystem W).length + 1) + 1) * StepCost W) :=
          Nat.add_le_add_right hpre _
      _ = K * T W := by simp only [T, Nat.mul_add]
  exact NativeCertificate.FactorTimePolySpace.of_polyBounded hT (hS.mono fun W => (hMain W).2)
    (fun W => (hMain W).1)

/-- Real-number bound confirming that the integer factor `1299 ^ m / 1000 ^ m + 1` satisfies
$O(1.299^m)$. -/
theorem nat_exp_factor_le_real (m : ℕ) :
    ((1299 ^ m / 1000 ^ m + 1 : ℕ) : ℝ) ≤ 2 * (1.299 : ℝ) ^ m := by
  have h1 : (1299 ^ m / 1000 ^ m : ℕ) * 1000 ^ m ≤ 1299 ^ m := Nat.div_mul_le_self _ _
  have h1R : ((1299 ^ m / 1000 ^ m : ℕ) : ℝ) * (1000 : ℝ) ^ m ≤ (1299 : ℝ) ^ m := by
    exact_mod_cast h1
  have hdiv : ((1299 ^ m / 1000 ^ m : ℕ) : ℝ) ≤ (1.299 : ℝ) ^ m := by
    have hpos : (0 : ℝ) < (1000 : ℝ) ^ m := by positivity
    have h1299 : (1.299 : ℝ) = (1299 : ℝ) / 1000 := by norm_num
    rw [h1299, div_pow, le_div_iff₀ hpos]
    exact h1R
  have hge1 : (1 : ℝ) ≤ (1.299 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  push_cast
  linarith

/-- **Theorem 3.4 (`arXiv:1302.5820`, `main_TH_2`, `main.tex:523-572`)**:
The exact weighted mutually exclusive set cover solver `wmescSolve` (proved exact in
`wmescSolve_exact`) is computable on a multi-tape Turing machine in time $O^*(1.299^m)$
(`(1299 ^ m / 1000 ^ m + 1) * (|W| + 1) ^ e`) and polynomial space `(|W| + 1) ^ e`. -/
theorem wmesc_exact_algorithm_time_complexity :
    ∃ e : ℕ, ComputableInO wmescSolve encWeightedSetSystem (encOption (encList encNat))
      (fun W => (1299 ^ W.sets.length / 1000 ^ W.sets.length + 1) *
        ((encWeightedSetSystem W).length + 1) ^ e)
      (fun W => ((encWeightedSetSystem W).length + 1) ^ e) := by
  let post : Option AlgVal → Option (List ℕ) := fun o => o.elim none fun v => v.map Prod.fst
  have hpost : ComputableInPolyTime post (encOption encAlgVal) (encOption (encList encNat)) :=
    optionElimWithInput id' (const none)
      (optionMapWithInput (snd _ _) ((fst _ _).comp (snd _ _)))
  have hfac := factorTimePolySpace_wmescRun.comp_ofPolyTime (fun _ => Nat.succ_pos _) hpost
  exact (hfac.congr (fun _ => rfl)).computableInO

/-- **Theorem 3.4 (decision-problem corollary, `arXiv:1302.5820`, `main_TH_2`)**:
`WeightedMutuallyExclusiveSetCover` is decided by `wmescDecide` (`wmescDecide_iff`) in
multi-tape Turing machine time $O^*(1.299^m)$ and polynomial space. -/
theorem wmescDecide_time_complexity :
    ∃ e : ℕ, ComputableInO wmescDecide encWeightedSetCover encBool
      (fun p => (1299 ^ p.1.sets.length / 1000 ^ p.1.sets.length + 1) *
        ((encWeightedSetCover p).length + 1) ^ e)
      (fun p => ((encWeightedSetCover p).length + 1) ^ e) := by
  let cLeaf := NativeCertificate.ofPolyTime computableInPolyTime_wmescLeaf
  let cFuel := NativeCertificate.ofPolyTime computableInPolyTime_wmescFuel
  let cRoot := NativeCertificate.ofPolyTime computableInPolyTime_rootNode
  let cRun := wmescScheme.certificate wmescScheme_polyTime cLeaf cFuel cRoot
  have hRunPre : (cRun.comp (NativeCertificate.ofPolyTime
      (fst encWeightedSetSystem encNat))).FactorTimePolySpace
      (fun p : WeightedSetSystem × ℕ => 1299 ^ p.1.sets.length / 1000 ^ p.1.sets.length + 1) :=
    factorTimePolySpace_wmescRun.comp_polyPre (fst encWeightedSetSystem encNat)
      (fun _ => Nat.succ_pos _)
  have hPair : ((cRun.comp (NativeCertificate.ofPolyTime
      (fst encWeightedSetSystem encNat))).prod
      (NativeCertificate.ofPolyTime (snd encWeightedSetSystem encNat))).FactorTimePolySpace
      (fun p : WeightedSetSystem × ℕ => 1299 ^ p.1.sets.length / 1000 ^ p.1.sets.length + 1) :=
    hRunPre.prod_same ((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (snd encWeightedSetSystem encNat)).mono (fun _ => Nat.succ_pos _))
  let post : Option AlgVal × ℕ → Bool := fun q =>
    q.1.elim false fun v => v.elim false fun r => decide (r.2 ≤ q.2)
  have hpost : ComputableInPolyTime post (encPair (encOption encAlgVal) encNat) encBool :=
    optionElimWithInput (fst _ _) (const false)
      (optionElimWithInput (snd _ _) (const false)
        (binary_le' ((snd _ _).comp (snd _ _))
          ((snd _ _).comp ((fst _ _).comp (fst _ _)))))
  exact ((hPair.comp_ofPolyTime (fun _ => Nat.succ_pos _) hpost).congr
    (fun _ => rfl)).computableInO

/-! ### Joint Non-Degenerate Non-Vacuity Witness -/

/-- Non-degenerate 3-element, 4-set weighted instance exercising `wmescSolve`, `wmescDecide`,
`IsMinWeightSetSystemMESC`, and `WeightedMutuallyExclusiveSetCover`. -/
@[expose] def nonVacuousInstance : WeightedSetSystem :=
  ⟨[0, 1, 2], [⟨[0, 1], 5⟩, ⟨[2], 3⟩, ⟨[0, 2], 7⟩, ⟨[0, 1, 2], 10⟩]⟩

/-- Joint non-vacuity witness: `nonVacuousInstance` has unique minimum-weight mutually exclusive
set cover `{[0, 1], [2]}` of weight `8`, decided affirmatively for budget `8` and negatively for
budget `7`. -/
theorem nonVacuousInstance_witness :
    (nonVacuousInstance, 8) ∈ WeightedMutuallyExclusiveSetCover ∧
    (nonVacuousInstance, 7) ∉ WeightedMutuallyExclusiveSetCover ∧
    wmescDecide (nonVacuousInstance, 8) = true ∧
    wmescDecide (nonVacuousInstance, 7) = false := by
  have h8 : (nonVacuousInstance, 8) ∈ WeightedMutuallyExclusiveSetCover := by
    rw [mem_WeightedMutuallyExclusiveSetCover_iff]
    refine ⟨{⟨0, by decide⟩, ⟨1, by decide⟩}, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      simp only [nonVacuousInstance, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, by simp, by simp [nonVacuousInstance]⟩
      · exact ⟨⟨0, by decide⟩, by simp, by simp [nonVacuousInstance]⟩
      · exact ⟨⟨1, by decide⟩, by simp, by simp [nonVacuousInstance]⟩
    · intro i hi u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp_all [nonVacuousInstance]; omega
      · simp_all [nonVacuousInstance]
    · intro i hi j hj hij u hui huj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact hij rfl
      · simp_all [nonVacuousInstance]
      · simp_all [nonVacuousInstance]
      · exact hij rfl
    · decide
  have h7 : (nonVacuousInstance, 7) ∉ WeightedMutuallyExclusiveSetCover := by
    rw [mem_WeightedMutuallyExclusiveSetCover_iff]
    rintro ⟨C, ⟨hcov, -, hpd⟩, hwt⟩
    obtain ⟨i1, hi1, h1⟩ := hcov 1 (by simp [nonVacuousInstance])
    obtain ⟨i2, hi2, h2⟩ := hcov 2 (by simp [nonVacuousInstance])
    have hi1_cases : i1 = ⟨0, by decide⟩ ∨ i1 = ⟨3, by decide⟩ := by
      fin_cases i1 <;> simp_all [nonVacuousInstance]
    have hi2_cases : i2 = ⟨1, by decide⟩ ∨ i2 = ⟨2, by decide⟩ ∨ i2 = ⟨3, by decide⟩ := by
      fin_cases i2 <;> simp_all [nonVacuousInstance]
    rcases hi1_cases with rfl | rfl
    · rcases hi2_cases with rfl | rfl | rfl
      · have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} :
            Finset (Fin nonVacuousInstance.sets.length)) ⊆ C := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset
          (f := fun i : Fin nonVacuousInstance.sets.length =>
            nonVacuousInstance.sets[i].weight) hsub
        have hsum : (∑ i ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩} :
            Finset (Fin nonVacuousInstance.sets.length)),
            nonVacuousInstance.sets[i].weight) = 8 := by
          rw [Finset.sum_pair (by decide)]; rfl
        rw [WeightedSetSystem.coverWeight] at hwt
        omega
      · exact hpd hi1 hi2 (by decide) 0 (by simp [nonVacuousInstance])
          (by simp [nonVacuousInstance])
      · exact hpd hi1 hi2 (by decide) 1 (by simp [nonVacuousInstance])
          (by simp [nonVacuousInstance])
    · have hsub : ({⟨3, by decide⟩} :
          Finset (Fin nonVacuousInstance.sets.length)) ⊆ C :=
        Finset.singleton_subset_iff.mpr hi1
      have hle := Finset.sum_le_sum_of_subset
        (f := fun i : Fin nonVacuousInstance.sets.length =>
          nonVacuousInstance.sets[i].weight) hsub
      have hsum : (∑ i ∈ ({⟨3, by decide⟩} : Finset (Fin nonVacuousInstance.sets.length)),
          nonVacuousInstance.sets[i].weight) = 10 := by
        rw [Finset.sum_singleton]; rfl
      rw [WeightedSetSystem.coverWeight] at hwt
      omega
  refine ⟨h8, h7, (wmescDecide_iff _).mpr h8, ?_⟩
  cases h : wmescDecide (nonVacuousInstance, 7)
  · rfl
  · exact absurd ((wmescDecide_iff _).mp h) h7

end Papers.arxiv_1302_5820
