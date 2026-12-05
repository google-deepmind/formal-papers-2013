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

public import Papers.arxiv_1309_4602.HardnessBuilders
public import Papers.arxiv_1309_4602.LabelCoverReduction
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semantic Correspondence, YES/NO Gap, and Budget Bounds for Padded Reductions

This module proves exact correspondence between the executable padded builders from
`HardnessBuilders` (`buildUniformMedianInst`, `buildLineMedianInst`, `buildValidMCSPInst`) and the
abstract reductions `mcspOfLabelCover`, `mcspToUniformMedian`, and the Section 4 line embedding,
yielding explicit validity, YES/NO gap specifications, and the `2 ^ (C_exp * r * (2 * log N + 2))`
budget upper bound.

## Main definitions

* `Papers.arxiv_1309_4602.hcPartitionSystem`: deterministic `(r, H.C)`-partition system induced
  by `polyPartitionSystem` on `Fin (hcNumZ r)`.

## Main results

* `Papers.arxiv_1309_4602.hcMem_correspondence`: exact membership bijection between `hcMem` and
  `mcspOfLabelCover`.
* `Papers.arxiv_1309_4602.buildUniformMedianInst_spec`,
  `Papers.arxiv_1309_4602.buildLineMedianInst_spec`,
  `Papers.arxiv_1309_4602.buildValidMCSPInst_spec`: exact validity and YES/NO gap theorems.
* `Papers.arxiv_1309_4602.exists_budget_exponent_const`: explicit exponential budget upper bound.
-/

public section

namespace Papers.arxiv_1309_4602

open Finset Cslib Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM ComputableInPolyTime

/-- The deterministic `(r, H.C)`-partition system on `Fin (hcNumZ r)` induced by
`polyPartitionSystem` and the canonical color bijection `H.C ≃ Fin (2 ^ (7 * L))`. -/
noncomputable def hcPartitionSystem (φ : CNF ℕ) {r : ℕ} (hr : 2 ≤ r) :
    PartitionSystem r (hypergraphLabelCoverOfCNF φ r).C (Fin (hcNumZ r)) := by
  let L := hadamardLen hadamardBlockMult r
  let p := hcPrime r
  have hp := hcPrime_spec r
  have hpr : r ≤ p := (le_max_left _ _).trans hp.2.1
  have hpd : 7 * L * r ^ 2 < p := by
    have h1 := (le_max_right r (7 * L * r ^ 2 + 1)).trans hp.2.1
    omega
  let P0 := polyPartitionSystem (by omega : 1 ≤ r) hp.1 hpr hpd
  have hpow : 128 ^ L = 2 ^ (7 * L) := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul]
  let eC : (hypergraphLabelCoverOfCNF φ r).C ≃ Fin (2 ^ (7 * L)) :=
    (Equiv.piCongrRight fun _ => equivSym128).trans
      ((equivDigits 128 L (by norm_num)).trans (finCongr hpow))
  exact
    { part := fun z c => P0.part z (eC c)
      rIntersecting := fun S hS j => by
        obtain ⟨z, hz⟩ := P0.rIntersecting (S.image eC)
          (Finset.card_image_le.trans hS) (fun c' => j (eC.symm c'))
        refine ⟨z, fun c hc => ?_⟩
        have h1 := hz (eC c) (Finset.mem_image_of_mem eC hc)
        simpa [eC.symm_apply_apply] using h1 }

private theorem hcPartitionSystem_part_val (φ : CNF ℕ) {r : ℕ} (hr : 2 ≤ r)
    (z : Fin (hcNumZ r)) (c : (hypergraphLabelCoverOfCNF φ r).C) :
    ((hcPartitionSystem φ hr).part z c).1 =
      polyPartNat r (7 * hadamardLen hadamardBlockMult r) (hcPrime r) z.1
        (equivDigits 128 (hadamardLen hadamardBlockMult r) (by norm_num)
          (fun t => equivSym128 (c t))).1 := by
  rcases z with ⟨zv, hzv⟩
  dsimp only [hcPartitionSystem]
  exact polyPartitionSystem_part_val _ _ _ _ ⟨zv, hzv⟩ _

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Exact bijection between the encoded MCSP instance `buildRawMCSPInst ((φ, r), B)` (when `B`
covers `hcNumU` and `hcNumX`) and `mcspOfLabelCover (hypergraphLabelCoverOfCNF φ r)
(hcPartitionSystem φ hr)`. -/
theorem hcMem_correspondence (φ : CNF ℕ) {r : ℕ} (hr : 2 ≤ r) :
    let G := baseGameDataOfCNF φ
    let H := hypergraphLabelCoverOfCNF φ r
    let P := hcPartitionSystem φ hr
    let hL : ∀ j : Fin r, Nonempty (H.L j) := fun j =>
      Fintype.card_pos_iff.mp (by
        rw [(theorem3_hypergraphLabelCover φ hr).2.2.2.2.1 j]; positivity)
    ∃ (eU : H.E × Fin (hcNumZ r) ≃ Fin (hcNumU G r))
      (eV : H.Vertex ≃ Fin (hcNumV G r))
      (eIdx : LabelCoverSetIdx H ≃ Fin (hcNumX G r)),
      (∀ x : LabelCoverSetIdx H, (eIdx x).1 / hcNumL r = (eV x.1).1) ∧
      (∀ (x : LabelCoverSetIdx H) (e : H.E × Fin (hcNumZ r)),
        hcMem G r (eIdx x).1 (eU e).1 = true ↔ e ∈ (mcspOfLabelCover H P hL).sets x) := by
  intro G H P hL
  let GB := baseGameOfCNF φ
  let L := hadamardLen hadamardBlockMult r
  let Lh := hadamardHalfLen hadamardBlockMult r
  have hspec := baseGameDataOfCNF_spec φ
  have hm₀ : G.edges.length = GB.m := hspec.2.2.1
  have hnL : G.nL = GB.nL := hspec.1
  have hnR : G.nR = GB.nR := hspec.2.1
  have hE_eq : hcNumE G r = GB.m ^ L := by rw [hcNumE_eq, hm₀]
  have hVp_eq : hcNumVpart G r = GB.nL ^ Lh * GB.nR ^ Lh := by rw [hcNumVpart_eq, hnL, hnR]
  have hZ_pos : 0 < hcNumZ r := Nat.pow_pos (hcPrime_spec r).1.pos
  have hVp_pos : 0 < hcNumVpart G r := by
    rw [hVp_eq]; exact Nat.mul_pos (Nat.pow_pos GB.hnL) (Nat.pow_pos GB.hnR)
  have hL_pos : 0 < hcNumL r := by
    rw [hcNumL_eq]; positivity
  let eE : H.E ≃ Fin (hcNumE G r) := (equivDigits GB.m L GB.hm).trans (finCongr hE_eq.symm)
  let eU : H.E × Fin (hcNumZ r) ≃ Fin (hcNumU G r) :=
    { toFun := fun p => ⟨(eE p.1).1 * hcNumZ r + p.2.1, by
        have h1 : (eE p.1).1 + 1 ≤ hcNumE G r := (eE p.1).2
        have h2 : p.2.1 < hcNumZ r := p.2.2
        change _ < hcNumE G r * hcNumZ r
        nlinarith⟩
      invFun := fun n =>
        (eE.symm ⟨n.1 / hcNumZ r, Nat.div_lt_of_lt_mul (lt_of_lt_of_le n.2 (Nat.mul_comm _ _).le)⟩,
         ⟨n.1 % hcNumZ r, Nat.mod_lt _ hZ_pos⟩)
      left_inv := fun ⟨h, z⟩ => by
        have hd : ((eE h).1 * hcNumZ r + z.1) / hcNumZ r = (eE h).1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hZ_pos, Nat.div_eq_of_lt z.2, add_zero]
        have hm : ((eE h).1 * hcNumZ r + z.1) % hcNumZ r = z.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt z.2]
        refine Prod.ext ?_ (Fin.ext hm)
        dsimp only
        have hfin : (⟨((eE h).1 * hcNumZ r + z.1) / hcNumZ r, by rw [hd]; exact (eE h).2⟩ :
            Fin (hcNumE G r)) = eE h := Fin.ext hd
        rw [hfin, eE.symm_apply_apply]
      right_inv := fun n => by
        ext
        change (eE (eE.symm _)).1 * hcNumZ r + n.1 % hcNumZ r = n.1
        rw [eE.apply_symm_apply, Nat.mul_comm]
        exact Nat.div_add_mod n.1 (hcNumZ r) }
  let eVpart (j : Fin r) : H.V j ≃ Fin (hcNumVpart G r) :=
    (equivBoolChoiceCode (codewordBit hadamardBlockMult r j) GB.hnL GB.hnR
      (card_codewordBit_eq hadamardBlockMult hr j false)
      (card_codewordBit_eq hadamardBlockMult hr j true)).trans (finCongr hVp_eq.symm)
  let eV : H.Vertex ≃ Fin (hcNumV G r) :=
    { toFun := fun v => ⟨v.1.1 * hcNumVpart G r + (eVpart v.1 v.2).1, by
        have h1 : v.1.1 + 1 ≤ r := v.1.2
        have h2 : (eVpart v.1 v.2).1 < hcNumVpart G r := (eVpart v.1 v.2).2
        change _ < r * hcNumVpart G r
        nlinarith⟩
      invFun := fun n =>
        let j : Fin r := ⟨n.1 / hcNumVpart G r,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_le n.2 (Nat.mul_comm _ _).le)⟩
        ⟨j, (eVpart j).symm ⟨n.1 % hcNumVpart G r, Nat.mod_lt _ hVp_pos⟩⟩
      left_inv := fun ⟨j, v⟩ => by
        have hdiv : (j.1 * hcNumVpart G r + (eVpart j v).1) / hcNumVpart G r = j.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hVp_pos, Nat.div_eq_of_lt (eVpart j v).2, add_zero]
        have hmod : (j.1 * hcNumVpart G r + (eVpart j v).1) % hcNumVpart G r = (eVpart j v).1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (eVpart j v).2]
        have hj : (⟨(j.1 * hcNumVpart G r + (eVpart j v).1) / hcNumVpart G r,
            by rw [hdiv]; exact j.2⟩ : Fin r) = j := Fin.ext hdiv
        dsimp only
        have hsig : ∀ (j' : Fin r) (k : Fin (hcNumVpart G r)),
            j' = j → k = eVpart j v → (⟨j', (eVpart j').symm k⟩ : H.Vertex) = ⟨j, v⟩ := by
          rintro j' k rfl rfl; simp
        exact hsig _ _ hj (Fin.ext hmod)
      right_inv := fun n => by
        ext
        dsimp only
        rw [Equiv.apply_symm_apply, Nat.mul_comm]
        exact Nat.div_add_mod n.1 (hcNumVpart G r) }
  let eLpart (j : Fin r) : H.L j ≃ Fin (hcNumL r) :=
    (Equiv.piCongrRight fun t =>
      { toFun := fun x => x.map equivPair16384 equivSym128
        invFun := fun x => x.map equivPair16384.symm equivSym128.symm
        left_inv := fun x => by
          have hinv : ∀ (c : Bool) (y : BoolChoice c (SelectedAlphabet × SelectedAlphabet)
              SelectedAlphabet),
              (y.map equivPair16384 equivSym128).map equivPair16384.symm equivSym128.symm = y := by
            rintro (_ | _) y
            · exact equivPair16384.symm_apply_apply y
            · exact equivSym128.symm_apply_apply y
          exact hinv _ x
        right_inv := fun x => by
          have hinv : ∀ (c : Bool) (y : BoolChoice c (Fin 16384) (Fin 128)),
              (y.map equivPair16384.symm equivSym128.symm).map equivPair16384 equivSym128 = y := by
            rintro (_ | _) y
            · exact equivPair16384.apply_symm_apply y
            · exact equivSym128.apply_symm_apply y
          exact hinv _ x }).trans
      (equivBoolChoiceCode (codewordBit hadamardBlockMult r j)
        (by norm_num : 0 < 16384) (by norm_num : 0 < 128)
        (card_codewordBit_eq hadamardBlockMult hr j false)
        (card_codewordBit_eq hadamardBlockMult hr j true))
  let eIdx : LabelCoverSetIdx H ≃ Fin (hcNumX G r) :=
    { toFun := fun x => ⟨(eV x.1).1 * hcNumL r + (eLpart x.1.1 x.2).1, by
        have h1 : (eV x.1).1 + 1 ≤ hcNumV G r := (eV x.1).2
        have h2 : (eLpart x.1.1 x.2).1 < hcNumL r := (eLpart x.1.1 x.2).2
        change _ < hcNumV G r * hcNumL r
        nlinarith⟩
      invFun := fun n =>
        let v := eV.symm ⟨n.1 / hcNumL r,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_le n.2 (Nat.mul_comm _ _).le)⟩
        ⟨v, (eLpart v.1).symm ⟨n.1 % hcNumL r, Nat.mod_lt _ hL_pos⟩⟩
      left_inv := fun ⟨v, ℓ⟩ => by
        have hdiv : ((eV v).1 * hcNumL r + (eLpart v.1 ℓ).1) / hcNumL r = (eV v).1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (eLpart v.1 ℓ).2, add_zero]
        have hmod : ((eV v).1 * hcNumL r + (eLpart v.1 ℓ).1) % hcNumL r = (eLpart v.1 ℓ).1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (eLpart v.1 ℓ).2]
        have hv : eV.symm ⟨((eV v).1 * hcNumL r + (eLpart v.1 ℓ).1) / hcNumL r,
            by rw [hdiv]; exact (eV v).2⟩ = v := by
          have hfin : (⟨((eV v).1 * hcNumL r + (eLpart v.1 ℓ).1) / hcNumL r,
              by rw [hdiv]; exact (eV v).2⟩ : Fin (hcNumV G r)) = eV v := Fin.ext hdiv
          rw [hfin, eV.symm_apply_apply]
        dsimp only
        have hsig : ∀ (v' : H.Vertex) (k : Fin (hcNumL r)),
            v' = v → k = eLpart v.1 ℓ → (⟨v', (eLpart v'.1).symm k⟩ : LabelCoverSetIdx H) =
              ⟨v, ℓ⟩ := by
          rintro v' k rfl rfl; simp
        exact hsig _ _ hv (Fin.ext hmod)
      right_inv := fun n => by
        ext
        dsimp only
        rw [eV.apply_symm_apply, Equiv.apply_symm_apply, Nat.mul_comm]
        exact Nat.div_add_mod n.1 (hcNumL r) }
  refine ⟨eU, eV, eIdx, fun x => ?_, fun ⟨⟨j, v⟩, ℓ⟩ ⟨h, z⟩ => ?_⟩
  · change ((eV x.1).1 * hcNumL r + (eLpart x.1.1 x.2).1) / hcNumL r = (eV x.1).1
    rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (eLpart x.1.1 x.2).2, add_zero]
  · rw [mem_mcspOfLabelCover_sets, hcMem_eq]
    dsimp only
    have he_div : (eU (h, z)).1 / hcPrime r ^ (r + 1) = (eE h).1 := by
      change ((eE h).1 * hcNumZ r + z.1) / hcNumZ r = (eE h).1
      rw [Nat.mul_comm, Nat.mul_add_div hZ_pos, Nat.div_eq_of_lt z.2, add_zero]
    have he_mod : (eU (h, z)).1 % hcPrime r ^ (r + 1) = z.1 := by
      change ((eE h).1 * hcNumZ r + z.1) % hcNumZ r = z.1
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt z.2]
    have hi_div : (eIdx ⟨⟨j, v⟩, ℓ⟩).1 / (16384 ^ Lh * 128 ^ Lh) = (eV ⟨j, v⟩).1 := by
      change ((eV ⟨j, v⟩).1 * hcNumL r + (eLpart j ℓ).1) / hcNumL r = (eV ⟨j, v⟩).1
      rw [Nat.mul_comm, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (eLpart j ℓ).2, add_zero]
    have hi_mod : (eIdx ⟨⟨j, v⟩, ℓ⟩).1 % (16384 ^ Lh * 128 ^ Lh) = (eLpart j ℓ).1 := by
      change ((eV ⟨j, v⟩).1 * hcNumL r + (eLpart j ℓ).1) % hcNumL r = (eLpart j ℓ).1
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (eLpart j ℓ).2]
    have hv_div : (eV ⟨j, v⟩).1 / (G.nL ^ Lh * G.nR ^ Lh) = j.1 := by
      change (j.1 * hcNumVpart G r + (eVpart j v).1) / hcNumVpart G r = j.1
      rw [Nat.mul_comm, Nat.mul_add_div hVp_pos, Nat.div_eq_of_lt (eVpart j v).2, add_zero]
    have hv_mod : (eV ⟨j, v⟩).1 % (G.nL ^ Lh * G.nR ^ Lh) = (eVpart j v).1 := by
      change (j.1 * hcNumVpart G r + (eVpart j v).1) % hcNumVpart G r = (eVpart j v).1
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (eVpart j v).2]
    change (hcFold G r _ _ _ _ _ _).1 && decide (polyPartNat r (7 * L) (hcPrime r) _ _ = _) = true ↔
      _
    rw [he_div, he_mod, hi_div, hi_mod, hv_div, hv_mod, hnL]
    have hfold := hcFold_spec φ hr j h v ℓ
    change hcFold G r j.1 (eE h).1 ((eVpart j v).1 % GB.nL ^ Lh) ((eVpart j v).1 / GB.nL ^ Lh)
      ((eLpart j ℓ).1 % 16384 ^ Lh) ((eLpart j ℓ).1 / 16384 ^ Lh) = _ at hfold
    rw [hfold]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hpart_val := hcPartitionSystem_part_val φ hr z (H.proj h j ℓ)
    rw [Fin.ext_iff, hpart_val]

/-- Shared basic size invariants for the three padded reduction specifications: `2 ≤ hcNumL r`,
`0 < hcNumV G r`, and `hcNumV G r < hcNumX G r`. -/
private theorem hcReduction_sizes (φ : CNF ℕ) {r : ℕ} (hr : 2 ≤ r) :
    2 ≤ hcNumL r ∧ 0 < hcNumV (baseGameDataOfCNF φ) r ∧
      hcNumV (baseGameDataOfCNF φ) r < hcNumX (baseGameDataOfCNF φ) r := by
  have hth3 := theorem3_hypergraphLabelCover φ hr
  obtain ⟨-, eV, -, -, -⟩ := hcMem_correspondence φ hr
  have hLh_pos : 1 ≤ hadamardHalfLen hadamardBlockMult r := by
    rw [hadamardHalfLen_eq_mul]
    have h1 := hadamardBlockMult_pos
    have h2 : 1 ≤ 2 ^ hadamardBits r := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hL2 : 2 ≤ hcNumL r := by
    rw [hcNumL_eq]
    have h1 : 1 ≤ 16384 ^ hadamardHalfLen hadamardBlockMult r := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ≤ 128 ^ hadamardHalfLen hadamardBlockMult r :=
      (by norm_num : 2 ≤ 128 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) hLh_pos)
    nlinarith
  have hV_pos : 0 < hcNumV (baseGameDataOfCNF φ) r := by
    rw [← Fintype.card_fin (hcNumV (baseGameDataOfCNF φ) r), ← Fintype.card_congr eV]
    exact hth3.2.2.2.1
  have hVX_lt : hcNumV (baseGameDataOfCNF φ) r < hcNumX (baseGameDataOfCNF φ) r := by
    rw [hcNumX_eq]; nlinarith
  exact ⟨hL2, hV_pos, hVX_lt⟩

/-- Specification of `buildUniformMedianInst ((φ, r), B)` whenever `2 ≤ r` and `B` covers the
instance sizes: valid uniform metric, `clientSets.length = hcNumU`, YES-opt `≤ 1`, and
NO-opt `≥ r` (for `37 ≤ r`). -/
theorem buildUniformMedianInst_spec (φ : CNF ℕ) {r B : ℕ} (hr : 2 ≤ r)
    (hBU : hcNumU (baseGameDataOfCNF φ) r ≤ B) (hBX : hcNumX (baseGameDataOfCNF φ) r ≤ B) :
    let I := buildUniformMedianInst ((φ, r), B)
    I.IsUniformInst ∧
    I.clientSets.length = hcNumU (baseGameDataOfCNF φ) r ∧
    (∀ u v : ℕ, ∃ d : ℕ, I.distAt u v = (d : ℚ)) ∧
    (φ.Satisfiable → I.opt ≤ 1) ∧
    (¬ φ.Satisfiable → 37 ≤ r → (r : ℝ) ≤ I.opt) := by
  intro I
  obtain ⟨-, hV_pos, hVX_lt⟩ := hcReduction_sizes φ hr
  set G := baseGameDataOfCNF φ with hG_def
  let H := hypergraphLabelCoverOfCNF φ r
  let P := hcPartitionSystem φ hr
  have hth3 := theorem3_hypergraphLabelCover φ hr
  have hL : ∀ j : Fin r, Nonempty (H.L j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [hth3.2.2.2.2.1 j]; positivity)
  have hM := hcMem_correspondence φ hr
  dsimp only at hM
  rw [← hG_def] at hM
  obtain ⟨eU, eV, eIdx, -, hmem⟩ := hM
  have hcapU : min B (hcNumU G r) = hcNumU G r := Nat.min_eq_right hBU
  have hcapX : min B (hcNumX G r) = hcNumX G r := Nat.min_eq_right hBX
  let Mraw := buildRawMCSPInst ((φ, r), B)
  have hMraw_sets_eq : Mraw.sets = (List.range (hcNumX G r)).map fun i =>
      (List.range (hcNumU G r)).filter fun e => hcMem G r i e := by
    rw [show Mraw.sets = _ from buildRawMCSPInst_sets φ r B, ← hG_def, hcapX, hcapU]
  have hMraw_sets : Mraw.sets.length = hcNumX G r := by
    rw [hMraw_sets_eq, List.length_map, List.length_range]
  have hMraw_t : Mraw.t = hcNumV G r := by
    rw [show Mraw.t = _ from buildRawMCSPInst_t φ r B, ← hG_def, hcapX, Nat.min_eq_right hVX_lt.le]
  have hMraw_U : Mraw.univSize = hcNumU G r := by
    rw [show Mraw.univSize = _ from buildRawMCSPInst_univSize φ r B, ← hG_def, hcapU]
  have hI_eq : I = mcspToUniformMedian Mraw := by
    apply RobustKMedianInst.ext
    · rw [show I.numLocs = _ from buildUniformMedianInst_numLocs φ r B,
        mcspToUniformMedian_numLocs, ← hG_def, hcapX, hMraw_sets]
    · rw [show I.clientSets = _ from buildUniformMedianInst_clientSets φ r B,
        mcspToUniformMedian_clientSets, ← hG_def, hcapU, hcapX, hMraw_U, hMraw_sets, hMraw_sets_eq]
      refine List.map_congr_left fun e he => ?_
      refine List.filter_congr fun i hi => ?_
      have hi_lt : i < hcNumX G r := List.mem_range.mp hi
      have he_lt : e < hcNumU G r := List.mem_range.mp he
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi_lt,
        List.mem_filter, he_lt]
    · rw [show I.dist = _ from buildUniformMedianInst_dist φ r B, mcspToUniformMedian_dist,
        ← hG_def, hcapX, hMraw_sets]
    · rw [show I.k = _ from buildUniformMedianInst_k φ r B, mcspToUniformMedian_k, ← hG_def,
        hcapX, hMraw_sets, hMraw_t, Nat.min_eq_right hVX_lt.le]
  have hU_inst : I.IsUniformInst := by
    rw [hI_eq]
    exact isUniformInst_mcspToUniformMedian (by rw [hMraw_t, hMraw_sets]; exact hVX_lt)
  have hint : ∀ u v : ℕ, ∃ d : ℕ, I.distAt u v = (d : ℚ) := fun u v => by
    by_cases hu : u < I.numLocs
    · by_cases hv : v < I.numLocs
      · rw [hU_inst.uniform u hu v hv]
        split_ifs
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
      · refine ⟨0, ?_⟩
        rw [RobustKMedianInst.distAt_eq]
        have hlen := hU_inst.valid.row_length u hu
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : (I.dist.getD u []).length ≤ v)]
        simp
    · refine ⟨0, ?_⟩
      rw [RobustKMedianInst.distAt_eq]
      have hlen := hU_inst.valid.dist_length
      rw [List.getD_eq_getElem?_getD (l := I.dist),
        List.getElem?_eq_none (by omega : I.dist.length ≤ u)]
      simp
  -- Transport MCSP congestion between `Mraw` and `mcspOfLabelCover H P hL`.
  have hMraw_mem : ∀ (x : LabelCoverSetIdx H) (e : H.E × Fin (hcNumZ r)),
      (eU e).1 ∈ Mraw.sets.getD (eIdx x).1 [] ↔ e ∈ (mcspOfLabelCover H P hL).sets x := by
    intro x e
    rw [← hmem x e, hMraw_sets_eq]
    simp [List.getD_eq_getElem?_getD, List.mem_filter, (eU e).2]
  have hMraw_opt_le : ∀ (X' : Finset (LabelCoverSetIdx H)),
      X'.card = (mcspOfLabelCover H P hL).t →
      Mraw.opt ≤ (mcspOfLabelCover H P hL).congestion X' := by
    intro X' hX'
    let Ilist := (X'.image fun x => (eIdx x).1).toList
    have hFeas : Mraw.Feasible Ilist := by
      refine ⟨Finset.nodup_toList _, ?_, ?_⟩
      · rw [Finset.length_toList, Finset.card_image_of_injective _
          (fun a b h => eIdx.injective (Fin.ext h)), hX', hMraw_t, mcspOfLabelCover_t]
        rw [← Fintype.card_fin (hcNumV G r)]
        exact Fintype.card_congr eV
      · intro i hi
        rw [Finset.mem_toList] at hi
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
        rw [hMraw_sets]; exact (eIdx x).2
    refine (Mraw.opt_le (by rw [hMraw_t, hMraw_sets]; exact hVX_lt.le) hFeas).trans ?_
    rw [MCSPInst.congestion_eq_sup, MCSPInstance.congestion_eq_sup]
    refine Finset.sup_le fun u _ => ?_
    let e := eU.symm ⟨u.1, hMraw_U ▸ u.2⟩
    have hu_eq : (eU e).1 = u.1 := congrArg Fin.val (eU.apply_symm_apply _)
    have hcong_eq : Mraw.congestionAt Ilist u.1 = (mcspOfLabelCover H P hL).congestionAt X' e := by
      rw [MCSPInst.congestionAt_eq_countP, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hFeas.nodup.filter _),
          MCSPInstance.congestionAt_eq_card_filter]
      have hmap : (X'.filter fun x => e ∈ (mcspOfLabelCover H P hL).sets x).image
          (fun x => (eIdx x).1) =
            (Ilist.filter fun i => decide (u.1 ∈ Mraw.sets.getD i [])).toFinset := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq, Ilist, Finset.mem_toList]
        constructor
        · rintro ⟨x, ⟨hx, he⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, hu_eq ▸ (hMraw_mem x e).mpr he⟩
        · rintro ⟨⟨x, hx, rfl⟩, he⟩
          exact ⟨x, ⟨hx, (hMraw_mem x e).mp (hu_eq.symm ▸ he)⟩, rfl⟩
      rw [← hmap, Finset.card_image_of_injective _ (fun a b h => eIdx.injective (Fin.ext h))]
    rw [hcong_eq]
    exact Finset.le_sup (f := (mcspOfLabelCover H P hL).congestionAt X') (Finset.mem_univ e)
  have hMraw_cong_ge : ∀ (Ilist : List ℕ), Mraw.Feasible Ilist →
      ∃ X' : Finset (LabelCoverSetIdx H), X'.card = (mcspOfLabelCover H P hL).t ∧
        (mcspOfLabelCover H P hL).congestion X' ≤ Mraw.congestion Ilist := by
    intro Ilist hFeas
    let X' : Finset (LabelCoverSetIdx H) :=
      Finset.univ.filter fun x => (eIdx x).1 ∈ Ilist
    have hcard : X'.card = (mcspOfLabelCover H P hL).t := by
      have hmap : X'.image (fun x => (eIdx x).1) = Ilist.toFinset := by
        ext i
        simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset]
        exact ⟨fun ⟨x, hx, hxi⟩ => hxi ▸ hx,
          fun hi => ⟨eIdx.symm ⟨i, hMraw_sets ▸ hFeas.mem_lt i hi⟩,
            by simpa using hi, by simp⟩⟩
      rw [← Finset.card_image_of_injective _ (fun a b h => eIdx.injective (Fin.ext h)), hmap,
        List.toFinset_card_of_nodup hFeas.nodup, hFeas.length_eq, hMraw_t, mcspOfLabelCover_t]
      rw [← Fintype.card_fin (hcNumV G r)]
      exact (Fintype.card_congr eV).symm
    refine ⟨X', hcard, ?_⟩
    rw [MCSPInstance.congestion_eq_sup, MCSPInst.congestion_eq_sup]
    refine Finset.sup_le fun e _ => ?_
    let u : Fin Mraw.univSize := ⟨(eU e).1, hMraw_U.symm ▸ (eU e).2⟩
    have hcong_eq : (mcspOfLabelCover H P hL).congestionAt X' e = Mraw.congestionAt Ilist u.1 := by
      rw [MCSPInst.congestionAt_eq_countP, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hFeas.nodup.filter _),
          MCSPInstance.congestionAt_eq_card_filter]
      have hmap : (X'.filter fun x => e ∈ (mcspOfLabelCover H P hL).sets x).image
          (fun x => (eIdx x).1) =
            (Ilist.filter fun i => decide (u.1 ∈ Mraw.sets.getD i [])).toFinset := by
        ext i
        simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨x, ⟨hx, he⟩, rfl⟩
          exact ⟨hx, (hMraw_mem x e).mpr he⟩
        · rintro ⟨hi, he⟩
          let x := eIdx.symm ⟨i, hMraw_sets ▸ hFeas.mem_lt i hi⟩
          have hx : (eIdx x).1 = i := by simp [x]
          refine ⟨x, ⟨hx.symm ▸ hi, (hMraw_mem x e).mp (hx ▸ he)⟩, hx⟩
      rw [← hmap, Finset.card_image_of_injective _ (fun a b h => eIdx.injective (Fin.ext h))]
    rw [hcong_eq]
    exact Finset.le_sup (f := fun u : Fin Mraw.univSize => Mraw.congestionAt Ilist u.1)
      (Finset.mem_univ u)
  refine ⟨hU_inst, by
    rw [show I.clientSets = _ from buildUniformMedianInst_clientSets φ r B, ← hG_def, hcapU,
      List.length_map, List.length_range], hint, ?_, ?_⟩
  · intro hsat
    obtain ⟨σ, hσ⟩ := hth3.2.2.2.2.2.2.2.2.1 hsat
    obtain ⟨X', hcard, -, hcong⟩ := mcspOfLabelCover_yes H P hL (by omega) hσ
    have hMopt : Mraw.opt ≤ 1 := (hMraw_opt_le X' hcard).trans hcong
    obtain ⟨Ilist, hFeas, hIopt⟩ := Mraw.exists_opt (by rw [hMraw_t, hMraw_sets]; exact hVX_lt.le)
    let F := (List.range Mraw.sets.length).filter fun i => decide (i ∉ Ilist)
    have hF : (mcspToUniformMedian Mraw).Feasible F := by
      refine ⟨List.nodup_range.filter _, ?_,
        fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1⟩
      have hdisj : Disjoint F.toFinset Ilist.toFinset := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have hm := (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
        simp [List.mem_toFinset.mp h2] at hm
      have hunion : F.toFinset ∪ Ilist.toFinset = (List.range Mraw.sets.length).toFinset := by
        ext i; simp only [F, Finset.mem_union, List.mem_toFinset, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact ⟨fun h => h.elim And.left (hFeas.mem_lt i),
          fun hi => if h : i ∈ Ilist then Or.inr h else Or.inl ⟨hi, h⟩⟩
      have hsum : F.length + Ilist.length = Mraw.sets.length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
          ← List.toFinset_card_of_nodup hFeas.nodup, ← Finset.card_union_of_disjoint hdisj,
          hunion, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      have hlen := hFeas.length_eq
      change F.length = Mraw.sets.length - Mraw.t
      omega
    have hlift_eq : (liftUniformMedianSol Mraw F).toFinset = Ilist.toFinset := by
      ext i
      rw [liftUniformMedianSol_eq_filter]
      simp only [F, List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq, not_and, not_not]
      exact ⟨fun ⟨hi, h⟩ => h hi, fun hi => ⟨hFeas.mem_lt i hi, fun _ => hi⟩⟩
    have hcong_same : Mraw.congestion (liftUniformMedianSol Mraw F) = Mraw.congestion Ilist := by
      have ht_lt : Mraw.t < Mraw.sets.length := by rw [hMraw_t, hMraw_sets]; exact hVX_lt
      rw [Mraw.congestion_eq_sup, Mraw.congestion_eq_sup]
      refine Finset.sup_congr rfl fun e _ => ?_
      rw [MCSPInst.congestionAt_eq_countP, MCSPInst.congestionAt_eq_countP,
        List.countP_eq_length_filter, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((feasible_liftUniformMedianSol ht_lt hF).nodup.filter _),
        ← List.toFinset_card_of_nodup (hFeas.nodup.filter _)]
      congr 1; ext i; simp only [List.mem_toFinset, List.mem_filter]
      have := congrArg (i ∈ ·) hlift_eq; simp only [List.mem_toFinset] at this; rw [this]
    rw [hI_eq]
    calc (mcspToUniformMedian Mraw).opt
        ≤ ((mcspToUniformMedian Mraw).objRat F : ℝ) :=
          RobustKMedianInst.opt_le (hI_eq ▸ hU_inst.valid) hF
      _ = (Mraw.congestion (liftUniformMedianSol Mraw F) : ℝ) :=
          (cost_liftUniformMedianSol_eq (by rw [hMraw_t, hMraw_sets]; exact hVX_lt) hF).symm
      _ = (Mraw.congestion Ilist : ℝ) := by rw [hcong_same]
      _ = (Mraw.opt : ℝ) := by exact_mod_cast hIopt
      _ ≤ 1 := by exact_mod_cast hMopt
  · intro hunsat hr37
    obtain ⟨F, hF, hFopt⟩ := RobustKMedianInst.exists_opt hU_inst.valid
    rw [hI_eq] at hF hFopt ⊢
    have hFeas := feasible_liftUniformMedianSol (by rw [hMraw_t, hMraw_sets]; exact hVX_lt) hF
    obtain ⟨X', hcard, hcong_le⟩ := hMraw_cong_ge _ hFeas
    have hno := mcspOfLabelCover_no H P hL (by omega) hth3.2.1 hth3.1 hth3.2.2.1
      (hth3.2.2.2.2.2.2.2.2.2 hunsat) (r_pow_seven_mul_half_pow_lt_one hr37) hcard
    rw [← hFopt, ← cost_liftUniformMedianSol_eq (by rw [hMraw_t, hMraw_sets]; exact hVX_lt) hF]
    exact_mod_cast hno.trans hcong_le

/-- Specification of `buildLineMedianInst ((φ, r), B)` whenever `2 ≤ r` and `B` covers the
instance sizes: valid line metric, `clientSets.length = hcNumU`, YES-opt `≤ 1`, and
NO-opt `≥ r` (for `37 ≤ r`). -/
theorem buildLineMedianInst_spec (φ : CNF ℕ) {r B : ℕ} (hr : 2 ≤ r)
    (hBU : hcNumU (baseGameDataOfCNF φ) r ≤ B) (hBX : hcNumX (baseGameDataOfCNF φ) r ≤ B) :
    let I := buildLineMedianInst ((φ, r), B)
    I.IsLineInst ∧
    I.clientSets.length = hcNumU (baseGameDataOfCNF φ) r ∧
    (∀ u v : ℕ, ∃ d : ℕ, I.distAt u v = (d : ℚ)) ∧
    (φ.Satisfiable → I.opt ≤ 1) ∧
    (¬ φ.Satisfiable → 37 ≤ r → (r : ℝ) ≤ I.opt) := by
  intro I
  obtain ⟨hL2, hV_pos, hVX_lt⟩ := hcReduction_sizes φ hr
  have hM := hcMem_correspondence φ hr
  set G := baseGameDataOfCNF φ with hG_def
  dsimp only at hM
  obtain ⟨eU, eV, eIdx, heIdx_div, hmem⟩ := hM
  let H := hypergraphLabelCoverOfCNF φ r
  let P := hcPartitionSystem φ hr
  have hth3 := theorem3_hypergraphLabelCover φ hr
  have hL : ∀ j : Fin r, Nonempty (H.L j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [hth3.2.2.2.2.1 j]; positivity)
  have hcapU : min B (hcNumU G r) = hcNumU G r := Nat.min_eq_right hBU
  have hcapX : min B (hcNumX G r) = hcNumX G r := Nat.min_eq_right hBX
  have hI_numLocs : I.numLocs = hcNumX G r := by
    rw [show I.numLocs = _ from buildLineMedianInst_numLocs φ r B, ← hG_def, hcapX]
  have hI_k : I.k = hcNumX G r - hcNumV G r := by
    rw [show I.k = _ from buildLineMedianInst_k φ r B, ← hG_def, hcapX, Nat.min_eq_right hVX_lt.le]
  have hI_clientSets : I.clientSets = (List.range (hcNumU G r)).map fun e =>
      (List.range (hcNumX G r)).filter fun i => hcMem G r i e := by
    rw [show I.clientSets = _ from buildLineMedianInst_clientSets φ r B, ← hG_def, hcapU, hcapX]
  have hI_dist : I.dist = (List.range (hcNumX G r)).map fun u =>
      (List.range (hcNumX G r)).map fun v =>
        let cu := lineCoordNat (hcNumL r) u
        let cv := lineCoordNat (hcNumL r) v
        ((if cu ≤ cv then cv - cu else cu - cv : ℕ) : ℚ) := by
    rw [show I.dist = _ from buildLineMedianInst_dist φ r B, ← hG_def, hcapX]
  have hcoord_inj : Function.Injective (lineCoordNat (hcNumL r)) := by
    intro u v h
    rw [lineCoordNat_eq, lineCoordNat_eq] at h
    have hL_pos : 0 < hcNumL r := by omega
    have hu_mod := Nat.mod_lt u hL_pos
    have hv_mod := Nat.mod_lt v hL_pos
    have hdiv : u / hcNumL r = v / hcNumL r := by
      rcases lt_trichotomy (u / hcNumL r) (v / hcNumL r) with hlt | heq | hgt
      · exfalso
        have hstep : (u / hcNumL r + 1) * (hcNumL r + 1) ≤ (v / hcNumL r) * (hcNumL r + 1) :=
          Nat.mul_le_mul_right _ hlt
        have hlt2 : (u / hcNumL r) * (hcNumL r + 1) + u % hcNumL r <
            (u / hcNumL r + 1) * (hcNumL r + 1) := by
          rw [add_mul, one_mul]; omega
        omega
      · exact heq
      · exfalso
        have hstep : (v / hcNumL r + 1) * (hcNumL r + 1) ≤ (u / hcNumL r) * (hcNumL r + 1) :=
          Nat.mul_le_mul_right _ hgt
        have hlt2 : (v / hcNumL r) * (hcNumL r + 1) + v % hcNumL r <
            (v / hcNumL r + 1) * (hcNumL r + 1) := by
          rw [add_mul, one_mul]; omega
        omega
    have hmod : u % hcNumL r = v % hcNumL r := by nlinarith
    have hu := Nat.div_add_mod u (hcNumL r)
    have hv := Nat.div_add_mod v (hcNumL r)
    rw [← hu, ← hv, hdiv, hmod]
  have hdistAt : ∀ u < hcNumX G r, ∀ v < hcNumX G r,
      I.distAt u v =
        ((if lineCoordNat (hcNumL r) u ≤ lineCoordNat (hcNumL r) v then
            lineCoordNat (hcNumL r) v - lineCoordNat (hcNumL r) u
          else lineCoordNat (hcNumL r) u - lineCoordNat (hcNumL r) v : ℕ) : ℚ) := by
    intro u hu v hv
    rw [RobustKMedianInst.distAt_eq, hI_dist]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      List.getElem?_range hv]
  have hdistReal : ∀ u < hcNumX G r, ∀ v < hcNumX G r,
      (I.distAt u v : ℝ) = |(lineCoordNat (hcNumL r) u : ℝ) - (lineCoordNat (hcNumL r) v : ℝ)| := by
    intro u hu v hv
    rw [hdistAt u hu v hv]
    split_ifs with hle
    · rw [Rat.cast_natCast, Nat.cast_sub hle, abs_sub_comm, abs_of_nonneg (by
        have : (lineCoordNat (hcNumL r) u : ℝ) ≤ (lineCoordNat (hcNumL r) v : ℝ) := by
          exact_mod_cast hle
        linarith)]
    · have hlt : lineCoordNat (hcNumL r) v ≤ lineCoordNat (hcNumL r) u := by omega
      rw [Rat.cast_natCast, Nat.cast_sub hlt, abs_of_nonneg (by
        have : (lineCoordNat (hcNumL r) v : ℝ) ≤ (lineCoordNat (hcNumL r) u : ℝ) := by
          exact_mod_cast hlt
        linarith)]
  have hLine : I.IsLineInst := by
    have hvalid : I.IsValidMetric := by
      refine ⟨by rw [hI_numLocs]; omega,
        by rw [hI_k]; omega,
        by rw [hI_k, hI_numLocs]; omega,
        by rw [hI_numLocs, hI_dist, List.length_map, List.length_range],
        fun u hu => by
          rw [hI_numLocs] at hu ⊢
          rw [hI_dist]
          simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu],
        fun u hu => by
          rw [hI_numLocs] at hu
          rw [hdistAt u hu u hu]; simp,
        fun u hu v hv h0 => by
          rw [hI_numLocs] at hu hv
          have hr0 : (I.distAt u v : ℝ) = 0 := by exact_mod_cast h0
          rw [hdistReal u hu v hv, abs_eq_zero, sub_eq_zero] at hr0
          exact hcoord_inj (by exact_mod_cast hr0),
        fun u hu v hv => by
          rw [hI_numLocs] at hu hv
          exact_mod_cast (by
            rw [hdistReal u hu v hv, hdistReal v hv u hu, abs_sub_comm] :
            (I.distAt u v : ℝ) = (I.distAt v u : ℝ)),
        fun u hu v hv => by
          rw [hI_numLocs] at hu hv
          rw [hdistAt u hu v hv]; positivity,
        fun u hu v hv w hw => by
          rw [hI_numLocs] at hu hv hw
          exact_mod_cast (by
            rw [hdistReal u hu w hw, hdistReal u hu v hv, hdistReal v hv w hw]
            exact abs_sub_le _ _ _ : (I.distAt u w : ℝ) ≤ (I.distAt u v : ℝ) + (I.distAt v w : ℝ)),
        fun S hS => by
          rw [hI_clientSets] at hS
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp hS
          exact List.nodup_range.filter _,
        fun S hS v hv => by
          rw [hI_clientSets] at hS
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp hS
          rw [hI_numLocs]
          exact List.mem_range.mp (List.mem_filter.mp hv).1⟩
    refine ⟨hvalid, ⟨fun u => (lineCoordNat (hcNumL r) u.1 : ℝ), fun u v => ?_⟩⟩
    exact hdistReal u.1 (hI_numLocs ▸ u.2) v.1 (hI_numLocs ▸ v.2)
  have hint : ∀ u v : ℕ, ∃ d : ℕ, I.distAt u v = (d : ℚ) := fun u v => by
    by_cases hu : u < hcNumX G r
    · by_cases hv : v < hcNumX G r
      · exact ⟨_, hdistAt u hu v hv⟩
      · refine ⟨0, ?_⟩
        rw [RobustKMedianInst.distAt_eq]
        have hlen := hLine.valid.row_length u (hI_numLocs.symm ▸ hu)
        rw [hI_numLocs] at hlen
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : (I.dist.getD u []).length ≤ v)]
        simp
    · refine ⟨0, ?_⟩
      rw [RobustKMedianInst.distAt_eq]
      have hlen := hLine.valid.dist_length
      rw [hI_numLocs] at hlen
      rw [List.getD_eq_getElem?_getD (l := I.dist),
        List.getElem?_eq_none (by omega : I.dist.length ≤ u)]
      simp
  have hdist_ge1 : ∀ u < hcNumX G r, ∀ v < hcNumX G r, u ≠ v → (1 : ℚ) ≤ I.distAt u v := by
    intro u hu v hv hne
    rw [hdistAt u hu v hv]
    have hne' : lineCoordNat (hcNumL r) u ≠ lineCoordNat (hcNumL r) v := fun h => hne (hcoord_inj h)
    split_ifs with hle <;> exact_mod_cast (by omega : 1 ≤ _)
  refine ⟨hLine, by rw [hI_clientSets]; simp, hint, ?_, ?_⟩
  · -- YES case (Lemma 12 analog on `buildLineMedianInst`).
    intro hsat
    obtain ⟨σ, hσ⟩ := hth3.2.2.2.2.2.2.2.2.1 hsat
    let f : H.Vertex → LabelCoverSetIdx H := fun v => ⟨v, σ v.1 v.2⟩
    let Xset : Finset ℕ := Finset.univ.image fun v : H.Vertex => (eIdx (f v)).1
    let F : List ℕ := (List.range (hcNumX G r)).filter fun i => decide (i ∉ Xset)
    have hXset_sub : Xset ⊆ (List.range (hcNumX G r)).toFinset := by
      intro i hi
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hi
      exact List.mem_toFinset.mpr (List.mem_range.mpr (eIdx _).2)
    have hXset_card : Xset.card = hcNumV G r := by
      rw [Finset.card_image_of_injective _
          (fun a b h => congrArg Sigma.fst (eIdx.injective (Fin.ext h))),
        Finset.card_univ, ← Fintype.card_fin (hcNumV G r)]
      exact Fintype.card_congr eV
    have hF_feas : I.Feasible F := by
      refine ⟨List.nodup_range.filter _, ?_, fun i hi =>
        hI_numLocs.symm ▸ List.mem_range.mp (List.mem_filter.mp hi).1⟩
      have hdisj : Disjoint F.toFinset Xset := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have hm := (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
        simp [h2] at hm
      have hunion : F.toFinset ∪ Xset = (List.range (hcNumX G r)).toFinset := by
        ext i; simp only [F, Finset.mem_union, List.mem_toFinset, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact ⟨fun h => h.elim And.left
            (fun hx => List.mem_range.mp (List.mem_toFinset.mp (hXset_sub hx))),
          fun hi => if h : i ∈ Xset then Or.inr h else Or.inl ⟨hi, h⟩⟩
      have hsum : F.length + Xset.card = hcNumX G r := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
          ← Finset.card_union_of_disjoint hdisj, hunion,
          List.toFinset_card_of_nodup List.nodup_range, List.length_range]
      rw [hI_k]
      omega
    have hF_ne : F ≠ [] := by
      intro hnil
      have hlen := hF_feas.length_eq
      rw [hnil, List.length_nil] at hlen
      have hk_pos := hLine.valid.k_pos
      omega
    -- Every location `u < hcNumX` has distance `≤ 1` to `F` (neighbor in the same vertex block!).
    have hcd_le1 : ∀ u < hcNumX G r, I.clientDist F u ≤ 1 := by
      intro u hu
      by_cases huF : u ∈ F
      · calc I.clientDist F u ≤ I.distAt u u := RobustKMedianInst.clientDist_le huF
          _ = 0 := hLine.valid.dist_self u (hI_numLocs.symm ▸ hu)
          _ ≤ 1 := by norm_num
      · let nb := if u % hcNumL r = 0 then u + 1 else u - 1
        have hL_pos : 0 < hcNumL r := by omega
        have hdiv_nb : nb / hcNumL r = u / hcNumL r := by
          dsimp only [nb]; split_ifs with h0
          · have h1 : u + 1 = hcNumL r * (u / hcNumL r) + 1 := by
              have hdm := Nat.div_add_mod u (hcNumL r); omega
            rw [h1, Nat.mul_add_div hL_pos,
              Nat.div_eq_of_lt (by omega : 1 < hcNumL r), add_zero]
          · have h1 : u - 1 = hcNumL r * (u / hcNumL r) + (u % hcNumL r - 1) := by
              have hdm := Nat.div_add_mod u (hcNumL r); omega
            have hmod_lt : u % hcNumL r - 1 < hcNumL r := by
              have := Nat.mod_lt u hL_pos; omega
            rw [h1, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hmod_lt, add_zero]
        have hnb_lt : nb < hcNumX G r := by
          have hdiv_lt : u / hcNumL r < hcNumV G r :=
            Nat.div_lt_of_lt_mul (lt_of_lt_of_le hu (Nat.mul_comm _ _).le)
          have hmod_nb : nb % hcNumL r < hcNumL r := Nat.mod_lt _ hL_pos
          have hmul : (u / hcNumL r + 1) * hcNumL r ≤ hcNumV G r * hcNumL r :=
            Nat.mul_le_mul_right _ hdiv_lt
          have hnb_eq := Nat.div_add_mod nb (hcNumL r)
          rw [hdiv_nb] at hnb_eq
          change nb < hcNumV G r * hcNumL r
          nlinarith
        have hnb_ne : nb ≠ u := by
          dsimp only [nb]; split_ifs with h0
          · omega
          · have hpos : 0 < u := by
              by_contra hz
              have hu0 : u = 0 := by omega
              subst hu0; exact h0 (by simp)
            omega
        have hnb_in_F : nb ∈ F := by
          rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hnb_lt, decide_eq_true fun hnbX => ?_⟩
          have huX : u ∈ Xset := by
            by_contra hnu
            exact huF (List.mem_filter.mpr ⟨List.mem_range.mpr hu, decide_eq_true hnu⟩)
          obtain ⟨v₁, -, hv₁⟩ := Finset.mem_image.mp huX
          obtain ⟨v₂, -, hv₂⟩ := Finset.mem_image.mp hnbX
          have hv_eq : (eV v₁).1 = (eV v₂).1 := by
            rw [← heIdx_div (f v₁), ← heIdx_div (f v₂), hv₁, hv₂, hdiv_nb]
          have hv12 : v₁ = v₂ := eV.injective (Fin.ext hv_eq)
          subst hv12
          exact hnb_ne (hv₂.symm.trans hv₁)
        have hdist1 : I.distAt u nb = 1 := by
          rw [hdistAt u hu nb hnb_lt]
          have hcoord_diff : lineCoordNat (hcNumL r) nb =
              if u % hcNumL r = 0 then lineCoordNat (hcNumL r) u + 1
              else lineCoordNat (hcNumL r) u - 1 := by
            rw [lineCoordNat_eq, lineCoordNat_eq, hdiv_nb]
            have hmod_nb : nb % hcNumL r = if u % hcNumL r = 0 then 1 else u % hcNumL r - 1 := by
              dsimp only [nb]; split_ifs with h0
              · have h1 : u + 1 = hcNumL r * (u / hcNumL r) + 1 := by
                  have hdm := Nat.div_add_mod u (hcNumL r); omega
                rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < hcNumL r)]
              · have h1 : u - 1 = hcNumL r * (u / hcNumL r) + (u % hcNumL r - 1) := by
                  have hdm := Nat.div_add_mod u (hcNumL r); omega
                rw [h1, Nat.mul_add_mod,
                  Nat.mod_eq_of_lt (by have := Nat.mod_lt u hL_pos; omega)]
            rw [hmod_nb]
            split_ifs <;> omega
          rw [hcoord_diff]
          by_cases h0 : u % hcNumL r = 0
          · have hle : lineCoordNat (hcNumL r) u ≤ lineCoordNat (hcNumL r) u + 1 := by omega
            rw [ite_eq_left h0, ite_eq_left hle]
            simp
          · have hpos : 1 ≤ lineCoordNat (hcNumL r) u := by rw [lineCoordNat_eq]; omega
            have hnotle : ¬ lineCoordNat (hcNumL r) u ≤ lineCoordNat (hcNumL r) u - 1 := by omega
            have hsub1 : lineCoordNat (hcNumL r) u - (lineCoordNat (hcNumL r) u - 1) = 1 := by omega
            rw [ite_eq_right h0, ite_eq_right hnotle, hsub1]
            simp
        exact (RobustKMedianInst.clientDist_le hnb_in_F).trans_eq hdist1
    have hobj_le1 : I.objRat F ≤ 1 := by
      rw [RobustKMedianInst.objRat_le_iff (by norm_num)]
      intro S hS
      rw [hI_clientSets] at hS
      obtain ⟨eNat, heNat, rfl⟩ := List.mem_map.mp hS
      have he_lt : eNat < hcNumU G r := List.mem_range.mp heNat
      let e := eU.symm ⟨eNat, he_lt⟩
      have he_eq : (eU e).1 = eNat := congrArg Fin.val (eU.apply_symm_apply _)
      let j₀ : Fin r := ⟨0, by omega⟩
      let c : H.C := H.proj e.1 j₀ (σ j₀ (H.edgeVertex e.1 j₀))
      let jstar : Fin r := P.part e.2 c
      let ustar : ℕ := (eIdx (f ⟨jstar, H.edgeVertex e.1 jstar⟩)).1
      rw [RobustKMedianInst.clientSetCost_eq_sum]
      have hother : ∀ u ∈ (List.range (hcNumX G r)).filter (fun i => hcMem G r i eNat),
          u ≠ ustar → I.clientDist F u = 0 := by
        intro u hu hne
        have hu_lt : u < hcNumX G r := List.mem_range.mp (List.mem_filter.mp hu).1
        have hu_mem : hcMem G r u eNat = true := (List.mem_filter.mp hu).2
        have hu_in_F : u ∈ F := by
          rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hu_lt, decide_eq_true fun huX => hne ?_⟩
          obtain ⟨⟨j, v⟩, -, hv⟩ := Finset.mem_image.mp huX
          have hmcsp : e ∈ (mcspOfLabelCover H P hL).sets (f ⟨j, v⟩) :=
            (hmem (f ⟨j, v⟩) e).mp (by rw [hv, he_eq]; exact hu_mem)
          rw [mem_mcspOfLabelCover_sets] at hmcsp
          obtain ⟨hv_eq, hpart_eq⟩ := hmcsp
          dsimp only [f] at hv_eq hpart_eq
          subst hv_eq
          have hproj : H.proj e.1 j (σ j (H.edgeVertex e.1 j)) = c :=
            ((H.stronglySatisfies_iff σ e.1).mp ((H.stronglySatisfiesAll_iff σ).mp hσ e.1)) j j₀
          rw [hproj] at hpart_eq
          have hj : j = jstar := hpart_eq.symm
          subst hj
          exact hv.symm
        refine le_antisymm ?_ ?_
        · calc I.clientDist F u ≤ I.distAt u u := RobustKMedianInst.clientDist_le hu_in_F
            _ = 0 := hLine.valid.dist_self u (hI_numLocs.symm ▸ hu_lt)
        · rw [RobustKMedianInst.le_clientDist_iff hF_ne]
          intro w hw
          exact hLine.valid.dist_nonneg u (hI_numLocs.symm ▸ hu_lt) w (hF_feas.mem_lt w hw)
      have hnodup : ((List.range (hcNumX G r)).filter fun i => hcMem G r i eNat).Nodup :=
        List.nodup_range.filter _
      rw [← List.sum_toFinset _ hnodup]
      by_cases hmem_star :
          ustar ∈ ((List.range (hcNumX G r)).filter fun i => hcMem G r i eNat).toFinset
      · rw [Finset.sum_eq_single ustar
          (fun u hu hne => hother u (List.mem_toFinset.mp hu) hne)
          (fun hnot => absurd hmem_star hnot)]
        exact hcd_le1 ustar (eIdx _).2
      · have hzero : ∑ u ∈ ((List.range (hcNumX G r)).filter fun i => hcMem G r i eNat).toFinset,
            I.clientDist F u = 0 :=
          Finset.sum_eq_zero fun u hu =>
            hother u (List.mem_toFinset.mp hu) (fun h => hmem_star (h ▸ hu))
        rw [hzero]; norm_num
    exact (RobustKMedianInst.opt_le hLine.valid hF_feas).trans (by exact_mod_cast hobj_le1)
  · -- NO case (Lemma 13 analog on `buildLineMedianInst`).
    intro hunsat hr37
    obtain ⟨F, hF, hFopt⟩ := RobustKMedianInst.exists_opt hLine.valid
    have hF_ne : F ≠ [] := by
      intro hnil
      have hlen := hF.length_eq
      rw [hnil, List.length_nil] at hlen
      have hk_pos := hLine.valid.k_pos
      omega
    let X' : Finset (LabelCoverSetIdx H) := Finset.univ.filter fun x => (eIdx x).1 ∉ F
    have hX'_card : X'.card = (mcspOfLabelCover H P hL).t := by
      have hmap : X'.image (fun x => (eIdx x).1) =
        (List.range (hcNumX G r)).toFinset \ F.toFinset := by
        ext i
        simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, List.mem_toFinset, List.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨(eIdx x).2, hx⟩
        · rintro ⟨hi, hni⟩
          exact ⟨eIdx.symm ⟨i, hi⟩, by simpa using hni, by simp⟩
      have hsub : F.toFinset ⊆ (List.range (hcNumX G r)).toFinset := fun i hi =>
        List.mem_toFinset.mpr (List.mem_range.mpr
          (hI_numLocs ▸ hF.mem_lt i (List.mem_toFinset.mp hi)))
      rw [← Finset.card_image_of_injective _ (fun a b h => eIdx.injective (Fin.ext h)), hmap,
        Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup List.nodup_range,
        List.length_range, List.toFinset_card_of_nodup hF.nodup, hF.length_eq, hI_k,
        mcspOfLabelCover_t]
      have hV_eq : hcNumV G r = Fintype.card H.Vertex := by
        rw [← Fintype.card_fin (hcNumV G r)]; exact (Fintype.card_congr eV).symm
      omega
    have hno := mcspOfLabelCover_no H P hL (by omega) hth3.2.1 hth3.1 hth3.2.2.1
      (hth3.2.2.2.2.2.2.2.2.2 hunsat) (r_pow_seven_mul_half_pow_lt_one hr37) hX'_card
    obtain ⟨e, he⟩ := (MCSPInstance.le_congestion_iff_exists (by omega : 0 < r)).mp hno
    rw [MCSPInstance.congestionAt_eq_card_filter] at he
    let S := (List.range (hcNumX G r)).filter fun i => hcMem G r i (eU e).1
    have hS_mem : S ∈ I.clientSets := by
      rw [hI_clientSets]
      exact List.mem_map.mpr ⟨(eU e).1, List.mem_range.mpr (eU e).2, rfl⟩
    let missed : Finset ℕ :=
      (X'.filter fun x => e ∈ (mcspOfLabelCover H P hL).sets x).image fun x => (eIdx x).1
    have hmissed_sub : missed ⊆ S.toFinset := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨List.mem_range.mpr (eIdx x).2, (hmem x e).mpr (Finset.mem_filter.mp hx).2⟩
    have hcost_ge : (r : ℚ) ≤ I.clientSetCost F S := by
      rw [RobustKMedianInst.clientSetCost_eq_sum,
        ← List.sum_toFinset _ (List.nodup_range.filter _)]
      calc (r : ℚ)
          ≤ ((X'.filter fun x => e ∈ (mcspOfLabelCover H P hL).sets x).card : ℚ) := by
            exact_mod_cast he
        _ = (missed.card : ℚ) := by
            dsimp only [missed]
            rw [Finset.card_image_of_injective _ (fun a b h => eIdx.injective (Fin.ext h))]
        _ = ∑ _u ∈ missed, (1 : ℚ) := by simp
        _ ≤ ∑ u ∈ missed, I.clientDist F u := by
            refine Finset.sum_le_sum fun u hu => ?_
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            have hxnotF : (eIdx x).1 ∉ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            rw [RobustKMedianInst.le_clientDist_iff hF_ne]
            intro w hw
            have hw_lt : w < hcNumX G r := hI_numLocs ▸ hF.mem_lt w hw
            exact hdist_ge1 (eIdx x).1 (eIdx x).2 w hw_lt (fun heq => hxnotF (heq ▸ hw))
        _ ≤ ∑ u ∈ S.toFinset, I.clientDist F u := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hmissed_sub fun u hu _ => ?_
            have hu_lt : u < hcNumX G r :=
              List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hu)).1
            rw [RobustKMedianInst.le_clientDist_iff hF_ne]
            intro w hw
            exact hLine.valid.dist_nonneg u (hI_numLocs.symm ▸ hu_lt) w (hF.mem_lt w hw)
    rw [← hFopt]
    exact_mod_cast hcost_ge.trans (I.clientSetCost_le_objRat F hS_mem)

/-- Specification of `buildValidMCSPInst ((φ, r), B)` whenever `2 ≤ r` and `B` covers the
instance sizes: valid (`IsValid`, including `covering`), `hcNumE ≤ univSize ≤ hcNumU`,
YES-opt `≤ 1`, and NO-opt `≥ r` (for `37 ≤ r`). -/
theorem buildValidMCSPInst_spec (φ : CNF ℕ) {r B : ℕ} (hr : 2 ≤ r)
    (hBU : hcNumU (baseGameDataOfCNF φ) r ≤ B) (hBX : hcNumX (baseGameDataOfCNF φ) r ≤ B) :
    let M := buildValidMCSPInst ((φ, r), B)
    M.IsValid ∧
    hcNumE (baseGameDataOfCNF φ) r ≤ M.univSize ∧
    M.univSize ≤ hcNumU (baseGameDataOfCNF φ) r ∧
    (φ.Satisfiable → M.opt ≤ 1) ∧
    (¬ φ.Satisfiable → 37 ≤ r → r ≤ M.opt) := by
  intro M
  have hth3 := theorem3_hypergraphLabelCover φ hr
  obtain ⟨-, hV_pos, hVX_lt⟩ := hcReduction_sizes φ hr
  set G := baseGameDataOfCNF φ with hG_def
  let H := hypergraphLabelCoverOfCNF φ r
  let P := hcPartitionSystem φ hr
  have hL : ∀ j : Fin r, Nonempty (H.L j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [hth3.2.2.2.2.1 j]; positivity)
  have hM := hcMem_correspondence φ hr
  dsimp only at hM
  rw [← hG_def] at hM
  obtain ⟨eU, eV, eIdx, -, hmem⟩ := hM
  have hcapU : min B (hcNumU G r) = hcNumU G r := Nat.min_eq_right hBU
  have hcapX : min B (hcNumX G r) = hcNumX G r := Nat.min_eq_right hBX
  let cov := (List.range (hcNumU G r)).filter fun e =>
    (List.range (hcNumX G r)).any fun i => hcMem G r i e
  have hM_U : M.univSize = cov.length := by
    rw [show M.univSize = _ from buildValidMCSPInst_univSize φ r B, ← hG_def, hcapU, hcapX]
  have hM_sets_eq : M.sets = (List.range (hcNumX G r)).map fun i =>
      (List.range cov.length).filter fun idx => hcMem G r i (cov.getD idx 0) := by
    rw [show M.sets = _ from buildValidMCSPInst_sets φ r B, ← hG_def, hcapU, hcapX]
  have hM_sets : M.sets.length = hcNumX G r := by
    rw [hM_sets_eq, List.length_map, List.length_range]
  have hM_t : M.t = hcNumV G r := by
    rw [show M.t = _ from buildValidMCSPInst_t φ r B, ← hG_def, hcapX, Nat.min_eq_right hVX_lt.le]
  have hvalid : M.IsValid := by
    refine ⟨by rw [hM_t, hM_sets]; exact hVX_lt.le,
      fun X hX => by
        rw [hM_sets_eq] at hX
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hX
        exact List.nodup_range.filter _,
      fun X hX e he => by
        rw [hM_sets_eq] at hX
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hX
        rw [hM_U]
        exact List.mem_range.mp (List.mem_filter.mp he).1,
      fun idx hidx => ?_⟩
    have hidx' : idx < cov.length := by rwa [← hM_U]
    have hmem_cov : cov.getD idx 0 ∈ cov := by
      rw [list_getD_eq_getElem _ _ _ hidx']
      exact List.getElem_mem hidx'
    have hany := (List.mem_filter.mp hmem_cov).2
    obtain ⟨i, hi_mem, hi_ok⟩ := List.any_eq_true.mp hany
    refine ⟨(List.range cov.length).filter fun k => hcMem G r i (cov.getD k 0), ?_, ?_⟩
    · rw [hM_sets_eq]
      exact List.mem_map.mpr ⟨i, hi_mem, rfl⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr hidx', hi_ok⟩
  have hcov_le : cov.length ≤ hcNumU G r :=
    (List.length_filter_le _ _).trans (by simp)
  -- For every hyperedge `h : H.E`, some `(h, z)` is covered (via `P.rIntersecting` on 1 color).
  have hcov_ge : hcNumE G r ≤ cov.length := by
    let j0 : Fin r := ⟨0, by omega⟩
    let ℓ0 : H.L j0 := Classical.choice (hL j0)
    have hex_z : ∀ h : H.E, ∃ z : Fin (hcNumZ r), (eU (h, z)).1 ∈ cov := by
      intro h
      let c := H.proj h j0 ℓ0
      obtain ⟨z, hz⟩ := P.rIntersecting {c} (by simp; omega) (fun _ => j0)
      refine ⟨z, List.mem_filter.mpr ⟨List.mem_range.mpr (eU (h, z)).2, ?_⟩⟩
      let x : LabelCoverSetIdx H := ⟨⟨j0, H.edgeVertex h j0⟩, ℓ0⟩
      refine List.any_eq_true.mpr ⟨(eIdx x).1, List.mem_range.mpr (eIdx x).2, ?_⟩
      exact (hmem x (h, z)).mpr ((mem_mcspOfLabelCover_sets H P hL x (h, z)).mpr
        ⟨rfl, hz c (Finset.mem_singleton_self c)⟩)
    let pick : H.E → ℕ := fun h => (eU (h, Classical.choose (hex_z h))).1
    have hpinj : Function.Injective pick := fun h₁ h₂ heq => by
      have hpair := eU.injective (Fin.ext heq)
      exact congrArg Prod.fst hpair
    have hsub : (Finset.univ.image pick) ⊆ cov.toFinset := fun u hu => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hu
      exact List.mem_toFinset.mpr (Classical.choose_spec (hex_z h))
    have hE_card : hcNumE G r = Fintype.card H.E := by
      have hspec := baseGameDataOfCNF_spec φ
      rw [hcNumE_eq, hspec.2.2.1, hth3.2.2.2.2.2.2.1]
    rw [hE_card, ← Finset.card_univ, ← Finset.card_image_of_injective _ hpinj]
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le cov)
  -- Exact congestion preservation between `M` and `mcspOfLabelCover H P hL`.
  have hM_mem : ∀ (x : LabelCoverSetIdx H) (idx : Fin cov.length),
      idx.1 ∈ M.sets.getD (eIdx x).1 [] ↔
        eU.symm ⟨cov.getD idx.1 0,
          List.mem_range.mp (List.mem_filter.mp
            (by rw [list_getD_eq_getElem _ _ _ idx.2]; exact List.getElem_mem idx.2)).1⟩ ∈
          (mcspOfLabelCover H P hL).sets x := by
    intro x idx
    have hlt : cov.getD idx.1 0 < hcNumU G r :=
      List.mem_range.mp (List.mem_filter.mp
        (by rw [list_getD_eq_getElem _ _ _ idx.2]; exact List.getElem_mem idx.2)).1
    have hrec : (eU (eU.symm ⟨cov.getD idx.1 0, hlt⟩)).1 = cov.getD idx.1 0 :=
      congrArg Fin.val (eU.apply_symm_apply _)
    rw [← hmem x _, hrec, hM_sets_eq]
    simp [List.getD_eq_getElem?_getD, List.mem_filter, idx.2]
  refine ⟨hvalid, hM_U ▸ hcov_ge, hM_U ▸ hcov_le, ?_, ?_⟩
  · intro hsat
    obtain ⟨σ, hσ⟩ := hth3.2.2.2.2.2.2.2.2.1 hsat
    obtain ⟨X', hcard, -, hcong⟩ := mcspOfLabelCover_yes H P hL (by omega) hσ
    let Ilist := (X'.image fun x => (eIdx x).1).toList
    have hFeas : M.Feasible Ilist := by
      refine ⟨Finset.nodup_toList _, ?_, ?_⟩
      · rw [Finset.length_toList, Finset.card_image_of_injective _
          (fun a b h => eIdx.injective (Fin.ext h)), hcard, hM_t, mcspOfLabelCover_t]
        rw [← Fintype.card_fin (hcNumV G r)]; exact Fintype.card_congr eV
      · intro i hi
        rw [Finset.mem_toList] at hi
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
        rw [hM_sets]; exact (eIdx x).2
    refine (M.opt_le hvalid.ht hFeas).trans ?_
    rw [MCSPInst.congestion_eq_sup]
    refine Finset.sup_le fun u _ => ?_
    let idx : Fin cov.length := ⟨u.1, hM_U ▸ u.2⟩
    let hlt : cov.getD idx.1 0 < hcNumU G r :=
      List.mem_range.mp (List.mem_filter.mp
        (by rw [list_getD_eq_getElem _ _ _ idx.2]; exact List.getElem_mem idx.2)).1
    let e := eU.symm ⟨cov.getD idx.1 0, hlt⟩
    have hceq : M.congestionAt Ilist u.1 = (mcspOfLabelCover H P hL).congestionAt X' e := by
      rw [MCSPInst.congestionAt_eq_countP, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hFeas.nodup.filter _),
          MCSPInstance.congestionAt_eq_card_filter]
      have hmap : (X'.filter fun x => e ∈ (mcspOfLabelCover H P hL).sets x).image
          (fun x => (eIdx x).1) =
            (Ilist.filter fun i => decide (u.1 ∈ M.sets.getD i [])).toFinset := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq, Ilist, Finset.mem_toList]
        constructor
        · rintro ⟨x, ⟨hx, he⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, (hM_mem x idx).mpr he⟩
        · rintro ⟨⟨x, hx, rfl⟩, he⟩
          exact ⟨x, ⟨hx, (hM_mem x idx).mp he⟩, rfl⟩
      rw [← hmap, Finset.card_image_of_injective _ (fun a b h => eIdx.injective (Fin.ext h))]
    rw [hceq]
    exact ((mcspOfLabelCover H P hL).congestionAt_le_congestion X' e).trans hcong
  · intro hunsat hr37
    obtain ⟨Ilist, hFeas, hIopt⟩ := M.exists_opt hvalid.ht
    let X' : Finset (LabelCoverSetIdx H) := Finset.univ.filter fun x => (eIdx x).1 ∈ Ilist
    have hcard : X'.card = (mcspOfLabelCover H P hL).t := by
      have hmap : X'.image (fun x => (eIdx x).1) = Ilist.toFinset := by
        ext i
        simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset]
        exact ⟨fun ⟨x, hx, hxi⟩ => hxi ▸ hx,
          fun hi => ⟨eIdx.symm ⟨i, hM_sets ▸ hFeas.mem_lt i hi⟩, by simpa using hi, by simp⟩⟩
      rw [← Finset.card_image_of_injective _ (fun a b h => eIdx.injective (Fin.ext h)), hmap,
        List.toFinset_card_of_nodup hFeas.nodup, hFeas.length_eq, hM_t, mcspOfLabelCover_t]
      rw [← Fintype.card_fin (hcNumV G r)]; exact (Fintype.card_congr eV).symm
    have hno := mcspOfLabelCover_no H P hL (by omega) hth3.2.1 hth3.1 hth3.2.2.1
      (hth3.2.2.2.2.2.2.2.2.2 hunsat) (r_pow_seven_mul_half_pow_lt_one hr37) hcard
    obtain ⟨e, he⟩ := (MCSPInstance.le_congestion_iff_exists (by omega : 0 < r)).mp hno
    rw [MCSPInstance.congestionAt_eq_card_filter] at he
    -- Since `e` has congestion `≥ r ≥ 1`, some `x ∈ X'` covers `e`, so `(eU e).1 ∈ cov`.
    have he_pos : 0 < (X'.filter fun x => e ∈ (mcspOfLabelCover H P hL).sets x).card := by omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp he_pos
    have he_cov : (eU e).1 ∈ cov := List.mem_filter.mpr ⟨List.mem_range.mpr (eU e).2,
      List.any_eq_true.mpr ⟨(eIdx x₀).1, List.mem_range.mpr (eIdx x₀).2,
        (hmem x₀ e).mpr (Finset.mem_filter.mp hx₀).2⟩⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem he_cov
    have hidx_getD : cov.getD idx 0 = (eU e).1 := by
      rw [list_getD_eq_getElem _ _ _ hidx_lt, hidx_eq]
    have hceq : (mcspOfLabelCover H P hL).congestionAt X' e = M.congestionAt Ilist idx := by
      rw [MCSPInst.congestionAt_eq_countP, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hFeas.nodup.filter _),
          MCSPInstance.congestionAt_eq_card_filter]
      have hmap : (X'.filter fun x => e ∈ (mcspOfLabelCover H P hL).sets x).image
          (fun x => (eIdx x).1) =
            (Ilist.filter fun i => decide (idx ∈ M.sets.getD i [])).toFinset := by
        ext i
        simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨x, ⟨hx, he'⟩, rfl⟩
          refine ⟨hx, ?_⟩
          have h1 := (hM_mem x ⟨idx, hidx_lt⟩).mpr
          have he_sym : eU.symm ⟨cov.getD idx 0,
              List.mem_range.mp (List.mem_filter.mp
                (by rw [list_getD_eq_getElem _ _ _ hidx_lt]; exact List.getElem_mem hidx_lt)).1⟩ =
                  e := by
            apply eU.injective
            rw [eU.apply_symm_apply]
            exact Fin.ext hidx_getD
          rw [he_sym] at h1
          exact h1 he'
        · rintro ⟨hi, he'⟩
          let x := eIdx.symm ⟨i, hM_sets ▸ hFeas.mem_lt i hi⟩
          have hx : (eIdx x).1 = i := by simp [x]
          refine ⟨x, ⟨hx.symm ▸ hi, ?_⟩, hx⟩
          have h1 := (hM_mem x ⟨idx, hidx_lt⟩).mp (hx ▸ he')
          have he_sym : eU.symm ⟨cov.getD idx 0,
              List.mem_range.mp (List.mem_filter.mp
                (by rw [list_getD_eq_getElem _ _ _ hidx_lt]; exact List.getElem_mem hidx_lt)).1⟩ =
                  e := by
            apply eU.injective
            rw [eU.apply_symm_apply]
            exact Fin.ext hidx_getD
          rwa [he_sym] at h1
      rw [← hmap, Finset.card_image_of_injective _ (fun a b h => eIdx.injective (Fin.ext h))]
    rw [← hIopt, MCSPInst.congestion_eq_sup]
    have hle : M.congestionAt Ilist idx ≤
        (Finset.univ : Finset (Fin M.univSize)).sup (fun u => M.congestionAt Ilist u.1) :=
      Finset.le_sup (f := fun u : Fin M.univSize => M.congestionAt Ilist u.1)
        (Finset.mem_univ ⟨idx, hM_U.symm ▸ hidx_lt⟩)
    rw [← hceq, MCSPInstance.congestionAt_eq_card_filter] at hle
    exact he.trans hle

/-- Exponential size upper bound on the reduction budget: there is a constant `C_exp ≥ 1` such that
for all `φ : CNF ℕ` and all `r ≥ 2`,
`max (hcNumU (baseGameDataOfCNF φ) r) (hcNumX (baseGameDataOfCNF φ) r) ≤
  2 ^ (C_exp * r * (Nat.log 2 ((encCNF φ).length + 2) + Nat.log 2 (r + 2) + 1))`. -/
theorem exists_budget_exponent_const :
    ∃ C_exp : ℕ, 1 ≤ C_exp ∧ ∀ (φ : CNF ℕ) {r : ℕ}, 2 ≤ r →
      hcNumU (baseGameDataOfCNF φ) r ≤
        2 ^ (C_exp * r * (Nat.log 2 ((encCNF φ).length + 2) + Nat.log 2 (r + 2) + 1)) ∧
      hcNumX (baseGameDataOfCNF φ) r ≤
        2 ^ (C_exp * r * (Nat.log 2 ((encCNF φ).length + 2) + Nat.log 2 (r + 2) + 1)) := by
  obtain ⟨C0, d0, hC0, hpoly⟩ := exists_poly_size_baseGameDataOfCNF
  set CH := 8 * hadamardBlockMult
  have hCH_pos : 1 ≤ CH := by
    have := hadamardBlockMult_pos; omega
  let kC := Nat.log 2 C0 + 1
  let kH := Nat.log 2 (128 * CH + 16) + 1
  let C_exp := max 1 (CH * (kC + d0 + 21) + 2 * (kH + 5))
  refine ⟨C_exp, le_max_left _ _, fun φ {r} hr => ?_⟩
  let N := (encCNF φ).length
  let a := Nat.log 2 (N + 2) + 1
  let b := Nat.log 2 (r + 2) + 1
  have hN_lt : N + 1 ≤ 2 ^ a := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N + 2)
    change N + 2 < 2 ^ a at hlt
    omega
  have hr_lt : r + 1 ≤ 2 ^ b := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (r + 2)
    change r + 2 < 2 ^ b at hlt
    omega
  have hC0_lt : C0 ≤ 2 ^ kC :=
    le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) C0)
  have hpoly_bound : C0 * (N + 1) ^ d0 ≤ 2 ^ ((kC + d0) * a) := by
    calc C0 * (N + 1) ^ d0
        ≤ 2 ^ kC * (2 ^ a) ^ d0 := Nat.mul_le_mul hC0_lt (Nat.pow_le_pow_left hN_lt d0)
      _ = 2 ^ (kC + a * d0) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((kC + d0) * a) := Nat.pow_le_pow_right (by norm_num) (by
          have ha1 : 1 ≤ a := Nat.succ_pos _
          nlinarith)
  have hL_le : hadamardLen hadamardBlockMult r ≤ CH * r := hadamardLen_le hadamardBlockMult hr
  have hLh_le : hadamardHalfLen hadamardBlockMult r ≤ CH * r := by
    have h2 := two_mul_hadamardHalfLen hadamardBlockMult r
    omega
  have hp_le : hcPrime r ≤ 2 ^ ((kH + 4) * b) := by
    have hps := hcPrime_spec r
    have h7L : 7 * hadamardLen hadamardBlockMult r * r ^ 2 + 1 ≤ 7 * CH * (r + 1) ^ 3 + 1 := by
      have h1 : hadamardLen hadamardBlockMult r * r ^ 2 ≤ CH * r * r ^ 2 :=
        Nat.mul_le_mul_right _ hL_le
      have h2 : r * r ^ 2 ≤ (r + 1) ^ 3 := by
        calc r * r ^ 2 = r ^ 3 := by ring
          _ ≤ (r + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ _) 3
      nlinarith
    have hmax_le : max (max r (7 * hadamardLen hadamardBlockMult r * r ^ 2 + 1)) 2 ≤
        (128 * CH + 16) * (r + 1) ^ 3 := by
      have hr3 : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hrl : r ≤ (r + 1) ^ 3 := by
        calc r ≤ r + 1 := Nat.le_succ _
          _ = (r + 1) ^ 1 := (pow_one _).symm
          _ ≤ (r + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
      refine max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)
    have h2m : hcPrime r ≤ 2 * (128 * CH + 16) * (r + 1) ^ 3 := by
      have := hps.2.2
      nlinarith
    have hkH_lt : 128 * CH + 16 ≤ 2 ^ kH :=
      le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
    calc hcPrime r ≤ 2 * (128 * CH + 16) * (r + 1) ^ 3 := h2m
      _ ≤ 2 * 2 ^ kH * (2 ^ b) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hkH_lt) (Nat.pow_le_pow_left hr_lt 3)
      _ = 2 ^ (1 + kH + b * 3) := by rw [← pow_mul, ← pow_succ', ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((kH + 4) * b) := Nat.pow_le_pow_right (by norm_num) (by
          have hb1 : 1 ≤ b := Nat.succ_pos _; nlinarith)
  have hG_sz := hpoly φ
  have hE_le : hcNumE (baseGameDataOfCNF φ) r ≤ 2 ^ (CH * (kC + d0) * r * a) := by
    rw [hcNumE_eq]
    have h1 : (baseGameDataOfCNF φ).edges.length ≤ 2 ^ ((kC + d0) * a) :=
      hG_sz.2.2.trans hpoly_bound
    calc (baseGameDataOfCNF φ).edges.length ^ hadamardLen hadamardBlockMult r
        ≤ (2 ^ ((kC + d0) * a)) ^ hadamardLen hadamardBlockMult r := Nat.pow_le_pow_left h1 _
      _ = 2 ^ ((kC + d0) * a * hadamardLen hadamardBlockMult r) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (CH * (kC + d0) * r * a) := Nat.pow_le_pow_right (by norm_num) (by
          have := Nat.mul_le_mul_left ((kC + d0) * a) hL_le; nlinarith)
  have hZ_le : hcNumZ r ≤ 2 ^ (2 * (kH + 4) * r * b) := by
    rw [hcNumZ_eq]
    have hr1 : r + 1 ≤ 2 * r := by omega
    have hexp : (kH + 4) * b * (r + 1) ≤ 2 * (kH + 4) * r * b := by
      calc (kH + 4) * b * (r + 1)
          ≤ (kH + 4) * b * (2 * r) := Nat.mul_le_mul_left _ hr1
        _ = 2 * (kH + 4) * r * b := by ring
    calc (hcPrime r) ^ (r + 1)
        ≤ (2 ^ ((kH + 4) * b)) ^ (r + 1) := Nat.pow_le_pow_left hp_le _
      _ = 2 ^ ((kH + 4) * b * (r + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 * (kH + 4) * r * b) := Nat.pow_le_pow_right (by norm_num) hexp
  have hU_le : hcNumU (baseGameDataOfCNF φ) r ≤
      2 ^ (C_exp * r * (Nat.log 2 (N + 2) + Nat.log 2 (r + 2) + 1)) := by
    rw [hcNumU_eq]
    set S := Nat.log 2 (N + 2) + Nat.log 2 (r + 2) + 1
    have hC_ge : CH * (kC + d0 + 21) + 2 * (kH + 5) ≤ C_exp := le_max_right _ _
    have ha_le : a ≤ S := by omega
    have hb_le : b ≤ S := by omega
    have hexp : CH * (kC + d0) * r * a + 2 * (kH + 4) * r * b ≤ C_exp * r * S := by
      calc CH * (kC + d0) * r * a + 2 * (kH + 4) * r * b
          ≤ CH * (kC + d0) * r * S + 2 * (kH + 4) * r * S :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ha_le) (Nat.mul_le_mul_left _ hb_le)
        _ = (CH * (kC + d0) + 2 * (kH + 4)) * (r * S) := by ring
        _ ≤ C_exp * (r * S) := Nat.mul_le_mul_right _ (by
            have h1 : CH * (kC + d0) ≤ CH * (kC + d0 + 21) :=
              Nat.mul_le_mul_left CH (by omega)
            omega)
        _ = C_exp * r * S := by ring
    calc hcNumE (baseGameDataOfCNF φ) r * hcNumZ r
        ≤ 2 ^ (CH * (kC + d0) * r * a) * 2 ^ (2 * (kH + 4) * r * b) := Nat.mul_le_mul hE_le hZ_le
      _ = 2 ^ (CH * (kC + d0) * r * a + 2 * (kH + 4) * r * b) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (C_exp * r * S) := Nat.pow_le_pow_right (by norm_num) hexp
  have hX_le : hcNumX (baseGameDataOfCNF φ) r ≤
      2 ^ (C_exp * r * (Nat.log 2 (N + 2) + Nat.log 2 (r + 2) + 1)) := by
    have hVpart_le : hcNumVpart (baseGameDataOfCNF φ) r ≤ 2 ^ (CH * (kC + d0) * r * a) := by
      rw [hcNumVpart_eq]
      have h1 : (baseGameDataOfCNF φ).nL ≤ 2 ^ ((kC + d0) * a) := hG_sz.1.trans hpoly_bound
      have h2 : (baseGameDataOfCNF φ).nR ≤ 2 ^ ((kC + d0) * a) := hG_sz.2.1.trans hpoly_bound
      have h2Lh : 2 * hadamardHalfLen hadamardBlockMult r ≤ CH * r := by
        rw [two_mul_hadamardHalfLen]
        exact hL_le
      have hexp : (kC + d0) * a * (2 * hadamardHalfLen hadamardBlockMult r) ≤
          CH * (kC + d0) * r * a := by
        calc (kC + d0) * a * (2 * hadamardHalfLen hadamardBlockMult r)
            ≤ (kC + d0) * a * (CH * r) := Nat.mul_le_mul_left _ h2Lh
          _ = CH * (kC + d0) * r * a := by ring
      calc (baseGameDataOfCNF φ).nL ^ hadamardHalfLen hadamardBlockMult r *
              (baseGameDataOfCNF φ).nR ^ hadamardHalfLen hadamardBlockMult r
          ≤ (2 ^ ((kC + d0) * a)) ^ hadamardHalfLen hadamardBlockMult r *
              (2 ^ ((kC + d0) * a)) ^ hadamardHalfLen hadamardBlockMult r :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
        _ = 2 ^ ((kC + d0) * a * (2 * hadamardHalfLen hadamardBlockMult r)) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (CH * (kC + d0) * r * a) := Nat.pow_le_pow_right (by norm_num) hexp
    have hL_bound : hcNumL r ≤ 2 ^ (21 * CH * r) := by
      rw [hcNumL_eq]
      have h1 : 16384 = 2 ^ 14 := by norm_num
      have h2 : 128 = 2 ^ 7 := by norm_num
      rw [h1, h2, ← pow_mul, ← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc 14 * hadamardHalfLen hadamardBlockMult r + 7 * hadamardHalfLen hadamardBlockMult r
          = 21 * hadamardHalfLen hadamardBlockMult r := by ring
        _ ≤ 21 * (CH * r) := Nat.mul_le_mul_left 21 hLh_le
        _ = 21 * CH * r := by ring
    have hr_pow : r ≤ 2 ^ b := by omega
    rw [hcNumX_eq, hcNumV_eq]
    set S := Nat.log 2 (N + 2) + Nat.log 2 (r + 2) + 1
    have hC_ge : CH * (kC + d0 + 21) + 2 * (kH + 5) ≤ C_exp := le_max_right _ _
    have ha_le : a ≤ S := by omega
    have hb_le : b ≤ S := by omega
    have hS_pos : 1 ≤ S := Nat.succ_pos _
    have hexp : b + CH * (kC + d0) * r * a + 21 * CH * r ≤ C_exp * r * S := by
      have hb_r : b ≤ r * S := by
        calc b ≤ 1 * S := by omega
          _ ≤ r * S := Nat.mul_le_mul_right S (by omega)
      have h21_s : 21 * CH * r ≤ 21 * CH * r * S := Nat.le_mul_of_pos_right _ hS_pos
      calc b + CH * (kC + d0) * r * a + 21 * CH * r
          ≤ r * S + CH * (kC + d0) * r * S + 21 * CH * r * S :=
            Nat.add_le_add (Nat.add_le_add hb_r (Nat.mul_le_mul_left _ ha_le)) h21_s
        _ = (1 + CH * (kC + d0 + 21)) * (r * S) := by ring
        _ ≤ C_exp * (r * S) := Nat.mul_le_mul_right _ (by omega)
        _ = C_exp * r * S := by ring
    calc r * hcNumVpart (baseGameDataOfCNF φ) r * hcNumL r
        ≤ 2 ^ b * 2 ^ (CH * (kC + d0) * r * a) * 2 ^ (21 * CH * r) :=
          Nat.mul_le_mul (Nat.mul_le_mul hr_pow hVpart_le) hL_bound
      _ = 2 ^ (b + CH * (kC + d0) * r * a + 21 * CH * r) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (C_exp * r * S) := Nat.pow_le_pow_right (by norm_num) hexp
  exact ⟨hU_le, hX_le⟩

end Papers.arxiv_1309_4602
