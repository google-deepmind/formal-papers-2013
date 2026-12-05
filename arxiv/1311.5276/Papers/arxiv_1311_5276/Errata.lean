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

public import Mathlib.Order.Sum.Order
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_1311_5276.ErrataL1

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Section 2 Remark Counterexamples on `ℓ²` with `ω₁` (`arXiv:1311.5276v1`)

This module constructs the non-separable Hilbert-space nest counterexamples refuting the informal
Section 2 remarks in `main.tex` (`main.tex:193-195,486-487`), which
are not used in any lemma or main theorem of the paper (complementing the `ℓ¹(ℤ)` counterexample
in `ErrataL1.lean`):

- `Papers.«arxiv-1311.5276».l2IntOmega1Nest` &
  `Papers.«arxiv-1311.5276».errata_leftDenseSubspace_eq_top_pred_eq_top_l2_omega1`: on
  `ℓ²(ℤ ⊕ₗ ω₁)`, the coordinate nest satisfies `X₋ = X` and `{0}₊ = {0}`, yet
  `𝒟₁(𝒩) = BanachNest.leftDenseSubspace 𝒩 = ⊤`, refuting `main.tex:193,486-487`.
- `Papers.«arxiv-1311.5276».l2Omega1DualIntNest` &
  `Papers.«arxiv-1311.5276».errata_rightAnnihilatorSubspace_eq_top_succ_eq_bot_l2_omega1`: on
  `ℓ²(ω₁ᵒᵈ ⊕ₗ ℤ)`, the coordinate nest satisfies `X₋ = X` and `{0}₊ = {0}`, yet
  `𝒟₂(𝒩) = BanachNest.rightAnnihilatorSubspace 𝒩 = ⊤`, refuting `main.tex:194-195,486-487`.

## Main declarations

- `Papers.«arxiv-1311.5276».l2IntOmega1Nest`: coordinate nest on
  `lp (fun _ : ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁} ↦ ℂ) 2`.
- `Papers.«arxiv-1311.5276».errata_leftDenseSubspace_eq_top_pred_eq_top_l2_omega1`: disproof of
  `𝒟₁(𝒩) = ⊤ → X₋ ≠ X` and properness of `𝒟₁(𝒩)`.
- `Papers.«arxiv-1311.5276».l2Omega1DualIntNest`: coordinate nest on
  `lp (fun _ : ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ ↦ ℂ) 2`.
- `Papers.«arxiv-1311.5276».errata_rightAnnihilatorSubspace_eq_top_succ_eq_bot_l2_omega1`:
  disproof of `𝒟₂(𝒩) = ⊤ → {0}₊ ≠ {0}` and properness of `𝒟₂(𝒩)`.

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Section 2 (`main.tex:193-195`): informal remarks on properness and characterization of
  `𝒟₁(𝒩) = X` and `𝒟₂(𝒩) = X*`.
- Lemma 2.4 proof opening (`main.tex:486-487`): informal claim that `𝒟₁(𝒩)` and `𝒟₂(𝒩)` are
  dense proper linear manifolds when `X₋ = X` and `{0}₊ = {0}`.

## Formalization notes

See `Papers/arxiv-1311.5276/README.md` (`## Formalization Notes`) for full details on all three
counterexamples.
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap Ordinal
open scoped ENNReal

section Omega1CountableSupport

private lemma countable_support_l2 {ι : Type*} (x : lp (fun _ : ι ↦ ℂ) 2) :
    {i : ι | x i ≠ 0}.Countable := by
  have hsum : Summable (fun i : ι ↦ ‖x i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x).summable (by simp)
  have hsub : {i : ι | x i ≠ 0} ⊆ Function.support (fun i : ι ↦ ‖x i‖ ^ (2 : ℝ≥0∞).toReal) := by
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    simp only [Function.mem_support, ne_eq, ENNReal.toReal_ofNat]
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) 2).ne'
  exact hsum.countable_support.mono hsub

private lemma countable_support_dual_l2 {ι : Type*} [DecidableEq ι]
    (f : StrongDual ℂ (lp (fun _ : ι ↦ ℂ) 2)) :
    {i : ι | f (lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ)) ≠ 0}.Countable := by
  have hle_fin : ∀ s : Finset ι,
      ∑ i ∈ s, ‖f (lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ))‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    intro s
    let S : ℝ := ∑ i ∈ s, ‖f (lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ))‖ ^ 2
    let c : ι → ℂ := fun i ↦
      starRingEnd ℂ (f (lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ)))
    let v : lp (fun _ : ι ↦ ℂ) 2 := ∑ i ∈ s, lp.single (E := fun _ : ι ↦ ℂ) 2 i (c i)
    have hfv : f v = (S : ℂ) := by
      simp only [v, map_sum]
      have hterm : ∀ i : ι,
          f (lp.single (E := fun _ : ι ↦ ℂ) 2 i (c i)) =
            ((‖f (lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
        intro i
        have hsingle : lp.single (E := fun _ : ι ↦ ℂ) 2 i (c i) =
            c i • lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ) := by
          ext j
          by_cases hij : i = j <;> simp [lp.coeFn_smul, lp.coeFn_single, hij]
        rw [hsingle, map_smul, smul_eq_mul]
        dsimp only [c]
        rw [Complex.conj_mul', Complex.ofReal_pow]
      simp only [hterm, S, Complex.ofReal_sum, Complex.ofReal_pow]
    have hv_sq : ‖v‖ ^ 2 = S := by
      have h := lp.norm_sum_single_sq (E := fun _ : ι ↦ ℂ) c s
      simpa [S, c, Complex.norm_conj] using h
    have hS_sq : S ^ 2 ≤ ‖f‖ ^ 2 * S := by
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc S ^ 2 = ‖(S : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
        _ = ‖f v‖ ^ 2 := by rw [hfv]
        _ ≤ (‖f‖ * ‖v‖) ^ 2 := by gcongr; exact f.le_opNorm v
        _ = ‖f‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ = ‖f‖ ^ 2 * S := by rw [hv_sq]
    change S ≤ ‖f‖ ^ 2
    by_cases hS0 : S = 0
    · rw [hS0]; exact sq_nonneg ‖f‖
    · have hSpos : 0 < S :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS0)
      nlinarith
  have hsum : Summable (fun i : ι ↦ ‖f (lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ))‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hle_fin
  have hsub : {i : ι | f (lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ)) ≠ 0} ⊆
      Function.support (fun i : ι ↦ ‖f (lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ))‖ ^ 2) := by
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero]
    exact hi
  exact hsum.countable_support.mono hsub

private lemma countable_ordinal_iSup_lt {A : Set {o : Ordinal.{0} // o < ω₁}}
    (hA : A.Countable) :
    ∃ α : {o : Ordinal.{0} // o < ω₁}, ∀ a ∈ A, a < α := by
  obtain ⟨β, hβ, hlt⟩ := hA.exists_lt_omega_one_forall_lt (r := Subtype.val) fun a _ ↦ a.2
  exact ⟨⟨β, hβ⟩, fun a ha ↦ hlt a ha⟩

end Omega1CountableSupport

section L2IntOmega1Counterexample

/-- Coordinate nest on `lp (fun _ : ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁} ↦ ℂ) 2` with
`M i = {x | ∀ j, i ≤ j → x j = 0}`. -/
noncomputable def l2IntOmega1Nest :
    Set (ClosedSubmodule ℂ (lp (fun _ : ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁} ↦ ℂ) 2)) :=
  {⊥, ⊤} ∪ Set.range (leTruncSubspace (ι := ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁}) 2)

private lemma l2IntOmega1_bot_lt (i : ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁}) :
    ⊥ < leTruncSubspace (ι := ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁}) 2 i := by
  classical
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  let j : ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁} := match ofLex i with
    | Sum.inl n => toLex (Sum.inl (n - 1))
    | Sum.inr _ => toLex (Sum.inl 0)
  have hji : j < i := by
    rcases hi : ofLex i with n | α
    · have : i = toLex (Sum.inl n) := by rw [← hi, toLex_ofLex]
      subst this
      simp [j, sub_one_lt n]
    · have : i = toLex (Sum.inr α) := by rw [← hi, toLex_ofLex]
      subst this
      simp [j]
  have hmem : lp.single (2 : ℝ≥0∞) j (1 : ℂ) ∈ leTruncSubspace 2 i :=
    single_mem_leTrunc_of_lt hji 1
  rw [← h, ClosedSubmodule.mem_bot] at hmem
  have h0 := congrArg (fun x : lp _ 2 ↦ x j) hmem
  simp at h0

private lemma l2IntOmega1_lt_top (i : ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁}) :
    leTruncSubspace (ι := ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁}) 2 i < ⊤ := by
  classical
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hmem : lp.single (2 : ℝ≥0∞) i (1 : ℂ) ∈ leTruncSubspace 2 i := by rw [h]; trivial
  have h0 := mem_leTruncSubspace_iff.mp hmem i le_rfl
  simp at h0

private lemma isNest_l2IntOmega1Nest : BanachNest.IsNest l2IntOmega1Nest := by
  classical
  let ι := ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁}
  rw [BanachNest.isNest_iff]
  refine ⟨by simp [l2IntOmega1Nest], by simp [l2IntOmega1Nest], fun S hS ↦ ?_, fun S hS ↦ ?_,
    isChain_truncRange _ leTrunc_mono⟩
  · by_cases htop : (⊤ : ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) 2)) ∈ S
    · exact Or.inl (Or.inr (top_le_iff.mp (le_sSup htop)))
    · let Aord : Set {o : Ordinal.{0} // o < ω₁} :=
        {α | leTruncSubspace 2 (toLex (Sum.inr α) : ι) ∈ S}
      by_cases hord : Aord.Nonempty
      · by_cases hbdd : BddAbove Aord
        · obtain ⟨β, hβ⟩ := hbdd
          let Asup : Set Ordinal.{0} := Subtype.val '' Aord
          have hAsup_ne : Asup.Nonempty := hord.image _
          have hAsup_bdd : BddAbove Asup := ⟨β.1, fun x ⟨a, ha, hax⟩ ↦ hax ▸ hβ ha⟩
          let γ : Ordinal.{0} := sSup Asup
          have hγ_le : γ ≤ β.1 := csSup_le hAsup_ne fun x ⟨a, ha, hax⟩ ↦ hax ▸ hβ ha
          have hγ_lt : γ < ω₁ := lt_of_le_of_lt hγ_le β.2
          let γ' : {o : Ordinal.{0} // o < ω₁} := ⟨γ, hγ_lt⟩
          refine Or.inr ⟨toLex (Sum.inr γ'),
            Eq.symm (le_antisymm (sSup_le fun K hK ↦ ?_) ?_)⟩
          · rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
            · exact bot_le
            · exact absurd hK htop
            · rcases hi : ofLex i with n | α
              · have : i = toLex (Sum.inl n) := by rw [← hi, toLex_ofLex]
                rw [this]
                exact leTrunc_mono (Sum.Lex.inl_le_inr n γ')
              · have : i = toLex (Sum.inr α) := by rw [← hi, toLex_ofLex]
                rw [this] at hK ⊢
                exact leTrunc_mono (Sum.Lex.inr_le_inr_iff.mpr
                  (le_csSup hAsup_bdd ⟨α, hK, rfl⟩))
          · by_cases hγmem : γ' ∈ Aord
            · exact le_sSup hγmem
            · intro x hx
              have hx' := mem_leTruncSubspace_iff.mp hx
              refine mem_sSup_of_forall_single (p := 2) (by norm_num) (sSup S) x fun j _ ↦ ?_
              by_cases hjlt : j < toLex (Sum.inr γ')
              · rcases hj : ofLex j with n | δ
                · obtain ⟨α, hα⟩ := hord
                  have : j < toLex (Sum.inr α) := by
                    have hjeq : j = toLex (Sum.inl n) := by rw [← hj, toLex_ofLex]
                    rw [hjeq]; exact Sum.Lex.inl_lt_inr n α
                  exact le_sSup (show leTruncSubspace 2 (toLex (Sum.inr α) : ι) ∈ S from hα)
                    (single_mem_leTrunc_of_lt this (x j))
                · have hδγ : δ.1 < γ := by
                    have hjeq : j = toLex (Sum.inr δ) := by rw [← hj, toLex_ofLex]
                    rw [hjeq, Sum.Lex.inr_lt_inr_iff] at hjlt
                    exact hjlt
                  have hex : ∃ α ∈ Aord, δ < α := by
                    by_contra hnone
                    push Not at hnone
                    have hle : γ ≤ δ.1 := csSup_le hAsup_ne fun y ⟨a, ha, hay⟩ ↦ hay ▸ hnone a ha
                    exact not_le_of_gt hδγ hle
                  obtain ⟨α, hα, hδα⟩ := hex
                  have : j < toLex (Sum.inr α) := by
                    have hjeq : j = toLex (Sum.inr δ) := by rw [← hj, toLex_ofLex]
                    rw [hjeq, Sum.Lex.inr_lt_inr_iff]
                    exact hδα
                  exact le_sSup (show leTruncSubspace 2 (toLex (Sum.inr α) : ι) ∈ S from hα)
                    (single_mem_leTrunc_of_lt this (x j))
              · have hxj : x j = 0 := hx' j (le_of_not_gt hjlt)
                rw [hxj, lp.single_zero]
                exact zero_mem _
        · rw [not_bddAbove_iff] at hbdd
          have htop_eq : sSup S = ⊤ := sSup_truncRange_eq_top_of_unbounded (p := 2) (by norm_num)
            S (leTruncSubspace 2) (fun j c i hji ↦ single_mem_leTrunc_of_lt hji c) fun j ↦ by
              rcases hj : ofLex j with n | α
              · obtain ⟨α₀, hα₀⟩ := hord
                refine ⟨toLex (Sum.inr α₀), hα₀, ?_⟩
                have hjeq : j = toLex (Sum.inl n) := by rw [← hj, toLex_ofLex]
                rw [hjeq]; exact Sum.Lex.inl_lt_inr n α₀
              · obtain ⟨β, hβ, hαβ⟩ := hbdd α
                refine ⟨toLex (Sum.inr β), hβ, ?_⟩
                have hjeq : j = toLex (Sum.inr α) := by rw [← hj, toLex_ofLex]
                rw [hjeq, Sum.Lex.inr_lt_inr_iff]; exact hαβ
          exact Or.inl (Or.inr htop_eq)
      · let Aint : Set ℤ := {n : ℤ | leTruncSubspace 2 (toLex (Sum.inl n) : ι) ∈ S}
        by_cases hint : Aint.Nonempty
        · by_cases hbdd : BddAbove Aint
          · obtain ⟨n₀, hn₀, hmax⟩ := exists_max_of_bddAbove_int hint hbdd
            refine Or.inr ⟨toLex (Sum.inl n₀), Eq.symm (le_antisymm (sSup_le fun K hK ↦ ?_)
              (le_sSup hn₀))⟩
            rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
            · exact bot_le
            · exact absurd hK htop
            · rcases hi : ofLex i with n | α
              · have : i = toLex (Sum.inl n) := by rw [← hi, toLex_ofLex]
                rw [this] at hK ⊢
                exact leTrunc_mono (Sum.Lex.inl_le_inl_iff.mpr (hmax n hK))
              · have : i = toLex (Sum.inr α) := by rw [← hi, toLex_ofLex]
                rw [this] at hK
                exact absurd ⟨α, hK⟩ hord
          · rw [not_bddAbove_iff] at hbdd
            let α₀ : {o : Ordinal.{0} // o < ω₁} :=
              ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
            refine Or.inr ⟨toLex (Sum.inr α₀), Eq.symm (le_antisymm (sSup_le fun K hK ↦ ?_)
              fun x hx ↦ mem_sSup_of_forall_single (p := 2) (by norm_num) (sSup S) x fun j _ ↦ ?_)⟩
            · rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
              · exact bot_le
              · exact absurd hK htop
              · rcases hi : ofLex i with n | α
                · have : i = toLex (Sum.inl n) := by rw [← hi, toLex_ofLex]
                  rw [this]; exact leTrunc_mono (Sum.Lex.inl_le_inr n α₀)
                · have : i = toLex (Sum.inr α) := by rw [← hi, toLex_ofLex]
                  rw [this] at hK; exact absurd ⟨α, hK⟩ hord
            · have hx' := mem_leTruncSubspace_iff.mp hx
              by_cases hjlt : j < toLex (Sum.inr α₀)
              · rcases hj : ofLex j with n | δ
                · obtain ⟨m, hm, hnm⟩ := hbdd n
                  have : j < toLex (Sum.inl m) := by
                    have hjeq : j = toLex (Sum.inl n) := by rw [← hj, toLex_ofLex]
                    rw [hjeq, Sum.Lex.inl_lt_inl_iff]; exact hnm
                  exact le_sSup (show leTruncSubspace 2 (toLex (Sum.inl m) : ι) ∈ S from hm)
                    (single_mem_leTrunc_of_lt this (x j))
                · exfalso
                  have hjeq : j = toLex (Sum.inr δ) := by rw [← hj, toLex_ofLex]
                  rw [hjeq, Sum.Lex.inr_lt_inr_iff] at hjlt
                  exact not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ δ.1) (show δ.1 < 0 from hjlt)
              · have hxj : x j = 0 := hx' j (le_of_not_gt hjlt)
                rw [hxj, lp.single_zero]; exact zero_mem _
        · have hle : sSup S ≤ ⊥ := sSup_le fun K hK ↦ by
            rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
            · exact le_rfl
            · exact absurd hK htop
            · rcases hi : ofLex i with n | α
              · have : i = toLex (Sum.inl n) := by rw [← hi, toLex_ofLex]
                rw [this] at hK; exact absurd ⟨n, hK⟩ hint
              · have : i = toLex (Sum.inr α) := by rw [← hi, toLex_ofLex]
                rw [this] at hK; exact absurd ⟨α, hK⟩ hord
          exact Or.inl (Or.inl (le_bot_iff.mp hle))
  · by_cases hbot : (⊥ : ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) 2)) ∈ S
    · exact Or.inl (Or.inl (le_bot_iff.mp (sInf_le hbot)))
    · let Aint : Set ℤ := {n : ℤ | leTruncSubspace 2 (toLex (Sum.inl n) : ι) ∈ S}
      by_cases hint : Aint.Nonempty
      · by_cases hbdd : BddBelow Aint
        · obtain ⟨n₀, hn₀, hmin⟩ := exists_min_of_bddBelow_int hint hbdd
          refine Or.inr ⟨toLex (Sum.inl n₀), Eq.symm (le_antisymm (sInf_le hn₀)
            (le_sInf fun K hK ↦ ?_))⟩
          rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
          · exact absurd hK hbot
          · exact le_top
          · rcases hi : ofLex i with n | α
            · have : i = toLex (Sum.inl n) := by rw [← hi, toLex_ofLex]
              rw [this] at hK ⊢
              exact leTrunc_mono (Sum.Lex.inl_le_inl_iff.mpr (hmin n hK))
            · have : i = toLex (Sum.inr α) := by rw [← hi, toLex_ofLex]
              rw [this]; exact leTrunc_mono (Sum.Lex.inl_le_inr n₀ α)
        · rw [not_bddBelow_iff] at hbdd
          have hbot_eq : sInf S = ⊥ := sInf_truncRange_eq_bot_of_unbounded S (leTruncSubspace 2)
            (fun x i hx j hij ↦ mem_leTruncSubspace_iff.mp hx j hij.le) fun j ↦ by
              rcases hj : ofLex j with n | α
              · obtain ⟨m, hm, hmn⟩ := hbdd n
                refine ⟨toLex (Sum.inl m), hm, ?_⟩
                have hjeq : j = toLex (Sum.inl n) := by rw [← hj, toLex_ofLex]
                rw [hjeq, Sum.Lex.inl_lt_inl_iff]; exact hmn
              · obtain ⟨m, hm⟩ := hint
                refine ⟨toLex (Sum.inl m), hm, ?_⟩
                have hjeq : j = toLex (Sum.inr α) := by rw [← hj, toLex_ofLex]
                rw [hjeq]; exact Sum.Lex.inl_lt_inr m α
          exact Or.inl (Or.inl hbot_eq)
      · let Aord : Set {o : Ordinal.{0} // o < ω₁} :=
          {α | leTruncSubspace 2 (toLex (Sum.inr α) : ι) ∈ S}
        by_cases hord : Aord.Nonempty
        · have hne_o : (Subtype.val '' Aord : Set Ordinal.{0}).Nonempty := hord.image _
          let γ := sInf (Subtype.val '' Aord)
          have hγ_mem : γ ∈ Subtype.val '' Aord := csInf_mem hne_o
          obtain ⟨α₀, hα₀, hα₀eq⟩ := hγ_mem
          refine Or.inr ⟨toLex (Sum.inr α₀), Eq.symm (le_antisymm (sInf_le hα₀)
            (le_sInf fun K hK ↦ ?_))⟩
          rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
          · exact absurd hK hbot
          · exact le_top
          · rcases hi : ofLex i with n | α
            · have : i = toLex (Sum.inl n) := by rw [← hi, toLex_ofLex]
              rw [this] at hK; exact absurd ⟨n, hK⟩ hint
            · have : i = toLex (Sum.inr α) := by rw [← hi, toLex_ofLex]
              rw [this] at hK ⊢
              exact leTrunc_mono (Sum.Lex.inr_le_inr_iff.mpr
                (show α₀.1 ≤ α.1 from hα₀eq ▸ csInf_le (OrderBot.bddBelow _) ⟨α, hK, rfl⟩))
        · have hle : ⊤ ≤ sInf S := le_sInf fun K hK ↦ by
            rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
            · exact absurd hK hbot
            · exact le_rfl
            · rcases hi : ofLex i with n | α
              · have : i = toLex (Sum.inl n) := by rw [← hi, toLex_ofLex]
                rw [this] at hK; exact absurd ⟨n, hK⟩ hint
              · have : i = toLex (Sum.inr α) := by rw [← hi, toLex_ofLex]
                rw [this] at hK; exact absurd ⟨α, hK⟩ hord
          exact Or.inl (Or.inr (top_le_iff.mp hle))

private lemma predSubspace_top_l2IntOmega1Nest :
    BanachNest.predSubspace l2IntOmega1Nest ⊤ = ⊤ := by
  classical
  let ι := ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁}
  rw [BanachNest.predSubspace_def]
  exact sSup_truncRange_eq_top_of_unbounded (p := 2) (by norm_num)
    {M ∈ l2IntOmega1Nest | M < ⊤} (leTruncSubspace 2)
    (fun j c i hji ↦ single_mem_leTrunc_of_lt hji c) fun j ↦ by
      rcases hj : ofLex j with n | α
      · let α₀ : {o : Ordinal.{0} // o < ω₁} :=
          ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
        refine ⟨toLex (Sum.inr α₀), ⟨Or.inr ⟨toLex (Sum.inr α₀), rfl⟩,
          l2IntOmega1_lt_top _⟩, ?_⟩
        have hjeq : j = toLex (Sum.inl n) := by rw [← hj, toLex_ofLex]
        rw [hjeq]; exact Sum.Lex.inl_lt_inr n α₀
      · let α₁ : {o : Ordinal.{0} // o < ω₁} :=
          ⟨Order.succ α.1, (Cardinal.isSuccLimit_omega 1).succ_lt α.2⟩
        refine ⟨toLex (Sum.inr α₁), ⟨Or.inr ⟨toLex (Sum.inr α₁), rfl⟩,
          l2IntOmega1_lt_top _⟩, ?_⟩
        have hjeq : j = toLex (Sum.inr α) := by rw [← hj, toLex_ofLex]
        rw [hjeq, Sum.Lex.inr_lt_inr_iff]; exact Order.lt_succ α.1

private lemma succSubspace_bot_l2IntOmega1Nest :
    BanachNest.succSubspace l2IntOmega1Nest ⊥ = ⊥ := by
  rw [BanachNest.succSubspace_def]
  exact sInf_truncRange_eq_bot_of_unbounded {M ∈ l2IntOmega1Nest | ⊥ < M} (leTruncSubspace 2)
    (fun x i hx j hij ↦ mem_leTruncSubspace_iff.mp hx j hij.le) fun j ↦ by
      rcases hj : ofLex j with n | α
      · refine ⟨toLex (Sum.inl (n - 1)), ⟨Or.inr ⟨toLex (Sum.inl (n - 1)), rfl⟩,
          l2IntOmega1_bot_lt _⟩, ?_⟩
        have hjeq : j = toLex (Sum.inl n) := by rw [← hj, toLex_ofLex]
        rw [hjeq, Sum.Lex.inl_lt_inl_iff]; exact sub_one_lt n
      · refine ⟨toLex (Sum.inl 0), ⟨Or.inr ⟨toLex (Sum.inl 0), rfl⟩,
          l2IntOmega1_bot_lt _⟩, ?_⟩
        have hjeq : j = toLex (Sum.inr α) := by rw [← hj, toLex_ofLex]
        rw [hjeq]; exact Sum.Lex.inl_lt_inr 0 α

private lemma leftDenseSubspace_eq_top_l2IntOmega1Nest :
    BanachNest.leftDenseSubspace l2IntOmega1Nest = ⊤ := by
  refine top_le_iff.mp fun x _ ↦ ?_
  let ι := ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁}
  let A : Set {o : Ordinal.{0} // o < ω₁} := {α | x (toLex (Sum.inr α) : ι) ≠ 0}
  have hA : A.Countable := (countable_support_l2 x).preimage
    (fun a b h ↦ by simpa using h)
  obtain ⟨α, hα⟩ := countable_ordinal_iSup_lt hA
  let N := leTruncSubspace (ι := ι) 2 (toLex (Sum.inr α))
  have hN : N ∈ l2IntOmega1Nest := Or.inr ⟨toLex (Sum.inr α), rfl⟩
  have hN_pred : BanachNest.predSubspace l2IntOmega1Nest N ≠ ⊤ := fun htop ↦
    (l2IntOmega1_lt_top (toLex (Sum.inr α))).ne
      (le_antisymm le_top (htop ▸ BanachNest.predSubspace_le l2IntOmega1Nest N))
  refine BanachNest.mem_leftDenseSubspace_of_mem hN hN_pred
    (mem_leTruncSubspace_iff.mpr fun j hj ↦ ?_)
  rcases hj' : ofLex j with n | β
  · exfalso
    have hjeq : j = toLex (Sum.inl n) := by rw [← hj', toLex_ofLex]
    rw [hjeq] at hj
    exact Sum.Lex.not_inr_le_inl hj
  · have hjeq : j = toLex (Sum.inr β) := by rw [← hj', toLex_ofLex]
    rw [hjeq] at hj ⊢
    rw [Sum.Lex.inr_le_inr_iff] at hj
    by_contra hnz
    exact not_le_of_gt (hα β hnz) hj

/-- **Section 2 & Lemma 2.4 Erratum 2** (`main.tex:193,486-487`): on
`ℓ²(ℤ ⊕ₗ ω₁)`, the coordinate nest `l2IntOmega1Nest` satisfies `X₋ = X` and `{0}₊ = {0}`, yet
`𝒟₁(𝒩) = X`. -/
theorem errata_leftDenseSubspace_eq_top_pred_eq_top_l2_omega1 :
    BanachNest.IsNest l2IntOmega1Nest ∧
      2 ≤ Module.rank ℂ (lp (fun _ : ℤ ⊕ₗ {o : Ordinal.{0} // o < ω₁} ↦ ℂ) 2) ∧
      BanachNest.predSubspace l2IntOmega1Nest ⊤ = ⊤ ∧
      BanachNest.succSubspace l2IntOmega1Nest ⊥ = ⊥ ∧
      BanachNest.leftDenseSubspace l2IntOmega1Nest = ⊤ :=
  ⟨isNest_l2IntOmega1Nest,
    two_le_rank_lp ⟨toLex (Sum.inl (0 : ℤ)), toLex (Sum.inl 1), by decide⟩,
    predSubspace_top_l2IntOmega1Nest, succSubspace_bot_l2IntOmega1Nest,
    leftDenseSubspace_eq_top_l2IntOmega1Nest⟩

end L2IntOmega1Counterexample

section L2Omega1DualIntCounterexample

/-- Coordinate nest on `lp (fun _ : ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ ↦ ℂ) 2` with
`M i = {x | ∀ j, i < j → x j = 0}`. -/
noncomputable def l2Omega1DualIntNest :
    Set (ClosedSubmodule ℂ (lp (fun _ : ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ ↦ ℂ) 2)) :=
  {⊥, ⊤} ∪ Set.range (ltTruncSubspace (ι := ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ) 2)

private lemma l2Omega1DualInt_bot_lt (i : ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ) :
    ⊥ < ltTruncSubspace (ι := ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ) 2 i := by
  classical
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  let j : ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ := match ofLex i with
    | Sum.inl d => toLex (Sum.inl (OrderDual.toDual
        ⟨Order.succ (OrderDual.ofDual d).1,
          (Cardinal.isSuccLimit_omega 1).succ_lt (OrderDual.ofDual d).2⟩))
    | Sum.inr n => toLex (Sum.inr n)
  have hji : j ≤ i := by
    rcases hi : ofLex i with d | n
    · have hj_eq : j = toLex (Sum.inl (OrderDual.toDual
          ⟨Order.succ (OrderDual.ofDual d).1,
            (Cardinal.isSuccLimit_omega 1).succ_lt (OrderDual.ofDual d).2⟩)) := by
        simp [j, hi]
      have hi_eq : i = toLex (Sum.inl d) := by rw [← hi, toLex_ofLex]
      rw [hj_eq, hi_eq, Sum.Lex.inl_le_inl_iff]
      conv_rhs => rw [← OrderDual.toDual_ofDual d]
      rw [OrderDual.toDual_le_toDual]
      exact Order.le_succ (OrderDual.ofDual d).1
    · have hj_eq : j = toLex (Sum.inr n) := by simp [j, hi]
      have hi_eq : i = toLex (Sum.inr n) := by rw [← hi, toLex_ofLex]
      rw [hj_eq, hi_eq]
  have hmem : lp.single (2 : ℝ≥0∞) j (1 : ℂ) ∈ ltTruncSubspace 2 i :=
    single_mem_ltTrunc_of_le hji 1
  rw [← h, ClosedSubmodule.mem_bot] at hmem
  have h0 := congrArg (fun x : lp _ 2 ↦ x j) hmem
  simp at h0

private lemma l2Omega1DualInt_lt_top (i : ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ) :
    ltTruncSubspace (ι := ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ) 2 i < ⊤ := by
  classical
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  let k : ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ := match ofLex i with
    | Sum.inl _ => toLex (Sum.inr (0 : ℤ))
    | Sum.inr n => toLex (Sum.inr (n + 1))
  have hik : i < k := by
    rcases hi : ofLex i with d | n
    · have : i = toLex (Sum.inl d) := by rw [← hi, toLex_ofLex]
      subst this
      simp [k, Sum.Lex.inl_lt_inr d (0 : ℤ)]
    · have : i = toLex (Sum.inr n) := by rw [← hi, toLex_ofLex]
      subst this
      simp [k, lt_add_one n]
  have hmem : lp.single (2 : ℝ≥0∞) k (1 : ℂ) ∈ ltTruncSubspace 2 i := by rw [h]; trivial
  have h0 := mem_ltTruncSubspace_iff.mp hmem k hik
  simp at h0

private lemma isNest_l2Omega1DualIntNest : BanachNest.IsNest l2Omega1DualIntNest := by
  classical
  let ι := ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ
  rw [BanachNest.isNest_iff]
  refine ⟨by simp [l2Omega1DualIntNest], by simp [l2Omega1DualIntNest], fun S hS ↦ ?_,
    fun S hS ↦ ?_, isChain_truncRange _ ltTrunc_mono⟩
  · by_cases htop : (⊤ : ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) 2)) ∈ S
    · exact Or.inl (Or.inr (top_le_iff.mp (le_sSup htop)))
    · let Aint : Set ℤ := {n : ℤ | ltTruncSubspace 2 (toLex (Sum.inr n) : ι) ∈ S}
      by_cases hint : Aint.Nonempty
      · by_cases hbdd : BddAbove Aint
        · obtain ⟨n₀, hn₀, hmax⟩ := exists_max_of_bddAbove_int hint hbdd
          refine Or.inr ⟨toLex (Sum.inr n₀), Eq.symm (le_antisymm (sSup_le fun K hK ↦ ?_)
            (le_sSup hn₀))⟩
          rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
          · exact bot_le
          · exact absurd hK htop
          · rcases hi : ofLex i with d | n
            · have : i = toLex (Sum.inl d) := by rw [← hi, toLex_ofLex]
              rw [this]; exact ltTrunc_mono (Sum.Lex.inl_le_inr d n₀)
            · have : i = toLex (Sum.inr n) := by rw [← hi, toLex_ofLex]
              rw [this] at hK ⊢
              exact ltTrunc_mono (Sum.Lex.inr_le_inr_iff.mpr (hmax n hK))
        · rw [not_bddAbove_iff] at hbdd
          have htop_eq : sSup S = ⊤ := sSup_truncRange_eq_top_of_unbounded (p := 2) (by norm_num)
            S (ltTruncSubspace 2) (fun j c i hji ↦ single_mem_ltTrunc_of_le hji.le c) fun j ↦ by
              rcases hj : ofLex j with d | n
              · obtain ⟨n₀, hn₀⟩ := hint
                refine ⟨toLex (Sum.inr n₀), hn₀, ?_⟩
                have hjeq : j = toLex (Sum.inl d) := by rw [← hj, toLex_ofLex]
                rw [hjeq]; exact Sum.Lex.inl_lt_inr d n₀
              · obtain ⟨m, hm, hnm⟩ := hbdd n
                refine ⟨toLex (Sum.inr m), hm, ?_⟩
                have hjeq : j = toLex (Sum.inr n) := by rw [← hj, toLex_ofLex]
                rw [hjeq, Sum.Lex.inr_lt_inr_iff]; exact hnm
          exact Or.inl (Or.inr htop_eq)
      · let Aord : Set {o : Ordinal.{0} // o < ω₁} :=
          {α | ltTruncSubspace 2 (toLex (Sum.inl (OrderDual.toDual α)) : ι) ∈ S}
        by_cases hord : Aord.Nonempty
        · have hne_o : (Subtype.val '' Aord : Set Ordinal.{0}).Nonempty := hord.image _
          let γ := sInf (Subtype.val '' Aord)
          obtain ⟨α₀, hα₀, hα₀eq⟩ := csInf_mem hne_o
          refine Or.inr ⟨toLex (Sum.inl (OrderDual.toDual α₀)), Eq.symm (le_antisymm
            (sSup_le fun K hK ↦ ?_) (le_sSup hα₀))⟩
          rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
          · exact bot_le
          · exact absurd hK htop
          · rcases hi : ofLex i with d | n
            · have : i = toLex (Sum.inl d) := by rw [← hi, toLex_ofLex]
              rw [this] at hK ⊢
              refine ltTrunc_mono (Sum.Lex.inl_le_inl_iff.mpr ?_)
              conv_lhs => rw [← OrderDual.toDual_ofDual d]
              exact OrderDual.toDual_le_toDual.mpr
                (show α₀.1 ≤ (OrderDual.ofDual d).1 from
                  hα₀eq ▸ csInf_le (OrderBot.bddBelow _) ⟨OrderDual.ofDual d, hK, rfl⟩)
            · have : i = toLex (Sum.inr n) := by rw [← hi, toLex_ofLex]
              rw [this] at hK; exact absurd ⟨n, hK⟩ hint
        · have hle : sSup S ≤ ⊥ := sSup_le fun K hK ↦ by
            rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
            · exact le_rfl
            · exact absurd hK htop
            · rcases hi : ofLex i with d | n
              · have : i = toLex (Sum.inl d) := by rw [← hi, toLex_ofLex]
                rw [this] at hK; exact absurd ⟨OrderDual.ofDual d, hK⟩ hord
              · have : i = toLex (Sum.inr n) := by rw [← hi, toLex_ofLex]
                rw [this] at hK; exact absurd ⟨n, hK⟩ hint
          exact Or.inl (Or.inl (le_bot_iff.mp hle))
  · by_cases hbot : (⊥ : ClosedSubmodule ℂ (lp (fun _ : ι ↦ ℂ) 2)) ∈ S
    · exact Or.inl (Or.inl (le_bot_iff.mp (sInf_le hbot)))
    · let Aord : Set {o : Ordinal.{0} // o < ω₁} :=
        {α | ltTruncSubspace 2 (toLex (Sum.inl (OrderDual.toDual α)) : ι) ∈ S}
      by_cases hord : Aord.Nonempty
      · by_cases hbdd : BddAbove Aord
        · obtain ⟨β, hβ⟩ := hbdd
          let Asup : Set Ordinal.{0} := Subtype.val '' Aord
          have hAsup_ne : Asup.Nonempty := hord.image _
          have hAsup_bdd : BddAbove Asup := ⟨β.1, fun x ⟨a, ha, hax⟩ ↦ hax ▸ hβ ha⟩
          let γ : Ordinal.{0} := sSup Asup
          have hγ_le : γ ≤ β.1 := csSup_le hAsup_ne fun x ⟨a, ha, hax⟩ ↦ hax ▸ hβ ha
          have hγ_lt : γ < ω₁ := lt_of_le_of_lt hγ_le β.2
          let γ' : {o : Ordinal.{0} // o < ω₁} := ⟨γ, hγ_lt⟩
          refine Or.inr ⟨toLex (Sum.inl (OrderDual.toDual γ')),
            Eq.symm (le_antisymm ?_ (le_sInf fun K hK ↦ ?_))⟩
          · intro x hx
            rw [mem_ltTruncSubspace_iff]
            intro j hj
            rcases hj' : ofLex j with d | n
            · have hjeq : j = toLex (Sum.inl d) := by rw [← hj', toLex_ofLex]
              rw [hjeq, Sum.Lex.inl_lt_inl_iff, ← OrderDual.toDual_ofDual d,
                OrderDual.toDual_lt_toDual] at hj
              have hex : ∃ α ∈ Aord, (OrderDual.ofDual d) < α := by
                by_contra hnone
                push Not at hnone
                have hle : γ ≤ (OrderDual.ofDual d).1 :=
                  csSup_le hAsup_ne fun y ⟨a, ha, hay⟩ ↦ hay ▸ hnone a ha
                exact not_le_of_gt hj hle
              obtain ⟨α, hα, hdα⟩ := hex
              have hlt : toLex (Sum.inl (OrderDual.toDual α) : ι) < j := by
                rw [hjeq, Sum.Lex.inl_lt_inl_iff, ← OrderDual.toDual_ofDual d,
                  OrderDual.toDual_lt_toDual]
                exact hdα
              exact mem_ltTruncSubspace_iff.mp
                (sInf_le (show ltTruncSubspace 2 (toLex (Sum.inl (OrderDual.toDual α)) : ι) ∈ S
                  from hα) hx) j hlt
            · obtain ⟨α, hα⟩ := hord
              have hlt : toLex (Sum.inl (OrderDual.toDual α) : ι) < j := by
                have hjeq : j = toLex (Sum.inr n) := by rw [← hj', toLex_ofLex]
                rw [hjeq]; exact Sum.Lex.inl_lt_inr (OrderDual.toDual α) n
              exact mem_ltTruncSubspace_iff.mp
                (sInf_le (show ltTruncSubspace 2 (toLex (Sum.inl (OrderDual.toDual α)) : ι) ∈ S
                  from hα) hx) j hlt
          · rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
            · exact absurd hK hbot
            · exact le_top
            · rcases hi : ofLex i with d | n
              · have : i = toLex (Sum.inl d) := by rw [← hi, toLex_ofLex]
                rw [this] at hK ⊢
                refine ltTrunc_mono (Sum.Lex.inl_le_inl_iff.mpr ?_)
                conv_rhs => rw [← OrderDual.toDual_ofDual d]
                exact OrderDual.toDual_le_toDual.mpr
                  (le_csSup hAsup_bdd ⟨OrderDual.ofDual d, hK, rfl⟩)
              · have : i = toLex (Sum.inr n) := by rw [← hi, toLex_ofLex]
                rw [this]
                exact ltTrunc_mono (Sum.Lex.inl_le_inr (OrderDual.toDual γ') n)
        · rw [not_bddAbove_iff] at hbdd
          have hbot_eq : sInf S = ⊥ := sInf_truncRange_eq_bot_of_unbounded S (ltTruncSubspace 2)
            (fun x i hx j hij ↦ mem_ltTruncSubspace_iff.mp hx j hij) fun j ↦ by
              rcases hj : ofLex j with d | n
              · obtain ⟨α, hα, hdα⟩ := hbdd (OrderDual.ofDual d)
                refine ⟨toLex (Sum.inl (OrderDual.toDual α)), hα, ?_⟩
                have hjeq : j = toLex (Sum.inl d) := by rw [← hj, toLex_ofLex]
                rw [hjeq, Sum.Lex.inl_lt_inl_iff, ← OrderDual.toDual_ofDual d,
                  OrderDual.toDual_lt_toDual]
                exact hdα
              · obtain ⟨α, hα⟩ := hord
                refine ⟨toLex (Sum.inl (OrderDual.toDual α)), hα, ?_⟩
                have hjeq : j = toLex (Sum.inr n) := by rw [← hj, toLex_ofLex]
                rw [hjeq]; exact Sum.Lex.inl_lt_inr (OrderDual.toDual α) n
          exact Or.inl (Or.inl hbot_eq)
      · let Aint : Set ℤ := {n : ℤ | ltTruncSubspace 2 (toLex (Sum.inr n) : ι) ∈ S}
        by_cases hint : Aint.Nonempty
        · by_cases hbdd : BddBelow Aint
          · obtain ⟨n₀, hn₀, hmin⟩ := exists_min_of_bddBelow_int hint hbdd
            refine Or.inr ⟨toLex (Sum.inr n₀), Eq.symm (le_antisymm (sInf_le hn₀)
              (le_sInf fun K hK ↦ ?_))⟩
            rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
            · exact absurd hK hbot
            · exact le_top
            · rcases hi : ofLex i with d | n
              · have : i = toLex (Sum.inl d) := by rw [← hi, toLex_ofLex]
                rw [this] at hK; exact absurd ⟨OrderDual.ofDual d, hK⟩ hord
              · have : i = toLex (Sum.inr n) := by rw [← hi, toLex_ofLex]
                rw [this] at hK ⊢
                exact ltTrunc_mono (Sum.Lex.inr_le_inr_iff.mpr (hmin n hK))
          · rw [not_bddBelow_iff] at hbdd
            let α₀ : {o : Ordinal.{0} // o < ω₁} :=
              ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
            refine Or.inr ⟨toLex (Sum.inl (OrderDual.toDual α₀)),
              Eq.symm (le_antisymm (fun x hx ↦ mem_ltTruncSubspace_iff.mpr fun j hj ↦ ?_)
                (le_sInf fun K hK ↦ ?_))⟩
            · rcases hj' : ofLex j with d | k
              · exfalso
                have hjeq : j = toLex (Sum.inl d) := by rw [← hj', toLex_ofLex]
                rw [hjeq, Sum.Lex.inl_lt_inl_iff, ← OrderDual.toDual_ofDual d,
                  OrderDual.toDual_lt_toDual] at hj
                exact not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ (OrderDual.ofDual d).1)
                  (show (OrderDual.ofDual d).1 < 0 from hj)
              · obtain ⟨n, hn, hnk⟩ := hbdd k
                have hnj : toLex (Sum.inr n : ι) < j := by
                  have hjeq : j = toLex (Sum.inr k) := by rw [← hj', toLex_ofLex]
                  rw [hjeq, Sum.Lex.inr_lt_inr_iff]; exact hnk
                exact mem_ltTruncSubspace_iff.mp
                  (sInf_le (show ltTruncSubspace 2 (toLex (Sum.inr n) : ι) ∈ S from hn) hx) j hnj
            · rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
              · exact absurd hK hbot
              · exact le_top
              · rcases hi : ofLex i with d | n
                · have : i = toLex (Sum.inl d) := by rw [← hi, toLex_ofLex]
                  rw [this] at hK; exact absurd ⟨OrderDual.ofDual d, hK⟩ hord
                · have : i = toLex (Sum.inr n) := by rw [← hi, toLex_ofLex]
                  rw [this]; exact ltTrunc_mono (Sum.Lex.inl_le_inr (OrderDual.toDual α₀) n)
        · have hle : ⊤ ≤ sInf S := le_sInf fun K hK ↦ by
            rcases hS hK with (rfl | rfl) | ⟨i, rfl⟩
            · exact absurd hK hbot
            · exact le_rfl
            · rcases hi : ofLex i with d | n
              · have : i = toLex (Sum.inl d) := by rw [← hi, toLex_ofLex]
                rw [this] at hK; exact absurd ⟨OrderDual.ofDual d, hK⟩ hord
              · have : i = toLex (Sum.inr n) := by rw [← hi, toLex_ofLex]
                rw [this] at hK; exact absurd ⟨n, hK⟩ hint
          exact Or.inl (Or.inr (top_le_iff.mp hle))

private lemma predSubspace_top_l2Omega1DualIntNest :
    BanachNest.predSubspace l2Omega1DualIntNest ⊤ = ⊤ := by
  classical
  rw [BanachNest.predSubspace_def]
  exact sSup_truncRange_eq_top_of_unbounded (p := 2) (by norm_num)
    {M ∈ l2Omega1DualIntNest | M < ⊤} (ltTruncSubspace 2)
    (fun j c i hji ↦ single_mem_ltTrunc_of_le hji.le c) fun j ↦ by
      rcases hj : ofLex j with d | n
      · refine ⟨toLex (Sum.inr (0 : ℤ)), ⟨Or.inr ⟨toLex (Sum.inr (0 : ℤ)), rfl⟩,
          l2Omega1DualInt_lt_top _⟩, ?_⟩
        have hjeq : j = toLex (Sum.inl d) := by rw [← hj, toLex_ofLex]
        rw [hjeq]; exact Sum.Lex.inl_lt_inr d 0
      · refine ⟨toLex (Sum.inr (n + 1)), ⟨Or.inr ⟨toLex (Sum.inr (n + 1)), rfl⟩,
          l2Omega1DualInt_lt_top _⟩, ?_⟩
        have hjeq : j = toLex (Sum.inr n) := by rw [← hj, toLex_ofLex]
        rw [hjeq, Sum.Lex.inr_lt_inr_iff]; exact lt_add_one n

private lemma succSubspace_bot_l2Omega1DualIntNest :
    BanachNest.succSubspace l2Omega1DualIntNest ⊥ = ⊥ := by
  rw [BanachNest.succSubspace_def]
  exact sInf_truncRange_eq_bot_of_unbounded {M ∈ l2Omega1DualIntNest | ⊥ < M} (ltTruncSubspace 2)
    (fun x i hx j hij ↦ mem_ltTruncSubspace_iff.mp hx j hij) fun j ↦ by
      rcases hj : ofLex j with d | n
      · let α₁ : {o : Ordinal.{0} // o < ω₁} :=
          ⟨Order.succ (OrderDual.ofDual d).1,
            (Cardinal.isSuccLimit_omega 1).succ_lt (OrderDual.ofDual d).2⟩
        refine ⟨toLex (Sum.inl (OrderDual.toDual α₁)),
          ⟨Or.inr ⟨toLex (Sum.inl (OrderDual.toDual α₁)), rfl⟩,
            l2Omega1DualInt_bot_lt _⟩, ?_⟩
        have hjeq : j = toLex (Sum.inl d) := by rw [← hj, toLex_ofLex]
        rw [hjeq, Sum.Lex.inl_lt_inl_iff, ← OrderDual.toDual_ofDual d,
          OrderDual.toDual_lt_toDual]
        exact Order.lt_succ (OrderDual.ofDual d).1
      · let α₀ : {o : Ordinal.{0} // o < ω₁} :=
          ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
        refine ⟨toLex (Sum.inl (OrderDual.toDual α₀)),
          ⟨Or.inr ⟨toLex (Sum.inl (OrderDual.toDual α₀)), rfl⟩,
            l2Omega1DualInt_bot_lt _⟩, ?_⟩
        have hjeq : j = toLex (Sum.inr n) := by rw [← hj, toLex_ofLex]
        rw [hjeq]; exact Sum.Lex.inl_lt_inr (OrderDual.toDual α₀) n

private lemma rightAnnihilatorSubspace_eq_top_l2Omega1DualIntNest :
    BanachNest.rightAnnihilatorSubspace l2Omega1DualIntNest = ⊤ := by
  classical
  refine top_le_iff.mp fun f _ ↦ ?_
  let ι := ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ
  let A : Set {o : Ordinal.{0} // o < ω₁} :=
    {α | f (lp.single (2 : ℝ≥0∞) (toLex (Sum.inl (OrderDual.toDual α) : ι)) (1 : ℂ)) ≠ 0}
  have hA : A.Countable := (countable_support_dual_l2 f).preimage
    (fun a b h ↦ by simpa using h)
  obtain ⟨α, hα⟩ := countable_ordinal_iSup_lt hA
  let N := ltTruncSubspace (ι := ι) 2 (toLex (Sum.inl (OrderDual.toDual α)))
  have hN : N ∈ l2Omega1DualIntNest := Or.inr ⟨_, rfl⟩
  have hN0 : N ≠ ⊥ := (l2Omega1DualInt_bot_lt (toLex (Sum.inl (OrderDual.toDual α)))).ne'
  refine BanachNest.mem_rightAnnihilatorSubspace_of_mem hN hN0
    (BanachNest.dualAnnihilator_anti (BanachNest.predSubspace_le l2Omega1DualIntNest N) ?_)
  rw [BanachNest.mem_dualAnnihilator_iff]
  intro x hx
  have hx' := mem_ltTruncSubspace_iff.mp hx
  have hsum : HasSum (fun j : ι ↦ f (lp.single (2 : ℝ≥0∞) j (x j))) (f x) := by
    simpa [Function.comp_def] using (lp.hasSum_single (p := 2) (by norm_num) x).map f f.continuous
  have hzero : ∀ j : ι, f (lp.single (2 : ℝ≥0∞) j (x j)) = 0 := fun j ↦ by
    by_cases hj : toLex (Sum.inl (OrderDual.toDual α) : ι) < j
    · rw [hx' j hj, lp.single_zero, map_zero]
    · have hle : j ≤ toLex (Sum.inl (OrderDual.toDual α) : ι) := le_of_not_gt hj
      rcases hj' : ofLex j with d | n
      · have hjeq : j = toLex (Sum.inl d) := by rw [← hj', toLex_ofLex]
        rw [hjeq] at hle ⊢
        rw [Sum.Lex.inl_le_inl_iff, ← OrderDual.toDual_ofDual d,
          OrderDual.toDual_le_toDual] at hle
        have hnot : OrderDual.ofDual d ∉ A := fun hmem ↦ not_le_of_gt (hα _ hmem) hle
        have hf0 : f (lp.single (2 : ℝ≥0∞) (toLex (Sum.inl d : ι)) (1 : ℂ)) = 0 := by
          simpa [A] using hnot
        have hs : lp.single (E := fun _ : ι ↦ ℂ) (2 : ℝ≥0∞) (toLex (Sum.inl d : ι))
              (x (toLex (Sum.inl d))) =
            x (toLex (Sum.inl d)) • lp.single (2 : ℝ≥0∞) (toLex (Sum.inl d : ι)) (1 : ℂ) := by
          ext k; by_cases hk : toLex (Sum.inl d) = k <;> simp [lp.coeFn_smul, lp.coeFn_single, hk]
        rw [hs, map_smul, hf0, smul_zero]
      · exfalso
        have hjeq : j = toLex (Sum.inr n) := by rw [← hj', toLex_ofLex]
        rw [hjeq] at hle
        exact Sum.Lex.not_inr_le_inl hle
  have h0 : HasSum (fun j : ι ↦ f (lp.single (2 : ℝ≥0∞) j (x j))) 0 := by
    simp [hzero, hasSum_zero]
  exact hsum.unique h0

/-- **Section 2 & Lemma 2.4 Erratum 3** (`main.tex:194-195,486-487`): on
`ℓ²(ω₁ᵒᵈ ⊕ₗ ℤ)`, the coordinate nest `l2Omega1DualIntNest` satisfies `X₋ = X` and `{0}₊ = {0}`,
yet `𝒟₂(𝒩) = X*`. -/
theorem errata_rightAnnihilatorSubspace_eq_top_succ_eq_bot_l2_omega1 :
    BanachNest.IsNest l2Omega1DualIntNest ∧
      2 ≤ Module.rank ℂ (lp (fun _ : ({o : Ordinal.{0} // o < ω₁})ᵒᵈ ⊕ₗ ℤ ↦ ℂ) 2) ∧
      BanachNest.predSubspace l2Omega1DualIntNest ⊤ = ⊤ ∧
      BanachNest.succSubspace l2Omega1DualIntNest ⊥ = ⊥ ∧
      BanachNest.rightAnnihilatorSubspace l2Omega1DualIntNest = ⊤ :=
  ⟨isNest_l2Omega1DualIntNest,
    two_le_rank_lp ⟨toLex (Sum.inr (0 : ℤ)), toLex (Sum.inr 1), by decide⟩,
    predSubspace_top_l2Omega1DualIntNest, succSubspace_bot_l2Omega1DualIntNest,
    rightAnnihilatorSubspace_eq_top_l2Omega1DualIntNest⟩

end L2Omega1DualIntCounterexample

end Papers.arxiv_1311_5276
