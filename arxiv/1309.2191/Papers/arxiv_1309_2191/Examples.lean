module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Murphy, Eyvindur Ari Palsson, and
   Giorgis Petridis, "The Cardinality of Sumsets: Different Summands", arXiv:1309.2191 (v3),
   https://arxiv.org/abs/1309.2191. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Extremal Sumset Examples (Example 1.2 and Section 4)

This module formalizes Example 1.2 and Section 4 of `main.tex`
(`arXiv:1309.2191v3`):

* Equal-`α` construction (`main.tex:370–413`): for `2 ≤ h`, `1 ≤ l`, and `2 ≤ a` divisible by
  `h - 1`, sets `A, B₁, ..., B_h ⊆ (Fin (h + a^(h-1)/(h-1)) → ZMod (l * a))` satisfying
  `|A| = a^h + a^(h-1)/(h-1)`, `|A + B_i| ≤ (1 + 1/(h - 1)) * l * a^h`, and
  `|A + B₁ + ... + B_h| ≥ (l^h / (h - 1)) * a^(2h - 1)`.
* Direct-product extension (`main.tex:357–367`) and the `h = 1` progression construction in `ℤ`,
  yielding Example 1.2 (`main.tex:109–115`): infinitely many positive rational `h`-tuples
  `(α₁, ..., α_h) ∈ (ℚ⁺)^h` for which there exist arbitrarily large `m` and sets
  `A, B₁, ..., B_h` in a commutative group attaining the sharp constant
  `((1 - 1/h)^(h - 1) / h) * α₁ ... α_h * m^(2 - 1/h)` up to `1 + o_{m → ∞}(1)`.

## Main declarations

* `Papers.«arxiv-1309.2191».example_equal_alpha_construction`: explicit equal-`α` family in
  `ZMod (l * a) ^ (h + a ^ (h - 1) / (h - 1))` (`main.tex:370–413`).
* `Papers.«arxiv-1309.2191».exists_infinite_extremal_sumsets`: Example 1.2 (`main.tex:109–115`).

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 1 (Example 1.2,
  `main.tex:109–115`) and Section 4 (`main.tex:351–414`).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise Topology

namespace Papers.arxiv_1309_2191

/-! ### Auxiliary `Finset` sumset and Cartesian product lemmas -/

private lemma piSingle_image_eq_piFinset {κ M : Type*} [Fintype κ] [DecidableEq κ]
    [Zero M] [DecidableEq M] (j₀ : κ) (S : Finset M) :
    S.image (Pi.single j₀) = Fintype.piFinset (fun j : κ ↦ if j = j₀ then S else {0}) := by
  ext f
  rw [Finset.mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩ j
    by_cases hj : j = j₀
    · subst hj; simpa using hz
    · simp [hj]
  · intro hf
    refine ⟨f j₀, by simpa using hf j₀, ?_⟩
    ext j
    by_cases hj : j = j₀
    · subst hj; simp
    · have hfj := hf j
      simp only [hj, ↓reduceIte, Finset.mem_singleton] at hfj
      simp [hj, hfj]

private lemma finset_sum_piSingle_cast {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {h k : ℕ} (hk : h ≤ k) (S : Fin h → Finset M) (s : Finset (Fin h)) :
    (∑ i ∈ s, (S i).image (Pi.single (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin k))) =
      Fintype.piFinset (fun j : Fin k ↦
        if hj : j.1 < h then if ⟨j.1, hj⟩ ∈ s then S ⟨j.1, hj⟩ else {0} else {0}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hconst : (fun j : Fin k ↦
        if hj : j.1 < h then if ⟨j.1, hj⟩ ∈ (∅ : Finset (Fin h)) then S ⟨j.1, hj⟩ else {0}
        else {0}) = fun _ ↦ ({0} : Finset M) := by
      funext j
      by_cases hj : j.1 < h
      · simp [hj]
      · simp [hj]
    rw [hconst, Fintype.piFinset_singleton]
    rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, piSingle_image_eq_piFinset, ← Fintype.piFinset_add]
    congr 1
    funext j
    by_cases hji : j = ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    · subst hji
      have hj : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin k).1 < h := i.2
      simp only [↓reduceIte, hj, Finset.mem_insert, true_or, hi]
      exact add_zero (S i)
    · by_cases hj : j.1 < h
      · have hij : (⟨j.1, hj⟩ : Fin h) ≠ i := fun heq ↦
          hji (Fin.ext (by simpa using congrArg Fin.val heq))
        simp only [hji, ↓reduceIte, hj, Finset.mem_insert, hij, false_or]
        exact zero_add _
      · simp only [hji, ↓reduceIte, hj]
        exact zero_add ({0} : Finset M)

private lemma finset_sum_piSingle_univ {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {h : ℕ} (S : Fin h → Finset M) :
    (∑ i : Fin h, (S i).image (Pi.single i)) = Fintype.piFinset S := by
  rw [finset_sum_piSingle_cast (le_refl h) S Finset.univ]
  congr 1
  funext j
  simp [j.isLt]

private lemma finset_sum_product {ι α β : Type*} [AddCommMonoid α] [DecidableEq α]
    [AddCommMonoid β] [DecidableEq β] (s : Finset ι) (f : ι → Finset α) (g : ι → Finset β) :
    ∑ i ∈ s, (f i ×ˢ g i) = (∑ i ∈ s, f i) ×ˢ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih,
      Finset.product_add_product_comm]

/-- Direct-product extension (`main.tex:357–367`): taking products with coordinate intervals
`T_i = {1, ..., n_i} · e_i ⊆ Fin h → ℤ` scales `|A + B_i|` by `n_i` and `|A + ∑ B_i|` by
`∏ i, n_i` while preserving `|A|`. -/
private lemma product_sumset_extension {M : Type} [AddCommGroup M] [DecidableEq M]
    {h : ℕ} (A : Finset M) (B : Fin h → Finset M) (n : Fin h → ℕ) :
    let A' : Finset (M × (Fin h → ℤ)) := A ×ˢ {(0 : Fin h → ℤ)}
    let T : Fin h → Finset (Fin h → ℤ) :=
      fun i ↦ (Finset.Icc (1 : ℤ) (n i : ℤ)).image (Pi.single i)
    let B' : Fin h → Finset (M × (Fin h → ℤ)) := fun i ↦ B i ×ˢ T i
    A'.card = A.card ∧
    (∀ i : Fin h, (A' + B' i).card = (A + B i).card * n i) ∧
    (A' + Finset.univ.sum B').card = (A + Finset.univ.sum B).card * ∏ i : Fin h, n i := by
  classical
  intro A' T B'
  have hA'_card : A'.card = A.card := by
    simp [A']
  have hT_card : ∀ i : Fin h, (T i).card = n i := by
    intro i
    rw [Finset.card_image_of_injective _ (Pi.single_injective i), Int.card_Icc]
    omega
  have hB'_card : ∀ i : Fin h, (A' + B' i).card = (A + B i).card * n i := by
    intro i
    have hsum : A' + B' i = (A + B i) ×ˢ T i := by
      dsimp only [A', B']
      rw [Finset.product_add_product_comm]
      have h0 : ({(0 : Fin h → ℤ)} : Finset (Fin h → ℤ)) + T i = T i := zero_add (T i)
      rw [h0]
    rw [hsum, Finset.card_product, hT_card i]
  have hsum_T : (Finset.univ.sum T).card = ∏ i : Fin h, n i := by
    have hT_eq : Finset.univ.sum T = Fintype.piFinset (fun i : Fin h ↦ Finset.Icc (1 : ℤ) (n i)) :=
      finset_sum_piSingle_univ (fun i ↦ Finset.Icc (1 : ℤ) (n i : ℤ))
    rw [hT_eq, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Icc]
    omega
  have hsum_card :
      (A' + Finset.univ.sum B').card = (A + Finset.univ.sum B).card * ∏ i : Fin h, n i := by
    have hsumB' : Finset.univ.sum B' = (Finset.univ.sum B) ×ˢ (Finset.univ.sum T) :=
      finset_sum_product Finset.univ B T
    have hsum_all : A' + Finset.univ.sum B' =
        (A + Finset.univ.sum B) ×ˢ (Finset.univ.sum T) := by
      dsimp only [A']
      rw [hsumB', Finset.product_add_product_comm]
      have h0 : ({(0 : Fin h → ℤ)} : Finset (Fin h → ℤ)) + Finset.univ.sum T =
          Finset.univ.sum T := zero_add _
      rw [h0]
    rw [hsum_all, Finset.card_product, hsum_T]
  exact ⟨hA'_card, hB'_card, hsum_card⟩

/-! ### Equal-`α` construction (`main.tex:370–413`) -/

/-- Equal-`α` extremal sumset construction (`main.tex:370–413`): for `2 ≤ h`, `1 ≤ l`, and `2 ≤ a`
divisible by `h - 1`, setting `b = l * a` and `q = a ^ (h - 1) / (h - 1)` in
`Fin (h + q) → ZMod b`, there exist finite sets `A` and `B₁, ..., B_h` with:
* `|A| = a ^ h + a ^ (h - 1) / (h - 1)`,
* `|A + B_i| ≤ (1 + 1 / (h - 1)) * l * a ^ h` for every `i : Fin h`, and
* `|A + B₁ + ... + B_h| ≥ (l ^ h / (h - 1)) * a ^ (2 * h - 1)`. -/
theorem example_equal_alpha_construction {h : ℕ} (hh : 2 ≤ h) {l : ℕ} (hl : 1 ≤ l)
    {a : ℕ} (ha : 2 ≤ a) (hdvd : h - 1 ∣ a) :
    ∃ (A : Finset (Fin (h + a ^ (h - 1) / (h - 1)) → ZMod (l * a)))
      (B : Fin h → Finset (Fin (h + a ^ (h - 1) / (h - 1)) → ZMod (l * a))),
      A.card = a ^ h + a ^ (h - 1) / (h - 1) ∧
      (∀ i : Fin h,
        ((A + B i).card : ℝ) ≤ (1 + 1 / ((h : ℝ) - 1)) * (l : ℝ) * (a : ℝ) ^ h) ∧
      ((l : ℝ) ^ h / ((h : ℝ) - 1)) * (a : ℝ) ^ (2 * h - 1) ≤
        ((A + Finset.univ.sum B).card : ℝ) := by
  classical
  let b : ℕ := l * a
  let q : ℕ := a ^ (h - 1) / (h - 1)
  let k : ℕ := h + q
  have hb2 : 2 ≤ b := by
    calc 2 ≤ 1 * 2 := by norm_num
      _ ≤ l * a := Nat.mul_le_mul hl ha
  have hb_ne : NeZero b := ⟨by omega⟩
  have h1_ne_0 : (1 : ZMod b) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega : 1 < b), ZMod.val_zero] at hval
    omega
  have hdvd_pow : h - 1 ∣ a ^ (h - 1) := dvd_pow hdvd (by omega)
  have hq_mul : (h - 1) * q = a ^ (h - 1) := Nat.mul_div_cancel' hdvd_pow
  let L : Finset (ZMod b) := (Finset.range a).image (fun j : ℕ ↦ ((l * j : ℕ) : ZMod b))
  have hL_card : L.card = a := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hlj₁ : l * j₁ < b := Nat.mul_lt_mul_of_pos_left hj₁ hl
    have hlj₂ : l * j₂ < b := Nat.mul_lt_mul_of_pos_left hj₂ hl
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlj₁, ZMod.val_natCast_of_lt hlj₂] at hval
    exact Nat.eq_of_mul_eq_mul_left hl hval
  let S₁ : Fin k → Finset (ZMod b) := fun j ↦ if j.1 < h then L else {0}
  let A₁ : Finset (Fin k → ZMod b) := Fintype.piFinset S₁
  have hA₁_card : A₁.card = a ^ h := by
    rw [Fintype.card_piFinset, Fin.prod_univ_add]
    have hp1 : ∏ i : Fin h, (S₁ (Fin.castAdd q i)).card = a ^ h := by
      have hcongr : ∏ i : Fin h, (S₁ (Fin.castAdd q i)).card = ∏ _ : Fin h, a := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : (Fin.castAdd q i).1 < h := i.2
        simp [S₁, hL_card]
      rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp2 : ∏ j : Fin q, (S₁ (Fin.natAdd h j)).card = 1 := by
      have hcongr : ∏ j : Fin q, (S₁ (Fin.natAdd h j)).card = ∏ _ : Fin q, 1 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : ¬ (Fin.natAdd h j).1 < h := by simp
        simp [S₁]
      rw [hcongr, Finset.prod_const_one]
    rw [hp1, hp2, mul_one]
  let A₂ : Finset (Fin k → ZMod b) :=
    (Finset.univ : Finset (Fin q)).image
      (fun j : Fin q ↦ Pi.single (M := fun _ ↦ ZMod b) (Fin.natAdd h j) (1 : ZMod b))
  have hA₂_inj : Function.Injective
      (fun j : Fin q ↦ Pi.single (M := fun _ ↦ ZMod b) (Fin.natAdd h j) (1 : ZMod b)) := by
    intro j₁ j₂ heq
    by_contra hne
    have hne' : Fin.natAdd h j₁ ≠ Fin.natAdd h j₂ := by
      intro heq'
      apply hne
      ext
      have := congrArg Fin.val heq'
      simpa using this
    have hval := congrArg (fun f : Fin k → ZMod b ↦ f (Fin.natAdd h j₁)) heq
    dsimp only at hval
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne'] at hval
    exact h1_ne_0 hval
  have hA₂_card : A₂.card = q := by
    rw [Finset.card_image_of_injective _ hA₂_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx₂
    have hxj := (Fintype.mem_piFinset.mp hx₁) (Fin.natAdd h j)
    have hj : ¬ (Fin.natAdd h j).1 < h := by simp
    simp only [S₁, hj, ↓reduceIte, Finset.mem_singleton, Pi.single_eq_same] at hxj
    exact h1_ne_0 hxj
  let A : Finset (Fin k → ZMod b) := A₁ ∪ A₂
  have hA_card : A.card = a ^ h + q := by
    rw [Finset.card_union_of_disjoint hdisj, hA₁_card, hA₂_card]
  let B : Fin h → Finset (Fin k → ZMod b) :=
    fun i ↦ (Finset.univ : Finset (ZMod b)).image (fun z ↦ Pi.single (Fin.castAdd q i) z)
  have hB_card : ∀ i : Fin h, (B i).card = b := by
    intro i
    rw [Finset.card_image_of_injective _ (Pi.single_injective _), Finset.card_univ, ZMod.card]
  have h_upper : ∀ i : Fin h,
      ((A + B i).card : ℝ) ≤ (1 + 1 / ((h : ℝ) - 1)) * (l : ℝ) * (a : ℝ) ^ h := by
    intro i
    have hA₁B_le : (A₁ + B i).card ≤ b * a ^ (h - 1) := by
      have hBi_eq : B i = Fintype.piFinset
          (fun j : Fin k ↦ if j = Fin.castAdd q i then (Finset.univ : Finset (ZMod b)) else {0}) :=
        piSingle_image_eq_piFinset (Fin.castAdd q i) Finset.univ
      have hsum_eq : A₁ + B i = Fintype.piFinset
          (fun j : Fin k ↦ S₁ j + if j = Fin.castAdd q i then Finset.univ else {0}) := by
        dsimp only [A₁]
        rw [hBi_eq, ← Fintype.piFinset_add]
      rw [hsum_eq, Fintype.card_piFinset, Fin.prod_univ_add]
      have hp1 : ∏ m : Fin h,
          (S₁ (Fin.castAdd q m) +
            if Fin.castAdd q m = Fin.castAdd q i then Finset.univ else {0}).card ≤
          ∏ m : Fin h, (if m = i then b else a) := by
        refine Finset.prod_le_prod fun m _ ↦ ?_
        by_cases hm : m = i
        · subst hm
          simp only [↓reduceIte]
          calc (S₁ (Fin.castAdd q m) + Finset.univ).card ≤ (Finset.univ : Finset (ZMod b)).card :=
                Finset.card_le_univ _
            _ = b := ZMod.card b
        · have hcm : Fin.castAdd q m ≠ Fin.castAdd q i := fun heq ↦
            hm (Fin.ext (by simpa using congrArg Fin.val heq))
          have hm_lt : (Fin.castAdd q m).1 < h := m.2
          simp only [hcm, ↓reduceIte, hm, S₁, hm_lt]
          have hadd0 : L + ({(0 : ZMod b)} : Finset (ZMod b)) = L := add_zero L
          rw [hadd0, hL_card]
      have hp2 : ∏ j : Fin q,
          (S₁ (Fin.natAdd h j) +
            if Fin.natAdd h j = Fin.castAdd q i then Finset.univ else {0}).card =
          1 := by
        have hcongr : ∀ j : Fin q,
            (S₁ (Fin.natAdd h j) +
              if Fin.natAdd h j = Fin.castAdd q i then Finset.univ else {0}).card =
            1 := by
          intro j
          have hj_ne : Fin.natAdd h j ≠ Fin.castAdd q i := by
            intro heq
            have hval := congrArg Fin.val heq
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          simp [S₁, hj_ne]
        simp [hcongr]
      have hprod_if : ∏ m : Fin h, (if m = i then b else a) = b * a ^ (h - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun m : Fin h ↦ if m = i then b else a)
          (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        have hcongr : ∏ m ∈ Finset.univ.erase i, (if m = i then b else a) =
            ∏ _ ∈ Finset.univ.erase i, a := by
          refine Finset.prod_congr rfl fun m hm ↦ ?_
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          simp [hmi]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      rw [hp2, mul_one]
      exact hp1.trans_eq hprod_if
    have hA₂B_le : (A₂ + B i).card ≤ q * b := by
      calc (A₂ + B i).card ≤ A₂.card * (B i).card := Finset.card_add_le
        _ = q * b := by rw [hA₂_card, hB_card i]
    have hAB_nat : (A + B i).card ≤ b * a ^ (h - 1) + q * b := by
      calc (A + B i).card = ((A₁ + B i) ∪ (A₂ + B i)).card := by rw [Finset.union_add]
        _ ≤ (A₁ + B i).card + (A₂ + B i).card := Finset.card_union_le _ _
        _ ≤ b * a ^ (h - 1) + q * b := add_le_add hA₁B_le hA₂B_le
    have hAB_real : ((A + B i).card : ℝ) ≤ (b : ℝ) * (a : ℝ) ^ (h - 1) + (q : ℝ) * (b : ℝ) := by
      exact_mod_cast hAB_nat
    have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have hq_real : (q : ℝ) = (a : ℝ) ^ (h - 1) / ((h : ℝ) - 1) := by
      have hmul : ((h : ℝ) - 1) * (q : ℝ) = (a : ℝ) ^ (h - 1) := by
        have hq_nat : ((h - 1 : ℕ) : ℝ) * (q : ℝ) = (a : ℝ) ^ (h - 1) := by exact_mod_cast hq_mul
        have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rwa [hcast] at hq_nat
      exact (eq_div_iff hh1_pos.ne').mpr (by linarith)
    have hb_real : (b : ℝ) = (l : ℝ) * (a : ℝ) := by push_cast [b]; rfl
    have ha_pow : (a : ℝ) * (a : ℝ) ^ (h - 1) = (a : ℝ) ^ h := by
      nth_rw 2 [show h = (h - 1) + 1 by omega]
      rw [pow_succ']
    calc ((A + B i).card : ℝ)
        ≤ (b : ℝ) * (a : ℝ) ^ (h - 1) + (q : ℝ) * (b : ℝ) := hAB_real
      _ = (l : ℝ) * ((a : ℝ) * (a : ℝ) ^ (h - 1)) +
            (1 / ((h : ℝ) - 1)) * (l : ℝ) * ((a : ℝ) * (a : ℝ) ^ (h - 1)) := by
          rw [hb_real, hq_real]; ring
      _ = (l : ℝ) * (a : ℝ) ^ h + (1 / ((h : ℝ) - 1)) * (l : ℝ) * (a : ℝ) ^ h := by
          rw [ha_pow]
      _ = (1 + 1 / ((h : ℝ) - 1)) * (l : ℝ) * (a : ℝ) ^ h := by ring
  let Bsum : Finset (Fin k → ZMod b) :=
    Fintype.piFinset (fun j : Fin k ↦ if j.1 < h then (Finset.univ : Finset (ZMod b)) else {0})
  have hB_sum_eq : Finset.univ.sum B = Bsum := by
    have hB_cast : B = fun i : Fin h ↦
        (Finset.univ : Finset (ZMod b)).image
          (Pi.single (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right h q)⟩ : Fin k)) := rfl
    rw [hB_cast, finset_sum_piSingle_cast (Nat.le_add_right h q) (fun _ ↦ Finset.univ) Finset.univ]
    congr 1
    funext j
    simp
  have hBsum_card : Bsum.card = b ^ h := by
    rw [Fintype.card_piFinset, Fin.prod_univ_add]
    have hp1 : ∏ i : Fin h,
        (if (Fin.castAdd q i).1 < h then (Finset.univ : Finset (ZMod b)) else {0}).card =
        b ^ h := by
      have hcongr : ∏ i : Fin h,
          (if (Fin.castAdd q i).1 < h then (Finset.univ : Finset (ZMod b)) else {0}).card =
          ∏ _ : Fin h, b := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [ZMod.card]
      rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp2 : ∏ j : Fin q,
        (if (Fin.natAdd h j).1 < h then (Finset.univ : Finset (ZMod b)) else {0}).card = 1 := by
      have hcongr : ∏ j : Fin q,
          (if (Fin.natAdd h j).1 < h then (Finset.univ : Finset (ZMod b)) else {0}).card =
          ∏ _ : Fin q, 1 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp
      rw [hcongr, Finset.prod_const_one]
    rw [hp1, hp2, mul_one]
  have hA₂Bsum_card : (A₂ + Bsum).card = q * b ^ h := by
    rw [← hA₂_card, ← hBsum_card, Finset.card_add_iff]
    rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hsum
    rw [Set.mem_prod, Finset.mem_coe, Finset.mem_coe] at hp₁ hp₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hp₁.1
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hp₂.1
    have hv₁_0 : v₁ (Fin.natAdd h j₁) = 0 := by
      have hmem := (Fintype.mem_piFinset.mp hp₁.2) (Fin.natAdd h j₁)
      have hj : ¬ (Fin.natAdd h j₁).1 < h := by simp
      simpa [hj] using hmem
    have hv₂_0 : v₂ (Fin.natAdd h j₁) = 0 := by
      have hmem := (Fintype.mem_piFinset.mp hp₂.2) (Fin.natAdd h j₁)
      have hj : ¬ (Fin.natAdd h j₁).1 < h := by simp
      simpa [hj] using hmem
    have hcoord := congrArg (fun f : Fin k → ZMod b ↦ f (Fin.natAdd h j₁)) hsum
    simp only [Pi.add_apply, Pi.single_eq_same, hv₁_0, hv₂_0, add_zero] at hcoord
    have hj_eq : Fin.natAdd h j₂ = Fin.natAdd h j₁ := by
      by_contra hne
      rw [Pi.single_eq_of_ne (Ne.symm hne)] at hcoord
      exact h1_ne_0 hcoord
    have hj₁₂ : j₁ = j₂ := by
      ext
      have := congrArg Fin.val hj_eq
      simpa using this.symm
    subst hj₁₂
    have hv_eq : v₁ = v₂ := add_left_cancel hsum
    exact Prod.ext rfl hv_eq
  have h_lower : ((l : ℝ) ^ h / ((h : ℝ) - 1)) * (a : ℝ) ^ (2 * h - 1) ≤
      ((A + Finset.univ.sum B).card : ℝ) := by
    have hnat_le : q * b ^ h ≤ (A + Finset.univ.sum B).card := by
      rw [hB_sum_eq, ← hA₂Bsum_card]
      exact Finset.card_le_card (Finset.add_subset_add_right Finset.subset_union_right)
    have hreal_le : (q : ℝ) * (b : ℝ) ^ h ≤ ((A + Finset.univ.sum B).card : ℝ) := by
      exact_mod_cast hnat_le
    have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have hq_real : (q : ℝ) = (a : ℝ) ^ (h - 1) / ((h : ℝ) - 1) := by
      have hmul : ((h : ℝ) - 1) * (q : ℝ) = (a : ℝ) ^ (h - 1) := by
        have hq_nat : ((h - 1 : ℕ) : ℝ) * (q : ℝ) = (a : ℝ) ^ (h - 1) := by exact_mod_cast hq_mul
        have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rwa [hcast] at hq_nat
      exact (eq_div_iff hh1_pos.ne').mpr (by linarith)
    have hb_real : (b : ℝ) = (l : ℝ) * (a : ℝ) := by push_cast [b]; rfl
    have ha_pow : (a : ℝ) ^ (h - 1) * (a : ℝ) ^ h = (a : ℝ) ^ (2 * h - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc ((l : ℝ) ^ h / ((h : ℝ) - 1)) * (a : ℝ) ^ (2 * h - 1)
        = ((a : ℝ) ^ (h - 1) / ((h : ℝ) - 1)) * ((l : ℝ) * (a : ℝ)) ^ h := by
          rw [mul_pow, ← ha_pow]; ring
      _ = (q : ℝ) * (b : ℝ) ^ h := by rw [hq_real, hb_real]
      _ ≤ ((A + Finset.univ.sum B).card : ℝ) := hreal_le
  exact ⟨A, B, hA_card, h_upper, h_lower⟩

/-! ### Example 1.2 (`main.tex:109–115, 351–414`) -/

private lemma exists_extremal_sumsets_one :
    ∃ S : Set (Fin 1 → ℚ), S.Infinite ∧ (∀ α ∈ S, ∀ i : Fin 1, 0 < α i) ∧
      ∀ α ∈ S, ∃ (m : ℕ → ℕ) (δ₁ δ₂ : ℕ → ℝ),
        StrictMono m ∧
        Filter.Tendsto m Filter.atTop Filter.atTop ∧
        Filter.Tendsto δ₁ Filter.atTop (𝓝 0) ∧
        Filter.Tendsto δ₂ Filter.atTop (𝓝 0) ∧
        ∀ t : ℕ, ∃ (M : Type) (_ : AddCommGroup M) (_ : DecidableEq M)
          (A : Finset M) (B : Fin 1 → Finset M),
          A.card = m t ∧
          (∀ i : Fin 1, ((A + B i).card : ℝ) ≤ (1 + δ₁ t) * (α i : ℝ) * (m t : ℝ)) ∧
          (1 + δ₂ t) * (((1 - 1 / (1 : ℝ)) ^ (1 - 1) / (1 : ℝ)) *
            (∏ i : Fin 1, (α i : ℝ)) * (m t : ℝ) ^ (2 - (1 : ℝ) / (1 : ℝ))) ≤
            ((A + Finset.univ.sum B).card : ℝ) := by
  let f : ℕ → Fin 1 → ℚ := fun r _ ↦ (r + 1 : ℚ)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have h0 := congrFun heq 0
    dsimp [f] at h0
    have h0' : r₁ + 1 = r₂ + 1 := by exact_mod_cast h0
    omega
  refine ⟨Set.range f, Set.infinite_range_of_injective hf_inj, ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩ _
    dsimp [f]
    positivity
  · rintro _ ⟨r, rfl⟩
    let m : ℕ → ℕ := fun t ↦ t + 1
    have hm_mono : StrictMono m := fun t₁ t₂ ht ↦ Nat.add_lt_add_right ht 1
    refine ⟨m, fun _ ↦ 0, fun _ ↦ 0, hm_mono, hm_mono.tendsto_atTop,
      tendsto_const_nhds, tendsto_const_nhds, fun t ↦ ?_⟩
    let A : Finset ℤ := Finset.Ico (0 : ℤ) (m t : ℤ)
    let B₀ : Finset ℤ := (Finset.range (r + 1)).image (fun j : ℕ ↦ (j : ℤ) * (m t : ℤ))
    let B : Fin 1 → Finset ℤ := fun _ ↦ B₀
    have hA_card : A.card = m t := by
      rw [Int.card_Ico]
      omega
    have hB₀_card : B₀.card = r + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro j₁ _ j₂ _ heq
      have hm_ne : (m t : ℤ) ≠ 0 := by dsimp [m]; omega
      exact_mod_cast mul_right_cancel₀ hm_ne heq
    have hAB₀_card : (A + B₀).card = m t * (r + 1) := by
      rw [← hA_card, ← hB₀_card, Finset.card_add_iff]
      rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hsum
      rw [Set.mem_prod, Finset.mem_coe, Finset.mem_coe, Finset.mem_Ico] at hp₁ hp₂
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hp₁.2
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hp₂.2
      have hm_pos : (0 : ℤ) < (m t : ℤ) := by dsimp [m]; omega
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (j₁ : ℤ) + 1 ≤ (j₂ : ℤ) := by exact_mod_cast hlt
          nlinarith
        · have hle : (j₂ : ℤ) + 1 ≤ (j₁ : ℤ) := by exact_mod_cast hgt
          nlinarith
      subst hj_eq
      have hx_eq : x₁ = x₂ := add_right_cancel hsum
      exact Prod.ext hx_eq rfl
    refine ⟨ℤ, inferInstance, inferInstance, A, B, hA_card, ?_, ?_⟩
    · intro i
      have hi : B i = B₀ := rfl
      rw [hi, hAB₀_card]
      simp [f]
      ring_nf
      exact le_rfl
    · have hsum_B : Finset.univ.sum B = B₀ := by
        simp [B]
      rw [hsum_B, hAB₀_card]
      have hpow0 : (1 - 1 / (1 : ℝ)) ^ (1 - 1) / (1 : ℝ) = 1 := by norm_num
      have hrpow : ((m t : ℝ) ^ (2 - (1 : ℝ) / (1 : ℝ))) = (m t : ℝ) := by norm_num
      rw [hpow0, hrpow]
      simp only [f, add_zero, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
      push_cast
      ring_nf
      exact le_rfl

/-- **Example 1.2** (`main.tex:109–115, 351–414`): for every positive integer `h` (`1 ≤ h`),
there exist infinitely many positive rational `h`-tuples `(α₁, ..., α_h) ∈ (ℚ⁺)^h` such that for
each `α`, there exist a strictly increasing sequence `m : ℕ → ℕ` (diverging to `∞`), sequences
`δ₁, δ₂ : ℕ → ℝ` converging to `0`, and for each `t : ℕ` a commutative group `M` and finite sets
`A, B₁, ..., B_h ⊆ M` with `|A| = m t`, `|A + B_i| ≤ (1 + δ₁ t) α_i m t`, and
`|A + B₁ + ... + B_h| ≥ (1 + δ₂ t) ((1 - 1 / h)^(h - 1) / h) (∏ i, α_i) (m t)^(2 - 1 / h)`. -/
theorem exists_infinite_extremal_sumsets {h : ℕ} (hh : 1 ≤ h) :
    ∃ S : Set (Fin h → ℚ), S.Infinite ∧ (∀ α ∈ S, ∀ i : Fin h, 0 < α i) ∧
      ∀ α ∈ S, ∃ (m : ℕ → ℕ) (δ₁ δ₂ : ℕ → ℝ),
        StrictMono m ∧
        Filter.Tendsto m Filter.atTop Filter.atTop ∧
        Filter.Tendsto δ₁ Filter.atTop (𝓝 0) ∧
        Filter.Tendsto δ₂ Filter.atTop (𝓝 0) ∧
        ∀ t : ℕ, ∃ (M : Type) (_ : AddCommGroup M) (_ : DecidableEq M)
          (A : Finset M) (B : Fin h → Finset M),
          A.card = m t ∧
          (∀ i : Fin h, ((A + B i).card : ℝ) ≤ (1 + δ₁ t) * (α i : ℝ) * (m t : ℝ)) ∧
          (1 + δ₂ t) * (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) *
            (∏ i : Fin h, (α i : ℝ)) * (m t : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) ≤
            ((A + Finset.univ.sum B).card : ℝ) := by
  rcases eq_or_lt_of_le hh with rfl | hh2
  · simpa using exists_extremal_sumsets_one
  · have hh2' : 2 ≤ h := hh2
    let c : ℚ := (h : ℚ) / ((h - 1 : ℕ) : ℚ)
    have hc_pos : 0 < c := by
      have hh_pos_q : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (by omega)
      have hh1_pos_q : (0 : ℚ) < ((h - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      exact div_pos hh_pos_q hh1_pos_q
    let n : ℕ → Fin h → ℕ := fun r i ↦ if i = ⟨0, hh⟩ then r + 1 else 1
    let f : ℕ → Fin h → ℚ := fun r i ↦ c * (n r i : ℚ)
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ heq
      have h0 := congrFun heq ⟨0, hh⟩
      dsimp only [f, n] at h0
      simp only [↓reduceIte] at h0
      have h_mul := mul_left_cancel₀ hc_pos.ne' h0
      have h_nat : r₁ + 1 = r₂ + 1 := by exact_mod_cast h_mul
      omega
    refine ⟨Set.range f, Set.infinite_range_of_injective hf_inj, ?_, ?_⟩
    · rintro _ ⟨r, rfl⟩ i
      dsimp only [f, n]
      have hni : 1 ≤ if i = ⟨0, hh⟩ then r + 1 else 1 := by split_ifs <;> omega
      have hni_pos : (0 : ℚ) < ((if i = ⟨0, hh⟩ then r + 1 else 1 : ℕ) : ℚ) :=
        Nat.cast_pos.mpr hni
      exact mul_pos hc_pos hni_pos
    · rintro _ ⟨r, rfl⟩
      let a : ℕ → ℕ := fun t ↦ (h - 1) * (t + 2)
      let m : ℕ → ℕ := fun t ↦ (a t) ^ h + (a t) ^ (h - 1) / (h - 1)
      have ha_mono : StrictMono a := by
        intro t₁ t₂ ht
        exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right ht 2) (by omega)
      have hm_mono : StrictMono m := by
        intro t₁ t₂ ht
        have hpow_lt : (a t₁) ^ h < (a t₂) ^ h := Nat.pow_lt_pow_left (ha_mono ht) (by omega)
        have hdiv_le : (a t₁) ^ (h - 1) / (h - 1) ≤ (a t₂) ^ (h - 1) / (h - 1) :=
          Nat.div_le_div_right (Nat.pow_le_pow_left (ha_mono ht).le _)
        exact Nat.add_lt_add_of_lt_of_le hpow_lt hdiv_le
      let δ₁ : ℕ → ℝ := fun _ ↦ 0
      let δ₂ : ℕ → ℝ :=
        fun t ↦ (1 + 1 / (((h : ℝ) - 1) * (a t : ℝ))) ^ (-(2 - (1 : ℝ) / (h : ℝ))) - 1
      have hδ₂_tendsto : Filter.Tendsto δ₂ Filter.atTop (𝓝 0) := by
        have ha_tend : Filter.Tendsto (fun t : ℕ ↦ (a t : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp ha_mono.tendsto_atTop
        have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2'
          linarith
        have hmul_tend : Filter.Tendsto (fun t : ℕ ↦ ((h : ℝ) - 1) * (a t : ℝ))
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hh1_pos ha_tend
        have hdiv_tend : Filter.Tendsto (fun t : ℕ ↦ 1 / (((h : ℝ) - 1) * (a t : ℝ)))
            Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hmul_tend
        have hbase_tend : Filter.Tendsto (fun t : ℕ ↦ 1 + 1 / (((h : ℝ) - 1) * (a t : ℝ)))
            Filter.atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hdiv_tend
        have hrpow_tend : Filter.Tendsto
            (fun t : ℕ ↦ (1 + 1 / (((h : ℝ) - 1) * (a t : ℝ))) ^ (-(2 - (1 : ℝ) / (h : ℝ))))
            Filter.atTop (𝓝 ((1 : ℝ) ^ (-(2 - (1 : ℝ) / (h : ℝ))))) :=
          hbase_tend.rpow_const (.inl one_ne_zero)
        rw [Real.one_rpow] at hrpow_tend
        simpa [δ₂] using hrpow_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))
      refine ⟨m, δ₁, δ₂, hm_mono, hm_mono.tendsto_atTop, tendsto_const_nhds, hδ₂_tendsto, ?_⟩
      intro t
      have ha2 : 2 ≤ a t := by
        dsimp only [a]
        calc 2 = 1 * 2 := by norm_num
          _ ≤ (h - 1) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
      obtain ⟨A₀, B₀, hA₀_card, hB₀_upper, hB₀_lower⟩ :=
        example_equal_alpha_construction hh2' (le_refl 1) ha2 (dvd_mul_right (h - 1) (t + 2))
      have hprod := product_sumset_extension A₀ B₀ (n r)
      dsimp only at hprod
      let A' := A₀ ×ˢ {(0 : Fin h → ℤ)}
      let B' := fun i : Fin h ↦
        B₀ i ×ˢ (Finset.Icc (1 : ℤ) (n r i : ℤ)).image (Pi.single (M := fun _ ↦ ℤ) i)
      refine ⟨(Fin (h + (a t) ^ (h - 1) / (h - 1)) → ZMod (1 * a t)) × (Fin h → ℤ),
        inferInstance, inferInstance, A', B', ?_, ?_, ?_⟩
      · exact hprod.1.trans hA₀_card
      · intro i
        have h_card : (A' + B' i).card = (A₀ + B₀ i).card * n r i := hprod.2.1 i
        have h_le_a : (a t : ℝ) ^ h ≤ (m t : ℝ) := by
          have : (a t) ^ h ≤ m t := Nat.le_add_right _ _
          exact_mod_cast this
        have h_ni_nonneg : (0 : ℝ) ≤ (n r i : ℝ) := Nat.cast_nonneg _
        have hc_cast : (c : ℝ) = 1 + 1 / ((h : ℝ) - 1) := by
          dsimp only [c]
          have hsub : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          push_cast
          rw [hsub]
          have hh1_ne : (h : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2'
            linarith
          field_simp [hh1_ne]
          ring
        have h_f_cast : (f r i : ℝ) = (1 + 1 / ((h : ℝ) - 1)) * (n r i : ℝ) := by
          dsimp only [f]
          push_cast
          rw [hc_cast]
        have h0_up := hB₀_upper i
        simp only [Nat.cast_one] at h0_up
        have h1_mul : ((A' + B' i).card : ℝ) = ((A₀ + B₀ i).card : ℝ) * (n r i : ℝ) := by
          exact_mod_cast h_card
        calc ((A' + B' i).card : ℝ)
            = ((A₀ + B₀ i).card : ℝ) * (n r i : ℝ) := h1_mul
          _ ≤ ((1 + 1 / ((h : ℝ) - 1)) * 1 * (a t : ℝ) ^ h) * (n r i : ℝ) :=
              mul_le_mul_of_nonneg_right h0_up h_ni_nonneg
          _ = ((1 + 1 / ((h : ℝ) - 1)) * (n r i : ℝ)) * (a t : ℝ) ^ h := by ring
          _ ≤ ((1 + 1 / ((h : ℝ) - 1)) * (n r i : ℝ)) * (m t : ℝ) := by
              have hcoef_nonneg : 0 ≤ (1 + 1 / ((h : ℝ) - 1)) * (n r i : ℝ) := by
                have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
                  have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2'
                  linarith
                positivity
              exact mul_le_mul_of_nonneg_left h_le_a hcoef_nonneg
          _ = (1 + δ₁ t) * (f r i : ℝ) * (m t : ℝ) := by
              rw [h_f_cast]; simp [δ₁]
      · have h_card_sum : (A' + Finset.univ.sum B').card =
            (A₀ + Finset.univ.sum B₀).card * ∏ i : Fin h, n r i := hprod.2.2
        have h_prod_nonneg : 0 ≤ ∏ i : Fin h, (n r i : ℝ) :=
          Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
        have hh1_pos : (0 : ℝ) < (h : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2'
          linarith
        have ha_pos : (0 : ℝ) < (a t : ℝ) := by exact_mod_cast (by omega : 0 < a t)
        have h_c_prod : ((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) * (∏ i : Fin h, (f r i : ℝ)) =
            (1 / ((h : ℝ) - 1)) * ∏ i : Fin h, (n r i : ℝ) := by
          have hc_cast : (c : ℝ) = (h : ℝ) / ((h : ℝ) - 1) := by
            dsimp only [c]
            have hsub : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            push_cast
            rw [hsub]
          have hf_prod : ∏ i : Fin h, (f r i : ℝ) =
              ((h : ℝ) / ((h : ℝ) - 1)) ^ h * ∏ i : Fin h, (n r i : ℝ) := by
            calc ∏ i : Fin h, (f r i : ℝ)
                = ∏ i : Fin h, ((h : ℝ) / ((h : ℝ) - 1) * (n r i : ℝ)) := by
                  refine Finset.prod_congr rfl fun i _ ↦ ?_
                  dsimp only [f]
                  push_cast
                  rw [hc_cast]
              _ = (∏ _ : Fin h, (h : ℝ) / ((h : ℝ) - 1)) * ∏ i : Fin h, (n r i : ℝ) :=
                  Finset.prod_mul_distrib
              _ = ((h : ℝ) / ((h : ℝ) - 1)) ^ h * ∏ i : Fin h, (n r i : ℝ) := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h1h : 1 - 1 / (h : ℝ) = ((h : ℝ) - 1) / (h : ℝ) := by
            field_simp [hh_pos.ne']
          have hpow_split : ((h : ℝ) - 1) ^ h = ((h : ℝ) - 1) * ((h : ℝ) - 1) ^ (h - 1) := by
            nth_rw 2 [show h = (h - 1) + 1 by omega]
            rw [pow_succ']
          have hpow_split_h : (h : ℝ) ^ h = (h : ℝ) * (h : ℝ) ^ (h - 1) := by
            nth_rw 2 [show h = (h - 1) + 1 by omega]
            rw [pow_succ']
          rw [hf_prod, h1h]
          simp only [div_pow]
          rw [hpow_split, hpow_split_h]
          field_simp [hh_pos.ne', hh1_pos.ne']
        have h_m_eq : (m t : ℝ) =
            (a t : ℝ) ^ h * (1 + 1 / (((h : ℝ) - 1) * (a t : ℝ))) := by
          have hm_cast : (m t : ℝ) = (a t : ℝ) ^ h + ((a t) ^ (h - 1) / (h - 1) : ℕ) := by
            dsimp only [m]
            push_cast
            rfl
          have hdvd_pow : h - 1 ∣ (a t) ^ (h - 1) :=
            dvd_pow (dvd_mul_right (h - 1) (t + 2)) (by omega)
          have hq_mul : (h - 1) * ((a t) ^ (h - 1) / (h - 1)) = (a t) ^ (h - 1) :=
            Nat.mul_div_cancel' hdvd_pow
          have hq_real : (((a t) ^ (h - 1) / (h - 1) : ℕ) : ℝ) =
              (a t : ℝ) ^ (h - 1) / ((h : ℝ) - 1) := by
            have hmul_r : ((h : ℝ) - 1) * (((a t) ^ (h - 1) / (h - 1) : ℕ) : ℝ) =
                (a t : ℝ) ^ (h - 1) := by
              have hq_nat : ((h - 1 : ℕ) : ℝ) * (((a t) ^ (h - 1) / (h - 1) : ℕ) : ℝ) =
                  (a t : ℝ) ^ (h - 1) := by exact_mod_cast hq_mul
              have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rwa [hcast] at hq_nat
            exact (eq_div_iff hh1_pos.ne').mpr (by linarith)
          have ha_pow : (a t : ℝ) ^ h = (a t : ℝ) * (a t : ℝ) ^ (h - 1) := by
            nth_rw 1 [show h = (h - 1) + 1 by omega]
            rw [pow_succ']
          rw [hm_cast, hq_real]
          calc (a t : ℝ) ^ h + (a t : ℝ) ^ (h - 1) / ((h : ℝ) - 1)
              = (a t : ℝ) ^ h +
                  ((a t : ℝ) * (a t : ℝ) ^ (h - 1)) / (((h : ℝ) - 1) * (a t : ℝ)) := by
                field_simp [ha_pos.ne', hh1_pos.ne']
            _ = (a t : ℝ) ^ h + (a t : ℝ) ^ h / (((h : ℝ) - 1) * (a t : ℝ)) := by rw [← ha_pow]
            _ = (a t : ℝ) ^ h * (1 + 1 / (((h : ℝ) - 1) * (a t : ℝ))) := by ring
        let u : ℝ := 1 + 1 / (((h : ℝ) - 1) * (a t : ℝ))
        have hu_pos : 0 < u := by dsimp only [u]; positivity
        have h_rpow_m : (m t : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ)) =
            (a t : ℝ) ^ (2 * h - 1) * u ^ (2 - (1 : ℝ) / (h : ℝ)) := by
          rw [h_m_eq]
          change ((a t : ℝ) ^ h * u) ^ (2 - (1 : ℝ) / (h : ℝ)) = _
          rw [Real.mul_rpow (pow_nonneg ha_pos.le h) hu_pos.le]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]
          have hexp : (h : ℝ) * (2 - (1 : ℝ) / (h : ℝ)) = ((2 * h - 1 : ℕ) : ℝ) := by
            have hcast : ((2 * h - 1 : ℕ) : ℝ) = 2 * (h : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            rw [hcast]
            field_simp [hh_pos.ne']
          rw [hexp, Real.rpow_natCast]
        have h_cancel_u : (1 + δ₂ t) * u ^ (2 - (1 : ℝ) / (h : ℝ)) = 1 := by
          have h1d : 1 + δ₂ t = u ^ (-(2 - (1 : ℝ) / (h : ℝ))) := by
            dsimp only [δ₂, u]
            ring
          rw [h1d, ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero]
        have h_lhs_eq : (1 + δ₂ t) * (((1 - 1 / (h : ℝ)) ^ (h - 1) / (h : ℝ)) *
            (∏ i : Fin h, (f r i : ℝ)) * (m t : ℝ) ^ (2 - (1 : ℝ) / (h : ℝ))) =
            ((1 : ℝ) ^ h / ((h : ℝ) - 1)) * (a t : ℝ) ^ (2 * h - 1) *
              ∏ i : Fin h, (n r i : ℝ) := by
          rw [h_c_prod, h_rpow_m]
          calc (1 + δ₂ t) * ((1 / ((h : ℝ) - 1) * ∏ i : Fin h, (n r i : ℝ)) *
                  ((a t : ℝ) ^ (2 * h - 1) * u ^ (2 - (1 : ℝ) / (h : ℝ))))
              = ((1 + δ₂ t) * u ^ (2 - (1 : ℝ) / (h : ℝ))) *
                  ((1 / ((h : ℝ) - 1)) * (a t : ℝ) ^ (2 * h - 1) * ∏ i : Fin h, (n r i : ℝ)) := by
                ring
            _ = 1 * ((1 / ((h : ℝ) - 1)) * (a t : ℝ) ^ (2 * h - 1) * ∏ i : Fin h, (n r i : ℝ)) := by
                rw [h_cancel_u]
            _ = ((1 : ℝ) ^ h / ((h : ℝ) - 1)) * (a t : ℝ) ^ (2 * h - 1) *
                  ∏ i : Fin h, (n r i : ℝ) := by
                simp
        have h_prod_cast : ((A' + Finset.univ.sum B').card : ℝ) =
            ((A₀ + Finset.univ.sum B₀).card : ℝ) * ∏ i : Fin h, (n r i : ℝ) := by
          exact_mod_cast h_card_sum
        simp only [Nat.cast_one] at hB₀_lower
        rw [h_lhs_eq, h_prod_cast]
        exact mul_le_mul_of_nonneg_right hB₀_lower h_prod_nonneg

end Papers.arxiv_1309_2191
