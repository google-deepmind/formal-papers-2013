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

public import Papers.arxiv_1310_2353.SmallCases
public import Papers.arxiv_1310_2353.GeneralCase

/-!
# Exact Values of the $3$-Rainbow Index of $K_{2,t}$

Assembles Theorem 1 (`bipartite_graph_.tex`
lines 112–126) of Tingting Liu and Yumei Hu, *"A note on the $3$-rainbow index of $K_{2,t}$"*,
`arXiv:1310.2353v1`, together with the complete palette-capacity evaluation of $\beta_B$ across all
finite color-set cardinalities and concrete non-vacuity checks across all piecewise regimes:

1. **Main Theorem (`theorem_1`, `rainbowIndex_completeBipartite_three_eq_iff`)**: proves the full
   piecewise classification of $\mathrm{rx}_3(K_{2,t})$ for every integer $t \ge 1$:
   - $t \in \{1, 2\} \implies \mathrm{rx}_3(K_{2,t}) = 2$ (Lemma 2.1);
   - $t \in \{3, 4\} \implies \mathrm{rx}_3(K_{2,t}) = 3$ (Lemma 2.3);
   - $5 \le t \le 8 \implies \mathrm{rx}_3(K_{2,t}) = 4$ (Lemma 2.4);
   - $9 \le t \le 20 \implies \mathrm{rx}_3(K_{2,t}) = 5$ (Lemma 2.5);
   - $(k - 1)(k - 2) + 1 \le t \le k(k - 1)$ with $k \ge 6 \implies \mathrm{rx}_3(K_{2,t}) = k$
     (Lemma 2.6), with existence and uniqueness of $k \ge 6$ for every $t \ge 21$.
2. **Closed-form functional evaluation (`rainbowIndexThreeK2`,
   `rainbowIndex_completeBipartite_three_eq`)**: defines the exact natural-number value
   $\mathrm{rx}_3(K_{2,t}) \in \mathbb{N}$ for $t \ge 1$ via `Nat.sqrt (4 * t - 3)` in the general
   regime $t \ge 21$ and proves `(completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 =
   rainbowIndexThreeK2 t` for every $t \ge 1$.
3. **Complete $\beta_B$ capacity summary (`maxAcceptableCount_summary`)**: collects the exact
   values of $\beta_B$ (`0` for $|B| \le 1$, `2` for $|B| = 2$, `4` for $|B| = 3$, `8` for
   $|B| = 4$, and $|B|(|B| - 1)$ for $|B| \ge 5$).
4. **Intended-domain evaluations**: concrete exact values at boundary parameters
   $t \in \{1, 2, 3, 4, 5, 8, 9, 20, 21, 30, 31\}$.

## Main declarations

- `Papers.arxiv_1310_2353.theorem_1`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_three_eq_iff`.
- `Papers.arxiv_1310_2353.rainbowIndexThreeK2`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_three_eq`.
- `Papers.arxiv_1310_2353.betaB_eq_zero_of_encard_eq_one`,
  `Papers.arxiv_1310_2353.maxAcceptableCount_summary`.
- `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_two_five`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_two_eight`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_two_nine`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_two_twenty`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_two_twenty_one`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_two_thirty`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_two_thirty_one`.

## Source correspondence

Corresponds to `bipartite_graph_.tex`:
- Theorem 1 (`lines 112–126` and conclusion `line 293`): `theorem_1`,
  `rainbowIndex_completeBipartite_three_eq_iff`, `rainbowIndexThreeK2`,
  `rainbowIndex_completeBipartite_three_eq`.
- Section 2 $\beta_B$ synthesis (`lines 135–140`, Claims 1–3, Lemmas 2.4–2.6):
  `betaB_eq_zero_of_encard_eq_one`, `maxAcceptableCount_summary`.
-/

@[expose] public section

namespace Papers.arxiv_1310_2353

open SimpleGraph

/-! ### Main Theorem (Theorem 1) -/

section MainTheorem

/-- Exact piecewise determination of the $3$-rainbow index $\mathrm{rx}_3(K_{2,t})$ for every
integer `1 ≤ t`, together with the partition of `{t | 21 ≤ t}` into the quadratic intervals
`[(k - 1) * (k - 2) + 1, k * (k - 1)]` for `k ≥ 6`. -/
theorem theorem_1 {t : ℕ} (ht : 1 ≤ t) :
    ((t = 1 ∨ t = 2) → (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = 2) ∧
    ((t = 3 ∨ t = 4) → (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = 3) ∧
    ((5 ≤ t ∧ t ≤ 8) → (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = 4) ∧
    ((9 ≤ t ∧ t ≤ 20) → (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = 5) ∧
    (∀ k : ℕ, 6 ≤ k → (k - 1) * (k - 2) + 1 ≤ t → t ≤ k * (k - 1) →
      (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = k) ∧
    (t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ (5 ≤ t ∧ t ≤ 8) ∨ (9 ≤ t ∧ t ≤ 20) ∨
      ∃! k : ℕ, 6 ≤ k ∧ (k - 1) * (k - 2) + 1 ≤ t ∧ t ≤ k * (k - 1)) := by
  refine ⟨(lemma_2_1 t).1, (lemma_2_3 t).1, (lemma_2_4 t).1, (lemma_2_5 t).1,
    fun k hk6 hlow hhigh ↦ lemma_2_6 hk6 hlow hhigh, ?_⟩
  by_cases ht20 : t ≤ 20
  · obtain rfl | rfl | rfl | rfl | h5 :=
      (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t by omega)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · by_cases ht8 : t ≤ 8
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, ht8⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, ht20⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (exists_unique_k_of_twenty_one_le (by omega)))))))

/-- Biconditional piecewise characterization of
`(completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = k` for every `1 ≤ t` and `k : ℕ`. -/
theorem rainbowIndex_completeBipartite_three_eq_iff {t k : ℕ} (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = k ↔
      ((t = 1 ∨ t = 2) ∧ k = 2) ∨
      ((t = 3 ∨ t = 4) ∧ k = 3) ∨
      ((5 ≤ t ∧ t ≤ 8) ∧ k = 4) ∨
      ((9 ≤ t ∧ t ≤ 20) ∧ k = 5) ∨
      (6 ≤ k ∧ (k - 1) * (k - 2) + 1 ≤ t ∧ t ≤ k * (k - 1)) := by
  obtain ⟨h12, h34, h58, h920, h6, hcases⟩ := theorem_1 ht
  constructor
  · intro heq
    rcases hcases with rfl | rfl | rfl | rfl | h58' | h920' | hexu
    · have hk : ((2 : ℕ) : ℕ∞) = k := (h12 (Or.inl rfl)).symm.trans heq
      exact Or.inl ⟨Or.inl rfl, (Nat.cast_injective hk).symm⟩
    · have hk : ((2 : ℕ) : ℕ∞) = k := (h12 (Or.inr rfl)).symm.trans heq
      exact Or.inl ⟨Or.inr rfl, (Nat.cast_injective hk).symm⟩
    · have hk : ((3 : ℕ) : ℕ∞) = k := (h34 (Or.inl rfl)).symm.trans heq
      exact Or.inr (Or.inl ⟨Or.inl rfl, (Nat.cast_injective hk).symm⟩)
    · have hk : ((3 : ℕ) : ℕ∞) = k := (h34 (Or.inr rfl)).symm.trans heq
      exact Or.inr (Or.inl ⟨Or.inr rfl, (Nat.cast_injective hk).symm⟩)
    · have hk : ((4 : ℕ) : ℕ∞) = k := (h58 h58').symm.trans heq
      exact Or.inr (Or.inr (Or.inl ⟨h58', (Nat.cast_injective hk).symm⟩))
    · have hk : ((5 : ℕ) : ℕ∞) = k := (h920 h920').symm.trans heq
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h920', (Nat.cast_injective hk).symm⟩)))
    · obtain ⟨k₀, ⟨hk₀6, hlow, hhigh⟩, _⟩ := hexu
      have hk₀ : ((k₀ : ℕ) : ℕ∞) = k := (h6 k₀ hk₀6 hlow hhigh).symm.trans heq
      have rfl_k : k₀ = k := Nat.cast_injective hk₀
      subst rfl_k
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk₀6, hlow, hhigh⟩)))
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨hk6, hlow, hhigh⟩)
    · exact h12 h
    · exact h34 h
    · exact h58 h
    · exact h920 h
    · exact h6 k hk6 hlow hhigh

/-! ### Closed-Form Functional Formula -/

/-- Closed-form natural-number value of $\mathrm{rx}_3(K_{2,t})$ for `t ≥ 1`. For `t ≥ 21`, the
unique integer `k ≥ 6` satisfying `(k - 1)(k - 2) + 1 ≤ t ≤ k(k - 1)` equals
`(Nat.sqrt (4 * t - 3) + 3) / 2`. -/
def rainbowIndexThreeK2 (t : ℕ) : ℕ :=
  if t ≤ 2 then 2
  else if t ≤ 4 then 3
  else if t ≤ 8 then 4
  else if t ≤ 20 then 5
  else (Nat.sqrt (4 * t - 3) + 3) / 2

/-- Definitional formula for `rainbowIndexThreeK2`. -/
lemma rainbowIndexThreeK2_def (t : ℕ) :
    rainbowIndexThreeK2 t =
      if t ≤ 2 then 2
      else if t ≤ 4 then 3
      else if t ≤ 8 then 4
      else if t ≤ 20 then 5
      else (Nat.sqrt (4 * t - 3) + 3) / 2 := rfl

private lemma sqrt_formula_eq_of_interval {k t : ℕ} (hk : 2 ≤ k)
    (hlow : (k - 1) * (k - 2) + 1 ≤ t) (hhigh : t ≤ k * (k - 1)) :
    (Nat.sqrt (4 * t - 3) + 3) / 2 = k := by
  set s := Nat.sqrt (4 * t - 3) with hs_def
  have hs_le : s * s ≤ 4 * t - 3 := Nat.sqrt_le (4 * t - 3)
  have hs_lt : 4 * t - 3 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (4 * t - 3)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hlow' : (m + 1) * m + 1 ≤ t := by simpa using hlow
  have hhigh' : t ≤ (m + 2) * (m + 1) := by simpa using hhigh
  have hsq_low : (2 * m + 1) * (2 * m + 1) ≤ 4 * t - 3 := by
    have h1 : (2 * m + 1) * (2 * m + 1) = 4 * ((m + 1) * m) + 1 := by ring
    have hmul : 4 * ((m + 1) * m + 1) ≤ 4 * t := Nat.mul_le_mul_left 4 hlow'
    omega
  have hsq_high : 4 * t - 3 < (2 * m + 3) * (2 * m + 3) := by
    have h2 : (2 * m + 3) * (2 * m + 3) = 4 * ((m + 2) * (m + 1)) + 1 := by ring
    have hmul : 4 * t ≤ 4 * ((m + 2) * (m + 1)) := Nat.mul_le_mul_left 4 hhigh'
    omega
  have hs_ge : 2 * m + 1 ≤ s := by
    by_contra hlt
    have hmul : (s + 1) * (s + 1) ≤ (2 * m + 1) * (2 * m + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hs_le_top : s ≤ 2 * m + 2 := by
    by_contra hgt
    have hmul : (2 * m + 3) * (2 * m + 3) ≤ s * s :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

/-- Closed-form identity `(completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 =
rainbowIndexThreeK2 t` for every `1 ≤ t`. -/
theorem rainbowIndex_completeBipartite_three_eq {t : ℕ} (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = rainbowIndexThreeK2 t := by
  by_cases ht2 : t ≤ 2
  · have hval : rainbowIndexThreeK2 t = 2 := by simp [rainbowIndexThreeK2, ht2]
    rw [hval]
    exact (lemma_2_1 t).1 (by omega)
  · by_cases ht4 : t ≤ 4
    · have hval : rainbowIndexThreeK2 t = 3 := by simp [rainbowIndexThreeK2, ht2, ht4]
      rw [hval]
      exact (lemma_2_3 t).1 (by omega)
    · by_cases ht8 : t ≤ 8
      · have hval : rainbowIndexThreeK2 t = 4 := by simp [rainbowIndexThreeK2, ht2, ht4, ht8]
        rw [hval]
        exact (lemma_2_4 t).1 ⟨by omega, ht8⟩
      · by_cases ht20 : t ≤ 20
        · have hval : rainbowIndexThreeK2 t = 5 := by
            simp [rainbowIndexThreeK2, ht2, ht4, ht8, ht20]
          rw [hval]
          exact (lemma_2_5 t).1 ⟨by omega, ht20⟩
        · have hval : rainbowIndexThreeK2 t = (Nat.sqrt (4 * t - 3) + 3) / 2 := by
            simp [rainbowIndexThreeK2, ht2, ht4, ht8, ht20]
          rw [hval]
          have ht21 : 21 ≤ t := by omega
          obtain ⟨k, hk6, hlow, hhigh, heq⟩ :=
            exists_k_rainbowIndex_completeBipartite_three_of_twenty_one_le ht21
          rw [sqrt_formula_eq_of_interval (by omega) hlow hhigh]
          exact heq

/-! ### Complete $\beta_B$ Capacity Summary -/

/-- On a singleton palette `B.encard = 1`, `betaB B = 0` (sharpening `betaB B ≤ 1`, since every
acceptable code on $K_{2,t}$ requires two distinct colors on the two edges incident to each vertex
of $W$). -/
theorem betaB_eq_zero_of_encard_eq_one {α : Type*} {B : Set α} (hB : B.encard = 1) :
    betaB B = 0 :=
  betaB_eq_zero_of_encard_le_one hB.le

/-- Complete determination of the maximum number `maxAcceptableCount B` of `B`-limited acceptable
color codes for every finite color palette `B : Finset α`. -/
theorem maxAcceptableCount_summary {α : Type*} (B : Finset α) :
    (B.card ≤ 1 → maxAcceptableCount B = 0) ∧
    (B.card = 2 → maxAcceptableCount B = 2) ∧
    (B.card = 3 → maxAcceptableCount B = 4) ∧
    (B.card = 4 → maxAcceptableCount B = 8) ∧
    (5 ≤ B.card → maxAcceptableCount B = B.card * (B.card - 1)) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, claim_three_finset, maxAcceptableCount_eq_eight_of_card_eq_four,
    maxAcceptableCount_eq_mul_pred B⟩
  · have h0 : betaB (B : Set α) = 0 :=
      betaB_eq_zero_of_encard_le_one
        (by simpa using (by exact_mod_cast h1 : (B : Set α).encard ≤ 1))
    rw [betaB_eq_coe_maxAcceptableCount] at h0
    exact_mod_cast h0
  · have h2' : betaB (B : Set α) = 2 :=
      betaB_eq_two_of_encard_eq_two (by simpa using (by exact_mod_cast h2 : (B : Set α).encard = 2))
    rw [betaB_eq_coe_maxAcceptableCount] at h2'
    exact_mod_cast h2'

/-! ### Concrete Intended-Domain Evaluations Across All Regimes -/

/-- Exact value $\mathrm{rx}_3(K_{2,5}) = 4$ (lower endpoint of the $4$-color regime). -/
theorem rainbowIndex_completeBipartite_two_five :
    (completeBipartiteGraph (Fin 2) (Fin 5)).rainbowIndex 3 = 4 :=
  (lemma_2_4 5).1 ⟨by decide, by decide⟩

/-- Exact value $\mathrm{rx}_3(K_{2,8}) = 4$ (upper endpoint of the $4$-color regime). -/
theorem rainbowIndex_completeBipartite_two_eight :
    (completeBipartiteGraph (Fin 2) (Fin 8)).rainbowIndex 3 = 4 :=
  (lemma_2_4 8).1 ⟨by decide, by decide⟩

/-- Exact value $\mathrm{rx}_3(K_{2,9}) = 5$ (lower endpoint of the $5$-color regime). -/
theorem rainbowIndex_completeBipartite_two_nine :
    (completeBipartiteGraph (Fin 2) (Fin 9)).rainbowIndex 3 = 5 :=
  (lemma_2_5 9).1 ⟨by decide, by decide⟩

/-- Exact value $\mathrm{rx}_3(K_{2,20}) = 5$ (upper endpoint of the $5$-color regime). -/
theorem rainbowIndex_completeBipartite_two_twenty :
    (completeBipartiteGraph (Fin 2) (Fin 20)).rainbowIndex 3 = 5 :=
  (lemma_2_5 20).1 ⟨by decide, by decide⟩

/-- Exact value $\mathrm{rx}_3(K_{2,21}) = 6$ (first general-regime value, $k = 6$). -/
theorem rainbowIndex_completeBipartite_two_twenty_one :
    (completeBipartiteGraph (Fin 2) (Fin 21)).rainbowIndex 3 = 6 :=
  lemma_2_6 (k := 6) (by decide) (by decide) (by decide)

/-- Exact value $\mathrm{rx}_3(K_{2,30}) = 6$ (upper endpoint of the $k = 6$ interval `[21, 30]`).
-/
theorem rainbowIndex_completeBipartite_two_thirty :
    (completeBipartiteGraph (Fin 2) (Fin 30)).rainbowIndex 3 = 6 :=
  lemma_2_6 (k := 6) (by decide) (by decide) (by decide)

/-- Exact value $\mathrm{rx}_3(K_{2,31}) = 7$ (lower endpoint of the $k = 7$ interval `[31, 42]`).
-/
theorem rainbowIndex_completeBipartite_two_thirty_one :
    (completeBipartiteGraph (Fin 2) (Fin 31)).rainbowIndex 3 = 7 :=
  lemma_2_6 (k := 7) (by decide) (by decide) (by decide)

end MainTheorem

end Papers.arxiv_1310_2353
