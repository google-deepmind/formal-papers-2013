module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, "A counterexample to a
   question of Hof, Knill and Simon", arXiv:1307.1589 (v1), https://arxiv.org/abs/1307.1589, DOI:
   https://doi.org/10.37236/3758. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1307_1589.Defs
public import Papers.arxiv_1307_1589.PalindromicFixedPoint
public import Papers.arxiv_1307_1589.Stabilizer
public import Papers.arxiv_1307_1589.SymmetricWords

/-!
# Non-Class-`P` Results for Powers of `γ` and Stabilizer Cases (`arxiv-1307.1589`, §3.4)

Formalizes the points of symmetry of `γ^k(ab)` and `γ^k(ac)` (Lemma 17), the non-existence of
class-`P` conjugates for `γ^k` (`k ≥ 1`, Lemma 16), letter-count parity invariants for class-`P`
conjugates of morphisms in `Stab(x_γ)`, the `k = 0` stabilizer classification (including the erasing
counterexample `stabK0ErasingMorphism` to `article.tex:680`), the `k = 1` stabilizer morphisms
`γ₀, γ₁, γ₂, γ₃`, and the odd-length stabilizer case from Sébastien Labbé, *"A counterexample to a
question of Hof, Knill and Simon"* (`arXiv:1307.1589v1`, *Electron. J. Combin.* 21(3) (2014),
#P3.11), using standard Lean axioms.

## Main declarations

* **Lemma 17 points of symmetry** (`article.tex:816-846`):
  `hasPointOfSymmetry_gamma_pow_ab`, `hasPointOfSymmetry_gamma_pow_ac`,
  `unique_pointOfSymmetry_gamma_pow_ab`, `unique_pointOfSymmetry_gamma_pow_ac`.
* **Lemma 16** (`article.tex:800-811`):
  `isNonerasingMorphism_gamma_pow`, `not_hasConjugateInClassP_gamma_pow`.
* **Letter-count parity invariants & `k = 0` stabilizer classification** (`article.tex:680`, `893`):
  `palindrome_count_mod_two_sum_le_one`, `count_gamma_pow_ab_mod_two`,
  `count_gamma_pow_ac_mod_two`, `count_qc_mod_two_of_classP_witness`,
  `length_q_mod_two_of_classP_witness`, `length_pos_of_expand_eq_gamma_pow`,
  `isNonerasingMorphism_of_expand_eq_gamma_pow`, `one_le_of_expand_eq_gamma_pow`,
  `compLeft_pi_stabK0ErasingMorphism`, `memStabilizer_xGamma_stabK0ErasingMorphism`,
  `stabK0ErasingMorphism_ne_id`, `not_forall_eq_id_of_compLeft_pi_eq_gamma_pow_zero`,
  `nonvacuous_compLeft_pi_eq_gamma_pow_zero`, `not_hasConjugateInClassP_stabK0ErasingMorphism`,
  `compLeft_pi_eq_gamma_pow_zero_iff`.
* **The `k = 1` and odd-length stabilizer cases** (`article.tex:681-707`, `884-953`):
  `eq_gamma0_or_gamma1_or_gamma2_or_gamma3_of_pow_one`,
  `not_hasConjugateInClassP_gamma0`, `not_hasConjugateInClassP_gamma1`,
  `not_hasConjugateInClassP_gamma2`, `not_hasConjugateInClassP_gamma3`,
  `not_hasConjugateInClassP_of_pow_one`,
  `not_hasConjugateInClassP_of_memStabilizer_xGamma_odd`.
-/

public section

namespace Papers.arxiv_1307_1589

universe u

/-! ### 1. Lemma 17: Points of Symmetry of `γ^k(ab)` and `γ^k(ac)` (`article.tex:816-846`) -/

private lemma palindrome_aca_pWord_aca (k : ℕ) :
    ([TernaryAlphabet.a, .c, .a] ++ pWord k ++ [TernaryAlphabet.a, .c, .a]).Palindrome := by
  rw [List.Palindrome.iff_reverse_eq]
  simp only [List.reverse_append, reverse_pWord, List.append_assoc]
  rfl

/-- **Lemma 17(i) point of symmetry** (`article.tex:819-820`):
For every `k ≥ 0`, `γ^{k+2}(ab)` has a point of symmetry at `|p_k| + 5`. -/
theorem hasPointOfSymmetry_gamma_pow_ab (k : ℕ) :
    HasPointOfSymmetry ((gammaMorphism.pow (k + 2)).expand [.a, .b]) ((pWord k).length + 5) := by
  rw [hasPointOfSymmetry_iff_exists_palindromes, gamma_pow_ab_eq k]
  refine ⟨[.a, .c, .a] ++ pWord k ++ [.a, .c, .a], pWord (k + 1),
    palindrome_aca_pWord_aca k, palindrome_pWord (k + 1), ?_, rfl⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- **Lemma 17(ii) point of symmetry** (`article.tex:821-822`):
For every `k ≥ 0`, `γ^{k+1}(ac)` has a point of symmetry at `2`. -/
theorem hasPointOfSymmetry_gamma_pow_ac (k : ℕ) :
    HasPointOfSymmetry ((gammaMorphism.pow (k + 1)).expand [.a, .c]) 2 := by
  rw [hasPointOfSymmetry_iff_exists_palindromes, gamma_pow_ac_eq k]
  refine ⟨[.a, .c, .a], pWord k, ?_, palindrome_pWord k, by simp, rfl⟩
  rw [List.Palindrome.iff_reverse_eq]
  rfl

/-- Uniqueness of the point of symmetry of `γ^{k+2}(ab)` from primitivity (Lemmas 7, 17, 18;
`article.tex:934-941`). -/
theorem unique_pointOfSymmetry_gamma_pow_ab (k : ℕ) {a : ℕ}
    (ha : HasPointOfSymmetry ((gammaMorphism.pow (k + 2)).expand [.a, .b]) a) :
    a = (pWord k).length + 5 := by
  by_contra hne
  exact not_isPrimitiveWord_of_two_pointsOfSymmetry ha (hasPointOfSymmetry_gamma_pow_ab k) hne
    (isPrimitiveWord_gamma_pow_ab (k + 2))

/-- Uniqueness of the point of symmetry of `γ^{k+1}(ac)` from primitivity (Lemmas 7, 17, 18;
`article.tex:943-945`). -/
theorem unique_pointOfSymmetry_gamma_pow_ac (k : ℕ) {a : ℕ}
    (ha : HasPointOfSymmetry ((gammaMorphism.pow (k + 1)).expand [.a, .c]) a) :
    a = 2 := by
  by_contra hne
  exact not_isPrimitiveWord_of_two_pointsOfSymmetry ha (hasPointOfSymmetry_gamma_pow_ac k) hne
    (isPrimitiveWord_gamma_pow_ac (k + 1))

/-! ### 2. Conjugacy Cancellation and Lemma 16 (`article.tex:800-811`) -/

private lemma eq_nil_of_right_conj_distinct_prefix {α : Type u} {u₁ u₂ v₁ v₂ w : List α}
    {c₁ c₂ : α} (h1 : [c₁] <+: u₁) (h2 : [c₂] <+: u₂) (hne : c₁ ≠ c₂)
    (hc1 : u₁ ++ w = w ++ v₁) (hc2 : u₂ ++ w = w ++ v₂) : w = [] := by
  cases w with
  | nil => rfl
  | cons d w' =>
    rcases h1 with ⟨t₁, rfl⟩
    rcases h2 with ⟨t₂, rfl⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc1 hc2
    exact False.elim (hne (hc1.1.trans hc2.1.symm))

private lemma eq_nil_of_left_conj_distinct_suffix {α : Type u} {u₁ u₂ v₁ v₂ w : List α}
    {c₁ c₂ : α} (h1 : [c₁] <:+ u₁) (h2 : [c₂] <:+ u₂) (hne : c₁ ≠ c₂)
    (hc1 : w ++ u₁ = v₁ ++ w) (hc2 : w ++ u₂ = v₂ ++ w) : w = [] := by
  rcases w.eq_nil_or_concat with rfl | ⟨w', d, rfl⟩
  · rfl
  · rcases h1 with ⟨t₁, rfl⟩
    rcases h2 with ⟨t₂, rfl⟩
    rw [List.concat_eq_append] at hc1 hc2
    have hlast1 := congrArg List.getLast? hc1
    have hlast2 := congrArg List.getLast? hc2
    simp only [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton] at hlast1 hlast2
    exact False.elim (hne ((Option.some.inj hlast1).trans (Option.some.inj hlast2).symm))

private lemma eq_nil_of_common_prefix_distinct {α : Type u} {p u₁ u₂ : List α} {c₁ c₂ : α}
    (hp1 : p <+: u₁) (hp2 : p <+: u₂) (h1 : [c₁] <+: u₁) (h2 : [c₂] <+: u₂) (hne : c₁ ≠ c₂) :
    p = [] := by
  cases p with
  | nil => rfl
  | cons d p' =>
    rcases hp1 with ⟨s₁, hs₁⟩
    rcases hp2 with ⟨s₂, hs₂⟩
    rcases h1 with ⟨t₁, ht₁⟩
    rcases h2 with ⟨t₂, ht₂⟩
    rw [← ht₁] at hs₁
    rw [← ht₂] at hs₂
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs₁ hs₂
    exact False.elim (hne (hs₁.1.symm.trans hs₂.1))

private lemma eq_of_prefix_of_suffix_of_palindrome {α : Type u} {u : List α} {c₁ c₂ : α}
    (hp : [c₁] <+: u) (hs : [c₂] <:+ u) (hpal : u.Palindrome) : c₁ = c₂ := by
  rcases hp with ⟨t₁, ht₁⟩
  rcases hs with ⟨t₂, ht₂⟩
  have hrev := hpal.reverse_eq
  have h1 : u.reverse = c₂ :: t₂.reverse := by rw [← ht₂]; simp
  rw [h1, ← ht₁] at hrev
  exact (List.cons.inj hrev).1.symm

private lemma eq_of_areConjugateMorphisms_of_distinct_ends {α : Type u} {φ φ' : WordMorphism α}
    {a₁ a₂ b₁ b₂ : α} {c₁ c₂ d₁ d₂ : α}
    (hconj : AreConjugateMorphisms φ φ')
    (hp1 : [c₁] <+: φ.mapLetter a₁) (hp2 : [c₂] <+: φ.mapLetter a₂) (hcp : c₁ ≠ c₂)
    (hs1 : [d₁] <:+ φ.mapLetter b₁) (hs2 : [d₂] <:+ φ.mapLetter b₂) (hcs : d₁ ≠ d₂) :
    φ' = φ := by
  rcases areConjugateMorphisms_iff.1 hconj with hR | hL
  · rcases isRightConjugateMorphism_iff.1 hR with ⟨w, hw⟩
    have hw0 : w = [] := eq_nil_of_right_conj_distinct_prefix hp1 hp2 hcp (hw a₁) (hw a₂)
    subst hw0
    exact WordMorphism.ext (funext fun x ↦ by simpa using (hw x).symm)
  · rcases isRightConjugateMorphism_iff.1 hL with ⟨w, hw⟩
    have hw0 : w = [] :=
      eq_nil_of_left_conj_distinct_suffix hs1 hs2 hcs (hw b₁).symm (hw b₂).symm
    subst hw0
    exact WordMorphism.ext (funext fun x ↦ by simpa using hw x)

private lemma palindrome_mapLetter_of_isInClassP_of_distinct_prefix {α : Type u}
    {φ : WordMorphism α} {a₁ a₂ c₁ c₂ : α} (hP : IsInClassP φ)
    (hp1 : [c₁] <+: φ.mapLetter a₁) (hp2 : [c₂] <+: φ.mapLetter a₂) (hcp : c₁ ≠ c₂) :
    ∀ x : α, (φ.mapLetter x).Palindrome := by
  rcases isInClassP_iff.1 hP with ⟨p, _, hq⟩
  rcases hq a₁ with ⟨q₁, _, hφ1⟩
  rcases hq a₂ with ⟨q₂, _, hφ2⟩
  have hp0 : p = [] :=
    eq_nil_of_common_prefix_distinct ⟨q₁, hφ1.symm⟩ ⟨q₂, hφ2.symm⟩ hp1 hp2 hcp
  subst hp0
  intro x
  rcases hq x with ⟨q, hq_pal, hφx⟩
  simpa [hφx] using hq_pal

private lemma prefix_expand_gamma_of_prefix {u : List TernaryAlphabet} {x d : TernaryAlphabet}
    (hu : [x] <+: u) (hd : [d] <+: gammaMorphism.mapLetter x) :
    [d] <+: gammaMorphism.expand u := by
  rcases hu with ⟨t, rfl⟩
  rw [WordMorphism.expand_append, WordMorphism.expand_singleton]
  exact hd.trans (List.prefix_append _ _)

private lemma suffix_expand_gamma_of_suffix {u : List TernaryAlphabet} {x d : TernaryAlphabet}
    (hu : [x] <:+ u) (hd : [d] <:+ gammaMorphism.mapLetter x) :
    [d] <:+ gammaMorphism.expand u := by
  rcases hu with ⟨t, rfl⟩
  rw [WordMorphism.expand_append, WordMorphism.expand_singleton]
  exact hd.trans (List.suffix_append _ _)

private lemma gamma_pow_ends (k : ℕ) (hk : 1 ≤ k) :
    ([.a] <+: (gammaMorphism.pow k).mapLetter .a ∧ [.a] <:+ (gammaMorphism.pow k).mapLetter .a) ∧
    ((if k % 2 = 0 then [.b] else [.c]) <+: (gammaMorphism.pow k).mapLetter .b ∧
      [.b] <:+ (gammaMorphism.pow k).mapLetter .b) ∧
    ((if k % 2 = 0 then [.c] else [.b]) <+: (gammaMorphism.pow k).mapLetter .c ∧
      [.b] <:+ (gammaMorphism.pow k).mapLetter .c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero =>
    simp only [Nat.add_zero, WordMorphism.pow_one, gammaMorphism_mapLetter_a,
      gammaMorphism_mapLetter_b, gammaMorphism_mapLetter_c]
    decide
  | succ m ih =>
    have hstep : ∀ x : TernaryAlphabet,
        (gammaMorphism.pow (1 + (m + 1))).mapLetter x =
          gammaMorphism.expand ((gammaMorphism.pow (1 + m)).mapLetter x) := fun x ↦ by
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, WordMorphism.pow_succ,
        WordMorphism.comp_mapLetter]
    rcases ih with ⟨⟨ha_p, ha_s⟩, ⟨hb_p, hb_s⟩, ⟨hc_p, hc_s⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hstep]; exact prefix_expand_gamma_of_prefix ha_p ⟨[.c, .a], by simp⟩
    · rw [hstep]; exact suffix_expand_gamma_of_suffix ha_s ⟨[.a, .c], by simp⟩
    · rw [hstep]
      by_cases hev : (1 + m) % 2 = 0
      · have hodd : (1 + (m + 1)) % 2 ≠ 0 := by omega
        simp only [hev, ↓reduceIte] at hb_p
        simp only [hodd, ↓reduceIte]
        exact prefix_expand_gamma_of_prefix hb_p ⟨[.a, .b], by simp⟩
      · have hev' : (1 + (m + 1)) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at hb_p
        simp only [hev', ↓reduceIte]
        exact prefix_expand_gamma_of_prefix hb_p ⟨[], by simp⟩
    · rw [hstep]; exact suffix_expand_gamma_of_suffix hb_s ⟨[.c, .a], by simp⟩
    · rw [hstep]
      by_cases hev : (1 + m) % 2 = 0
      · have hodd : (1 + (m + 1)) % 2 ≠ 0 := by omega
        simp only [hev, ↓reduceIte] at hc_p
        simp only [hodd, ↓reduceIte]
        exact prefix_expand_gamma_of_prefix hc_p ⟨[], by simp⟩
      · have hev' : (1 + (m + 1)) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at hc_p
        simp only [hev', ↓reduceIte]
        exact prefix_expand_gamma_of_prefix hc_p ⟨[.a, .b], by simp⟩
    · rw [hstep]; exact suffix_expand_gamma_of_suffix hc_s ⟨[.c, .a], by simp⟩

/-- Every power `γ^k` (`k ≥ 0`) is a nonerasing morphism (`article.tex:804-805`). -/
theorem isNonerasingMorphism_gamma_pow (k : ℕ) : IsNonerasingMorphism (gammaMorphism.pow k) := by
  rw [isNonerasingMorphism_iff]
  cases k with
  | zero =>
    intro x
    simp [WordMorphism.pow_zero]
  | succ k =>
    rcases gamma_pow_ends (k + 1) (by omega) with ⟨⟨ha_p, _⟩, ⟨hb_p, _⟩, ⟨hc_p, _⟩⟩
    intro x hnil
    cases x with
    | a =>
      rcases ha_p with ⟨t, ht⟩
      rw [hnil] at ht
      nomatch ht
    | b =>
      by_cases hev : (k + 1) % 2 = 0 <;> simp only [hev, ↓reduceIte] at hb_p <;>
        rcases hb_p with ⟨t, ht⟩ <;> rw [hnil] at ht <;> nomatch ht
    | c =>
      by_cases hev : (k + 1) % 2 = 0 <;> simp only [hev, ↓reduceIte] at hc_p <;>
        rcases hc_p with ⟨t, ht⟩ <;> rw [hnil] at ht <;> nomatch ht

/-- **Lemma 16** (`article.tex:800-811`):
For every `k ≥ 1`, `γ^k` does not have any conjugate in class `P`. -/
theorem not_hasConjugateInClassP_gamma_pow (k : ℕ) (hk : 1 ≤ k) :
    ¬ HasConjugateInClassP (gammaMorphism.pow k) := by
  rw [hasConjugateInClassP_iff]
  rintro ⟨φ', hconj, hP⟩
  rcases gamma_pow_ends k hk with ⟨⟨ha_p, ha_s⟩, ⟨hb_p, hb_s⟩, ⟨hc_p, hc_s⟩⟩
  by_cases hev : k % 2 = 0
  · simp only [hev, ↓reduceIte] at hb_p hc_p
    have hEq : φ' = gammaMorphism.pow k :=
      eq_of_areConjugateMorphisms_of_distinct_ends hconj ha_p hb_p (by decide)
        ha_s hb_s (by decide)
    subst hEq
    have hpal := palindrome_mapLetter_of_isInClassP_of_distinct_prefix hP ha_p hb_p (by decide) .c
    have hcb : TernaryAlphabet.c = .b := eq_of_prefix_of_suffix_of_palindrome hc_p hc_s hpal
    nomatch hcb
  · simp only [hev, ↓reduceIte] at hb_p hc_p
    have hEq : φ' = gammaMorphism.pow k :=
      eq_of_areConjugateMorphisms_of_distinct_ends hconj ha_p hb_p (by decide)
        ha_s hb_s (by decide)
    subst hEq
    have hpal := palindrome_mapLetter_of_isInClassP_of_distinct_prefix hP ha_p hb_p (by decide) .b
    have hcb : TernaryAlphabet.c = .b := eq_of_prefix_of_suffix_of_palindrome hb_p hb_s hpal
    nomatch hcb

/-! ### 3. Letter-Count Parity Invariants -/

private lemma count_cons_concat_mod_two (x y : TernaryAlphabet) (l : List TernaryAlphabet) :
    (x :: (l ++ [x])).count y % 2 = l.count y % 2 := by
  cases x <;> cases y <;> simp [List.count_append] <;> omega

/-- Every palindrome over `{a, b, c}` has at most one letter occurring an odd number of times. -/
theorem palindrome_count_mod_two_sum_le_one {w : List TernaryAlphabet} (hw : w.Palindrome) :
    w.count .a % 2 + w.count .b % 2 + w.count .c % 2 ≤ 1 := by
  induction hw with
  | nil => decide
  | singleton x => cases x <;> decide
  | @cons_concat x l _ ih =>
    rw [count_cons_concat_mod_two x .a l, count_cons_concat_mod_two x .b l,
      count_cons_concat_mod_two x .c l]
    exact ih

private lemma length_eq_sum_count (w : List TernaryAlphabet) :
    w.length = w.count .a + w.count .b + w.count .c := by
  induction w with
  | nil => simp
  | cons x w ih =>
    cases x <;> simp <;> omega

private lemma count_gamma_expand_a (u : List TernaryAlphabet) :
    (gammaMorphism.expand u).count .a = 2 * u.count .a + u.count .b := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [WordMorphism.expand_cons, ih] <;> omega

private lemma count_gamma_expand_b (u : List TernaryAlphabet) :
    (gammaMorphism.expand u).count .b = u.count .b + u.count .c := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [WordMorphism.expand_cons, ih] <;> omega

private lemma count_gamma_expand_c (u : List TernaryAlphabet) :
    (gammaMorphism.expand u).count .c = u.count .a + u.count .b := by
  induction u with
  | nil => simp
  | cons x u ih =>
    cases x <;> simp [WordMorphism.expand_cons, ih] <;> omega

/-- Parity of letter counts in `γ^k(ab)` for every `k ≥ 0`: `(#a, #b, #c) ≡ (1, 1, 0) (mod 2)`. -/
theorem count_gamma_pow_ab_mod_two (k : ℕ) :
    ((gammaMorphism.pow k).expand [.a, .b]).count .a % 2 = 1 ∧
      ((gammaMorphism.pow k).expand [.a, .b]).count .b % 2 = 1 ∧
      ((gammaMorphism.pow k).expand [.a, .b]).count .c % 2 = 0 := by
  induction k with
  | zero =>
    simp [WordMorphism.pow_zero]
  | succ k ih =>
    rcases ih with ⟨ha, hb, hc⟩
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, count_gamma_expand_a,
      count_gamma_expand_b, count_gamma_expand_c]
    omega

/-- Parity of letter counts in `γ^k(ac)` for every `k ≥ 0`:
`(#a, #b, #c) ≡ (k + 1, k, 1) (mod 2)`. -/
theorem count_gamma_pow_ac_mod_two (k : ℕ) :
    ((gammaMorphism.pow k).expand [.a, .c]).count .a % 2 = (k + 1) % 2 ∧
      ((gammaMorphism.pow k).expand [.a, .c]).count .b % 2 = k % 2 ∧
      ((gammaMorphism.pow k).expand [.a, .c]).count .c % 2 = 1 := by
  induction k with
  | zero =>
    simp [WordMorphism.pow_zero]
  | succ k ih =>
    rcases ih with ⟨ha, hb, hc⟩
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, count_gamma_expand_a,
      count_gamma_expand_b, count_gamma_expand_c]
    omega

private lemma count_expand_eq_of_areConjugateMorphisms {α : Type u} [DecidableEq α]
    {φ φ' : WordMorphism α} (hconj : AreConjugateMorphisms φ φ') (u : List α) (x : α) :
    (φ.expand u).count x = (φ'.expand u).count x := by
  rcases areConjugateMorphisms_iff.1 hconj with hR | hL
  · rcases isRightConjugateMorphism_iff_forall_words.1 hR with ⟨w, hw⟩
    have hc := congrArg (List.count x) (hw u)
    simp only [List.count_append] at hc
    omega
  · rcases isRightConjugateMorphism_iff_forall_words.1 hL with ⟨w, hw⟩
    have hc := congrArg (List.count x) (hw u)
    simp only [List.count_append] at hc
    omega

private lemma length_mapLetter_eq_of_areConjugateMorphisms {α : Type u}
    {φ φ' : WordMorphism α} (hconj : AreConjugateMorphisms φ φ') (a : α) :
    (φ.mapLetter a).length = (φ'.mapLetter a).length := by
  rcases areConjugateMorphisms_iff.1 hconj with hR | hL
  · rcases isRightConjugateMorphism_iff.1 hR with ⟨w, hw⟩
    have hl := congrArg List.length (hw a)
    simp only [List.length_append] at hl
    omega
  · rcases isRightConjugateMorphism_iff.1 hL with ⟨w, hw⟩
    have hl := congrArg List.length (hw a)
    simp only [List.length_append] at hl
    omega

private lemma count_q_parities_aux {φ φ' : WordMorphism TernaryAlphabet} {k : ℕ}
    {p : List TernaryAlphabet} {q : TernaryAlphabet → List TernaryAlphabet}
    (hab : φ.expand [.a, .b] = (gammaMorphism.pow k).expand [.a, .b])
    (hac : φ.expand [.a, .c] = (gammaMorphism.pow k).expand [.a, .c])
    (hconj : AreConjugateMorphisms φ φ')
    (hq_pal : ∀ x, (q x).Palindrome)
    (hφ' : ∀ x, φ'.mapLetter x = p ++ q x) :
    ((q .c).count .a % 2 = 0 ∧ (q .c).count .b % 2 = 0 ∧ (q .c).count .c % 2 = 1) ∧
    ((q .a).length % 2 = 1 ∧ (q .b).length % 2 = 1 ∧ (q .c).length % 2 = 1) := by
  have hsum_a := palindrome_count_mod_two_sum_le_one (hq_pal .a)
  have hsum_b := palindrome_count_mod_two_sum_le_one (hq_pal .b)
  have hsum_c := palindrome_count_mod_two_sum_le_one (hq_pal .c)
  have hab_mod := count_gamma_pow_ab_mod_two k
  have hac_mod := count_gamma_pow_ac_mod_two k
  have hab_c : ∀ x : TernaryAlphabet,
      ((q .a).count x + (q .b).count x) % 2 =
        ((gammaMorphism.pow k).expand [.a, .b]).count x % 2 := fun x ↦ by
    have h1 := count_expand_eq_of_areConjugateMorphisms hconj [.a, .b] x
    rw [hab] at h1
    rw [h1]
    simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, List.append_nil, hφ',
      List.count_append]
    omega
  have hac_c : ∀ x : TernaryAlphabet,
      ((q .a).count x + (q .c).count x) % 2 =
        ((gammaMorphism.pow k).expand [.a, .c]).count x % 2 := fun x ↦ by
    have h1 := count_expand_eq_of_areConjugateMorphisms hconj [.a, .c] x
    rw [hac] at h1
    rw [h1]
    simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, List.append_nil, hφ',
      List.count_append]
    omega
  have hab_a : (q .a).count .a % 2 + (q .b).count .a % 2 = 1 := by
    have h := (hab_c .a).trans hab_mod.1; omega
  have hab_b : (q .a).count .b % 2 + (q .b).count .b % 2 = 1 := by
    have h := (hab_c .b).trans hab_mod.2.1; omega
  have hac_cc : (q .a).count .c % 2 + (q .c).count .c % 2 = 1 := by
    have h := (hac_c .c).trans hac_mod.2.2; omega
  have ha_ab : (q .a).count .a % 2 + (q .a).count .b % 2 = 1 := by omega
  have hb_ab : (q .b).count .a % 2 + (q .b).count .b % 2 = 1 := by omega
  have ha_c0 : (q .a).count .c % 2 = 0 := by omega
  have hb_c0 : (q .b).count .c % 2 = 0 := by omega
  have hc_c1 : (q .c).count .c % 2 = 1 := by omega
  have hc_a0 : (q .c).count .a % 2 = 0 := by omega
  have hc_b0 : (q .c).count .b % 2 = 0 := by omega
  have hlen_a : (q .a).length % 2 = 1 := by
    rw [length_eq_sum_count]; omega
  have hlen_b : (q .b).length % 2 = 1 := by
    rw [length_eq_sum_count]; omega
  have hlen_c : (q .c).length % 2 = 1 := by
    rw [length_eq_sum_count]; omega
  exact ⟨⟨hc_a0, hc_b0, hc_c1⟩, ⟨hlen_a, hlen_b, hlen_c⟩⟩

/-- If `φ` agrees with `γ^k` on `ab` and `ac` and is conjugate to a class-`P` morphism `φ'` with
`φ'(α) = p ++ q α` (`q α` palindromes), then `q c` has even counts of `a, b` and an odd count of
`c`. -/
theorem count_qc_mod_two_of_classP_witness {φ φ' : WordMorphism TernaryAlphabet} {k : ℕ}
    {p : List TernaryAlphabet} {q : TernaryAlphabet → List TernaryAlphabet}
    (hab : φ.expand [.a, .b] = (gammaMorphism.pow k).expand [.a, .b])
    (hac : φ.expand [.a, .c] = (gammaMorphism.pow k).expand [.a, .c])
    (hconj : AreConjugateMorphisms φ φ')
    (hq_pal : ∀ x, (q x).Palindrome)
    (hφ' : ∀ x, φ'.mapLetter x = p ++ q x) :
    (q .c).count .a % 2 = 0 ∧ (q .c).count .b % 2 = 0 ∧ (q .c).count .c % 2 = 1 :=
  (count_q_parities_aux hab hac hconj hq_pal hφ').1

/-- If `φ` agrees with `γ^k` on `ab` and `ac` and is conjugate to a class-`P` morphism `φ'` with
`φ'(α) = p ++ q α` (`q α` palindromes), then `|q a|`, `|q b|`, and `|q c|` are all odd. -/
theorem length_q_mod_two_of_classP_witness {φ φ' : WordMorphism TernaryAlphabet} {k : ℕ}
    {p : List TernaryAlphabet} {q : TernaryAlphabet → List TernaryAlphabet}
    (hab : φ.expand [.a, .b] = (gammaMorphism.pow k).expand [.a, .b])
    (hac : φ.expand [.a, .c] = (gammaMorphism.pow k).expand [.a, .c])
    (hconj : AreConjugateMorphisms φ φ')
    (hq_pal : ∀ x, (q x).Palindrome)
    (hφ' : ∀ x, φ'.mapLetter x = p ++ q x) :
    (q .a).length % 2 = 1 ∧ (q .b).length % 2 = 1 ∧ (q .c).length % 2 = 1 :=
  (count_q_parities_aux hab hac hconj hq_pal hφ').2

/-- If `φ` agrees with `γ^k` on `ab` and `ac` and has a conjugate in class `P`, then every letter
image of `φ` has length at least `1`. -/
theorem length_pos_of_expand_eq_gamma_pow {φ : WordMorphism TernaryAlphabet} {k : ℕ}
    (hab : φ.expand [.a, .b] = (gammaMorphism.pow k).expand [.a, .b])
    (hac : φ.expand [.a, .c] = (gammaMorphism.pow k).expand [.a, .c])
    (hP : HasConjugateInClassP φ) :
    1 ≤ (φ.mapLetter .a).length ∧
      1 ≤ (φ.mapLetter .b).length ∧
      1 ≤ (φ.mapLetter .c).length := by
  rcases hasConjugateInClassP_iff.1 hP with ⟨φ', hconj, hclass⟩
  rcases isInClassP_iff.1 hclass with ⟨p, _, hq⟩
  rcases hq .a with ⟨qa, hqa_pal, hφ'a⟩
  rcases hq .b with ⟨qb, hqb_pal, hφ'b⟩
  rcases hq .c with ⟨qc, hqc_pal, hφ'c⟩
  let q : TernaryAlphabet → List TernaryAlphabet
    | .a => qa
    | .b => qb
    | .c => qc
  have hq_pal : ∀ x, (q x).Palindrome := fun x ↦ by
    cases x <;> assumption
  have hφ' : ∀ x, φ'.mapLetter x = p ++ q x := fun x ↦ by
    cases x <;> assumption
  rcases length_q_mod_two_of_classP_witness hab hac hconj hq_pal hφ' with ⟨ha, hb, hc⟩
  have hla := length_mapLetter_eq_of_areConjugateMorphisms hconj .a
  have hlb := length_mapLetter_eq_of_areConjugateMorphisms hconj .b
  have hlc := length_mapLetter_eq_of_areConjugateMorphisms hconj .c
  rw [hφ'a, List.length_append] at hla
  rw [hφ'b, List.length_append] at hlb
  rw [hφ'c, List.length_append] at hlc
  dsimp only [q] at ha hb hc
  omega

/-- If `φ` agrees with `γ^k` on `ab` and `ac` and has a conjugate in class `P`, then `φ` is
nonerasing. -/
theorem isNonerasingMorphism_of_expand_eq_gamma_pow {φ : WordMorphism TernaryAlphabet} {k : ℕ}
    (hab : φ.expand [.a, .b] = (gammaMorphism.pow k).expand [.a, .b])
    (hac : φ.expand [.a, .c] = (gammaMorphism.pow k).expand [.a, .c])
    (hP : HasConjugateInClassP φ) :
    IsNonerasingMorphism φ := by
  rcases length_pos_of_expand_eq_gamma_pow hab hac hP with ⟨ha, hb, hc⟩
  rw [isNonerasingMorphism_iff]
  intro x
  cases x
  · exact List.ne_nil_of_length_pos (by omega)
  · exact List.ne_nil_of_length_pos (by omega)
  · exact List.ne_nil_of_length_pos (by omega)

private lemma eq_id_of_expand_eq_id_of_length_pos {φ : WordMorphism TernaryAlphabet}
    (hab : φ.expand [.a, .b] = [.a, .b])
    (hac : φ.expand [.a, .c] = [.a, .c])
    (ha : 1 ≤ (φ.mapLetter .a).length)
    (hb : 1 ≤ (φ.mapLetter .b).length) :
    φ = WordMorphism.id := by
  simp only [WordMorphism.expand_cons, WordMorphism.expand_nil, List.append_nil] at hab hac
  have hlab := congrArg List.length hab
  have hlac := congrArg List.length hac
  simp only [List.length_append, List.length_cons, List.length_nil] at hlab hlac
  have ha1 : (φ.mapLetter .a).length = 1 := by omega
  have hb1 : (φ.mapLetter .b).length = 1 := by omega
  have hc1 : (φ.mapLetter .c).length = 1 := by omega
  rcases List.length_eq_one_iff.1 ha1 with ⟨xa, hxa⟩
  rcases List.length_eq_one_iff.1 hb1 with ⟨xb, hxb⟩
  rcases List.length_eq_one_iff.1 hc1 with ⟨xc, hxc⟩
  rw [hxa, hxb] at hab
  rw [hxa, hxc] at hac
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hab hac
  rcases hab with ⟨rfl, rfl⟩
  rcases hac with ⟨_, rfl⟩
  exact WordMorphism.ext (funext fun x ↦ by cases x <;> simp [hxa, hxb, hxc])

/-- If `φ ≠ Id` agrees with `γ^k` on `ab` and `ac` and has a conjugate in class `P`, then
`1 ≤ k` (`article.tex:893`). -/
theorem one_le_of_expand_eq_gamma_pow {φ : WordMorphism TernaryAlphabet} {k : ℕ}
    (hab : φ.expand [.a, .b] = (gammaMorphism.pow k).expand [.a, .b])
    (hac : φ.expand [.a, .c] = (gammaMorphism.pow k).expand [.a, .c])
    (hne : φ ≠ WordMorphism.id)
    (hP : HasConjugateInClassP φ) :
    1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  rcases length_pos_of_expand_eq_gamma_pow hab hac hP with ⟨ha, hb, _⟩
  simp only [WordMorphism.pow_zero, WordMorphism.expand_id] at hab hac
  exact hne (eq_id_of_expand_eq_id_of_length_pos hab hac ha hb)

/-- The erasing morphism `stabK0ErasingMorphism : a ↦ ε, b ↦ ab, c ↦ ac` satisfies
`φ₀ ∘ π = γ^0 ∘ π` (`article.tex:680`; see `README.md`, `## Formalization Notes`). -/
theorem compLeft_pi_stabK0ErasingMorphism :
    HeteroWordMorphism.compLeft stabK0ErasingMorphism piMorphism =
      HeteroWordMorphism.compLeft (gammaMorphism.pow 0) piMorphism :=
  HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp)

/-- `stabK0ErasingMorphism` belongs to `Stab(x_γ)` (`article.tex:680`; see `README.md`,
`## Formalization Notes`). -/
theorem memStabilizer_xGamma_stabK0ErasingMorphism :
    MemStabilizer xGamma stabK0ErasingMorphism :=
  (memStabilizer_xGamma_iff_exists_pow_gamma stabK0ErasingMorphism).2
    ⟨0, compLeft_pi_stabK0ErasingMorphism⟩

/-- `stabK0ErasingMorphism` is not the identity morphism (`article.tex:680`; see `README.md`,
`## Formalization Notes`). -/
theorem stabK0ErasingMorphism_ne_id : stabK0ErasingMorphism ≠ WordMorphism.id := by
  intro h
  have ha := congrArg (fun φ : WordMorphism TernaryAlphabet ↦ φ.mapLetter .a) h
  simp at ha

/-- Disproof of the literal remark at `article.tex:680` (*"If `k = 0`, then `φ` is the identity
morphism"*), witnessed by `stabK0ErasingMorphism` (see `README.md`, `## Formalization Notes`). -/
theorem not_forall_eq_id_of_compLeft_pi_eq_gamma_pow_zero :
    ¬ ∀ φ : WordMorphism TernaryAlphabet,
        HeteroWordMorphism.compLeft φ piMorphism =
          HeteroWordMorphism.compLeft (gammaMorphism.pow 0) piMorphism →
        φ = WordMorphism.id :=
  fun h ↦ stabK0ErasingMorphism_ne_id (h stabK0ErasingMorphism compLeft_pi_stabK0ErasingMorphism)

/-- Non-vacuity witness for the `k = 0` stabilizer locus: `WordMorphism.id` satisfies
`Id ∘ π = γ^0 ∘ π` and belongs to `Stab(x_γ)`. -/
theorem nonvacuous_compLeft_pi_eq_gamma_pow_zero :
    ∃ φ : WordMorphism TernaryAlphabet,
      HeteroWordMorphism.compLeft φ piMorphism =
        HeteroWordMorphism.compLeft (gammaMorphism.pow 0) piMorphism ∧
      MemStabilizer xGamma φ ∧ φ = WordMorphism.id :=
  ⟨WordMorphism.id, HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp),
    (memStabilizer_xGamma_iff_exists_pow_gamma WordMorphism.id).2
      ⟨0, HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp)⟩,
    rfl⟩

/-- `stabK0ErasingMorphism` does not have a conjugate in class `P`, so Proposition 19 and
Theorem 10 are unaffected by the `k = 0` erasing morphism (`article.tex:680`, `893`). -/
theorem not_hasConjugateInClassP_stabK0ErasingMorphism :
    ¬ HasConjugateInClassP stabK0ErasingMorphism := by
  intro hP
  have hab : stabK0ErasingMorphism.expand [.a, .b] = (gammaMorphism.pow 0).expand [.a, .b] := by
    simp
  have hac : stabK0ErasingMorphism.expand [.a, .c] = (gammaMorphism.pow 0).expand [.a, .c] := by
    simp
  have ha := (length_pos_of_expand_eq_gamma_pow hab hac hP).1
  simp at ha

/-- Sharp repaired classification of the `k = 0` stabilizer morphisms (`article.tex:680`; see
`README.md`, `## Formalization Notes`): `φ ∘ π = γ^0 ∘ π` holds if and only if `φ = Id` or
`φ = stabK0ErasingMorphism`. -/
theorem compLeft_pi_eq_gamma_pow_zero_iff (φ : WordMorphism TernaryAlphabet) :
    HeteroWordMorphism.compLeft φ piMorphism =
        HeteroWordMorphism.compLeft (gammaMorphism.pow 0) piMorphism ↔
      φ = WordMorphism.id ∨ φ = stabK0ErasingMorphism := by
  constructor
  · intro h
    have hac : φ.mapLetter .a ++ φ.mapLetter .c = [.a, .c] := by
      have h1 := congrArg (fun π ↦ π.mapLetter .x) h
      simpa using h1
    have hab : φ.mapLetter .a ++ φ.mapLetter .b = [.a, .b] := by
      have h1 := congrArg (fun π ↦ π.mapLetter .y) h
      simpa using h1
    rcases ha : φ.mapLetter .a with _ | ⟨x₁, _ | ⟨x₂, t⟩⟩
    · rw [ha] at hac hab
      simp only [List.nil_append] at hac hab
      right
      exact WordMorphism.ext (funext fun x ↦ by cases x <;> simp [ha, hab, hac])
    · rw [ha] at hac hab
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hac hab
      rcases hac with ⟨rfl, hc⟩
      rcases hab with ⟨_, hb⟩
      left
      exact WordMorphism.ext (funext fun x ↦ by cases x <;> simp [ha, hb, hc])
    · rw [ha] at hac hab
      simp only [List.cons_append, List.cons.injEq] at hac hab
      exact absurd (hac.2.1.symm.trans hab.2.1) (by decide)
  · rintro (rfl | rfl)
    · exact HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp)
    · exact compLeft_pi_stabK0ErasingMorphism

/-! ### 4. The `k = 1` Stabilizer Morphisms `γ₀, γ₁, γ₂, γ₃` (`article.tex:681-707`, `895-897`) -/

/-- `γ₀` does not have a conjugate in class `P` (`article.tex:895-897`). -/
theorem not_hasConjugateInClassP_gamma0 : ¬ HasConjugateInClassP gamma0Morphism := by
  intro hP
  have hab : gamma0Morphism.expand [.a, .b] = (gammaMorphism.pow 1).expand [.a, .b] := by
    simp [WordMorphism.pow_one]
  have hac : gamma0Morphism.expand [.a, .c] = (gammaMorphism.pow 1).expand [.a, .c] := by
    simp [WordMorphism.pow_one]
  have ha := (length_pos_of_expand_eq_gamma_pow hab hac hP).1
  simp at ha

/-- `γ₁` does not have a conjugate in class `P` (`article.tex:895-897`). -/
theorem not_hasConjugateInClassP_gamma1 : ¬ HasConjugateInClassP gamma1Morphism := by
  rw [hasConjugateInClassP_iff]
  rintro ⟨φ', hconj, hP⟩
  have ha_p : [.a] <+: gamma1Morphism.mapLetter .a := ⟨[], by simp⟩
  have ha_s : [.a] <:+ gamma1Morphism.mapLetter .a := ⟨[], by simp⟩
  have hb_p : [.c] <+: gamma1Morphism.mapLetter .b := ⟨[.a, .c, .a, .b], by simp⟩
  have hb_s : [.b] <:+ gamma1Morphism.mapLetter .b := ⟨[.c, .a, .c, .a], by simp⟩
  have hEq : φ' = gamma1Morphism :=
    eq_of_areConjugateMorphisms_of_distinct_ends hconj ha_p hb_p (by decide)
      ha_s hb_s (by decide)
  subst hEq
  have hpal :=
    palindrome_mapLetter_of_isInClassP_of_distinct_prefix hP ha_p hb_p (by decide) .c
  rw [gamma1Morphism_mapLetter_c, List.Palindrome.iff_reverse_eq] at hpal
  exact absurd hpal (by decide)

private lemma not_isInClassP_gamma2 : ¬ IsInClassP gamma2Morphism := by
  rw [isInClassP_iff]
  rintro ⟨p, _, hq⟩
  rcases hq .a with ⟨qa, hqa, hφa⟩
  rcases hq .b with ⟨qb, hqb, hφb⟩
  rcases hq .c with ⟨qc, _, hφc⟩
  rw [gamma2Morphism_mapLetter_a] at hφa
  rw [gamma2Morphism_mapLetter_b] at hφb
  rw [gamma2Morphism_mapLetter_c] at hφc
  rcases p with _ | ⟨x₁, _ | ⟨x₂, p'⟩⟩
  · simp only [List.nil_append] at hφa
    rw [← hφa, List.Palindrome.iff_reverse_eq] at hqa
    exact absurd hqa (by decide)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hφa hφb
    rcases hφb with ⟨_, hqb_eq⟩
    rw [← hqb_eq, List.Palindrome.iff_reverse_eq] at hqb
    exact absurd hqb (by decide)
  · simp only [List.cons_append, List.cons.injEq] at hφa hφc
    exact absurd (hφa.2.1.trans hφc.2.1.symm) (by decide)

/-- `γ₂` does not have a conjugate in class `P` (`article.tex:895-897`). -/
theorem not_hasConjugateInClassP_gamma2 : ¬ HasConjugateInClassP gamma2Morphism := by
  rw [hasConjugateInClassP_iff]
  rintro ⟨φ', hconj, hP⟩
  rcases areConjugateMorphisms_iff.1 hconj with hR | hL
  · rcases isRightConjugateMorphism_iff.1 hR with ⟨w, hw⟩
    cases w with
    | nil =>
      have hEq : φ' = gamma2Morphism :=
        WordMorphism.ext (funext fun x ↦ by simpa using (hw x).symm)
      subst hEq
      exact not_isInClassP_gamma2 hP
    | cons d w' =>
      have hwa := hw .a
      have hwb := hw .b
      have hwc := hw .c
      rw [gamma2Morphism_mapLetter_a] at hwa
      rw [gamma2Morphism_mapLetter_b] at hwb
      rw [gamma2Morphism_mapLetter_c] at hwc
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hwa hwb hwc
      rcases hwa with ⟨rfl, hwa'⟩
      rcases hwb with ⟨_, hwb'⟩
      rcases hwc with ⟨_, hwc'⟩
      cases w' with
      | nil =>
        simp only [List.nil_append] at hwa' hwc'
        have hp_a : [.c] <+: φ'.mapLetter .a := ⟨[.a], hwa'⟩
        have hp_c : [.b] <+: φ'.mapLetter .c := ⟨[.a], hwc'⟩
        have hpal :=
          palindrome_mapLetter_of_isInClassP_of_distinct_prefix hP hp_a hp_c (by decide) .a
        rw [← hwa', List.Palindrome.iff_reverse_eq] at hpal
        exact absurd hpal (by decide)
      | cons d' w'' =>
        simp only [List.cons_append, List.cons.injEq] at hwa' hwc'
        exact absurd (hwa'.1.trans hwc'.1.symm) (by decide)
  · rcases isRightConjugateMorphism_iff.1 hL with ⟨w, hw⟩
    have ha_s : [.c] <:+ gamma2Morphism.mapLetter .a := ⟨[.a], by simp⟩
    have hb_s : [.b] <:+ gamma2Morphism.mapLetter .b := ⟨[.a, .c, .a], by simp⟩
    have hw0 : w = [] :=
      eq_nil_of_left_conj_distinct_suffix ha_s hb_s (by decide) (hw .a).symm (hw .b).symm
    subst hw0
    have hEq : φ' = gamma2Morphism :=
      WordMorphism.ext (funext fun x ↦ by simpa using hw x)
    subst hEq
    exact not_isInClassP_gamma2 hP

/-- `γ₃ = γ` does not have a conjugate in class `P` (`article.tex:895-897`). -/
theorem not_hasConjugateInClassP_gamma3 : ¬ HasConjugateInClassP gamma3Morphism := by
  rw [gamma3Morphism_def, ← WordMorphism.pow_one gammaMorphism]
  exact not_hasConjugateInClassP_gamma_pow 1 (le_refl 1)

/-- Classification of the `k = 1` stabilizer morphisms (`article.tex:681-707`):
every morphism `φ` with `φ ∘ π = γ^1 ∘ π` is one of `γ₀, γ₁, γ₂, γ₃`. -/
theorem eq_gamma0_or_gamma1_or_gamma2_or_gamma3_of_pow_one {φ : WordMorphism TernaryAlphabet}
    (h : HeteroWordMorphism.compLeft φ piMorphism =
      HeteroWordMorphism.compLeft (gammaMorphism.pow 1) piMorphism) :
    φ = gamma0Morphism ∨ φ = gamma1Morphism ∨ φ = gamma2Morphism ∨ φ = gamma3Morphism := by
  have hac : φ.mapLetter .a ++ φ.mapLetter .c = [.a, .c, .a, .b] := by
    have h1 := congrArg (fun π ↦ π.mapLetter .x) h
    simpa [WordMorphism.pow_one] using h1
  have hab : φ.mapLetter .a ++ φ.mapLetter .b = [.a, .c, .a, .c, .a, .b] := by
    have h1 := congrArg (fun π ↦ π.mapLetter .y) h
    simpa [WordMorphism.pow_one] using h1
  rcases ha : φ.mapLetter .a with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, t⟩⟩⟩⟩
  · rw [ha] at hac hab
    simp only [List.nil_append] at hac hab
    left
    exact WordMorphism.ext (funext fun x ↦ by cases x <;> simp [ha, hab, hac])
  · rw [ha] at hac hab
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hac hab
    rcases hac with ⟨rfl, hc⟩
    rcases hab with ⟨_, hb⟩
    right; left
    exact WordMorphism.ext (funext fun x ↦ by cases x <;> simp [ha, hb, hc])
  · rw [ha] at hac hab
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hac hab
    rcases hac with ⟨rfl, rfl, hc⟩
    rcases hab with ⟨_, _, hb⟩
    right; right; left
    exact WordMorphism.ext (funext fun x ↦ by cases x <;> simp [ha, hb, hc])
  · rw [ha] at hac hab
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hac hab
    rcases hac with ⟨rfl, rfl, rfl, hc⟩
    rcases hab with ⟨_, _, _, hb⟩
    right; right; right
    exact WordMorphism.ext (funext fun x ↦ by cases x <;> simp [gamma3Morphism_def, ha, hb, hc])
  · rw [ha] at hac hab
    simp only [List.cons_append, List.cons.injEq] at hac hab
    exact absurd (hac.2.2.2.1.symm.trans hab.2.2.2.1) (by decide)

/-- No `k = 1` stabilizer morphism has a conjugate in class `P` (`article.tex:895-897`). -/
theorem not_hasConjugateInClassP_of_pow_one {φ : WordMorphism TernaryAlphabet}
    (h : HeteroWordMorphism.compLeft φ piMorphism =
      HeteroWordMorphism.compLeft (gammaMorphism.pow 1) piMorphism) :
    ¬ HasConjugateInClassP φ := by
  rcases eq_gamma0_or_gamma1_or_gamma2_or_gamma3_of_pow_one h with rfl | rfl | rfl | rfl
  · exact not_hasConjugateInClassP_gamma0
  · exact not_hasConjugateInClassP_gamma1
  · exact not_hasConjugateInClassP_gamma2
  · exact not_hasConjugateInClassP_gamma3

/-! ### 5. The Odd-Length Stabilizer Case (`article.tex:884-953`) -/

private lemma getElem_piMorphism_expand_eq_a_iff (w : List BinaryAlphabet) (i : ℕ)
    (hi : i < (piMorphism.expand w).length) :
    (piMorphism.expand w)[i] = .a ↔ i % 2 = 0 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    rcases i with _ | _ | i
    · cases b <;> simp [HeteroWordMorphism.expand_cons]
    · cases b <;> simp [HeteroWordMorphism.expand_cons]
    · have hi' : i < (piMorphism.expand w).length := by
        cases b <;> simp [HeteroWordMorphism.expand_cons] at hi <;> omega
      have hget : (piMorphism.expand (b :: w))[i + 1 + 1] = (piMorphism.expand w)[i] := by
        cases b <;> simp [HeteroWordMorphism.expand_cons]
      rw [hget, ih i hi', show (i + 1 + 1) % 2 = i % 2 by omega]

private lemma singleton_prefix_of_getElem {α : Type u} {l : List α} (hl : 0 < l.length) :
    [l[0]] <+: l := by
  cases l with
  | nil => simp at hl
  | cons x t => exact ⟨t, rfl⟩

private lemma singleton_suffix_of_getElem {α : Type u} {l : List α} (hl : 0 < l.length) :
    [l[l.length - 1]'(by omega)] <:+ l := by
  rcases l.eq_nil_or_concat with rfl | ⟨t, x, rfl⟩
  · simp at hl
  · refine ⟨t, ?_⟩
    simp [List.concat_eq_append]

/-- Odd-length case of **Proposition 19** (`article.tex:884-953`):
if `φ ∈ Stab(x_γ)`, `φ ≠ Id`, and `|φ(a)|` is odd, then `φ` does not have a conjugate in class `P`.
-/
theorem not_hasConjugateInClassP_of_memStabilizer_xGamma_odd
    {φ : WordMorphism TernaryAlphabet} (hφ : MemStabilizer xGamma φ) (hne : φ ≠ WordMorphism.id)
    (hodd : (φ.mapLetter .a).length % 2 = 1) :
    ¬ HasConjugateInClassP φ := by
  rcases (memStabilizer_xGamma_iff_exists_pow_gamma φ).1 hφ with ⟨k, hk⟩
  have hpar := odd_or_even_length_of_memStabilizer_xGamma hφ
  have hodd_all : (φ.mapLetter .a).length % 2 = 1 ∧ (φ.mapLetter .b).length % 2 = 1 ∧
      (φ.mapLetter .c).length % 2 = 1 := by
    rcases hpar with h1 | h0
    · exact h1
    · omega
  have hab : φ.expand [.a, .b] = (gammaMorphism.pow k).expand [.a, .b] := by
    have h1 := congrArg (fun π ↦ π.mapLetter .y) hk
    simpa using h1
  have hac : φ.expand [.a, .c] = (gammaMorphism.pow k).expand [.a, .c] := by
    have h1 := congrArg (fun π ↦ π.mapLetter .x) hk
    simpa using h1
  rcases k with _ | _ | m
  · intro _
    simp only [WordMorphism.pow_zero, WordMorphism.expand_id] at hab hac
    exact hne (eq_id_of_expand_eq_id_of_length_pos hab hac (by omega) (by omega))
  · exact not_hasConjugateInClassP_of_pow_one hk
  · intro hP
    have hab_eq : φ.mapLetter .a ++ φ.mapLetter .b =
        piMorphism.expand ((muMorphism.pow (m + 2)).mapLetter .y) := by
      have h1 : (gammaMorphism.pow (m + 2)).expand [.a, .b] =
          piMorphism.expand ((muMorphism.pow (m + 2)).mapLetter .y) := by
        have h2 := congrArg (fun π ↦ π.mapLetter .y)
          (gamma_pow_compLeft_pi_eq_pi_compRight_mu_pow (m + 2))
        simpa using h2
      simpa [WordMorphism.expand_cons, WordMorphism.expand_nil] using hab.trans h1
    set z := (muMorphism.pow (m + 2)).mapLetter .y
    have ha_pos : 0 < (φ.mapLetter .a).length := by omega
    have hb_pos : 0 < (φ.mapLetter .b).length := by omega
    have hlen_pi : (piMorphism.expand z).length =
        (φ.mapLetter .a).length + (φ.mapLetter .b).length := by
      rw [← hab_eq, List.length_append]
    have ha0 : (φ.mapLetter .a)[0] = .a := by
      have hlt : 0 < (piMorphism.expand z).length := by omega
      have hget : (φ.mapLetter .a)[0] = (piMorphism.expand z)[0] := by
        have h : (φ.mapLetter .a ++ φ.mapLetter .b)[0]'(by rw [hab_eq]; exact hlt) =
            (φ.mapLetter .a)[0] := List.getElem_append_left ha_pos
        simpa [hab_eq] using h.symm
      rw [hget, getElem_piMorphism_expand_eq_a_iff z 0 hlt]
    have ha_last : (φ.mapLetter .a)[(φ.mapLetter .a).length - 1]'(by omega) = .a := by
      have hlt_a : (φ.mapLetter .a).length - 1 < (φ.mapLetter .a).length := by omega
      have hlt : (φ.mapLetter .a).length - 1 < (piMorphism.expand z).length := by omega
      have hget : (φ.mapLetter .a)[(φ.mapLetter .a).length - 1]'hlt_a =
          (piMorphism.expand z)[(φ.mapLetter .a).length - 1]'hlt := by
        have h : (φ.mapLetter .a ++ φ.mapLetter .b)[(φ.mapLetter .a).length - 1]'(by
              rw [hab_eq]; exact hlt) =
            (φ.mapLetter .a)[(φ.mapLetter .a).length - 1]'hlt_a :=
          List.getElem_append_left hlt_a
        simpa [hab_eq] using h.symm
      rw [hget, getElem_piMorphism_expand_eq_a_iff z ((φ.mapLetter .a).length - 1) hlt]
      omega
    have hb0_ne : (φ.mapLetter .b)[0] ≠ .a := by
      have hlt : (φ.mapLetter .a).length < (piMorphism.expand z).length := by omega
      have hget : (φ.mapLetter .b)[0] = (piMorphism.expand z)[(φ.mapLetter .a).length]'hlt := by
        have h : (φ.mapLetter .a ++ φ.mapLetter .b)[(φ.mapLetter .a).length]'(by
              rw [hab_eq]; exact hlt) =
            (φ.mapLetter .b)[(φ.mapLetter .a).length - (φ.mapLetter .a).length]'(by omega) :=
          List.getElem_append_right (le_refl (φ.mapLetter .a).length)
        simpa [hab_eq] using h.symm
      rw [hget, ne_eq, getElem_piMorphism_expand_eq_a_iff z (φ.mapLetter .a).length hlt]
      omega
    have hb_last_ne : (φ.mapLetter .b)[(φ.mapLetter .b).length - 1]'(by omega) ≠ .a := by
      have hlt : (piMorphism.expand z).length - 1 < (piMorphism.expand z).length := by omega
      have hle : (φ.mapLetter .a).length ≤ (piMorphism.expand z).length - 1 := by omega
      have hsub : (piMorphism.expand z).length - 1 - (φ.mapLetter .a).length =
          (φ.mapLetter .b).length - 1 := by omega
      have hget : (φ.mapLetter .b)[(φ.mapLetter .b).length - 1]'(by omega) =
          (piMorphism.expand z)[(piMorphism.expand z).length - 1]'hlt := by
        have h : (φ.mapLetter .a ++ φ.mapLetter .b)[(piMorphism.expand z).length - 1]'(by
              rw [hab_eq]; exact hlt) =
            (φ.mapLetter .b)[(piMorphism.expand z).length - 1 - (φ.mapLetter .a).length]'(by
              omega) :=
          List.getElem_append_right hle
        simpa [hab_eq, hsub] using h.symm
      rw [hget, ne_eq, getElem_piMorphism_expand_eq_a_iff z ((piMorphism.expand z).length - 1) hlt]
      omega
    have ha_p : [.a] <+: φ.mapLetter .a := by
      simpa [ha0] using singleton_prefix_of_getElem ha_pos
    have ha_s : [.a] <:+ φ.mapLetter .a := by
      simpa [ha_last] using singleton_suffix_of_getElem ha_pos
    have hb_p : [(φ.mapLetter .b)[0]] <+: φ.mapLetter .b := singleton_prefix_of_getElem hb_pos
    have hb_s : [(φ.mapLetter .b)[(φ.mapLetter .b).length - 1]'(by omega)] <:+ φ.mapLetter .b :=
      singleton_suffix_of_getElem hb_pos
    rcases hasConjugateInClassP_iff.1 hP with ⟨φ', hconj, hclass⟩
    have hEq : φ' = φ :=
      eq_of_areConjugateMorphisms_of_distinct_ends hconj ha_p hb_p hb0_ne.symm
        ha_s hb_s hb_last_ne.symm
    rw [hEq] at hclass
    have hpal :=
      palindrome_mapLetter_of_isInClassP_of_distinct_prefix hclass ha_p hb_p hb0_ne.symm
    let a₀ : ℕ := (φ.mapLetter .a).length - 1
    have hsym_ab : HasPointOfSymmetry ((gammaMorphism.pow (m + 2)).expand [.a, .b]) a₀ := by
      rw [← hab, hasPointOfSymmetry_iff_exists_palindromes]
      refine ⟨φ.mapLetter .a, φ.mapLetter .b, hpal .a, hpal .b, by omega, ?_⟩
      simp [WordMorphism.expand_cons]
    have hsym_ac : HasPointOfSymmetry ((gammaMorphism.pow (m + 2)).expand [.a, .c]) a₀ := by
      rw [← hac, hasPointOfSymmetry_iff_exists_palindromes]
      refine ⟨φ.mapLetter .a, φ.mapLetter .c, hpal .a, hpal .c, by omega, ?_⟩
      simp [WordMorphism.expand_cons]
    have h1 : a₀ = (pWord m).length + 5 := unique_pointOfSymmetry_gamma_pow_ab m hsym_ab
    have h2 : a₀ = 2 := unique_pointOfSymmetry_gamma_pow_ac (m + 1) hsym_ac
    omega

end Papers.arxiv_1307_1589
