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

/-!
# Palindromicity of the Fixed Point `x_γ` (§3.1 and Lemma 17 Formulas)

Formalizes Section 3.1 ("`x_γ` is palindromic", Lemmas 11 and 12) and the word expansion and
symmetry formulas of Lemma 17 from Sébastien Labbé, *"A
counterexample to a question of Hof, Knill and Simon"* (`arXiv:1307.1589v1`, *Electron. J.
Combin.* 21(3) (2014), #P3.11).

## Main results

* Concrete values and structural properties of `pWord` (`article.tex:482-484`, `542-548`):
  `pWord_one`, `pWord_two`, `pWord_succ_eq_baca_append_expand`, `pWord_ne_nil`,
  `head_pWord_eq_b`, `getLast_pWord_eq_b`, `length_pWord_pos`, `length_pWord_ge`,
  `length_pWord_strictMono`.
* **Lemma 11** (`article.tex:491-526`):
  - (i) `pWord_succ_eq_pPrevAca`, `pWord_add_two_eq`:
    `p_{k+1} = p_k aca p_{k-1} aca p_k`.
  - (ii) `reverse_pWord`, `palindrome_pWord`:
    `p_k` is a palindrome for every `k ≥ 0`.
  - (iii) `not_palindrome_pPrevAca_append_pWord`, `not_palindrome_pWord_aca_pWord_succ`:
    `p_{k-1} aca p_k` is not a palindrome for any `k ≥ 0`.
* **Lemma 17 word formulas and symmetry** (`article.tex:816-846`):
  `gamma_pow_ac_eq`, `gamma_pow_ab_eq`, `isSymmetricWord_gamma_pow_ac`,
  `isSymmetricWord_gamma_pow_ab`.
* **Lemma 12 and primitivity of `γ`** (`article.tex:466`, `528-540`):
  `aca_append_pWord_isPrefix_iterWord`, `pWord_mem_oneSidedWordFactors_xGamma`,
  `isPalindromicInfiniteWord_xGamma`, `isPrimitiveMorphism_gammaMorphism`.
-/

public section

namespace Papers.arxiv_1307_1589

/-! ### 1. Basic Properties and Initial Terms of `(p_k)_{k ≥ 0}` (`article.tex:474-489`) -/

/-- `p_1 = bacacab` (`article.tex:482`). -/
theorem pWord_one :
    pWord 1 = [.b, .a, .c, .a, .c, .a, .b] := by
  simp [pWord_succ, pWord_zero]

/-- `p_2 = bacacabacabacabacacab` (`article.tex:482`). -/
theorem pWord_two :
    pWord 2 =
      [.b, .a, .c, .a, .c, .a, .b, .a, .c, .a, .b, .a, .c, .a, .b, .a, .c, .a, .c, .a, .b] := by
  simp [pWord_succ]

/-- Prepending the non-palindromic prefix `baca = γ(ca)` to `γ(p_k)` gives `p_{k+1}`
(`article.tex:480`, `544-546`). -/
theorem pWord_succ_eq_baca_append_expand (k : ℕ) :
    pWord (k + 1) = [.b, .a, .c, .a] ++ gammaMorphism.expand (pWord k) := by
  simp [pWord_succ]

/-- The prefix `baca` prepended to `γ(p_k)` in `pWord_succ_eq_baca_append_expand` is not a
palindrome (`article.tex:545`). -/
theorem not_palindrome_baca :
    ¬ ([.b, .a, .c, .a] : List TernaryAlphabet).Palindrome := by
  rw [List.Palindrome.iff_reverse_eq]
  decide

/-- Every word `p_k` starts with the letter `b` (`article.tex:484`). -/
theorem b_isPrefix_pWord (k : ℕ) :
    [.b] <+: pWord k := by
  induction k with
  | zero =>
    rw [pWord_zero]
  | succ k _ =>
    rw [pWord_succ_eq_baca_append_expand]
    exact ⟨[.a, .c, .a] ++ gammaMorphism.expand (pWord k), rfl⟩

/-- Every `p_k` is nonempty (`article.tex:484`). -/
theorem pWord_ne_nil (k : ℕ) :
    pWord k ≠ [] := by
  rcases b_isPrefix_pWord k with ⟨t, ht⟩
  intro hnil
  rw [hnil] at ht
  nomatch ht

/-- The first letter of `p_k` is `b` for every `k ≥ 0` (`article.tex:484`, `535`). -/
theorem head_pWord_eq_b (k : ℕ) :
    (pWord k).head (pWord_ne_nil k) = .b := by
  rcases b_isPrefix_pWord k with ⟨t, ht⟩
  have hcons : pWord k = .b :: t := by simpa using ht.symm
  simp [hcons]

/-- The length of `p_k` is positive for every `k ≥ 0`. -/
theorem length_pWord_pos (k : ℕ) :
    0 < (pWord k).length :=
  List.length_pos_of_ne_nil (pWord_ne_nil k)

/-! ### 2. Lemma 11: Recursive Decomposition and Palindromicity of `p_k` (`article.tex:491-526`) -/

private lemma expand_ca_append_pPrevAca (k : ℕ) :
    gammaMorphism.expand ([.c, .a] ++ pPrevAca k) =
      pPrevAca (k + 1) ++ gammaMorphism.expand [.c, .a] := by
  cases k with
  | zero =>
    simp
  | succ m =>
    calc
      gammaMorphism.expand ([.c, .a] ++ pPrevAca (m + 1))
          = gammaMorphism.expand (([.c, .a] ++ pWord m) ++ [.a, .c, .a]) := by
            simp [pPrevAca_succ]
      _ = gammaMorphism.expand ([.c, .a] ++ pWord m) ++ gammaMorphism.expand [.a, .c, .a] := by
            rw [WordMorphism.expand_append]
      _ = pWord (m + 1) ++ [.a, .c, .a] ++ gammaMorphism.expand [.c, .a] := by
            rw [← pWord_succ]
            simp
      _ = pPrevAca (m + 2) ++ gammaMorphism.expand [.c, .a] := by
            rw [pPrevAca_succ]

/-- **Lemma 11(i)** (`article.tex:494`, `501-513`):
For every `k ≥ 0`, `p_{k+1} = p_k aca p_{k-1} aca p_k`, where `p_{k-1} aca` is represented by
`pPrevAca k` (`ca` for `k = 0` and `p_m ++ [a, c, a]` for `k = m + 1`). -/
theorem pWord_succ_eq_pPrevAca (k : ℕ) :
    pWord (k + 1) = pWord k ++ [.a, .c, .a] ++ pPrevAca k ++ pWord k := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have hdecomp :
        [.c, .a] ++ pWord (m + 1) =
          ([.c, .a] ++ pWord m) ++ [.a] ++ ([.c, .a] ++ pPrevAca m) ++ pWord m := by
      calc
        [.c, .a] ++ pWord (m + 1)
            = [.c, .a] ++ (pWord m ++ [.a, .c, .a] ++ pPrevAca m ++ pWord m) := by rw [ih]
        _ = ([.c, .a] ++ pWord m) ++ [.a] ++ ([.c, .a] ++ pPrevAca m) ++ pWord m := by
            simp [List.append_assoc]
    calc
      pWord (m + 2)
          = gammaMorphism.expand ([.c, .a] ++ pWord (m + 1)) := pWord_succ (m + 1)
      _ = gammaMorphism.expand
            (([.c, .a] ++ pWord m) ++ [.a] ++ ([.c, .a] ++ pPrevAca m) ++ pWord m) := by
            rw [hdecomp]
      _ = gammaMorphism.expand ([.c, .a] ++ pWord m) ++
            gammaMorphism.expand [.a] ++
            gammaMorphism.expand ([.c, .a] ++ pPrevAca m) ++
            gammaMorphism.expand (pWord m) := by
            simp only [WordMorphism.expand_append, List.append_assoc]
      _ = pWord (m + 1) ++ [.a, .c, .a] ++
            (pPrevAca (m + 1) ++ gammaMorphism.expand [.c, .a]) ++
            gammaMorphism.expand (pWord m) := by
            rw [← pWord_succ, expand_ca_append_pPrevAca]
            simp
      _ = pWord (m + 1) ++ [.a, .c, .a] ++ pPrevAca (m + 1) ++
            (gammaMorphism.expand [.c, .a] ++ gammaMorphism.expand (pWord m)) := by
            simp only [List.append_assoc]
      _ = pWord (m + 1) ++ [.a, .c, .a] ++ pPrevAca (m + 1) ++ pWord (m + 1) := by
            rw [← WordMorphism.expand_append, ← pWord_succ]

/-- **Lemma 11(i) for `k + 2`** (`article.tex:494`, `504-513`):
For every `k ≥ 0`, `p_{k+2} = p_{k+1} aca p_k aca p_{k+1}`. -/
theorem pWord_add_two_eq (k : ℕ) :
    pWord (k + 2) = pWord (k + 1) ++ [.a, .c, .a] ++ pWord k ++ [.a, .c, .a] ++ pWord (k + 1) := by
  simpa only [pPrevAca_succ, List.append_assoc] using pWord_succ_eq_pPrevAca (k + 1)

/-- Each `p_k` is a prefix of `p_{k+1}` (`article.tex:494`). -/
theorem pWord_isPrefix_succ (k : ℕ) :
    pWord k <+: pWord (k + 1) := by
  rw [pWord_succ_eq_pPrevAca]
  exact ⟨[.a, .c, .a] ++ pPrevAca k ++ pWord k, by simp [List.append_assoc]⟩

/-- Each `p_k` is a suffix of `p_{k+1}` (`article.tex:494`). -/
theorem pWord_isSuffix_succ (k : ℕ) :
    pWord k <:+ pWord (k + 1) := by
  rw [pWord_succ_eq_pPrevAca]
  exact ⟨pWord k ++ [.a, .c, .a] ++ pPrevAca k, rfl⟩

/-- The length of `p_{k+1}` is strictly greater than `|p_k|` (`article.tex:494`). -/
theorem length_pWord_lt_succ (k : ℕ) :
    (pWord k).length < (pWord (k + 1)).length := by
  rw [pWord_succ_eq_pPrevAca]
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hpos := length_pWord_pos k
  omega

/-- Lower bound `2k + 1 ≤ |p_k|` on the length of `p_k`. -/
theorem length_pWord_ge (k : ℕ) :
    2 * k + 1 ≤ (pWord k).length := by
  induction k with
  | zero =>
    simp [pWord_zero]
  | succ k ih =>
    rw [pWord_succ_eq_pPrevAca]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The sequence of lengths `k ↦ |p_k|` is strictly increasing. -/
theorem length_pWord_strictMono :
    StrictMono (fun k ↦ (pWord k).length) :=
  strictMono_nat_of_lt_succ length_pWord_lt_succ

private lemma reverse_aca :
    ([.a, .c, .a] : List TernaryAlphabet).reverse = [.a, .c, .a] := by
  rfl

private lemma palindrome_aca :
    ([.a, .c, .a] : List TernaryAlphabet).Palindrome := by
  rw [List.Palindrome.iff_reverse_eq]
  rfl

/-- Reversal invariance `(p_k).reverse = p_k` for all `k ≥ 0` (`article.tex:495`, `515-517`). -/
theorem reverse_pWord : ∀ k : ℕ, (pWord k).reverse = pWord k
  | 0 => by simp [pWord_zero]
  | 1 => by simp
  | k + 2 => by
    have ih1 := reverse_pWord (k + 1)
    have ih0 := reverse_pWord k
    rw [pWord_add_two_eq k]
    simp only [List.reverse_append, ih1, ih0, reverse_aca, List.append_assoc]

/-- **Lemma 11(ii)** (`article.tex:495`, `515-517`):
For every `k ≥ 0`, `p_k` is a palindrome. -/
theorem palindrome_pWord (k : ℕ) :
    (pWord k).Palindrome :=
  List.Palindrome.iff_reverse_eq.mpr (reverse_pWord k)

/-- The last letter of `p_k` is `b` for every `k ≥ 0`. -/
theorem getLast_pWord_eq_b (k : ℕ) :
    (pWord k).getLast (pWord_ne_nil k) = .b := by
  have hrev : (pWord k).getLast (pWord_ne_nil k) =
      (pWord k).reverse.head (by simpa using pWord_ne_nil k) :=
    List.getLast_eq_head_reverse (pWord_ne_nil k)
  rw [hrev]
  simp only [reverse_pWord, head_pWord_eq_b]

/-- **Lemma 11(iii) for `k ≥ 1`** (`article.tex:496`, `519-526`):
For every `k ≥ 0`, `p_k aca p_{k+1}` is not a palindrome. -/
theorem not_palindrome_pWord_aca_pWord_succ (k : ℕ) :
    ¬ (pWord k ++ [TernaryAlphabet.a, .c, .a] ++ pWord (k + 1)).Palindrome := by
  induction k with
  | zero =>
    rw [List.Palindrome.iff_reverse_eq]
    simp [pWord_zero]
  | succ m ih =>
    rw [List.Palindrome.iff_reverse_eq]
    intro hrev
    have hrev_lhs :
        (pWord (m + 1) ++ [TernaryAlphabet.a, .c, .a] ++ pWord (m + 2)).reverse =
          (pWord (m + 1) ++ [.a, .c, .a]) ++
            ((pWord m ++ [.a, .c, .a] ++ pWord (m + 1)) ++ ([.a, .c, .a] ++ pWord (m + 1))) := by
      rw [pWord_add_two_eq m]
      simp only [List.reverse_append, reverse_pWord, reverse_aca, List.append_assoc]
    have hrev_rhs :
        pWord (m + 1) ++ [TernaryAlphabet.a, .c, .a] ++ pWord (m + 2) =
          (pWord (m + 1) ++ [.a, .c, .a]) ++
            ((pWord (m + 1) ++ [.a, .c, .a] ++ pWord m) ++ ([.a, .c, .a] ++ pWord (m + 1))) := by
      rw [pWord_add_two_eq m]
      simp only [List.append_assoc]
    rw [hrev_lhs, hrev_rhs] at hrev
    have hmid1 := List.append_cancel_left hrev
    have hmid2 := List.append_cancel_right hmid1
    have hpal : (pWord m ++ [TernaryAlphabet.a, .c, .a] ++ pWord (m + 1)).Palindrome := by
      rw [List.Palindrome.iff_reverse_eq]
      calc
        (pWord m ++ [TernaryAlphabet.a, .c, .a] ++ pWord (m + 1)).reverse
            = pWord (m + 1) ++ [.a, .c, .a] ++ pWord m := by
              simp only [List.reverse_append, reverse_pWord, reverse_aca, List.append_assoc]
        _ = pWord m ++ [.a, .c, .a] ++ pWord (m + 1) := hmid2.symm
    exact ih hpal

/-- **Lemma 11(iii)** (`article.tex:496`, `519-526`):
For every `k ≥ 0`, `p_{k-1} aca p_k` (represented by `pPrevAca k ++ pWord k`) is not a
palindrome. -/
theorem not_palindrome_pPrevAca_append_pWord (k : ℕ) :
    ¬ (pPrevAca k ++ pWord k).Palindrome := by
  cases k with
  | zero =>
    rw [List.Palindrome.iff_reverse_eq]
    simp [pPrevAca_zero, pWord_zero]
  | succ m =>
    simpa only [pPrevAca_succ] using not_palindrome_pWord_aca_pWord_succ m

/-! ### 3. Lemma 17 Word Expansion and Symmetry Formulas (`article.tex:816-846`) -/

/-- **Lemma 17(ii) word expansion** (`article.tex:821-822`, `836-845`):
For every `k ≥ 0`, `γ^{k+1}(ac) = aca p_k`. -/
theorem gamma_pow_ac_eq (k : ℕ) :
    (gammaMorphism.pow (k + 1)).expand [.a, .c] = [.a, .c, .a] ++ pWord k := by
  induction k with
  | zero =>
    simp [WordMorphism.pow_one]
  | succ k ih =>
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, ih]
    have hsplit :
        ([.a, .c, .a] : List TernaryAlphabet) ++ pWord k = [.a] ++ ([.c, .a] ++ pWord k) := rfl
    rw [hsplit, WordMorphism.expand_append, ← pWord_succ]
    simp

/-- **Lemma 17(i) word expansion** (`article.tex:819-820`, `827-834`):
For every `k ≥ 0`, `γ^{k+2}(ab) = aca p_k aca p_{k+1}`. -/
theorem gamma_pow_ab_eq (k : ℕ) :
    (gammaMorphism.pow (k + 2)).expand [.a, .b] =
      [.a, .c, .a] ++ pWord k ++ [.a, .c, .a] ++ pWord (k + 1) := by
  induction k with
  | zero =>
    simp [WordMorphism.pow_succ]
  | succ k ih =>
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, ih]
    calc
      gammaMorphism.expand ([.a, .c, .a] ++ pWord k ++ [.a, .c, .a] ++ pWord (k + 1))
          = gammaMorphism.expand
              ([.a] ++ ([.c, .a] ++ pWord k) ++ [.a] ++ ([.c, .a] ++ pWord (k + 1))) := by
            simp [List.append_assoc]
      _ = gammaMorphism.expand [.a] ++ gammaMorphism.expand ([.c, .a] ++ pWord k) ++
            gammaMorphism.expand [.a] ++ gammaMorphism.expand ([.c, .a] ++ pWord (k + 1)) := by
            simp only [WordMorphism.expand_append, List.append_assoc]
      _ = [.a, .c, .a] ++ pWord (k + 1) ++ [.a, .c, .a] ++ pWord (k + 2) := by
            rw [← pWord_succ k, ← pWord_succ (k + 1)]
            simp

private lemma palindrome_aca_append_pWord_append_aca (k : ℕ) :
    ([TernaryAlphabet.a, .c, .a] ++ pWord k ++ [TernaryAlphabet.a, .c, .a]).Palindrome := by
  rw [List.Palindrome.iff_reverse_eq]
  simp only [List.reverse_append, reverse_pWord, reverse_aca, List.append_assoc]

/-- **Lemma 17(ii) symmetry** (`article.tex:821-822`):
For every `k ≥ 0`, `γ^{k+1}(ac)` is a symmetric word (product of the two palindromes `aca` and
`p_k`). -/
theorem isSymmetricWord_gamma_pow_ac (k : ℕ) :
    IsSymmetricWord ((gammaMorphism.pow (k + 1)).expand [.a, .c]) := by
  rw [isSymmetricWord_iff, gamma_pow_ac_eq]
  exact ⟨[.a, .c, .a], pWord k, palindrome_aca, palindrome_pWord k, rfl⟩

/-- **Lemma 17(i) symmetry** (`article.tex:819-820`):
For every `k ≥ 0`, `γ^{k+2}(ab)` is a symmetric word (product of the two palindromes `aca p_k aca`
and `p_{k+1}`). -/
theorem isSymmetricWord_gamma_pow_ab (k : ℕ) :
    IsSymmetricWord ((gammaMorphism.pow (k + 2)).expand [.a, .b]) := by
  rw [isSymmetricWord_iff, gamma_pow_ab_eq]
  exact ⟨[.a, .c, .a] ++ pWord k ++ [.a, .c, .a], pWord (k + 1),
    palindrome_aca_append_pWord_append_aca k, palindrome_pWord (k + 1), rfl⟩

/-! ### 4. Lemma 12: `x_γ` is Palindromic and `γ` is Primitive (`article.tex:466`, `528-540`) -/

/-- For every `k ≥ 0`, `aca p_k = γ^{k+1}(ac)` is a prefix of `γ^{k+2}(a)`
(`article.tex:533-539`). -/
theorem aca_append_pWord_isPrefix_iterWord (k : ℕ) :
    [.a, .c, .a] ++ pWord k <+: gammaMorphism.iterWord .a (k + 2) := by
  have hpref : ([.a, .c] : List TernaryAlphabet) <+: gammaMorphism.mapLetter .a := by
    rw [gammaMorphism_mapLetter_a]
    exact ⟨[.a], rfl⟩
  have hexp := (gammaMorphism.pow (k + 1)).expand_prefix_of_prefix hpref
  rw [gamma_pow_ac_eq k] at hexp
  have hiter :
      (gammaMorphism.pow (k + 1)).expand (gammaMorphism.mapLetter .a) =
        gammaMorphism.iterWord .a (k + 2) := by
    rw [WordMorphism.iterWord_eq_mapLetter_pow,
      WordMorphism.mapLetter_pow_succ_right gammaMorphism (k + 1) .a]
  rwa [hiter] at hexp

/-- Every palindrome `p_k` belongs to the factor language `L(x_γ)` (`article.tex:533-539`). -/
theorem pWord_mem_oneSidedWordFactors_xGamma (k : ℕ) :
    pWord k ∈ InfiniteWord.oneSidedWordFactors xGamma := by
  rw [xGamma_def, WordMorphism.mem_oneSidedWordFactors_fixedPoint_iff]
  rcases aca_append_pWord_isPrefix_iterWord k with ⟨t, ht⟩
  exact ⟨k + 2, [.a, .c, .a], t, by simpa only [List.append_assoc] using ht⟩

/-- **Lemma 12** (`article.tex:528-540`):
The right-infinite fixed point `x_γ` is palindromic. -/
theorem isPalindromicInfiniteWord_xGamma :
    IsPalindromicInfiniteWord xGamma := by
  rw [isPalindromicInfiniteWord_iff]
  intro n
  refine ⟨pWord n, pWord_mem_oneSidedWordFactors_xGamma n, ?_, palindrome_pWord n⟩
  have hlen := length_pWord_ge n
  omega

/-- The ternary morphism `γ : a ↦ aca, b ↦ cab, c ↦ b` is primitive (`article.tex:466`), witnessed
by `k = 2` where every letter of `{a, b, c}` occurs in `γ^2(a) = acabaca`, `γ^2(b) = bacacab`, and
`γ^2(c) = cab`. -/
theorem isPrimitiveMorphism_gammaMorphism :
    IsPrimitiveMorphism gammaMorphism := by
  rw [isPrimitiveMorphism_iff]
  refine ⟨2, by omega, ?_⟩
  intro s t
  cases s <;> cases t <;> simp [WordMorphism.pow_succ]

end Papers.arxiv_1307_1589
