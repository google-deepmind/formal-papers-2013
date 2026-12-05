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
# Symmetric Words, Points of Symmetry, and Class `P` (`arxiv-1307.1589`, §2.2–§2.3)

Formalizes the lemmas of Sections 2.2 and 2.3 of Sébastien Labbé, *"A counterexample to a question
of Hof, Knill and Simon"* (`arXiv:1307.1589v1`):

* **Lemma 5** (`\label{lem:basicpointofsymmetry}`, `article.tex:290-293`):
  `hasPointOfSymmetry_iff_exists_palindromes` and `isSymmetricWord_iff_exists_hasPointOfSymmetry`.
* **Lemma 6** (`\label{lem:conjugatesymmetric}`, `article.tex:295-299`):
  `hasPointOfSymmetry_of_conjugate_left` and `hasPointOfSymmetry_of_conjugate_right`.
* **Lemma 7** (`\label{lem:twopoints}`, `article.tex:301-315`):
  `hasBoundedPeriod_gcd_of_two_pointsOfSymmetry` and `not_isPrimitiveWord_of_two_pointsOfSymmetry`.
* **Mirror-image conjugacy & Lemma 8** (`article.tex:412-431`):
  `isRightConjugateMorphism_reverse_of_isInClassP`, `areConjugateMorphisms_reverse_of_isInClassP`,
  `isSymmetricWord_mapLetter_of_hasConjugateInClassP`,
  `exists_common_pointOfSymmetry_of_hasConjugateInClassP`, and
  `exists_nat_common_pointOfSymmetry_of_hasConjugateInClassP`.
-/

public section

namespace Papers.arxiv_1307_1589

universe u

/-! ### 1. Characterization of Points of Symmetry (Lemma 5) -/

private lemma add_sub_mod_of_le {a n i : ℕ} (ha : a < n) (hi : i ≤ a) :
    (a + n - i) % n = a - i := by
  have h1 : a + n - i = (a - i) + n := by omega
  have h2 : a - i < n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]

private lemma add_sub_mod_of_gt {a n i : ℕ} (hi1 : a < i) (hi2 : i < n) :
    (a + n - i) % n = a + n - i := by
  have h1 : a + n - i < n := by omega
  exact Nat.mod_eq_of_lt h1

/-- **Lemma 5** (`article.tex:290-293`):
A finite word `w` has a point of symmetry at `a` if and only if `w = p ++ q` for some palindromes
`p` and `q` such that `|p| = a + 1`. -/
theorem hasPointOfSymmetry_iff_exists_palindromes {α : Type u} (w : List α) (a : ℕ) :
    HasPointOfSymmetry w a ↔
      ∃ p q : List α, p.Palindrome ∧ q.Palindrome ∧ p.length = a + 1 ∧ w = p ++ q := by
  rw [hasPointOfSymmetry_iff]
  constructor
  · rintro ⟨ha, hsym⟩
    refine ⟨w.take (a + 1), w.drop (a + 1), ?_, ?_, ?_, (List.take_append_drop (a + 1) w).symm⟩
    · rw [List.palindrome_iff_forall_getElem]; intro i hi
      have hplen : (w.take (a + 1)).length = a + 1 := by rw [List.length_take]; omega
      have hi_le : i ≤ a := by omega
      rw [List.getElem_take, List.getElem_take]
      have hidx : (w.take (a + 1)).length - 1 - i = a - i := by omega
      simp only [hidx]; simpa [add_sub_mod_of_le ha hi_le] using (hsym i (by omega)).symm
    · rw [List.palindrome_iff_forall_getElem]; intro i hi
      have hqlen : (w.drop (a + 1)).length = w.length - (a + 1) := List.length_drop
      rw [List.getElem_drop, List.getElem_drop]
      have hj_lt : a + 1 + i < w.length := by omega
      have hj_gt : a < a + 1 + i := by omega
      have hidx : a + 1 + ((w.drop (a + 1)).length - 1 - i) = a + w.length - (a + 1 + i) := by
        omega
      simp only [hidx]; simpa [add_sub_mod_of_gt hj_gt hj_lt] using (hsym (a + 1 + i) hj_lt).symm
    · rw [List.length_take]; omega
  · rintro ⟨p, q, hp, hq, hplen, rfl⟩
    have ha : a < (p ++ q).length := by rw [List.length_append]; omega
    refine ⟨ha, fun i hi ↦ ?_⟩
    have hlen : (p ++ q).length = a + 1 + q.length := by rw [List.length_append, hplen]
    by_cases hi_le : i ≤ a
    · have hmod : (a + (p ++ q).length - i) % (p ++ q).length = a - i :=
        add_sub_mod_of_le ha hi_le
      have hi_p : i < p.length := by omega
      have hsub_p : (a + (p ++ q).length - i) % (p ++ q).length < p.length := by omega
      rw [List.getElem_append_left hsub_p, List.getElem_append_left hi_p]
      have hidx : p.length - 1 - i = (a + (p ++ q).length - i) % (p ++ q).length := by omega
      simpa [hidx] using (hp.getElem_eq_sub hi_p).symm
    · have hi_gt : a < i := by omega
      have hmod : (a + (p ++ q).length - i) % (p ++ q).length = a + (p ++ q).length - i :=
        add_sub_mod_of_gt hi_gt hi
      have hi_p : p.length ≤ i := by omega
      have hsub_p : p.length ≤ (a + (p ++ q).length - i) % (p ++ q).length := by omega
      rw [List.getElem_append_right hsub_p, List.getElem_append_right hi_p]
      have hi_q : i - p.length < q.length := by omega
      have hidx : q.length - 1 - (i - p.length) =
          (a + (p ++ q).length - i) % (p ++ q).length - p.length := by omega
      simpa [hidx] using (hq.getElem_eq_sub hi_q).symm

/-- Equivalence between `IsSymmetricWord w` and having a point of symmetry for a nonempty finite
word `w` (`article.tex:269-276`, Lemma 5). -/
theorem isSymmetricWord_iff_exists_hasPointOfSymmetry {α : Type u} {w : List α} (hw : w ≠ []) :
    IsSymmetricWord w ↔ ∃ a : ℕ, HasPointOfSymmetry w a := by
  rw [isSymmetricWord_iff]
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    by_cases hp_nil : p = []
    · subst hp_nil; simp only [List.nil_append] at hw ⊢
      have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hw
      refine ⟨q.length - 1, (hasPointOfSymmetry_iff_exists_palindromes q (q.length - 1)).2 ?_⟩
      exact ⟨q, [], hq, List.Palindrome.nil, by omega, by simp⟩
    · have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_nil
      refine ⟨p.length - 1,
        (hasPointOfSymmetry_iff_exists_palindromes (p ++ q) (p.length - 1)).2 ?_⟩
      exact ⟨p, q, hp, hq, by omega, rfl⟩
  · rintro ⟨a, ha⟩
    rcases (hasPointOfSymmetry_iff_exists_palindromes w a).1 ha with ⟨p, q, hp, hq, _, rfl⟩
    exact ⟨p, q, hp, hq, rfl⟩

/-! ### 2. Points of Symmetry of Conjugate Words (Lemma 6) -/

private lemma getElem_wordPow {α : Type u} (w : List α) (hw : 0 < w.length) (k i : ℕ)
    (hi : i < (wordPow w k).length) :
    (wordPow w k)[i] = w[i % w.length]'(Nat.mod_lt _ hw) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [wordPow_succ]
    by_cases hlt : i < w.length
    · rw [List.getElem_append_left hlt]; simp [Nat.mod_eq_of_lt hlt]
    · have hle : w.length ≤ i := by omega
      have hi' : i - w.length < (wordPow w k).length := by
        rw [wordPow_succ, List.length_append] at hi; omega
      rw [List.getElem_append_right hle, ih (i - w.length) hi']
      have hmod : (i - w.length) % w.length = i % w.length := by
        conv_rhs => rw [← Nat.sub_add_cancel hle, Nat.add_mod_right]
      simp [hmod]

private lemma append_wordPow_of_conj {α : Type u} {w w' u : List α}
    (hconj : u ++ w = w' ++ u) (k : ℕ) :
    u ++ wordPow w k = wordPow w' k ++ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ, wordPow_succ, ← List.append_assoc, hconj, List.append_assoc, ih,
      ← List.append_assoc]

private lemma getElem_mod_of_conj {α : Type u} {w w' u : List α}
    (hconj : u ++ w = w' ++ u) (hn : 0 < w.length) (hn' : w'.length = w.length) (j : ℕ) :
    w'[(j + u.length) % w.length]'(by have := Nat.mod_lt (j + u.length) hn; omega) =
      w[j % w.length]'(Nat.mod_lt _ hn) := by
  let k : ℕ := u.length + j + 2
  have hk_le : k * 1 ≤ k * w.length := Nat.mul_le_mul_left k hn
  have hj_lt : j < (wordPow w k).length := by rw [length_wordPow]; omega
  have huj_lt : u.length + j < (wordPow w' k).length := by rw [length_wordPow, hn']; omega
  have hpow := append_wordPow_of_conj hconj k
  have hidx_lt : u.length + j < (u ++ wordPow w k).length := by rw [List.length_append]; omega
  have heq : (u ++ wordPow w k)[u.length + j]'hidx_lt =
      (wordPow w' k ++ u)[u.length + j]'(hpow ▸ hidx_lt) := by simp [hpow]
  have hL : (u ++ wordPow w k)[u.length + j]'hidx_lt =
      w[j % w.length]'(Nat.mod_lt _ hn) := by
    rw [List.getElem_append_right (by omega)]
    have hsub : u.length + j - u.length = j := by omega
    simpa [hsub] using getElem_wordPow w hn k j hj_lt
  have hR : (wordPow w' k ++ u)[u.length + j]'(hpow ▸ hidx_lt) =
      w'[(j + u.length) % w.length]'(by have := Nat.mod_lt (j + u.length) hn; omega) := by
    rw [List.getElem_append_left huj_lt]
    have hgw := getElem_wordPow w' (by omega) k (u.length + j) huj_lt
    simpa [hn', Nat.add_comm u.length j] using hgw
  exact hR.symm.trans (heq.symm.trans hL)

private lemma nat_mod_eq_of_int_emod_eq {x y n : ℕ}
    (h : (x : ℤ) % (n : ℤ) = (y : ℤ) % (n : ℤ)) : x % n = y % n :=
  Int.ofNat.inj (by simpa [Int.natCast_emod] using h)

/-- **Lemma 6** (`article.tex:295-299`):
If `u ++ w = w' ++ u` and `w` has a point of symmetry at `a`, then `w'` has a point of symmetry at
`(a + 2 * |u|) mod |w|`. -/
theorem hasPointOfSymmetry_of_conjugate_left {α : Type u} {w w' u : List α}
    (hconj : u ++ w = w' ++ u) {a : ℕ} (ha : HasPointOfSymmetry w a) :
    HasPointOfSymmetry w' ((a + 2 * u.length) % w.length) := by
  rw [hasPointOfSymmetry_iff] at ha ⊢
  rcases ha with ⟨ha_lt, hsym⟩
  have hn : 0 < w.length := Nat.zero_lt_of_lt ha_lt
  have hn' : w'.length = w.length :=
    (AreConjugateWordsVia.length_eq (areConjugateWordsVia_iff.2 hconj)).symm
  let a' : ℕ := (a + 2 * u.length) % w.length
  have ha'_lt : a' < w'.length := by have := Nat.mod_lt (a + 2 * u.length) hn; omega
  refine ⟨ha'_lt, fun i hi ↦ ?_⟩
  have hi_w : i < w.length := by omega
  let j : ℕ := i + u.length * w.length - u.length
  have hju : j + u.length = i + u.length * w.length := by
    have : u.length * 1 ≤ u.length * w.length := Nat.mul_le_mul_left u.length hn; omega
  have hju_mod : (j + u.length) % w.length = i := by
    rw [hju, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi_w]
  have hw'_i : w'[i] = w[j % w.length]'(Nat.mod_lt _ hn) := by
    simpa [hju_mod] using getElem_mod_of_conj hconj hn hn' j
  let r : ℕ := j % w.length
  have hr_lt : r < w.length := Nat.mod_lt _ hn
  have hsym_r : w[(a + w.length - r) % w.length]'(Nat.mod_lt _ hn) = w[r] := hsym r hr_lt
  let j₂ : ℕ := (a + w.length - r) % w.length
  have hj2_lt : j₂ < w.length := Nat.mod_lt _ hn
  have hw'_j2 := getElem_mod_of_conj hconj hn hn' j₂
  have hmod_eq : (j₂ + u.length) % w.length = (a' + w'.length - i) % w'.length := by
    rw [hn']
    apply nat_mod_eq_of_int_emod_eq
    have hru : (r + u.length) % w.length = i := by dsimp [r]; rw [Nat.mod_add_mod, hju_mod]
    have h1 : ((j₂ + u.length : ℕ) : ℤ) % (w.length : ℤ) =
        ((a : ℤ) + 2 * (u.length : ℤ) - ((r : ℤ) + (u.length : ℤ))) % (w.length : ℤ) := by
      have hj2_int : (j₂ : ℤ) = ((a : ℤ) + (w.length : ℤ) - (r : ℤ)) % (w.length : ℤ) := by
        dsimp [j₂]; have hle : r ≤ a + w.length := by omega
        push_cast [hle]; rfl
      push_cast; rw [hj2_int, Int.emod_add_emod]
      have hEq : (a : ℤ) + (w.length : ℤ) - (r : ℤ) + (u.length : ℤ) =
          ((a : ℤ) + 2 * (u.length : ℤ) - ((r : ℤ) + (u.length : ℤ))) + (w.length : ℤ) := by ring
      rw [hEq, Int.add_emod_right]
    have h2 : ((a' + w.length - i : ℕ) : ℤ) % (w.length : ℤ) =
        ((a : ℤ) + 2 * (u.length : ℤ) - ((r : ℤ) + (u.length : ℤ))) % (w.length : ℤ) := by
      have hle : i ≤ a' + w.length := by omega
      have ha'_int : (a' : ℤ) = ((a : ℤ) + 2 * (u.length : ℤ)) % (w.length : ℤ) := by
        simp [a', Int.natCast_emod]
      have hi_eq : (i : ℤ) = ((r : ℤ) + (u.length : ℤ)) % (w.length : ℤ) := by
        simp [← hru, Int.natCast_emod]
      push_cast [hle]; rw [ha'_int, hi_eq]
      have hEq : ((a : ℤ) + 2 * (u.length : ℤ)) % (w.length : ℤ) + (w.length : ℤ) -
          ((r : ℤ) + (u.length : ℤ)) % (w.length : ℤ) =
          (((a : ℤ) + 2 * (u.length : ℤ)) % (w.length : ℤ) -
            ((r : ℤ) + (u.length : ℤ)) % (w.length : ℤ)) + (w.length : ℤ) := by ring
      rw [hEq, Int.add_emod_right, ← Int.sub_emod]
    exact h1.trans h2.symm
  have hmod_j2 : j₂ % w.length = j₂ := Nat.mod_eq_of_lt hj2_lt
  calc
    w'[(a' + w'.length - i) % w'.length]'(Nat.mod_lt _ (hn' ▸ hn))
      = w'[(j₂ + u.length) % w.length]'(by have := Nat.mod_lt (j₂ + u.length) hn; omega) := by
        simp [hmod_eq]
    _ = w[j₂ % w.length]'(Nat.mod_lt _ hn) := hw'_j2
    _ = w[j₂]'hj2_lt := by simp [hmod_j2]
    _ = w[r] := hsym_r
    _ = w'[i] := hw'_i.symm

/-- Right-conjugate direction of **Lemma 6** (`article.tex:295-299`, `429-430`):
If `w ++ u = u ++ w'` and `w` has a point of symmetry at `a`, then `w'` has a point of symmetry at
`(a - 2 * |u|) mod |w|`. -/
theorem hasPointOfSymmetry_of_conjugate_right {α : Type u} {w w' u : List α}
    (hconj : w ++ u = u ++ w') {a : ℕ} (ha : HasPointOfSymmetry w a) :
    HasPointOfSymmetry w' ((((a : ℤ) - 2 * (u.length : ℤ)).emod (w.length : ℤ)).toNat) := by
  rw [hasPointOfSymmetry_iff] at ha ⊢
  rcases ha with ⟨ha_lt, hsym⟩
  have hn : 0 < w.length := Nat.zero_lt_of_lt ha_lt
  have hn_int : (0 : ℤ) < (w.length : ℤ) := by exact_mod_cast hn
  have hn' : w'.length = w.length :=
    AreConjugateWordsVia.length_eq (areConjugateWordsVia_iff.2 hconj.symm)
  let A : ℤ := (a : ℤ) - 2 * (u.length : ℤ)
  let a' : ℕ := (A.emod (w.length : ℤ)).toNat
  have hA_nonneg : 0 ≤ A % (w.length : ℤ) := Int.emod_nonneg A (ne_of_gt hn_int)
  have hA_lt : A % (w.length : ℤ) < (w.length : ℤ) := Int.emod_lt_of_pos A hn_int
  have ha'_int : (a' : ℤ) = A % (w.length : ℤ) := Int.toNat_of_nonneg hA_nonneg
  have ha'_lt_w : a' < w.length := by zify; rw [ha'_int]; exact hA_lt
  have ha'_lt_w' : a' < w'.length := by omega
  refine ⟨ha'_lt_w', fun i hi ↦ ?_⟩
  have hi_w : i < w.length := hn' ▸ hi
  have hw_i : w'[i] = w[(i + u.length) % w.length]'(Nat.mod_lt _ hn) := by
    have h1 := getElem_mod_of_conj hconj.symm (hn' ▸ hn) hn'.symm i
    simpa [hn', Nat.mod_eq_of_lt hi_w] using h1.symm
  let j₂ : ℕ := (a' + w'.length - i) % w'.length
  have hj2_lt : j₂ < w'.length := Nat.mod_lt _ (hn' ▸ hn)
  have hj2_lt_w : j₂ < w.length := hn' ▸ hj2_lt
  have hw_j2 : w'[j₂] = w[(j₂ + u.length) % w.length]'(Nat.mod_lt _ hn) := by
    have h1 := getElem_mod_of_conj hconj.symm (hn' ▸ hn) hn'.symm j₂
    simpa [hn', Nat.mod_eq_of_lt hj2_lt_w] using h1.symm
  let r : ℕ := (i + u.length) % w.length
  have hr_lt : r < w.length := Nat.mod_lt _ hn
  have hsym_r : w[(a + w.length - r) % w.length]'(Nat.mod_lt _ hn) = w[r]'hr_lt := hsym r hr_lt
  have hmod_eq : (j₂ + u.length) % w.length = (a + w.length - r) % w.length := by
    apply nat_mod_eq_of_int_emod_eq
    have h1 : ((j₂ + u.length : ℕ) : ℤ) % (w.length : ℤ) =
        ((a : ℤ) - ((i : ℤ) + (u.length : ℤ))) % (w.length : ℤ) := by
      have hj2_int : (j₂ : ℤ) = ((a' : ℤ) + (w.length : ℤ) - (i : ℤ)) % (w.length : ℤ) := by
        dsimp [j₂]; rw [hn']; have hle : i ≤ a' + w.length := by omega
        push_cast [hle]; rfl
      push_cast; rw [hj2_int, Int.emod_add_emod, ha'_int]
      have hEq : A % (w.length : ℤ) + (w.length : ℤ) - (i : ℤ) + (u.length : ℤ) =
          (A % (w.length : ℤ) + ((u.length : ℤ) - (i : ℤ))) + (w.length : ℤ) := by ring
      rw [hEq, Int.add_emod_right, Int.emod_add_emod]
      have hEq2 : A + ((u.length : ℤ) - (i : ℤ)) = (a : ℤ) - ((i : ℤ) + (u.length : ℤ)) := by
        dsimp [A]; ring
      rw [hEq2]
    have h2 : ((a + w.length - r : ℕ) : ℤ) % (w.length : ℤ) =
        ((a : ℤ) - ((i : ℤ) + (u.length : ℤ))) % (w.length : ℤ) := by
      have hle : r ≤ a + w.length := by omega
      have hr_int : (r : ℤ) = ((i : ℤ) + (u.length : ℤ)) % (w.length : ℤ) := by
        simp [r, Int.natCast_emod]
      push_cast [hle]; rw [hr_int]
      have hEq : (a : ℤ) + (w.length : ℤ) - ((i : ℤ) + (u.length : ℤ)) % (w.length : ℤ) =
          ((a : ℤ) - ((i : ℤ) + (u.length : ℤ)) % (w.length : ℤ)) + (w.length : ℤ) := by ring
      rw [hEq, Int.add_emod_right, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    exact h1.trans h2.symm
  calc
    w'[j₂] = w[(j₂ + u.length) % w.length]'(Nat.mod_lt _ hn) := hw_j2
    _ = w[(a + w.length - r) % w.length]'(Nat.mod_lt _ hn) := by simp [hmod_eq]
    _ = w[r]'hr_lt := hsym_r
    _ = w'[i] := hw_i.symm

/-! ### 3. Two Points of Symmetry and Non-Primitivity (Lemma 7) -/

private lemma getElem_shift_of_two_pointsOfSymmetry {α : Type u} {w : List α} {a b : ℕ}
    (ha : HasPointOfSymmetry w a) (hb : HasPointOfSymmetry w b) (hab : a < b)
    (r : ℕ) (hr : r < w.length) :
    w[(r + (b - a)) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) = w[r] := by
  rw [hasPointOfSymmetry_iff] at ha hb
  rcases ha with ⟨ha_lt, hsym_a⟩; rcases hb with ⟨hb_lt, hsym_b⟩
  have hn : 0 < w.length := Nat.zero_lt_of_lt hr
  let s : ℕ := (r + (b - a)) % w.length
  let j : ℕ := (b + w.length - s) % w.length
  have hs_lt : s < w.length := Nat.mod_lt _ hn
  have hj_lt : j < w.length := Nat.mod_lt _ hn
  have hb_s : w[j] = w[s] := hsym_b s hs_lt
  have ha_j : w[(a + w.length - j) % w.length]'(Nat.mod_lt _ hn) = w[j] := hsym_a j hj_lt
  have hmod_eq : (a + w.length - j) % w.length = r := by
    rw [← Nat.mod_eq_of_lt hr]; apply nat_mod_eq_of_int_emod_eq
    have hle1 : j ≤ a + w.length := by omega
    have hle2 : s ≤ b + w.length := by omega
    have hle3 : a ≤ b := by omega
    have hj_int : (j : ℤ) = ((b : ℤ) + (w.length : ℤ) - (s : ℤ)) % (w.length : ℤ) := by
      dsimp [j]; push_cast [hle2]; rfl
    have hs_int : (s : ℤ) = ((r : ℤ) + ((b : ℤ) - (a : ℤ))) % (w.length : ℤ) := by
      dsimp [s]; push_cast [hle3]; rfl
    push_cast [hle1]; rw [hj_int, hs_int]
    have hEq1 : (a : ℤ) + (w.length : ℤ) -
        ((b : ℤ) + (w.length : ℤ) - ((r : ℤ) + ((b : ℤ) - (a : ℤ))) % (w.length : ℤ)) %
          (w.length : ℤ) =
        ((a : ℤ) - ((b : ℤ) + (w.length : ℤ) -
          ((r : ℤ) + ((b : ℤ) - (a : ℤ))) % (w.length : ℤ)) % (w.length : ℤ)) +
          (w.length : ℤ) := by ring
    rw [hEq1, Int.add_emod_right, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have hEq2 : (a : ℤ) - ((b : ℤ) + (w.length : ℤ) -
        ((r : ℤ) + ((b : ℤ) - (a : ℤ))) % (w.length : ℤ)) =
        (((a : ℤ) - (b : ℤ)) + ((r : ℤ) + ((b : ℤ) - (a : ℤ))) % (w.length : ℤ)) -
          (w.length : ℤ) := by ring
    rw [hEq2, Int.sub_emod_right, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hEq3 : (a : ℤ) - (b : ℤ) + ((r : ℤ) + ((b : ℤ) - (a : ℤ))) = (r : ℤ) := by ring
    rw [hEq3]
  calc
    w[s] = w[j] := hb_s.symm
    _ = w[(a + w.length - j) % w.length]'(Nat.mod_lt _ hn) := ha_j.symm
    _ = w[r] := by simp [hmod_eq]

private lemma getElem_append_self_mod {α : Type u} (w : List α) (hw : 0 < w.length)
    (k : ℕ) (hk : k < (w ++ w).length) :
    (w ++ w)[k] = w[k % w.length]'(Nat.mod_lt _ hw) := by
  by_cases hlt : k < w.length
  · rw [List.getElem_append_left hlt]; simp [Nat.mod_eq_of_lt hlt]
  · have hle : w.length ≤ k := by omega
    rw [List.getElem_append_right hle]
    have hlt2 : k - w.length < w.length := by rw [List.length_append] at hk; omega
    have hmod : k % w.length = k - w.length := by
      conv_lhs => rw [← Nat.sub_add_cancel hle, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    simp [hmod]

/-- **Lemma 7** (`article.tex:301-315`):
If a finite word `w` has two points of symmetry `a < b`, then `gcd(b - a, |w|)` is a period of
`w`. -/
theorem hasBoundedPeriod_gcd_of_two_pointsOfSymmetry {α : Type u} {w : List α} {a b : ℕ}
    (ha : HasPointOfSymmetry w a) (hb : HasPointOfSymmetry w b) (hab : a < b) :
    w.HasBoundedPeriod (Nat.gcd (b - a) w.length) := by
  have hb_lt : b < w.length := (hasPointOfSymmetry_iff.1 hb).1
  have hn : 0 < w.length := Nat.zero_lt_of_lt hb_lt
  have hper_diff : (w ++ w).HasBoundedPeriod (b - a) := by
    rw [List.hasBoundedPeriod_iff_getElem]
    refine ⟨by omega, by rw [List.length_append]; omega, fun i hi ↦ ?_⟩
    rw [getElem_append_self_mod w hn i (by omega), getElem_append_self_mod w hn (i + (b - a)) hi]
    have hshift := getElem_shift_of_two_pointsOfSymmetry ha hb hab (i % w.length) (Nat.mod_lt _ hn)
    simp only [Nat.mod_add_mod] at hshift; exact hshift.symm
  have hper_len : (w ++ w).HasBoundedPeriod w.length := by
    rw [List.hasBoundedPeriod_iff_getElem]
    refine ⟨by omega, by rw [List.length_append]; omega, fun i hi ↦ ?_⟩
    rw [getElem_append_self_mod w hn i (by omega), getElem_append_self_mod w hn (i + w.length) hi]
    simp [Nat.add_mod_right]
  have hfw : (w ++ w).HasBoundedPeriod (Nat.gcd (b - a) w.length) := by
    apply fine_and_wilf hper_diff hper_len; rw [List.length_append]; omega
  have htake := hfw.take (Nat.le_of_dvd hn (Nat.gcd_dvd_right _ _))
  rwa [List.take_left] at htake

/-- Second claim of **Lemma 7** (`article.tex:301-304`):
If a finite word `w` has two distinct points of symmetry `a ≠ b`, then `w` is not primitive. -/
theorem not_isPrimitiveWord_of_two_pointsOfSymmetry {α : Type u} {w : List α} {a b : ℕ}
    (ha : HasPointOfSymmetry w a) (hb : HasPointOfSymmetry w b) (hne : a ≠ b) :
    ¬ IsPrimitiveWord w := by
  have hsym : ∃ x y : ℕ, HasPointOfSymmetry w x ∧ HasPointOfSymmetry w y ∧ x < y := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨a, b, ha, hb, hlt⟩
    · exact absurd rfl hne
    · exact ⟨b, a, hb, ha, hgt⟩
  rcases hsym with ⟨x, y, hx, hy, hxy⟩
  have hper := hasBoundedPeriod_gcd_of_two_pointsOfSymmetry hx hy hxy
  have hy_lt : y < w.length := (hasPointOfSymmetry_iff.1 hy).1
  let d : ℕ := Nat.gcd (y - x) w.length
  have hd_pos : 0 < d := hper.pos
  have hd_dvd_len : d ∣ w.length := Nat.gcd_dvd_right (y - x) w.length
  have hd_le_diff : d ≤ y - x := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (y - x) w.length)
  let k : ℕ := w.length / d
  have hkd : k * d = w.length := Nat.div_mul_cancel hd_dvd_len
  have hk_ne_one : k ≠ 1 := by intro hk1; rw [hk1, Nat.one_mul] at hkd; omega
  let u : List α := w.take d
  have hu_len : u.length = d := by rw [List.length_take]; omega
  have hu_pos : 0 < u.length := hu_len ▸ hd_pos
  have hpow : wordPow u k = w := by
    apply List.ext_getElem (by rw [length_wordPow, hu_len, hkd])
    intro i hi1 hi2
    rw [getElem_wordPow u hu_pos k i hi1]
    have hmod_lt : i % d < d := Nat.mod_lt _ hd_pos
    have hu_get : u[i % u.length]'(Nat.mod_lt _ hu_pos) = w[i % d]'(by omega) := by
      simp [u, hu_len]
    rw [hu_get]; exact (hper.getElem_eq_mod i hi2).symm
  intro hprim
  exact hk_ne_one ((isPrimitiveWord_iff.1 hprim) u k hpow).2

/-! ### 4. Mirror-Image Conjugacy and Common Point of Symmetry in Class `P` (Lemma 8) -/

/-- A morphism `φ` in class `P` is right conjugate to its mirror-image `φ.reverse` via its common
palindromic prefix `p` (`article.tex:410-413`). -/
theorem isRightConjugateMorphism_reverse_of_isInClassP {α : Type u} {φ : WordMorphism α}
    (hφ : IsInClassP φ) :
    ∃ p : List α, p.Palindrome ∧ ∀ a : α, φ.mapLetter a ++ p = p ++ φ.reverse.mapLetter a := by
  rcases isInClassP_iff.1 hφ with ⟨p, hp, hq⟩
  refine ⟨p, hp, fun a ↦ ?_⟩
  rcases hq a with ⟨q, hq_pal, hφa⟩
  rw [WordMorphism.reverse_mapLetter, hφa, List.reverse_append, hp.reverse_eq, hq_pal.reverse_eq,
    List.append_assoc]

/-- The mirror-image `φ.reverse` of a morphism `φ` in class `P` is conjugate to `φ`
(`article.tex:412-413`). -/
theorem areConjugateMorphisms_reverse_of_isInClassP {α : Type u} {φ : WordMorphism α}
    (hφ : IsInClassP φ) :
    AreConjugateMorphisms φ φ.reverse := by
  rcases isRightConjugateMorphism_reverse_of_isInClassP hφ with ⟨p, _, hp⟩
  exact areConjugateMorphisms_iff.2 (Or.inl (isRightConjugateMorphism_iff.2 ⟨p, hp⟩))

private lemma hasPointOfSymmetry_append_palindromes_int {α : Type u} {p q : List α}
    (hp : p.Palindrome) (hq : q.Palindrome) (hne : p ++ q ≠ []) :
    HasPointOfSymmetry (p ++ q)
      ((((p.length : ℤ) - 1).emod (((p ++ q).length : ℤ))).toNat) := by
  have hlen_pos : 0 < (p ++ q).length := List.length_pos_of_ne_nil hne
  by_cases hp_nil : p = []
  · subst hp_nil
    simp only [List.nil_append, List.length_nil, CharP.cast_eq_zero, zero_sub] at hne hlen_pos ⊢
    have hmod : (-1 : ℤ).emod (q.length : ℤ) = (q.length : ℤ) - 1 := by
      change (-1 : ℤ) % (q.length : ℤ) = (q.length : ℤ) - 1
      have h1 : (-1 : ℤ) = ((q.length : ℤ) - 1) + (-1) * (q.length : ℤ) := by ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have htoNat : ((-1 : ℤ).emod (q.length : ℤ)).toNat = q.length - 1 := by rw [hmod]; omega
    rw [htoNat, hasPointOfSymmetry_iff_exists_palindromes]
    exact ⟨q, [], hq, List.Palindrome.nil, by omega, by simp⟩
  · have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_nil
    have hmod : ((p.length : ℤ) - 1).emod (((p ++ q).length : ℤ)) = (p.length : ℤ) - 1 := by
      change ((p.length : ℤ) - 1) % (((p ++ q).length : ℤ)) = (p.length : ℤ) - 1
      apply Int.emod_eq_of_lt (by omega); rw [List.length_append]; push_cast; omega
    have htoNat : (((p.length : ℤ) - 1).emod (((p ++ q).length : ℤ))).toNat = p.length - 1 := by
      rw [hmod]; omega
    rw [htoNat, hasPointOfSymmetry_iff_exists_palindromes]
    exact ⟨p, q, hp, hq, by omega, rfl⟩

private lemma int_emod_toNat_add_two_mul {A : ℤ} {u_len n : ℕ} (hn : 0 < n) :
    ((A.emod (n : ℤ)).toNat + 2 * u_len) % n =
      (((A + 2 * (u_len : ℤ)).emod (n : ℤ)).toNat) := by
  have hn_int : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnonneg1 : 0 ≤ A % (n : ℤ) := Int.emod_nonneg A (ne_of_gt hn_int)
  have hnonneg2 : 0 ≤ (A + 2 * (u_len : ℤ)) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn_int)
  apply Int.ofNat.inj
  change ((((A % (n : ℤ)).toNat + 2 * u_len) % n : ℕ) : ℤ) =
    (((A + 2 * (u_len : ℤ)) % (n : ℤ)).toNat : ℤ)
  rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg2]; push_cast
  rw [Int.toNat_of_nonneg hnonneg1, Int.emod_add_emod]

private lemma int_emod_toNat_sub_two_mul {A : ℤ} {u_len n : ℕ} (hn : 0 < n) :
    ((((A.emod (n : ℤ)).toNat : ℤ) - 2 * (u_len : ℤ)).emod (n : ℤ)).toNat =
      (((A - 2 * (u_len : ℤ)).emod (n : ℤ)).toNat) := by
  have hn_int : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnonneg1 : 0 ≤ A % (n : ℤ) := Int.emod_nonneg A (ne_of_gt hn_int)
  change ((((A % (n : ℤ)).toNat : ℤ) - 2 * (u_len : ℤ)) % (n : ℤ)).toNat =
    ((A - 2 * (u_len : ℤ)) % (n : ℤ)).toNat
  rw [Int.toNat_of_nonneg hnonneg1, Int.emod_sub_emod]

/-- If a morphism `φ` has a conjugate in class `P`, then the image `φ(a)` of every letter `a` is a
symmetric word (`article.tex:414-422`, Lemma 8). -/
theorem isSymmetricWord_mapLetter_of_hasConjugateInClassP {α : Type u} {φ : WordMorphism α}
    (hφ : HasConjugateInClassP φ) (a : α) :
    IsSymmetricWord (φ.mapLetter a) := by
  by_cases hnil : φ.mapLetter a = []
  · rw [hnil, isSymmetricWord_iff]; exact ⟨[], [], List.Palindrome.nil, List.Palindrome.nil, rfl⟩
  · rw [isSymmetricWord_iff_exists_hasPointOfSymmetry hnil]
    rcases hasConjugateInClassP_iff.1 hφ with ⟨φ', hconj, hclass⟩
    rcases isInClassP_iff.1 hclass with ⟨p, hp, hq⟩
    rcases hq a with ⟨q, hq_pal, hφ'a⟩
    rcases areConjugateMorphisms_iff.1 hconj with hleft | hright
    · rcases isRightConjugateMorphism_iff.1 hleft with ⟨u, hu⟩
      have hlen : (φ'.mapLetter a).length = (φ.mapLetter a).length := by
        have h := congrArg List.length (hu a); simp only [List.length_append] at h; omega
      have hne' : p ++ q ≠ [] := by
        intro h; have : (φ.mapLetter a).length = 0 := by rw [← hlen, hφ'a, h]; rfl
        exact hnil (List.eq_nil_of_length_eq_zero this)
      have hsym' := hasPointOfSymmetry_append_palindromes_int hp hq_pal hne'
      rw [← hφ'a] at hsym'
      exact ⟨_, hasPointOfSymmetry_of_conjugate_left (hu a).symm hsym'⟩
    · rcases isRightConjugateMorphism_iff.1 hright with ⟨u, hu⟩
      have hlen : (φ'.mapLetter a).length = (φ.mapLetter a).length := by
        have h := congrArg List.length (hu a); simp only [List.length_append] at h; omega
      have hne' : p ++ q ≠ [] := by
        intro h; have : (φ.mapLetter a).length = 0 := by rw [← hlen, hφ'a, h]; rfl
        exact hnil (List.eq_nil_of_length_eq_zero this)
      have hsym' := hasPointOfSymmetry_append_palindromes_int hp hq_pal hne'
      rw [← hφ'a] at hsym'
      exact ⟨_, hasPointOfSymmetry_of_conjugate_right (hu a) hsym'⟩

/-- Integer version of **Lemma 8** (`article.tex:418-431`):
If a nonerasing morphism `φ` has a conjugate in class `P`, then there exists an integer `A : ℤ`
such that for every letter `a`, `φ(a)` has a point of symmetry at `A mod |φ(a)|`. -/
theorem exists_common_pointOfSymmetry_of_hasConjugateInClassP
    {α : Type u} {φ : WordMorphism α}
    (hne : IsNonerasingMorphism φ) (hφ : HasConjugateInClassP φ) :
    ∃ A : ℤ, ∀ a : α,
      HasPointOfSymmetry (φ.mapLetter a) ((A.emod ((φ.mapLetter a).length : ℤ)).toNat) := by
  rcases hasConjugateInClassP_iff.1 hφ with ⟨φ', hconj, hclass⟩
  rcases isInClassP_iff.1 hclass with ⟨p, hp, hq⟩
  let B : ℤ := (p.length : ℤ) - 1
  rcases areConjugateMorphisms_iff.1 hconj with hleft | hright
  · rcases isRightConjugateMorphism_iff.1 hleft with ⟨u, hu⟩
    refine ⟨B + 2 * (u.length : ℤ), fun a ↦ ?_⟩
    rcases hq a with ⟨q, hq_pal, hφ'a⟩
    have hlen : (φ'.mapLetter a).length = (φ.mapLetter a).length := by
      have h := congrArg List.length (hu a); simp only [List.length_append] at h; omega
    have hn : 0 < (φ.mapLetter a).length :=
      List.length_pos_of_ne_nil ((isNonerasingMorphism_iff.1 hne) a)
    have hne' : p ++ q ≠ [] := by
      intro h; have : (φ.mapLetter a).length = 0 := by rw [← hlen, hφ'a, h]; rfl
      omega
    have hsym' : HasPointOfSymmetry (φ'.mapLetter a)
        ((B.emod ((φ.mapLetter a).length : ℤ)).toNat) := by
      have h1 := hasPointOfSymmetry_append_palindromes_int hp hq_pal hne'
      rw [← hφ'a, hlen] at h1; exact h1
    have hleft' := hasPointOfSymmetry_of_conjugate_left (hu a).symm hsym'
    rwa [hlen, int_emod_toNat_add_two_mul hn] at hleft'
  · rcases isRightConjugateMorphism_iff.1 hright with ⟨u, hu⟩
    refine ⟨B - 2 * (u.length : ℤ), fun a ↦ ?_⟩
    rcases hq a with ⟨q, hq_pal, hφ'a⟩
    have hlen : (φ'.mapLetter a).length = (φ.mapLetter a).length := by
      have h := congrArg List.length (hu a); simp only [List.length_append] at h; omega
    have hn : 0 < (φ.mapLetter a).length :=
      List.length_pos_of_ne_nil ((isNonerasingMorphism_iff.1 hne) a)
    have hne' : p ++ q ≠ [] := by
      intro h; have : (φ.mapLetter a).length = 0 := by rw [← hlen, hφ'a, h]; rfl
      omega
    have hsym' : HasPointOfSymmetry (φ'.mapLetter a)
        ((B.emod ((φ.mapLetter a).length : ℤ)).toNat) := by
      have h1 := hasPointOfSymmetry_append_palindromes_int hp hq_pal hne'
      rw [← hφ'a, hlen] at h1; exact h1
    have hright' := hasPointOfSymmetry_of_conjugate_right (hu a) hsym'
    rwa [hlen, int_emod_toNat_sub_two_mul hn] at hright'

/-- **Lemma 8** (`article.tex:418-431`):
If a nonerasing morphism `φ` on a finite alphabet has a conjugate in class `P`, then there exists a
natural number `a ∈ ℕ` such that for all letters `α₀`, `φ(α₀)` is symmetric with a point of
symmetry at `a mod |φ(α₀)|`. -/
theorem exists_nat_common_pointOfSymmetry_of_hasConjugateInClassP
    {α : Type u} [Finite α] {φ : WordMorphism α}
    (hne : IsNonerasingMorphism φ) (hφ : HasConjugateInClassP φ) :
    ∃ a : ℕ, ∀ α₀ : α,
      IsSymmetricWord (φ.mapLetter α₀) ∧
        HasPointOfSymmetry (φ.mapLetter α₀) (a % (φ.mapLetter α₀).length) := by
  cases nonempty_fintype α
  rcases exists_common_pointOfSymmetry_of_hasConjugateInClassP hne hφ with ⟨A, hA⟩
  let M : ℕ := ∏ α₀ : α, (φ.mapLetter α₀).length
  have hM_pos : 0 < M :=
    Finset.prod_pos fun α₀ _ ↦ List.length_pos_of_ne_nil ((isNonerasingMorphism_iff.1 hne) α₀)
  have hM_int_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
  let a : ℕ := (A % (M : ℤ)).toNat
  have ha_int : (a : ℤ) = A % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg A (ne_of_gt hM_int_pos))
  refine ⟨a, fun α₀ ↦ ⟨isSymmetricWord_mapLetter_of_hasConjugateInClassP hφ α₀, ?_⟩⟩
  let n : ℕ := (φ.mapLetter α₀).length
  have hn_dvd_M : n ∣ M :=
    Finset.dvd_prod_of_mem (fun b : α ↦ (φ.mapLetter b).length) (Finset.mem_univ α₀)
  have hn_dvd_M_int : (n : ℤ) ∣ (M : ℤ) := by exact_mod_cast hn_dvd_M
  have hmod_eq : a % n = (A.emod (n : ℤ)).toNat := by
    have hn_pos : 0 < n := List.length_pos_of_ne_nil ((isNonerasingMorphism_iff.1 hne) α₀)
    have hn_int_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
    have hnonneg : 0 ≤ A % (n : ℤ) := Int.emod_nonneg A (ne_of_gt hn_int_pos)
    apply Int.ofNat.inj
    change ((a % n : ℕ) : ℤ) = ((A % (n : ℤ)).toNat : ℤ)
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg, ha_int,
      Int.emod_emod_of_dvd A hn_dvd_M_int]
  simpa [n, hmod_eq] using hA α₀

end Papers.arxiv_1307_1589
