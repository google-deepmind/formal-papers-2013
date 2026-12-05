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
public import Papers.arxiv_1307_1589.ExamplesAndMatrices
public import Papers.arxiv_1307_1589.NoClassP
public import Papers.arxiv_1307_1589.PalindromicFixedPoint
public import Papers.arxiv_1307_1589.Stabilizer
public import Papers.arxiv_1307_1589.SymmetricWords

/-!
# Proposition 19, Theorem 10, and Disproof of Conjecture 1 (`arxiv-1307.1589`, §3.4 & §4)

Completes the proof of Proposition 19, Theorem 10, the disproof of Conjecture 1, and the
non-rigidity of `x_γ` (§4) from Sébastien Labbé, *"A counterexample to a question of Hof, Knill
and Simon"* (`arXiv:1307.1589v1`, *Electron. J. Combin.* 21(3) (2014), #P3.11), under standard
Lean axioms.

## Main declarations

* `not_hasConjugateInClassP_of_memStabilizer_xGamma_even`: Even-length case of Proposition 19
  (resolving both conjugacy orientations via Fine–Wilf and primitivity).
* `not_hasConjugateInClassP_of_memStabilizer_xGamma`: **Proposition 19**
  (`article.tex:884-953`).
* `theorem_main`: **Theorem 10** (`article.tex:465-469`).
* `not_hofKnillSimonCorrectedConjecture_ternary`: Disproof of **Conjecture 1**
  (`article.tex:162-166`) over `TernaryAlphabet`.
* `not_isRigidWord_xGamma`: Non-rigidity of `x_γ` (§4, `article.tex:961`).
-/

public section

namespace Papers.arxiv_1307_1589

universe u

/-! ### 1. Periodicity, Commutativity, and Conjugating-Word Length Bounds -/

private lemma getElem_wordPow_aux {α : Type u} (u : List α) (hu : 0 < u.length) (k i : ℕ)
    (hi : i < (wordPow u k).length) :
    (wordPow u k)[i] = u[i % u.length]'(Nat.mod_lt _ hu) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [wordPow_succ]
    by_cases hlt : i < u.length
    · rw [List.getElem_append_left hlt]; simp [Nat.mod_eq_of_lt hlt]
    · have hle : u.length ≤ i := by omega
      rw [List.getElem_append_right hle]
      have hi' : i - u.length < (wordPow u k).length := by
        simp only [length_wordPow, Nat.succ_mul] at hi ⊢; omega
      rw [ih (i - u.length) hi']
      have hmod : (i - u.length) % u.length = i % u.length := by
        conv_rhs => rw [← Nat.sub_add_cancel hle, Nat.add_mod_right]
      simp [hmod]

private lemma not_isPrimitiveWord_of_hasBoundedPeriod_dvd {α : Type u} {w : List α} {d : ℕ}
    (hper : w.HasBoundedPeriod d) (hd_dvd : d ∣ w.length) (hd_lt : d < w.length) :
    ¬ IsPrimitiveWord w := by
  have hd_pos : 0 < d := hper.pos
  let k : ℕ := w.length / d
  have hkd : k * d = w.length := Nat.div_mul_cancel hd_dvd
  have hk_ne_one : k ≠ 1 := by intro hk1; rw [hk1, Nat.one_mul] at hkd; omega
  let u : List α := w.take d
  have hu_len : u.length = d := by rw [List.length_take]; omega
  have hu_pos : 0 < u.length := hu_len ▸ hd_pos
  have hpow : wordPow u k = w := by
    apply List.ext_getElem (by rw [length_wordPow, hu_len, hkd])
    intro i hi1 hi2
    rw [getElem_wordPow_aux u hu_pos k i hi1]
    have hmod_lt : i % d < d := Nat.mod_lt _ hd_pos
    have hu_get : u[i % u.length]'(Nat.mod_lt _ hu_pos) = w[i % d]'(by omega) := by
      simp [u, hu_len]
    rw [hu_get]
    exact (hper.getElem_eq_mod i hi2).symm
  intro hprim
  exact hk_ne_one ((isPrimitiveWord_iff.1 hprim) u k hpow).2

private lemma not_isPrimitiveWord_of_comm {α : Type u} {a b : List α}
    (ha : a ≠ []) (hb : b ≠ []) (hcomm : a ++ b = b ++ a) :
    ¬ IsPrimitiveWord (a ++ b) := by
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
  have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb
  have hper_a : (a ++ b).HasBoundedPeriod a.length := by
    rw [List.hasBoundedPeriod_iff_getElem]
    refine ⟨ha_pos, by rw [List.length_append]; omega, fun i hi ↦ ?_⟩
    have hi_b : i < b.length := by rw [List.length_append] at hi; omega
    have h1 : (a ++ b)[i]'(by omega) = (b ++ a)[i]'(by rw [← hcomm]; omega) := by simp [hcomm]
    rw [h1, List.getElem_append_left hi_b, List.getElem_append_right (Nat.le_add_left a.length i)]
    simp
  have hper_b : (a ++ b).HasBoundedPeriod b.length := by
    rw [List.hasBoundedPeriod_iff_getElem]
    refine ⟨hb_pos, by rw [List.length_append]; omega, fun i hi ↦ ?_⟩
    have hi_a : i < a.length := by rw [List.length_append] at hi; omega
    have h1 : (a ++ b)[i + b.length]'hi = (b ++ a)[i + b.length]'(by rw [← hcomm]; exact hi) := by
      simp [hcomm]
    rw [List.getElem_append_left hi_a, h1, List.getElem_append_right (Nat.le_add_left b.length i)]
    simp
  have hfw : (a ++ b).HasBoundedPeriod (Nat.gcd a.length b.length) := by
    apply fine_and_wilf hper_a hper_b
    rw [List.length_append]
    omega
  have hg_dvd : Nat.gcd a.length b.length ∣ (a ++ b).length := by
    rw [List.length_append]
    exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg_le : Nat.gcd a.length b.length ≤ a.length :=
    Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left _ _)
  exact not_isPrimitiveWord_of_hasBoundedPeriod_dvd hfw hg_dvd (by rw [List.length_append]; omega)

private lemma hasBoundedPeriod_of_left_conj {α : Type u} {u u' w : List α}
    (hu : 0 < u.length) (hle : u.length ≤ w.length) (h : u' ++ w = w ++ u) :
    w.HasBoundedPeriod u.length := by
  have hlen : u'.length = u.length := by
    have hl := congrArg List.length h
    simp only [List.length_append] at hl
    omega
  rw [List.hasBoundedPeriod_iff_getElem]
  refine ⟨hu, hle, fun i hi ↦ ?_⟩
  have h1 : (u' ++ w)[i + u.length]'(by rw [List.length_append, hlen]; omega) =
      (w ++ u)[i + u.length]'(by rw [List.length_append]; omega) := by
    simp [h]
  rw [List.getElem_append_right (by omega), List.getElem_append_left hi] at h1
  simpa [hlen] using h1

private lemma hasBoundedPeriod_suffix {α : Type u} {w v : List α} {d : ℕ}
    (hper : w.HasBoundedPeriod d) (hsuf : v <:+ w) (hd : d ≤ v.length) :
    v.HasBoundedPeriod d := by
  rcases hsuf with ⟨t, rfl⟩
  rw [List.hasBoundedPeriod_iff_getElem] at hper ⊢
  refine ⟨hper.1, hd, fun i hi ↦ ?_⟩
  have h1 := hper.2.2 (t.length + i) (by rw [List.length_append]; omega)
  have h2 : t.length + i + d = t.length + (i + d) := by omega
  simp only [h2] at h1
  rw [List.getElem_append_right (Nat.le_add_right _ _),
    List.getElem_append_right (Nat.le_add_right _ _)] at h1
  simpa using h1

private lemma suffix_of_left_conj {α : Type u} {v v' w : List α}
    (hle : v.length ≤ w.length) (h : v' ++ w = w ++ v) : v <:+ w := by
  have hlen : v'.length = v.length := by
    have hl := congrArg List.length h
    simp only [List.length_append] at hl
    omega
  refine ⟨w.take (w.length - v.length), ?_⟩
  have hdrop := congrArg (List.drop w.length) h
  rw [List.drop_left, List.drop_append] at hdrop
  have h1 : w.length - v'.length = w.length - v.length := by omega
  have h2 : v'.length ≤ w.length := by omega
  simp only [List.drop_eq_nil_of_le h2, List.nil_append, h1] at hdrop
  simpa [hdrop] using List.take_append_drop (w.length - v.length) w

private lemma length_lt_of_left_conj_primitive {α : Type u} {u u' v v' w : List α}
    (hprim : IsPrimitiveWord v) (hv_lt : v.length < u.length) (hu_lt : u.length < 2 * v.length)
    (hu : u' ++ w = w ++ u) (hv : v' ++ w = w ++ v) :
    w.length < u.length + v.length - Nat.gcd u.length v.length := by
  by_contra hge
  push Not at hge
  have hv_pos : 0 < v.length := hprim.length_pos
  have hu_pos : 0 < u.length := by omega
  have hg_le_v : Nat.gcd u.length v.length ≤ v.length :=
    Nat.le_of_dvd hv_pos (Nat.gcd_dvd_right _ _)
  have hper_u : w.HasBoundedPeriod u.length :=
    hasBoundedPeriod_of_left_conj hu_pos (by omega) hu
  have hper_v : w.HasBoundedPeriod v.length :=
    hasBoundedPeriod_of_left_conj hv_pos (by omega) hv
  have hfw : w.HasBoundedPeriod (Nat.gcd u.length v.length) :=
    fine_and_wilf hper_u hper_v hge
  have hsuf : v <:+ w := suffix_of_left_conj (by omega) hv
  have hper_vg : v.HasBoundedPeriod (Nat.gcd u.length v.length) :=
    hasBoundedPeriod_suffix hfw hsuf hg_le_v
  have hg_lt : Nat.gcd u.length v.length < v.length := by
    by_contra hnot
    have hg_eq : Nat.gcd u.length v.length = v.length := by omega
    have hdvd : v.length ∣ u.length := hg_eq ▸ Nat.gcd_dvd_left u.length v.length
    rcases hdvd with ⟨q, hq⟩
    have hq_ge : 2 ≤ q := by
      rcases q with _ | _ | q <;> omega
    nlinarith
  exact not_isPrimitiveWord_of_hasBoundedPeriod_dvd hper_vg (Nat.gcd_dvd_right _ _) hg_lt hprim

private lemma not_prefix_pWord_succ :
    ∀ m : ℕ, ¬ (pWord (m + 1) <+: pWord m ++ [.a, .c, .a] ++ pWord (m + 1))
  | 0 => by
    rw [pWord_zero, pWord_one]
    decide
  | m + 1 => by
    let aca : List TernaryAlphabet := [.a, .c, .a]
    change ¬ (pWord (m + 2) <+: pWord (m + 1) ++ aca ++ pWord (m + 2))
    intro h
    have h1 : pWord (m + 1) ++ aca ++ (pWord m ++ aca ++ pWord (m + 1)) <+:
        pWord (m + 1) ++ aca ++ pWord (m + 2) := by
      have h' := h
      conv_lhs at h' => rw [pWord_add_two_eq m]
      simpa only [List.append_assoc] using h'
    have h2 : pWord m ++ aca ++ pWord (m + 1) <+: pWord (m + 2) :=
      (List.prefix_append_right_inj (pWord (m + 1) ++ aca)).1 h1
    rw [pWord_add_two_eq m] at h2
    rcases h2 with ⟨t, ht⟩
    have hlen : (pWord (m + 1)).length ≤ (pWord m ++ aca ++ pWord (m + 1)).length := by
      simp only [List.length_append]
      omega
    have htake := congrArg (List.take (pWord (m + 1)).length) ht
    have hleft : ((pWord m ++ aca ++ pWord (m + 1)) ++ t).take (pWord (m + 1)).length =
        (pWord m ++ aca ++ pWord (m + 1)).take (pWord (m + 1)).length :=
      List.take_append_of_le_length hlen
    have hright : (pWord (m + 1) ++ aca ++ pWord m ++ aca ++ pWord (m + 1)).take
        (pWord (m + 1)).length = pWord (m + 1) := by
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.take_left]
    rw [hleft, hright] at htake
    have hpref : pWord (m + 1) <+: pWord m ++ aca ++ pWord (m + 1) := by
      conv_lhs => rw [← htake]
      exact List.take_prefix _ _
    exact not_prefix_pWord_succ m hpref

private lemma not_prefix_gamma_pow_ac_ab (m : ℕ) :
    ¬ ((gammaMorphism.pow (m + 2)).expand [.a, .c] <+:
        (gammaMorphism.pow (m + 2)).expand [.a, .b]) := by
  rw [gamma_pow_ac_eq (m + 1), gamma_pow_ab_eq m]
  intro h
  have h1 : [.a, .c, .a] ++ pWord (m + 1) <+:
      [.a, .c, .a] ++ (pWord m ++ [.a, .c, .a] ++ pWord (m + 1)) := by
    simpa only [List.append_assoc] using h
  exact not_prefix_pWord_succ m ((List.prefix_append_right_inj [.a, .c, .a]).1 h1)

private lemma length_lt_of_right_conj_gamma_pow (m : ℕ) {u' v' w : List TernaryAlphabet}
    (hu : (gammaMorphism.pow (m + 2)).expand [.a, .b] ++ w = w ++ u')
    (hv : (gammaMorphism.pow (m + 2)).expand [.a, .c] ++ w = w ++ v') :
    w.length < ((gammaMorphism.pow (m + 2)).expand [.a, .c]).length := by
  set u := (gammaMorphism.pow (m + 2)).expand [.a, .b]
  set v := (gammaMorphism.pow (m + 2)).expand [.a, .c]
  have hv_lt_u : v.length < u.length := by
    rw [show v = [.a, .c, .a] ++ pWord (m + 1) from gamma_pow_ac_eq (m + 1),
      show u = [.a, .c, .a] ++ pWord m ++ [.a, .c, .a] ++ pWord (m + 1) from gamma_pow_ab_eq m]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have := length_pWord_pos m
    omega
  by_contra hge
  push Not at hge
  have hv_pref_w : v <+: w := by
    have ht := congrArg (List.take v.length) hv
    rw [List.take_left, List.take_append_of_le_length hge] at ht
    rw [ht]
    exact List.take_prefix _ _
  have hw_pref_uw : w <+: u ++ w := ⟨u', hu.symm⟩
  have hv_pref_uw : v <+: u ++ w := hv_pref_w.trans hw_pref_uw
  have hv_pref_u : v <+: u := by
    rcases hv_pref_uw with ⟨t, ht⟩
    have htake := congrArg (List.take v.length) ht
    rw [List.take_left, List.take_append_of_le_length (by omega)] at htake
    rw [htake]
    exact List.take_prefix _ _
  exact not_prefix_gamma_pow_ac_ab m hv_pref_u

/-! ### 2. Modular Arithmetic for Common Points of Symmetry -/

private lemma length_gamma_pow_ac_ab (m : ℕ) :
    ((gammaMorphism.pow (m + 2)).expand [.a, .c]).length = (pWord (m + 1)).length + 3 ∧
    ((gammaMorphism.pow (m + 2)).expand [.a, .b]).length =
      ((gammaMorphism.pow (m + 2)).expand [.a, .c]).length + ((pWord m).length + 3) := by
  rw [gamma_pow_ac_eq (m + 1), gamma_pow_ab_eq m]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private lemma dvd_mul_d_impossible (m : ℕ) {c : ℤ} (hc1 : 1 ≤ c) (hc6 : c ≤ 6) :
    ¬ ((((gammaMorphism.pow (m + 2)).expand [.a, .b]).length : ℤ) ∣
      c * (((pWord m).length + 3 : ℕ) : ℤ)) := by
  cases m with
  | zero =>
    have hlen := length_gamma_pow_ac_ab 0
    simp only [Nat.zero_add] at hlen ⊢
    have hp0 : (pWord 0).length = 1 := by simp
    have hp1 : (pWord 1).length = 7 := by rw [pWord_one]; rfl
    have hu14 : (((gammaMorphism.pow 2).expand [.a, .b]).length : ℤ) = 14 := by omega
    rw [hu14, hp0]
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  | succ j =>
    have hlen : ((gammaMorphism.pow (j + 3)).expand [.a, .c]).length =
          (pWord (j + 2)).length + 3 ∧
        ((gammaMorphism.pow (j + 3)).expand [.a, .b]).length =
          ((gammaMorphism.pow (j + 3)).expand [.a, .c]).length +
            ((pWord (j + 1)).length + 3) := length_gamma_pow_ac_ab (j + 1)
    have hp2 : (pWord (j + 2)).length =
        2 * (pWord (j + 1)).length + (pWord j).length + 6 := by
      rw [pWord_add_two_eq j]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hlt_p : (pWord j).length < (pWord (j + 1)).length := length_pWord_lt_succ j
    have hpos_p : 0 < (pWord j).length := length_pWord_pos j
    set d : ℤ := (((pWord (j + 1)).length + 3 : ℕ) : ℤ)
    set ulen : ℤ := (((gammaMorphism.pow (j + 3)).expand [.a, .b]).length : ℤ)
    have hu_eq : ulen = 3 * d + ((pWord j).length : ℤ) + 3 := by
      dsimp only [ulen, d]
      omega
    have hd_gt : ((pWord j).length : ℤ) + 3 < d := by dsimp only [d]; omega
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by nlinarith
    have hq_le : q ≤ 1 := by nlinarith
    have hq1 : q = 1 := by omega
    rw [hq1, mul_one] at hq
    have hc_cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma cong_caseR_impossible (m : ℕ) {A : ℤ}
    (hA_nn : 0 ≤ A)
    (hA_lt : A < 4 * (((gammaMorphism.pow (m + 2)).expand [.a, .c]).length : ℤ))
    (hv : A % (((gammaMorphism.pow (m + 2)).expand [.a, .c]).length : ℤ) = 2)
    (hu : A % (((gammaMorphism.pow (m + 2)).expand [.a, .b]).length : ℤ) =
      (((pWord m).length + 5 : ℕ) : ℤ)) : False := by
  have hlen := length_gamma_pow_ac_ab m
  set vlen : ℤ := (((gammaMorphism.pow (m + 2)).expand [.a, .c]).length : ℤ)
  set ulen : ℤ := (((gammaMorphism.pow (m + 2)).expand [.a, .b]).length : ℤ)
  set d : ℤ := (((pWord m).length + 3 : ℕ) : ℤ)
  have hv_pos : 4 ≤ vlen := by
    have := length_pWord_pos (m + 1)
    dsimp only [vlen]; omega
  have hu_eq : ulen = vlen + d := by dsimp only [ulen, vlen, d]; omega
  let r : ℤ := A / vlen
  have hA_eq : A = r * vlen + 2 := by
    have hdiv := Int.mul_ediv_add_emod A vlen
    rw [hv] at hdiv
    linarith
  have hr_nn : 0 ≤ r := by nlinarith
  have hr_le : r ≤ 3 := by nlinarith
  have hdvd_diff : ulen ∣ (A - (d + 2)) := by
    have hdiv := Int.mul_ediv_add_emod A ulen
    have hu' : A % ulen = d + 2 := by
      dsimp only [ulen, d]
      rw [hu]; push_cast; ring
    rw [hu'] at hdiv
    exact ⟨A / ulen, by linarith⟩
  have hdvd_prod : ulen ∣ (r + 1) * d := by
    have heq : (r + 1) * d = r * ulen - (A - (d + 2)) := by
      rw [hu_eq, hA_eq]; ring
    rw [heq]
    exact dvd_sub (dvd_mul_left ulen r) hdvd_diff
  exact dvd_mul_d_impossible m (by omega) (by omega) hdvd_prod

private lemma cong_caseL_eq_two_sub (m : ℕ) {A : ℤ}
    (hA_gt : -(6 : ℤ) * (((gammaMorphism.pow (m + 2)).expand [.a, .c]).length : ℤ) < A)
    (hA_lt : A < 2 * (((gammaMorphism.pow (m + 2)).expand [.a, .c]).length : ℤ))
    (hv : A % (((gammaMorphism.pow (m + 2)).expand [.a, .c]).length : ℤ) = 2)
    (hu : A % (((gammaMorphism.pow (m + 2)).expand [.a, .b]).length : ℤ) =
      (((pWord m).length + 5 : ℕ) : ℤ)) :
    A = 2 - (((gammaMorphism.pow (m + 2)).expand [.a, .c]).length : ℤ) := by
  have hlen := length_gamma_pow_ac_ab m
  set vlen : ℤ := (((gammaMorphism.pow (m + 2)).expand [.a, .c]).length : ℤ)
  set ulen : ℤ := (((gammaMorphism.pow (m + 2)).expand [.a, .b]).length : ℤ)
  set d : ℤ := (((pWord m).length + 3 : ℕ) : ℤ)
  have hv_pos : 4 ≤ vlen := by
    have := length_pWord_pos (m + 1)
    dsimp only [vlen]; omega
  have hu_eq : ulen = vlen + d := by dsimp only [ulen, vlen, d]; omega
  let r : ℤ := A / vlen
  have hA_eq : A = r * vlen + 2 := by
    have hdiv := Int.mul_ediv_add_emod A vlen
    rw [hv] at hdiv
    linarith
  have hr_ge : -6 ≤ r := by nlinarith
  have hr_le : r ≤ 1 := by nlinarith
  by_cases hr_neg1 : r = -1
  · rw [hA_eq, hr_neg1]; ring
  · exfalso
    have hdvd_diff : ulen ∣ (A - (d + 2)) := by
      have hdiv := Int.mul_ediv_add_emod A ulen
      have hu' : A % ulen = d + 2 := by
        dsimp only [ulen, d]
        rw [hu]; push_cast; ring
      rw [hu'] at hdiv
      exact ⟨A / ulen, by linarith⟩
    have hdvd_prod : ulen ∣ (r + 1) * d := by
      have heq : (r + 1) * d = r * ulen - (A - (d + 2)) := by
        rw [hu_eq, hA_eq]; ring
      rw [heq]
      exact dvd_sub (dvd_mul_left ulen r) hdvd_diff
    by_cases hpos : 0 ≤ r
    · exact dvd_mul_d_impossible m (by omega) (by omega) hdvd_prod
    · have hdvd_neg : ulen ∣ (-(r + 1)) * d := by
        rw [neg_mul]
        exact dvd_neg.2 hdvd_prod
      exact dvd_mul_d_impossible m (by omega) (by omega) hdvd_neg

/-! ### 3. Refutation of the Residual Left-Conjugacy Case `A = 2 - |γ^{m+2}(ac)|` -/

private lemma append_eq_of_length_eq {α : Type u} {a b c d : List α}
    (h : a ++ b = c ++ d) (hl : a.length = c.length) : a = c ∧ b = d := by
  have ha : a = c := by
    have ht := congrArg (List.take a.length) h
    rw [List.take_left, hl, List.take_left] at ht
    exact ht
  subst ha
  exact ⟨rfl, List.append_cancel_left h⟩

private lemma caseL_neg_one_impossible (m : ℕ)
    {φ : WordMorphism TernaryAlphabet}
    {p : List TernaryAlphabet} {q : TernaryAlphabet → List TernaryAlphabet}
    {w : List TernaryAlphabet}
    (hac : φ.mapLetter .a ++ φ.mapLetter .c = [.a, .c, .a] ++ pWord (m + 1))
    (hprim : IsPrimitiveWord ([.a, .c, .a] ++ pWord (m + 1)))
    (hp_pal : p.Palindrome)
    (hq_pal : ∀ x, (q x).Palindrome)
    (hconj : ∀ x, (p ++ q x) ++ w = w ++ φ.mapLetter x)
    (hp_pos : 1 ≤ p.length)
    (hqa_pos : 1 ≤ (q .a).length)
    (hqc_pos : 1 ≤ (q .c).length)
    (ha_even : (φ.mapLetter .a).length % 2 = 0)
    (hqa_odd : (q .a).length % 2 = 1)
    (hA : 2 * w.length = 2 * p.length + (q .a).length + (pWord (m + 1)).length) :
    False := by
  let aca : List TernaryAlphabet := [.a, .c, .a]
  let ac : List TernaryAlphabet := [.a, .c]
  let v : List TernaryAlphabet := aca ++ pWord (m + 1)
  have hlen_a : (φ.mapLetter .a).length = p.length + (q .a).length := by
    have hl := congrArg List.length (hconj .a)
    simp only [List.length_append] at hl; omega
  have hlen_c : (φ.mapLetter .c).length = p.length + (q .c).length := by
    have hl := congrArg List.length (hconj .c)
    simp only [List.length_append] at hl; omega
  have hv_len : (φ.mapLetter .a).length + (φ.mapLetter .c).length =
      (pWord (m + 1)).length + 3 := by
    have hl := congrArg List.length hac
    simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega
  have hpm_pos : 0 < (pWord (m + 1)).length := length_pWord_pos (m + 1)
  have hqa_le_pm : (q .a).length ≤ (pWord (m + 1)).length := by omega
  have hp_lt_w : p.length < w.length := by omega
  -- Factor `w = p ++ w'`.
  let w' : List TernaryAlphabet := w.drop p.length
  have hw_eq : w = p ++ w' := by
    have ha := hconj .a
    have ht := congrArg (List.take p.length) ha
    rw [List.append_assoc, List.take_left, List.take_append_of_le_length (by omega)] at ht
    rw [ht]
    exact (List.take_append_drop p.length w).symm
  have hw'_len : 2 * w'.length = (q .a).length + (pWord (m + 1)).length := by
    have hl : w.length = p.length + w'.length := by rw [hw_eq, List.length_append]
    omega
  have hconj' : ∀ x, q x ++ p ++ w' = w' ++ φ.mapLetter x := fun x ↦ by
    have hx := hconj x
    rw [hw_eq] at hx
    simp only [List.append_assoc] at hx
    have h1 := List.append_cancel_left hx
    simpa [List.append_assoc] using h1
  -- Conjugacy on `ac`: `(q a ++ p ++ q c ++ p) ++ w' = w' ++ v`.
  have hconj_ac : (q .a ++ p ++ q .c ++ p) ++ w' = w' ++ v := by
    change (q .a ++ p ++ q .c ++ p) ++ w' = w' ++ (aca ++ pWord (m + 1))
    rw [← hac]
    calc
      (q .a ++ p ++ q .c ++ p) ++ w'
          = (q .a ++ p) ++ ((q .c ++ p) ++ w') := by simp [List.append_assoc]
      _ = (q .a ++ p) ++ (w' ++ φ.mapLetter .c) := by rw [hconj' .c]
      _ = ((q .a ++ p) ++ w') ++ φ.mapLetter .c := by simp [List.append_assoc]
      _ = (w' ++ φ.mapLetter .a) ++ φ.mapLetter .c := by rw [hconj' .a]
      _ = w' ++ (φ.mapLetter .a ++ φ.mapLetter .c) := by simp [List.append_assoc]
  have hv_len' : v.length = (pWord (m + 1)).length + 3 := by
    simp only [v, aca, List.length_append, List.length_cons, List.length_nil]
    omega
  have hw'_lt_v : w'.length < v.length := by omega
  -- Factor `v = X ++ w'` and `w' = q a ++ t`.
  let X : List TernaryAlphabet := v.take (v.length - w'.length)
  have hX_len : X.length = v.length - w'.length := by
    rw [List.length_take]; omega
  have hv_Xw' : v = X ++ w' := by
    have hlen_lhs : (q .a ++ p ++ q .c ++ p).length = v.length := by
      have hl := congrArg List.length hconj_ac
      simp only [List.length_append] at hl ⊢; omega
    have hdrop_ac := congrArg (List.drop v.length) hconj_ac
    rw [← hlen_lhs, List.drop_left, hlen_lhs] at hdrop_ac
    rw [List.drop_append] at hdrop_ac
    have hle1 : w'.length ≤ v.length := by omega
    simp only [List.drop_eq_nil_of_le hle1, List.nil_append] at hdrop_ac
    have hv_td := (List.take_append_drop (v.length - w'.length) v).symm
    rw [← hdrop_ac] at hv_td
    exact hv_td
  have hqac_w'X : q .a ++ p ++ q .c ++ p = w' ++ X := by
    have h1 : (q .a ++ p ++ q .c ++ p) ++ w' = (w' ++ X) ++ w' := by
      rw [hconj_ac, hv_Xw', List.append_assoc]
    exact List.append_cancel_right h1
  have hqa_le_w' : (q .a).length ≤ w'.length := by omega
  let t : List TernaryAlphabet := w'.drop (q .a).length
  have hw'_qat : w' = q .a ++ t := by
    have ht := congrArg (List.take (q .a).length) hqac_w'X
    rw [List.append_assoc, List.append_assoc, List.take_left,
      List.take_append_of_le_length hqa_le_w'] at ht
    rw [ht]
    exact (List.take_append_drop (q .a).length w').symm
  have ht_len : t.length = w'.length - (q .a).length := by
    have hl : w'.length = (q .a).length + t.length := by rw [hw'_qat, List.length_append]
    omega
  have hX_len' : X.length = 3 + t.length := by omega
  -- Factor `X = aca ++ s` and deduce `pWord (m + 1) = t.reverse ++ q a ++ t`.
  let s : List TernaryAlphabet := X.drop 3
  have hX_eq : X = aca ++ s := by
    have h1 : aca ++ pWord (m + 1) = X ++ w' := hv_Xw'
    have ht := congrArg (List.take aca.length) h1
    rw [List.take_left, List.take_append_of_le_length (by simp [aca]; omega)] at ht
    have hlen3 : aca.length = 3 := rfl
    rw [hlen3] at ht
    rw [ht]
    exact (List.take_append_drop 3 X).symm
  have hs_len : s.length = t.length := by
    have hl : X.length = 3 + s.length := by rw [hX_eq, List.length_append]; rfl
    omega
  have hpm_eq : pWord (m + 1) = s ++ q .a ++ t := by
    have h1 : aca ++ pWord (m + 1) = aca ++ (s ++ q .a ++ t) := by
      change v = aca ++ (s ++ q .a ++ t)
      rw [hv_Xw', hX_eq, hw'_qat]; simp [List.append_assoc]
    exact List.append_cancel_left h1
  have hs_eq_rev : s = t.reverse := by
    have hrev := reverse_pWord (m + 1)
    rw [hpm_eq] at hrev
    simp only [List.reverse_append, (hq_pal .a).reverse_eq, List.append_assoc] at hrev
    have hsplit := append_eq_of_length_eq hrev (by simp [hs_len])
    exact hsplit.1.symm
  have hpm_sym : pWord (m + 1) = t.reverse ++ q .a ++ t := by rwa [hs_eq_rev] at hpm_eq
  have hpqcp : p ++ q .c ++ p = t ++ aca ++ t.reverse := by
    have h1 : q .a ++ (p ++ q .c ++ p) = q .a ++ (t ++ aca ++ t.reverse) := by
      have h2 := hqac_w'X
      rw [hw'_qat, hX_eq, hs_eq_rev] at h2
      simpa [List.append_assoc] using h2
    exact List.append_cancel_left h1
  have hpqat : p ++ q .a ++ t = t ++ φ.mapLetter .a := by
    have h1 := hconj' .a
    rw [hw'_qat] at h1
    have h2 : q .a ++ (p ++ q .a ++ t) = q .a ++ (t ++ φ.mapLetter .a) := by
      simpa [List.append_assoc] using h1
    exact List.append_cancel_left h2
  have h2p_qc : 2 * p.length + (q .c).length = 2 * t.length + 3 := by
    have hl := congrArg List.length hpqcp
    simp only [aca, List.length_append, List.length_cons, List.length_nil,
      List.length_reverse] at hl
    omega
  have ha_ne : φ.mapLetter .a ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hc_ne : φ.mapLetter .c ≠ [] := List.ne_nil_of_length_pos (by omega)
  -- Split into `|p| ≤ |t|` (Subcase 1) and `|p| = |t| + 1` (Subcase 2).
  by_cases hpt : p.length ≤ t.length
  · -- Subcase 1: `t = p ++ r`, giving `pWord (m + 1) = P ++ φ(a)` for `P = r.reverse ++ p ++ r`.
    let r : List TernaryAlphabet := t.drop p.length
    have ht_pr : t = p ++ r := by
      have htake := congrArg (List.take p.length) hpqcp
      rw [List.append_assoc, List.take_left, List.append_assoc,
        List.take_append_of_le_length hpt] at htake
      rw [htake]
      exact (List.take_append_drop p.length t).symm
    have ht_rev : t.reverse = r.reverse ++ p := by
      rw [ht_pr, List.reverse_append, hp_pal.reverse_eq]
    have hqapr : q .a ++ p ++ r = r ++ φ.mapLetter .a := by
      have h1 := hpqat
      rw [ht_pr] at h1
      have h2 : p ++ (q .a ++ p ++ r) = p ++ (r ++ φ.mapLetter .a) := by
        simpa [List.append_assoc] using h1
      exact List.append_cancel_left h2
    let P : List TernaryAlphabet := r.reverse ++ p ++ r
    have hP_pal : P.Palindrome := by
      rw [List.Palindrome.iff_reverse_eq]
      simp [P, hp_pal.reverse_eq, List.append_assoc]
    have hpm_P : pWord (m + 1) = P ++ φ.mapLetter .a := by
      rw [hpm_sym, ht_rev, ht_pr]
      calc
        r.reverse ++ p ++ q .a ++ (p ++ r)
            = r.reverse ++ p ++ (q .a ++ p ++ r) := by simp [List.append_assoc]
        _ = r.reverse ++ p ++ (r ++ φ.mapLetter .a) := by rw [hqapr]
        _ = P ++ φ.mapLetter .a := by simp [P, List.append_assoc]
    have hpm_revP : pWord (m + 1) = (φ.mapLetter .a).reverse ++ P := by
      have hrev := reverse_pWord (m + 1)
      conv_lhs at hrev => rw [hpm_P]
      rw [List.reverse_append, hP_pal.reverse_eq] at hrev
      exact hrev.symm
    have ha_ge3 : 3 ≤ (φ.mapLetter .a).length := by
      by_contra hlt3
      have ha2 : (φ.mapLetter .a).length = 2 := by omega
      rcases List.length_eq_two.1 ha2 with ⟨x1, x2, hxa⟩
      have h1 := hac
      rw [hxa] at h1
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
      rcases h1 with ⟨rfl, rfl, _⟩
      have h2 := hpm_revP
      rw [hxa] at h2
      rcases b_isPrefix_pWord (m + 1) with ⟨tail, htail⟩
      rw [h2] at htail
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.cons.injEq] at htail
      exact absurd htail.1 (by decide)
    -- Write `φ(a) = aca ++ u₂`; then `u₂` is a palindrome and `φ(c) = aca ++ P`.
    let u₂ : List TernaryAlphabet := (φ.mapLetter .a).drop 3
    have ha_eq : φ.mapLetter .a = aca ++ u₂ := by
      have h1 : φ.mapLetter .a ++ φ.mapLetter .c = aca ++ pWord (m + 1) := hac
      have htake := congrArg (List.take aca.length) h1
      rw [List.take_left, List.take_append_of_le_length (by simp [aca]; omega)] at htake
      have hlen3 : aca.length = 3 := rfl
      rw [hlen3] at htake
      rw [← htake]
      exact (List.take_append_drop 3 (φ.mapLetter .a)).symm
    have hv_eq1 : aca ++ u₂ ++ φ.mapLetter .c = aca ++ u₂.reverse ++ (aca ++ P) := by
      have h1 : φ.mapLetter .a ++ φ.mapLetter .c = aca ++ ((φ.mapLetter .a).reverse ++ P) := by
        rw [hac, hpm_revP]
      rw [ha_eq] at h1
      have hrev_aca : aca.reverse = aca := rfl
      simp only [List.reverse_append, hrev_aca, List.append_assoc] at h1
      simpa only [List.append_assoc] using h1
    have hsplit := append_eq_of_length_eq hv_eq1 (by simp)
    have hc_eq : φ.mapLetter .c = aca ++ P := hsplit.2
    have hcomm : φ.mapLetter .a ++ φ.mapLetter .c = φ.mapLetter .c ++ φ.mapLetter .a := by
      rw [hac, hpm_P, hc_eq]
      simp only [aca, List.append_assoc]
    rw [← hac] at hprim
    exact not_isPrimitiveWord_of_comm ha_ne hc_ne hcomm hprim
  · -- Subcase 2: `|p| = |t| + 1`, `|q c| = 1`, so `p = t ++ [a] = [a] ++ t.reverse`, `q c = [c]`.
    have hp_eq_len : p.length = t.length + 1 := by omega
    have hqc_eq_len : (q .c).length = 1 := by omega
    have hp_ta : p = t ++ [.a] ∧ q .c ++ p = [.c, .a] ++ t.reverse := by
      have h1 : p ++ (q .c ++ p) = (t ++ [.a]) ++ ([.c, .a] ++ t.reverse) := by
        simpa [aca, List.append_assoc] using hpqcp
      exact append_eq_of_length_eq h1 (by simp [hp_eq_len])
    have hp_ta' : p = t ++ [.a] := hp_ta.1
    have hta_rev : t ++ [.a] = [.a] ++ t.reverse := by
      have hrev := hp_pal.reverse_eq
      rw [hp_ta', List.reverse_append] at hrev
      exact hrev.symm
    have ha_eq : φ.mapLetter .a = [.a] ++ q .a ++ t := by
      have h1 := hpqat
      rw [hp_ta'] at h1
      have h2 : t ++ ([.a] ++ q .a ++ t) = t ++ φ.mapLetter .a := by
        simpa [List.append_assoc] using h1
      exact (List.append_cancel_left h2).symm
    have hv_act : aca ++ pWord (m + 1) = (ac ++ t) ++ φ.mapLetter .a := by
      rw [hpm_sym, ha_eq]
      calc
        aca ++ (t.reverse ++ q .a ++ t)
            = ac ++ (([.a] ++ t.reverse) ++ q .a ++ t) := by simp [aca, ac, List.append_assoc]
        _ = ac ++ ((t ++ [.a]) ++ q .a ++ t) := by rw [← hta_rev]
        _ = (ac ++ t) ++ ([.a] ++ q .a ++ t) := by simp [List.append_assoc]
    have hact_len : (ac ++ t).length = (φ.mapLetter .c).length := by
      simp only [ac, List.length_append, List.length_cons, List.length_nil]; omega
    by_cases hqa1 : (q .a).length = 1
    · have ha_len_eq : (φ.mapLetter .a).length = (ac ++ t).length := by
        rw [ha_eq]; simp [ac, hqa1]; omega
      have hsplit := append_eq_of_length_eq (hac.trans hv_act) ha_len_eq
      have hcomm : φ.mapLetter .a ++ φ.mapLetter .c = φ.mapLetter .c ++ φ.mapLetter .a := by
        rw [hsplit.2]
      rw [← hac] at hprim
      exact not_isPrimitiveWord_of_comm ha_ne hc_ne hcomm hprim
    · have hqa3 : 3 ≤ (q .a).length := by omega
      let ca : List TernaryAlphabet := [.c, .a]
      have hqa_pref : ca <+: q .a := by
        have h1 : [.a] ++ (q .a ++ t ++ φ.mapLetter .c) = [.a] ++ (ca ++ pWord (m + 1)) := by
          have h2 := hac
          rw [ha_eq] at h2
          simpa [ca, List.append_assoc] using h2
        have h2 := List.append_cancel_left h1
        have htake := congrArg (List.take ca.length) h2
        rw [List.append_assoc, List.take_append_of_le_length (by simp [ca]; omega),
          List.take_left] at htake
        rw [← htake]
        exact List.take_prefix _ _
      rcases hqa_pref with ⟨qrest, hqrest⟩
      have hqa_suf : q .a = qrest.reverse ++ ac := by
        have hrev := (hq_pal .a).reverse_eq
        conv_lhs at hrev => rw [← hqrest]
        have hrev_ca : ca.reverse = ac := rfl
        rw [List.reverse_append, hrev_ca] at hrev
        exact hrev.symm
      have hv_ends : aca ++ pWord (m + 1) =
          (aca ++ t.reverse ++ qrest.reverse) ++ (ac ++ t) := by
        rw [hpm_sym, hqa_suf]
        simp [List.append_assoc]
      have hsplit := append_eq_of_length_eq (hac.trans hv_ends) (by
        have hl := congrArg List.length (hac.trans hv_ends)
        rw [List.length_append, List.length_append] at hl
        omega)
      have hc_eq : φ.mapLetter .c = ac ++ t := hsplit.2
      have hcomm : φ.mapLetter .a ++ φ.mapLetter .c = φ.mapLetter .c ++ φ.mapLetter .a := by
        rw [hac, hv_act, hc_eq]
      rw [← hac] at hprim
      exact not_isPrimitiveWord_of_comm ha_ne hc_ne hcomm hprim

/-! ### 4. Even-Length Case and Full Proposition 19 (`article.tex:884-953`) -/

private lemma palindrome_p_q_p {α : Type u} {p q : List α}
    (hp : p.Palindrome) (hq : q.Palindrome) : (p ++ q ++ p).Palindrome := by
  rw [List.Palindrome.iff_reverse_eq]
  simp [hp.reverse_eq, hq.reverse_eq, List.append_assoc]

private lemma pointOfSymmetry_int_mod {α : Type u} {w : List α} {A : ℤ} {a : ℕ}
    (hsym : HasPointOfSymmetry w ((A.emod (w.length : ℤ)).toNat))
    (huniq : ∀ b, HasPointOfSymmetry w b → b = a) :
    A % (w.length : ℤ) = (a : ℤ) := by
  have hw_pos : 0 < w.length := Nat.zero_lt_of_lt (hasPointOfSymmetry_iff.1 hsym).1
  have hw_int_pos : (0 : ℤ) < (w.length : ℤ) := by exact_mod_cast hw_pos
  have hnonneg : 0 ≤ A % (w.length : ℤ) := Int.emod_nonneg A (ne_of_gt hw_int_pos)
  have heq : ((A.emod (w.length : ℤ)).toNat) = a := huniq _ hsym
  change A % (w.length : ℤ) = (a : ℤ)
  rw [← Int.toNat_of_nonneg hnonneg]
  exact congrArg (fun n : ℕ ↦ (n : ℤ)) heq

private lemma int_emod_toNat_add_two_mul_aux {A : ℤ} {u_len n : ℕ} (hn : 0 < n) :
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

private lemma int_emod_toNat_sub_two_mul_aux {A : ℤ} {u_len n : ℕ} (hn : 0 < n) :
    ((((A.emod (n : ℤ)).toNat : ℤ) - 2 * (u_len : ℤ)).emod (n : ℤ)).toNat =
      (((A - 2 * (u_len : ℤ)).emod (n : ℤ)).toNat) := by
  have hn_int : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnonneg1 : 0 ≤ A % (n : ℤ) := Int.emod_nonneg A (ne_of_gt hn_int)
  change ((((A % (n : ℤ)).toNat : ℤ) - 2 * (u_len : ℤ)) % (n : ℤ)).toNat =
    ((A - 2 * (u_len : ℤ)) % (n : ℤ)).toNat
  rw [Int.toNat_of_nonneg hnonneg1, Int.emod_sub_emod]

/-- Even-length case of **Proposition 19** (`article.tex:884-953`):
if `φ ∈ Stab(x_γ)`, `φ ≠ Id`, and `|φ(a)|` is even, then `φ` does not have a conjugate in class `P`.
-/
theorem not_hasConjugateInClassP_of_memStabilizer_xGamma_even
    {φ : WordMorphism TernaryAlphabet} (hφ : MemStabilizer xGamma φ) (hne : φ ≠ WordMorphism.id)
    (heven : (φ.mapLetter .a).length % 2 = 0) :
    ¬ HasConjugateInClassP φ := by
  intro hP
  rcases (memStabilizer_xGamma_iff_exists_pow_gamma φ).1 hφ with ⟨k, hk⟩
  have hab : φ.expand [.a, .b] = (gammaMorphism.pow k).expand [.a, .b] := by
    have h1 := congrArg (fun π ↦ π.mapLetter .y) hk
    simpa using h1
  have hac : φ.expand [.a, .c] = (gammaMorphism.pow k).expand [.a, .c] := by
    have h1 := congrArg (fun π ↦ π.mapLetter .x) hk
    simpa using h1
  have hk1 : 1 ≤ k := one_le_of_expand_eq_gamma_pow hab hac hne hP
  rcases k with _ | _ | m
  · omega
  · exact not_hasConjugateInClassP_of_pow_one hk hP
  · rcases hasConjugateInClassP_iff.1 hP with ⟨φ', hconj, hclass⟩
    rcases isInClassP_iff.1 hclass with ⟨p, hp_pal, hq_ex⟩
    rcases hq_ex .a with ⟨qa, hqa_pal, hφ'a⟩
    rcases hq_ex .b with ⟨qb, hqb_pal, hφ'b⟩
    rcases hq_ex .c with ⟨qc, hqc_pal, hφ'c⟩
    let q : TernaryAlphabet → List TernaryAlphabet
      | .a => qa
      | .b => qb
      | .c => qc
    have hq_pal : ∀ x, (q x).Palindrome := fun x ↦ by cases x <;> assumption
    have hφ' : ∀ x, φ'.mapLetter x = p ++ q x := fun x ↦ by cases x <;> assumption
    have hq_odd := length_q_mod_two_of_classP_witness hab hac hconj hq_pal hφ'
    have hqa_odd : (q .a).length % 2 = 1 := hq_odd.1
    have hqb_odd : (q .b).length % 2 = 1 := hq_odd.2.1
    have hqc_odd : (q .c).length % 2 = 1 := hq_odd.2.2
    have hqa_pos : 1 ≤ (q .a).length := by omega
    have hqb_pos : 1 ≤ (q .b).length := by omega
    have hqc_pos : 1 ≤ (q .c).length := by omega
    set u := (gammaMorphism.pow (m + 2)).expand [.a, .b]
    set v := (gammaMorphism.pow (m + 2)).expand [.a, .c]
    have hlen_ac_ab : v.length = (pWord (m + 1)).length + 3 ∧
        u.length = v.length + ((pWord m).length + 3) := length_gamma_pow_ac_ab m
    have hu_pos : 0 < u.length := by have := length_pWord_pos (m + 1); omega
    have hv_pos : 0 < v.length := by have := length_pWord_pos (m + 1); omega
    -- `φ'(ab) = (p q_a p) q_b` and `φ'(ac) = (p q_a p) q_c` share symmetry point `|p q_a p| - 1`.
    let P₀ : List TernaryAlphabet := p ++ q .a ++ p
    have hP₀_pal : P₀.Palindrome := palindrome_p_q_p hp_pal (hq_pal .a)
    have hP₀_pos : 1 ≤ P₀.length := by simp [P₀]; omega
    let s : ℕ := P₀.length - 1
    have hφ'_ab : φ'.expand [.a, .b] = P₀ ++ q .b := by
      simp [P₀, WordMorphism.expand_cons, hφ', List.append_assoc]
    have hφ'_ac : φ'.expand [.a, .c] = P₀ ++ q .c := by
      simp [P₀, WordMorphism.expand_cons, hφ', List.append_assoc]
    have hsym'_ab : HasPointOfSymmetry (φ'.expand [.a, .b]) s := by
      rw [hasPointOfSymmetry_iff_exists_palindromes]
      exact ⟨P₀, q .b, hP₀_pal, hq_pal .b, by omega, hφ'_ab⟩
    have hsym'_ac : HasPointOfSymmetry (φ'.expand [.a, .c]) s := by
      rw [hasPointOfSymmetry_iff_exists_palindromes]
      exact ⟨P₀, q .c, hP₀_pal, hq_pal .c, by omega, hφ'_ac⟩
    rcases areConjugateMorphisms_iff.1 hconj with hR | hL
    · -- Case R: `φ(x) ++ w = w ++ φ'(x)`.
      rcases isRightConjugateMorphism_iff.1 hR with ⟨w, hw⟩
      have hw_words : ∀ x, φ.expand x ++ w = w ++ φ'.expand x := by
        intro x
        induction x with
        | nil => simp
        | cons x xs ih =>
          rw [WordMorphism.expand_cons, WordMorphism.expand_cons, List.append_assoc, ih,
            ← List.append_assoc, hw x, List.append_assoc]
      have hwu : u ++ w = w ++ φ'.expand [.a, .b] := by simpa [hab] using hw_words [.a, .b]
      have hwv : v ++ w = w ++ φ'.expand [.a, .c] := by simpa [hac] using hw_words [.a, .c]
      have hlen_u' : (φ'.expand [.a, .b]).length = u.length := by
        have hl := congrArg List.length hwu; simp only [List.length_append] at hl; omega
      have hlen_v' : (φ'.expand [.a, .c]).length = v.length := by
        have hl := congrArg List.length hwv; simp only [List.length_append] at hl; omega
      have hsym_u := hasPointOfSymmetry_of_conjugate_left hwu.symm hsym'_ab
      have hsym_v := hasPointOfSymmetry_of_conjugate_left hwv.symm hsym'_ac
      rw [hlen_u'] at hsym_u
      rw [hlen_v'] at hsym_v
      have hs_lt_u : s < u.length := by
        have hl := congrArg List.length hφ'_ab; simp only [List.length_append] at hl; omega
      have hs_lt_v : s < v.length := by
        have hl := congrArg List.length hφ'_ac; simp only [List.length_append] at hl; omega
      have hs_emod_u : ((s : ℤ).emod (u.length : ℤ)).toNat = s := by
        change ((s : ℤ) % (u.length : ℤ)).toNat = s
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hs_lt_u)]; omega
      have hs_emod_v : ((s : ℤ).emod (v.length : ℤ)).toNat = s := by
        change ((s : ℤ) % (v.length : ℤ)).toNat = s
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hs_lt_v)]; omega
      rw [← hs_emod_u, int_emod_toNat_add_two_mul_aux hu_pos] at hsym_u
      rw [← hs_emod_v, int_emod_toNat_add_two_mul_aux hv_pos] at hsym_v
      let A : ℤ := (s : ℤ) + 2 * (w.length : ℤ)
      have hA_u : A % (u.length : ℤ) = (((pWord m).length + 5 : ℕ) : ℤ) :=
        pointOfSymmetry_int_mod hsym_u (fun _ hb ↦ unique_pointOfSymmetry_gamma_pow_ab m hb)
      have hA_v : A % (v.length : ℤ) = 2 := by
        simpa using pointOfSymmetry_int_mod hsym_v
          (fun _ hb ↦ unique_pointOfSymmetry_gamma_pow_ac (m + 1) hb)
      have hw_lt : w.length < v.length := length_lt_of_right_conj_gamma_pow m hwu hwv
      have hA_lt : A < 4 * (v.length : ℤ) := by dsimp only [A]; omega
      exact cong_caseR_impossible m (by dsimp only [A]; omega) hA_lt hA_v hA_u
    · -- Case L: `φ'(x) ++ w = w ++ φ(x)`.
      rcases isRightConjugateMorphism_iff.1 hL with ⟨w, hw⟩
      have hw_words : ∀ x, φ'.expand x ++ w = w ++ φ.expand x := by
        intro x
        induction x with
        | nil => simp
        | cons x xs ih =>
          rw [WordMorphism.expand_cons, WordMorphism.expand_cons, List.append_assoc, ih,
            ← List.append_assoc, hw x, List.append_assoc]
      have hwu : φ'.expand [.a, .b] ++ w = w ++ u := by simpa [hab] using hw_words [.a, .b]
      have hwv : φ'.expand [.a, .c] ++ w = w ++ v := by simpa [hac] using hw_words [.a, .c]
      have hlen_u' : (φ'.expand [.a, .b]).length = u.length := by
        have hl := congrArg List.length hwu; simp only [List.length_append] at hl; omega
      have hlen_v' : (φ'.expand [.a, .c]).length = v.length := by
        have hl := congrArg List.length hwv; simp only [List.length_append] at hl; omega
      have hsym_u := hasPointOfSymmetry_of_conjugate_right hwu hsym'_ab
      have hsym_v := hasPointOfSymmetry_of_conjugate_right hwv hsym'_ac
      rw [hlen_u'] at hsym_u
      rw [hlen_v'] at hsym_v
      have hs_lt_u : s < u.length := by
        have hl := congrArg List.length hφ'_ab; simp only [List.length_append] at hl; omega
      have hs_lt_v : s < v.length := by
        have hl := congrArg List.length hφ'_ac; simp only [List.length_append] at hl; omega
      have hs_emod_u : ((s : ℤ).emod (u.length : ℤ)).toNat = s := by
        change ((s : ℤ) % (u.length : ℤ)).toNat = s
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hs_lt_u)]; omega
      have hs_emod_v : ((s : ℤ).emod (v.length : ℤ)).toNat = s := by
        change ((s : ℤ) % (v.length : ℤ)).toNat = s
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hs_lt_v)]; omega
      rw [← hs_emod_u, int_emod_toNat_sub_two_mul_aux hu_pos] at hsym_u
      rw [← hs_emod_v, int_emod_toNat_sub_two_mul_aux hv_pos] at hsym_v
      let A : ℤ := (s : ℤ) - 2 * (w.length : ℤ)
      have hA_u : A % (u.length : ℤ) = (((pWord m).length + 5 : ℕ) : ℤ) :=
        pointOfSymmetry_int_mod hsym_u (fun _ hb ↦ unique_pointOfSymmetry_gamma_pow_ab m hb)
      have hA_v : A % (v.length : ℤ) = 2 := by
        simpa using pointOfSymmetry_int_mod hsym_v
          (fun _ hb ↦ unique_pointOfSymmetry_gamma_pow_ac (m + 1) hb)
      have hv_lt_u : v.length < u.length := by
        have := length_pWord_pos m; omega
      have hu_lt_2v : u.length < 2 * v.length := by
        have := length_pWord_lt_succ m; omega
      have hw_lt : w.length < u.length + v.length - Nat.gcd u.length v.length :=
        length_lt_of_left_conj_primitive (isPrimitiveWord_gamma_pow_ac (m + 2))
          hv_lt_u hu_lt_2v hwu hwv
      have hA_gt : -(6 : ℤ) * (v.length : ℤ) < A := by dsimp only [A]; omega
      have hA_lt : A < 2 * (v.length : ℤ) := by dsimp only [A]; omega
      have hA_eq : A = 2 - (v.length : ℤ) :=
        cong_caseL_eq_two_sub m hA_gt hA_lt hA_v hA_u
      have hp_odd : p.length % 2 = 1 := by
        have hl := congrArg List.length (hw .a)
        rw [hφ' .a] at hl
        simp only [List.length_append] at hl
        omega
      have hp_pos : 1 ≤ p.length := by omega
      have h2w : 2 * w.length = 2 * p.length + (q .a).length + (pWord (m + 1)).length := by
        have hs_eq : s = 2 * p.length + (q .a).length - 1 := by
          simp only [s, P₀, List.length_append]; omega
        dsimp only [A] at hA_eq
        omega
      have hac' : φ.mapLetter .a ++ φ.mapLetter .c = [.a, .c, .a] ++ pWord (m + 1) := by
        have h1 := hac.trans (gamma_pow_ac_eq (m + 1))
        simpa [WordMorphism.expand_cons, WordMorphism.expand_nil] using h1
      have hprim' : IsPrimitiveWord ([.a, .c, .a] ++ pWord (m + 1)) := by
        rw [← gamma_pow_ac_eq (m + 1)]
        exact isPrimitiveWord_gamma_pow_ac (m + 2)
      have hconj_pq : ∀ x, (p ++ q x) ++ w = w ++ φ.mapLetter x := fun x ↦ by
        simpa [hφ' x] using hw x
      exact caseL_neg_one_impossible m hac' hprim' hp_pal hq_pal hconj_pq
        hp_pos hqa_pos hqc_pos heven hqa_odd h2w

/-- **Proposition 19** (`article.tex:884-953`):
If `φ ∈ Stab(x_γ)` and `φ ≠ Id`, then `φ` does not have a conjugate in class `P`. -/
theorem not_hasConjugateInClassP_of_memStabilizer_xGamma
    {φ : WordMorphism TernaryAlphabet} (hφ : MemStabilizer xGamma φ) (hne : φ ≠ WordMorphism.id) :
    ¬ HasConjugateInClassP φ := by
  rcases odd_or_even_length_of_memStabilizer_xGamma hφ with ⟨hodd, _, _⟩ | ⟨heven, _, _⟩
  · exact not_hasConjugateInClassP_of_memStabilizer_xGamma_odd hφ hne hodd
  · exact not_hasConjugateInClassP_of_memStabilizer_xGamma_even hφ hne heven

/-! ### 5. Theorem 10, Disproof of Conjecture 1, and Non-Rigidity of `x_γ` -/

/-- **Theorem 10** (`article.tex:465-469`):
The fixed point `x_γ` of the primitive morphism `γ` is palindromic, but none of the morphisms
`φ ∈ Stab(x_γ)` with `φ ≠ Id` has a conjugate in class `P`. -/
theorem theorem_main :
    IsPrimitiveMorphism gammaMorphism ∧
      IsPalindromicInfiniteWord xGamma ∧
      ∀ φ ∈ StabilizerSet xGamma, φ ≠ WordMorphism.id → ¬ HasConjugateInClassP φ :=
  ⟨isPrimitiveMorphism_gammaMorphism, isPalindromicInfiniteWord_xGamma,
    fun _ hφ hne ↦ not_hasConjugateInClassP_of_memStabilizer_xGamma
      (mem_stabilizerSet_iff.1 hφ) hne⟩

/-- Disproof of **Conjecture 1** (`article.tex:162-166`):
The corrected Hof–Knill–Simon conjecture fails over a ternary alphabet. -/
theorem not_hofKnillSimonCorrectedConjecture_ternary :
    ¬ HofKnillSimonCorrectedConjecture TernaryAlphabet := by
  intro hconj
  rw [hofKnillSimonCorrectedConjecture_def] at hconj
  have hiff := hconj gammaMorphism .a isProlongable_gammaMorphism isPrimitiveMorphism_gammaMorphism
  have hpal : IsPalindromicInfiniteWord (gammaMorphism.fixedPoint isProlongable_gammaMorphism) := by
    simpa [xGamma_def] using isPalindromicInfiniteWord_xGamma
  rcases hiff.1 hpal with ⟨φ, hφ_mem, hne, hP⟩
  exact not_hasConjugateInClassP_of_memStabilizer_xGamma
    (by simpa [xGamma_def] using hφ_mem) hne hP

private lemma compLeft_pi_pow_eq_gamma_pow_mul {ψ : WordMorphism TernaryAlphabet} {d k : ℕ}
    (hψ : HeteroWordMorphism.compLeft ψ piMorphism =
      HeteroWordMorphism.compLeft (gammaMorphism.pow d) piMorphism) :
    HeteroWordMorphism.compLeft (ψ.pow k) piMorphism =
      HeteroWordMorphism.compLeft (gammaMorphism.pow (k * d)) piMorphism := by
  induction k with
  | zero =>
    simp only [WordMorphism.pow_zero, Nat.zero_mul]
  | succ k ih =>
    refine HeteroWordMorphism.ext (funext fun b ↦ ?_)
    have h1 := congrArg (fun π ↦ π.mapLetter b) ih
    have h2 := congrArg (fun π ↦ π.mapLetter b)
      (gamma_pow_compLeft_pi_eq_pi_compRight_mu_pow (k * d))
    simp only [HeteroWordMorphism.compLeft_mapLetter,
      HeteroWordMorphism.compRight_mapLetter] at h1 h2 ⊢
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, h1, h2,
      ← HeteroWordMorphism.expand_compLeft, hψ, HeteroWordMorphism.expand_compLeft,
      ← h2, ← WordMorphism.expand_comp, ← WordMorphism.pow_add,
      show d + k * d = (k + 1) * d by ring]

private lemma length_muMorphism_pow_x_strictMono_aux :
    StrictMono (fun k : ℕ ↦ ((muMorphism.pow k).mapLetter .x).length) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [WordMorphism.pow_succ, WordMorphism.comp_mapLetter]
  have hpos : 0 < ((muMorphism.pow k).mapLetter .x).length := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [WordMorphism.pow_succ, WordMorphism.comp_mapLetter]
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos ih) with ⟨b, w, hw⟩
      rw [hw]; cases b <;> simp [WordMorphism.expand_cons]
  have hge : ∀ w : List BinaryAlphabet, 2 * w.length ≤ (muMorphism.expand w).length := by
    intro w
    induction w with
    | nil => simp
    | cons b w ih => cases b <;> simp [WordMorphism.expand_cons] <;> omega
  have h2 := hge ((muMorphism.pow k).mapLetter .x)
  omega

private lemma gamma_pow_compLeft_pi_inj_aux {j k : ℕ}
    (h : HeteroWordMorphism.compLeft (gammaMorphism.pow j) piMorphism =
      HeteroWordMorphism.compLeft (gammaMorphism.pow k) piMorphism) : j = k := by
  rw [gamma_pow_compLeft_pi_eq_pi_compRight_mu_pow,
    gamma_pow_compLeft_pi_eq_pi_compRight_mu_pow] at h
  have hx := congrArg (fun π ↦ π.mapLetter .x) h
  simp only [HeteroWordMorphism.compRight_mapLetter] at hx
  exact length_muMorphism_pow_x_strictMono_aux.injective
    (congrArg List.length (piMorphism_expand_injective hx))

/-- Section 4 (`article.tex:961`): the fixed point `x_γ` is not rigid (its stabilizer is not
cyclic, since it contains distinct morphisms `γ₀ ≠ γ₁` both satisfying `φ ∘ π = γ ∘ π`). -/
theorem not_isRigidWord_xGamma : ¬ IsRigidWord xGamma := by
  rw [isRigidWord_iff]
  rintro ⟨ψ, hψ_set⟩
  have hψ_mem : MemStabilizer xGamma ψ := by
    have h1 : ψ ∈ StabilizerSet xGamma := by
      rw [hψ_set]
      exact ⟨1, (WordMorphism.pow_one ψ).symm⟩
    exact mem_stabilizerSet_iff.1 h1
  rcases (memStabilizer_xGamma_iff_exists_pow_gamma ψ).1 hψ_mem with ⟨d, hd⟩
  have h0_mem : gamma0Morphism ∈ StabilizerSet xGamma :=
    mem_stabilizerSet_iff.2 memStabilizer_xGamma_gamma0
  have h1_mem : gamma1Morphism ∈ StabilizerSet xGamma :=
    mem_stabilizerSet_iff.2 memStabilizer_xGamma_gamma1
  rw [hψ_set] at h0_mem h1_mem
  rcases h0_mem with ⟨k₀, hk₀⟩
  rcases h1_mem with ⟨k₁, hk₁⟩
  have h0_pi : HeteroWordMorphism.compLeft gamma0Morphism piMorphism =
      HeteroWordMorphism.compLeft (gammaMorphism.pow 1) piMorphism :=
    HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp [WordMorphism.pow_one])
  have h1_pi : HeteroWordMorphism.compLeft gamma1Morphism piMorphism =
      HeteroWordMorphism.compLeft (gammaMorphism.pow 1) piMorphism :=
    HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp [WordMorphism.pow_one])
  have hkd0 : k₀ * d = 1 := gamma_pow_compLeft_pi_inj_aux <|
    (compLeft_pi_pow_eq_gamma_pow_mul hd).symm.trans (by rw [← hk₀]; exact h0_pi)
  have hkd1 : k₁ * d = 1 := gamma_pow_compLeft_pi_inj_aux <|
    (compLeft_pi_pow_eq_gamma_pow_mul hd).symm.trans (by rw [← hk₁]; exact h1_pi)
  have hk01 : k₀ = 1 := Nat.eq_one_of_mul_eq_one_right hkd0
  have hk11 : k₁ = 1 := Nat.eq_one_of_mul_eq_one_right hkd1
  have heq : gamma0Morphism = gamma1Morphism := by rw [hk₀, hk₁, hk01, hk11]
  have ha := congrArg (fun φ : WordMorphism TernaryAlphabet ↦ φ.mapLetter .a) heq
  simp at ha

end Papers.arxiv_1307_1589
