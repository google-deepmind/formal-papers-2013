module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Brown, Veselin Jungić, Andrew Poelstra,
   "On Double 3-Term Arithmetic Progressions", arXiv:1304.1829 (v1),
   https://arxiv.org/abs/1304.1829v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1304_1829.Defs
public import Mathlib.Data.List.TFAE

import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalences for Bounded-Gap Sequences, Coverings, and Large Gaps (Theorems 4 and 5)

Formalization of Theorems 4 and 5, Remark 1, and the literal `(3a)` counterexample from
Tom Brown, Veselin Jungić, and Andrew Poelstra, *On Double 3-Term Arithmetic Progressions*,
`arXiv:1304.1829v1` (`arXiv:1304.1829`), proved under standard Lean axioms:
- **Theorem 4 (`BJP_Nov-AVT.tex:366-414`)**: `Thm4Cond1`..`Thm4Cond3a`, `theoremFour_tfae`,
  `thm4Cond1_iff_problemOne`, `thm4Cond2_iff_problemOne`.
- **Literal `(3a)` Disproof (`BJP_Nov-AVT.tex:382`, `README.md#formalization-notes`)**:
  `FinsetHasAnchoredThreeAP`,
  `Thm4Cond3aLiteral`, `thm4Cond3At_two`, `not_thm4Cond3aLiteral`,
  `thm4Cond3At_two_and_not_literal`.
- **Remark 1 & Theorem 5 (`BJP_Nov-AVT.tex:386-387, 421-447`)**: `Thm4Cond3Prime`,
  `Thm4Cond3aPrime`, `thm4Cond3Prime_iff_thm4Cond3aPrime`, `thm4Cond2_imp_thm4Cond3aPrime`,
  `Thm5Cond1`, `Thm5Cond2`, `theoremFive`, `thm5Cond1_iff_problemOne`.

## Formalization Notes
In `BJP_Nov-AVT.tex:382`, Theorem 4 `(3a)` prints `x₁ + xₖ = 2 xⱼ` instead of `xᵢ + xₖ = 2 xⱼ`;
`not_thm4Cond3aLiteral` and `thm4Cond3At_two` refute literal `(3a)` at `t = 2`, while
`Thm4Cond3a` uses `FinsetHasDoubleThreeAP (A q)` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_1304_1829

/-! ### 1. Statements of Theorem 4 (`BJP_Nov-AVT.tex:366-384`) -/

/-- Theorem 4 `(1)` (`BJP_Nov-AVT.tex:371`): every infinite word on `{1, ..., k}` (`k > 1`)
contains an additive square. -/
def Thm4Cond1 : Prop :=
  ∀ k : ℕ, 1 < k → ∀ w : ℕ → ℕ, (∀ i : ℕ, 1 ≤ w i ∧ w i ≤ k) →
    InfiniteWord.HasAdditiveSquare w
/-- Definitional equality for `Thm4Cond1`. -/
theorem thm4Cond1_def : Thm4Cond1 = (∀ k : ℕ, 1 < k → ∀ w : ℕ → ℕ,
    (∀ i : ℕ, 1 ≤ w i ∧ w i ≤ k) → InfiniteWord.HasAdditiveSquare w) := by rfl
@[simp, grind =] theorem thm4Cond1_iff : Thm4Cond1 ↔ ∀ k : ℕ, 1 < k → ∀ w : ℕ → ℕ,
    (∀ i : ℕ, 1 ≤ w i ∧ w i ≤ k) → InfiniteWord.HasAdditiveSquare w := by rfl

/-- Theorem 4 `(1a)` (`BJP_Nov-AVT.tex:373`): finite threshold `R(k)` for additive squares. -/
def Thm4Cond1a : Prop :=
  ∀ k : ℕ, 1 < k → ∃ R : ℕ, ∀ w : List ℕ, w.length = R →
    (∀ x ∈ w, 1 ≤ x ∧ x ≤ k) → List.HasAdditiveSquareFactor w
/-- Definitional equality for `Thm4Cond1a`. -/
theorem thm4Cond1a_def : Thm4Cond1a = (∀ k : ℕ, 1 < k → ∃ R : ℕ, ∀ w : List ℕ,
    w.length = R → (∀ x ∈ w, 1 ≤ x ∧ x ≤ k) → List.HasAdditiveSquareFactor w) := by rfl
@[simp, grind =] theorem thm4Cond1a_iff : Thm4Cond1a ↔ ∀ k : ℕ, 1 < k → ∃ R : ℕ,
    ∀ w : List ℕ, w.length = R → (∀ x ∈ w, 1 ≤ x ∧ x ≤ k) →
    List.HasAdditiveSquareFactor w := by rfl

/-- Theorem 4 `(2)` (`BJP_Nov-AVT.tex:375-376`): strictly increasing positive-integer sequences
with `x (i + 1) - x i ≤ n` for `1 ≤ i` (`n > 1`) contain a double `3`-term AP. -/
def Thm4Cond2 : Prop :=
  ∀ n : ℕ, 1 < n → ∀ x : ℕ → ℕ, StrictMono x → (∀ i : ℕ, 1 ≤ x i) →
    (∀ i : ℕ, 1 ≤ i → x (i + 1) - x i ≤ n) →
    ∃ i j k : ℕ, i < j ∧ j < k ∧ x i + x k = 2 * x j ∧ i + k = 2 * j
/-- Definitional equality for `Thm4Cond2`. -/
theorem thm4Cond2_def : Thm4Cond2 = (∀ n : ℕ, 1 < n → ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i : ℕ, 1 ≤ x i) → (∀ i : ℕ, 1 ≤ i → x (i + 1) - x i ≤ n) →
    ∃ i j k : ℕ, i < j ∧ j < k ∧ x i + x k = 2 * x j ∧ i + k = 2 * j) := by rfl
@[simp, grind =] theorem thm4Cond2_iff : Thm4Cond2 ↔ ∀ n : ℕ, 1 < n → ∀ x : ℕ → ℕ,
    StrictMono x → (∀ i : ℕ, 1 ≤ x i) → (∀ i : ℕ, 1 ≤ i → x (i + 1) - x i ≤ n) →
    ∃ i j k : ℕ, i < j ∧ j < k ∧ x i + x k = 2 * x j ∧ i + k = 2 * j := by rfl

/-- Theorem 4 `(2a)` (`BJP_Nov-AVT.tex:377`): finite threshold `S(n)` for strictly increasing
lists of positive integers with gaps `≤ n`. -/
def Thm4Cond2a : Prop :=
  ∀ n : ℕ, 1 < n → ∃ S : ℕ, ∀ xs : List ℕ, xs.length = S → xs.Pairwise (· < ·) →
    (∀ z ∈ xs, 1 ≤ z) →
    (∀ (i : ℕ) (hi : i + 1 < xs.length), xs[i + 1]'hi - xs[i]'(Nat.lt_of_succ_lt hi) ≤ n) →
    ListHasDoubleThreeAP xs
/-- Definitional equality for `Thm4Cond2a`. -/
theorem thm4Cond2a_def : Thm4Cond2a = (∀ n : ℕ, 1 < n → ∃ S : ℕ, ∀ xs : List ℕ,
    xs.length = S → xs.Pairwise (· < ·) → (∀ z ∈ xs, 1 ≤ z) →
    (∀ (i : ℕ) (hi : i + 1 < xs.length), xs[i + 1]'hi - xs[i]'(Nat.lt_of_succ_lt hi) ≤ n) →
    ListHasDoubleThreeAP xs) := by rfl
@[simp, grind =] theorem thm4Cond2a_iff : Thm4Cond2a ↔ ∀ n : ℕ, 1 < n → ∃ S : ℕ,
    ∀ xs : List ℕ, xs.length = S → xs.Pairwise (· < ·) → (∀ z ∈ xs, 1 ≤ z) →
    (∀ (i : ℕ) (hi : i + 1 < xs.length), xs[i + 1]'hi - xs[i]'(Nat.lt_of_succ_lt hi) ≤ n) →
    ListHasDoubleThreeAP xs := by rfl

/-- Fixed-size covering statement `(3)_t` for Theorem 4. -/
def Thm4Cond3At (t : ℕ) : Prop :=
  ∀ A : Fin t → Set ℕ, (⋃ q : Fin t, A q) = {m : ℕ | 1 ≤ m} →
    ∃ q : Fin t, SetHasDoubleThreeAP (A q)
/-- Definitional equality for `Thm4Cond3At`. -/
theorem thm4Cond3At_def (t : ℕ) : Thm4Cond3At t = (∀ A : Fin t → Set ℕ,
    (⋃ q : Fin t, A q) = {m : ℕ | 1 ≤ m} → ∃ q : Fin t, SetHasDoubleThreeAP (A q)) := by rfl
@[simp, grind =] theorem thm4Cond3At_iff {t : ℕ} : Thm4Cond3At t ↔ ∀ A : Fin t → Set ℕ,
    (⋃ q : Fin t, A q) = {m : ℕ | 1 ≤ m} → ∃ q : Fin t, SetHasDoubleThreeAP (A q) := by rfl

/-- Theorem 4 `(3)` (`BJP_Nov-AVT.tex:379`): every `t`-covering (`t > 1`) of `{m | 1 ≤ m}` has a
part containing a double `3`-term AP. -/
def Thm4Cond3 : Prop :=
  ∀ t : ℕ, 1 < t → ∀ A : Fin t → Set ℕ, (⋃ q : Fin t, A q) = {m : ℕ | 1 ≤ m} →
    ∃ q : Fin t, SetHasDoubleThreeAP (A q)
/-- Definitional equality for `Thm4Cond3`. -/
theorem thm4Cond3_def : Thm4Cond3 = (∀ t : ℕ, 1 < t → ∀ A : Fin t → Set ℕ,
    (⋃ q : Fin t, A q) = {m : ℕ | 1 ≤ m} → ∃ q : Fin t, SetHasDoubleThreeAP (A q)) := by rfl
@[simp, grind =] theorem thm4Cond3_iff : Thm4Cond3 ↔ ∀ t : ℕ, 1 < t → ∀ A : Fin t → Set ℕ,
    (⋃ q : Fin t, A q) = {m : ℕ | 1 ≤ m} → ∃ q : Fin t, SetHasDoubleThreeAP (A q) := by rfl

/-- Fixed-size finite covering statement `(3a)_t` (repaired `xᵢ + xₖ = 2 xⱼ`). -/
def Thm4Cond3aAt (t : ℕ) : Prop :=
  ∃ T : ℕ, ∀ a : ℕ, 1 < a → ∀ A : Fin t → Finset ℕ,
    Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
    ∃ q : Fin t, FinsetHasDoubleThreeAP (A q)
/-- Definitional equality for `Thm4Cond3aAt`. -/
theorem thm4Cond3aAt_def (t : ℕ) : Thm4Cond3aAt t = (∃ T : ℕ, ∀ a : ℕ, 1 < a →
    ∀ A : Fin t → Finset ℕ, Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
    ∃ q : Fin t, FinsetHasDoubleThreeAP (A q)) := by rfl
@[simp, grind =] theorem thm4Cond3aAt_iff {t : ℕ} : Thm4Cond3aAt t ↔ ∃ T : ℕ, ∀ a : ℕ, 1 < a →
    ∀ A : Fin t → Finset ℕ, Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
    ∃ q : Fin t, FinsetHasDoubleThreeAP (A q) := by rfl

/-- Theorem 4 `(3a)` (`BJP_Nov-AVT.tex:381-382`, repaired `xᵢ + xₖ = 2 xⱼ`). -/
def Thm4Cond3a : Prop :=
  ∀ t : ℕ, 1 < t → ∃ T : ℕ, ∀ a : ℕ, 1 < a → ∀ A : Fin t → Finset ℕ,
    Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
    ∃ q : Fin t, FinsetHasDoubleThreeAP (A q)
/-- Definitional equality for `Thm4Cond3a`. -/
theorem thm4Cond3a_def : Thm4Cond3a = (∀ t : ℕ, 1 < t → ∃ T : ℕ, ∀ a : ℕ, 1 < a →
    ∀ A : Fin t → Finset ℕ, Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
    ∃ q : Fin t, FinsetHasDoubleThreeAP (A q)) := by rfl
@[simp, grind =] theorem thm4Cond3a_iff : Thm4Cond3a ↔ ∀ t : ℕ, 1 < t → ∃ T : ℕ, ∀ a : ℕ,
    1 < a → ∀ A : Fin t → Finset ℕ, Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
    ∃ q : Fin t, FinsetHasDoubleThreeAP (A q) := by rfl

/-! ### 2. Equivalences Between `(1)`, `(1a)`, `(2)`, `(2a)`, and `ProblemOne` -/

private lemma setHasDoubleThreeAP_coe_finset_iff {H : Finset ℕ} :
    SetHasDoubleThreeAP (H : Set ℕ) ↔ FinsetHasDoubleThreeAP H := by
  rw [setHasDoubleThreeAP_iff, finsetHasDoubleThreeAP_iff]
  exact setHasDoubleArithProg_coe_finset_iff

private lemma exists_bounded_prefix_setHasDoubleThreeAP {X : Set ℕ}
    (h : SetHasDoubleThreeAP X) : ∃ B : ℕ, 1 ≤ B ∧ SetHasDoubleThreeAP (X ∩ {x | x ≤ B}) := by
  simp only [setHasDoubleThreeAP_iff] at h ⊢
  exact exists_bounded_prefix_setHasDoubleArithProg h

private lemma setHasDoubleThreeAP_of_finset_filter_Icc {X : Set ℕ} {a b : ℕ}
    [DecidablePred (· ∈ X)] (h : FinsetHasDoubleThreeAP ((Finset.Icc a b).filter (· ∈ X))) :
    SetHasDoubleThreeAP X := by
  have heq : (((Finset.Icc a b).filter (· ∈ X) : Finset ℕ) : Set ℕ) = X ∩ Set.Icc a b := by
    ext x; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc]; exact ⟨fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨hx, h1, h2⟩, fun ⟨hx, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, hx⟩⟩
  exact (heq ▸ setHasDoubleThreeAP_coe_finset_iff.mpr h).of_isIntervalOf
    (isIntervalOf_inter_Icc X a b)

private lemma nat_nth_range_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (m : ℕ) :
    Nat.nth (· ∈ Set.range f) m = f m := by
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf.injective
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hcard : ∀ hf' : (Set.range f).Finite, m < hf'.toFinset.card := fun hf' ↦
      absurd hf' hinf
    have hleast := Nat.isLeast_nth (p := (· ∈ Set.range f)) hcard
    refine le_antisymm (hleast.2 ⟨⟨m, rfl⟩, fun k hk ↦ by rw [ih k hk]; exact hf hk⟩) ?_
    obtain ⟨⟨j, hj⟩, hgt⟩ := hleast.1
    rw [← hj]; refine hf.monotone ?_; by_contra hlt
    have h1 := hgt j (Nat.lt_of_not_le hlt)
    rw [ih j (Nat.lt_of_not_le hlt), hj] at h1; exact Nat.lt_irrefl _ h1

private lemma finsetHasDoubleThreeAP_of_triple {x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (hap : x + z = 2 * y) : FinsetHasDoubleThreeAP ({x, y, z} : Finset ℕ) := by
  let H : Finset ℕ := {x, y, z}
  have hc : H.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz.ne]
    simp [hxy.ne, (lt_trans hxy hyz).ne]
  let g : Fin H.card → ℕ := fun i ↦ if i.1 = 0 then x else if i.1 = 1 then y else z
  have hg_mem : ∀ i, g i ∈ H := fun i ↦ by dsimp [g, H]; split_ifs <;> simp
  have hg_mono : StrictMono g := fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
    have : a < 3 := hc ▸ ha; have : b < 3 := hc ▸ hb; have : a < b := hab
    dsimp [g]; split_ifs <;> omega
  rw [finsetHasDoubleThreeAP_iff, finsetHasDoubleArithProg_iff]
  refine ⟨0, 1, x, y - x, Nat.zero_lt_one, by omega, fun u hu ↦ ⟨by rw [hc]; omega, ?_⟩⟩
  rw [← Finset.orderEmbOfFin_unique rfl hg_mem hg_mono]; dsimp [g]
  rcases u with _ | _ | _ | u <;> simp <;> omega

/-- Condition `(1)` of Theorem 4 is equivalent to `ProblemOne`. -/
theorem thm4Cond1_iff_problemOne : Thm4Cond1 ↔ ProblemOne :=
  (show Thm4Cond1 ↔ Nat.AdditiveSquareConjecture by
    rw [thm4Cond1_iff, Nat.additiveSquareConjecture_iff]
    exact ⟨fun h K _ w hw ↦ h (max K 2) (by omega) w fun i ↦
        ⟨(hw i).1, le_trans (hw i).2 (le_max_left K 2)⟩,
      fun h k hk w hw ↦ h k hk.le w hw⟩).trans problemOne_iff_additiveSquareConjecture.symm

/-- Condition `(2)` of Theorem 4 is equivalent to `ProblemOne`. -/
theorem thm4Cond2_iff_problemOne : Thm4Cond2 ↔ ProblemOne := by
  rw [thm4Cond2_iff, problemOne_iff]
  refine ⟨fun h a ha hpos ⟨K, hgap⟩ ↦ ?_, fun h n hn x hx hpos hgap ↦ ?_⟩
  · obtain ⟨i, j, k, hij, hjk, had, hid⟩ :=
      h (max K 2) (by omega) a ha hpos fun i _ ↦ le_trans (hgap i) (le_max_left K 2)
    exact (Nat.hasDoubleThreeAP_iff_of_strictMono ha).mpr ⟨i, j, k, hij, hjk, hid, had⟩
  · let y : ℕ → ℕ := fun m ↦ x (m + 1)
    have hy_strict : StrictMono y := fun a b hab ↦ hx (by omega)
    obtain ⟨i, j, k, hij, hjk, hid, had⟩ :=
      (Nat.hasDoubleThreeAP_iff_of_strictMono hy_strict).mp
        (h y hy_strict (fun m ↦ hpos (m + 1)) ⟨n, fun m ↦ hgap (m + 1) (Nat.succ_pos m)⟩)
    exact ⟨i + 1, j + 1, k + 1, by omega, by omega, had, by omega⟩

/-- Equivalence `(1) ↔ (1a)` of Theorem 4 (`BJP_Nov-AVT.tex:371-373, 405`). -/
theorem thm4Cond1_iff_thm4Cond1a : Thm4Cond1 ↔ Thm4Cond1a := by
  refine ⟨fun h1 k hk ↦ ?_, fun h1a k hk w hw ↦ ?_⟩
  · by_contra hno; push Not at hno; choose f hf using hno
    let g : ℕ → ℕ → Fin k := fun R i ↦ if hi : i < (f R).length then
      ⟨(f R)[i]'hi - 1, by have := (hf R).2.1 _ (List.getElem_mem hi); omega⟩ else ⟨0, by omega⟩
    let M_of : Finset ℕ → ℕ := fun s ↦ s.sup id + 1
    obtain ⟨χ, hχ⟩ :=
      Finset.rado_selection (α := ℕ) (β := fun _ ↦ Fin k) (fun s i ↦ g (M_of s) i)
    let w : ℕ → ℕ := fun i ↦ (χ i).1 + 1
    obtain ⟨N, hN⟩ := InfiniteWord.hasAdditiveSquare_iff_exists_prefix.mp
      (h1 k hk w fun i ↦ ⟨by dsimp [w]; omega, Nat.succ_le_of_lt (χ i).2⟩)
    obtain ⟨t, hst, hagree⟩ := hχ (Finset.range N)
    have hNle : N ≤ (f (M_of t)).length := by
      rw [(hf (M_of t)).1]; rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · exact Nat.zero_le _
      · have hle : N - 1 ≤ t.sup id := Finset.le_sup (f := id)
          (hst (Finset.mem_range.mpr (by omega : N - 1 < N)))
        dsimp [M_of]; omega
    have hpref : List.infPrefix w N = (f (M_of t)).take N := by
      refine List.ext_getElem (by
        rw [List.length_infPrefix, List.length_take, Nat.min_eq_left hNle]) fun i hi1 _ ↦ ?_
      have hiN : i < N := by simpa [List.length_infPrefix] using hi1
      have hit : i < (f (M_of t)).length := lt_of_lt_of_le hiN hNle
      rw [List.getElem_infPrefix, List.getElem_take]; dsimp [w]
      rw [hagree i (Finset.mem_range.mpr hiN)]; dsimp [g]; split_ifs
      have := (hf (M_of t)).2.1 _ (List.getElem_mem hit); dsimp; omega
    rw [hpref] at hN
    exact (List.additiveSquareFree_iff.mp
      ((List.additiveSquareFree_iff.mpr (hf (M_of t)).2.2).of_prefix (List.take_prefix N _))) hN
  · obtain ⟨R, hR⟩ := h1a k hk
    refine InfiniteWord.hasAdditiveSquare_iff_exists_prefix.mpr ⟨R,
      hR (List.infPrefix w R) (List.length_infPrefix w R) fun x hx ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_infPrefix.mp hx; exact hw j

/-- Equivalence `(2) ↔ (2a)` of Theorem 4 (`BJP_Nov-AVT.tex:375-377, 393-401`). -/
theorem thm4Cond2_iff_thm4Cond2a : Thm4Cond2 ↔ Thm4Cond2a := by
  constructor
  · intro h2 n hn
    obtain ⟨R, hR⟩ := thm4Cond1_iff_thm4Cond1a.mp
      (thm4Cond1_iff_problemOne.mpr (thm4Cond2_iff_problemOne.mp h2)) n hn
    refine ⟨R + 1, fun xs hlen hstrict _ hgap ↦ ?_⟩
    rw [← hasAdditiveSquareFactor_listDiffs_iff hstrict]
    refine hR (listDiffs xs) (by rw [length_listDiffs, hlen]; omega) fun d hd ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd; rw [getElem_listDiffs]
    have hi1 : i + 1 < xs.length := by rw [length_listDiffs] at hi; omega
    have := List.pairwise_iff_getElem.mp hstrict i (i + 1)
      (Nat.lt_of_succ_lt hi1) hi1 (Nat.lt_succ_self i)
    exact ⟨by omega, hgap i hi1⟩
  · intro h2a n hn x hx hpos hgap
    obtain ⟨S, hS⟩ := h2a n hn
    let xs : List ℕ := List.ofFn fun i : Fin S ↦ x (i.1 + 1)
    have hxs_strict : xs.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun a b _ _ hab ↦ by
      simp only [xs, List.getElem_ofFn]; exact hx (by omega)
    have hxs_pos : ∀ z ∈ xs, 1 ≤ z := fun z hz ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_iff_getElem.mp hz
      simp only [xs, List.getElem_ofFn]; exact hpos (i + 1)
    have hxs_gap : ∀ (i : ℕ) (hi : i + 1 < xs.length),
        xs[i + 1]'hi - xs[i]'(Nat.lt_of_succ_lt hi) ≤ n := fun i hi ↦ by
      simp only [xs, List.getElem_ofFn]; exact hgap (i + 1) (Nat.succ_pos i)
    obtain ⟨i, j, r, _, _, _, _, _, _, had⟩ := (listHasDoubleThreeAP_iff_midpoint hxs_strict).mp
      (hS xs List.length_ofFn hxs_strict hxs_pos hxs_gap)
    simp only [xs, List.getElem_ofFn] at had
    exact ⟨i + 1, j + 1, r + 1, by omega, by omega, had, by omega⟩

/-! ### 3. Equivalences Involving `(3)` and `(3a)` (`BJP_Nov-AVT.tex:403-414`) -/

private lemma three_le_of_thm4Cond3aAt {t T : ℕ} (ht : 1 ≤ t)
    (hT : ∀ a : ℕ, 1 < a → ∀ A : Fin t → Finset ℕ,
      Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
      ∃ q : Fin t, FinsetHasDoubleThreeAP (A q)) : 3 ≤ T := by
  let A : Fin t → Finset ℕ := fun _ ↦ Finset.Icc 2 (2 + T - 1)
  have hcov : Finset.univ.biUnion A = Finset.Icc 2 (2 + T - 1) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨0, ht⟩, hx⟩⟩
  obtain ⟨q, hq⟩ := hT 2 (by omega) A hcov
  rw [finsetHasDoubleThreeAP_iff, finsetHasDoubleArithProg_iff] at hq
  obtain ⟨p₀, d, _, _, hd, _, hap⟩ := hq; obtain ⟨h2, _⟩ := hap 2 (by omega)
  have hcard : 3 ≤ (A q).card := by omega
  simpa [A, Nat.card_Icc] using show (Finset.Icc 2 (2 + T - 1)).card ≥ 3 from hcard

/-- Fixed-`t` equivalence `(3)_t ↔ (3a)_t` for every `t ≥ 1` (`BJP_Nov-AVT.tex:403-405`). -/
theorem thm4Cond3At_iff_thm4Cond3aAt {t : ℕ} (ht : 1 ≤ t) :
    Thm4Cond3At t ↔ Thm4Cond3aAt t := by
  classical
  constructor
  · intro h3
    by_contra hno; rw [thm4Cond3aAt_iff] at hno; push Not at hno
    have hcov_one : ∀ T : ℕ, ∃ B : Fin t → Finset ℕ,
        Finset.univ.biUnion B = Finset.Icc 1 (T + 1) ∧
        ∀ q : Fin t, ¬ FinsetHasDoubleThreeAP (B q) := fun T ↦ by
      obtain ⟨a, ha, A, hcovA, hnoA⟩ := hno (T + 1)
      let c := a - 1; let B : Fin t → Finset ℕ := fun q ↦ (A q).image (· - c)
      have hsub : ∀ q : Fin t, ∀ x ∈ A q, a ≤ x ∧ x ≤ a + (T + 1) - 1 := fun q x hx ↦
        Finset.mem_Icc.mp (hcovA ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hx⟩)
      refine ⟨B, ?_, fun q hB ↦ hnoA q ?_⟩
      · ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_Icc, B]
        refine ⟨fun ⟨q, x, hx, _⟩ ↦ by have := hsub q x hx; omega, fun hy ↦ ?_⟩
        have hmem : y + c ∈ Finset.Icc a (a + (T + 1) - 1) := Finset.mem_Icc.mpr (by omega)
        rw [← hcovA, Finset.mem_biUnion] at hmem
        obtain ⟨q, _, hxq⟩ := hmem; exact ⟨q, y + c, hxq, by omega⟩
      · have himg : (· + c) '' (B q : Set ℕ) = (A q : Set ℕ) := by
          ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, B]
          refine ⟨fun ⟨_, ⟨z, hz, _⟩, _⟩ ↦ ?_, fun hx ↦ ?_⟩
          · have := hsub q z hz; have hxz : x = z := by omega
            rwa [hxz]
          · have := hsub q x hx; exact ⟨x - c, ⟨x, hx, rfl⟩, by omega⟩
        rw [← setHasDoubleThreeAP_coe_finset_iff, ← himg,
          setHasDoubleThreeAP_image_add_right_iff, setHasDoubleThreeAP_coe_finset_iff]
        exact hB
    choose B hB_cov hB_no using hcov_one
    let mask : (Fin t → Finset ℕ) → ℕ → Finset (Fin t) :=
      fun C x ↦ Finset.univ.filter (fun q ↦ x ∈ C q)
    let M_of : Finset ℕ → ℕ := fun s ↦ s.sup id
    obtain ⟨χ, hχ⟩ := Finset.rado_selection (α := ℕ) (β := fun _ ↦ Finset (Fin t))
      (fun s x ↦ mask (B (M_of s)) x)
    let C : Fin t → Set ℕ := fun q ↦ {x : ℕ | 1 ≤ x ∧ q ∈ χ x}
    have hC_cov : (⋃ q : Fin t, C q) = {m : ℕ | 1 ≤ m} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, C]
      refine ⟨fun ⟨_, hx1, _⟩ ↦ hx1, fun hx1 ↦ ?_⟩
      obtain ⟨u, hsu, hagree⟩ := hχ {x}
      have hle : x ≤ M_of u := Finset.le_sup (f := id) (hsu (Finset.mem_singleton_self x))
      have hxI : x ∈ Finset.Icc 1 (M_of u + 1) := Finset.mem_Icc.mpr ⟨hx1, by omega⟩
      rw [← hB_cov (M_of u), Finset.mem_biUnion] at hxI; obtain ⟨q, _, hxq⟩ := hxI
      exact ⟨q, hx1, by rw [hagree x (Finset.mem_singleton_self x)]; simp [mask, hxq]⟩
    obtain ⟨q, hCq⟩ := h3 C hC_cov
    obtain ⟨L, hL1, hCqL⟩ := exists_bounded_prefix_setHasDoubleThreeAP hCq
    obtain ⟨u, _, hagree⟩ := hχ (Finset.Icc 1 L)
    have hsub_eq : C q ∩ {x : ℕ | x ≤ L} = (B (M_of u) q : Set ℕ) ∩ Set.Icc 1 L := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_Icc, C]
      refine ⟨fun ⟨⟨hx1, hxq⟩, hxL⟩ ↦ ?_, fun ⟨hxB, hx1, hxL⟩ ↦ ?_⟩
      · rw [hagree x (Finset.mem_Icc.mpr ⟨hx1, hxL⟩)] at hxq
        exact ⟨(Finset.mem_filter.mp hxq).2, hx1, hxL⟩
      · exact ⟨⟨hx1, by rw [hagree x (Finset.mem_Icc.mpr ⟨hx1, hxL⟩)]; simp [mask, hxB]⟩, hxL⟩
    exact hB_no (M_of u) q (setHasDoubleThreeAP_coe_finset_iff.mp
      ((hsub_eq ▸ hCqL).of_isIntervalOf (isIntervalOf_inter_Icc (B (M_of u) q : Set ℕ) 1 L)))
  · rintro ⟨T, hT⟩ A hA
    have hT3 : 3 ≤ T := three_le_of_thm4Cond3aAt ht hT
    let B : Fin t → Finset ℕ := fun q ↦ (Finset.Icc 2 (2 + T - 1)).filter (· ∈ A q)
    have hcov : Finset.univ.biUnion B = Finset.Icc 2 (2 + T - 1) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_Icc, B]
      refine ⟨fun ⟨_, hxI, _⟩ ↦ hxI, fun hxI ↦ ?_⟩
      have hx1 : x ∈ {m : ℕ | 1 ≤ m} := by simp only [Set.mem_ofPred_eq]; omega
      rw [← hA, Set.mem_iUnion] at hx1; obtain ⟨q, hxq⟩ := hx1; exact ⟨q, hxI, hxq⟩
    obtain ⟨q, hBq⟩ := hT 2 (by omega) B hcov
    exact ⟨q, setHasDoubleThreeAP_of_finset_filter_Icc hBq⟩

/-- Equivalence `(3) ↔ (3a)` of Theorem 4 (`BJP_Nov-AVT.tex:379-382, 405`). -/
theorem thm4Cond3_iff_thm4Cond3a : Thm4Cond3 ↔ Thm4Cond3a :=
  ⟨fun h3 t ht ↦ (thm4Cond3At_iff_thm4Cond3aAt (by omega : 1 ≤ t)).mp (h3 t ht),
   fun h3a t ht ↦ (thm4Cond3At_iff_thm4Cond3aAt (by omega : 1 ≤ t)).mpr (h3a t ht)⟩

/-- Implication `(3) → (2)` of Theorem 4 (`BJP_Nov-AVT.tex:409`). -/
theorem thm4Cond3_imp_thm4Cond2 : Thm4Cond3 → Thm4Cond2 := by
  classical
  intro h3 n hn x hx hpos hgap
  let y : ℕ → ℕ := fun m ↦ x (m + 1) - (x 1 - 1)
  have hy_strict : StrictMono y := fun a b hab ↦ by
    have := hx (by omega : a + 1 < b + 1)
    have := hx.monotone (by omega : 1 ≤ a + 1); dsimp [y]; omega
  have hy_zero : y 0 = 1 := by have := hpos 1; dsimp [y]; omega
  have hy_gap : ∀ m : ℕ, y (m + 1) - y m ≤ n := fun m ↦ by
    have := hx.monotone (by omega : 1 ≤ m + 1); have := hx.monotone (by omega : 1 ≤ m + 2)
    have := hgap (m + 1) (Nat.succ_pos m); dsimp [y]; omega
  let B : Fin n → Set ℕ := fun r ↦ {z : ℕ | ∃ m : ℕ, z = y m + r.1}
  have hcov : (⋃ r : Fin n, B r) = {z : ℕ | 1 ≤ z} := by
    ext z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, B]
    refine ⟨fun ⟨_, m, hm⟩ ↦ by have := hy_strict.monotone (Nat.zero_le m); omega, fun hz ↦ ?_⟩
    have hy_ge : ∀ m : ℕ, m + 1 ≤ y m := fun m ↦ by
      induction m with
      | zero => omega
      | succ m ih => have := hy_strict (by omega : m < m + 1); omega
    have hex : ∃ m : ℕ, z < y m := ⟨z, lt_of_lt_of_le (Nat.lt_succ_self z) (hy_ge z)⟩
    let k := Nat.find hex
    have hk_gt : z < y k := Nat.find_spec hex
    have hk_ne : k ≠ 0 := fun hk0 ↦ by rw [hk0, hy_zero] at hk_gt; omega
    have hm_le : y (k - 1) ≤ z := not_lt.mp (Nat.find_min hex (by omega : k - 1 < k))
    have hdiff : z - y (k - 1) < n := by
      have := hy_gap (k - 1)
      have hm1 : k - 1 + 1 = k := by omega
      rw [hm1] at this; omega
    exact ⟨⟨z - y (k - 1), hdiff⟩, k - 1, by simp only; omega⟩
  obtain ⟨r, hBr⟩ := h3 n hn B hcov
  have hBr_img : B r = (· + r.1) '' Set.range y := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range, B]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨y m, ⟨m, rfl⟩, hm.symm⟩, fun ⟨_, ⟨m, rfl⟩, hm⟩ ↦ ⟨m, hm.symm⟩⟩
  rw [hBr_img, setHasDoubleThreeAP_image_add_right_iff] at hBr
  have hy_3ap : Nat.HasDoubleThreeAP y := by
    rw [setHasDoubleThreeAP_iff_of_infinite
      (Set.infinite_range_of_injective hy_strict.injective)] at hBr
    rwa [funext (nat_nth_range_strictMono hy_strict)] at hBr
  obtain ⟨i, j, k, hij, hjk, hid, had⟩ :=
    (Nat.hasDoubleThreeAP_iff_of_strictMono hy_strict).mp hy_3ap
  have := hx.monotone (by omega : 1 ≤ i + 1); have := hx.monotone (by omega : 1 ≤ j + 1)
  have := hx.monotone (by omega : 1 ≤ k + 1); have := hpos 1; dsimp [y] at had
  exact ⟨i + 1, j + 1, k + 1, by omega, by omega, by omega, by omega⟩

/-- Implication `(2) → ∀ t ≥ 1, (3)_t ∧ (3a)_t` of Theorem 4 (`BJP_Nov-AVT.tex:411-413`) by
induction on `t ≥ 1`. -/
theorem thm4Cond2_imp_thm4Cond3At :
    Thm4Cond2 → ∀ t : ℕ, 1 ≤ t → Thm4Cond3At t ∧ Thm4Cond3aAt t := by
  classical
  intro h2 t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have h3_1 : Thm4Cond3At 1 := fun A hA ↦ by
      have heq : (Finset.Icc 1 3).filter (· ∈ A 0) = {1, 2, 3} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]
        have hx : x ∈ A 0 ↔ 1 ≤ x := by simpa using Set.ext_iff.mp hA x
        rw [hx]; omega
      exact ⟨0, setHasDoubleThreeAP_of_finset_filter_Icc (heq ▸
        finsetHasDoubleThreeAP_of_triple (by omega : 1 < 2) (by omega : 2 < 3) (by omega))⟩
    exact ⟨h3_1, (thm4Cond3At_iff_thm4Cond3aAt le_rfl).mp h3_1⟩
  | succ t ht ih =>
    have h3_succ : Thm4Cond3At (t + 1) := fun A hA ↦ by
      by_cases hfin : (A (Fin.last t)).Finite
      · let B := hfin.toFinset.sup id
        let C : Fin t → Set ℕ := fun i ↦ {m : ℕ | 1 ≤ m ∧ m + B ∈ A i.castSucc}
        have hC_cov : (⋃ i : Fin t, C i) = {m : ℕ | 1 ≤ m} := by
          ext m; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, C]
          refine ⟨fun ⟨_, hm1, _⟩ ↦ hm1, fun hm1 ↦ ?_⟩
          have hmB : m + B ∈ {z : ℕ | 1 ≤ z} := by simp only [Set.mem_ofPred_eq]; omega
          rw [← hA, Set.mem_iUnion] at hmB; obtain ⟨q, hmq⟩ := hmB
          refine Fin.lastCases ?_ (fun i hi ↦ ⟨i, hm1, hi⟩) q hmq
          intro hlast
          have hle : m + B ≤ B := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hlast)
          omega
        obtain ⟨i, hiC⟩ := ih.1 C hC_cov
        have himg_eq : (· + B) '' C i = A i.castSucc ∩ {z : ℕ | B + 1 ≤ z} := by
          ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, C]
          refine ⟨fun ⟨m, ⟨_, hmA⟩, hm_eq⟩ ↦ ⟨hm_eq ▸ hmA, by omega⟩, fun ⟨hzA, hzB⟩ ↦ ?_⟩
          exact ⟨z - B, ⟨by omega, by simpa [Nat.sub_add_cancel (by omega : B ≤ z)] using hzA⟩,
            Nat.sub_add_cancel (by omega : B ≤ z)⟩
        have hI : (A i.castSucc ∩ {z : ℕ | B + 1 ≤ z}).IsIntervalOf (A i.castSucc) := by
          rw [Set.isIntervalOf_iff]
          exact ⟨Set.inter_subset_left, fun x hx _ _ z hz _ _ ↦
            ⟨hz, show B + 1 ≤ z by have hxB : B + 1 ≤ x := hx.2; omega⟩⟩
        rw [← setHasDoubleThreeAP_image_add_right_iff (C i) B, himg_eq] at hiC
        exact ⟨i.castSucc, hiC.of_isIntervalOf hI⟩
      · have hinf : (A (Fin.last t)).Infinite := hfin
        let e : ℕ → ℕ := Nat.nth (· ∈ A (Fin.last t))
        have he_strict : StrictMono e := Nat.nth_strictMono hinf
        have he_pos : ∀ m : ℕ, 1 ≤ e m := fun m ↦ by
          have hmem : e m ∈ {z : ℕ | 1 ≤ z} := by
            rw [← hA, Set.mem_iUnion]; exact ⟨Fin.last t, Nat.nth_mem_of_infinite hinf m⟩
          exact hmem
        by_cases hgap : ∃ K : ℕ, ∀ m : ℕ, e (m + 1) - e m ≤ K
        · obtain ⟨K, hK⟩ := hgap
          obtain ⟨i, j, k, hij, hjk, had, hid⟩ := h2 (max K 2) (by omega) e he_strict
            he_pos fun m _ ↦ le_trans (hK m) (le_max_left K 2)
          exact ⟨Fin.last t, (setHasDoubleThreeAP_iff_of_infinite hinf).mpr
            ((Nat.hasDoubleThreeAP_iff_of_strictMono he_strict).mpr
              ⟨i, j, k, hij, hjk, hid, had⟩)⟩
        · obtain ⟨T, hT⟩ := ih.2
          have hT3 : 3 ≤ T := three_le_of_thm4Cond3aAt ht hT
          have hbig : ∃ p : ℕ, T + 2 ≤ e (p + 1) - e p := by
            by_contra hno; push Not at hno
            exact hgap ⟨T + 1, fun m ↦ Nat.le_of_lt_succ (hno m)⟩
          obtain ⟨p, hp⟩ := hbig
          have ha : 1 < e p + 1 := by have := he_pos p; omega
          let B : Fin t → Finset ℕ :=
            fun i ↦ (Finset.Icc (e p + 1) (e p + 1 + T - 1)).filter (· ∈ A i.castSucc)
          have hcov : Finset.univ.biUnion B = Finset.Icc (e p + 1) (e p + 1 + T - 1) := by
            ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
              Finset.mem_Icc, B]
            refine ⟨fun ⟨_, hzI, _⟩ ↦ hzI, fun hzI ↦ ?_⟩
            have hz1 : z ∈ {m : ℕ | 1 ≤ m} := by simp only [Set.mem_ofPred_eq]; omega
            rw [← hA, Set.mem_iUnion] at hz1; obtain ⟨q, hzq⟩ := hz1
            refine Fin.lastCases ?_ (fun i hi ↦ ⟨i, hzI, hi⟩) q hzq
            intro hz_last
            obtain ⟨m, hm⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ A (Fin.last t))) hz_last
            have hzm : e m = z := hm.2
            have hpm : p < m := he_strict.lt_iff_lt.mp (by rw [hzm]; omega)
            have hmp1 : m < p + 1 := he_strict.lt_iff_lt.mp (by rw [hzm]; omega)
            omega
          obtain ⟨i, hiB⟩ := hT (e p + 1) ha B hcov
          exact ⟨i.castSucc, setHasDoubleThreeAP_of_finset_filter_Icc hiB⟩
    exact ⟨h3_succ, (thm4Cond3At_iff_thm4Cond3aAt (Nat.le_add_left 1 t)).mp h3_succ⟩

/-- **Theorem 4** (`BJP_Nov-AVT.tex:366-414`): the six statements `(1)`, `(1a)`, `(2)`, `(2a)`,
`(3)`, and `(3a)` (with the repaired condition `xᵢ + xₖ = 2 xⱼ` in `(3a)`) are pairwise
equivalent. -/
theorem theoremFour_tfae :
    List.TFAE [Thm4Cond1, Thm4Cond1a, Thm4Cond2, Thm4Cond2a, Thm4Cond3, Thm4Cond3a] := by
  tfae_have 1 ↔ 2 := thm4Cond1_iff_thm4Cond1a
  tfae_have 1 ↔ 3 := thm4Cond1_iff_problemOne.trans thm4Cond2_iff_problemOne.symm
  tfae_have 3 ↔ 4 := thm4Cond2_iff_thm4Cond2a
  tfae_have 5 ↔ 6 := thm4Cond3_iff_thm4Cond3a
  tfae_have 5 → 3 := thm4Cond3_imp_thm4Cond2
  tfae_have 3 → 5 := fun h2 t ht ↦ (thm4Cond2_imp_thm4Cond3At h2 t (by omega)).1
  tfae_finish

/-! ### 4. Literal `(3a)` Disproof (`BJP_Nov-AVT.tex:382`, `README.md#formalization-notes`) -/

/-- Literal anchored `3`-term AP predicate from the misprinted equation `x₁ + xₖ = 2 xⱼ` in
`BJP_Nov-AVT.tex:382`. -/
def FinsetHasAnchoredThreeAP (H : Finset ℕ) : Prop :=
  ∃ (i j k : ℕ) (h0 : 0 < H.card) (hj : j < H.card) (hk : k < H.card),
    i < j ∧ j < k ∧ i + k = 2 * j ∧
    H.orderEmbOfFin rfl ⟨0, h0⟩ + H.orderEmbOfFin rfl ⟨k, hk⟩ =
      2 * H.orderEmbOfFin rfl ⟨j, hj⟩
/-- Definitional equality for `FinsetHasAnchoredThreeAP`. -/
theorem finsetHasAnchoredThreeAP_def (H : Finset ℕ) : FinsetHasAnchoredThreeAP H =
    (∃ (i j k : ℕ) (h0 : 0 < H.card) (hj : j < H.card) (hk : k < H.card),
      i < j ∧ j < k ∧ i + k = 2 * j ∧
      H.orderEmbOfFin rfl ⟨0, h0⟩ + H.orderEmbOfFin rfl ⟨k, hk⟩ =
        2 * H.orderEmbOfFin rfl ⟨j, hj⟩) := by rfl
@[simp, grind =] theorem finsetHasAnchoredThreeAP_iff {H : Finset ℕ} :
    FinsetHasAnchoredThreeAP H ↔
      ∃ (i j k : ℕ) (h0 : 0 < H.card) (hj : j < H.card) (hk : k < H.card),
        i < j ∧ j < k ∧ i + k = 2 * j ∧
        H.orderEmbOfFin rfl ⟨0, h0⟩ + H.orderEmbOfFin rfl ⟨k, hk⟩ =
          2 * H.orderEmbOfFin rfl ⟨j, hj⟩ := by rfl

/-- Literal reading of Theorem 4 `(3a)` (`BJP_Nov-AVT.tex:382`) using
`FinsetHasAnchoredThreeAP`. -/
def Thm4Cond3aLiteral : Prop :=
  ∀ t : ℕ, 1 < t → ∃ T : ℕ, ∀ a : ℕ, 1 < a → ∀ A : Fin t → Finset ℕ,
    Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
    ∃ q : Fin t, FinsetHasAnchoredThreeAP (A q)
/-- Definitional equality for `Thm4Cond3aLiteral`. -/
theorem thm4Cond3aLiteral_def : Thm4Cond3aLiteral = (∀ t : ℕ, 1 < t → ∃ T : ℕ, ∀ a : ℕ, 1 < a →
    ∀ A : Fin t → Finset ℕ, Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
    ∃ q : Fin t, FinsetHasAnchoredThreeAP (A q)) := by rfl
@[simp, grind =] theorem thm4Cond3aLiteral_iff : Thm4Cond3aLiteral ↔ ∀ t : ℕ, 1 < t → ∃ T : ℕ,
    ∀ a : ℕ, 1 < a → ∀ A : Fin t → Finset ℕ, Finset.univ.biUnion A = Finset.Icc a (a + T - 1) →
    ∃ q : Fin t, FinsetHasAnchoredThreeAP (A q) := by rfl

/-- Unconditional truth of `(3)` at `t = 2`: every `2`-covering of `{m : ℕ | 1 ≤ m}` admits a
part containing a double `3`-term AP. -/
theorem thm4Cond3At_two : Thm4Cond3At 2 := by
  classical
  intro A hA
  by_cases hconsec : ∃ b : ℕ, 1 ≤ b ∧ b ∈ A 0 ∧ b + 1 ∈ A 0 ∧ b + 2 ∈ A 0
  · obtain ⟨b, _, hb0, hb1, hb2⟩ := hconsec
    have heq : (Finset.Icc b (b + 2)).filter (· ∈ A 0) = {b, b + 1, b + 2} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, _⟩ ↦ by omega,
        fun h ↦ ⟨by omega, by rcases h with rfl | rfl | rfl <;> assumption⟩⟩
    exact ⟨0, setHasDoubleThreeAP_of_finset_filter_Icc (heq ▸
      finsetHasDoubleThreeAP_of_triple (by omega : b < b + 1) (by omega : b + 1 < b + 2)
        (by omega))⟩
  · push Not at hconsec
    have hmeet : ∀ b : ℕ, 1 ≤ b → ∃ y ∈ A 1, b ≤ y ∧ y ≤ b + 2 := fun b hb ↦ by
      have hcov : ∀ z : ℕ, 1 ≤ z → z ∈ A 0 ∨ z ∈ A 1 := fun z hz ↦ by
        have hz' : z ∈ {m : ℕ | 1 ≤ m} := hz
        rw [← hA, Set.mem_iUnion] at hz'; simpa [Fin.exists_fin_two] using hz'
      by_cases hb0 : b ∈ A 0
      · by_cases hb1 : b + 1 ∈ A 0
        · exact ⟨b + 2, (hcov (b + 2) (by omega)).resolve_left (hconsec b hb hb0 hb1),
            by omega, by omega⟩
        · exact ⟨b + 1, (hcov (b + 1) (by omega)).resolve_left hb1, by omega, by omega⟩
      · exact ⟨b, (hcov b hb).resolve_left hb0, le_rfl, by omega⟩
    have hinf : (A 1).Infinite := Set.infinite_iff_exists_gt.mpr fun M ↦ by
      obtain ⟨y, hy1, hyle, _⟩ := hmeet (M + 1) (by omega); exact ⟨y, hy1, by omega⟩
    let e : ℕ → ℕ := Nat.nth (· ∈ A 1)
    have he_strict : StrictMono e := Nat.nth_strictMono hinf
    have he_pos : ∀ m : ℕ, 1 ≤ e m := fun m ↦ by
      have hm : e m ∈ {z : ℕ | 1 ≤ z} := by
        rw [← hA, Set.mem_iUnion]; exact ⟨1, Nat.nth_mem_of_infinite hinf m⟩
      exact hm
    have he_gap : ∀ m : ℕ, e (m + 1) - e m ≤ 3 := fun m ↦ by
      obtain ⟨y, hy1, hle1, hle2⟩ := hmeet (e m + 1) (by have := he_pos m; omega)
      obtain ⟨r, hr⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ A 1)) hy1
      have hyr : e r = y := hr.2
      have hmr : m < r := he_strict.lt_iff_lt.mp (by rw [hyr]; omega)
      have hm1 : e (m + 1) ≤ y := by
        rw [← hyr]; exact he_strict.monotone (Nat.succ_le_of_lt hmr)
      omega
    let w : ℕ → ℕ := fun m ↦ e (m + 1) - e m
    have hw_vals : ∀ x ∈ List.infPrefix w 8, x = 1 ∨ x = 2 ∨ x = 3 := fun x hx ↦ by
      obtain ⟨m, _, rfl⟩ := List.mem_infPrefix.mp hx
      have := he_strict (by omega : m < m + 1); have := he_gap m; dsimp [w]; omega
    exact ⟨1, (setHasDoubleThreeAP_iff_of_infinite hinf).mpr
      ((Nat.hasAdditiveSquare_diff_iff_hasDoubleThreeAP he_strict).mp
        (InfiniteWord.hasAdditiveSquare_iff_exists_prefix.mpr ⟨8,
          List.hasAdditiveSquareFactor_of_three 1 2 3
            (by rw [List.length_infPrefix]) hw_vals⟩))⟩

private lemma counterexample_orderEmb (b : ℕ) :
    let H : Finset ℕ := insert 2 (Finset.Icc 5 b)
    ∀ m (hm : m < H.card), H.orderEmbOfFin rfl ⟨m, hm⟩ = if m = 0 then 2 else m + 4 := by
  intro H
  have hc : H.card = (Finset.Icc 5 b).card + 1 :=
    Finset.card_insert_of_notMem (by simp : 2 ∉ Finset.Icc 5 b)
  let g : Fin H.card → ℕ := fun i ↦ if i.1 = 0 then 2 else i.1 + 4
  have hg_mem : ∀ i, g i ∈ H := fun ⟨i, hi⟩ ↦ by
    rw [hc, Nat.card_Icc] at hi; dsimp [g, H]; split_ifs
    · exact Finset.mem_insert_self 2 _
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hg_mono : StrictMono g := fun ⟨a, _⟩ ⟨b, _⟩ hab ↦ by
    have : a < b := hab; dsimp [g]; split_ifs <;> omega
  intro m hm; exact (congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono) ⟨m, hm⟩).symm

/-- Explicit `t = 2` counterexample refuting `Thm4Cond3aLiteral` (`BJP_Nov-AVT.tex:382`). -/
theorem not_thm4Cond3aLiteral : ¬ Thm4Cond3aLiteral := by
  intro hlit; obtain ⟨T, hT⟩ := hlit 2 (by omega)
  by_cases hT2 : T ≤ 2
  · let A : Fin 2 → Finset ℕ := fun _ ↦ Finset.Icc 2 (2 + T - 1)
    have hcov : Finset.univ.biUnion A = Finset.Icc 2 (2 + T - 1) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨0, hx⟩⟩
    obtain ⟨q, i, j, k, _, _, hk, hij, hjk, _, _⟩ := hT 2 (by omega) A hcov
    have : (A q).card ≤ 2 := by dsimp [A]; rw [Nat.card_Icc]; omega
    omega
  · have hT3 : 3 ≤ T := by omega
    let H : Finset ℕ := insert 2 (Finset.Icc 5 (2 + T - 1))
    let A : Fin 2 → Finset ℕ := fun q ↦ if q.1 = 0 then H else {3, 4}
    have hcov : Finset.univ.biUnion A = Finset.Icc 2 (2 + T - 1) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
        Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, Finset.mem_insert,
        Finset.mem_Icc, Finset.mem_singleton, A, H]; omega
    obtain ⟨q, i, j, k, h0, hj, hk, hij, hjk, hidx, hval⟩ := hT 2 (by omega) A hcov
    by_cases hq0 : q = 0
    · subst hq0; have hAq : A 0 = H := by simp [A]
      have h0' : 0 < H.card := hAq ▸ h0; have hj' : j < H.card := hAq ▸ hj
      have hk' : k < H.card := hAq ▸ hk
      have hval' : H.orderEmbOfFin rfl ⟨0, h0'⟩ + H.orderEmbOfFin rfl ⟨k, hk'⟩ =
          2 * H.orderEmbOfFin rfl ⟨j, hj'⟩ := by simpa [hAq] using hval
      rw [counterexample_orderEmb (2 + T - 1) 0 h0', counterexample_orderEmb (2 + T - 1) j hj',
        counterexample_orderEmb (2 + T - 1) k hk'] at hval'
      have hj0 : j ≠ 0 := by omega
      have hk0 : k ≠ 0 := by omega
      simp only [↓reduceIte, hj0, hk0] at hval'; omega
    · have : (A q).card ≤ 2 := by
        simp only [A, Fin.val_eq_zero_iff, hq0, ↓reduceIte]; exact Finset.card_le_two
      omega

/-- Combined theorem recording the erratum in `BJP_Nov-AVT.tex:382`: `(3)` holds unconditionally
at `t = 2`, whereas the literal anchored statement `(3a)` fails. -/
theorem thm4Cond3At_two_and_not_literal : Thm4Cond3At 2 ∧ ¬ Thm4Cond3aLiteral :=
  ⟨thm4Cond3At_two, not_thm4Cond3aLiteral⟩

/-! ### 5. Remark 1: Covering versus Coloring Versions (`BJP_Nov-AVT.tex:386-387`) -/

/-- Partition (coloring) version `(3')` of Theorem 4 `(3)` (`BJP_Nov-AVT.tex:386`). -/
def Thm4Cond3Prime : Prop := ∀ t : ℕ, 1 < t → ProblemTwoAt t
/-- Definitional equality for `Thm4Cond3Prime`. -/
theorem thm4Cond3Prime_def : Thm4Cond3Prime = (∀ t : ℕ, 1 < t → ProblemTwoAt t) := by rfl
@[simp, grind =] theorem thm4Cond3Prime_iff :
    Thm4Cond3Prime ↔ ∀ t : ℕ, 1 < t → ProblemTwoAt t := by rfl

/-- Partition (coloring) version `(3a')` of Theorem 4 `(3a)` (`BJP_Nov-AVT.tex:386`). -/
def Thm4Cond3aPrime : Prop := ∀ t : ℕ, 1 < t → DoubleVanDerWaerdenExists t 3
/-- Definitional equality for `Thm4Cond3aPrime`. -/
theorem thm4Cond3aPrime_def :
    Thm4Cond3aPrime = (∀ t : ℕ, 1 < t → DoubleVanDerWaerdenExists t 3) := by rfl
@[simp, grind =] theorem thm4Cond3aPrime_iff :
    Thm4Cond3aPrime ↔ ∀ t : ℕ, 1 < t → DoubleVanDerWaerdenExists t 3 := by rfl

/-- Equivalence `(3') ↔ (3a')` (`BJP_Nov-AVT.tex:386-387`). -/
theorem thm4Cond3Prime_iff_thm4Cond3aPrime : Thm4Cond3Prime ↔ Thm4Cond3aPrime := by
  classical
  refine ⟨fun h t ht ↦ exists_ramsey_threshold_of_problemTwo_at (by omega) (h t ht),
    fun h t ht ↦ problemTwoAt_iff.mpr fun c ↦ ?_⟩
  obtain ⟨N, hN⟩ := doubleVanDerWaerdenExists_iff.mp (h t ht)
  obtain ⟨_, hram⟩ := isDoubleAPRamsey_iff.mp hN
  obtain ⟨i, hi⟩ := hasMonoDoubleArithProg_iff.mp (hram c)
  have hflt : colorClassIcc N c i =
      (Finset.Icc 1 N).filter (· ∈ {n : ℕ | 1 ≤ n ∧ c n = i}) := by
    ext x; simp only [mem_colorClassIcc, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, hc⟩ ↦ ⟨⟨h1, h2⟩, h1, hc⟩, fun ⟨⟨h1, h2⟩, _, hc⟩ ↦ ⟨⟨h1, h2⟩, hc⟩⟩
  exact ⟨i, setHasDoubleThreeAP_of_finset_filter_Icc
    (finsetHasDoubleThreeAP_iff.mpr (hflt ▸ hi))⟩

/-- Remark 1 (`BJP_Nov-AVT.tex:386-387`): `(2)` still implies the coloring statement `(3a')`. -/
theorem thm4Cond2_imp_thm4Cond3aPrime : Thm4Cond2 → Thm4Cond3aPrime := by
  intro h2; rw [← thm4Cond3Prime_iff_thm4Cond3aPrime]; intro t ht
  rw [problemTwoAt_iff]; intro c
  have hcov : (⋃ q : Fin t, {n : ℕ | 1 ≤ n ∧ c n = q}) = {m : ℕ | 1 ≤ m} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨c x, hx, rfl⟩⟩
  exact (thm4Cond2_imp_thm4Cond3At h2 t (by omega)).1 (fun q ↦ {n : ℕ | 1 ≤ n ∧ c n = q}) hcov

/-! ### 6. Theorem 5: Arbitrarily Large Index Separation (`BJP_Nov-AVT.tex:421-447`) -/

/-- Theorem 5 `(1)` (`BJP_Nov-AVT.tex:423`): bounded-gap positive-integer sequences contain a
double `3`-term AP. -/
def Thm5Cond1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ → ℕ, StrictMono x → (∀ i : ℕ, 1 ≤ x i) →
    (∀ i : ℕ, x (i + 1) - x i ≤ n) → Nat.HasDoubleThreeAP x
/-- Definitional equality for `Thm5Cond1`. -/
theorem thm5Cond1_def : Thm5Cond1 = (∀ n : ℕ, 1 ≤ n → ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i : ℕ, 1 ≤ x i) → (∀ i : ℕ, x (i + 1) - x i ≤ n) → Nat.HasDoubleThreeAP x) := by rfl
@[simp, grind =] theorem thm5Cond1_iff : Thm5Cond1 ↔ ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ → ℕ,
    StrictMono x → (∀ i : ℕ, 1 ≤ x i) → (∀ i : ℕ, x (i + 1) - x i ≤ n) →
    Nat.HasDoubleThreeAP x := by rfl

/-- Theorem 5 `(2)` (`BJP_Nov-AVT.tex:424`): bounded-gap positive-integer sequences contain a
double `3`-term AP with index separation `j - i = k - j ≥ m`. -/
def Thm5Cond2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x → (∀ i : ℕ, 1 ≤ x i) →
    (∀ i : ℕ, x (i + 1) - x i ≤ n) →
    ∃ i j k : ℕ, i < j ∧ j < k ∧ j - i = k - j ∧ m ≤ j - i ∧ x i + x k = 2 * x j
/-- Definitional equality for `Thm5Cond2`. -/
theorem thm5Cond2_def : Thm5Cond2 = (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i : ℕ, 1 ≤ x i) → (∀ i : ℕ, x (i + 1) - x i ≤ n) →
    ∃ i j k : ℕ, i < j ∧ j < k ∧ j - i = k - j ∧ m ≤ j - i ∧ x i + x k = 2 * x j) := by rfl
@[simp, grind =] theorem thm5Cond2_iff : Thm5Cond2 ↔ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, ∀ x : ℕ → ℕ,
    StrictMono x → (∀ i : ℕ, 1 ≤ x i) → (∀ i : ℕ, x (i + 1) - x i ≤ n) →
    ∃ i j k : ℕ, i < j ∧ j < k ∧ j - i = k - j ∧ m ≤ j - i ∧ x i + x k = 2 * x j := by rfl

/-- **Theorem 5** (`BJP_Nov-AVT.tex:421-447`): bounded-gap sequences admit a double `3`-term AP
if and only if they admit one with arbitrarily large index step `j - i = k - j ≥ m`. -/
theorem theoremFive : Thm5Cond1 ↔ Thm5Cond2 := by
  refine ⟨fun h1 n hn m x hx _ hgap ↦ ?_, fun h2 n hn x hx hpos hgap ↦ ?_⟩
  · let m' := max m 1; have hm' : 1 ≤ m' := le_max_right m 1
    have hx0 : ∀ k : ℕ, x 0 ≤ x (k * m') := fun k ↦ hx.monotone (Nat.zero_le _)
    let y : ℕ → ℕ := fun j ↦ x ((j + 1) * m') - x (j * m')
    let z : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range (i + 1), y j
    have hz_eq : ∀ i : ℕ, z i = x ((i + 1) * m') - x 0 := fun i ↦ by
      induction i with
      | zero => simp [z, y]
      | succ i ih =>
        dsimp [z] at ih ⊢; rw [Finset.sum_range_succ, ih]; have := hx0 (i + 1)
        have := hx.monotone (Nat.mul_le_mul_right m' (by omega : i + 1 ≤ i + 1 + 1))
        dsimp [y]; omega
    have hz_strict : StrictMono z := fun a b hab ↦ by
      have := hx (Nat.mul_lt_mul_of_pos_right (by omega : a + 1 < b + 1) hm')
      have := hx0 (a + 1); rw [hz_eq a, hz_eq b]; omega
    have hz_pos : ∀ i : ℕ, 1 ≤ z i := fun i ↦ by
      rw [hz_eq i]; have := hx (Nat.mul_pos (by omega : 0 < i + 1) hm'); omega
    have hx_step : ∀ a d : ℕ, x (a + d) - x a ≤ d * n := fun a d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have := hx.monotone (Nat.le_add_right a d)
        have := hx.monotone (by omega : a + d ≤ a + d + 1)
        have hg := hgap (a + d); have heq : a + (d + 1) = a + d + 1 := by omega
        have : d * n + n = (d + 1) * n := by ring
        rw [heq]; omega
    have hz_gap : ∀ i : ℕ, z (i + 1) - z i ≤ m' * n := fun i ↦ by
      have := hx0 (i + 1)
      have := hx.monotone (Nat.mul_le_mul_right m' (by omega : i + 1 ≤ i + 1 + 1))
      have heq : (i + 1) * m' + m' = (i + 1 + 1) * m' := by ring
      have hs := hx_step ((i + 1) * m') m'; rw [hz_eq i, hz_eq (i + 1)]; rw [heq] at hs; omega
    obtain ⟨p, q, r, hpq, hqr, hid, had⟩ :=
      (Nat.hasDoubleThreeAP_iff_of_strictMono hz_strict).mp
        (h1 (m' * n) (Nat.mul_pos hm' hn) z hz_strict hz_pos hz_gap)
    rw [hz_eq p, hz_eq q, hz_eq r] at had
    have := hx0 (p + 1); have := hx0 (q + 1); have := hx0 (r + 1)
    refine ⟨(p + 1) * m', (q + 1) * m', (r + 1) * m',
      Nat.mul_lt_mul_of_pos_right (by omega) hm', Nat.mul_lt_mul_of_pos_right (by omega) hm',
      by rw [← Nat.sub_mul, ← Nat.sub_mul]; congr 1; omega, ?_, by omega⟩
    rw [← Nat.sub_mul]
    exact le_trans (le_max_left m 1)
      (Nat.le_mul_of_pos_left m' (by omega : 1 ≤ (q + 1) - (p + 1)))
  · obtain ⟨i, j, k, hij, hjk, hstep, _, had⟩ := h2 n hn 1 x hx hpos hgap
    exact (Nat.hasDoubleThreeAP_iff_of_strictMono hx).mpr ⟨i, j, k, hij, hjk, by omega, had⟩

/-- `Thm5Cond1` is equivalent to `ProblemOne`. -/
theorem thm5Cond1_iff_problemOne : Thm5Cond1 ↔ ProblemOne :=
  (show Thm5Cond1 ↔ Nat.BrownFreedmanConjecture by
    rw [thm5Cond1_iff, Nat.brownFreedmanConjecture_iff]).trans
    problemOne_iff_brownFreedmanConjecture.symm

end Papers.arxiv_1304_1829
