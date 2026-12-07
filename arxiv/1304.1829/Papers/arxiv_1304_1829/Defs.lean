module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Brown, Veselin Jungić, Andrew Poelstra,
   "On Double 3-Term Arithmetic Progressions", arXiv:1304.1829 (v3),
   https://arxiv.org/abs/1304.1829v3. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Ramsey.Syndetic
public import PaperLib.Combinatorics.Words.AdditiveSquare
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Nth

import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Compactness Bridges for Double Arithmetic Progressions

This module formalizes the core definitions, finite-to-infinite bridges, Ramsey numbers, and
compactness lemmas from Tom Brown, Veselin Jungić, and Andrew Poelstra,
*On Double 3-Term Arithmetic Progressions*, `arXiv:1304.1829v3` (`arXiv:1304.1829`), proved under
standard Lean axioms:

1. **Double arithmetic progressions on lists, finite sets, and arbitrary sets (`ℕ`)**:
   `ListHasDoubleArithProg`, `ListHasDoubleThreeAP`, `FinsetHasDoubleArithProg`,
   `FinsetHasDoubleThreeAP`, `SetHasDoubleArithProg`, and `SetHasDoubleThreeAP` (via `Nat.nth`),
   together with equivalence to `Nat.HasDoubleArithProg` / `Nat.HasDoubleThreeAP` on infinite sets,
   relative-interval lifting (`Set.IsIntervalOf`, `Finset.IsIntervalOf`), translation invariance,
   and consecutive-difference bridges to `List.HasAdditiveSquareFactor`.
2. **Problems 1 and 2 (`BJP_Nov-AVT.tex:101-114`)**:
   `ProblemOne` (equivalence to `Nat.BrownFreedmanConjecture` and `Nat.AdditiveSquareConjecture`)
   and `ProblemTwo` (monochromatic double `3`-term arithmetic progressions in finite colorings of
   positive integers).
3. **Double van der Waerden numbers (`BJP_Nov-AVT.tex:134-138, 188, 350-352`)**:
   `HasMonoDoubleArithProg`, `IsDoubleAPRamsey`, `DoubleVanDerWaerdenExists`,
   `doubleVanDerWaerdenENat`, `doubleVanDerWaerden` (`w*(r, k)`), `IsGapBoundedColoring`,
   `IsGapDoubleAPRamsey`, `GapDoubleVanDerWaerdenExists`, `gapDoubleVanDerWaerdenENat`,
   `gapDoubleVanDerWaerden` (`w*(k; a₁, ..., aᵣ)`), `uniformGapDoubleVanDerWaerdenENat`,
   `uniformGapDoubleVanDerWaerden` (`w*(3, 3; d)`), and `ConjectureTwo`.
4. **Compactness principles (`Finset.rado_selection`)**:
   `exists_infinite_coloring_avoiding_doubleAP` and `exists_ramsey_threshold_of_problemTwo_at`
   for finite colorings of positive integers.

## Main declarations

- `Papers.arxiv_1304_1829.ListHasDoubleArithProg`,
  `Papers.arxiv_1304_1829.ListHasDoubleThreeAP`,
  `Papers.arxiv_1304_1829.FinsetHasDoubleArithProg`,
  `Papers.arxiv_1304_1829.FinsetHasDoubleThreeAP`,
  `Papers.arxiv_1304_1829.SetHasDoubleArithProg`,
  `Papers.arxiv_1304_1829.SetHasDoubleThreeAP`.
- `Papers.arxiv_1304_1829.ProblemOne`, `Papers.arxiv_1304_1829.ProblemTwo`,
  `Papers.arxiv_1304_1829.problemOne_iff_brownFreedmanConjecture`,
  `Papers.arxiv_1304_1829.problemOne_iff_additiveSquareConjecture`.
- `Papers.arxiv_1304_1829.HasMonoDoubleArithProg`,
  `Papers.arxiv_1304_1829.IsDoubleAPRamsey`,
  `Papers.arxiv_1304_1829.DoubleVanDerWaerdenExists`,
  `Papers.arxiv_1304_1829.doubleVanDerWaerdenENat`,
  `Papers.arxiv_1304_1829.doubleVanDerWaerden`,
  `Papers.arxiv_1304_1829.IsGapBoundedColoring`,
  `Papers.arxiv_1304_1829.IsGapDoubleAPRamsey`,
  `Papers.arxiv_1304_1829.GapDoubleVanDerWaerdenExists`,
  `Papers.arxiv_1304_1829.gapDoubleVanDerWaerdenENat`,
  `Papers.arxiv_1304_1829.gapDoubleVanDerWaerden`,
  `Papers.arxiv_1304_1829.uniformGapDoubleVanDerWaerdenENat`,
  `Papers.arxiv_1304_1829.uniformGapDoubleVanDerWaerden`,
  `Papers.arxiv_1304_1829.ConjectureTwo`.
- `Papers.arxiv_1304_1829.exists_infinite_coloring_avoiding_doubleAP`,
  `Papers.arxiv_1304_1829.exists_ramsey_threshold_of_problemTwo_at`.

## Source correspondence

Corresponds to `BJP_Nov-AVT.tex` (`arXiv:1304.1829`):
- Conjecture 1 & Problem 1 (`BJP_Nov-AVT.tex:76-77, 95-106`): `ProblemOne`,
  `problemOne_iff_brownFreedmanConjecture`, `problemOne_iff_additiveSquareConjecture`.
- Problem 2 (`BJP_Nov-AVT.tex:112-114`): `ProblemTwo`, `ProblemTwoAt`.
- Definition 1 (`BJP_Nov-AVT.tex:134-138`) & `w*(3, 3; d)` (`BJP_Nov-AVT.tex:188`):
  `IsDoubleAPRamsey`, `DoubleVanDerWaerdenExists`, `doubleVanDerWaerdenENat`,
  `doubleVanDerWaerden`, `IsGapBoundedColoring`, `IsGapDoubleAPRamsey`,
  `GapDoubleVanDerWaerdenExists`, `gapDoubleVanDerWaerdenENat`, `gapDoubleVanDerWaerden`,
  `uniformGapDoubleVanDerWaerdenENat`, `uniformGapDoubleVanDerWaerden`.
- Conjecture 2 (`BJP_Nov-AVT.tex:350-352`): `ConjectureTwo`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 4 `(3a)` in
`Equivalences.lean`).
-/

public section

namespace Papers.arxiv_1304_1829

open scoped Finset

/-! ### 1. Double Arithmetic Progressions on Lists, Finite Sets, and Arbitrary Sets -/

/-- A finite list `xs : List ℕ` contains a **double `k`-term arithmetic progression** if there
exist index parameters `p₀, d` (`0 < d`) and value parameters `a₀, Δ` (`0 < Δ`) such that for all
`u < k`, `p₀ + u * d < xs.length` and `xs[p₀ + u * d] = a₀ + u * Δ`. -/
def ListHasDoubleArithProg (k : ℕ) (xs : List ℕ) : Prop :=
  ∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧
    ∀ u : ℕ, u < k → ∃ h : p₀ + u * d < xs.length, xs[p₀ + u * d]'h = a₀ + u * Δ

/-- Definitional equality for `ListHasDoubleArithProg`. -/
theorem listHasDoubleArithProg_def (k : ℕ) (xs : List ℕ) :
    ListHasDoubleArithProg k xs =
      (∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧
        ∀ u : ℕ, u < k → ∃ h : p₀ + u * d < xs.length, xs[p₀ + u * d]'h = a₀ + u * Δ) := by
  rfl

@[simp, grind =] theorem listHasDoubleArithProg_iff {k : ℕ} {xs : List ℕ} :
    ListHasDoubleArithProg k xs ↔
      ∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧
        ∀ u : ℕ, u < k → ∃ h : p₀ + u * d < xs.length, xs[p₀ + u * d]'h = a₀ + u * Δ := by
  rfl

/-- A finite list `xs : List ℕ` contains a **double `3`-term arithmetic progression** if
`ListHasDoubleArithProg 3 xs`. -/
def ListHasDoubleThreeAP (xs : List ℕ) : Prop := ListHasDoubleArithProg 3 xs

/-- Definitional equality for `ListHasDoubleThreeAP`. -/
theorem listHasDoubleThreeAP_def (xs : List ℕ) :
    ListHasDoubleThreeAP xs = ListHasDoubleArithProg 3 xs := by rfl

@[simp, grind =] theorem listHasDoubleThreeAP_iff {xs : List ℕ} :
    ListHasDoubleThreeAP xs ↔ ListHasDoubleArithProg 3 xs := by rfl

/-- Midpoint characterization of `ListHasDoubleThreeAP` for strictly increasing lists. -/
theorem listHasDoubleThreeAP_iff_midpoint {xs : List ℕ} (hstrict : xs.Pairwise (· < ·)) :
    ListHasDoubleThreeAP xs ↔
      ∃ (i j r : ℕ) (hi : i < xs.length) (hj : j < xs.length) (hr : r < xs.length),
        i < j ∧ j < r ∧ i + r = 2 * j ∧ xs[i]'hi + xs[r]'hr = 2 * xs[j]'hj := by
  constructor
  · rintro ⟨p₀, d, a₀, Δ, hd, _, hap⟩
    obtain ⟨h0, e0⟩ := hap 0 (by omega)
    obtain ⟨h1, e1⟩ := hap 1 (by omega)
    obtain ⟨h2, e2⟩ := hap 2 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2 e0 e1 e2
    exact ⟨p₀, p₀ + d, p₀ + 2 * d, h0, h1, h2, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, r, hi, hj, hr, hij, _, hid, had⟩
    have hlt : xs[i]'hi < xs[j]'hj := List.pairwise_iff_getElem.mp hstrict i j hi hj hij
    refine ⟨i, j - i, xs[i]'hi, xs[j]'hj - xs[i]'hi, by omega, by omega, fun u hu ↦ ?_⟩
    rcases u with _ | _ | _ | u
    · exact ⟨by simpa using hi, by simp⟩
    · have hj_eq : i + (0 + 1) * (j - i) = j := by omega
      refine ⟨by omega, ?_⟩
      have hget : xs[i + (0 + 1) * (j - i)]'(by omega) = xs[j]'hj := by congr 1
      rw [hget]; omega
    · have hr_eq : i + (1 + 1) * (j - i) = r := by omega
      refine ⟨by omega, ?_⟩
      have hget : xs[i + (1 + 1) * (j - i)]'(by omega) = xs[r]'hr := by congr 1
      rw [hget]; omega
    · omega

/-- Consecutive differences of a list `xs : List ℕ`: the list of length `xs.length - 1` whose
`i`-th entry is `xs[i + 1] - xs[i]`. -/
def listDiffs (xs : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin (xs.length - 1) ↦ xs[i.1 + 1]'(by omega) - xs[i.1]'(by omega)

/-- Definitional equality for `listDiffs`. -/
theorem listDiffs_def (xs : List ℕ) :
    listDiffs xs =
      List.ofFn fun i : Fin (xs.length - 1) ↦ xs[i.1 + 1]'(by omega) - xs[i.1]'(by omega) := by
  rfl

@[simp] theorem length_listDiffs (xs : List ℕ) : (listDiffs xs).length = xs.length - 1 := by
  rw [listDiffs_def, List.length_ofFn]

@[simp] theorem getElem_listDiffs (xs : List ℕ) (i : ℕ) (hi : i < (listDiffs xs).length) :
    (listDiffs xs)[i]'hi =
      xs[i + 1]'(by rw [length_listDiffs] at hi; omega) -
        xs[i]'(by rw [length_listDiffs] at hi; omega) := by
  simp only [listDiffs_def, List.getElem_ofFn]

private lemma sum_slice_listDiffs {xs : List ℕ} (hstrict : xs.Pairwise (· < ·))
    (i L : ℕ) (hle : i + L < xs.length) :
    (((listDiffs xs).drop i).take L).sum =
      xs[i + L]'hle - xs[i]'(by omega) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hlen_d : i + L < (listDiffs xs).length := by rw [length_listDiffs]; omega
    have htake : ((listDiffs xs).drop i).take (L + 1) =
        ((listDiffs xs).drop i).take L ++ [(listDiffs xs)[i + L]'hlen_d] := by
      have h1 : L < ((listDiffs xs).drop i).length := by rw [List.length_drop]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem h1, Option.toList_some, List.getElem_drop]
    rw [htake, List.sum_append, List.sum_singleton, ih (by omega), getElem_listDiffs]
    have hmono : ∀ a b (ha : a < xs.length) (hb : b < xs.length), a ≤ b → xs[a]'ha ≤ xs[b]'hb := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hstrict a b ha hb hlt).le
    have hle1 : xs[i]'(by omega) ≤ xs[i + L]'(by omega) := hmono i (i + L) _ _ (by omega)
    have hle2 : xs[i + L]'(by omega) ≤ xs[i + (L + 1)]'hle :=
      hmono (i + L) (i + (L + 1)) _ _ (by omega)
    have heq : xs[i + L + 1]'(by omega) = xs[i + (L + 1)]'hle := by congr 1
    rw [heq]
    omega

/-- For a strictly increasing list `xs : List ℕ`, `listDiffs xs` contains an additive square factor
if and only if `xs` contains a double `3`-term arithmetic progression. -/
theorem hasAdditiveSquareFactor_listDiffs_iff {xs : List ℕ} (hstrict : xs.Pairwise (· < ·)) :
    List.HasAdditiveSquareFactor (listDiffs xs) ↔ ListHasDoubleThreeAP xs := by
  rw [List.hasAdditiveSquareFactor_iff_exists_slice, listHasDoubleThreeAP_iff_midpoint hstrict]
  constructor
  · rintro ⟨i, L, hL, hle, hsum⟩
    rw [length_listDiffs] at hle
    have hltN : i + 2 * L < xs.length := by omega
    have hs1 := sum_slice_listDiffs hstrict i L (by omega)
    have hs2 := sum_slice_listDiffs hstrict (i + L) L (by omega)
    have hlt1 : xs[i]'(by omega) < xs[i + L]'(by omega) :=
      List.pairwise_iff_getElem.mp hstrict i (i + L) _ _ (by omega)
    have hlt2 : xs[i + L]'(by omega) < xs[i + 2 * L]'hltN :=
      List.pairwise_iff_getElem.mp hstrict (i + L) (i + 2 * L) _ _ (by omega)
    have heq2 : xs[i + L + L]'(by omega) = xs[i + 2 * L]'hltN := by congr 1; omega
    rw [heq2] at hs2
    refine ⟨i, i + L, i + 2 * L, by omega, by omega, hltN, by omega, by omega, by omega, ?_⟩
    omega
  · rintro ⟨i, j, r, hi, hj, hr, hij, hjr, hid, had⟩
    let L := j - i
    have hL : 1 ≤ L := by omega
    have hj_eq : i + L = j := by omega
    have hr_eq : i + 2 * L = r := by omega
    refine ⟨i, L, hL, by rw [length_listDiffs]; omega, ?_⟩
    have hs1 := sum_slice_listDiffs hstrict i L (hj_eq ▸ hj)
    have hs2 := sum_slice_listDiffs hstrict (i + L) L (by omega)
    have hlt1 : xs[i]'hi < xs[j]'hj := List.pairwise_iff_getElem.mp hstrict i j hi hj hij
    have hlt2 : xs[j]'hj < xs[r]'hr := List.pairwise_iff_getElem.mp hstrict j r hj hr hjr
    have heq1 : xs[i + L]'(hj_eq ▸ hj) = xs[j]'hj := by congr 1
    have heq2 : xs[i + L + L]'(by omega) = xs[r]'hr := by congr 1; omega
    rw [hs1, hs2, heq1, heq2]
    omega

/-- A finite set `H : Finset ℕ` contains a **double `k`-term arithmetic progression** when its
strictly increasing enumeration `H.orderEmbOfFin rfl` contains a `k`-term progression of indices
whose values also form a positive-step arithmetic progression. -/
def FinsetHasDoubleArithProg (k : ℕ) (H : Finset ℕ) : Prop :=
  ∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧
    ∀ u : ℕ, u < k →
      ∃ h : p₀ + u * d < H.card, H.orderEmbOfFin rfl ⟨p₀ + u * d, h⟩ = a₀ + u * Δ

/-- Definitional equality for `FinsetHasDoubleArithProg`. -/
theorem finsetHasDoubleArithProg_def (k : ℕ) (H : Finset ℕ) :
    FinsetHasDoubleArithProg k H =
      (∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧
        ∀ u : ℕ, u < k →
          ∃ h : p₀ + u * d < H.card, H.orderEmbOfFin rfl ⟨p₀ + u * d, h⟩ = a₀ + u * Δ) := by
  rfl

@[simp, grind =] theorem finsetHasDoubleArithProg_iff {k : ℕ} {H : Finset ℕ} :
    FinsetHasDoubleArithProg k H ↔
      ∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧
        ∀ u : ℕ, u < k →
          ∃ h : p₀ + u * d < H.card, H.orderEmbOfFin rfl ⟨p₀ + u * d, h⟩ = a₀ + u * Δ := by
  rfl

/-- A finite set `H : Finset ℕ` contains a **double `3`-term arithmetic progression** if
`FinsetHasDoubleArithProg 3 H`. -/
def FinsetHasDoubleThreeAP (H : Finset ℕ) : Prop := FinsetHasDoubleArithProg 3 H

/-- Definitional equality for `FinsetHasDoubleThreeAP`. -/
theorem finsetHasDoubleThreeAP_def (H : Finset ℕ) :
    FinsetHasDoubleThreeAP H = FinsetHasDoubleArithProg 3 H := by rfl

@[simp, grind =] theorem finsetHasDoubleThreeAP_iff {H : Finset ℕ} :
    FinsetHasDoubleThreeAP H ↔ FinsetHasDoubleArithProg 3 H := by rfl

/-- Equivalence between `FinsetHasDoubleArithProg k H` and
`ListHasDoubleArithProg k (H.sort (· ≤ ·))`. -/
theorem finsetHasDoubleArithProg_iff_sort {k : ℕ} {H : Finset ℕ} :
    FinsetHasDoubleArithProg k H ↔ ListHasDoubleArithProg k (H.sort (· ≤ ·)) := by
  simp only [finsetHasDoubleArithProg_iff, listHasDoubleArithProg_iff, Finset.length_sort]
  refine exists_congr fun p₀ ↦ exists_congr fun d ↦ exists_congr fun a₀ ↦ exists_congr fun Δ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun u ↦ imp_congr_right fun _ ↦
      exists_congr fun h ↦ ?_
  rw [Finset.orderEmbOfFin_apply, Fin.getElem_fin]

/-- An arbitrary subset `A : Set ℕ` contains a **double `k`-term arithmetic progression** if its
strictly increasing `0`-indexed enumeration `Nat.nth (· ∈ A)` contains a `k`-term progression of
valid indices (strictly below `#hf.toFinset` when `A` is finite) whose values form a positive-step
arithmetic progression. -/
def SetHasDoubleArithProg (k : ℕ) (A : Set ℕ) : Prop :=
  ∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧
    ∀ u : ℕ, u < k →
      (∀ hf : A.Finite, p₀ + u * d < hf.toFinset.card) ∧
        Nat.nth (· ∈ A) (p₀ + u * d) = a₀ + u * Δ

/-- Definitional equality for `SetHasDoubleArithProg`. -/
theorem setHasDoubleArithProg_def (k : ℕ) (A : Set ℕ) :
    SetHasDoubleArithProg k A =
      (∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧
        ∀ u : ℕ, u < k →
          (∀ hf : A.Finite, p₀ + u * d < hf.toFinset.card) ∧
            Nat.nth (· ∈ A) (p₀ + u * d) = a₀ + u * Δ) := by
  rfl

@[simp, grind =] theorem setHasDoubleArithProg_iff {k : ℕ} {A : Set ℕ} :
    SetHasDoubleArithProg k A ↔
      ∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧
        ∀ u : ℕ, u < k →
          (∀ hf : A.Finite, p₀ + u * d < hf.toFinset.card) ∧
            Nat.nth (· ∈ A) (p₀ + u * d) = a₀ + u * Δ := by
  rfl

/-- An arbitrary subset `A : Set ℕ` contains a **double `3`-term arithmetic progression** if
`SetHasDoubleArithProg 3 A`. -/
def SetHasDoubleThreeAP (A : Set ℕ) : Prop := SetHasDoubleArithProg 3 A

/-- Definitional equality for `SetHasDoubleThreeAP`. -/
theorem setHasDoubleThreeAP_def (A : Set ℕ) :
    SetHasDoubleThreeAP A = SetHasDoubleArithProg 3 A := by rfl

@[simp, grind =] theorem setHasDoubleThreeAP_iff {A : Set ℕ} :
    SetHasDoubleThreeAP A ↔ SetHasDoubleArithProg 3 A := by rfl

/-- On an infinite set `A : Set ℕ`, `SetHasDoubleArithProg k A` coincides with
`Nat.HasDoubleArithProg k (Nat.nth (· ∈ A))`. -/
theorem setHasDoubleArithProg_iff_of_infinite {k : ℕ} {A : Set ℕ} (hA : A.Infinite) :
    SetHasDoubleArithProg k A ↔ Nat.HasDoubleArithProg k (Nat.nth (· ∈ A)) := by
  simp only [setHasDoubleArithProg_iff, Nat.hasDoubleArithProg_iff]
  refine exists_congr fun p₀ ↦ exists_congr fun d ↦ exists_congr fun a₀ ↦ exists_congr fun Δ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hf ↦ absurd hf hA, h⟩⟩

/-- On an infinite set `A : Set ℕ`, `SetHasDoubleThreeAP A` coincides with
`Nat.HasDoubleThreeAP (Nat.nth (· ∈ A))`. -/
theorem setHasDoubleThreeAP_iff_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    SetHasDoubleThreeAP A ↔ Nat.HasDoubleThreeAP (Nat.nth (· ∈ A)) := by
  rw [setHasDoubleThreeAP_iff, Nat.hasDoubleThreeAP_iff]
  exact setHasDoubleArithProg_iff_of_infinite hA

/-- On a finite set `H : Finset ℕ`, `SetHasDoubleArithProg k (H : Set ℕ)` coincides with
`FinsetHasDoubleArithProg k H`. -/
theorem setHasDoubleArithProg_coe_finset_iff {k : ℕ} {H : Finset ℕ} :
    SetHasDoubleArithProg k (H : Set ℕ) ↔ FinsetHasDoubleArithProg k H := by
  have hf : {x : ℕ | x ∈ (H : Set ℕ)}.Finite := H.finite_toSet
  have hto : hf.toFinset = H := by ext x; simp
  have hget : ∀ (n : ℕ) (hlt : n < H.card),
      Nat.nth (· ∈ (H : Set ℕ)) n = H.orderEmbOfFin rfl ⟨n, hlt⟩ := by
    intro n hlt
    rw [Nat.nth_eq_getD_sort hf, hto, Finset.orderEmbOfFin_apply, List.getD_eq_getElem,
      Fin.getElem_fin]
  constructor
  · rintro ⟨p₀, d, a₀, Δ, hd, hΔ, hap⟩
    refine ⟨p₀, d, a₀, Δ, hd, hΔ, fun u hu ↦ ?_⟩
    obtain ⟨hcard, hval⟩ := hap u hu
    have hlt : p₀ + u * d < H.card := hto ▸ hcard hf
    exact ⟨hlt, (hget _ hlt).symm.trans hval⟩
  · rintro ⟨p₀, d, a₀, Δ, hd, hΔ, hap⟩
    refine ⟨p₀, d, a₀, Δ, hd, hΔ, fun u hu ↦ ?_⟩
    obtain ⟨hlt, hval⟩ := hap u hu
    refine ⟨fun hf' ↦ ?_, (hget _ hlt).trans hval⟩
    have hto' : hf'.toFinset = H := by ext x; simp
    rwa [hto']

/-- Midpoint characterization of `SetHasDoubleThreeAP` on an arbitrary `A : Set ℕ`. -/
theorem setHasDoubleThreeAP_iff_midpoint {A : Set ℕ} :
    SetHasDoubleThreeAP A ↔
      ∃ i j r : ℕ, i < j ∧ j < r ∧ (∀ hf : A.Finite, r < hf.toFinset.card) ∧
        i + r = 2 * j ∧
        Nat.nth (· ∈ A) i + Nat.nth (· ∈ A) r = 2 * Nat.nth (· ∈ A) j := by
  constructor
  · rintro ⟨p₀, d, a₀, Δ, hd, _, hap⟩
    obtain ⟨_, e0⟩ := hap 0 (by omega)
    obtain ⟨_, e1⟩ := hap 1 (by omega)
    obtain ⟨hc2, e2⟩ := hap 2 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at e0 e1 e2
    exact ⟨p₀, p₀ + d, p₀ + 2 * d, by omega, by omega, hc2, by omega, by omega⟩
  · rintro ⟨i, j, r, hij, hjr, hcr, hid, had⟩
    have hcj : ∀ hf : A.Finite, j < hf.toFinset.card := fun hf ↦ lt_trans hjr (hcr hf)
    have hlt : Nat.nth (· ∈ A) i < Nat.nth (· ∈ A) j := Nat.nth_lt_nth' hij hcj
    refine ⟨i, j - i, Nat.nth (· ∈ A) i, Nat.nth (· ∈ A) j - Nat.nth (· ∈ A) i,
      by omega, by omega, fun u hu ↦ ?_⟩
    rcases u with _ | _ | _ | u
    · exact ⟨fun hf ↦ by have := hcr hf; omega, by simp⟩
    · have hj_eq : i + 1 * (j - i) = j := by omega
      exact ⟨fun hf ↦ by rw [hj_eq]; exact hcj hf, by rw [hj_eq]; omega⟩
    · have hr_eq : i + 2 * (j - i) = r := by omega
      exact ⟨fun hf ↦ by rw [hr_eq]; exact hcr hf, by rw [hr_eq]; omega⟩
    · omega

/-! ### 2. Relative-Interval Lifting and Translation Invariance -/

private lemma nth_isIntervalOf_shift {I X : Set ℕ} (hIX : I.IsIntervalOf X)
    {p : ℕ} (hp : ∀ hf : I.Finite, p < hf.toFinset.card) :
    ∃ s : ℕ, ∀ q ≤ p,
      (∀ hfX : X.Finite, s + q < hfX.toFinset.card) ∧
        Nat.nth (· ∈ I) q = Nat.nth (· ∈ X) (s + q) := by
  have hx0_I : Nat.nth (· ∈ I) 0 ∈ I :=
    Nat.nth_mem 0 fun hf ↦ lt_of_le_of_lt (Nat.zero_le p) (hp hf)
  have hx0_X : Nat.nth (· ∈ I) 0 ∈ X := hIX.1 hx0_I
  obtain ⟨s, hs_card, hs_eq⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ X)) hx0_X
  refine ⟨s, fun q hqp ↦ ?_⟩
  induction q with
  | zero =>
    exact ⟨by simpa using hs_card, by simpa using hs_eq.symm⟩
  | succ q ih =>
    obtain ⟨hcard_q, heq_q⟩ := ih (by omega)
    have hq1_cardI : ∀ hf : I.Finite, q + 1 < hf.toFinset.card :=
      fun hf ↦ lt_of_le_of_lt hqp (hp hf)
    have hy_I : Nat.nth (· ∈ I) (q + 1) ∈ I := Nat.nth_mem (q + 1) hq1_cardI
    have hy_X : Nat.nth (· ∈ I) (q + 1) ∈ X := hIX.1 hy_I
    obtain ⟨tX, htX_card, htX_eq⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ X)) hy_X
    have hlt_I : Nat.nth (· ∈ I) q < Nat.nth (· ∈ I) (q + 1) :=
      Nat.nth_lt_nth' (p := (· ∈ I)) (Nat.lt_succ_self q) hq1_cardI
    have hlt_X_val : Nat.nth (· ∈ X) (s + q) < Nat.nth (· ∈ X) tX := by
      rwa [← heq_q, htX_eq]
    have hsq_lt_tX : s + q < tX := by
      by_contra hge
      have hle := Nat.nth_le_nth' (p := (· ∈ X)) (Nat.le_of_not_lt hge) hcard_q
      omega
    have htX_eq_succ : tX = s + q + 1 := by
      by_contra hne
      have hlt_mid : s + q + 1 < tX := by omega
      have hmid_card : ∀ hfX : X.Finite, s + q + 1 < hfX.toFinset.card :=
        fun hfX ↦ lt_trans hlt_mid (htX_card hfX)
      let z := Nat.nth (· ∈ X) (s + q + 1)
      have hz_X : z ∈ X := Nat.nth_mem (p := (· ∈ X)) (s + q + 1) hmid_card
      have hz_gt : Nat.nth (· ∈ I) q < z := by
        rw [heq_q]
        exact Nat.nth_lt_nth' (p := (· ∈ X)) (Nat.lt_succ_self (s + q)) hmid_card
      have hz_lt : z < Nat.nth (· ∈ I) (q + 1) := by
        rw [← htX_eq]
        exact Nat.nth_lt_nth' (p := (· ∈ X)) hlt_mid htX_card
      have hq_I : Nat.nth (· ∈ I) q ∈ I :=
        Nat.nth_mem (p := (· ∈ I)) q fun hf ↦ lt_trans (Nat.lt_succ_self q) (hq1_cardI hf)
      have hz_I : z ∈ I := hIX.2 _ hq_I _ hy_I z hz_X hz_gt hz_lt
      obtain ⟨r, hr_card, hr_eq⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ I)) hz_I
      have hqr : q < r := by
        by_contra hle
        have hle1 := Nat.nth_le_nth' (p := (· ∈ I)) (Nat.le_of_not_lt hle)
          (fun hf ↦ lt_trans (Nat.lt_succ_self q) (hq1_cardI hf))
        rw [hr_eq] at hle1
        exact Nat.not_lt.mpr hle1 hz_gt
      have hrq1 : r < q + 1 := by
        by_contra hge
        have hle2 := Nat.nth_le_nth' (p := (· ∈ I)) (Nat.le_of_not_lt hge) hr_card
        rw [hr_eq] at hle2
        exact Nat.not_lt.mpr hle2 hz_lt
      omega
    refine ⟨fun hfX ↦ by rw [← Nat.add_assoc, ← htX_eq_succ]; exact htX_card hfX, ?_⟩
    rw [← Nat.add_assoc, ← htX_eq_succ, htX_eq]

/-- **Relative-interval lifting**: if `I` is an order-convex subset (`Set.IsIntervalOf I X`) of `X`
and `I` contains a double `k`-term arithmetic progression, then `X` contains a double `k`-term
arithmetic progression. -/
theorem SetHasDoubleArithProg.of_isIntervalOf {k : ℕ} {I X : Set ℕ} (hIX : I.IsIntervalOf X)
    (hI : SetHasDoubleArithProg k I) : SetHasDoubleArithProg k X := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases hI with ⟨p₀, d, a₀, Δ, hd, hΔ, _⟩
    exact ⟨p₀, d, a₀, Δ, hd, hΔ, fun _ hu ↦ absurd hu (Nat.not_lt_zero _)⟩
  · rcases hI with ⟨p₀, d, a₀, Δ, hd, hΔ, hap⟩
    have hlast : ∀ hf : I.Finite, p₀ + (k - 1) * d < hf.toFinset.card := (hap (k - 1) (by omega)).1
    obtain ⟨s, hs⟩ := nth_isIntervalOf_shift hIX hlast
    refine ⟨s + p₀, d, a₀, Δ, hd, hΔ, fun u hu ↦ ?_⟩
    have hle : p₀ + u * d ≤ p₀ + (k - 1) * d :=
      Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) p₀
    obtain ⟨hcardX, heqX⟩ := hs (p₀ + u * d) hle
    have hidx : s + p₀ + u * d = s + (p₀ + u * d) := by omega
    rw [hidx]
    exact ⟨hcardX, heqX.symm.trans (hap u hu).2⟩

/-- Relative-interval lifting for `SetHasDoubleThreeAP`. -/
theorem SetHasDoubleThreeAP.of_isIntervalOf {I X : Set ℕ} (hIX : I.IsIntervalOf X)
    (hI : SetHasDoubleThreeAP I) : SetHasDoubleThreeAP X :=
  SetHasDoubleArithProg.of_isIntervalOf hIX hI

/-- Intersection with any closed interval `[a, b]` forms a relative interval `Set.IsIntervalOf`. -/
theorem isIntervalOf_inter_Icc (X : Set ℕ) (a b : ℕ) :
    (X ∩ Set.Icc a b).IsIntervalOf X := by
  rw [Set.isIntervalOf_iff]
  refine ⟨Set.inter_subset_left, fun x hx y hy z hz hxz hzy ↦ ⟨hz, ?_⟩⟩
  exact ⟨le_trans hx.2.1 hxz.le, le_trans hzy.le hy.2.2⟩

private lemma nth_image_add_left (A : Set ℕ) (c : ℕ) :
    ∀ n : ℕ, (∀ hf : A.Finite, n < hf.toFinset.card) →
      Nat.nth (· ∈ (c + ·) '' A) n = c + Nat.nth (· ∈ A) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hcard_img : ∀ hf' : ((c + ·) '' A).Finite, n < hf'.toFinset.card := by
      intro hf'
      have hA_fin : A.Finite :=
        Set.Finite.of_finite_image hf' (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
      have hto : hf'.toFinset = hA_fin.toFinset.image (c + ·) := by
        ext z
        simp
      rw [hto, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)]
      exact hn hA_fin
    have hleast_A := Nat.isLeast_nth (p := (· ∈ A)) hn
    have hleast_img := Nat.isLeast_nth (p := (· ∈ (c + ·) '' A)) hcard_img
    apply le_antisymm
    · refine hleast_img.2 ⟨⟨Nat.nth (· ∈ A) n, hleast_A.1.1, rfl⟩, fun k hk ↦ ?_⟩
      rw [ih k hk (fun hf ↦ lt_trans hk (hn hf))]
      exact Nat.add_lt_add_left (hleast_A.1.2 k hk) c
    · obtain ⟨⟨y, hyA, hy_eq⟩, hy_gt⟩ := hleast_img.1
      rw [← hy_eq]
      suffices hle : Nat.nth (· ∈ A) n ≤ y from Nat.add_le_add_left hle c
      refine hleast_A.2 ⟨hyA, fun k hk ↦ ?_⟩
      have hck := hy_gt k hk
      rw [ih k hk (fun hf ↦ lt_trans hk (hn hf)), ← hy_eq] at hck
      exact Nat.lt_of_add_lt_add_left hck

/-- Translation invariance of `SetHasDoubleArithProg` under `x ↦ c + x`. -/
theorem setHasDoubleArithProg_image_add_left_iff (k : ℕ) (A : Set ℕ) (c : ℕ) :
    SetHasDoubleArithProg k ((c + ·) '' A) ↔ SetHasDoubleArithProg k A := by
  have hfin_iff : ((c + ·) '' A).Finite ↔ A.Finite :=
    ⟨fun hf ↦ Set.Finite.of_finite_image hf (fun _ _ _ _ h ↦ Nat.add_left_cancel h),
     fun hf ↦ hf.image (c + ·)⟩
  have hcard_eq : ∀ (hfA : A.Finite) (hfI : ((c + ·) '' A).Finite),
      hfI.toFinset.card = hfA.toFinset.card := by
    intro hfA hfI
    have hto : hfI.toFinset = hfA.toFinset.image (c + ·) := by ext z; simp
    rw [hto, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)]
  constructor
  · rintro ⟨p₀, d, a₀, Δ, hd, hΔ, hap⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨p₀, d, a₀, Δ, hd, hΔ, fun _ hu ↦ absurd hu (Nat.not_lt_zero _)⟩
    · have h0 := hap 0 hk
      have hc0 : ∀ hf : A.Finite, p₀ < hf.toFinset.card := by
        intro hf
        have hfI := hfin_iff.mpr hf
        simpa [hcard_eq hf hfI] using h0.1 hfI
      have hnth0 := nth_image_add_left A c p₀ hc0
      simp only [Nat.zero_mul, Nat.add_zero] at h0
      have hge_c : c ≤ a₀ := by omega
      refine ⟨p₀, d, a₀ - c, Δ, hd, hΔ, fun u hu ↦ ?_⟩
      obtain ⟨hcardI, hvalI⟩ := hap u hu
      have hcardA : ∀ hf : A.Finite, p₀ + u * d < hf.toFinset.card := by
        intro hf
        have hfI := hfin_iff.mpr hf
        simpa [hcard_eq hf hfI] using hcardI hfI
      have hnthu := nth_image_add_left A c (p₀ + u * d) hcardA
      exact ⟨hcardA, by omega⟩
  · rintro ⟨p₀, d, a₀, Δ, hd, hΔ, hap⟩
    refine ⟨p₀, d, c + a₀, Δ, hd, hΔ, fun u hu ↦ ?_⟩
    obtain ⟨hcardA, hvalA⟩ := hap u hu
    have hcardI : ∀ hfI : ((c + ·) '' A).Finite, p₀ + u * d < hfI.toFinset.card := by
      intro hfI
      have hfA := hfin_iff.mp hfI
      simpa [hcard_eq hfA hfI] using hcardA hfA
    have hnthu := nth_image_add_left A c (p₀ + u * d) hcardA
    exact ⟨hcardI, by omega⟩

/-- Right-translation invariance of `SetHasDoubleArithProg` under `x ↦ x + c`. -/
theorem setHasDoubleArithProg_image_add_right_iff (k : ℕ) (A : Set ℕ) (c : ℕ) :
    SetHasDoubleArithProg k ((· + c) '' A) ↔ SetHasDoubleArithProg k A := by
  have heq : (· + c) '' A = (c + ·) '' A := by ext x; simp [Nat.add_comm]
  rw [heq, setHasDoubleArithProg_image_add_left_iff]

/-- Translation invariance of `SetHasDoubleThreeAP` under `x ↦ c + x`. -/
theorem setHasDoubleThreeAP_image_add_left_iff (A : Set ℕ) (c : ℕ) :
    SetHasDoubleThreeAP ((c + ·) '' A) ↔ SetHasDoubleThreeAP A :=
  setHasDoubleArithProg_image_add_left_iff 3 A c

/-- Right-translation invariance of `SetHasDoubleThreeAP` under `x ↦ x + c`. -/
theorem setHasDoubleThreeAP_image_add_right_iff (A : Set ℕ) (c : ℕ) :
    SetHasDoubleThreeAP ((· + c) '' A) ↔ SetHasDoubleThreeAP A :=
  setHasDoubleArithProg_image_add_right_iff 3 A c

/-! ### 3. Problems 1 and 2 (`BJP_Nov-AVT.tex:101-114`) -/

/-- **Problem 1** (`BJP_Nov-AVT.tex:101-102`): does every strictly increasing sequence of positive
integers with bounded gaps contain a double `3`-term arithmetic progression? -/
def ProblemOne : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → (∀ n : ℕ, 1 ≤ a n) →
    (∃ K : ℕ, ∀ n : ℕ, a (n + 1) - a n ≤ K) → Nat.HasDoubleThreeAP a

/-- Definitional equality for `ProblemOne`. -/
theorem problemOne_def :
    ProblemOne =
      (∀ a : ℕ → ℕ, StrictMono a → (∀ n : ℕ, 1 ≤ a n) →
        (∃ K : ℕ, ∀ n : ℕ, a (n + 1) - a n ≤ K) → Nat.HasDoubleThreeAP a) := by
  rfl

@[simp, grind =] theorem problemOne_iff :
    ProblemOne ↔
      ∀ a : ℕ → ℕ, StrictMono a → (∀ n : ℕ, 1 ≤ a n) →
        (∃ K : ℕ, ∀ n : ℕ, a (n + 1) - a n ≤ K) → Nat.HasDoubleThreeAP a := by
  rfl

/-- `ProblemOne` is equivalent to the canonical `Nat.BrownFreedmanConjecture` predicate. -/
theorem problemOne_iff_brownFreedmanConjecture :
    ProblemOne ↔ Nat.BrownFreedmanConjecture := by
  rw [problemOne_iff, Nat.brownFreedmanConjecture_iff]
  constructor
  · intro h K _ a ha hpos hgap
    exact h a ha hpos ⟨K, hgap⟩
  · intro h a ha hpos ⟨K, hgap⟩
    exact h (max K 1) (le_max_right K 1) a ha hpos fun n ↦ le_trans (hgap n) (le_max_left K 1)

/-- `ProblemOne` is equivalent to the canonical `Nat.AdditiveSquareConjecture` predicate
(`BJP_Nov-AVT.tex:104-105`). -/
theorem problemOne_iff_additiveSquareConjecture :
    ProblemOne ↔ Nat.AdditiveSquareConjecture :=
  problemOne_iff_brownFreedmanConjecture.trans
    Nat.additiveSquareConjecture_iff_brownFreedmanConjecture.symm

/-- Fixed-palette form of Problem 2: every `r`-coloring of the positive integers `{n : ℕ | 1 ≤ n}`
admits a color class containing a double `3`-term arithmetic progression. -/
def ProblemTwoAt (r : ℕ) : Prop :=
  ∀ c : ℕ → Fin r, ∃ i : Fin r, SetHasDoubleThreeAP {n : ℕ | 1 ≤ n ∧ c n = i}

/-- Definitional equality for `ProblemTwoAt`. -/
theorem problemTwoAt_def (r : ℕ) :
    ProblemTwoAt r =
      (∀ c : ℕ → Fin r, ∃ i : Fin r, SetHasDoubleThreeAP {n : ℕ | 1 ≤ n ∧ c n = i}) := by
  rfl

@[simp, grind =] theorem problemTwoAt_iff {r : ℕ} :
    ProblemTwoAt r ↔
      ∀ c : ℕ → Fin r, ∃ i : Fin r, SetHasDoubleThreeAP {n : ℕ | 1 ≤ n ∧ c n = i} := by
  rfl

/-- **Problem 2** (`BJP_Nov-AVT.tex:112-114`): if the set of positive integers is finitely colored
with `r ≥ 1` colors, must some color class contain a double `3`-term arithmetic progression? -/
def ProblemTwo : Prop :=
  ∀ r : ℕ, 1 ≤ r → ProblemTwoAt r

/-- Definitional equality for `ProblemTwo`. -/
theorem problemTwo_def : ProblemTwo = (∀ r : ℕ, 1 ≤ r → ProblemTwoAt r) := by rfl

@[simp, grind =] theorem problemTwo_iff : ProblemTwo ↔ ∀ r : ℕ, 1 ≤ r → ProblemTwoAt r := by rfl

/-! ### 4. Double van der Waerden Numbers (`w*(r, k)`, `w*(k; a₁, ..., aᵣ)`, `w*(3, 3; d)`) -/

/-- Color class `A_i = {x ∈ [1, N] | c x = i}` of an `r`-coloring `c : ℕ → Fin r` on `[1, N]`. -/
def colorClassIcc {r : ℕ} (N : ℕ) (c : ℕ → Fin r) (i : Fin r) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x ↦ c x = i)

/-- Definitional equality for `colorClassIcc`. -/
theorem colorClassIcc_def {r : ℕ} (N : ℕ) (c : ℕ → Fin r) (i : Fin r) :
    colorClassIcc N c i = (Finset.Icc 1 N).filter (fun x ↦ c x = i) := by rfl

@[simp, grind =] theorem mem_colorClassIcc {r N : ℕ} {c : ℕ → Fin r} {i : Fin r} {x : ℕ} :
    x ∈ colorClassIcc N c i ↔ (1 ≤ x ∧ x ≤ N) ∧ c x = i :=
  Finset.mem_filter.trans (and_congr_left' Finset.mem_Icc)

/-- An `r`-coloring `c : ℕ → Fin r` of `[1, N]` has a **monochromatic double `k`-term arithmetic
progression** if some color class `colorClassIcc N c i` contains a double `k`-AP. -/
def HasMonoDoubleArithProg (r k N : ℕ) (c : ℕ → Fin r) : Prop :=
  ∃ i : Fin r, FinsetHasDoubleArithProg k (colorClassIcc N c i)

/-- Definitional equality for `HasMonoDoubleArithProg`. -/
theorem hasMonoDoubleArithProg_def (r k N : ℕ) (c : ℕ → Fin r) :
    HasMonoDoubleArithProg r k N c =
      (∃ i : Fin r, FinsetHasDoubleArithProg k (colorClassIcc N c i)) := by rfl

@[simp, grind =] theorem hasMonoDoubleArithProg_iff {r k N : ℕ} {c : ℕ → Fin r} :
    HasMonoDoubleArithProg r k N c ↔
      ∃ i : Fin r, FinsetHasDoubleArithProg k (colorClassIcc N c i) := by rfl

/-- If `c₁` and `c₂` agree on `[1, N]`, they have identical color classes and monochromatic double
`k`-AP status. -/
theorem hasMonoDoubleArithProg_congr {r k N : ℕ} {c₁ c₂ : ℕ → Fin r}
    (h : ∀ x : ℕ, 1 ≤ x → x ≤ N → c₁ x = c₂ x) :
    HasMonoDoubleArithProg r k N c₁ ↔ HasMonoDoubleArithProg r k N c₂ := by
  have hcls : ∀ i : Fin r, colorClassIcc N c₁ i = colorClassIcc N c₂ i := by
    intro i
    ext x
    simp only [mem_colorClassIcc]
    exact and_congr_right fun hx ↦ by rw [h x hx.1 hx.2]
  simp only [hasMonoDoubleArithProg_iff, hcls]

/-- Upward persistence of `HasMonoDoubleArithProg` in the interval length `M ≤ N`. -/
theorem HasMonoDoubleArithProg.mono_length {r k M N : ℕ} {c : ℕ → Fin r} (hMN : M ≤ N)
    (h : HasMonoDoubleArithProg r k M c) : HasMonoDoubleArithProg r k N c := by
  rcases h with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [← setHasDoubleArithProg_coe_finset_iff] at hi ⊢
  refine SetHasDoubleArithProg.of_isIntervalOf ?_ hi
  rw [Set.isIntervalOf_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy z hz hxz hzy ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_colorClassIcc] at hx ⊢
    exact ⟨⟨hx.1.1, le_trans hx.1.2 hMN⟩, hx.2⟩
  · simp only [Finset.mem_coe, mem_colorClassIcc] at hx hy hz ⊢
    exact ⟨⟨hz.1.1, le_trans hzy.le hy.1.2⟩, hz.2⟩

/-- An interval length `N ≥ 1` is **double-AP Ramsey** for `(r, k)` if every `r`-coloring of
`[1, N]` admits a monochromatic double `k`-term arithmetic progression. -/
def IsDoubleAPRamsey (r k N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ c : ℕ → Fin r, HasMonoDoubleArithProg r k N c

/-- Definitional equality for `IsDoubleAPRamsey`. -/
theorem isDoubleAPRamsey_def (r k N : ℕ) :
    IsDoubleAPRamsey r k N = (1 ≤ N ∧ ∀ c : ℕ → Fin r, HasMonoDoubleArithProg r k N c) := by
  rfl

@[simp, grind =] theorem isDoubleAPRamsey_iff {r k N : ℕ} :
    IsDoubleAPRamsey r k N ↔ 1 ≤ N ∧ ∀ c : ℕ → Fin r, HasMonoDoubleArithProg r k N c := by
  rfl

/-- Upward persistence of `IsDoubleAPRamsey` in `N`. -/
theorem IsDoubleAPRamsey.mono {r k M N : ℕ} (hMN : M ≤ N) (hM : IsDoubleAPRamsey r k M) :
    IsDoubleAPRamsey r k N :=
  ⟨le_trans hM.1 hMN, fun c ↦ (hM.2 c).mono_length hMN⟩

/-- Predicate asserting that the double van der Waerden number `w*(r, k)` exists
(`BJP_Nov-AVT.tex:135`). -/
def DoubleVanDerWaerdenExists (r k : ℕ) : Prop :=
  ∃ N : ℕ, IsDoubleAPRamsey r k N

/-- Definitional equality for `DoubleVanDerWaerdenExists`. -/
theorem doubleVanDerWaerdenExists_def (r k : ℕ) :
    DoubleVanDerWaerdenExists r k = (∃ N : ℕ, IsDoubleAPRamsey r k N) := by rfl

@[simp, grind =] theorem doubleVanDerWaerdenExists_iff {r k : ℕ} :
    DoubleVanDerWaerdenExists r k ↔ ∃ N : ℕ, IsDoubleAPRamsey r k N := by rfl

/-- Extended-natural-number double van der Waerden number `w*(r, k) : ℕ∞`, equal to the least
`N ≥ 1` with `IsDoubleAPRamsey r k N` when `w*(r, k)` exists and `⊤` (`∞`) when it does not. -/
noncomputable def doubleVanDerWaerdenENat (r k : ℕ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ N : ℕ, IsDoubleAPRamsey r k N ∧ n = (N : ℕ∞)}

/-- Definitional equality for `doubleVanDerWaerdenENat`. -/
theorem doubleVanDerWaerdenENat_def (r k : ℕ) :
    doubleVanDerWaerdenENat r k =
      sInf {n : ℕ∞ | ∃ N : ℕ, IsDoubleAPRamsey r k N ∧ n = (N : ℕ∞)} := by rfl

/-- Natural-number double van der Waerden number `w*(r, k) : ℕ` (`Definition 1`,
`BJP_Nov-AVT.tex:134-135`), guarded in theorems by `DoubleVanDerWaerdenExists r k` when existence is
not unconditional. -/
noncomputable def doubleVanDerWaerden (r k : ℕ) : ℕ :=
  sInf {N : ℕ | IsDoubleAPRamsey r k N}

/-- Definitional equality for `doubleVanDerWaerden`. -/
theorem doubleVanDerWaerden_def (r k : ℕ) :
    doubleVanDerWaerden r k = sInf {N : ℕ | IsDoubleAPRamsey r k N} := by rfl

/-- `doubleVanDerWaerdenENat r k < ⊤` if and only if `w*(r, k)` exists. -/
theorem doubleVanDerWaerdenENat_lt_top_iff {r k : ℕ} :
    doubleVanDerWaerdenENat r k < ⊤ ↔ DoubleVanDerWaerdenExists r k := by
  rw [doubleVanDerWaerdenENat_def, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨N, hN, rfl⟩, _⟩
    exact ⟨N, hN⟩
  · rintro ⟨N, hN⟩
    exact ⟨(N : ℕ∞), ⟨N, hN, rfl⟩, ENat.natCast_lt_top N⟩

/-- Unconditional lower-bound criterion in `ℕ∞`: if `[1, M]` has an `r`-coloring avoiding
monochromatic double `k`-APs for some `M ≥ 1` (so no `N ≤ M` is Ramsey), then
`M + 1 ≤ doubleVanDerWaerdenENat r k`. -/
theorem add_one_le_doubleVanDerWaerdenENat_of_not_ramsey {r k M : ℕ}
    (hnot : ¬ IsDoubleAPRamsey r k M) :
    ((M + 1 : ℕ) : ℕ∞) ≤ doubleVanDerWaerdenENat r k := by
  rw [doubleVanDerWaerdenENat_def]
  refine le_sInf ?_
  rintro _ ⟨N, hN, rfl⟩
  have hgt : M < N := by
    by_contra hle
    exact hnot (hN.mono (Nat.le_of_not_lt hle))
  exact Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)

/-- When `w*(r, k)` exists, `doubleVanDerWaerden r k` is itself double-AP Ramsey. -/
theorem isDoubleAPRamsey_doubleVanDerWaerden {r k : ℕ} (hex : DoubleVanDerWaerdenExists r k) :
    IsDoubleAPRamsey r k (doubleVanDerWaerden r k) := by
  rcases hex with ⟨N, hN⟩
  exact Nat.sInf_mem (s := {N : ℕ | IsDoubleAPRamsey r k N}) ⟨N, hN⟩

/-- When `w*(r, k)` exists, `doubleVanDerWaerdenENat r k = (doubleVanDerWaerden r k : ℕ∞)`. -/
theorem doubleVanDerWaerdenENat_eq_coe {r k : ℕ} (hex : DoubleVanDerWaerdenExists r k) :
    doubleVanDerWaerdenENat r k = (doubleVanDerWaerden r k : ℕ∞) := by
  apply le_antisymm
  · rw [doubleVanDerWaerdenENat_def]
    exact sInf_le ⟨doubleVanDerWaerden r k, isDoubleAPRamsey_doubleVanDerWaerden hex, rfl⟩
  · rw [doubleVanDerWaerdenENat_def]
    refine le_sInf ?_
    rintro _ ⟨N, hN, rfl⟩
    exact Nat.cast_le.mpr (Nat.sInf_le hN)

/-- Exact characterization of `doubleVanDerWaerden r k = N` (`N ≥ 1`): `N` is double-AP Ramsey and
for `1 ≤ M < N` (equivalently `N - 1` when `2 ≤ N`) it is not. -/
theorem doubleVanDerWaerden_eq_iff {r k N : ℕ} (hN : IsDoubleAPRamsey r k N)
    (hprev : ∀ M : ℕ, M < N → ¬ IsDoubleAPRamsey r k M) :
    DoubleVanDerWaerdenExists r k ∧ doubleVanDerWaerden r k = N := by
  have hex : DoubleVanDerWaerdenExists r k := ⟨N, hN⟩
  refine ⟨hex, le_antisymm (Nat.sInf_le hN) ?_⟩
  by_contra hlt
  exact hprev (doubleVanDerWaerden r k) (Nat.lt_of_not_le hlt)
    (isDoubleAPRamsey_doubleVanDerWaerden hex)

/-- An `r`-coloring `c : ℕ → Fin r` of `[1, N]` satisfies the per-color gap bounds `a : Fin r → ℕ`
(`Definition 1`, `BJP_Nov-AVT.tex:137-138`) if every color class `colorClassIcc N c i` has
consecutive gaps bounded by `a i`. -/
def IsGapBoundedColoring (r N : ℕ) (a : Fin r → ℕ) (c : ℕ → Fin r) : Prop :=
  ∀ i : Fin r, (colorClassIcc N c i).HasBoundedGaps (a i)

/-- Definitional equality for `IsGapBoundedColoring`. -/
theorem isGapBoundedColoring_def (r N : ℕ) (a : Fin r → ℕ) (c : ℕ → Fin r) :
    IsGapBoundedColoring r N a c =
      (∀ i : Fin r, (colorClassIcc N c i).HasBoundedGaps (a i)) := by rfl

@[simp, grind =] theorem isGapBoundedColoring_iff {r N : ℕ} {a : Fin r → ℕ} {c : ℕ → Fin r} :
    IsGapBoundedColoring r N a c ↔
      ∀ i : Fin r, (colorClassIcc N c i).HasBoundedGaps (a i) := by rfl

/-- Restricting a gap-bounded coloring of `[1, N]` to `[1, M]` (`M ≤ N`) preserves
`IsGapBoundedColoring`, since `colorClassIcc M c i` is a relative prefix of
`colorClassIcc N c i`. -/
theorem IsGapBoundedColoring.mono_prefix {r M N : ℕ} {a : Fin r → ℕ} {c : ℕ → Fin r}
    (hMN : M ≤ N) (h : IsGapBoundedColoring r N a c) :
    IsGapBoundedColoring r M a c := by
  intro i
  rw [Finset.hasBoundedGaps_iff]
  intro x hx y hy hxy hcons
  simp only [mem_colorClassIcc] at hx hy
  have hxN : x ∈ colorClassIcc N c i :=
    mem_colorClassIcc.mpr ⟨⟨hx.1.1, le_trans hx.1.2 hMN⟩, hx.2⟩
  have hyN : y ∈ colorClassIcc N c i :=
    mem_colorClassIcc.mpr ⟨⟨hy.1.1, le_trans hy.1.2 hMN⟩, hy.2⟩
  refine Finset.hasBoundedGaps_iff.mp (h i) x hxN y hyN hxy fun z hzN ⟨hxz, hzy⟩ ↦ ?_
  simp only [mem_colorClassIcc] at hzN
  exact hcons z (mem_colorClassIcc.mpr ⟨⟨hzN.1.1, le_trans hzy.le hy.1.2⟩, hzN.2⟩) ⟨hxz, hzy⟩

/-- `N ≥ 1` is **gap-bounded double-AP Ramsey** for `(r, k, a)` if every `r`-coloring of `[1, N]`
with color-`i` consecutive gaps `≤ a i` has a monochromatic double `k`-term AP. -/
def IsGapDoubleAPRamsey (r k N : ℕ) (a : Fin r → ℕ) : Prop :=
  1 ≤ N ∧ ∀ c : ℕ → Fin r, IsGapBoundedColoring r N a c → HasMonoDoubleArithProg r k N c

/-- Definitional equality for `IsGapDoubleAPRamsey`. -/
theorem isGapDoubleAPRamsey_def (r k N : ℕ) (a : Fin r → ℕ) :
    IsGapDoubleAPRamsey r k N a =
      (1 ≤ N ∧ ∀ c : ℕ → Fin r, IsGapBoundedColoring r N a c →
        HasMonoDoubleArithProg r k N c) := by rfl

@[simp, grind =] theorem isGapDoubleAPRamsey_iff {r k N : ℕ} {a : Fin r → ℕ} :
    IsGapDoubleAPRamsey r k N a ↔
      1 ≤ N ∧ ∀ c : ℕ → Fin r, IsGapBoundedColoring r N a c →
        HasMonoDoubleArithProg r k N c := by rfl

/-- Upward persistence of `IsGapDoubleAPRamsey` in `N`: if `M ≤ N` and every gap-bounded coloring
of `[1, M]` has a monochromatic double `k`-AP, then so does every gap-bounded coloring of `[1, N]`
by restricting to `[1, M]`. -/
theorem IsGapDoubleAPRamsey.mono {r k M N : ℕ} {a : Fin r → ℕ} (hMN : M ≤ N)
    (hM : IsGapDoubleAPRamsey r k M a) : IsGapDoubleAPRamsey r k N a :=
  ⟨le_trans hM.1 hMN, fun c hc ↦ (hM.2 c (hc.mono_prefix hMN)).mono_length hMN⟩

/-- Existence predicate for `w*(k; a₁, ..., aᵣ)` (`Definition 1`, `BJP_Nov-AVT.tex:137-138`). -/
def GapDoubleVanDerWaerdenExists (r k : ℕ) (a : Fin r → ℕ) : Prop :=
  ∃ N : ℕ, IsGapDoubleAPRamsey r k N a

/-- Definitional equality for `GapDoubleVanDerWaerdenExists`. -/
theorem gapDoubleVanDerWaerdenExists_def (r k : ℕ) (a : Fin r → ℕ) :
    GapDoubleVanDerWaerdenExists r k a = (∃ N : ℕ, IsGapDoubleAPRamsey r k N a) := by rfl

@[simp, grind =] theorem gapDoubleVanDerWaerdenExists_iff {r k : ℕ} {a : Fin r → ℕ} :
    GapDoubleVanDerWaerdenExists r k a ↔ ∃ N : ℕ, IsGapDoubleAPRamsey r k N a := by rfl

/-- Extended-natural-number gap-bounded double van der Waerden number
`w*(k; a₁, ..., aᵣ) : ℕ∞`. -/
noncomputable def gapDoubleVanDerWaerdenENat (r k : ℕ) (a : Fin r → ℕ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ N : ℕ, IsGapDoubleAPRamsey r k N a ∧ n = (N : ℕ∞)}

/-- Definitional equality for `gapDoubleVanDerWaerdenENat`. -/
theorem gapDoubleVanDerWaerdenENat_def (r k : ℕ) (a : Fin r → ℕ) :
    gapDoubleVanDerWaerdenENat r k a =
      sInf {n : ℕ∞ | ∃ N : ℕ, IsGapDoubleAPRamsey r k N a ∧ n = (N : ℕ∞)} := by rfl

/-- Natural-number gap-bounded double van der Waerden number `w*(k; a₁, ..., aᵣ) : ℕ`
(`Definition 1`, `BJP_Nov-AVT.tex:137-138`). -/
noncomputable def gapDoubleVanDerWaerden (r k : ℕ) (a : Fin r → ℕ) : ℕ :=
  sInf {N : ℕ | IsGapDoubleAPRamsey r k N a}

/-- Definitional equality for `gapDoubleVanDerWaerden`. -/
theorem gapDoubleVanDerWaerden_def (r k : ℕ) (a : Fin r → ℕ) :
    gapDoubleVanDerWaerden r k a = sInf {N : ℕ | IsGapDoubleAPRamsey r k N a} := by rfl

/-- Attainment of `gapDoubleVanDerWaerden` when `GapDoubleVanDerWaerdenExists r k a` holds. -/
theorem isGapDoubleAPRamsey_gapDoubleVanDerWaerden {r k : ℕ} {a : Fin r → ℕ}
    (hex : GapDoubleVanDerWaerdenExists r k a) :
    IsGapDoubleAPRamsey r k (gapDoubleVanDerWaerden r k a) a := by
  rcases hex with ⟨N, hN⟩
  exact Nat.sInf_mem (s := {N : ℕ | IsGapDoubleAPRamsey r k N a}) ⟨N, hN⟩

/-- Exact evaluation criterion for `gapDoubleVanDerWaerden r k a = N`. -/
theorem gapDoubleVanDerWaerden_eq_iff {r k N : ℕ} {a : Fin r → ℕ}
    (hN : IsGapDoubleAPRamsey r k N a)
    (hprev : ∀ M : ℕ, M < N → ¬ IsGapDoubleAPRamsey r k M a) :
    GapDoubleVanDerWaerdenExists r k a ∧ gapDoubleVanDerWaerden r k a = N := by
  have hex : GapDoubleVanDerWaerdenExists r k a := ⟨N, hN⟩
  refine ⟨hex, le_antisymm (Nat.sInf_le hN) ?_⟩
  by_contra hlt
  exact hprev (gapDoubleVanDerWaerden r k a) (Nat.lt_of_not_le hlt)
    (isGapDoubleAPRamsey_gapDoubleVanDerWaerden hex)

/-- Uniform `3`-color gap-bounded double van der Waerden number `w*(3, 3; d) : ℕ∞`
(`BJP_Nov-AVT.tex:188`). -/
noncomputable def uniformGapDoubleVanDerWaerdenENat (d : ℕ) : ℕ∞ :=
  gapDoubleVanDerWaerdenENat 3 3 (fun _ : Fin 3 ↦ d)

/-- Definitional equality for `uniformGapDoubleVanDerWaerdenENat`. -/
theorem uniformGapDoubleVanDerWaerdenENat_def (d : ℕ) :
    uniformGapDoubleVanDerWaerdenENat d = gapDoubleVanDerWaerdenENat 3 3 (fun _ : Fin 3 ↦ d) := by
  rfl

/-- Uniform `3`-color gap-bounded double van der Waerden number `w*(3, 3; d) : ℕ`
(`BJP_Nov-AVT.tex:188`). -/
noncomputable def uniformGapDoubleVanDerWaerden (d : ℕ) : ℕ :=
  gapDoubleVanDerWaerden 3 3 (fun _ : Fin 3 ↦ d)

/-- Definitional equality for `uniformGapDoubleVanDerWaerden`. -/
theorem uniformGapDoubleVanDerWaerden_def (d : ℕ) :
    uniformGapDoubleVanDerWaerden d = gapDoubleVanDerWaerden 3 3 (fun _ : Fin 3 ↦ d) := by rfl

/-- **Conjecture 2** (`BJP_Nov-AVT.tex:350-352`): the number `w*(3, 3)` exists and the number
`w*(2, 4)` does not exist. -/
def ConjectureTwo : Prop :=
  DoubleVanDerWaerdenExists 3 3 ∧ ¬ DoubleVanDerWaerdenExists 2 4

/-- Definitional equality for `ConjectureTwo`. -/
theorem conjectureTwo_def :
    ConjectureTwo = (DoubleVanDerWaerdenExists 3 3 ∧ ¬ DoubleVanDerWaerdenExists 2 4) := by rfl

@[simp, grind =] theorem conjectureTwo_iff :
    ConjectureTwo ↔ DoubleVanDerWaerdenExists 3 3 ∧ ¬ DoubleVanDerWaerdenExists 2 4 := by rfl

/-! ### 5. Combinatorial Compactness Principles (`Finset.rado_selection`) -/

/-- Prefix truncation lemma for `Nat.nth`: if `I ⊆ X` contains every `x ∈ X` with `x ≤ B`, and
`B = Nat.nth (· ∈ X) M` is a valid element of `X`, then for all `q ≤ M`, `q` is a valid index in `I`
and `Nat.nth (· ∈ I) q = Nat.nth (· ∈ X) q`. -/
theorem nth_eq_of_prefix_subset {I X : Set ℕ} {M : ℕ}
    (hIX : I ⊆ X) (hM : ∀ hfX : X.Finite, M < hfX.toFinset.card)
    (hprefix : ∀ x ∈ X, x ≤ Nat.nth (· ∈ X) M → x ∈ I) :
    ∀ q ≤ M, (∀ hfI : I.Finite, q < hfI.toFinset.card) ∧
      Nat.nth (· ∈ I) q = Nat.nth (· ∈ X) q := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hqM
    have hq_cardX : ∀ hfX : X.Finite, q < hfX.toFinset.card :=
      fun hfX ↦ lt_of_le_of_lt hqM (hM hfX)
    have hq_X : Nat.nth (· ∈ X) q ∈ X := Nat.nth_mem (p := (· ∈ X)) q hq_cardX
    have hq_leB : Nat.nth (· ∈ X) q ≤ Nat.nth (· ∈ X) M :=
      Nat.nth_le_nth' (p := (· ∈ X)) hqM hM
    have hq_I : Nat.nth (· ∈ X) q ∈ I := hprefix _ hq_X hq_leB
    obtain ⟨r, hr_cardI, hr_eq⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ I)) hq_I
    have hq_le_r : q ≤ r := by
      by_contra hlt
      have hgt : r < q := Nat.lt_of_not_le hlt
      have hr_eqX : Nat.nth (· ∈ I) r = Nat.nth (· ∈ X) r := (ih r hgt (by omega)).2
      have hltX : Nat.nth (· ∈ X) r < Nat.nth (· ∈ X) q :=
        Nat.nth_lt_nth' (p := (· ∈ X)) hgt hq_cardX
      exact (ne_of_lt hltX) (hr_eqX.symm.trans hr_eq)
    have hq_cardI : ∀ hfI : I.Finite, q < hfI.toFinset.card :=
      fun hfI ↦ lt_of_le_of_lt hq_le_r (hr_cardI hfI)
    have hleastX := Nat.isLeast_nth (p := (· ∈ X)) hq_cardX
    have hleastI := Nat.isLeast_nth (p := (· ∈ I)) hq_cardI
    refine ⟨hq_cardI, le_antisymm ?_ ?_⟩
    · refine hleastI.2 ⟨hq_I, fun k hk ↦ ?_⟩
      rw [(ih k hk (by omega)).2]
      exact hleastX.1.2 k hk
    · refine hleastX.2 ⟨hIX hleastI.1.1, fun k hk ↦ ?_⟩
      rw [← (ih k hk (by omega)).2]
      exact hleastI.1.2 k hk

/-- Truncating `SetHasDoubleArithProg k X` to the bounded prefix `X ∩ {x | x ≤ B}` for
sufficiently large `B`. -/
theorem exists_bounded_prefix_setHasDoubleArithProg {k : ℕ} {X : Set ℕ}
    (h : SetHasDoubleArithProg k X) :
    ∃ B : ℕ, 1 ≤ B ∧ SetHasDoubleArithProg k (X ∩ {x : ℕ | x ≤ B}) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases h with ⟨p₀, d, a₀, Δ, hd, hΔ, _⟩
    exact ⟨1, le_rfl, p₀, d, a₀, Δ, hd, hΔ, fun _ hu ↦ absurd hu (Nat.not_lt_zero _)⟩
  · rcases h with ⟨p₀, d, a₀, Δ, hd, hΔ, hap⟩
    let M := p₀ + (k - 1) * d
    have hM : ∀ hfX : X.Finite, M < hfX.toFinset.card := (hap (k - 1) (by omega)).1
    let B := max (Nat.nth (· ∈ X) M) 1
    have hprefix := nth_eq_of_prefix_subset (I := X ∩ {x : ℕ | x ≤ B})
      Set.inter_subset_left hM fun x hx hxle ↦ ⟨hx, le_trans hxle (le_max_left _ _)⟩
    refine ⟨B, le_max_right _ _, p₀, d, a₀, Δ, hd, hΔ, fun u hu ↦ ?_⟩
    have hle : p₀ + u * d ≤ M :=
      Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) p₀
    obtain ⟨hcardI, heqI⟩ := hprefix (p₀ + u * d) hle
    exact ⟨hcardI, heqI.trans (hap u hu).2⟩

/-- **Compactness Principle for double `k`-APs**: if `r ≥ 1` and `w*(r, k)` does not exist (every
finite interval `[1, N]` has an `r`-coloring avoiding monochromatic double `k`-APs), then there
exists a global `r`-coloring `χ : ℕ → Fin r` of the positive integers whose color classes all
avoid double `k`-term arithmetic progressions. -/
theorem exists_infinite_coloring_avoiding_doubleAP {r k : ℕ} (hr : 1 ≤ r)
    (hno : ¬ DoubleVanDerWaerdenExists r k) :
    ∃ χ : ℕ → Fin r, ∀ i : Fin r, ¬ SetHasDoubleArithProg k {n : ℕ | 1 ≤ n ∧ χ n = i} := by
  have hbad : ∀ N : ℕ, ∃ c : ℕ → Fin r, ¬ HasMonoDoubleArithProg r k (N + 1) c := by
    intro N
    by_contra hall
    push Not at hall
    exact hno ⟨N + 1, Nat.succ_pos N, hall⟩
  choose f hf using hbad
  let M_of : Finset ℕ → ℕ := fun s ↦ s.sup id + 1
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (α := ℕ) (β := fun _ ↦ Fin r) (fun s x ↦ f (M_of s) x)
  refine ⟨χ, fun i hprog ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hf 0 ⟨⟨0, hr⟩, 0, 1, 0, 1, Nat.zero_lt_one, Nat.zero_lt_one,
      fun _ hu ↦ absurd hu (Nat.not_lt_zero _)⟩
  · obtain ⟨B, hB1, hprogB⟩ := exists_bounded_prefix_setHasDoubleArithProg hprog
    let s : Finset ℕ := Finset.Icc 1 B
    obtain ⟨t, hst, hagree⟩ := hχ s
    let N := M_of t + 1
    have hBN : B ≤ N := by
      have hBt : B ∈ t := hst (Finset.mem_Icc.mpr ⟨hB1, le_rfl⟩)
      have hle_sup : B ≤ t.sup id := Finset.le_sup (f := id) hBt
      dsimp [N, M_of]
      omega
    have hcls : ({n : ℕ | 1 ≤ n ∧ χ n = i} ∩ {x : ℕ | x ≤ B}) = (colorClassIcc B χ i : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, mem_colorClassIcc]
      tauto
    rw [hcls, setHasDoubleArithProg_coe_finset_iff] at hprogB
    have hmonoB : HasMonoDoubleArithProg r k B χ := ⟨i, hprogB⟩
    have hagreeB : ∀ x : ℕ, 1 ≤ x → x ≤ B → χ x = f (M_of t) x := fun x hx1 hxB ↦
      hagree x (Finset.mem_Icc.mpr ⟨hx1, hxB⟩)
    have hmonoB_f : HasMonoDoubleArithProg r k B (f (M_of t)) :=
      (hasMonoDoubleArithProg_congr hagreeB).mp hmonoB
    exact hf (M_of t) (hmonoB_f.mono_length hBN)

/-- Contrapositive of `exists_infinite_coloring_avoiding_doubleAP` (`BJP_Nov-AVT.tex:125-126`):
if `ProblemTwoAt r` holds (`r ≥ 1`), then `w*(r, 3)` exists (`DoubleVanDerWaerdenExists r 3`), so
there is an `M ≥ 1` such that every `r`-coloring of `[1, M]` (and hence of any translate
`[c + 1, c + M]`) yields a monochromatic double `3`-term arithmetic progression. -/
theorem exists_ramsey_threshold_of_problemTwo_at {r : ℕ} (hr : 1 ≤ r) (h : ProblemTwoAt r) :
    DoubleVanDerWaerdenExists r 3 := by
  by_contra hno
  obtain ⟨χ, hχ⟩ := exists_infinite_coloring_avoiding_doubleAP (k := 3) hr hno
  obtain ⟨i, hi⟩ := h χ
  exact hχ i hi

end Papers.arxiv_1304_1829

