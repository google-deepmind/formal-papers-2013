module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1303_1039.TriangularFanTemplate

import Mathlib.Tactic.IntervalCases

/-!
# Interval Edge-Colorings of Triangular Fans $TF_n$ (Theorem 4 and Corollary)

Formalizes the main result of Section 3 of Petros A. Petrosyan's *On interval edge-colorings of
outerplanar graphs* (`arXiv:1303.1039`, 2013-03-05): explicit $\Delta(TF_n)$-interval edge
colorings for every triangular fan $TF_n$ (`3 ≤ n`), extending Figures 2 and 3 (`TF_3`–`TF_8`)
inductively to all odd and even `n`, together with the exact evaluation `w(TF_n) = Δ(TF_n)` and
the negative resolution of Axenovich's question (`TF_n` for `n ≥ 5` are outerplanar
triangulations having separating triangles that remain interval colorable).

## Main declarations

- `theorem_4`: every triangular fan `triangularFan n` (`3 ≤ n`) admits an
  interval `(triangularFan n).maxDegree`-coloring.
- `corollary_triangularFan`: for every `3 ≤ n`, `triangularFan n` is
  interval colorable with `(triangularFan n).minIntervalColors = (triangularFan n).maxDegree`.
- `axenovich_question_counterexample`: for every `5 ≤ n`, `triangularFan n` is an outerplanar
  triangulation on at least `4` vertices with `HasSeparatingTriangle` and `IsIntervalColorable`.

## Source correspondence

- `article.tex` (Section 3, Figures 2–3 `pic2.eps`/`pic3.eps`,
  Theorem 4 `\label{mytheorem4}`, Corollary `\label{mycorollary}`, and Axenovich's Question):
  `theorem_4`, `corollary_triangularFan`, `axenovich_question_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Inductive Coloring Tables for Odd `n ≥ 7` and Even `n ≥ 4` -/

section InductiveFanTables

private def spokeOdd : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | 2 => 2
  | 3 => 3
  | 4 => 5
  | 5 => 4
  | k => if k % 2 = 0 then k + 2 else k

private def spineOdd : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | j => if j % 2 = 1 then j + 2 else j

private def capLOdd : ℕ → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 5
  | 4 => 6
  | j => if j % 2 = 1 then j + 1 else j - 2

private def capROdd : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 5
  | j => if j % 2 = 1 then j else j - 1

private def spokeEven : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 1
  | 5 => 7
  | 6 => 6
  | k => if k % 2 = 1 then k + 2 else k

private def spineEven : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 1
  | 3 => 2
  | 4 => 4
  | 5 => 5
  | j => if j % 2 = 0 then j + 2 else j

private def capLEven : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 2
  | 3 => 4
  | 4 => 5
  | 5 => 3
  | j => if j % 2 = 0 then j + 1 else j - 2

private def capREven : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 6
  | 5 => 4
  | j => if j % 2 = 0 then j else j - 1

private lemma spokeOdd_of_ge {k : ℕ} (hk : 6 ≤ k) :
    spokeOdd k = if k % 2 = 0 then k + 2 else k := by
  rcases k with _ | _ | _ | _ | _ | _ | m
  all_goals first | omega | rfl

private lemma spineOdd_of_ge {j : ℕ} (hj : 5 ≤ j) :
    spineOdd j = if j % 2 = 1 then j + 2 else j := by
  rcases j with _ | _ | _ | _ | _ | m
  all_goals first | omega | rfl

private lemma capLOdd_of_ge {j : ℕ} (hj : 5 ≤ j) :
    capLOdd j = if j % 2 = 1 then j + 1 else j - 2 := by
  rcases j with _ | _ | _ | _ | _ | m
  all_goals first | omega | rfl

private lemma capROdd_of_ge {j : ℕ} (hj : 5 ≤ j) :
    capROdd j = if j % 2 = 1 then j else j - 1 := by
  rcases j with _ | _ | _ | _ | _ | m
  all_goals first | omega | rfl

private lemma spokeEven_of_ge {k : ℕ} (hk : 7 ≤ k) :
    spokeEven k = if k % 2 = 1 then k + 2 else k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | m
  all_goals first | omega | rfl

private lemma spineEven_of_ge {j : ℕ} (hj : 6 ≤ j) :
    spineEven j = if j % 2 = 0 then j + 2 else j := by
  rcases j with _ | _ | _ | _ | _ | _ | m
  all_goals first | omega | rfl

private lemma capLEven_of_ge {j : ℕ} (hj : 6 ≤ j) :
    capLEven j = if j % 2 = 0 then j + 1 else j - 2 := by
  rcases j with _ | _ | _ | _ | _ | _ | m
  all_goals first | omega | rfl

private lemma capREven_of_ge {j : ℕ} (hj : 6 ≤ j) :
    capREven j = if j % 2 = 0 then j else j - 1 := by
  rcases j with _ | _ | _ | _ | _ | _ | m
  all_goals first | omega | rfl

private lemma spokeOdd_lt {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) {i : Fin (n - 1)} :
    1 ≤ spokeOdd i.1 ∧ spokeOdd i.1 ≤ n - 1 := by
  have hi := i.isLt
  rcases hodd with ⟨m, rfl⟩
  rcases lt_or_ge i.1 6 with h6 | h6
  · interval_cases i.1 <;> simp [spokeOdd] <;> omega
  · rw [spokeOdd_of_ge h6]; split_ifs <;> omega

private lemma spokeOdd_surj_and_inj {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) :
    Set.InjOn (fun i : Fin (n - 1) ↦ spokeOdd i.1) Set.univ ∧
      (fun i : Fin (n - 1) ↦ spokeOdd i.1) '' Set.univ = Set.Icc 1 (n - 1) := by
  have hsurj : ∀ k ∈ Set.Icc 1 (n - 1), ∃ i : Fin (n - 1), spokeOdd i.1 = k := by
    rintro k ⟨hk1, hkn⟩
    rcases lt_or_ge k 7 with hk7 | hk7
    · interval_cases k
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
      · exact ⟨⟨5, by omega⟩, rfl⟩
      · exact ⟨⟨4, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
    · rcases hodd with ⟨m, rfl⟩
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨⟨k - 2, by omega⟩, ?_⟩
        rw [Fin.val_mk, spokeOdd_of_ge (by omega)]; split_ifs <;> omega
      · refine ⟨⟨k, by omega⟩, ?_⟩
        rw [Fin.val_mk, spokeOdd_of_ge (by omega)]; split_ifs <;> omega
  have hinj : Set.InjOn (fun i : Fin (n - 1) ↦ spokeOdd i.1) Set.univ := by
    have himg : (Finset.univ.image (fun i : Fin (n - 1) ↦ spokeOdd i.1)) =
        Finset.Icc 1 (n - 1) := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ spokeOdd_lt hodd hn, hsurj z⟩
    have hcard : (Finset.univ.image (fun i : Fin (n - 1) ↦ spokeOdd i.1)).card =
        (Finset.univ : Finset (Fin (n - 1))).card := by
      rw [himg, Nat.card_Icc, Finset.card_fin]; omega
    intro a _ b _ hab
    exact Finset.card_image_iff.mp hcard
      (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  refine ⟨hinj, ?_⟩
  ext k; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ spokeOdd_lt hodd hn, hsurj k⟩

private lemma fan_odd_ge_seven_colorable {n : ℕ} (hodd : Odd n) (hn : 7 ≤ n) :
    ∃ c, (triangularFan n).IsIntervalEdgeColoring (n - 1) c := by
  have hsp := spokeOdd_surj_and_inj hodd hn
  refine ⟨_, isIntervalEdgeColoring_of_fanTables (n := n) (t := n - 1)
    (by omega) spokeOdd spineOdd capLOdd capROdd
    ⟨hsp.1, 1, n - 1, le_rfl, le_rfl, hsp.2⟩ ?_ ?_ ?_ ?_ (fun k hk ↦ ?_)⟩
  · intro j; have hj := j.isLt
    rcases Nat.lt_trichotomy j.1 5 with hj5 | hj5 | hj5
    · interval_cases j.1
      · exact ⟨3, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨3, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨3, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨4, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨5, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
    · rw [hj5]; exact ⟨5, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
    · rw [capLOdd_of_ge (by omega), capROdd_of_ge (by omega)]
      by_cases hpar : j.1 % 2 = 1
      · refine ⟨j.1, by omega, by omega, Or.inr ?_⟩; split_ifs; omega
      · refine ⟨j.1 - 2, by omega, by omega, Or.inl ?_⟩; split_ifs; omega
  · exact ⟨1, le_rfl, by omega, by decide⟩
  · obtain ⟨m, hm⟩ := hodd
    rcases (show n = 7 ∨ 9 ≤ n by omega) with rfl | hn9
    · exact ⟨3, by omega, by omega, by decide⟩
    · refine ⟨n - 4, by omega, by omega, ?_⟩
      rw [spokeOdd_of_ge (by omega), spineOdd_of_ge (by omega), capROdd_of_ge (by omega)]
      have hpar1 : (n - 2) % 2 = 1 := by omega
      have hpar0 : (n - 3) % 2 = 0 := by omega
      split_ifs <;> try omega
      apply finset_eq_of_elements
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · simp; omega
      · simp; omega
      · simp; omega
  · intro i hi0 hiL
    have hi := i.isLt
    rcases lt_or_ge i.1 6 with hi6 | hi6
    · interval_cases i.1
      · exact ⟨2, by omega, by omega, by decide⟩
      · exact ⟨1, le_rfl, by omega, by decide⟩
      · exact ⟨1, le_rfl, by omega, by decide⟩
      · exact ⟨2, by omega, by omega, by decide⟩
      · exact ⟨3, by omega, by omega, by decide⟩
    · obtain ⟨m, rfl⟩ := hodd
      refine ⟨i.1 - 2, by omega, by omega, ?_⟩
      rw [spokeOdd_of_ge (by omega), spineOdd_of_ge (by omega), spineOdd_of_ge (by omega),
        capROdd_of_ge (by omega), capLOdd_of_ge (by omega)]
      by_cases hp : i.1 % 2 = 0
      · have hp' : (i.1 - 1) % 2 = 1 := by omega
        split_ifs <;> try omega
        apply finset5_eq_of_elements
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
        · simp
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega
      · have hp' : (i.1 - 1) % 2 = 0 := by omega
        split_ifs <;> try omega
        apply finset5_eq_of_elements
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega
  · rcases (hsp.2 ▸ hk) with ⟨i, -, hi⟩
    exact Or.inl ⟨i, hi⟩

private lemma spokeEven_lt {n : ℕ} (heven : Even n) (hn : 4 ≤ n) {i : Fin (n - 1)} :
    1 ≤ spokeEven i.1 ∧ spokeEven i.1 ≤ max (n - 1) 5 := by
  have hi := i.isLt
  obtain ⟨m, rfl⟩ := heven
  rcases lt_or_ge i.1 7 with h7 | h7
  · interval_cases i.1 <;> simp [spokeEven] <;> omega
  · rw [spokeEven_of_ge h7]; split_ifs <;> omega

private lemma spokeEven_surj_ge_six {n : ℕ} (heven : Even n) (hn : 6 ≤ n) :
    ∀ k ∈ Set.Icc 1 (n - 1), ∃ i : Fin (n - 1), spokeEven i.1 = k := by
  rintro k ⟨hk1, hkn⟩
  obtain ⟨m, rfl⟩ := heven
  rcases lt_or_ge k 8 with hk8 | hk8
  · interval_cases k
    · exact ⟨⟨4, by omega⟩, rfl⟩
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · exact ⟨⟨2, by omega⟩, rfl⟩
    · exact ⟨⟨3, by omega⟩, rfl⟩
    · exact ⟨⟨6, by omega⟩, rfl⟩
    · exact ⟨⟨5, by omega⟩, rfl⟩
  · rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨⟨k, by omega⟩, ?_⟩
      rw [Fin.val_mk, spokeEven_of_ge (by omega)]; split_ifs <;> omega
    · refine ⟨⟨k - 2, by omega⟩, ?_⟩
      rw [Fin.val_mk, spokeEven_of_ge (by omega)]; split_ifs <;> omega

private lemma spokeEven_surj_and_inj {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    Set.InjOn (fun i : Fin (n - 1) ↦ spokeEven i.1) Set.univ ∧
      ∃ a b : ℕ, 1 ≤ a ∧ b ≤ max (n - 1) 5 ∧
        (fun i : Fin (n - 1) ↦ spokeEven i.1) '' Set.univ = Set.Icc a b := by
  rcases (show n = 4 ∨ 6 ≤ n by rcases heven with ⟨m, hm⟩; omega) with rfl | hn6
  · refine ⟨fun a _ b _ h ↦ by fin_cases a <;> fin_cases b <;> simp_all [spokeEven],
      2, 4, by omega, by omega, ?_⟩
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [spokeEven] at hi <;> omega, fun hz ↦ ?_⟩
    rcases (show z = 2 ∨ z = 3 ∨ z = 4 by omega) with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · have hsurj := spokeEven_surj_ge_six heven hn6
    have hinj : Set.InjOn (fun i : Fin (n - 1) ↦ spokeEven i.1) Set.univ := by
      have himg : (Finset.univ.image (fun i : Fin (n - 1) ↦ spokeEven i.1)) =
          Finset.Icc 1 (n - 1) := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ⟨(spokeEven_lt heven hn).1, by
          have := spokeEven_lt heven hn (i := i); omega⟩, hsurj z⟩
      have hcard : (Finset.univ.image (fun i : Fin (n - 1) ↦ spokeEven i.1)).card =
          (Finset.univ : Finset (Fin (n - 1))).card := by
        rw [himg, Nat.card_Icc, Finset.card_fin]; omega
      exact fun a _ b _ hab ↦ Finset.card_image_iff.mp hcard
        (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
    refine ⟨hinj, 1, n - 1, le_rfl, le_max_left _ _, ?_⟩
    ext k; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ⟨(spokeEven_lt heven hn).1, by
      have := spokeEven_lt heven hn (i := i); omega⟩, hsurj k⟩

private lemma fan_even_colorable {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    ∃ c, (triangularFan n).IsIntervalEdgeColoring (max (n - 1) 5) c := by
  have hsp := spokeEven_surj_and_inj heven hn
  refine ⟨_, isIntervalEdgeColoring_of_fanTables (n := n) (t := max (n - 1) 5)
    (by omega) spokeEven spineEven capLEven capREven hsp ?_ ?_ ?_ ?_ ?_⟩
  · intro j; have hj := j.isLt
    rcases heven with ⟨m, hm⟩
    rcases lt_or_ge j.1 6 with hj6 | hj6
    · interval_cases j.1
      · exact ⟨2, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨3, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨2, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨3, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨5, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨3, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · rw [capLEven_of_ge (by omega), capREven_of_ge (by omega)]
      by_cases hpar : j.1 % 2 = 0
      · refine ⟨j.1, by omega, by omega, Or.inr ?_⟩; split_ifs; omega
      · refine ⟨j.1 - 2, by omega, by omega, Or.inl ?_⟩; split_ifs; omega
  · exact ⟨1, le_rfl, by omega, by decide⟩
  · rcases (show n = 4 ∨ n = 6 ∨ n = 8 ∨ 10 ≤ n by rcases heven with ⟨m, hm⟩; omega) with
      rfl | rfl | rfl | hn10
    · exact ⟨3, by omega, by omega, by decide⟩
    · exact ⟨1, le_rfl, by omega, by decide⟩
    · exact ⟨4, by omega, by omega, by decide⟩
    · obtain ⟨m, rfl⟩ := heven
      refine ⟨m + m - 4, by omega, by omega, ?_⟩
      rw [spokeEven_of_ge (by omega), spineEven_of_ge (by omega), capREven_of_ge (by omega)]
      have hkp : (m + m - 3) % 2 = 1 := by omega
      have hkp8 : (m + m - 2) % 2 = 0 := by omega
      split_ifs <;> try omega
      apply finset_eq_of_elements
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · simp; omega
      · simp; omega
      · simp; omega
  · intro i hi0 hiL; have hi := i.isLt
    rcases lt_or_ge i.1 7 with hi7 | hi7
    · interval_cases i.1
      · exact ⟨1, le_rfl, by omega, by decide⟩
      · exact ⟨1, le_rfl, by omega, by decide⟩
      · exact ⟨1, le_rfl, by omega, by decide⟩
      · exact ⟨1, le_rfl, by omega, by decide⟩
      · exact ⟨3, by omega, by omega, by decide⟩
      · exact ⟨4, by omega, by omega, by decide⟩
    · obtain ⟨m, rfl⟩ := heven
      refine ⟨i.1 - 2, by omega, by omega, ?_⟩
      rw [spokeEven_of_ge (by omega), spineEven_of_ge (by omega), spineEven_of_ge (by omega),
        capREven_of_ge (by omega), capLEven_of_ge (by omega)]
      by_cases hp : i.1 % 2 = 1
      · have hp' : (i.1 - 1) % 2 = 0 := by omega
        split_ifs <;> try omega
        apply finset5_eq_of_elements
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
        · simp
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega
      · have hp' : (i.1 - 1) % 2 = 1 := by omega
        split_ifs <;> try omega
        apply finset5_eq_of_elements
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega
  · intro k hk; rw [Set.mem_Icc] at hk
    rcases (show n = 4 ∨ 6 ≤ n by rcases heven with ⟨m, hm⟩; omega) with rfl | hn6
    · rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨0, Or.inl rfl⟩
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inr ⟨1, Or.inl rfl⟩
    · left
      have hmax : max (n - 1) 5 = n - 1 := max_eq_left (by omega)
      rw [hmax] at hk
      exact spokeEven_surj_ge_six heven hn6 k hk

end InductiveFanTables

/-! ### 2. Main Results: Theorem 4, Corollary, and Axenovich's Question -/

section FanTheorems

/-- **Theorem 4**: for any `3 ≤ n`, the triangular fan `triangularFan n`
($TF_n$) has an interval `(triangularFan n).maxDegree`-edge-coloring. -/
theorem theorem_4 {n : ℕ} (hn : 3 ≤ n) :
    ∃ c, (triangularFan n).IsIntervalEdgeColoring (triangularFan n).maxDegree c := by
  rw [triangularFan_maxDegree hn]
  rcases Nat.even_or_odd n with heven | hodd
  · have hn4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
    split_ifs with h3
    · omega
    · exact fan_even_colorable heven hn4
  · rcases (show n = 3 ∨ n = 5 ∨ 7 ≤ n by obtain ⟨m, rfl⟩ := hodd; omega) with
      rfl | rfl | hn7
    · exact fan_three_colorable
    · exact fan_five_colorable
    · split_ifs with h3
      · omega
      · rw [max_eq_left (by omega)]
        exact fan_odd_ge_seven_colorable hodd hn7

/-- **Corollary**: for any `3 ≤ n`, the triangular fan `triangularFan n`
is interval colorable and `(triangularFan n).minIntervalColors = (triangularFan n).maxDegree`. -/
theorem corollary_triangularFan {n : ℕ} (hn : 3 ≤ n) :
    (triangularFan n).IsIntervalColorable ∧
      (triangularFan n).minIntervalColors = (triangularFan n).maxDegree := by
  have hpos : 0 < (triangularFan n).maxDegree := by
    rw [triangularFan_maxDegree hn]; split_ifs <;> omega
  obtain ⟨c, hc⟩ := theorem_4 hn
  refine ⟨⟨_, hpos, c, hc⟩, hc.minIntervalColors_eq_maxDegree hpos⟩

/-- Negative resolution of Axenovich's question (Section 3): for every `n ≥ 5`, `triangularFan n`
is an outerplanar triangulation on at least `4` vertices that has a separating triangle (`n - 4` in
total) and is nevertheless interval colorable. -/
theorem axenovich_question_counterexample {n : ℕ} (hn : 5 ≤ n) :
    (triangularFan n).IsOuterplanarTriangulation ∧
    4 ≤ Fintype.card (FanVert n) ∧
    (triangularFan n).HasSeparatingTriangle ∧
    {T : Finset (FanVert n) | (triangularFan n).IsSeparatingTriangle T}.ncard = n - 4 ∧
    (triangularFan n).IsIntervalColorable :=
  ⟨triangularFan_isOuterplanarTriangulation (by omega),
   by rw [card_fanVert (by omega)]; omega,
   triangularFan_hasSeparatingTriangle hn,
   triangularFan_card_separatingTriangles hn,
   (corollary_triangularFan (by omega)).1⟩

end FanTheorems

end Papers.arxiv_1303_1039
