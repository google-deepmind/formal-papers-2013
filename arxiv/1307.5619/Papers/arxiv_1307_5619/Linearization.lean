module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Abraham, Gal Amram, "On the Mailbox
   Problem", arXiv:1307.5619, https://arxiv.org/abs/1307.5619. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_5619.Specification

import Mathlib.Data.Finset.Card
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Interval.Finset.Nat

/-!
# Abstract Linearization of Tarskian Mailbox Executions

Formalizes the second part of Section 3 (and Section 4's abstract proof) of Uri Abraham and Gal
Amram, *On the Mailbox Problem* (`arXiv:1307.5619`, `main.tex:1103–1233`):

* Definition of `◁` (`tri`) and `<*` (`ltStar`) on any `TarskianExecution`.
* Lemma `L1` (`not_lt_of_tri`): `X ◁ Y → ¬ (Y < X)`.
* Lemma `L3` (`lt_of_tri_check_deliver_check`): `C ◁ D ◁ C' → C < C'`.
* Lemma `L4` (`not_tri_deliver_check_deliver`): `¬ (D ◁ C ∧ C ◁ D')` for a `deliver` `D`.
* Lemma `L5` (`acyclic_ltStar`, `no_cycle_ltStar`, `exists_linear_extension_ltStar`): `<*` is
  acyclic (has no cycles of length `k ≥ 1`) and extends to a strict total order `≺`.
* Main Theorem (`linear_extension_satisfies_core_spec`, `exists_matching_deliver_begin_lt`):
  every strict total order `≺` extending `<*` satisfies Figure `FL` items 1–3, and when events
  arise from intervals `[beginTime, endTime]`, every `i`-th `deliver` starts strictly before the
  `i`-th `remove` (yielding Figure `FL` item 4 for a FIFO queue).
-/

public section

namespace Papers.arxiv_1307_5619

open Relation

variable {E : Type*} (M : TarskianExecution E)

/-! ### The auxiliary relation `◁` and extended relation `<*` (`main.tex:1106–1113`) -/

/-- The auxiliary relation `◁` (`main.tex:1108–1113`) between `check` and `deliver` events:
* `C ◁ D` when `C` is a negative `check`, `D` is a `deliver`, and `rn(C) < dn(D)`;
* `D ◁ C` when `D` is a `deliver`, `C` is a positive `check`, and `dn(D) = rn(C) + 1`. -/
def tri (X Y : E) : Prop :=
  (M.kind X = .check ∧ M.checkVal X = false ∧ M.kind Y = .deliver ∧ M.rn X < M.dn Y) ∨
  (M.kind X = .deliver ∧ M.kind Y = .check ∧ M.checkVal Y = true ∧ M.dn X = M.rn Y + 1)

/-- Semantic characterization of `tri M X Y`. -/
theorem tri_iff (X Y : E) :
    tri M X Y ↔
      (M.kind X = .check ∧ M.checkVal X = false ∧ M.kind Y = .deliver ∧ M.rn X < M.dn Y) ∨
      (M.kind X = .deliver ∧ M.kind Y = .check ∧ M.checkVal Y = true ∧ M.dn X = M.rn Y + 1) :=
  Iff.rfl

/-- The combined relation `<* = (< ∪ ◁)` (`main.tex:1106`). -/
def ltStar (X Y : E) : Prop :=
  M.lt X Y ∨ tri M X Y

/-- Semantic characterization of `ltStar M X Y`. -/
theorem ltStar_iff (X Y : E) : ltStar M X Y ↔ M.lt X Y ∨ tri M X Y := Iff.rfl

/-- `◁` is irreflexive. -/
theorem tri_irrefl (X : E) : ¬ tri M X X := by
  rintro (⟨h1, _, h2, _⟩ | ⟨h1, h2, _, _⟩)
  · exact absurd (h1.symm.trans h2) (by decide)
  · exact absurd (h1.symm.trans h2) (by decide)

/-- `<*` is irreflexive. -/
theorem ltStar_irrefl (X : E) : ¬ ltStar M X X := by
  rintro (hlt | htri)
  · exact M.lt_irrefl X hlt
  · exact tri_irrefl M X htri

/-! ### Lemmas `L1`, `L3`, `L4` (`main.tex:1122–1155`) -/

/-- **Lemma `L1`** (`main.tex:1122–1125`): if `X ◁ Y`, then it is not the case that `Y < X`. -/
theorem not_lt_of_tri {X Y : E} (h : tri M X Y) : ¬ M.lt Y X := by
  rcases h with ⟨hC, hneg, hD, hrn⟩ | ⟨hD, hC, hpos, hdn⟩
  · intro hDC
    have hpos := M.check_pos_of_deliver_lt Y X hD hC hDC hrn
    rw [hneg] at hpos
    exact Bool.false_ne_true hpos
  · intro hCD
    have hrho_lt : M.lt (M.rho Y) X := M.rho_lt_of_lt_deliver Y X hC hpos hD hCD
    obtain ⟨hrhoD, hrn_lt⟩ := M.rho_spec Y hC hpos
    have hdn_lt : M.dn (M.rho Y) < M.dn X := (M.dn_lt_iff (M.rho Y) X hrhoD hD).2 hrho_lt
    omega

/-- **Lemma `L3`** (`main.tex:1141–1144`): if `C ◁ D` and `D ◁ C'` (with `C, C'` checks and `D`
a deliver), then `C < C'`. -/
theorem lt_of_tri_check_deliver_check {C D C' : E}
    (hC : M.kind C = .check) (h1 : tri M C D) (h2 : tri M D C') : M.lt C C' := by
  rcases h1 with ⟨_, hCneg, hD, hrnC⟩ | ⟨hCdel, _, _, _⟩
  · rcases h2 with ⟨hDchk, _, _, _⟩ | ⟨_, hC', hC'pos, hdnD⟩
    · exact absurd (hD.symm.trans hDchk) (by decide)
    · have hne : C ≠ C' := by
        intro hEq
        subst hEq
        rw [hCneg] at hC'pos
        exact Bool.false_ne_true hC'pos
      rcases M.homeowner_total C C' (by simp [hC]) (by simp [hC']) hne with hCC' | hC'C
      · exact hCC'
      · obtain ⟨R, hR, hC'R, hRC⟩ := M.pos_check_next_remove C' C hC' hC'pos hC hC'C
        have hrn_lt := M.rn_lt_of_remove_between hC' hR hC hC'R hRC
        omega
  · exact absurd (hC.symm.trans hCdel) (by decide)

/-- **Lemma `L4`** (`main.tex:1150–1154`): `D ◁ C ◁ D'` is impossible when `D` is a `deliver`
operation (note `D ◁ C` already forces `C` to be a `check` and `C ◁ D'` forces `D'` to be a
`deliver`). -/
theorem not_tri_deliver_check_deliver {D C D' : E}
    (hD : M.kind D = .deliver) : ¬ (tri M D C ∧ tri M C D') := by
  rintro ⟨h1, h2⟩
  rcases h1 with ⟨hDchk, _, _, _⟩ | ⟨_, hC, hCpos, _⟩
  · exact absurd (hD.symm.trans hDchk) (by decide)
  · rcases h2 with ⟨_, hCneg, _, _⟩ | ⟨hCdel, _, _, _⟩
    · rw [hCneg] at hCpos
      exact Bool.false_ne_true hCpos
    · exact absurd (hC.symm.trans hCdel) (by decide)

/-- Consequence of Lemmas `L3` and `L4`: two consecutive `◁` steps always collapse to a `<` step. -/
theorem lt_of_tri_tri {X Y Z : E} (h1 : tri M X Y) (h2 : tri M Y Z) : M.lt X Z := by
  rcases h1 with ⟨hX, hXneg, hY, hrnX⟩ | ⟨hX, hY, hYpos, hdnX⟩
  · exact lt_of_tri_check_deliver_check M hX (Or.inl ⟨hX, hXneg, hY, hrnX⟩) h2
  · exact (not_tri_deliver_check_deliver M hX ⟨Or.inr ⟨hX, hY, hYpos, hdnX⟩, h2⟩).elim

/-! ### Lemma `L5`: Acyclicity and Linear Extension (`main.tex:1157–1175`) -/

/-- A cyclic sequence of length `n > 0` in `ltStar M`. -/
private def HasCyclicLoop (n : ℕ) : Prop :=
  ∃ (hn : 0 < n) (f : Fin n → E),
    ∀ i : Fin n, ltStar M (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)

/-- Rotating a cyclic loop by `k` positions preserves the cyclic loop property. -/
private theorem hasCyclicLoop_rotate {n : ℕ} (hn : 0 < n) (f : Fin n → E)
    (hf : ∀ i : Fin n, ltStar M (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)) (k : ℕ) :
    ∀ i : Fin n,
      ltStar M (f ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩)
        (f ⟨(((i.val + 1) % n) + k) % n, Nat.mod_lt _ hn⟩) := by
  intro i
  let idx : Fin n := ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
  have hmod : (idx.val + 1) % n = (((i.val + 1) % n) + k) % n := by
    dsimp only [idx]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega
  have hstep := hf idx
  convert hstep using 2
  exact Fin.ext hmod.symm

/-- Shortening a cycle of length `n ≥ d + 2` (`d ≥ 1`) by skipping vertices `1, …, d` when
`f 0 <* f (d + 1)`. -/
private theorem hasCyclicLoop_shorten {n d : ℕ} (hd : 1 ≤ d) (hn : d + 2 ≤ n) (f : Fin n → E)
    (hf : ∀ i : Fin n, ltStar M (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (hskip : ltStar M (f ⟨0, by omega⟩) (f ⟨d + 1, by omega⟩)) :
    HasCyclicLoop M (n - d) := by
  have hm : 0 < n - d := by omega
  let g : Fin (n - d) → E := fun j ↦
    if hj : j.val = 0 then f ⟨0, by omega⟩ else f ⟨j.val + d, by omega⟩
  refine ⟨hm, g, fun i ↦ ?_⟩
  by_cases hi0 : i.val = 0
  · have hgi : g i = f ⟨0, by omega⟩ := dite_eq_left hi0
    have hnext_val : (i.val + 1) % (n - d) = 1 := by
      rw [hi0, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have hne0 : ((⟨(i.val + 1) % (n - d), Nat.mod_lt _ hm⟩ : Fin (n - d)).val) ≠ 0 := by
      simp [hnext_val]
    have hgn : g ⟨(i.val + 1) % (n - d), Nat.mod_lt _ hm⟩ = f ⟨d + 1, by omega⟩ := by
      dsimp only [g]
      rw [dite_eq_right hne0]
      congr 1
      exact Fin.ext (by simp [hnext_val]; omega)
    rw [hgi, hgn]
    exact hskip
  · have hgi : g i = f ⟨i.val + d, by omega⟩ := dite_eq_right hi0
    by_cases hilast : i.val + 1 = n - d
    · have hnext_val : (i.val + 1) % (n - d) = 0 := by rw [hilast, Nat.mod_self]
      have hgn : g ⟨(i.val + 1) % (n - d), Nat.mod_lt _ hm⟩ = f ⟨0, by omega⟩ := by
        dsimp only [g]
        exact dite_eq_left hnext_val
      rw [hgi, hgn]
      have hstep := hf ⟨n - 1, by omega⟩
      have hmod0 : ((n - 1) + 1) % n = 0 := by
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      have hidx : (⟨i.val + d, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      convert hstep using 2
      exact Fin.ext hmod0.symm
    · have hlt : i.val + 1 < n - d := by omega
      have hnext_val : (i.val + 1) % (n - d) = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hne0 : ((⟨(i.val + 1) % (n - d), Nat.mod_lt _ hm⟩ : Fin (n - d)).val) ≠ 0 := by
        simp [hnext_val]
      have hgn : g ⟨(i.val + 1) % (n - d), Nat.mod_lt _ hm⟩ = f ⟨i.val + d + 1, by omega⟩ := by
        dsimp only [g]
        rw [dite_eq_right hne0]
        congr 1
        exact Fin.ext (by simp [hnext_val]; omega)
      rw [hgi, hgn]
      have hstep := hf ⟨i.val + d, by omega⟩
      have hmod : ((i.val + d) + 1) % n = i.val + d + 1 := Nat.mod_eq_of_lt (by omega)
      convert hstep using 2
      exact Fin.ext hmod.symm

/-- No cyclic loop of any positive length exists in `ltStar M`. -/
private theorem not_hasCyclicLoop (n : ℕ) : ¬ HasCyclicLoop M n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨hn, f, hf⟩
    by_cases h1 : n = 1
    · subst h1
      exact ltStar_irrefl M (f ⟨0, by omega⟩) (by simpa using hf ⟨0, by omega⟩)
    · by_cases h2 : n = 2
      · subst h2
        have h01 : ltStar M (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by simpa using hf ⟨0, by omega⟩
        have h10 : ltStar M (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) := by simpa using hf ⟨1, by omega⟩
        rcases h01 with hlt01 | htri01
        · rcases h10 with hlt10 | htri10
          · exact M.lt_asymm hlt01 hlt10
          · exact not_lt_of_tri M htri10 hlt01
        · rcases h10 with hlt10 | htri10
          · exact not_lt_of_tri M htri01 hlt10
          · exact M.lt_irrefl _ (lt_of_tri_tri M htri01 htri10)
      · have hn3 : 3 ≤ n := by omega
        -- Helper: if `f k < f (k+1)` and `f (k+1) < f (k+2)` (or both `◁`), shorten by 1.
        have hno_consec : ∀ k : ℕ,
            ¬ (M.lt (f ⟨k % n, Nat.mod_lt _ hn⟩) (f ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) ∧
               M.lt (f ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) (f ⟨(k + 2) % n, Nat.mod_lt _ hn⟩)) ∧
            ¬ (tri M (f ⟨k % n, Nat.mod_lt _ hn⟩) (f ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) ∧
               tri M (f ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) (f ⟨(k + 2) % n, Nat.mod_lt _ hn⟩)) := by
          intro k
          let g : Fin n → E := fun i ↦ f ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
          have hg : ∀ i : Fin n, ltStar M (g i) (g ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) :=
            hasCyclicLoop_rotate M hn f hf k
          have hg0 : g ⟨0, hn⟩ = f ⟨k % n, Nat.mod_lt _ hn⟩ := by
            dsimp only [g]; congr 1; exact Fin.ext (by simp)
          have hg2 : g ⟨2, by omega⟩ = f ⟨(k + 2) % n, Nat.mod_lt _ hn⟩ := by
            dsimp only [g]; congr 1; exact Fin.ext (by simp [Nat.add_comm])
          constructor
          · rintro ⟨ha, hb⟩
            have h02 : ltStar M (g ⟨0, hn⟩) (g ⟨2, by omega⟩) := by
              rw [hg0, hg2]
              exact Or.inl (M.lt_trans ha hb)
            exact ih (n - 1) (by omega)
              (hasCyclicLoop_shorten M (d := 1) (le_refl 1) hn3 g hg h02)
          · rintro ⟨ha, hb⟩
            have h02 : ltStar M (g ⟨0, hn⟩) (g ⟨2, by omega⟩) := by
              rw [hg0, hg2]
              exact Or.inl (lt_of_tri_tri M ha hb)
            exact ih (n - 1) (by omega)
              (hasCyclicLoop_shorten M (d := 1) (le_refl 1) hn3 g hg h02)
        by_cases h3 : n = 3
        · subst h3
          have e0 : ltStar M (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by simpa using hf ⟨0, by omega⟩
          have e1 : ltStar M (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) := by simpa using hf ⟨1, by omega⟩
          have e2 : ltStar M (f ⟨2, by omega⟩) (f ⟨0, by omega⟩) := by simpa using hf ⟨2, by omega⟩
          have hshort : ∀ (h02 : ltStar M (f ⟨0, by omega⟩) (f ⟨2, by omega⟩)), False := fun h02 ↦
            ih 2 (by omega) (hasCyclicLoop_shorten M (d := 1) (le_refl 1) (le_refl 3) f hf h02)
          have hshort1 : ∀ (h10 : ltStar M (f ⟨1, by omega⟩) (f ⟨0, by omega⟩)), False := by
            intro h10
            let g : Fin 3 → E := fun i ↦ f ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
            have hg := hasCyclicLoop_rotate M (by omega : 0 < 3) f hf 1
            exact ih 2 (by omega)
              (hasCyclicLoop_shorten M (d := 1) (le_refl 1) (le_refl 3) g hg h10)
          have hshort2 : ∀ (h21 : ltStar M (f ⟨2, by omega⟩) (f ⟨1, by omega⟩)), False := by
            intro h21
            let g : Fin 3 → E := fun i ↦ f ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
            have hg := hasCyclicLoop_rotate M (by omega : 0 < 3) f hf 2
            exact ih 2 (by omega)
              (hasCyclicLoop_shorten M (d := 1) (le_refl 1) (le_refl 3) g hg h21)
          rcases e0 with h0 | h0
          · rcases e1 with h1 | h1
            · exact hshort (Or.inl (M.lt_trans h0 h1))
            · rcases e2 with h2 | h2
              · exact hshort2 (Or.inl (M.lt_trans h2 h0))
              · exact hshort1 (Or.inl (lt_of_tri_tri M h1 h2))
          · rcases e1 with h1 | h1
            · rcases e2 with h2 | h2
              · exact hshort1 (Or.inl (M.lt_trans h1 h2))
              · exact hshort2 (Or.inl (lt_of_tri_tri M h2 h0))
            · exact hshort (Or.inl (lt_of_tri_tri M h0 h1))
        · have hn4 : 4 ≤ n := by omega
          -- Since no two consecutive edges are both `◁`, either edge 0 or edge 1 is `<`.
          have hex_lt : ∃ k : ℕ,
              M.lt (f ⟨k % n, Nat.mod_lt _ hn⟩) (f ⟨(k + 1) % n, Nat.mod_lt _ hn⟩) := by
            rcases hf ⟨0, hn⟩ with hlt0 | htri0
            · exact ⟨0, by simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using hlt0⟩
            · rcases hf ⟨1, by omega⟩ with hlt1 | htri1
              · refine ⟨1, ?_⟩
                simpa [Nat.mod_eq_of_lt (by omega : 1 < n),
                  Nat.mod_eq_of_lt (by omega : 2 < n)] using hlt1
              · exact ((hno_consec 0).2 ⟨by simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using htri0,
                  by simpa [Nat.mod_eq_of_lt (by omega : 1 < n),
                    Nat.mod_eq_of_lt (by omega : 2 < n)] using htri1⟩).elim
          obtain ⟨k, hklt⟩ := hex_lt
          let g : Fin n → E := fun i ↦ f ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
          have hg : ∀ i : Fin n, ltStar M (g i) (g ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩) :=
            hasCyclicLoop_rotate M hn f hf k
          have h01 : M.lt (g ⟨0, hn⟩) (g ⟨1, by omega⟩) := by
            dsimp only [g]
            convert hklt using 2
            · exact Fin.ext (by simp)
            · exact Fin.ext (by simp [Nat.add_comm])
          -- Edge `1 → 2` cannot be `<` (else two consecutive `<`), so it is `◁`.
          have h12 : tri M (g ⟨1, by omega⟩) (g ⟨2, by omega⟩) := by
            have he1 : ltStar M (g ⟨1, by omega⟩) (g ⟨2, by omega⟩) := by
              have hstep := hg ⟨1, by omega⟩
              convert hstep using 2
              exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
            rcases he1 with hlt12 | htri12
            · have h02 : ltStar M (g ⟨0, hn⟩) (g ⟨2, by omega⟩) := Or.inl (M.lt_trans h01 hlt12)
              exact (ih (n - 1) (by omega)
                (hasCyclicLoop_shorten M (d := 1) (le_refl 1) hn3 g hg h02)).elim
            · exact htri12
          -- Edge `2 → 3` cannot be `◁` (else two consecutive `◁`), so it is `<`.
          have h23 : M.lt (g ⟨2, by omega⟩) (g ⟨3, by omega⟩) := by
            have he2 : ltStar M (g ⟨2, by omega⟩) (g ⟨3, by omega⟩) := by
              have hstep := hg ⟨2, by omega⟩
              convert hstep using 2
              exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
            rcases he2 with hlt23 | htri23
            · exact hlt23
            · have h13 : ltStar M (g ⟨1, by omega⟩) (g ⟨3, by omega⟩) :=
                Or.inl (lt_of_tri_tri M h12 htri23)
              let g' : Fin n → E := fun i ↦ g ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
              have hg' := hasCyclicLoop_rotate M hn g hg 1
              have h02' : ltStar M (g' ⟨0, hn⟩) (g' ⟨2, by omega⟩) := by
                dsimp only [g']
                convert h13 using 2
                · exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])
                · exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 3 < n)])
              exact (ih (n - 1) (by omega)
                (hasCyclicLoop_shorten M (d := 1) (le_refl 1) hn3 g' hg' h02')).elim
          -- Apply the interval-order property (`PL` 1a) to `g 0 < g 1`, `g 1 ◁ g 2`, `g 2 < g 3`.
          have hnot21 : ¬ M.lt (g ⟨2, by omega⟩) (g ⟨1, by omega⟩) := not_lt_of_tri M h12
          have h03 : M.lt (g ⟨0, hn⟩) (g ⟨3, by omega⟩) := by
            rcases M.lt_interval h01 h23 with hlt03 | hlt21
            · exact hlt03
            · exact (hnot21 hlt21).elim
          exact ih (n - 2) (by omega)
            (hasCyclicLoop_shorten M (d := 2) (by omega) hn4 g hg (Or.inl h03))

/-- **Lemma `L5` (explicit cycle form)** (`main.tex:1157–1163`): relation `<*` has no cycle
`X₀ <* X₁ <* … <* Xₖ = X₀` of any length `k ≥ 1`. -/
theorem no_cycle_ltStar (k : ℕ) (hk : 1 ≤ k) (X : Fin (k + 1) → E)
    (hclosed : X (Fin.last k) = X ⟨0, by omega⟩) :
    ¬ ∀ i : Fin k, ltStar M (X i.castSucc) (X i.succ) := by
  intro hsteps
  apply not_hasCyclicLoop M k
  refine ⟨by omega, fun i ↦ X i.castSucc, fun i ↦ ?_⟩
  dsimp only
  by_cases hilast : i.val + 1 = k
  · have hmod : (i.val + 1) % k = 0 := by rw [hilast, Nat.mod_self]
    have hEq : X (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).castSucc =
        X (Fin.last k) := by
      rw [hclosed]
      congr 1
      exact Fin.ext (by simp [hmod])
    rw [hEq]
    have hsucc : i.succ = Fin.last k := Fin.ext (by simp [Fin.last, hilast])
    rw [← hsucc]
    exact hsteps i
  · have hlt : i.val + 1 < k := by omega
    have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlt
    have hEq : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).castSucc = i.succ :=
      Fin.ext (by simp [hmod])
    rw [hEq]
    exact hsteps i

/-- **Lemma `L5` (acyclic relation form)** (`main.tex:1159–1163`): relation `<*` is acyclic
(`Cslib`'s `Relation.Acyclic`). -/
theorem acyclic_ltStar : Relation.Acyclic (ltStar M) := by
  refine ⟨fun x hxx ↦ ?_⟩
  have hpath : ∀ {a b : E}, Relation.TransGen (ltStar M) a b →
      ∃ (k : ℕ) (_ : 1 ≤ k) (X : Fin (k + 1) → E),
        X ⟨0, by omega⟩ = a ∧ X (Fin.last k) = b ∧
        ∀ i : Fin k, ltStar M (X i.castSucc) (X i.succ) := by
    intro a b hab
    induction hab with
    | @single b' h =>
      refine ⟨1, le_refl 1, fun i ↦ if i.val = 0 then a else b', rfl, by simp [Fin.last],
        fun i ↦ ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      simpa using h
    | @tail b c _ hbc ih =>
      obtain ⟨k, hk, X, hX0, hXk, hsteps⟩ := ih
      refine ⟨k + 1, by omega,
        fun j ↦ if hj : j.val ≤ k then X ⟨j.val, by omega⟩ else c, ?_, ?_, fun i ↦ ?_⟩
      · exact (dite_eq_left (Nat.zero_le k)).trans hX0
      · exact dite_eq_right (by simp [Fin.last])
      · dsimp only
        by_cases hi : i.val < k
        · rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega),
              dite_eq_left (by simp only [Fin.val_succ]; omega)]
          exact hsteps ⟨i.val, hi⟩
        · have hik : i.val = k := by omega
          rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega),
              dite_eq_right (by simp only [Fin.val_succ]; omega)]
          have hXeq : X ⟨i.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ = X (Fin.last k) :=
            congrArg X (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; exact hik))
          rw [hXeq, hXk]
          exact hbc
  obtain ⟨k, hk, X, hX0, hXk, hsteps⟩ := hpath hxx
  exact no_cycle_ltStar M k hk X (hXk.trans hX0.symm) hsteps

/-- **Lemma `L5` (linear extension existence)** (`main.tex:1159–1163`): `<*` can be extended to a
strict total order `≺` on `E` (via `Mathlib.Order.Extension.Linear.extend_partialOrder`). -/
theorem exists_linear_extension_ltStar :
    ∃ prec : E → E → Prop, IsStrictTotalOrder E prec ∧ ∀ x y : E, ltStar M x y → prec x y := by
  let r : E → E → Prop := Relation.ReflTransGen (ltStar M)
  have hr_po : IsPartialOrder E r := by
    refine
      { refl := fun x ↦ Relation.ReflTransGen.refl
        trans := fun _ _ _ h₁ h₂ ↦ Relation.ReflTransGen.trans h₁ h₂
        antisymm := fun x y hxy hyx ↦ ?_ }
    by_contra hne
    have htxy : Relation.TransGen (ltStar M) x y :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 hxy).resolve_left (Ne.symm hne)
    have htyx : Relation.TransGen (ltStar M) y x :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 hyx).resolve_left hne
    exact (acyclic_ltStar M).irrefl x (Relation.TransGen.trans htxy htyx)
  obtain ⟨s, hs_lin, hrs⟩ := @extend_partialOrder E r hr_po
  have hs_trans : ∀ a b c, s a b → s b c → s a c :=
    hs_lin.toIsPartialOrder.toIsPreorder.toIsTrans.trans
  have hs_antisymm : ∀ a b, s a b → s b a → a = b :=
    hs_lin.toIsPartialOrder.toAntisymm.antisymm
  have hs_total : ∀ a b, s a b ∨ s b a := hs_lin.toTotal.total
  let prec : E → E → Prop := fun x y ↦ s x y ∧ x ≠ y
  have hsto : IsStrictTotalOrder E prec := by
    refine
      { irrefl := fun x hx ↦ hx.2 rfl
        trans := fun x y z ⟨hxy, hne₁⟩ ⟨hyz, _⟩ ↦
          ⟨hs_trans x y z hxy hyz, fun hxz ↦ by
            subst hxz
            exact hne₁ (hs_antisymm x y hxy hyz)⟩
        trichotomous := fun x y hxy hyx ↦ ?_ }
    by_contra hne
    rcases hs_total x y with hsxy | hsyx
    · exact hxy ⟨hsxy, hne⟩
    · exact hyx ⟨hsyx, Ne.symm hne⟩
  refine ⟨prec, hsto, fun x y hxy ↦ ?_⟩
  refine ⟨hrs x y (Relation.ReflTransGen.single hxy), fun hEq ↦ ?_⟩
  subst hEq
  exact ltStar_irrefl M x hxy

/-! ### Main Theorem (`main.tex:1177–1233`): Every linear extension of `<*` satisfies Figure `FL` -/

/-- Agreement of `<` and any linear extension `prec` of `<*` on homeowner events. -/
theorem prec_iff_lt_of_homeowner {prec : E → E → Prop}
    (hsto : IsStrictTotalOrder E prec) (hext : ∀ x y : E, ltStar M x y → prec x y)
    {x y : E} (hx : (M.kind x).isHomeowner) (hy : (M.kind y).isHomeowner) :
    prec x y ↔ M.lt x y := by
  have hirr : ∀ a, ¬ prec a a := hsto.toIsStrictOrder.toIrrefl.irrefl
  have htr : ∀ a b c, prec a b → prec b c → prec a c := hsto.toIsStrictOrder.toIsTrans.trans
  constructor
  · intro hxy
    have hne : x ≠ y := fun h ↦ hirr x (h ▸ hxy)
    rcases M.homeowner_total x y hx hy hne with hlt | hgt
    · exact hlt
    · exact (hirr x (htr x y x hxy (hext y x (Or.inl hgt)))).elim
  · intro hlt
    exact hext x y (Or.inl hlt)

/-- Agreement of `<` and any linear extension `prec` of `<*` on `deliver` events. -/
theorem prec_iff_lt_of_deliver {prec : E → E → Prop}
    (hsto : IsStrictTotalOrder E prec) (hext : ∀ x y : E, ltStar M x y → prec x y)
    {d₁ d₂ : E} (hd₁ : M.kind d₁ = .deliver) (hd₂ : M.kind d₂ = .deliver) :
    prec d₁ d₂ ↔ M.lt d₁ d₂ := by
  have hirr : ∀ a, ¬ prec a a := hsto.toIsStrictOrder.toIrrefl.irrefl
  have htr : ∀ a b c, prec a b → prec b c → prec a c := hsto.toIsStrictOrder.toIsTrans.trans
  constructor
  · intro h₁₂
    have hne : d₁ ≠ d₂ := fun h ↦ hirr d₁ (h ▸ h₁₂)
    rcases M.deliver_total d₁ d₂ hd₁ hd₂ hne with hlt | hgt
    · exact hlt
    · exact (hirr d₁ (htr d₁ d₂ d₁ h₁₂ (hext d₂ d₁ (Or.inl hgt)))).elim
  · intro hlt
    exact hext d₁ d₂ (Or.inl hlt)

/-- Equation `(D1)` (`main.tex:1199`): `remNum prec M.kind C = M.rn C` for every `check` `C`. -/
theorem remNum_eq_rn {prec : E → E → Prop}
    (hsto : IsStrictTotalOrder E prec) (hext : ∀ x y : E, ltStar M x y → prec x y)
    {C : E} (hC : M.kind C = .check) :
    remNum prec M.kind C = M.rn C := by
  rw [remNum_eq_ncard, M.rn_check_eq_card hC]
  congr 1
  ext R
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hR
  exact prec_iff_lt_of_homeowner M hsto hext (by simp [hR]) (by simp [hC])

/-- Equation `(D2)` (`main.tex:1204`): `delivOrderIdx prec M.kind D = M.dn D` for every
`deliver` `D`. -/
theorem delivOrderIdx_eq_dn {prec : E → E → Prop}
    (hsto : IsStrictTotalOrder E prec) (hext : ∀ x y : E, ltStar M x y → prec x y)
    {D : E} (hD : M.kind D = .deliver) :
    delivOrderIdx prec M.kind D = M.dn D := by
  rw [delivOrderIdx_eq_ncard, M.dn_eq_card hD]
  congr 1
  ext D'
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hD'
  exact or_congr_left (prec_iff_lt_of_deliver M hsto hext hD' hD)

/-- For every `remove` `R`, `remOrderIdx prec M.kind R = M.rn R`. -/
theorem remOrderIdx_eq_rn {prec : E → E → Prop}
    (hsto : IsStrictTotalOrder E prec) (hext : ∀ x y : E, ltStar M x y → prec x y)
    {R : E} (hR : M.kind R = .remove) :
    remOrderIdx prec M.kind R = M.rn R := by
  rw [remOrderIdx_eq_ncard, M.rn_eq_card R (by simp [hR])]
  congr 1
  ext R'
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hR'
  exact or_congr_left (prec_iff_lt_of_homeowner M hsto hext (by simp [hR']) (by simp [hR]))

/-- **Main Theorem (Figure `FL` items 1–3)** (`main.tex:1177–1223`): every strict total order `prec`
extending `<*` on a `TarskianExecution` satisfies the core linear mailbox specification
(Figure `FL`, items 1–3). -/
theorem linear_extension_satisfies_core_spec {prec : E → E → Prop}
    (hsto : IsStrictTotalOrder E prec) (hext : ∀ x y : E, ltStar M x y → prec x y) :
    SatisfiesCoreLinearMailbox M.kind M.checkVal prec := by
  classical
  have hirr : ∀ a, ¬ prec a a := hsto.toIsStrictOrder.toIrrefl.irrefl
  have htr : ∀ a b c, prec a b → prec b c → prec a c := hsto.toIsStrictOrder.toIsTrans.trans
  have hpred_fin : ∀ x : E, (Relation.predecessors prec x).Finite := by
    intro x
    refine (M.not_lt_finite x).subset ?_
    intro y hyx hxy
    exact hirr x (htr x y x (hext x y (Or.inl hxy)) hyx)
  refine
    { prec_strict_total := hsto
      prec_pred_finite := hpred_fin
      remove_preceded_by_pos_check := ?_
      check_val_iff := ?_ }
  · intro R hR
    obtain ⟨C, hC, hpos, hCR, hnone⟩ := M.remove_prev_pos_check R hR
    refine ⟨C, hC, hpos, hext C R (Or.inl hCR), ?_⟩
    intro X hX ⟨hCX, hXR⟩
    have hCX' : M.lt C X := (prec_iff_lt_of_homeowner M hsto hext (by simp [hC]) hX).1 hCX
    have hXR' : M.lt X R := (prec_iff_lt_of_homeowner M hsto hext hX (by simp [hR])).1 hXR
    exact hnone X hX ⟨hCX', hXR'⟩
  · intro C hC
    rw [remNum_eq_rn M hsto hext hC]
    constructor
    · -- Positive `check` case (`main.tex:1218–1222`).
      intro hpos
      obtain ⟨hD'del, hrn_lt⟩ := M.rho_spec C hC hpos
      have hexD : ∃ D : E, M.kind D = .deliver ∧ M.dn D = M.rn C + 1 := by
        by_cases hEq : M.rn C + 1 = M.dn (M.rho C)
        · exact ⟨M.rho C, hD'del, hEq.symm⟩
        · exact M.dn_downward_closed (M.rho C) hD'del (M.rn C + 1) (by omega) (by omega)
      obtain ⟨D, hD, hdnD⟩ := hexD
      have hDC : prec D C := hext D C (Or.inr (Or.inr ⟨hD, hC, hpos, hdnD⟩))
      have hsub : {D' : E | M.kind D' = .deliver ∧ (prec D' D ∨ D' = D)} ⊆
          {D' : E | M.kind D' = .deliver ∧ prec D' C} := by
        rintro D' ⟨hD', hlt | rfl⟩
        · exact ⟨hD', htr D' D C hlt hDC⟩
        · exact ⟨hD', hDC⟩
      have hfinC : {D' : E | M.kind D' = .deliver ∧ prec D' C}.Finite :=
        (hpred_fin C).subset (fun _ h ↦ h.2)
      have hle : delivOrderIdx prec M.kind D ≤ delNum prec M.kind C := by
        rw [delivOrderIdx_eq_ncard, delNum_eq_ncard]
        exact Set.ncard_le_ncard hsub hfinC
      rw [delivOrderIdx_eq_dn M hsto hext hD] at hle
      omega
    · -- Negative `check` case by contrapositive (`main.tex:1211–1217`).
      intro hlt_num
      by_contra hnotpos
      have hneg : M.checkVal C = false := Bool.eq_false_iff.2 hnotpos
      let S : Set E := {D : E | M.kind D = .deliver ∧ prec D C}
      have hSfin : S.Finite := (hpred_fin C).subset (fun _ h ↦ h.2)
      -- There must be some `D ∈ S` with `M.rn C < M.dn D`, else `S` injects into `Icc 1 (M.rn C)`.
      have hexD : ∃ D ∈ S, M.rn C < M.dn D := by
        by_contra hall
        push Not at hall
        have himg_sub : hSfin.toFinset.image M.dn ⊆ Finset.Icc 1 (M.rn C) := by
          intro j hj
          rcases Finset.mem_image.1 hj with ⟨D, hDS, rfl⟩
          have hDS' : D ∈ S := hSfin.mem_toFinset.1 hDS
          exact Finset.mem_Icc.2 ⟨M.dn_pos D hDS'.1, hall D hDS'⟩
        have hinj : Set.InjOn M.dn (hSfin.toFinset : Set E) := by
          intro a ha b hb hab
          have ha' : a ∈ S := by simpa using ha
          have hb' : b ∈ S := by simpa using hb
          exact M.dn_injective ha'.1 hb'.1 hab
        have hcard : hSfin.toFinset.card ≤ (Finset.Icc 1 (M.rn C)).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card himg_sub
        rw [Nat.card_Icc] at hcard
        have hSncard : delNum prec M.kind C = hSfin.toFinset.card := by
          rw [delNum_eq_ncard]
          exact Set.ncard_eq_toFinset_card S hSfin
        omega
      obtain ⟨D, ⟨hD, hDC⟩, hrn_lt⟩ := hexD
      have hCD : prec C D := hext C D (Or.inr (Or.inl ⟨hC, hneg, hD, hrn_lt⟩))
      exact hirr C (htr C D C hCD hDC)

/-- **Main Theorem (Figure `FL` item 4 ordering property)** (`main.tex:1225–1232`): when events
carry timestamps realizing `M.lt X Y ↔ endTime X < beginTime Y`, for every `remove` event `R`, the
`deliver` event `D` with `dn(D) = rn(R)` exists and starts strictly before `R` starts
(`enq(D_i) < deq(R_i)`). -/
theorem exists_matching_deliver_begin_lt {beginTime endTime : E → ℕ}
    (hlt_iff : ∀ x y : E, M.lt x y ↔ endTime x < beginTime y)
    {R : E} (hR : M.kind R = .remove) :
    ∃ D : E, M.kind D = .deliver ∧ M.dn D = M.rn R ∧ beginTime D < beginTime R := by
  obtain ⟨C, hC, hpos, hCR, hnone⟩ := M.remove_prev_pos_check R hR
  -- First show `M.rn R = M.rn C + 1`.
  have hrnR : M.rn R = M.rn C + 1 := by
    rw [M.rn_eq_card R (by simp [hR]), M.rn_check_eq_card hC]
    have hset : {r : E | M.kind r = .remove ∧ (M.lt r R ∨ r = R)} =
        insert R {r : E | M.kind r = .remove ∧ M.lt r C} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨hr, hrR | rfl⟩
        · right
          refine ⟨hr, ?_⟩
          have hne : r ≠ C := fun h ↦ absurd (hr.symm.trans (h ▸ hC)) (by decide)
          rcases M.homeowner_total r C (by simp [hr]) (by simp [hC]) hne with hrC | hCr
          · exact hrC
          · exact (hnone r (by simp [hr]) ⟨hCr, hrR⟩).elim
        · exact Or.inl rfl
      · rintro (rfl | ⟨hr, hrC⟩)
        · exact ⟨hR, Or.inr rfl⟩
        · exact ⟨hr, Or.inl (M.lt_trans hrC hCR)⟩
    have hfinC : {r : E | M.kind r = .remove ∧ M.lt r C}.Finite :=
      (M.pred_finite C).subset (fun _ h ↦ h.2)
    have hRnot : R ∉ {r : E | M.kind r = .remove ∧ M.lt r C} := by
      intro hmem
      exact M.lt_asymm hCR hmem.2
    rw [hset, Set.ncard_insert_of_notMem hRnot hfinC]
  -- Pick `D` with `dn D = rn R` via `D' = ρ(C)`.
  obtain ⟨hD'del, hrnC_lt⟩ := M.rho_spec C hC hpos
  have hexD :
      ∃ D : E, M.kind D = .deliver ∧ M.dn D = M.rn R ∧ (D = M.rho C ∨ M.lt D (M.rho C)) := by
    by_cases hEq : M.rn R = M.dn (M.rho C)
    · exact ⟨M.rho C, hD'del, hEq.symm, Or.inl rfl⟩
    · obtain ⟨D, hD, hdnD⟩ :=
        M.dn_downward_closed (M.rho C) hD'del (M.rn R) (by omega) (by omega)
      exact ⟨D, hD, hdnD, Or.inr ((M.dn_lt_iff D (M.rho C) hD hD'del).1 (by omega))⟩
  obtain ⟨D, hD, hdnD, hDle⟩ := hexD
  refine ⟨D, hD, hdnD, ?_⟩
  by_contra hnotlt
  have hle : beginTime R ≤ beginTime D := Nat.le_of_not_lt hnotlt
  have hCR_time : endTime C < beginTime R := (hlt_iff C R).1 hCR
  have hCD : M.lt C D := (hlt_iff C D).2 (lt_of_lt_of_le hCR_time hle)
  have hCD' : M.lt C (M.rho C) := by
    rcases hDle with rfl | hDD'
    · exact hCD
    · exact M.lt_trans hCD hDD'
  have hself : M.lt (M.rho C) (M.rho C) := M.rho_lt_of_lt_deliver C (M.rho C) hC hpos hD'del hCD'
  exact M.lt_irrefl (M.rho C) hself

end Papers.arxiv_1307_5619
