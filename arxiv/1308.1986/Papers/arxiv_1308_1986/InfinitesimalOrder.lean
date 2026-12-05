module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Irving, Forrest Green, "A
   deterministic pseudorandom perturbation scheme for arbitrary polynomial predicates",
   arXiv:1308.1986, https://arxiv.org/abs/1308.1986. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finsupp.Order
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic

/-!
# Infinitesimal Colexicographic Order and Real Realization (`arXiv:1308.1986`, §§1–2)

Formalizes the nonstandard infinitesimal ordering on multivariate polynomials
`R[ε₁, ε₂, …]` and finite truncations `R[ε₁, …, ε_k]` used in Sections 1 and 2 of
Geoffrey Irving and Forrest Green, *"A deterministic pseudorandom perturbation scheme for
arbitrary polynomial predicates"* (`arXiv:1308.1986`, `main.tex:93–108, 158–170`).

## Main definitions

- `colexLt`: strict colexicographic order on finitely supported exponent tuples `ι →₀ ℕ`,
  corresponding to ordering infinitesimals largest first (`ε_i^p > ε_{i+1}` for all `p > 0`).
- `leastInfinitesimalMonomial`, `leastInfinitesimalCoeff`, `infinitesimalSign`: the dominant
  (least-infinitesimal, i.e., colex-minimal) nonzero monomial, its coefficient, and its sign.
- `infinitesimalPos`, `infinitesimalLt`: the induced strict total ring order on
  `MvPolynomial ι R` satisfying `0 < ε_i < 1/n` and `ε_{i+1} < ε_i^p`.
- `truncFin`, `truncNat`: prefix truncation morphisms setting higher infinitesimals to `0`.
- `baseWeight`, `realPerturbEval`: base-`M` real specialization `ε_j ↦ t^(M^j)` realizing
  the symbolic infinitesimal order analytically as `t → 0⁺`.

## Main results

- Ordered-ring axioms (`infinitesimalPos_add`, `infinitesimalPos_mul`,
  `infinitesimalLt_trichotomy`, `infinitesimalLt_trans`) and nonstandard infinitesimal
  inequalities (`infinitesimalPos_X`, `infinitesimalLt_X_inv_nat`,
  `infinitesimalLt_X_of_lt`).
- Prefix stability (`leastInfinitesimalCoeff_eq_of_truncFin_ne_zero`,
  `infinitesimalSign_eq_of_truncFin_ne_zero`, `infinitesimalSign_eq_of_truncNat_ne_zero`):
  if a prefix truncation is nonzero, adding higher infinitesimals never changes the dominant
  monomial, coefficient, or sign.
- Base-`M` real sign realization (`eventually_sign_realPerturbEval_eq`,
  `exists_realPerturbEval_sign_eq`): for sufficiently small real `t > 0`, evaluating at
  `ε_j = t^(M^j)` (`M > totalDegree`) matches the exact symbolic sign.
-/

public section

namespace Papers.arxiv_1308_1986

open MvPolynomial

/-! ### Colexicographic exponent order -/

/-- Strict colexicographic order on exponent tuples `ι →₀ ℕ`: `a` is strictly smaller than `b`
iff at the largest index `i` where `a` and `b` differ, `a i < b i`. In the infinitesimal
polynomial ring `R[ε₁, ε₂, …]` with `ε_i^p > ε_{i+1}`, smaller in `colexLt` means strictly
larger (less infinitesimal). -/
def colexLt {ι : Type*} [LinearOrder ι] (a b : ι →₀ ℕ) : Prop :=
  ∃ i : ι, a i < b i ∧ ∀ j : ι, i < j → a j = b j

/-- Reflexive closure of `colexLt`. -/
def colexLe {ι : Type*} [LinearOrder ι] (a b : ι →₀ ℕ) : Prop :=
  a = b ∨ colexLt a b

/-- Characterization of `colexLe`. -/
theorem colexLe_iff {ι : Type*} [LinearOrder ι] {a b : ι →₀ ℕ} :
    colexLe a b ↔ a = b ∨ colexLt a b :=
  Iff.rfl

/-- Reflexivity of `colexLe`. -/
theorem colexLe_refl {ι : Type*} [LinearOrder ι] (a : ι →₀ ℕ) : colexLe a a :=
  Or.inl rfl

/-- Strict `colexLt` implies `colexLe`. -/
theorem colexLe_of_colexLt {ι : Type*} [LinearOrder ι] {a b : ι →₀ ℕ} (h : colexLt a b) :
    colexLe a b :=
  Or.inr h

/-- `colexLe` together with disequality yields strict `colexLt`. -/
theorem colexLt_of_colexLe_of_ne {ι : Type*} [LinearOrder ι] {a b : ι →₀ ℕ}
    (hle : colexLe a b) (hne : a ≠ b) : colexLt a b :=
  hle.elim (fun h ↦ (hne h).elim) id

/-- `colexLt` is irreflexive. -/
theorem colexLt_irrefl {ι : Type*} [LinearOrder ι] (a : ι →₀ ℕ) : ¬ colexLt a a := by
  rintro ⟨i, hi, _⟩
  exact lt_irrefl _ hi

/-- Strictly `colexLt`-ordered exponent tuples are distinct. -/
theorem colexLt_ne {ι : Type*} [LinearOrder ι] {a b : ι →₀ ℕ} (h : colexLt a b) : a ≠ b := by
  intro hab
  subst hab
  exact colexLt_irrefl a h

/-- `colexLt` is transitive. -/
theorem colexLt_trans {ι : Type*} [LinearOrder ι] {a b c : ι →₀ ℕ}
    (hab : colexLt a b) (hbc : colexLt b c) : colexLt a c := by
  rcases hab with ⟨i, hi, hia⟩
  rcases hbc with ⟨k, hk, hkb⟩
  rcases lt_trichotomy i k with hik | rfl | hki
  · refine ⟨k, ?_, fun j hj ↦ (hia j (lt_trans hik hj)).trans (hkb j hj)⟩
    rw [hia k hik]
    exact hk
  · exact ⟨i, lt_trans hi hk, fun j hj ↦ (hia j hj).trans (hkb j hj)⟩
  · refine ⟨i, ?_, fun j hj ↦ (hia j hj).trans (hkb j (lt_trans hki hj))⟩
    rw [← hkb i hki]
    exact hi

/-- `colexLt` is asymmetric. -/
theorem colexLt_asymm {ι : Type*} [LinearOrder ι] {a b : ι →₀ ℕ}
    (h : colexLt a b) : ¬ colexLt b a :=
  fun h' ↦ colexLt_irrefl a (colexLt_trans h h')

/-- `colexLt` satisfies trichotomy on finitely supported exponent tuples. -/
theorem colexLt_trichotomy {ι : Type*} [LinearOrder ι] (a b : ι →₀ ℕ) :
    colexLt a b ∨ a = b ∨ colexLt b a := by
  classical
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · let s : Finset ι := (a.support ∪ b.support).filter (fun i ↦ a i ≠ b i)
    have hs : s.Nonempty := by
      have hex : ∃ i, a i ≠ b i := by
        by_contra h
        push Not at h
        exact hab (Finsupp.ext h)
      rcases hex with ⟨i, hi⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hi⟩⟩
      by_cases ha : a i = 0
      · right
        rw [Finsupp.mem_support_iff]
        intro hb
        exact hi (ha.trans hb.symm)
      · left
        exact Finsupp.mem_support_iff.mpr ha
    let m : ι := s.max' hs
    have hm_mem : m ∈ s := Finset.max'_mem s hs
    have hm_ne : a m ≠ b m := (Finset.mem_filter.mp hm_mem).2
    have hm_eq : ∀ j : ι, m < j → a j = b j := by
      intro j hj
      by_contra hne
      have hj_mem : j ∈ s := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hne⟩
        by_cases ha : a j = 0
        · right
          rw [Finsupp.mem_support_iff]
          intro hb
          exact hne (ha.trans hb.symm)
        · left
          exact Finsupp.mem_support_iff.mpr ha
      exact not_lt_of_ge (Finset.le_max' s j hj_mem) hj
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · exact Or.inl ⟨m, hlt, hm_eq⟩
    · exact Or.inr (Or.inr ⟨m, hgt, fun j hj ↦ (hm_eq j hj).symm⟩)

/-- Right-translation invariance of `colexLt` (compatibility with monomial multiplication). -/
theorem colexLt_add_right {ι : Type*} [LinearOrder ι] {a b : ι →₀ ℕ} (c : ι →₀ ℕ) :
    colexLt (a + c) (b + c) ↔ colexLt a b := by
  constructor
  · rintro ⟨i, hi, htail⟩
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · simpa only [Finsupp.add_apply, Nat.add_lt_add_iff_right] using hi
    · have h := htail j hj
      simpa only [Finsupp.add_apply, Nat.add_right_cancel_iff] using h
  · rintro ⟨i, hi, htail⟩
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · simpa only [Finsupp.add_apply, Nat.add_lt_add_iff_right] using hi
    · simp only [Finsupp.add_apply, htail j hj]

/-- Left-translation invariance of `colexLt`. -/
theorem colexLt_add_left {ι : Type*} [LinearOrder ι] {a b : ι →₀ ℕ} (c : ι →₀ ℕ) :
    colexLt (c + a) (c + b) ↔ colexLt a b := by
  rw [add_comm c a, add_comm c b, colexLt_add_right]

/-- Monotonicity of `colexLt` under addition with a `colexLe` summand. -/
theorem colexLt_add {ι : Type*} [LinearOrder ι] {a b c d : ι →₀ ℕ}
    (hab : colexLt a b) (hcd : colexLe c d) : colexLt (a + c) (b + d) := by
  rcases hcd with rfl | hcd
  · exact (colexLt_add_right c).mpr hab
  · exact colexLt_trans ((colexLt_add_right c).mpr hab) ((colexLt_add_left b).mpr hcd)

/-- The zero exponent (monomial `1`) is strictly smaller in `colexLt` than every nonzero
exponent. -/
theorem colexLt_zero_iff {ι : Type*} [LinearOrder ι] (a : ι →₀ ℕ) :
    colexLt 0 a ↔ a ≠ 0 := by
  constructor
  · intro h
    exact (colexLt_ne h).symm
  · intro ha
    rcases colexLt_trichotomy 0 a with h | h | h
    · exact h
    · exact (ha h.symm).elim
    · rcases h with ⟨i, hi, _⟩
      exact (Nat.not_lt_zero _ hi).elim

/-- The zero exponent is the minimum element for `colexLe`. -/
theorem colexLe_zero {ι : Type*} [LinearOrder ι] (a : ι →₀ ℕ) : colexLe 0 a := by
  by_cases ha : a = 0
  · exact Or.inl ha.symm
  · exact Or.inr ((colexLt_zero_iff a).mpr ha)

/-- Exponent form of `ε_i^p > ε_j` for `i < j`: `p • single i 1` is strictly colex-smaller than
`single j 1`. -/
theorem colexLt_single_of_lt {ι : Type*} [LinearOrder ι] {i j : ι} (hij : i < j) (p : ℕ) :
    colexLt (p • Finsupp.single i 1) (Finsupp.single j 1) := by
  refine ⟨j, ?_, fun r hr ↦ ?_⟩
  · simp [Finsupp.single_eq_of_ne (ne_of_gt hij)]
  · have hri : r ≠ i := ne_of_gt (lt_trans hij hr)
    have hrj : r ≠ j := ne_of_gt hr
    simp [Finsupp.single_eq_of_ne hri, Finsupp.single_eq_of_ne hrj]

/-- Any strictly monotone embedding `e : ι₁ → ι₂` preserves and reflects `colexLt` via
`Finsupp.mapDomain`. -/
theorem colexLt_mapDomain_iff {ι₁ ι₂ : Type*} [LinearOrder ι₁] [LinearOrder ι₂]
    {e : ι₁ → ι₂} (he : StrictMono e) (a b : ι₁ →₀ ℕ) :
    colexLt (Finsupp.mapDomain e a) (Finsupp.mapDomain e b) ↔ colexLt a b := by
  have hinj : Function.Injective e := he.injective
  constructor
  · rintro ⟨y, hy, htail⟩
    have hne : Finsupp.mapDomain e a y ≠ Finsupp.mapDomain e b y := ne_of_lt hy
    have hmem : y ∈ Set.range e := by
      by_contra hyr
      have ha0 : Finsupp.mapDomain e a y = 0 := Finsupp.mapDomain_of_notMem_range a y hyr
      have hb0 : Finsupp.mapDomain e b y = 0 := Finsupp.mapDomain_of_notMem_range b y hyr
      exact hne (ha0.trans hb0.symm)
    rcases hmem with ⟨i, rfl⟩
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · simpa only [Finsupp.mapDomain_apply_of_injective hinj] using hy
    · have h := htail (e j) (he hj)
      simpa only [Finsupp.mapDomain_apply_of_injective hinj] using h
  · rintro ⟨i, hi, htail⟩
    refine ⟨e i, ?_, fun y hy ↦ ?_⟩
    · simpa only [Finsupp.mapDomain_apply_of_injective hinj] using hi
    · by_cases hyr : y ∈ Set.range e
      · rcases hyr with ⟨j, rfl⟩
        have hij : i < j := he.lt_iff_lt.mp hy
        rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapDomain_apply_of_injective hinj,
          htail j hij]
      · rw [Finsupp.mapDomain_of_notMem_range a y hyr, Finsupp.mapDomain_of_notMem_range b y hyr]

/-- Any exponent supported strictly below an upward-closed tail `P` is strictly smaller in
`colexLt` (i.e. strictly less infinitesimal) than any exponent with a nonzero entry in `P`. -/
theorem colexLt_of_tail_zero_of_tail_ne_zero {ι : Type*} [LinearOrder ι]
    {P : ι → Prop} (hP : ∀ x y, P x → x ≤ y → P y)
    {a b : ι →₀ ℕ} (ha : ∀ j, P j → a j = 0) (hb : ∃ j, P j ∧ b j ≠ 0) :
    colexLt a b := by
  classical
  let s : Finset ι := b.support.filter (fun j ↦ P j)
  have hs : s.Nonempty := by
    rcases hb with ⟨j, hjP, hbj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hbj, hjP⟩⟩
  let m : ι := s.max' hs
  have hm_mem : m ∈ s := Finset.max'_mem s hs
  have hm_P : P m := (Finset.mem_filter.mp hm_mem).2
  have hm_bpos : 0 < b m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (Finset.mem_filter.mp hm_mem).1)
  refine ⟨m, ?_, fun j hj ↦ ?_⟩
  · rw [ha m hm_P]
    exact hm_bpos
  · have hjP : P j := hP m j hm_P (le_of_lt hj)
    rw [ha j hjP]
    by_contra hbj
    have hj_mem : j ∈ s := Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (Ne.symm hbj), hjP⟩
    exact not_lt_of_ge (Finset.le_max' s j hj_mem) hj

/-! ### Least-infinitesimal monomial and coefficient -/

/-- `m` is the least-infinitesimal (colex-minimal) monomial in the support of `p`. -/
def IsLeastInfinitesimalMonomial {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (p : MvPolynomial ι R) (m : ι →₀ ℕ) : Prop :=
  m ∈ p.support ∧ ∀ m' ∈ p.support, m' ≠ m → colexLt m m'

private theorem exists_colex_min {ι : Type*} [LinearOrder ι]
    (s : Finset (ι →₀ ℕ)) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ m' ∈ s, m' ≠ m → colexLt m m' := by
  classical
  refine Finset.induction_on s (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_ hs
  intro a t hat ih _
  by_cases ht : t.Nonempty
  · rcases ih ht with ⟨m, hm_t, hm_min⟩
    rcases colexLt_trichotomy a m with ham | rfl | hma
    · refine ⟨a, Finset.mem_insert_self a t, fun x hx hxa ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact (hxa rfl).elim
      · by_cases hxm : x = m
        · exact hxm ▸ ham
        · exact colexLt_trans ham (hm_min x hxt hxm)
    · exact (hat hm_t).elim
    · refine ⟨m, Finset.mem_insert_of_mem hm_t, fun x hx hxm ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact hma
      · exact hm_min x hxt hxm
  · rw [Finset.not_nonempty_iff_eq_empty] at ht
    subst ht
    refine ⟨a, Finset.mem_singleton_self a, fun x hx hxa ↦ ?_⟩
    exact (hxa (Finset.mem_singleton.mp hx)).elim

/-- Every nonzero multivariate polynomial has a unique least-infinitesimal monomial. -/
theorem existsUnique_isLeastInfinitesimalMonomial {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p ≠ 0) :
    ∃! m : ι →₀ ℕ, IsLeastInfinitesimalMonomial p m := by
  have hs : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  rcases exists_colex_min p.support hs with ⟨m, hm, hmin⟩
  refine ⟨m, ⟨hm, hmin⟩, fun m' ⟨hm', hmin'⟩ ↦ ?_⟩
  by_contra hne
  exact colexLt_asymm (hmin m' hm' hne) (hmin' m hm (Ne.symm hne))

/-- The least-infinitesimal (colex-minimal) monomial of `p`, or `0` if `p = 0`. -/
noncomputable def leastInfinitesimalMonomial {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (p : MvPolynomial ι R) : ι →₀ ℕ := by
  classical
  exact if hp : p = 0 then 0 else (existsUnique_isLeastInfinitesimalMonomial hp).choose

/-- The coefficient of the least-infinitesimal nonzero monomial of `p`, or `0` if `p = 0`. -/
noncomputable def leastInfinitesimalCoeff {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (p : MvPolynomial ι R) : R :=
  p.coeff (leastInfinitesimalMonomial p)

/-- Coefficient projection formula for `leastInfinitesimalCoeff`. -/
theorem leastInfinitesimalCoeff_eq_coeff {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (p : MvPolynomial ι R) :
    leastInfinitesimalCoeff p = p.coeff (leastInfinitesimalMonomial p) := by
  rfl

/-- Specification of `leastInfinitesimalMonomial` for nonzero polynomials. -/
theorem leastInfinitesimalMonomial_spec {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p ≠ 0) :
    IsLeastInfinitesimalMonomial p (leastInfinitesimalMonomial p) := by
  classical
  unfold leastInfinitesimalMonomial
  split_ifs with h
  · exact (hp h).elim
  · exact (existsUnique_isLeastInfinitesimalMonomial hp).choose_spec.1

/-- Uniqueness characterization of `leastInfinitesimalMonomial`. -/
theorem eq_leastInfinitesimalMonomial {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    {p : MvPolynomial ι R} {m : ι →₀ ℕ} (hm : IsLeastInfinitesimalMonomial p m) :
    m = leastInfinitesimalMonomial p := by
  have hp : p ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, hm.1⟩
  have hspec := leastInfinitesimalMonomial_spec hp
  exact (existsUnique_isLeastInfinitesimalMonomial hp).unique hm hspec

@[simp]
theorem leastInfinitesimalMonomial_zero {ι R : Type*} [LinearOrder ι] [CommSemiring R] :
    leastInfinitesimalMonomial (0 : MvPolynomial ι R) = 0 := by
  classical
  simp [leastInfinitesimalMonomial]

@[simp]
theorem leastInfinitesimalCoeff_zero {ι R : Type*} [LinearOrder ι] [CommSemiring R] :
    leastInfinitesimalCoeff (0 : MvPolynomial ι R) = 0 := by
  simp [leastInfinitesimalCoeff]

/-- The least-infinitesimal monomial of a nonzero polynomial lies in its support. -/
theorem leastInfinitesimalMonomial_mem_support {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p ≠ 0) :
    leastInfinitesimalMonomial p ∈ p.support :=
  (leastInfinitesimalMonomial_spec hp).1

/-- Every monomial in `p.support` is `colexLe`-above `leastInfinitesimalMonomial p`. -/
theorem leastInfinitesimalMonomial_le_of_mem_support {ι R : Type*} [LinearOrder ι]
    [CommSemiring R] {p : MvPolynomial ι R} {m : ι →₀ ℕ} (hm : m ∈ p.support) :
    colexLe (leastInfinitesimalMonomial p) m := by
  have hp : p ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, hm⟩
  by_cases h : m = leastInfinitesimalMonomial p
  · exact Or.inl h.symm
  · exact Or.inr ((leastInfinitesimalMonomial_spec hp).2 m hm h)

/-- The least-infinitesimal coefficient of a nonzero polynomial is nonzero. -/
theorem leastInfinitesimalCoeff_ne_zero {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    {p : MvPolynomial ι R} (hp : p ≠ 0) :
    leastInfinitesimalCoeff p ≠ 0 :=
  MvPolynomial.mem_support_iff.mp (leastInfinitesimalMonomial_mem_support hp)

/-- A polynomial vanishes iff its least-infinitesimal coefficient vanishes. -/
theorem leastInfinitesimalCoeff_eq_zero_iff {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (p : MvPolynomial ι R) :
    leastInfinitesimalCoeff p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    exact leastInfinitesimalCoeff_ne_zero hp h
  · rintro rfl
    exact leastInfinitesimalCoeff_zero

/-- Any monomial strictly colex-smaller than `leastInfinitesimalMonomial p` has coefficient `0`. -/
theorem coeff_eq_zero_of_colexLt_leastInfinitesimalMonomial {ι R : Type*} [LinearOrder ι]
    [CommSemiring R] {p : MvPolynomial ι R} {m : ι →₀ ℕ}
    (hm : colexLt m (leastInfinitesimalMonomial p)) :
    p.coeff m = 0 := by
  by_contra hne
  have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  rcases leastInfinitesimalMonomial_le_of_mem_support hmem with heq | hlt
  · exact colexLt_ne hm heq.symm
  · exact colexLt_asymm hlt hm

/-- The least-infinitesimal monomial of a constant polynomial is `0`. -/
theorem leastInfinitesimalMonomial_C {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (c : R) : leastInfinitesimalMonomial (C c : MvPolynomial ι R) = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · symm
    refine eq_leastInfinitesimalMonomial ⟨?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_zero_C]
      exact hc
    · intro m' hm' hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm'
      split_ifs at hm' with h
      · exact (hne h.symm).elim
      · exact (hm' rfl).elim

@[simp]
theorem leastInfinitesimalCoeff_C {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (c : R) : leastInfinitesimalCoeff (C c : MvPolynomial ι R) = c := by
  rw [leastInfinitesimalCoeff, leastInfinitesimalMonomial_C, MvPolynomial.coeff_zero_C]

/-- The least-infinitesimal monomial of a nonzero single monomial `monomial m c` is `m`. -/
theorem leastInfinitesimalMonomial_monomial {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    {m : ι →₀ ℕ} {c : R} (hc : c ≠ 0) :
    leastInfinitesimalMonomial (monomial m c) = m := by
  symm
  refine eq_leastInfinitesimalMonomial ⟨?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial]
    simpa using hc
  · intro m' hm' hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm'
    simp [hne.symm] at hm'

/-- The least-infinitesimal coefficient of a single monomial `monomial m c` is `c`. -/
theorem leastInfinitesimalCoeff_monomial {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (m : ι →₀ ℕ) (c : R) :
    leastInfinitesimalCoeff (monomial m c) = c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [leastInfinitesimalCoeff, leastInfinitesimalMonomial_monomial hc,
      MvPolynomial.coeff_monomial]
    simp

/-- The least-infinitesimal monomial of `X i` is `Finsupp.single i 1`. -/
theorem leastInfinitesimalMonomial_X {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    [Nontrivial R] (i : ι) :
    leastInfinitesimalMonomial (X i : MvPolynomial ι R) = Finsupp.single i 1 := by
  rw [MvPolynomial.X, leastInfinitesimalMonomial_monomial one_ne_zero]

@[simp]
theorem leastInfinitesimalCoeff_X {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (i : ι) :
    leastInfinitesimalCoeff (X i : MvPolynomial ι R) = 1 := by
  rw [MvPolynomial.X, leastInfinitesimalCoeff_monomial]

/-- Negation preserves the least-infinitesimal monomial. -/
theorem leastInfinitesimalMonomial_neg {ι R : Type*} [LinearOrder ι] [CommRing R]
    (p : MvPolynomial ι R) :
    leastInfinitesimalMonomial (-p) = leastInfinitesimalMonomial p := by
  by_cases hp : p = 0
  · simp [hp]
  · symm
    refine eq_leastInfinitesimalMonomial ⟨?_, ?_⟩
    · rw [MvPolynomial.support_neg]
      exact leastInfinitesimalMonomial_mem_support hp
    · intro m' hm' hne
      rw [MvPolynomial.support_neg] at hm'
      exact (leastInfinitesimalMonomial_spec hp).2 m' hm' hne

@[simp]
theorem leastInfinitesimalCoeff_neg {ι R : Type*} [LinearOrder ι] [CommRing R]
    (p : MvPolynomial ι R) :
    leastInfinitesimalCoeff (-p) = -leastInfinitesimalCoeff p := by
  rw [leastInfinitesimalCoeff, leastInfinitesimalMonomial_neg, MvPolynomial.coeff_neg,
    leastInfinitesimalCoeff]

private theorem coeff_mul_eq_of_colex_min {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (p q : MvPolynomial ι R) :
    (p * q).coeff (leastInfinitesimalMonomial p + leastInfinitesimalMonomial q) =
      leastInfinitesimalCoeff p * leastInfinitesimalCoeff q := by
  classical
  set mp := leastInfinitesimalMonomial p
  set mq := leastInfinitesimalMonomial q
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (mp, mq)]
  · rfl
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : a ∈ p.support
    · by_cases hb : b ∈ q.support
      · have hle_a := leastInfinitesimalMonomial_le_of_mem_support ha
        have hle_b := leastInfinitesimalMonomial_le_of_mem_support hb
        rcases hle_a with rfl | hlt_a
        · rcases hle_b with rfl | hlt_b
          · exact (hne rfl).elim
          · have hlt : colexLt (mp + mq) (mp + b) := (colexLt_add_left mp).mpr hlt_b
            exact (colexLt_ne hlt hab.symm).elim
        · have hlt : colexLt (mp + mq) (a + b) := colexLt_add hlt_a hle_b
          exact (colexLt_ne hlt hab.symm).elim
      · simp [MvPolynomial.notMem_support_iff.mp hb]
    · simp [MvPolynomial.notMem_support_iff.mp ha]
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

/-- Multiplicativity of `leastInfinitesimalMonomial` over a ring without zero divisors. -/
theorem leastInfinitesimalMonomial_mul {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    [NoZeroDivisors R] {p q : MvPolynomial ι R} (hp : p ≠ 0) (hq : q ≠ 0) :
    leastInfinitesimalMonomial (p * q) =
      leastInfinitesimalMonomial p + leastInfinitesimalMonomial q := by
  classical
  set mp := leastInfinitesimalMonomial p
  set mq := leastInfinitesimalMonomial q
  symm
  refine eq_leastInfinitesimalMonomial ⟨?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeff_mul_eq_of_colex_min p q]
    exact mul_ne_zero (leastInfinitesimalCoeff_ne_zero hp) (leastInfinitesimalCoeff_ne_zero hq)
  · intro m hm hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.mem_antidiagonal] at hab
    have ha : a ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm)
    have hb : b ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm)
    rcases leastInfinitesimalMonomial_le_of_mem_support ha with rfl | hlt_a
    · rcases leastInfinitesimalMonomial_le_of_mem_support hb with rfl | hlt_b
      · exact (hne hab.symm).elim
      · rw [← hab]
        exact (colexLt_add_left mp).mpr hlt_b
    · rw [← hab]
      exact colexLt_add hlt_a (leastInfinitesimalMonomial_le_of_mem_support hb)

/-- Multiplicativity of `leastInfinitesimalCoeff` over a ring without zero divisors. -/
theorem leastInfinitesimalCoeff_mul {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    [NoZeroDivisors R] (p q : MvPolynomial ι R) :
    leastInfinitesimalCoeff (p * q) =
      leastInfinitesimalCoeff p * leastInfinitesimalCoeff q := by
  by_cases hp : p = 0
  · simp [hp]
  · by_cases hq : q = 0
    · simp [hq]
    · rw [leastInfinitesimalCoeff, leastInfinitesimalMonomial_mul hp hq,
        coeff_mul_eq_of_colex_min p q]

/-- Least-infinitesimal monomial of a power `p ^ n`. -/
theorem leastInfinitesimalMonomial_pow {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    [NoZeroDivisors R] {p : MvPolynomial ι R} (hp : p ≠ 0) (n : ℕ) :
    leastInfinitesimalMonomial (p ^ n) = n • leastInfinitesimalMonomial p := by
  induction n with
  | zero =>
    simpa [pow_zero] using leastInfinitesimalMonomial_C (ι := ι) (1 : R)
  | succ n ih =>
    have hpn : p ^ n ≠ 0 := pow_ne_zero n hp
    rw [pow_succ, leastInfinitesimalMonomial_mul hpn hp, ih, succ_nsmul]

/-- Least-infinitesimal coefficient of a power `p ^ n`. -/
theorem leastInfinitesimalCoeff_pow {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    [NoZeroDivisors R] (p : MvPolynomial ι R) (n : ℕ) :
    leastInfinitesimalCoeff (p ^ n) = (leastInfinitesimalCoeff p) ^ n := by
  induction n with
  | zero =>
    simpa [pow_zero] using leastInfinitesimalCoeff_C (ι := ι) (1 : R)
  | succ n ih =>
    rw [pow_succ, leastInfinitesimalCoeff_mul, ih, pow_succ]

/-! ### Nonstandard ordered ring structure on `MvPolynomial ι R` -/

/-- Positivity in the nonstandard infinitesimal ordering on `R[ε_i]`: the least-infinitesimal
nonzero monomial coefficient is strictly positive. -/
def infinitesimalPos {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    (p : MvPolynomial ι R) : Prop :=
  0 < leastInfinitesimalCoeff p

/-- Strict order `p < q` in the nonstandard infinitesimal polynomial ring `R[ε_i]`. -/
def infinitesimalLt {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    (p q : MvPolynomial ι R) : Prop :=
  infinitesimalPos (q - p)

/-- Symbolic sign (`-1`, `0`, or `+1`) of a polynomial in the infinitesimal ordering. -/
noncomputable def infinitesimalSign {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    (p : MvPolynomial ι R) : SignType :=
  SignType.sign (leastInfinitesimalCoeff p)

/-- Sign characterization via `leastInfinitesimalCoeff`. -/
theorem infinitesimalSign_eq_sign_coeff {ι R : Type*} [LinearOrder ι] [CommRing R]
    [LinearOrder R] (p : MvPolynomial ι R) :
    infinitesimalSign p = SignType.sign (leastInfinitesimalCoeff p) := by
  rfl

/-- An infinitesimally positive polynomial is nonzero. -/
theorem infinitesimalPos_ne_zero {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    {p : MvPolynomial ι R} (hp : infinitesimalPos p) : p ≠ 0 := by
  intro h0
  subst h0
  simp [infinitesimalPos] at hp

/-- Closure of `infinitesimalPos` under addition. -/
theorem infinitesimalPos_add {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p q : MvPolynomial ι R}
    (hp : infinitesimalPos p) (hq : infinitesimalPos q) :
    infinitesimalPos (p + q) := by
  have hp0 : p ≠ 0 := infinitesimalPos_ne_zero hp
  have hq0 : q ≠ 0 := infinitesimalPos_ne_zero hq
  set mp := leastInfinitesimalMonomial p
  set mq := leastInfinitesimalMonomial q
  have coeff_add' : ∀ (a b : MvPolynomial ι R) (m : ι →₀ ℕ),
      (a + b).coeff m = a.coeff m + b.coeff m := fun a b m ↦ by
    simp
  rcases colexLt_trichotomy mp mq with hlt | heq | hgt
  · have hq_mp : q.coeff mp = 0 := coeff_eq_zero_of_colexLt_leastInfinitesimalMonomial hlt
    have hm : IsLeastInfinitesimalMonomial (p + q) mp := by
      refine ⟨?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff, coeff_add', hq_mp, add_zero]
        exact ne_of_gt hp
      · intro m' hm' hne
        rw [MvPolynomial.mem_support_iff, coeff_add'] at hm'
        by_cases hpm' : m' ∈ p.support
        · exact (leastInfinitesimalMonomial_spec hp0).2 m' hpm' hne
        · have hqm' : m' ∈ q.support := by
            rw [MvPolynomial.mem_support_iff]
            rw [MvPolynomial.notMem_support_iff.mp hpm', zero_add] at hm'
            exact hm'
          rcases leastInfinitesimalMonomial_le_of_mem_support hqm' with rfl | hmqm'
          · exact hlt
          · exact colexLt_trans hlt hmqm'
    have hcoeff : leastInfinitesimalCoeff (p + q) = leastInfinitesimalCoeff p := by
      rw [leastInfinitesimalCoeff, ← eq_leastInfinitesimalMonomial hm,
        coeff_add', hq_mp, add_zero, leastInfinitesimalCoeff]
    simpa [infinitesimalPos, hcoeff] using hp
  · have hsum_pos : 0 < p.coeff mp + q.coeff mp := by
      have hq' : 0 < q.coeff mp := by
        simpa [infinitesimalPos, leastInfinitesimalCoeff, heq] using hq
      exact add_pos hp hq'
    have hm : IsLeastInfinitesimalMonomial (p + q) mp := by
      refine ⟨?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff, coeff_add']
        exact ne_of_gt hsum_pos
      · intro m' hm' hne
        rw [MvPolynomial.mem_support_iff, coeff_add'] at hm'
        by_cases hpm' : m' ∈ p.support
        · exact (leastInfinitesimalMonomial_spec hp0).2 m' hpm' hne
        · have hqm' : m' ∈ q.support := by
            rw [MvPolynomial.mem_support_iff]
            rw [MvPolynomial.notMem_support_iff.mp hpm', zero_add] at hm'
            exact hm'
          rw [heq] at hne ⊢
          exact (leastInfinitesimalMonomial_spec hq0).2 m' hqm' hne
    have hcoeff : leastInfinitesimalCoeff (p + q) = p.coeff mp + q.coeff mp := by
      rw [leastInfinitesimalCoeff, ← eq_leastInfinitesimalMonomial hm, coeff_add']
    simpa [infinitesimalPos, hcoeff] using hsum_pos
  · have hp_mq : p.coeff mq = 0 := coeff_eq_zero_of_colexLt_leastInfinitesimalMonomial hgt
    have hm : IsLeastInfinitesimalMonomial (p + q) mq := by
      refine ⟨?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff, coeff_add', hp_mq, zero_add]
        exact ne_of_gt hq
      · intro m' hm' hne
        rw [MvPolynomial.mem_support_iff, coeff_add'] at hm'
        by_cases hqm' : m' ∈ q.support
        · exact (leastInfinitesimalMonomial_spec hq0).2 m' hqm' hne
        · have hpm' : m' ∈ p.support := by
            rw [MvPolynomial.mem_support_iff]
            rw [MvPolynomial.notMem_support_iff.mp hqm', add_zero] at hm'
            exact hm'
          rcases leastInfinitesimalMonomial_le_of_mem_support hpm' with rfl | hmpm'
          · exact hgt
          · exact colexLt_trans hgt hmpm'
    have hcoeff : leastInfinitesimalCoeff (p + q) = leastInfinitesimalCoeff q := by
      rw [leastInfinitesimalCoeff, ← eq_leastInfinitesimalMonomial hm,
        coeff_add', hp_mq, zero_add, leastInfinitesimalCoeff]
    simpa [infinitesimalPos, hcoeff] using hq

/-- Closure of `infinitesimalPos` under multiplication. -/
theorem infinitesimalPos_mul {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p q : MvPolynomial ι R}
    (hp : infinitesimalPos p) (hq : infinitesimalPos q) :
    infinitesimalPos (p * q) := by
  unfold infinitesimalPos at hp hq ⊢
  rw [leastInfinitesimalCoeff_mul]
  exact mul_pos hp hq

/-- Irreflexivity of `infinitesimalLt`. -/
theorem infinitesimalLt_irrefl {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    (p : MvPolynomial ι R) : ¬ infinitesimalLt p p := by
  simp [infinitesimalLt, infinitesimalPos]

/-- Transitivity of `infinitesimalLt`. -/
theorem infinitesimalLt_trans {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p q r : MvPolynomial ι R}
    (hpq : infinitesimalLt p q) (hqr : infinitesimalLt q r) :
    infinitesimalLt p r := by
  have h : r - p = (q - p) + (r - q) := by ring
  unfold infinitesimalLt at hpq hqr ⊢
  rw [h]
  exact infinitesimalPos_add hpq hqr

/-- Trichotomy of `infinitesimalLt`. -/
theorem infinitesimalLt_trichotomy {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (p q : MvPolynomial ι R) :
    infinitesimalLt p q ∨ p = q ∨ infinitesimalLt q p := by
  rcases lt_trichotomy (0 : R) (leastInfinitesimalCoeff (q - p)) with hlt | heq | hgt
  · exact Or.inl hlt
  · right; left
    have hqp : q - p = 0 := (leastInfinitesimalCoeff_eq_zero_iff (q - p)).mp heq.symm
    exact (sub_eq_zero.mp hqp).symm
  · right; right
    unfold infinitesimalLt infinitesimalPos
    have hneg : p - q = -(q - p) := by ring
    rw [hneg, leastInfinitesimalCoeff_neg]
    exact neg_pos.mpr hgt

/-- Translation invariance of `infinitesimalLt`. -/
theorem infinitesimalLt_add_right {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    {p q : MvPolynomial ι R} (r : MvPolynomial ι R) (h : infinitesimalLt p q) :
    infinitesimalLt (p + r) (q + r) := by
  unfold infinitesimalLt at h ⊢
  have heq : (q + r) - (p + r) = q - p := by ring
  rwa [heq]

/-- Compatibility of `infinitesimalLt` with multiplication by positive elements. -/
theorem infinitesimalLt_mul_of_pos {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p q r : MvPolynomial ι R}
    (hpq : infinitesimalLt p q) (hr : infinitesimalPos r) :
    infinitesimalLt (p * r) (q * r) := by
  unfold infinitesimalLt at hpq ⊢
  have heq : q * r - p * r = (q - p) * r := by ring
  rw [heq]
  exact infinitesimalPos_mul hpq hr

/-- Nonstandard positivity axiom: every infinitesimal satisfies `0 < ε_i` (`main.tex:95`). -/
theorem infinitesimalPos_X {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (i : ι) :
    infinitesimalPos (X i : MvPolynomial ι R) := by
  simp [infinitesimalPos]

/-- Nonstandard infinitesimal axiom: for every `n : ℕ`, `n · ε_i < 1` (`main.tex:95`). -/
theorem infinitesimalLt_nat_mul_X_one {ι R : Type*} [LinearOrder ι] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (i : ι) (n : ℕ) :
    infinitesimalLt (C (n : R) * X i : MvPolynomial ι R) 1 := by
  unfold infinitesimalLt infinitesimalPos
  have h1 : ((1 : MvPolynomial ι R)).coeff 0 = 1 := by
    simp
  have hx : ((X i : MvPolynomial ι R)).coeff 0 = 0 := by
    have hne : (Finsupp.single i 1 : ι →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    rw [MvPolynomial.coeff_X]
    simp [hne]
  have hm : IsLeastInfinitesimalMonomial (1 - C (n : R) * X i : MvPolynomial ι R) 0 := by
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, h1, MvPolynomial.coeff_C_mul, hx]
      simp
    · intro m' _ hne
      exact (colexLt_zero_iff m').mpr hne
  have hcoeff : leastInfinitesimalCoeff (1 - C (n : R) * X i : MvPolynomial ι R) = 1 := by
    rw [leastInfinitesimalCoeff, ← eq_leastInfinitesimalMonomial hm,
      MvPolynomial.coeff_sub, h1, MvPolynomial.coeff_C_mul, hx]
    simp
  rw [hcoeff]
  exact zero_lt_one

/-- Nonstandard infinitesimal axiom over an ordered field: `0 < ε_i < 1 / n` for all `n > 0`
(`main.tex:95`). -/
theorem infinitesimalLt_X_inv_nat {ι K : Type*} [LinearOrder ι] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (i : ι) {n : ℕ} (hn : 0 < n) :
    infinitesimalLt (X i : MvPolynomial ι K) (C ((n : K)⁻¹)) := by
  have hn_pos : (0 : K) < (n : K) := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : K) < (n : K)⁻¹ := inv_pos.mpr hn_pos
  have hmul := infinitesimalLt_mul_of_pos (infinitesimalLt_nat_mul_X_one (R := K) i n)
    (show infinitesimalPos (C ((n : K)⁻¹) : MvPolynomial ι K) by
      simpa [infinitesimalPos] using hinv_pos)
  have hlhs : (C (n : K) * X i : MvPolynomial ι K) * C ((n : K)⁻¹) = X i := by
    calc (C (n : K) * X i : MvPolynomial ι K) * C ((n : K)⁻¹)
        = C ((n : K) * (n : K)⁻¹) * X i := by rw [map_mul]; ring
      _ = C 1 * X i := by rw [mul_inv_cancel₀ (ne_of_gt hn_pos)]
      _ = X i := by simp
  rw [hlhs, one_mul] at hmul
  exact hmul

/-- Nonstandard hierarchy axiom: `ε_j < ε_i^p` for all `i < j` and `p : ℕ` (`main.tex:97, 158`,
in particular `ε_{i+1} < ε_i^p`). -/
theorem infinitesimalLt_X_of_lt {ι R : Type*} [LinearOrder ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {i j : ι} (hij : i < j) (p : ℕ) :
    infinitesimalLt (X j : MvPolynomial ι R) ((X i : MvPolynomial ι R) ^ p) := by
  unfold infinitesimalLt infinitesimalPos
  set m1 : ι →₀ ℕ := p • Finsupp.single i 1
  set m2 : ι →₀ ℕ := Finsupp.single j 1
  have hlt : colexLt m1 m2 := colexLt_single_of_lt hij p
  have hxp : (X i : MvPolynomial ι R) ^ p = monomial m1 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
    simp [m1, Finsupp.smul_single]
  have hxj : (X j : MvPolynomial ι R) = monomial m2 1 := rfl
  have hne : m2 ≠ m1 := (colexLt_ne hlt).symm
  have hm : IsLeastInfinitesimalMonomial
      ((X i : MvPolynomial ι R) ^ p - X j : MvPolynomial ι R) m1 := by
    refine ⟨?_, ?_⟩
    · rw [hxp, hxj, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp [hne]
    · intro m' hm' hm'ne
      rw [hxp, hxj, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hm'
      simp only [hm'ne.symm, ↓reduceIte, zero_sub] at hm'
      by_cases hm2 : m2 = m'
      · exact hm2 ▸ hlt
      · simp [hm2] at hm'
  have hcoeff : leastInfinitesimalCoeff
      ((X i : MvPolynomial ι R) ^ p - X j : MvPolynomial ι R) = 1 := by
    rw [leastInfinitesimalCoeff, ← eq_leastInfinitesimalMonomial hm, hxp, hxj,
      MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [hne]
  rw [hcoeff]
  exact zero_lt_one

/-! ### Prefix truncation and early-stopping stability -/

/-- Prefix truncation `R[ε₁, …, ε_m] →ₐ[R] R[ε₁, …, ε_k]` (`k ≤ m`) setting `ε_j = 0`
for `j ≥ k`. -/
noncomputable def truncFin {R : Type*} [CommSemiring R] {k m : ℕ} (_hk : k ≤ m) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin k) R :=
  MvPolynomial.aeval fun j : Fin m ↦ if h : j.val < k then X ⟨j.val, h⟩ else 0

/-- Prefix truncation `R[ε₁, ε₂, …] →ₐ[R] R[ε₁, …, ε_k]` setting `ε_j = 0` for `j ≥ k`. -/
noncomputable def truncNat {R : Type*} [CommSemiring R] (k : ℕ) :
    MvPolynomial ℕ R →ₐ[R] MvPolynomial (Fin k) R :=
  MvPolynomial.aeval fun j : ℕ ↦ if h : j < k then X ⟨j, h⟩ else 0

/-- `truncFin` maps `X j` (`j < k`) to the corresponding variable in `Fin k`. -/
theorem truncFin_X_of_lt {R : Type*} [CommSemiring R] {k m : ℕ} (hk : k ≤ m)
    {j : Fin m} (hj : j.val < k) :
    truncFin hk (X j : MvPolynomial (Fin m) R) = X ⟨j.val, hj⟩ := by
  simp [truncFin, hj]

/-- `truncFin` maps `X j` (`k ≤ j`) to `0`. -/
theorem truncFin_X_of_ge {R : Type*} [CommSemiring R] {k m : ℕ} (hk : k ≤ m)
    {j : Fin m} (hj : k ≤ j.val) :
    truncFin hk (X j : MvPolynomial (Fin m) R) = 0 := by
  simp [truncFin, not_lt_of_ge hj]

private theorem truncFin_monomial {R : Type*} [CommSemiring R] {k m : ℕ} (hk : k ≤ m)
    (d : Fin m →₀ ℕ) (c : R) :
    truncFin hk (monomial d c) =
      if ∀ j : Fin m, k ≤ j.val → d j = 0 then
        monomial (d.comapDomain (Fin.castLE hk) (Fin.castLE_injective hk).injOn) c
      else 0 := by
  classical
  rw [truncFin, MvPolynomial.aeval_monomial]
  split_ifs with htail
  · have hprod :
        d.prod (fun (j : Fin m) n ↦ (if h : j.val < k then (X ⟨j.val, h⟩ : MvPolynomial (Fin k) R)
          else 0) ^ n) =
        (d.comapDomain (Fin.castLE hk) (Fin.castLE_injective hk).injOn).prod
          (fun (i : Fin k) n ↦ (X i : MvPolynomial (Fin k) R) ^ n) := by
      rw [Finsupp.prod, Finsupp.prod]
      refine Finset.prod_bij (fun (j : Fin m) hj ↦
          ⟨j.val, by
            by_contra hnot
            exact (Finsupp.mem_support_iff.mp hj) (htail j (le_of_not_gt hnot))⟩)
        ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
        exact Finsupp.mem_support_iff.mp hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        refine ⟨Fin.castLE hk i, ?_, Fin.ext rfl⟩
        rw [Finsupp.mem_support_iff] at hi ⊢
        simpa [Finsupp.comapDomain_apply] using hi
      · intro j hj
        have hlt : j.val < k := by
          by_contra hnot
          exact (Finsupp.mem_support_iff.mp hj) (htail j (le_of_not_gt hnot))
        simp [hlt, Finsupp.comapDomain_apply]
    rw [hprod, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
  · push Not at htail
    rcases htail with ⟨j, hjk, hdj⟩
    have hzero :
        d.prod (fun (r : Fin m) n ↦ (if h : r.val < k then (X ⟨r.val, h⟩ : MvPolynomial (Fin k) R)
          else 0) ^ n) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdj) ?_
      simp [not_lt_of_ge hjk, zero_pow hdj]
    rw [hzero, mul_zero]

/-- Coefficients of `truncFin hk p` agree with the corresponding coefficients of `p` on
exponents supported in `Fin k`. -/
theorem coeff_truncFin {R : Type*} [CommSemiring R] {k m : ℕ} (hk : k ≤ m)
    (p : MvPolynomial (Fin m) R) (a : Fin k →₀ ℕ) :
    (truncFin hk p).coeff a = p.coeff (Finsupp.mapDomain (Fin.castLE hk) a) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [truncFin_monomial]
    split_ifs with htail
    · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff :
          d.comapDomain (Fin.castLE hk) (Fin.castLE_injective hk).injOn = a ↔
            d = Finsupp.mapDomain (Fin.castLE hk) a := by
        constructor
        · intro h
          ext j
          by_cases hj : j.val < k
          · have hja : d j = a ⟨j.val, hj⟩ := by
              have := congrArg (fun f ↦ f ⟨j.val, hj⟩) h
              simpa [Finsupp.comapDomain_apply] using this
            have hcast : j = Fin.castLE hk ⟨j.val, hj⟩ := Fin.ext rfl
            rw [hja]
            conv_rhs => rw [hcast, Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hk)]
          · rw [htail j (le_of_not_gt hj)]
            symm
            refine Finsupp.mapDomain_of_notMem_range a j ?_
            rintro ⟨i, rfl⟩
            exact hj i.isLt
        · rintro rfl
          ext i
          rw [Finsupp.comapDomain_apply,
            Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hk)]
      by_cases heq : d = Finsupp.mapDomain (Fin.castLE hk) a
      · have hcom : d.comapDomain (Fin.castLE hk) (Fin.castLE_injective hk).injOn = a :=
          hiff.mpr heq
        rw [hcom]
        simp [heq]
      · have hcom : d.comapDomain (Fin.castLE hk) (Fin.castLE_injective hk).injOn ≠ a :=
          mt hiff.mp heq
        simp only [hcom, heq, ↓reduceIte]
    · have hne : d ≠ Finsupp.mapDomain (Fin.castLE hk) a := by
        rintro rfl
        apply htail
        intro j hjk
        refine Finsupp.mapDomain_of_notMem_range a j ?_
        rintro ⟨i, rfl⟩
        exact not_lt_of_ge hjk i.isLt
      simp [MvPolynomial.coeff_monomial, hne]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]

/-- **Prefix stability (early-stopping monomial theorem)**: if the `k`-variable prefix truncation
`truncFin hk p` is nonzero, then `p` is nonzero and its least-infinitesimal monomial is the
exact image of the least-infinitesimal monomial of `truncFin hk p` (`main.tex:158–170`). -/
theorem leastInfinitesimalMonomial_eq_mapDomain_of_truncFin_ne_zero {R : Type*} [CommSemiring R]
    {k m : ℕ} (hk : k ≤ m) {p : MvPolynomial (Fin m) R} (hpk : truncFin hk p ≠ 0) :
    leastInfinitesimalMonomial p =
      Finsupp.mapDomain (Fin.castLE hk) (leastInfinitesimalMonomial (truncFin hk p)) := by
  set a₀ := leastInfinitesimalMonomial (truncFin hk p)
  set m₀ := Finsupp.mapDomain (Fin.castLE hk) a₀
  have hcast_strict : StrictMono (Fin.castLE hk) := fun _ _ h ↦ h
  have hm₀_tail : ∀ j : Fin m, k ≤ j.val → m₀ j = 0 := by
    intro j hj
    refine Finsupp.mapDomain_of_notMem_range a₀ j ?_
    rintro ⟨i, rfl⟩
    exact not_lt_of_ge hj i.isLt
  symm
  refine eq_leastInfinitesimalMonomial ⟨?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, ← coeff_truncFin hk p a₀]
    exact leastInfinitesimalCoeff_ne_zero hpk
  · intro m' hm' hne
    by_cases htail : ∀ j : Fin m, k ≤ j.val → m' j = 0
    · let a' : Fin k →₀ ℕ := m'.comapDomain (Fin.castLE hk) (Fin.castLE_injective hk).injOn
      have hm'_eq : m' = Finsupp.mapDomain (Fin.castLE hk) a' := by
        ext j
        by_cases hj : j.val < k
        · have hcast : j = Fin.castLE hk ⟨j.val, hj⟩ := Fin.ext rfl
          conv_rhs => rw [hcast, Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hk)]
          simp [a', Finsupp.comapDomain_apply]
        · rw [htail j (le_of_not_gt hj)]
          symm
          refine Finsupp.mapDomain_of_notMem_range a' j ?_
          rintro ⟨i, rfl⟩
          exact hj i.isLt
      have ha'_mem : a' ∈ (truncFin hk p).support := by
        rw [MvPolynomial.mem_support_iff, coeff_truncFin hk p a', ← hm'_eq]
        exact MvPolynomial.mem_support_iff.mp hm'
      have ha'_ne : a' ≠ a₀ := by
        intro h
        exact hne (hm'_eq.trans (congrArg _ h))
      rw [hm'_eq]
      exact (colexLt_mapDomain_iff hcast_strict a₀ a').mpr
        ((leastInfinitesimalMonomial_spec hpk).2 a' ha'_mem ha'_ne)
    · push Not at htail
      exact colexLt_of_tail_zero_of_tail_ne_zero
        (P := fun j : Fin m ↦ k ≤ j.val) (fun _ _ hx hxy ↦ le_trans hx hxy) hm₀_tail htail

/-- **Prefix stability (early-stopping coefficient theorem)**: if `truncFin hk p ≠ 0`, then
`p` has the exact same least-infinitesimal coefficient as `truncFin hk p`. -/
theorem leastInfinitesimalCoeff_eq_of_truncFin_ne_zero {R : Type*} [CommSemiring R]
    {k m : ℕ} (hk : k ≤ m) {p : MvPolynomial (Fin m) R} (hpk : truncFin hk p ≠ 0) :
    leastInfinitesimalCoeff p = leastInfinitesimalCoeff (truncFin hk p) := by
  rw [leastInfinitesimalCoeff, leastInfinitesimalMonomial_eq_mapDomain_of_truncFin_ne_zero hk hpk,
    ← coeff_truncFin hk p, leastInfinitesimalCoeff]

/-- **Prefix stability (early-stopping sign theorem)**: if `truncFin hk p ≠ 0`, then `p` has
the exact same infinitesimal sign as `truncFin hk p` (`main.tex:158–170`). -/
theorem infinitesimalSign_eq_of_truncFin_ne_zero {R : Type*} [CommRing R] [LinearOrder R]
    {k m : ℕ} (hk : k ≤ m) {p : MvPolynomial (Fin m) R} (hpk : truncFin hk p ≠ 0) :
    infinitesimalSign p = infinitesimalSign (truncFin hk p) := by
  simp only [infinitesimalSign, leastInfinitesimalCoeff_eq_of_truncFin_ne_zero hk hpk]

private theorem truncNat_monomial_of_tail_zero {R : Type*} [CommSemiring R] (k : ℕ)
    (d : ℕ →₀ ℕ) (c : R) (htail : ∀ j : ℕ, k ≤ j → d j = 0) :
    truncNat k (monomial d c) =
      monomial (d.comapDomain Fin.val Fin.val_injective.injOn) c := by
  classical
  rw [truncNat, MvPolynomial.aeval_monomial]
  have hprod :
      d.prod (fun (j : ℕ) n ↦ (if h : j < k then (X ⟨j, h⟩ : MvPolynomial (Fin k) R)
        else 0) ^ n) =
      (d.comapDomain Fin.val Fin.val_injective.injOn).prod
        (fun (i : Fin k) n ↦ (X i : MvPolynomial (Fin k) R) ^ n) := by
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_bij (fun (j : ℕ) hj ↦
        ⟨j, by
          by_contra hnot
          exact (Finsupp.mem_support_iff.mp hj) (htail j (le_of_not_gt hnot))⟩)
      ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
      exact Finsupp.mem_support_iff.mp hj
    · intro j₁ _ j₂ _ h
      exact by simpa using congrArg Fin.val h
    · intro i hi
      refine ⟨i.val, ?_, Fin.ext rfl⟩
      rw [Finsupp.mem_support_iff] at hi ⊢
      simpa [Finsupp.comapDomain_apply] using hi
    · intro j hj
      have hlt : j < k := by
        by_contra hnot
        exact (Finsupp.mem_support_iff.mp hj) (htail j (le_of_not_gt hnot))
      simp [hlt, Finsupp.comapDomain_apply]
  rw [hprod, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]

private theorem truncNat_monomial_of_tail_ne_zero {R : Type*} [CommSemiring R] (k : ℕ)
    (d : ℕ →₀ ℕ) (c : R) (htail : ∃ j : ℕ, k ≤ j ∧ d j ≠ 0) :
    truncNat k (monomial d c) = 0 := by
  classical
  rw [truncNat, MvPolynomial.aeval_monomial]
  rcases htail with ⟨j, hjk, hdj⟩
  have hzero :
      d.prod (fun (r : ℕ) n ↦ (if h : r < k then (X ⟨r, h⟩ : MvPolynomial (Fin k) R)
        else 0) ^ n) = 0 := by
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdj) ?_
    simp [not_lt_of_ge hjk, zero_pow hdj]
  rw [hzero, mul_zero]

/-- Coefficients of `truncNat k p` match coefficients of `p` on exponents supported in `Fin k`. -/
theorem coeff_truncNat {R : Type*} [CommSemiring R] (k : ℕ) (p : MvPolynomial ℕ R)
    (a : Fin k →₀ ℕ) :
    (truncNat k p).coeff a = p.coeff (Finsupp.mapDomain Fin.val a) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    by_cases htail : ∀ j : ℕ, k ≤ j → d j = 0
    · rw [truncNat_monomial_of_tail_zero k d c htail,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff :
          d.comapDomain Fin.val Fin.val_injective.injOn = a ↔
            d = Finsupp.mapDomain Fin.val a := by
        constructor
        · intro h
          ext j
          by_cases hj : j < k
          · have hja : d j = a ⟨j, hj⟩ := by
              have := congrArg (fun f ↦ f ⟨j, hj⟩) h
              simpa [Finsupp.comapDomain_apply] using this
            have hcast : j = (⟨j, hj⟩ : Fin k).val := rfl
            rw [hja]
            conv_rhs => rw [hcast, Finsupp.mapDomain_apply_of_injective Fin.val_injective]
          · rw [htail j (le_of_not_gt hj)]
            symm
            refine Finsupp.mapDomain_of_notMem_range a j ?_
            rintro ⟨i, rfl⟩
            exact hj i.isLt
        · rintro rfl
          ext i
          rw [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective Fin.val_injective]
      by_cases heq : d = Finsupp.mapDomain Fin.val a
      · have hcom : d.comapDomain Fin.val Fin.val_injective.injOn = a := hiff.mpr heq
        rw [hcom]
        simp [heq]
      · have hcom : d.comapDomain Fin.val Fin.val_injective.injOn ≠ a := mt hiff.mp heq
        simp only [hcom, heq, ↓reduceIte]
    · push Not at htail
      rw [truncNat_monomial_of_tail_ne_zero k d c htail]
      have hne : d ≠ Finsupp.mapDomain Fin.val a := by
        rintro rfl
        rcases htail with ⟨j, hjk, hdj⟩
        apply hdj
        refine Finsupp.mapDomain_of_notMem_range a j ?_
        rintro ⟨i, rfl⟩
        exact not_lt_of_ge hjk i.isLt
      simp [MvPolynomial.coeff_monomial, hne]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]

/-- Infinite-infinitesimal prefix stability: if `truncNat k p ≠ 0`, then `p` in
`R[ε₁, ε₂, …]` has the exact same least-infinitesimal coefficient as `truncNat k p`. -/
theorem leastInfinitesimalCoeff_eq_of_truncNat_ne_zero {R : Type*} [CommSemiring R]
    (k : ℕ) {p : MvPolynomial ℕ R} (hpk : truncNat k p ≠ 0) :
    leastInfinitesimalCoeff p = leastInfinitesimalCoeff (truncNat k p) := by
  set a₀ := leastInfinitesimalMonomial (truncNat k p)
  set m₀ := Finsupp.mapDomain Fin.val a₀
  have hval_strict : StrictMono (Fin.val : Fin k → ℕ) := fun _ _ h ↦ h
  have hm₀_tail : ∀ j : ℕ, k ≤ j → m₀ j = 0 := by
    intro j hj
    refine Finsupp.mapDomain_of_notMem_range a₀ j ?_
    rintro ⟨i, rfl⟩
    exact not_lt_of_ge hj i.isLt
  have hmon : leastInfinitesimalMonomial p = m₀ := by
    symm
    refine eq_leastInfinitesimalMonomial ⟨?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, ← coeff_truncNat k p a₀]
      exact leastInfinitesimalCoeff_ne_zero hpk
    · intro m' hm' hne
      by_cases htail : ∀ j : ℕ, k ≤ j → m' j = 0
      · let a' : Fin k →₀ ℕ := m'.comapDomain Fin.val Fin.val_injective.injOn
        have hm'_eq : m' = Finsupp.mapDomain Fin.val a' := by
          ext j
          by_cases hj : j < k
          · have hcast : j = (⟨j, hj⟩ : Fin k).val := rfl
            conv_rhs => rw [hcast, Finsupp.mapDomain_apply_of_injective Fin.val_injective]
            simp [a', Finsupp.comapDomain_apply]
          · rw [htail j (le_of_not_gt hj)]
            symm
            refine Finsupp.mapDomain_of_notMem_range a' j ?_
            rintro ⟨i, rfl⟩
            exact hj i.isLt
        have ha'_mem : a' ∈ (truncNat k p).support := by
          rw [MvPolynomial.mem_support_iff, coeff_truncNat k p a', ← hm'_eq]
          exact MvPolynomial.mem_support_iff.mp hm'
        have ha'_ne : a' ≠ a₀ := by
          intro h
          exact hne (hm'_eq.trans (congrArg _ h))
        rw [hm'_eq]
        exact (colexLt_mapDomain_iff hval_strict a₀ a').mpr
          ((leastInfinitesimalMonomial_spec hpk).2 a' ha'_mem ha'_ne)
      · push Not at htail
        exact colexLt_of_tail_zero_of_tail_ne_zero
          (P := fun j : ℕ ↦ k ≤ j) (fun _ _ hx hxy ↦ le_trans hx hxy) hm₀_tail htail
  rw [leastInfinitesimalCoeff, hmon, ← coeff_truncNat k p a₀, leastInfinitesimalCoeff]

/-- Infinite-infinitesimal prefix sign stability (`main.tex:158–170`). -/
theorem infinitesimalSign_eq_of_truncNat_ne_zero {R : Type*} [CommRing R] [LinearOrder R]
    (k : ℕ) {p : MvPolynomial ℕ R} (hpk : truncNat k p ≠ 0) :
    infinitesimalSign p = infinitesimalSign (truncNat k p) := by
  simp only [infinitesimalSign, leastInfinitesimalCoeff_eq_of_truncNat_ne_zero k hpk]

/-! ### Base-`M` specialization and real-analytic sign realization -/

/-- Base-`M` weight `∑ i, a i * M^i` of an exponent tuple `a : Fin k →₀ ℕ`. On exponents whose
entries are all `< M`, `baseWeight M` is a strict order embedding of `colexLt` into `<` on `ℕ`. -/
def baseWeight {k : ℕ} (M : ℕ) (a : Fin k →₀ ℕ) : ℕ :=
  ∑ i : Fin k, a i * M ^ (i : ℕ)

private theorem sum_lt_pow_of_lt {k M : ℕ} (f : Fin k → ℕ)
    (hf : ∀ i : Fin k, f i < M) (j : ℕ) (hj : j ≤ k) :
    ∑ i : Fin k, (if i.val < j then f i * M ^ (i : ℕ) else 0) < M ^ j := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hj_lt : j < k := hj
    let jFin : Fin k := ⟨j, hj_lt⟩
    have hsplit :
        (∑ i : Fin k, if i.val < j + 1 then f i * M ^ (i : ℕ) else 0) =
          (∑ i : Fin k, if i.val < j then f i * M ^ (i : ℕ) else 0) + f jFin * M ^ j := by
      have hpoint : ∀ i : Fin k,
          (if i.val < j + 1 then f i * M ^ (i : ℕ) else 0) =
            (if i.val < j then f i * M ^ (i : ℕ) else 0) +
              (if i = jFin then f i * M ^ (i : ℕ) else 0) := by
        intro i
        by_cases hij : i.val < j
        · have hne : i ≠ jFin := fun h ↦ (ne_of_lt hij) (congrArg Fin.val h)
          have hlt : i.val < j + 1 := Nat.lt_succ_of_lt hij
          simp [hij, hlt, hne]
        · by_cases heq : i = jFin
          · subst heq
            simp [jFin]
          · have hgt : ¬ i.val < j + 1 := by
              intro hlt
              have : i.val = j := by omega
              exact heq (Fin.ext this)
            simp [hij, hgt, heq]
      calc (∑ i : Fin k, if i.val < j + 1 then f i * M ^ (i : ℕ) else 0)
          = ∑ i : Fin k, ((if i.val < j then f i * M ^ (i : ℕ) else 0) +
              (if i = jFin then f i * M ^ (i : ℕ) else 0)) :=
            Finset.sum_congr rfl fun i _ ↦ hpoint i
        _ = (∑ i : Fin k, if i.val < j then f i * M ^ (i : ℕ) else 0) +
              (∑ i : Fin k, if i = jFin then f i * M ^ (i : ℕ) else 0) :=
            Finset.sum_add_distrib
        _ = (∑ i : Fin k, if i.val < j then f i * M ^ (i : ℕ) else 0) + f jFin * M ^ j := by
            simp [jFin]
    rw [hsplit]
    have hih := ih (Nat.le_of_succ_le hj)
    have hfj : f jFin + 1 ≤ M := hf jFin
    calc (∑ i : Fin k, if i.val < j then f i * M ^ (i : ℕ) else 0) + f jFin * M ^ j
        < M ^ j + f jFin * M ^ j := Nat.add_lt_add_right hih _
      _ = (f jFin + 1) * M ^ j := by ring
      _ ≤ M * M ^ j := Nat.mul_le_mul_right _ hfj
      _ = M ^ (j + 1) := by rw [pow_succ']

/-- `baseWeight M` strictly preserves `colexLt` on exponent tuples bounded entrywise by `M`. -/
theorem baseWeight_lt_of_colexLt {k M : ℕ} {a b : Fin k →₀ ℕ}
    (ha : ∀ i : Fin k, a i < M) (hab : colexLt a b) :
    baseWeight M a < baseWeight M b := by
  rcases hab with ⟨m, hm, htail⟩
  have hsplit : ∀ c : Fin k →₀ ℕ,
      baseWeight M c =
        (∑ i : Fin k, if i.val < m.val then c i * M ^ (i : ℕ) else 0) +
          c m * M ^ (m : ℕ) +
          (∑ i : Fin k, if m.val < i.val then c i * M ^ (i : ℕ) else 0) := by
    intro c
    unfold baseWeight
    have hpoint : ∀ i : Fin k,
        c i * M ^ (i : ℕ) =
          (if i.val < m.val then c i * M ^ (i : ℕ) else 0) +
            (if i = m then c i * M ^ (i : ℕ) else 0) +
            (if m.val < i.val then c i * M ^ (i : ℕ) else 0) := by
      intro i
      rcases lt_trichotomy i.val m.val with hlt | heq | hgt
      · have hne : i ≠ m := fun h ↦ ne_of_lt hlt (congrArg Fin.val h)
        simp [hlt, hne, not_lt_of_gt hlt]
      · have him : i = m := Fin.ext heq
        subst him
        simp
      · have hne : i ≠ m := fun h ↦ ne_of_gt hgt (congrArg Fin.val h)
        simp [hgt, hne, not_lt_of_gt hgt]
    calc (∑ i : Fin k, c i * M ^ (i : ℕ))
        = ∑ i : Fin k, ((if i.val < m.val then c i * M ^ (i : ℕ) else 0) +
            (if i = m then c i * M ^ (i : ℕ) else 0) +
            (if m.val < i.val then c i * M ^ (i : ℕ) else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ hpoint i
      _ = (∑ i : Fin k, if i.val < m.val then c i * M ^ (i : ℕ) else 0) +
            (∑ i : Fin k, if i = m then c i * M ^ (i : ℕ) else 0) +
            (∑ i : Fin k, if m.val < i.val then c i * M ^ (i : ℕ) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ i : Fin k, if i.val < m.val then c i * M ^ (i : ℕ) else 0) +
            c m * M ^ (m : ℕ) +
            (∑ i : Fin k, if m.val < i.val then c i * M ^ (i : ℕ) else 0) := by
          simp
  rw [hsplit a, hsplit b]
  have htail_eq :
      (∑ i : Fin k, if m.val < i.val then a i * M ^ (i : ℕ) else 0) =
        (∑ i : Fin k, if m.val < i.val then b i * M ^ (i : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hlt
    · rw [htail i hlt]
    · rfl
  rw [htail_eq]
  have hlow_a :
      (∑ i : Fin k, if i.val < m.val then a i * M ^ (i : ℕ) else 0) < M ^ (m : ℕ) :=
    sum_lt_pow_of_lt a ha m.val (le_of_lt m.isLt)
  have ham : a m + 1 ≤ b m := hm
  have h1 :
      (∑ i : Fin k, if i.val < m.val then a i * M ^ (i : ℕ) else 0) + a m * M ^ (m : ℕ) <
        b m * M ^ (m : ℕ) := by
    calc (∑ i : Fin k, if i.val < m.val then a i * M ^ (i : ℕ) else 0) + a m * M ^ (m : ℕ)
        < M ^ (m : ℕ) + a m * M ^ (m : ℕ) := Nat.add_lt_add_right hlow_a _
      _ = (a m + 1) * M ^ (m : ℕ) := by ring
      _ ≤ b m * M ^ (m : ℕ) := Nat.mul_le_mul_right _ ham
  have h2 :
      (∑ i : Fin k, if i.val < m.val then a i * M ^ (i : ℕ) else 0) + a m * M ^ (m : ℕ) <
        (∑ i : Fin k, if i.val < m.val then b i * M ^ (i : ℕ) else 0) + b m * M ^ (m : ℕ) :=
    lt_of_lt_of_le h1 (Nat.le_add_left _ _)
  exact Nat.add_lt_add_right h2 _

/-- Equivalence of `baseWeight M a < baseWeight M b` and `colexLt a b` on bounded exponents. -/
theorem baseWeight_lt_iff_colexLt {k M : ℕ} {a b : Fin k →₀ ℕ}
    (ha : ∀ i : Fin k, a i < M) (hb : ∀ i : Fin k, b i < M) :
    baseWeight M a < baseWeight M b ↔ colexLt a b := by
  constructor
  · intro hlt
    rcases colexLt_trichotomy a b with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (baseWeight_lt_of_colexLt hb h)).elim
  · exact baseWeight_lt_of_colexLt ha

/-- Real evaluation of `p ∈ ℝ[ε₁, …, ε_k]` along the curve `t ↦ (t, t^M, …, t^(M^(k-1)))`. -/
noncomputable def realPerturbEval {k : ℕ} (M : ℕ) (p : MvPolynomial (Fin k) ℝ) (t : ℝ) : ℝ :=
  MvPolynomial.eval (fun i : Fin k ↦ t ^ (M ^ (i : ℕ))) p

/-- Evaluation formula for `realPerturbEval`. -/
theorem realPerturbEval_apply {k : ℕ} (M : ℕ) (p : MvPolynomial (Fin k) ℝ) (t : ℝ) :
    realPerturbEval M p t = MvPolynomial.eval (fun i : Fin k ↦ t ^ (M ^ (i : ℕ))) p := by
  rfl

/-- Expansion of `realPerturbEval M p t` as a sum over monomials weighted by `baseWeight M`. -/
theorem realPerturbEval_eq_sum {k : ℕ} (M : ℕ) (p : MvPolynomial (Fin k) ℝ) (t : ℝ) :
    realPerturbEval M p t = ∑ m ∈ p.support, p.coeff m * t ^ (baseWeight M m) := by
  unfold realPerturbEval baseWeight
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  calc (∏ i : Fin k, (t ^ M ^ (i : ℕ)) ^ m i)
      = ∏ i : Fin k, t ^ (m i * M ^ (i : ℕ)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← pow_mul, mul_comm]
    _ = t ^ (∑ i : Fin k, m i * M ^ (i : ℕ)) := Finset.prod_pow_eq_pow_sum _ _ _

/-- Additivity of `realPerturbEval`. -/
theorem realPerturbEval_add {k : ℕ} (M : ℕ) (p q : MvPolynomial (Fin k) ℝ) (t : ℝ) :
    realPerturbEval M (p + q) t = realPerturbEval M p t + realPerturbEval M q t :=
  map_add _ p q

/-- Multiplicativity of `realPerturbEval`. -/
theorem realPerturbEval_mul {k : ℕ} (M : ℕ) (p q : MvPolynomial (Fin k) ℝ) (t : ℝ) :
    realPerturbEval M (p * q) t = realPerturbEval M p t * realPerturbEval M q t :=
  map_mul _ p q

/-- Every entry of a monomial in `p.support` is strictly below any `M > p.totalDegree`. -/
theorem entry_lt_of_mem_support_of_totalDegree_lt {k M : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin k) R} {m : Fin k →₀ ℕ} (hm : m ∈ p.support)
    (hM : p.totalDegree < M) (i : Fin k) : m i < M := by
  have hle : m i ≤ m.sum (fun _ n ↦ n) := by
    by_cases hi : i ∈ m.support
    · exact Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Nat.zero_le _
  have hdeg : m.sum (fun _ n ↦ n) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
  exact lt_of_le_of_lt (le_trans hle hdeg) hM

private theorem tendsto_finset_sum_zero {α : Type*} {l : Filter ℝ} (s : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∑ a ∈ s, f a t) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using tendsto_const_nhds (x := (0 : ℝ))
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert hat] using ha.add ht

/-- Factorization of `realPerturbEval M p t` around its least-infinitesimal monomial:
`p(t, t^M, …) / t^(baseWeight M m₀) → leastInfinitesimalCoeff p` as `t → 0⁺`. -/
theorem realPerturbEval_div_pow_tendsto {k M : ℕ} {p : MvPolynomial (Fin k) ℝ}
    (hp : p ≠ 0) (hM : p.totalDegree < M) :
    Filter.Tendsto
      (fun t : ℝ ↦ realPerturbEval M p t / t ^ (baseWeight M (leastInfinitesimalMonomial p)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (leastInfinitesimalCoeff p)) := by
  classical
  set m₀ := leastInfinitesimalMonomial p
  set w₀ := baseWeight M m₀
  have hm₀_mem : m₀ ∈ p.support := leastInfinitesimalMonomial_mem_support hp
  have hm₀_lt : ∀ i : Fin k, m₀ i < M :=
    entry_lt_of_mem_support_of_totalDegree_lt hm₀_mem hM
  let g : ℝ → ℝ := fun t ↦
    p.coeff m₀ + ∑ m ∈ p.support.erase m₀, p.coeff m * t ^ (baseWeight M m - w₀)
  have heq :
      (fun t : ℝ ↦ realPerturbEval M p t / t ^ w₀) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] g := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
    have htw : t ^ w₀ ≠ 0 := pow_ne_zero w₀ (ne_of_gt ht)
    rw [realPerturbEval_eq_sum, ← Finset.add_sum_erase _ _ hm₀_mem, add_div,
      mul_div_cancel_right₀ _ htw, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
    have hm_supp : m ∈ p.support := (Finset.mem_erase.mp hm).2
    have hcolex : colexLt m₀ m := (leastInfinitesimalMonomial_spec hp).2 m hm_supp hm_ne
    have hw_lt : w₀ < baseWeight M m :=
      baseWeight_lt_of_colexLt hm₀_lt hcolex
    have hpow : t ^ (baseWeight M m) = t ^ (baseWeight M m - w₀) * t ^ w₀ := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hw_lt)]
    rw [hpow, ← mul_assoc, mul_div_cancel_right₀ _ htw]
  have htend_g : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (p.coeff m₀)) := by
    have hsum :
        Filter.Tendsto
          (fun t : ℝ ↦ ∑ m ∈ p.support.erase m₀, p.coeff m * t ^ (baseWeight M m - w₀))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_finset_sum_zero (p.support.erase m₀)
        (fun m t ↦ p.coeff m * t ^ (baseWeight M m - w₀)) fun m hm ↦ ?_
      have hm_ne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
      have hm_supp : m ∈ p.support := (Finset.mem_erase.mp hm).2
      have hcolex : colexLt m₀ m := (leastInfinitesimalMonomial_spec hp).2 m hm_supp hm_ne
      have hw_lt : w₀ < baseWeight M m :=
        baseWeight_lt_of_colexLt hm₀_lt hcolex
      have hsub_pos : baseWeight M m - w₀ ≠ 0 := Nat.sub_ne_zero_of_lt hw_lt
      have hpow_t :
          Filter.Tendsto (fun t : ℝ ↦ t ^ (baseWeight M m - w₀))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun t : ℝ ↦ t ^ (baseWeight M m - w₀)) := continuous_pow _
        simpa [zero_pow hsub_pos] using
          (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hpow_t.const_mul (p.coeff m)
    simpa [g] using (tendsto_const_nhds (x := p.coeff m₀)).add hsum
  exact htend_g.congr' heq.symm

/-- **Asymptotic real sign realization**: for any polynomial `p ∈ ℝ[ε₁, …, ε_k]` and base
`M > p.totalDegree`, evaluating `p` at `(t, t^M, …, t^(M^(k-1)))` matches `infinitesimalSign p`
for all sufficiently small real `t > 0`. -/
theorem eventually_sign_realPerturbEval_eq {k M : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (hM : p.totalDegree < M) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      SignType.sign (realPerturbEval M p t) = infinitesimalSign p := by
  by_cases hp : p = 0
  · subst hp
    filter_upwards with t
    simp [realPerturbEval, infinitesimalSign]
  · set w₀ := baseWeight M (leastInfinitesimalMonomial p)
    have htend := realPerturbEval_div_pow_tendsto hp hM
    rcases lt_or_gt_of_ne (leastInfinitesimalCoeff_ne_zero hp) with hneg | hpos
    · have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          realPerturbEval M p t / t ^ w₀ < 0 :=
        htend.eventually (Iio_mem_nhds hneg)
      filter_upwards [hev, self_mem_nhdsWithin] with t ht_div (ht_pos : (0 : ℝ) < t)
      have hpow_pos : (0 : ℝ) < t ^ w₀ := pow_pos ht_pos w₀
      have hval_neg : realPerturbEval M p t < 0 := (div_neg_iff.mp ht_div).elim
        (fun ⟨_, h⟩ ↦ (not_lt_of_gt hpow_pos h).elim) (fun ⟨h, _⟩ ↦ h)
      simp [infinitesimalSign, sign_neg hval_neg, sign_neg hneg]
    · have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < realPerturbEval M p t / t ^ w₀ :=
        htend.eventually (Ioi_mem_nhds hpos)
      filter_upwards [hev, self_mem_nhdsWithin] with t ht_div (ht_pos : (0 : ℝ) < t)
      have hpow_pos : (0 : ℝ) < t ^ w₀ := pow_pos ht_pos w₀
      have hval_pos : 0 < realPerturbEval M p t := (div_pos_iff.mp ht_div).elim
        (fun ⟨h, _⟩ ↦ h) (fun ⟨_, h⟩ ↦ (not_lt_of_gt hpow_pos h).elim)
      simp [infinitesimalSign, sign_pos hval_pos, sign_pos hpos]

/-- Explicit `τ > 0` form of real sign realization. -/
theorem exists_realPerturbEval_sign_eq {k M : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (hM : p.totalDegree < M) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) τ,
      SignType.sign (realPerturbEval M p t) = infinitesimalSign p := by
  have hev := eventually_sign_realPerturbEval_eq p hM
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨τ, hτ, hball⟩
  refine ⟨τ, hτ, fun t ⟨ht0, htτ⟩ ↦ hball ?_ ht0⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
  exact htτ

/-- Non-degenerate witness verifying `InfinitesimalOrder` on a concrete bivariate polynomial:
`ε₁² - ε₂ > 0` in the infinitesimal order (so `ε₁² > ε₂`) and its real realization at `M = 3`. -/
theorem infinitesimalOrder_nonvacuity_witness :
    infinitesimalLt (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ((X (0 : Fin 2)) ^ 2) ∧
    infinitesimalSign ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 - X (1 : Fin 2)) =
      SignType.pos ∧
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) τ,
      0 < realPerturbEval 3 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 - X (1 : Fin 2)) t := by
  have hlt : infinitesimalLt (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ((X (0 : Fin 2)) ^ 2) :=
    infinitesimalLt_X_of_lt (by decide : (0 : Fin 2) < 1) 2
  refine ⟨hlt, ?_, ?_⟩
  · exact sign_pos hlt
  · refine ⟨1, zero_lt_one, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
    have hval :
        realPerturbEval 3 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 - X (1 : Fin 2)) t =
          t ^ 2 - t ^ 3 := by
      simp [realPerturbEval]
    rw [hval]
    have : t ^ 3 < t ^ 2 := by
      have h : t ^ 2 * t < t ^ 2 * 1 := mul_lt_mul_of_pos_left ht1 (sq_pos_of_pos ht0)
      simpa [pow_succ, mul_one] using h
    linarith

end Papers.arxiv_1308_1986

end
