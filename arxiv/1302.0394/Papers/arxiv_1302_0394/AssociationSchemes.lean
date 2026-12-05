module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogang Liu, Yuan Luo, "The weight
   distributions of some cyclic codes with three or four nonzeros over F3", arXiv:1302.0394
   (v1), https://arxiv.org/abs/1302.0394v1. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.AlternatingMatrixScheme
public import PaperLib.Combinatorics.AssociationScheme.SymmetricMatrixScheme
public import Papers.arxiv_1302_0394.FourthMoment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Association Schemes and Quadratic-Form Distance Distributions

This module formalizes under standard Lean axioms Section 3.3 and the association-scheme foundations
of Section 3.4 (`arXivcyclic.tex`, lines 793–982 and 1037–1047):

1. **Alternating and symmetric matrix association schemes (`MS04`, Egawa Theorem 1, `PQS`,
   `EF002`)**: Delsarte--Goethals Singleton bounds and Singleton-equality inner distributions on
   `Matrix.altMatrixSubmodule (Fin m) (ZMod p)` and `Matrix.symmSubmodule (Fin m) (ZMod p)`,
   Egawa's symmetric-matrix association scheme over $\mathbb{F}_p$ ($p \ne 2$), and complete
   equality of eigenmatrices, valencies, multiplicities, and intersection numbers between
   $(X_m, R)$ and $(Y_{m+1}, R')$.
2. **Trace quadratic-form code `quadFormSetC1`, `MS02`, `CQ02`, and closed-form inner
   distributions**: exact cardinality $p^{3m}$, $(m, t - 1)$ rank-distance property, Singleton
   equality inner distribution `ef002DistCoeff`, rank-pair enumerators for all odd primes,
   value-set multiplicity equations for $p \equiv 3 \pmod 4$ with a sharpness counterexample at
   $p = 5 \equiv 1 \pmod 4$, and rational closed-form evaluations of $a_n, a_{n-1}, a_{n-2}$.

## Main declarations

* `altSchemeC_eq_pow`, `ms04_singleton_bound`, `ms04_innerDist_eq`.
* `egawa_symmMatrix_isAssociationScheme`, `symSchemeC_eq_altSchemeC_succ`, `pqs_parameters_eq`.
* `symSchemeC_eq_pow`, `ef002_singleton_bound`, `ef002_innerDist_eq`.
* `ef002DistCoeff`, `quadFormSetC1`, `ms02_ncard_quadFormSetC1`, `ms02_rank_dist_quadFormSetC1`,
  `ms02_innerDist_eq`, `ms02_rank_card_eq`, `ms02`.
* `cq02_rank_card`, `cq02_eq`, `cq02_mod_four_one_counterexample`.
* `ef002DistCoeff_two_eq`, `ef002DistCoeff_one_eq`, `ef002DistCoeff_zero_eq`,
  `ef002DistCoeff_sum_eq`.

## Source correspondence

* `arXivcyclic.tex` (`arXiv:1302.0394v1`): Section 3.3 (`MS04`,
  Egawa Theorem 1, `PQS`, `EF002`) and Section 3.4 (`MS02`, `CQ02`, and Remark on lines 1037–1047).

## Formalization Notes

* Lemma `MS02` (line 952) and Corollary `CQ02` (line 971) of `arXiv:1302.0394v1` write
  $q = p^m - 1$ for the field order $\mathbb{F}_q$, conflating the code length $l = p^m - 1$ with
  $|\mathbb{F}_q| = p^m$ (compare $|X| = p^{3m}$ on line 980); the formalized statements use
  `Fintype.card F = p ^ m`.
* Corollary `CQ02` (lines 970–977) states $2 n_0 = a_n$, $n_{-1,1} + n_{1,1} + 2 n_2 = a_{n-1}$,
  and $n_{-1,3} + n_{1,3} + 2 n_4 = a_{n-2}$ for an arbitrary odd prime $p$, referencing the
  Section 3.1 value sets `(0001)`–`(0002)` ($\pm i p^{(m+j)/2}$ for even $j$). Those imaginary
  Gauss-sum values apply when $p \equiv 3 \pmod 4$ (Section 3.1's standing regime, including the
  paper's target $p = 3$); for $p \equiv 1 \pmod 4$, every quadratic Gauss sum over $\mathbb{F}_p$
  is real, so `nExpSumEven p F j = 0`. Both the general odd-prime rank-pair theorem
  `cq02_rank_card` and the $p \equiv 3 \pmod 4$ multiplicity identity `cq02_eq` are proved, along
  with the counterexample `cq02_mod_four_one_counterexample` over `GaloisField 5 5`.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_1302_0394

/-! ### 1. Section 3.3: Matrix association schemes (`MS04`, Egawa, `PQS`, `EF002`) -/

section Section33AssociationSchemes

/-- Closed-form power expression $c = p^{m(m-1)/(2 \lfloor m/2 \rfloor)}$ for
`AssociationScheme.altSchemeC p m` when $m \ge 2$. -/
theorem altSchemeC_eq_pow (p : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    AssociationScheme.altSchemeC (p : ℝ) m = (p : ℝ) ^ (m * (m - 1) / (2 * (m / 2))) :=
  AssociationScheme.altSchemeC_two_le (p : ℝ) hm

/-- **Singleton bound for skew-symmetric $(m, d)$-sets**: for prime $p$,
$1 \le d \le \lfloor m/2 \rfloor$, and $Y \subseteq \mathrm{Alt}_m(\mathbb{F}_p)$ with pairwise
rank distance $\ge 2d$, $|Y| \le c^{\lfloor m/2 \rfloor - d + 1}$. -/
theorem ms04_singleton_bound {p : ℕ} [Fact p.Prime] {m d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ m / 2)
    {Y : Set (Matrix.altMatrixSubmodule (Fin m) (ZMod p))}
    (hY : ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → 2 * d ≤ (A.1 - B.1).rank) :
    (Y.ncard : ℝ) ≤ (AssociationScheme.altSchemeC (p : ℝ) m) ^ (m / 2 - d + 1) := by
  simpa only [ZMod.card] using AssociationScheme.ncard_le_of_altRankDist_ge hd1 hdn hY

/-- **Inner distribution at Singleton equality for skew-symmetric $(m, d)$-sets**. -/
theorem ms04_innerDist_eq {p : ℕ} [Fact p.Prime] {m d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ m / 2)
    {Y : Set (Matrix.altMatrixSubmodule (Fin m) (ZMod p))}
    (hY : ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → 2 * d ≤ (A.1 - B.1).rank)
    (heq : (Y.ncard : ℝ) = (AssociationScheme.altSchemeC (p : ℝ) m) ^ (m / 2 - d + 1))
    {i : ℕ} (hi : i ≤ m / 2 - d) :
    AssociationScheme.innerDist (AssociationScheme.altMatrixSchemeAdj (ZMod p) m) Y
        ⟨m / 2 - i, by omega⟩ =
      ∑ j ∈ Finset.Icc i (m / 2 - d),
        (-1 : ℝ) ^ (j - i) * ((p : ℝ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((p : ℝ) ^ 2) j i * qBinom ((p : ℝ) ^ 2) (m / 2) j *
          ((AssociationScheme.altSchemeC (p : ℝ) m) ^ (m / 2 - d + 1 - j) - 1) := by
  have heq' : (Y.ncard : ℝ) =
      (AssociationScheme.altSchemeC (Fintype.card (ZMod p)) m) ^ (m / 2 - d + 1) := by
    simpa only [ZMod.card] using heq
  simpa only [ZMod.card] using
    AssociationScheme.innerDist_eq_of_altRankDist_ge_eq hd1 hdn hY heq' hi

/-- **Symmetric-matrix association scheme over $\mathbb{F}_p$**: for any odd prime $p$ ($p \ne 2$),
`symMatrixSchemeAdj (ZMod p) m` on `Matrix.symmSubmodule (Fin m) (ZMod p)` is a symmetric
association scheme of class $\lfloor (m + 1) / 2 \rfloor$. -/
theorem egawa_symmMatrix_isAssociationScheme {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m : ℕ) :
    IsSymmAssociationScheme (0 : Fin ((m + 1) / 2 + 1))
      (AssociationScheme.symMatrixSchemeAdj (ZMod p) m) :=
  AssociationScheme.isSymmAssociationScheme_symMatrixScheme (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp) m

/-- Parameter agreement $c^{\mathrm{sym}}_m(q) = c^{\mathrm{alt}}_{m+1}(q)$ between the symmetric
scheme of order $m$ and the alternating scheme of order $m + 1$. -/
theorem symSchemeC_eq_altSchemeC_succ (q : ℝ) (m : ℕ) :
    AssociationScheme.symSchemeC q m = AssociationScheme.altSchemeC q (m + 1) := by
  rw [AssociationScheme.symSchemeC_def, AssociationScheme.altSchemeC_def]
  rcases Nat.even_or_odd m with hm | hm
  · have hno : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
    have hne : ¬ Even (m + 1) := by obtain ⟨k, rfl⟩ := hm; intro ⟨l, hl⟩; omega
    simp [hno, hne]
  · have hev : Even (m + 1) := hm.add_odd odd_one
    simp [hm, hev]

/-- **Parameter equality between symmetric and alternating matrix schemes**: for any odd prime $p$
($p \ne 2$) and $m \in \mathbb{N}$, the symmetric-matrix scheme of order $m$ and the
alternating-matrix scheme of order $m + 1$ have identical first eigenmatrices, second
eigenmatrices, valencies, multiplicities, and intersection numbers. -/
theorem pqs_parameters_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (m : ℕ) :
    (AssociationScheme.firstEigenmatrix (AssociationScheme.symMatrixSchemeAdj (ZMod p) m)
        (AssociationScheme.symMatrixSchemeIdempotent (ZMod p) m) =
      AssociationScheme.firstEigenmatrix (AssociationScheme.altMatrixSchemeAdj (ZMod p) (m + 1))
        (AssociationScheme.altMatrixSchemeIdempotent (ZMod p) (m + 1))) ∧
    (AssociationScheme.secondEigenmatrix (AssociationScheme.symMatrixSchemeAdj (ZMod p) m)
        (AssociationScheme.symMatrixSchemeIdempotent (ZMod p) m) =
      AssociationScheme.secondEigenmatrix (AssociationScheme.altMatrixSchemeAdj (ZMod p) (m + 1))
        (AssociationScheme.altMatrixSchemeIdempotent (ZMod p) (m + 1))) ∧
    (∀ i : Fin ((m + 1) / 2 + 1),
      AssociationScheme.valency (AssociationScheme.symMatrixSchemeAdj (ZMod p) m) i =
        AssociationScheme.valency (AssociationScheme.altMatrixSchemeAdj (ZMod p) (m + 1)) i) ∧
    (∀ j : Fin ((m + 1) / 2 + 1),
      AssociationScheme.multiplicity (AssociationScheme.symMatrixSchemeIdempotent (ZMod p) m j) =
        AssociationScheme.multiplicity
          (AssociationScheme.altMatrixSchemeIdempotent (ZMod p) (m + 1) j)) ∧
    (∀ i j k : Fin ((m + 1) / 2 + 1),
      AssociationScheme.intersectionNumber (AssociationScheme.symMatrixSchemeAdj (ZMod p) m)
          i j k =
        AssociationScheme.intersectionNumber
          (AssociationScheme.altMatrixSchemeAdj (ZMod p) (m + 1)) i j k) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hEsym := AssociationScheme.isPrimitiveIdempotentBasis_symMatrixScheme hchar m
  have hEalt := AssociationScheme.isPrimitiveIdempotentBasis_altMatrixScheme (ZMod p) (m + 1)
  have hP : AssociationScheme.firstEigenmatrix (AssociationScheme.symMatrixSchemeAdj (ZMod p) m)
        (AssociationScheme.symMatrixSchemeIdempotent (ZMod p) m) =
      AssociationScheme.firstEigenmatrix (AssociationScheme.altMatrixSchemeAdj (ZMod p) (m + 1))
        (AssociationScheme.altMatrixSchemeIdempotent (ZMod p) (m + 1)) := by
    rw [AssociationScheme.firstEigenmatrix_altMatrixScheme]
    ext j k
    rw [AssociationScheme.firstEigenmatrix_symMatrixScheme hchar, Matrix.of_apply,
      symSchemeC_eq_altSchemeC_succ]
  exact ⟨hP, AssociationScheme.secondEigenmatrix_eq_of_firstEigenmatrix_eq hEsym hEalt hP,
    AssociationScheme.valency_eq_of_firstEigenmatrix_eq hEsym hEalt hP,
    AssociationScheme.multiplicity_eq_of_firstEigenmatrix_eq hEsym hEalt hP,
    AssociationScheme.intersectionNumber_eq_of_firstEigenmatrix_eq hEsym hEalt hP⟩

/-- Closed-form power expression $c = p^{m(m+1)/(2 \lfloor (m+1)/2 \rfloor)}$ for
`AssociationScheme.symSchemeC p m` when $m \ge 1$. -/
theorem symSchemeC_eq_pow (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    AssociationScheme.symSchemeC (p : ℝ) m = (p : ℝ) ^ (m * (m + 1) / (2 * ((m + 1) / 2))) := by
  rw [AssociationScheme.symSchemeC_def]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    have hno : ¬ Odd (k + k) := fun ⟨l, hl⟩ ↦ by omega
    have hdiv : (k + k) * (k + k + 1) / (2 * ((k + k + 1) / 2)) = k + k + 1 := by
      rw [show (k + k + 1) / 2 = k by omega, show 2 * k = k + k by omega,
        Nat.mul_div_right _ (by omega)]
    simp [hno, hdiv]
  · have hod : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hdiv : (2 * k + 1) * (2 * k + 1 + 1) / (2 * ((2 * k + 1 + 1) / 2)) = 2 * k + 1 := by
      rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        Nat.mul_div_left _ (by omega)]
    simp [hod, hdiv]

/-- **Singleton bound for symmetric $(m, d)$-sets**: for an odd prime $p \ne 2$,
$1 \le d \le \lfloor (m + 1) / 2 \rfloor$, and $X \subseteq \mathrm{Sym}_m(\mathbb{F}_p)$ with
pairwise rank distance $\ge 2d - 1$, $|X| \le c^{\lfloor (m+1)/2 \rfloor - d + 1}$. -/
theorem ef002_singleton_bound {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ (m + 1) / 2)
    {X : Set (Matrix.symmSubmodule (Fin m) (ZMod p))}
    (hX : ∀ A ∈ X, ∀ B ∈ X, A ≠ B → 2 * d - 1 ≤ (A.1 - B.1).rank) :
    (X.ncard : ℝ) ≤ (AssociationScheme.symSchemeC (p : ℝ) m) ^ ((m + 1) / 2 - d + 1) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  simpa only [ZMod.card] using AssociationScheme.ncard_le_of_symRankDist_ge hchar hd1 hdn hX

/-- **Inner distribution at Singleton equality for symmetric $(m, d)$-sets**. -/
theorem ef002_innerDist_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ (m + 1) / 2)
    {X : Set (Matrix.symmSubmodule (Fin m) (ZMod p))}
    (hX : ∀ A ∈ X, ∀ B ∈ X, A ≠ B → 2 * d - 1 ≤ (A.1 - B.1).rank)
    (heq : (X.ncard : ℝ) = (AssociationScheme.symSchemeC (p : ℝ) m) ^ ((m + 1) / 2 - d + 1))
    {i : ℕ} (hi : i ≤ (m + 1) / 2 - d) :
    AssociationScheme.innerDist (AssociationScheme.symMatrixSchemeAdj (ZMod p) m) X
        ⟨(m + 1) / 2 - i, by omega⟩ =
      ∑ j ∈ Finset.Icc i ((m + 1) / 2 - d),
        (-1 : ℝ) ^ (j - i) * ((p : ℝ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((p : ℝ) ^ 2) j i * qBinom ((p : ℝ) ^ 2) ((m + 1) / 2) j *
          ((AssociationScheme.symSchemeC (p : ℝ) m) ^ ((m + 1) / 2 - d + 1 - j) - 1) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have heq' : (X.ncard : ℝ) =
      (AssociationScheme.symSchemeC (Fintype.card (ZMod p)) m) ^ ((m + 1) / 2 - d + 1) := by
    simpa only [ZMod.card] using heq
  simpa only [ZMod.card] using
    AssociationScheme.innerDist_eq_of_symRankDist_ge_eq hchar hd1 hdn hX heq' hi

end Section33AssociationSchemes

/-! ### 2. Section 3.4: `ef002DistCoeff`, Lemma `MS02`, Corollary `CQ02`, and closed forms -/

section Section34DistanceAndCQ02

/-- Integer inner-distribution coefficient $a_{n - i}$ at $m = 2t + 1$,
$n = \lfloor (m + 1) / 2 \rfloor = t + 1$, $d = t - 1$ ($n - d = 2$), $b = p^2$, and $c = p^m$. -/
def ef002DistCoeff (p m i : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc i 2,
    (-1 : ℤ) ^ (j - i) * ((p : ℤ) ^ 2) ^ ((j - i).choose 2) *
      qBinom ((p : ℤ) ^ 2) j i * qBinom ((p : ℤ) ^ 2) ((m + 1) / 2) j *
      (((p : ℤ) ^ m) ^ (3 - j) - 1)

/-- Defining equation for `ef002DistCoeff`. -/
theorem ef002DistCoeff_def (p m i : ℕ) :
    ef002DistCoeff p m i =
      ∑ j ∈ Finset.Icc i 2,
        (-1 : ℤ) ^ (j - i) * ((p : ℤ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((p : ℤ) ^ 2) j i * qBinom ((p : ℤ) ^ 2) ((m + 1) / 2) j *
          (((p : ℤ) ^ m) ^ (3 - j) - 1) := rfl

private lemma cast_ef002DistCoeff {R : Type*} [Ring R] (p m i : ℕ) :
    (ef002DistCoeff p m i : R) =
      ∑ j ∈ Finset.Icc i 2,
        (-1 : R) ^ (j - i) * ((p : R) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((p : R) ^ 2) j i * qBinom ((p : R) ^ 2) ((m + 1) / 2) j *
          (((p : R) ^ m) ^ (3 - j) - 1) := by
  change Int.castRingHom R (ef002DistCoeff p m i) = _
  rw [ef002DistCoeff_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq1 := RingHom.map_qBinom (Int.castRingHom R) ((p : ℤ) ^ 2) j i
  have hq2 := RingHom.map_qBinom (Int.castRingHom R) ((p : ℤ) ^ 2) ((m + 1) / 2) j
  simp only [map_mul, map_sub, map_pow, map_neg, map_one, map_natCast, hq1, hq2]

/-- The set $X \subseteq \mathrm{Sym}_m(\mathbb{F}_p)$ of symmetric Gram matrices of
$f_2'(x) = \alpha_0 x^2 + \alpha_1 x^{p+1} + \alpha_2 x^{p^2+1}$ in basis `b`. -/
noncomputable def quadFormSetC1 (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) :
    Set (Matrix.symmSubmodule (Fin m) (ZMod p)) :=
  Set.range fun α : Fin 3 → F ↦
    ⟨FiniteField.traceQuadMatrix p 2 α b,
      Matrix.mem_symmSubmodule_iff.mpr (FiniteField.traceQuadMatrix_isSymm p 2 α b).eq⟩

/-- Defining equation for `quadFormSetC1`. -/
theorem quadFormSetC1_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) :
    quadFormSetC1 p F b =
      Set.range fun α : Fin 3 → F ↦
        ⟨FiniteField.traceQuadMatrix p 2 α b,
          Matrix.mem_symmSubmodule_iff.mpr (FiniteField.traceQuadMatrix_isSymm p 2 α b).eq⟩ :=
  rfl

private lemma quadFormSetC1_map_injective {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] {m : ℕ} (hm5 : 5 ≤ m)
    (b : Module.Basis (Fin m) (ZMod p) F) :
    Function.Injective (fun α : Fin 3 → F ↦
      (⟨FiniteField.traceQuadMatrix p 2 α b,
        Matrix.mem_symmSubmodule_iff.mpr (FiniteField.traceQuadMatrix_isSymm p 2 α b).eq⟩ :
        Matrix.symmSubmodule (Fin m) (ZMod p))) := by
  have hfin : Module.finrank (ZMod p) F = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  intro α β hαβ
  exact FiniteField.traceQuadMatrix_injective hp (by rw [hfin]; omega) b (congrArg Subtype.val hαβ)

private lemma quadFormSetC1_sub_mem {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} (b : Module.Basis (Fin m) (ZMod p) F) :
    ∀ A ∈ quadFormSetC1 p F b, ∀ B ∈ quadFormSetC1 p F b, A - B ∈ quadFormSetC1 p F b := by
  rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
  refine ⟨α - β, Subtype.ext ?_⟩
  change FiniteField.traceQuadMatrixLinearMap p b 2 (α - β) =
    FiniteField.traceQuadMatrixLinearMap p b 2 α - FiniteField.traceQuadMatrixLinearMap p b 2 β
  exact map_sub _ α β

/-- **Cardinality of `quadFormSetC1`**: for odd prime $p \ne 2$, $m = 2t + 1$ ($t \ge 2$), and
$|F| = p^m$, $|X| = p^{3m}$. -/
theorem ms02_ncard_quadFormSetC1 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m t : ℕ} (hm : m = 2 * t + 1) (ht : 2 ≤ t)
    (hF : Fintype.card F = p ^ m) (b : Module.Basis (Fin m) (ZMod p) F) :
    (quadFormSetC1 p F b).ncard = p ^ (3 * m) := by
  rw [quadFormSetC1_def, Set.ncard_range_of_injective (quadFormSetC1_map_injective hp (by omega) b),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hF, ← pow_mul, mul_comm m 3]

/-- **Pairwise rank distance of `quadFormSetC1`**: distinct elements $A \ne B$ in
`quadFormSetC1 p F b` satisfy $\mathrm{rank}(A - B) \ge 2(t - 1) - 1$. -/
theorem ms02_rank_dist_quadFormSetC1 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F]
    [Finite F] [Algebra (ZMod p) F] {m t : ℕ} (hm : m = 2 * t + 1) (ht : 2 ≤ t)
    (b : Module.Basis (Fin m) (ZMod p) F) :
    ∀ A ∈ quadFormSetC1 p F b, ∀ B ∈ quadFormSetC1 p F b,
      A ≠ B → 2 * (t - 1) - 1 ≤ (A.1 - B.1).rank := by
  rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
  have hαβ : α - β ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (by rw [h])
  have hfin : Module.finrank (ZMod p) F = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsub : FiniteField.traceQuadMatrix p 2 α b - FiniteField.traceQuadMatrix p 2 β b =
      FiniteField.traceQuadMatrix p 2 (α - β) b :=
    ((FiniteField.traceQuadMatrixLinearMap p b 2).map_sub α β).symm
  have hge := FiniteField.sub_four_le_rank_traceQuadMatrix hp hαβ b
  rw [hsub]; rw [hfin] at hge; omega

/-- **Inner distribution of `quadFormSetC1`**: for $i \le 2$,
$a_{n - i} = \mathrm{ef002DistCoeff}(p, m, i)$. -/
theorem ms02_innerDist_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m t : ℕ} (hm : m = 2 * t + 1) (ht : 2 ≤ t)
    (hF : Fintype.card F = p ^ m) (b : Module.Basis (Fin m) (ZMod p) F) {i : ℕ} (hi : i ≤ 2) :
    AssociationScheme.innerDist (AssociationScheme.symMatrixSchemeAdj (ZMod p) m)
        (quadFormSetC1 p F b) ⟨(m + 1) / 2 - i, by omega⟩ =
      (ef002DistCoeff p m i : ℝ) := by
  have hc : AssociationScheme.symSchemeC (p : ℝ) m = (p : ℝ) ^ m :=
    AssociationScheme.symSchemeC_of_odd ⟨t, hm⟩
  have hsub_nd : (m + 1) / 2 - (t - 1) = 2 := by omega
  have heq : ((quadFormSetC1 p F b).ncard : ℝ) =
      (AssociationScheme.symSchemeC (p : ℝ) m) ^ ((m + 1) / 2 - (t - 1) + 1) := by
    rw [ms02_ncard_quadFormSetC1 hp hm ht hF b, hc, hsub_nd, show 2 + 1 = 3 by rfl, Nat.cast_pow,
      ← pow_mul, mul_comm m 3]
  have hid := ef002_innerDist_eq hp (d := t - 1) (by omega) (by omega)
    (ms02_rank_dist_quadFormSetC1 hp hm ht b) heq (hsub_nd ▸ hi)
  rw [hid, cast_ef002DistCoeff, hsub_nd, hc, show 2 + 1 = 3 by rfl]

/-- **Paired rank enumerator of `quadFormSetC1`**: for $i \le 2$, the number of forms in
`quadFormSetC1 p F b` (and of coefficient triples $\alpha \in F^3$) of rank $2(n - i) - 1$ or
$2(n - i)$ ($n = t + 1$) equals `ef002DistCoeff p m i`. -/
theorem ms02_rank_card_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m t : ℕ} (hm : m = 2 * t + 1) (ht : 2 ≤ t)
    (hF : Fintype.card F = p ^ m) (b : Module.Basis (Fin m) (ZMod p) F) {i : ℕ} (hi : i ≤ 2) :
    (({B ∈ quadFormSetC1 p F b |
        B.1.rank = 2 * ((m + 1) / 2 - i) - 1 ∨
          B.1.rank = 2 * ((m + 1) / 2 - i)}.ncard : ℤ) = ef002DistCoeff p m i) ∧
    ((#{α : Fin 3 → F |
        (FiniteField.traceQuadMatrix p 2 α b).rank = 2 * ((m + 1) / 2 - i) - 1 ∨
          (FiniteField.traceQuadMatrix p 2 α b).rank = 2 * ((m + 1) / 2 - i)} : ℤ) =
      ef002DistCoeff p m i) := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hc : AssociationScheme.symSchemeC (Fintype.card (ZMod p)) m = (p : ℝ) ^ m := by
    rw [ZMod.card, AssociationScheme.symSchemeC_of_odd ⟨t, hm⟩]
  have hsub_nd : (m + 1) / 2 - (t - 1) = 2 := by omega
  have heq : ((quadFormSetC1 p F b).ncard : ℝ) =
      (AssociationScheme.symSchemeC (Fintype.card (ZMod p)) m) ^ ((m + 1) / 2 - (t - 1) + 1) := by
    rw [ms02_ncard_quadFormSetC1 hp hm ht hF b, hc, hsub_nd, show 2 + 1 = 3 by rfl, Nat.cast_pow,
      ← pow_mul, mul_comm m 3]
  have hnc := AssociationScheme.ncard_rank_mem_of_symRankDist_ge_eq hchar (d := t - 1)
    (by omega) (by omega) (quadFormSetC1_sub_mem b) (ms02_rank_dist_quadFormSetC1 hp hm ht b)
    heq (i := i) (by omega)
  rw [ZMod.card, AssociationScheme.symSchemeC_of_odd ⟨t, hm⟩, hsub_nd, show 2 + 1 = 3 by rfl,
    ← cast_ef002DistCoeff (R := ℝ)] at hnc
  have hZ : ({B ∈ quadFormSetC1 p F b |
      B.1.rank = 2 * ((m + 1) / 2 - i) - 1 ∨ B.1.rank = 2 * ((m + 1) / 2 - i)}.ncard : ℤ) =
      ef002DistCoeff p m i := by exact_mod_cast hnc
  refine ⟨hZ, ?_⟩
  let f : (Fin 3 → F) → Matrix.symmSubmodule (Fin m) (ZMod p) := fun α ↦
    ⟨FiniteField.traceQuadMatrix p 2 α b,
      Matrix.mem_symmSubmodule_iff.mpr (FiniteField.traceQuadMatrix_isSymm p 2 α b).eq⟩
  have hf_inj := quadFormSetC1_map_injective hp (by omega) b
  let Sα := Finset.univ.filter fun α : Fin 3 → F ↦
    (FiniteField.traceQuadMatrix p 2 α b).rank = 2 * ((m + 1) / 2 - i) - 1 ∨
      (FiniteField.traceQuadMatrix p 2 α b).rank = 2 * ((m + 1) / 2 - i)
  have himg : ((Sα.image f : Finset _) : Set (Matrix.symmSubmodule (Fin m) (ZMod p))) =
      {B ∈ quadFormSetC1 p F b |
        B.1.rank = 2 * ((m + 1) / 2 - i) - 1 ∨ B.1.rank = 2 * ((m + 1) / 2 - i)} := by
    ext B
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Sα, Finset.mem_filter,
      Finset.mem_univ, true_and, quadFormSetC1_def, Set.mem_range, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨α, hr, rfl⟩; exact ⟨⟨α, rfl⟩, hr⟩
    · rintro ⟨⟨α, rfl⟩, hr⟩; exact ⟨α, hr, rfl⟩
  have hcard_eq : Sα.card = {B ∈ quadFormSetC1 p F b |
      B.1.rank = 2 * ((m + 1) / 2 - i) - 1 ∨ B.1.rank = 2 * ((m + 1) / 2 - i)}.ncard := by
    rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj]
  exact (congrArg Nat.cast hcard_eq).trans hZ

/-- **Rank-distance and inner-distribution characterization of `quadFormSetC1`**. -/
theorem ms02 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m t : ℕ} (hm : m = 2 * t + 1) (ht : 2 ≤ t)
    (hF : Fintype.card F = p ^ m) (b : Module.Basis (Fin m) (ZMod p) F) :
    (∀ A ∈ quadFormSetC1 p F b, ∀ B ∈ quadFormSetC1 p F b,
      A ≠ B → 2 * (t - 1) - 1 ≤ (A.1 - B.1).rank) ∧
    (∀ i ≤ 2, AssociationScheme.innerDist (AssociationScheme.symMatrixSchemeAdj (ZMod p) m)
      (quadFormSetC1 p F b) ⟨(m + 1) / 2 - i, by omega⟩ =
      ({B ∈ quadFormSetC1 p F b |
        B.1.rank = 2 * ((m + 1) / 2 - i) - 1 ∨ B.1.rank = 2 * ((m + 1) / 2 - i)}.ncard : ℝ)) :=
  ⟨ms02_rank_dist_quadFormSetC1 hp hm ht b, fun _ hi ↦ by
    rw [ms02_innerDist_eq hp hm ht hF b hi, ← (ms02_rank_card_eq hp hm ht hF b hi).1]
    norm_cast⟩

/-- **Paired rank counts of three-term trace quadratic forms over all odd primes**: for any odd
prime $p \ne 2$, $m = 2t + 1$ ($t \ge 2$), and $|F| = p^m$, the counts of triples $\alpha \in F^3$
of rank $m$, rank $\in \{m - 2, m - 1\}$, and rank $\in \{m - 4, m - 3\}$ equal
`ef002DistCoeff p m 0`, `ef002DistCoeff p m 1`, and `ef002DistCoeff p m 2`. -/
theorem cq02_rank_card {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m t : ℕ} (hm : m = 2 * t + 1) (ht : 2 ≤ t)
    (hF : Fintype.card F = p ^ m) (b : Module.Basis (Fin m) (ZMod p) F) :
    ((#{α : Fin 3 → F | (FiniteField.traceQuadMatrix p 2 α b).rank = m} : ℤ) =
      ef002DistCoeff p m 0) ∧
    ((#{α : Fin 3 → F | (FiniteField.traceQuadMatrix p 2 α b).rank = m - 2 ∨
        (FiniteField.traceQuadMatrix p 2 α b).rank = m - 1} : ℤ) =
      ef002DistCoeff p m 1) ∧
    ((#{α : Fin 3 → F | (FiniteField.traceQuadMatrix p 2 α b).rank = m - 4 ∨
        (FiniteField.traceQuadMatrix p 2 α b).rank = m - 3} : ℤ) =
      ef002DistCoeff p m 2) := by
  classical
  have h0 := (ms02_rank_card_eq hp hm ht hF b (i := 0) (by decide)).2
  have h1 := (ms02_rank_card_eq hp hm ht hF b (i := 1) (by decide)).2
  have h2 := (ms02_rank_card_eq hp hm ht hF b (i := 2) (by decide)).2
  have hfin : Module.finrank (ZMod p) F = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hr_le (α : Fin 3 → F) : (FiniteField.traceQuadMatrix p 2 α b).rank ≤ m := by
    simpa only [hfin] using FiniteField.rank_traceQuadMatrix_le_finrank p 2 α b
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0]; congr 2; ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hr_le α; omega
  · rw [← h1]; congr 2; ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [← h2]; congr 2; ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma mem_union_expSumTriplesSet_iff_rank {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm5 : 5 ≤ m) (hm_odd : Odd m)
    (hF : Fintype.card F = p ^ m) (b : Module.Basis (Fin m) (ZMod p) F)
    {j : ℕ} (hj : j ≤ 4) (α : Fin 3 → F) :
    (α ∈ expSumTriplesSet p F 1 j ∨ α ∈ expSumTriplesSet p F (-1) j) ↔
      (FiniteField.traceQuadMatrix p 2 α b).rank = m - j := by
  have hfin : Module.finrank (ZMod p) F = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hfwd : ∀ (β : Fin 3 → F) (k : ℕ), k ≤ 4 →
      (FiniteField.traceQuadMatrix p 2 β b).rank = m - k →
      β ∈ expSumTriplesSet p F 1 k ∨ β ∈ expSumTriplesSet p F (-1) k := by
    intro β k hk hrk
    have hβ : β ≠ 0 := fun h0 ↦ by
      rw [h0, FiniteField.traceQuadMatrix_zero, Matrix.rank_zero] at hrk; omega
    rcases Nat.even_or_odd k with hk_ev | hk_odd
    · have hr_odd : Odd (FiniteField.traceQuadMatrix p 2 β b).rank := by
        rw [hrk]; rcases hm_odd with ⟨u, hu⟩; rcases hk_ev with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
      obtain ⟨ε, hε, hS, _⟩ := es02_quadPoly_odd_rank (p := p) (by omega) b 2 β hr_odd
      have hsqrt : sqrtPStar p = Complex.I * (Real.sqrt p : ℂ) := by
        rw [sqrtPStar_eq_I_pow_mul_sqrt (by omega), show (p - 1) / 2 % 2 = 1 by omega, pow_one]
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hm_odd' : Odd (m + k) := hm_odd.add_even hk_ev
      have hexp : m - ((m - k) + 1) / 2 = (m + k - 1) / 2 := by
        rcases hm_odd with ⟨u, hu⟩; rcases hk_ev with ⟨v, hv⟩; omega
      have hrpow : (Real.sqrt p : ℂ) * (p : ℂ) ^ ((m + k - 1) / 2) =
          (((p : ℝ) ^ (((m : ℝ) + (k : ℝ)) / 2) : ℝ) : ℂ) := by
        have h1 : ((m : ℝ) + (k : ℝ)) / 2 = (((m + k - 1) / 2 : ℕ) : ℝ) + 1 / 2 := by
          have hmk : m + k = 2 * ((m + k - 1) / 2) + 1 := by obtain ⟨w, hw⟩ := hm_odd'; omega
          have hmkR : (m : ℝ) + (k : ℝ) = ((2 * ((m + k - 1) / 2) + 1 : ℕ) : ℝ) := by
            exact_mod_cast hmk
          rw [hmkR]; push_cast; ring
        rw [h1, Real.rpow_add hp_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        push_cast; ring
      have hval : expSumQuadPoly p F 2 β = expSumTripleVal p F ε k := by
        rw [hS, hrk, hexp, hsqrt, expSumTripleVal_def,
          ite_eq_left_iff.mpr fun h ↦ absurd hk_ev h, hfin, ← hrpow]; ring
      rcases hε with rfl | rfl
      · exact Or.inl (mem_expSumTriplesSet_iff.mpr ⟨hβ, hval⟩)
      · exact Or.inr (mem_expSumTriplesSet_iff.mpr ⟨hβ, hval⟩)
    · have hr_ev : Even (FiniteField.traceQuadMatrix p 2 β b).rank := by
        rw [hrk]; rcases hm_odd with ⟨u, hu⟩; rcases hk_odd with ⟨v, hv⟩; exact ⟨u - v, by omega⟩
      obtain ⟨ε, hε, hS, _⟩ := es02_quadPoly_even_rank (p := p) (by omega) b 2 β hr_ev
      have hexp : m - (m - k) / 2 = (m + k) / 2 := by
        rcases hm_odd with ⟨u, hu⟩; rcases hk_odd with ⟨v, hv⟩; omega
      have hval : expSumQuadPoly p F 2 β = expSumTripleVal p F ε k := by
        rw [hS, hrk, hexp, expSumTripleVal_odd_eq hF ε hk_odd]
      rcases hε with rfl | rfl
      · exact Or.inl (mem_expSumTriplesSet_iff.mpr ⟨hβ, hval⟩)
      · exact Or.inr (mem_expSumTriplesSet_iff.mpr ⟨hβ, hval⟩)
  refine ⟨fun hmem ↦ ?_, hfwd α j hj⟩
  have hα : α ≠ 0 := by
    rcases hmem with h | h <;> exact (mem_expSumTriplesSet_iff.mp h).1
  have hα_prod : (α 0, α 1, α 2) ≠ (0, 0, 0) := fun h0 ↦ hα <| by
    ext idx
    have h0' := congrArg Prod.fst h0
    have h1' := congrArg (fun x : F × F × F ↦ x.2.1) h0
    have h2' := congrArg (fun x : F × F × F ↦ x.2.2) h0
    fin_cases idx <;> assumption
  have hα_eq : α = ![α 0, α 1, α 2] := by ext idx; fin_cases idx <;> rfl
  have hrmem := rq02_rank_mem (p := p) (by omega) (by omega) b hα_prod
  rw [← hα_eq] at hrmem
  set r := (FiniteField.traceQuadMatrix p 2 α b).rank
  have hr_bounds : m - 4 ≤ r ∧ r ≤ m := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrmem; omega
  have hk_le : m - r ≤ 4 := by omega
  have hmem' := hfwd α (m - r) hk_le (by omega)
  have hj_eq : j = m - r := by
    by_contra hne
    rcases hmem with h1 | h1 <;> rcases hmem' with h2 | h2
    · exact Finset.disjoint_left.mp
        (disjoint_expSumTriplesSet hm_odd hF (Or.inl rfl) (Or.inl rfl) (Or.inr hne)) h1 h2
    · exact Finset.disjoint_left.mp
        (disjoint_expSumTriplesSet hm_odd hF (Or.inl rfl) (Or.inr rfl) (Or.inr hne)) h1 h2
    · exact Finset.disjoint_left.mp
        (disjoint_expSumTriplesSet hm_odd hF (Or.inr rfl) (Or.inl rfl) (Or.inr hne)) h1 h2
    · exact Finset.disjoint_left.mp
        (disjoint_expSumTriplesSet hm_odd hF (Or.inr rfl) (Or.inr rfl) (Or.inr hne)) h1 h2
  omega

/-- **Exponential-sum multiplicity relations for $p \equiv 3 \pmod 4$**: for prime
$p \equiv 3 \pmod 4$, $m = 2t + 1$ ($t \ge 2$), and $|F| = p^m$,
$2 n_0 = a_n$, $n_{-1,1} + n_{1,1} + 2 n_2 = a_{n-1}$, and
$n_{-1,3} + n_{1,3} + 2 n_4 = a_{n-2}$. -/
theorem cq02_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m t : ℕ} (hm : m = 2 * t + 1) (ht : 2 ≤ t)
    (hF : Fintype.card F = p ^ m) :
    ((2 : ℤ) * (nExpSumEven p F 0 : ℤ) = ef002DistCoeff p m 0) ∧
    ((nExpSum p F (-1) 1 : ℤ) + (nExpSum p F 1 1 : ℤ) + (2 : ℤ) * (nExpSumEven p F 2 : ℤ) =
      ef002DistCoeff p m 1) ∧
    ((nExpSum p F (-1) 3 : ℤ) + (nExpSum p F 1 3 : ℤ) + (2 : ℤ) * (nExpSumEven p F 4 : ℤ) =
      ef002DistCoeff p m 2) := by
  classical
  have hfin : Module.finrank (ZMod p) F = m := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rw [Nat.card_eq_fintype_card, Nat.card_zmod, hF] at hpow
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow).symm
  let b : Module.Basis (Fin m) (ZMod p) F := Module.finBasisOfFinrankEq (ZMod p) F hfin
  have hm_odd : Odd m := ⟨t, hm⟩
  have hm5 : 5 ≤ m := by omega
  obtain ⟨hc0, hc1, hc2⟩ := cq02_rank_card (p := p) (by omega) hm ht hF b
  have hrank_card (j : ℕ) (hj : j ≤ 4) :
      #{α : Fin 3 → F | (FiniteField.traceQuadMatrix p 2 α b).rank = m - j} =
        nExpSum p F 1 j + nExpSum p F (-1) j := by
    have hset : (Finset.univ.filter fun α : Fin 3 → F ↦
        (FiniteField.traceQuadMatrix p 2 α b).rank = m - j) =
        expSumTriplesSet p F 1 j ∪ expSumTriplesSet p F (-1) j := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact (mem_union_expSumTriplesSet_iff_rank hp4 hm5 hm_odd hF b hj α).symm
    rw [hset, Finset.card_union_of_disjoint
      (disjoint_expSumTriplesSet hm_odd hF (Or.inl rfl) (Or.inr rfl) (Or.inl (by decide))),
      nExpSum_def, nExpSum_def]
  have hpair_card (j₁ j₂ : ℕ) (hj₁ : j₁ ≤ 4) (hj₂ : j₂ ≤ 4) (hne : m - j₁ ≠ m - j₂) :
      #{α : Fin 3 → F | (FiniteField.traceQuadMatrix p 2 α b).rank = m - j₁ ∨
          (FiniteField.traceQuadMatrix p 2 α b).rank = m - j₂} =
        (nExpSum p F 1 j₁ + nExpSum p F (-1) j₁) +
          (nExpSum p F 1 j₂ + nExpSum p F (-1) j₂) := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint, hrank_card j₁ hj₁, hrank_card j₂ hj₂]
    rw [Finset.disjoint_left]
    intro α hα₁ hα₂
    exact hne ((Finset.mem_filter.mp hα₁).2.symm.trans (Finset.mem_filter.mp hα₂).2)
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hrank_card 0 (by decide)
    rw [Nat.sub_zero, ← nExpSum_one_eq_neg_one hp4 hm_odd hF (by decide : Even 0),
      ← nExpSumEven_def] at h0
    rw [← hc0, h0]; push_cast; ring
  · have h1 := hpair_card 2 1 (by decide) (by decide) (by omega)
    rw [← nExpSum_one_eq_neg_one hp4 hm_odd hF (by decide : Even 2), ← nExpSumEven_def] at h1
    rw [← hc1, h1]; push_cast; ring
  · have h2 := hpair_card 4 3 (by decide) (by decide) (by omega)
    rw [← nExpSum_one_eq_neg_one hp4 hm_odd hF (by decide : Even 4), ← nExpSumEven_def] at h2
    rw [← hc2, h2]; push_cast; ring

/-- **Sharpness witness when $p \equiv 1 \pmod 4$**: over `GaloisField 5 5` ($p = 5$,
$5 \equiv 1 \pmod 4$, $m = 5 = 2 \cdot 2 + 1$), `nExpSumEven 5 (GaloisField 5 5) 0 = 0` while
`0 < ef002DistCoeff 5 5 0`. -/
theorem cq02_mod_four_one_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fintype (GaloisField 5 5) := Fintype.ofFinite (GaloisField 5 5)
    nExpSumEven 5 (GaloisField 5 5) 0 = 0 ∧ 0 < ef002DistCoeff 5 5 0 := by
  intro _ _
  refine ⟨?_, by decide⟩
  rw [nExpSumEven_def, nExpSum_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro α hα
  rw [mem_expSumTriplesSet_even_iff (by decide : Even 0)] at hα
  let b := Module.finBasis (ZMod 5) (GaloisField 5 5)
  have hreal : (expSumQuadPoly 5 (GaloisField 5 5) 2 α).im = 0 := by
    rw [expSumQuadPoly_eq_sum_stdAddChar_traceQuadMatrix (hp := by decide) 2 α b,
      fl002_part_i_mod_four_eq_one (hp4 := by decide) (FiniteField.traceQuadMatrix_isSymm 5 2 α b)]
    simp [Complex.mul_im]
  have him : (expSumQuadPoly 5 (GaloisField 5 5) 2 α).im =
      (5 : ℝ) ^ (((Module.finrank (ZMod 5) (GaloisField 5 5) : ℝ) + (0 : ℝ)) / 2) := by
    rw [hα.2]; simp [Complex.mul_im]
  have hpos : (0 : ℝ) <
      (5 : ℝ) ^ (((Module.finrank (ZMod 5) (GaloisField 5 5) : ℝ) + (0 : ℝ)) / 2) :=
    Real.rpow_pos_of_pos (by norm_num) _
  linarith

private lemma qBinom_sq_eval {p m t : ℕ} (hp : 2 ≤ p) (hm : m = 2 * t + 1) :
    qBinom ((p : ℚ) ^ 2) ((m + 1) / 2) 1 = ((p : ℚ) ^ (m + 1) - 1) / ((p : ℚ) ^ 2 - 1) ∧
    qBinom ((p : ℚ) ^ 2) ((m + 1) / 2) 2 =
      ((p : ℚ) ^ (m + 1) - 1) / ((p : ℚ) ^ 4 - 1) *
        (((p : ℚ) ^ (m - 1) - 1) / ((p : ℚ) ^ 2 - 1)) := by
  set n := (m + 1) / 2
  have hn : n = t + 1 := by omega
  have hp2 : (p : ℚ) ^ 2 - 1 ≠ 0 := by
    have : (4 : ℚ) ≤ (p : ℚ) ^ 2 := by
      have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
      nlinarith
    linarith
  have hp4 : (p : ℚ) ^ 4 - 1 ≠ 0 := by
    have : (16 : ℚ) ≤ (p : ℚ) ^ 4 := by
      have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
      have hp2Q : (4 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hstep1 := qBinom_mul_pow_sub_one_ring ((p : ℚ) ^ 2) n 0
  rw [pow_one, qBinom_zero_right, one_mul, Nat.sub_zero, ← pow_mul,
    show 2 * n = m + 1 by omega] at hstep1
  have h1 : qBinom ((p : ℚ) ^ 2) n 1 = ((p : ℚ) ^ (m + 1) - 1) / ((p : ℚ) ^ 2 - 1) :=
    (eq_div_iff hp2).mpr hstep1
  have hstep2 := qBinom_mul_pow_sub_one_ring ((p : ℚ) ^ 2) n 1
  rw [← pow_mul, show 2 * 2 = 4 by rfl, h1, ← pow_mul,
    show 2 * (n - 1) = m - 1 by omega] at hstep2
  refine ⟨h1, mul_right_cancel₀ hp4 ?_⟩
  rw [hstep2]
  field_simp [hp2, hp4]

/-- **Closed-form rational expression for `ef002DistCoeff p m 2`** ($a_{n-2}$). -/
theorem ef002DistCoeff_two_eq {p m t : ℕ} (hp : 2 ≤ p) (hm : m = 2 * t + 1) :
    (ef002DistCoeff p m 2 : ℚ) =
      ((p : ℚ) ^ (m + 1) - 1) / ((p : ℚ) ^ 4 - 1) *
        (((p : ℚ) ^ (m - 1) - 1) / ((p : ℚ) ^ 2 - 1)) * ((p : ℚ) ^ m - 1) := by
  rw [cast_ef002DistCoeff, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.sub_self, show Nat.choose 0 2 = 0 from rfl, pow_zero, one_mul, qBinom_self,
    show 3 - 2 = 1 from rfl, pow_one, (qBinom_sq_eval hp hm).2]

/-- **Closed-form rational expression for `ef002DistCoeff p m 1`** ($a_{n-1}$). -/
theorem ef002DistCoeff_one_eq {p m t : ℕ} (hp : 2 ≤ p) (hm : m = 2 * t + 1) :
    (ef002DistCoeff p m 1 : ℚ) =
      ((p : ℚ) ^ (m + 1) - 1) / ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ (2 * m) - 1) -
        ((p : ℚ) ^ 2 + 1) * (((p : ℚ) ^ (m + 1) - 1) / ((p : ℚ) ^ 4 - 1)) *
          (((p : ℚ) ^ (m - 1) - 1) / ((p : ℚ) ^ 2 - 1)) * ((p : ℚ) ^ m - 1) := by
  rw [cast_ef002DistCoeff, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  obtain ⟨hq1, hq2⟩ := qBinom_sq_eval hp hm
  have hq21 : qBinom ((p : ℚ) ^ 2) 2 1 = (p : ℚ) ^ 2 + 1 := by
    rw [qBinom_succ_succ, qBinom_succ_succ, qBinom_zero_left_succ, qBinom_zero_right,
      qBinom_zero_right]; ring
  rw [show Nat.choose 0 2 = 0 from rfl, show Nat.choose 1 2 = 0 from rfl, qBinom_self, hq21, hq1,
    hq2, ← pow_mul (p : ℚ) m 2, show m * 2 = 2 * m by ring]
  ring

/-- **Closed-form rational expression for `ef002DistCoeff p m 0`** ($a_n$). -/
theorem ef002DistCoeff_zero_eq {p m t : ℕ} (hp : 2 ≤ p) (hm : m = 2 * t + 1) :
    (ef002DistCoeff p m 0 : ℚ) =
      (p : ℚ) ^ (3 * m) - 1 -
        ((p : ℚ) ^ (m + 1) - 1) / ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ (2 * m) - 1) +
        (p : ℚ) ^ 2 * (((p : ℚ) ^ (m + 1) - 1) / ((p : ℚ) ^ 4 - 1)) *
          (((p : ℚ) ^ (m - 1) - 1) / ((p : ℚ) ^ 2 - 1)) * ((p : ℚ) ^ m - 1) := by
  rw [cast_ef002DistCoeff, show Finset.Icc 0 2 = insert 0 {1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  obtain ⟨hq1, hq2⟩ := qBinom_sq_eval hp hm
  rw [show Nat.choose 0 2 = 0 from rfl, show Nat.choose 1 2 = 0 from rfl, Nat.choose_self,
    qBinom_zero_right, qBinom_zero_right, qBinom_zero_right, qBinom_zero_right, hq1, hq2,
    ← pow_mul (p : ℚ) m 3, ← pow_mul (p : ℚ) m 2, show m * 3 = 3 * m by ring,
    show m * 2 = 2 * m by ring]
  ring

/-- Total distance-distribution sum $a_n + a_{n-1} + a_{n-2} = p^{3m} - 1$ for $m = 2t + 1$. -/
theorem ef002DistCoeff_sum_eq {p m t : ℕ} (hp : 2 ≤ p) (hm : m = 2 * t + 1) :
    ef002DistCoeff p m 0 + ef002DistCoeff p m 1 + ef002DistCoeff p m 2 =
      (p : ℤ) ^ (3 * m) - 1 := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [ef002DistCoeff_zero_eq hp hm, ef002DistCoeff_one_eq hp hm, ef002DistCoeff_two_eq hp hm]
  ring

end Section34DistanceAndCQ02

end Papers.arxiv_1302_0394
