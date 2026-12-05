module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Gao, Qiong Kong, "One generator
   $(1+u)$-quasi twisted codes over $F_2+uF_2$", arXiv:1307.0180 (v1),
   https://arxiv.org/abs/1307.0180. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Fintype.Sum
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.LeeGray

/-!
# Preliminaries and Ambient Carriers for $(1+u)$-QT Codes over $\mathbb{F}_2 + u\mathbb{F}_2$

This module formalizes the foundational algebraic and metric carriers from Section 2 of
Jian Gao and Qiong Kong, *"One generator $(1+u)$-quasi twisted codes over $F_2+uF_2$"*
(`arXiv:1307.0180v1`):

* The finite chain ring $R = \mathbb{F}_2 + u\mathbb{F}_2$ with $u^2 = 0$, modeled on the
  canonical carrier `DualNumber (ZMod 2)` with $u = \mathrm{eps}$.
* The unit $1 + u \in R^\times$ (`oneAddUUnit`), the $(1+u)$-constacyclic shift operator $T$
  on $R^n$ (`TauCeti.constacyclicShift R n oneAddUUnit`), and $(1+u)$-constacyclic codes.
* The quotient ring $S_n = R[x] / (x^n - (1 + u))$ (`S n`), the $R$-module isomorphism
  $\varphi : R^n \simeq_R S_n$ (`phiEquiv n`), the shift-multiplication identity
  $\varphi(T(c)) = \bar{x} \cdot \varphi(c)$, and the equivalence between $(1+u)$-constacyclic
  codes in $R^n$ and ideals of $S_n$ (`isOneAddUConstacyclicCode_iff_ideal`,
  `idealOfConstacyclicCode`).
-/

namespace Papers.arxiv_1307_0180

open Polynomial DualNumber TauCeti

public section

/-- The base field $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z}$. -/
abbrev F2 : Type := ZMod 2

/-- The ring $R = \mathbb{F}_2 + u\mathbb{F}_2$ with $u^2 = 0$, represented canonically as
`DualNumber (ZMod 2)`. -/
abbrev R : Type := DualNumber (ZMod 2)

/-- The nilpotent generator $u \in R = \mathbb{F}_2 + u\mathbb{F}_2$ satisfying $u^2 = 0$. -/
def uElem : R := DualNumber.eps

theorem uElem_def : uElem = (DualNumber.eps : R) := by rfl

@[simp]
theorem uElem_fst : uElem.fst = 0 := by rfl

@[simp]
theorem uElem_snd : uElem.snd = 1 := by rfl

@[simp]
theorem uElem_mul_self : uElem * uElem = 0 := DualNumber.eps_mul_eps

@[simp]
theorem uElem_sq : uElem ^ 2 = 0 := by
  rw [sq, uElem_mul_self]

theorem two_eq_zero_R : (2 : R) = 0 := by
  ext <;> decide

theorem add_self_R (a : R) : a + a = 0 := by
  rcases a with ⟨x, y⟩
  ext <;> fin_cases x <;> fin_cases y <;> decide

theorem neg_eq_self_R (a : R) : -a = a := by
  rcases a with ⟨x, y⟩
  ext <;> fin_cases x <;> fin_cases y <;> decide

theorem sub_eq_add_R (a b : R) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_self_R]

theorem add_self_poly_R (p : R[X]) : p + p = 0 := by
  ext k <;> simp [add_self_F2_val]
where
  add_self_F2_val (a : F2) : a + a = 0 := by fin_cases a <;> decide

theorem neg_eq_self_poly_R (p : R[X]) : -p = p := by
  ext k <;> simp

theorem sub_eq_add_poly_R (p q : R[X]) : p - q = p + q := by
  rw [sub_eq_add_neg, neg_eq_self_poly_R]

@[scoped simp]
theorem add_self_F2 (a : F2) : a + a = 0 := by
  fin_cases a <;> decide

theorem neg_eq_self_F2 (a : F2) : -a = a := by
  fin_cases a <;> rfl

theorem sub_eq_add_F2 (a b : F2) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_self_F2]

theorem add_self_poly_F2 (p : F2[X]) : p + p = 0 := by
  ext k
  simp

theorem neg_eq_self_poly_F2 (p : F2[X]) : -p = p := by
  ext k
  simp

theorem sub_eq_add_poly_F2 (p q : F2[X]) : p - q = p + q := by
  rw [sub_eq_add_neg, neg_eq_self_poly_F2]

@[scoped simp]
theorem algebraMap_F2_R_fst (x : F2) : (algebraMap F2 R x).fst = x := by rfl

@[scoped simp]
theorem algebraMap_F2_R_snd (x : F2) : (algebraMap F2 R x).snd = 0 := by rfl

/-- Every element $a \in R = \mathbb{F}_2 + u\mathbb{F}_2$ decomposes as
$a_0 + u a_1$ with $a_0, a_1 \in \mathbb{F}_2$. -/
theorem eq_algebraMap_add_uElem_mul (a : R) :
    a = algebraMap F2 R a.fst + uElem * algebraMap F2 R a.snd := by
  rcases a with ⟨x, y⟩
  ext <;> fin_cases x <;> fin_cases y <;> decide

/-- Multiplying $a \in R$ by $u$ depends only on its constant component $a_0 \in \mathbb{F}_2$. -/
theorem uElem_mul_eq_uElem_mul_algebraMap (a : R) :
    uElem * a = uElem * algebraMap F2 R a.fst := by
  rcases a with ⟨x, y⟩
  ext <;> fin_cases x <;> fin_cases y <;> decide

/-- An element $a \in R$ satisfies $u a = 0$ if and only if $a.1 = 0$, i.e., $a \in \{0, u\}$. -/
theorem uElem_mul_eq_zero_iff (a : R) :
    uElem * a = 0 ↔ a.fst = 0 := by
  rcases a with ⟨x, y⟩
  constructor
  · intro h
    have h2 := congr_arg TrivSqZeroExt.snd h
    fin_cases x <;> fin_cases y <;> revert h2 <;> decide
  · intro h
    ext <;> fin_cases x <;> fin_cases y <;> revert h <;> decide

/-- If $u a = 0$ in $R$, then $a = 0$ or $a = u$. -/
theorem eq_zero_or_eq_uElem_of_uElem_mul_eq_zero {a : R} (h : uElem * a = 0) :
    a = 0 ∨ a = uElem := by
  rcases a with ⟨x, y⟩
  fin_cases x <;> fin_cases y
  · left; ext <;> decide
  · right; ext <;> decide
  · exfalso
    have h2 := congr_arg TrivSqZeroExt.snd h
    revert h2; decide
  · exfalso
    have h2 := congr_arg TrivSqZeroExt.snd h
    revert h2; decide

/-- The element $1 + u \in R$ is an involution: $(1 + u)(1 + u) = 1$. -/
theorem one_add_uElem_mul_self : (1 + uElem) * (1 + uElem) = 1 := by
  ext <;> decide

/-- The unit $1 + u \in R^\times$ used to define $(1+u)$-constacyclic codes. -/
def oneAddUUnit : Rˣ where
  val := 1 + uElem
  inv := 1 + uElem
  val_inv := one_add_uElem_mul_self
  inv_val := one_add_uElem_mul_self

@[simp]
theorem coe_oneAddUUnit : (oneAddUUnit : R) = 1 + uElem := by rfl

@[simp]
theorem oneAddUUnit_inv : oneAddUUnit⁻¹ = oneAddUUnit := by
  ext
  · rfl
  · rfl

/-- The $(1+u)$-constacyclic shift operator $T : R^n \to R^n$ from Section 2:
$T(c_0, c_1, \ldots, c_{n-1}) = ((1+u)c_{n-1}, c_0, \ldots, c_{n-2})$. -/
abbrev shiftT (n : ℕ) : (Fin n → R) →ₗ[R] (Fin n → R) :=
  TauCeti.constacyclicShift R n oneAddUUnit

/-- The $(1+u)$-constacyclic shift as an $R$-linear equivalence on $R^n$. -/
abbrev shiftTEquiv (n : ℕ) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  TauCeti.constacyclicShiftEquiv R n oneAddUUnit

/-- A linear code $C \le R^n$ is a $(1+u)$-constacyclic code if it is invariant under $T$. -/
abbrev IsOneAddUConstacyclicCode {n : ℕ} (C : LinearCode R (Fin n)) : Prop :=
  TauCeti.IsConstacyclicCode oneAddUUnit C

/-- Since $T^{2n} = \mathrm{id}$ on $R^n$, $T(C) \subseteq C$ is equivalent to $T(C) = C$. -/
theorem isOneAddUConstacyclicCode_iff_map_eq {n : ℕ} (C : LinearCode R (Fin n)) :
    IsOneAddUConstacyclicCode C ↔ C.map (shiftT n) = C := by
  change IsConstacyclicCode oneAddUUnit C ↔ C.map (shiftT n) = C
  rw [TauCeti.isConstacyclicCode_iff_map_le]
  constructor
  · intro hle
    apply le_antisymm hle
    intro v hv
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hv0 : v = 0 := Subsingleton.elim v 0
      rw [hv0]
      exact Submodule.zero_mem _
    · have hpow_mem : ∀ k : ℕ, ((shiftTEquiv n) ^ k) v ∈ C := by
        intro k
        induction k with
        | zero => simpa using hv
        | succ k ihk =>
          rw [pow_succ', mul_apply_eq_comp]
          have hstep : shiftT n (((shiftTEquiv n) ^ k) v) ∈ C := hle ⟨_, ihk, rfl⟩
          simpa [TauCeti.constacyclicShift_def] using hstep
      have h2n : ((shiftTEquiv n) ^ (2 * n)) v = v := by
        ext i
        · rw [TauCeti.constacyclicShiftEquiv_pow_mul]
          simp [sq]
        · rw [TauCeti.constacyclicShiftEquiv_pow_mul]
          simp [sq]
      have hpos : 0 < 2 * n := Nat.mul_pos (by decide) hn
      have hdecomp : 2 * n = (2 * n - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      rw [← h2n, hdecomp, pow_succ', mul_apply_eq_comp]
      refine ⟨((shiftTEquiv n) ^ (2 * n - 1)) v, hpow_mem (2 * n - 1), ?_⟩
      simp [TauCeti.constacyclicShift_def]
  · intro heq
    rw [heq]

/-- The canonical polynomial inclusion $\iota : \mathbb{F}_2[x] \to+* R[x]$. -/
noncomputable def liftF2Poly : F2[X] →+* R[X] :=
  Polynomial.mapRingHom (algebraMap F2 R)

theorem liftF2Poly_def (p : F2[X]) : liftF2Poly p = p.map (algebraMap F2 R) := by rfl

@[simp]
theorem coeff_liftF2Poly (p : F2[X]) (k : ℕ) :
    (liftF2Poly p).coeff k = algebraMap F2 R (p.coeff k) := by
  simp [liftF2Poly_def]

theorem coeff_liftF2Poly_fst (p : F2[X]) (k : ℕ) :
    ((liftF2Poly p).coeff k).fst = p.coeff k := by
  simp [liftF2Poly_def]

theorem coeff_liftF2Poly_snd (p : F2[X]) (k : ℕ) :
    ((liftF2Poly p).coeff k).snd = 0 := by
  simp [liftF2Poly_def]

theorem liftF2Poly_injective : Function.Injective liftF2Poly := by
  intro p q hpq
  ext k
  have hk := congr_arg (fun f : R[X] ↦ (f.coeff k).fst) hpq
  simpa only [coeff_liftF2Poly_fst] using hk

@[simp]
theorem liftF2Poly_eq_zero_iff (p : F2[X]) : liftF2Poly p = 0 ↔ p = 0 :=
  ⟨fun h ↦ liftF2Poly_injective (by simpa using h), fun h ↦ by simp [h]⟩

@[simp]
theorem degree_liftF2Poly (p : F2[X]) : (liftF2Poly p).degree = p.degree := by
  rw [liftF2Poly_def]
  exact Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap F2 R)) p

@[simp]
theorem natDegree_liftF2Poly (p : F2[X]) : (liftF2Poly p).natDegree = p.natDegree := by
  rw [liftF2Poly_def]
  exact Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap F2 R)) p

theorem Monic.liftF2Poly {p : F2[X]} (hp : p.Monic) : (liftF2Poly p).Monic :=
  hp.map (algebraMap F2 R)

@[simp]
theorem liftF2Poly_X : liftF2Poly X = (X : R[X]) := by
  simp [liftF2Poly_def]

@[simp]
theorem liftF2Poly_C (a : F2) : liftF2Poly (C a) = C (algebraMap F2 R a) := by
  simp [liftF2Poly_def]

/-- The constant-part projection $R[x] \to+* \mathbb{F}_2[x]$ (reduction modulo $u$). -/
noncomputable def fstPolyHom : R[X] →+* F2[X] :=
  Polynomial.mapRingHom (TrivSqZeroExt.fstHom F2 F2 F2).toRingHom

theorem fstPolyHom_def (p : R[X]) :
    fstPolyHom p = p.map (TrivSqZeroExt.fstHom F2 F2 F2).toRingHom := by rfl

@[simp]
theorem coeff_fstPolyHom (p : R[X]) (k : ℕ) :
    (fstPolyHom p).coeff k = (p.coeff k).fst := by
  simp [fstPolyHom_def]

@[simp]
theorem fstPolyHom_liftF2Poly (p : F2[X]) : fstPolyHom (liftF2Poly p) = p := by
  ext k
  simp [algebraMap_F2_R_fst]

@[simp]
theorem fstPolyHom_C_uElem : fstPolyHom (C uElem) = 0 := by
  ext k
  rcases k with _ | k <;> simp [Polynomial.coeff_C]

/-- The $u$-coefficient extraction map $R[x] \to \mathbb{F}_2[x]$ sending
$\sum (a_k + u b_k) x^k \mapsto \sum b_k x^k$. -/
noncomputable def sndPoly (p : R[X]) : F2[X] :=
  ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).snd

@[simp]
theorem coeff_sndPoly (p : R[X]) (k : ℕ) :
    (sndPoly p).coeff k = (p.coeff k).snd := by
  change Polynomial.lcoeff F2 k (sndPoly p) = (p.coeff k).snd
  rw [sndPoly, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk]
    · intro hnot
      exact absurd hk hnot
  · rw [Finset.sum_eq_zero]
    · simp only [Polynomial.notMem_support_iff] at hk
      simp [hk]
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [hbk]

@[simp]
theorem sndPoly_zero : sndPoly 0 = 0 := by
  ext k
  simp

@[simp]
theorem sndPoly_add (p q : R[X]) : sndPoly (p + q) = sndPoly p + sndPoly q := by
  ext k
  simp

@[simp]
theorem sndPoly_liftF2Poly (p : F2[X]) : sndPoly (liftF2Poly p) = 0 := by
  ext k
  simp [algebraMap_F2_R_snd]

@[simp]
theorem sndPoly_C_uElem_mul_liftF2Poly (p : F2[X]) :
    sndPoly (C uElem * liftF2Poly p) = p := by
  ext k
  simp [algebraMap_F2_R_fst, algebraMap_F2_R_snd]

/-- Every polynomial $p \in R[x]$ decomposes uniquely as
$p = \iota(p_0) + u \cdot \iota(p_1)$ with $p_0, p_1 \in \mathbb{F}_2[x]$. -/
theorem poly_decomp_R (p : R[X]) :
    p = liftF2Poly (fstPolyHom p) + C uElem * liftF2Poly (sndPoly p) := by
  ext k <;> simp [algebraMap_F2_R_fst, algebraMap_F2_R_snd]

theorem degree_fstPolyHom_le (p : R[X]) : (fstPolyHom p).degree ≤ p.degree :=
  Polynomial.degree_map_le

theorem degree_sndPoly_le (p : R[X]) : (sndPoly p).degree ≤ p.degree := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  rw [coeff_sndPoly]
  have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt hk
  simp [h0]

/-- Multiplying any polynomial $p \in R[x]$ by $u$ depends only on its constant-part
projection `fstPolyHom p`. -/
theorem C_uElem_mul_eq_liftF2Poly_fstPolyHom (p : R[X]) :
    C uElem * p = C uElem * liftF2Poly (fstPolyHom p) := by
  conv_lhs => rw [poly_decomp_R p]
  rw [mul_add, ← mul_assoc, ← C_mul, uElem_mul_self, C_0, zero_mul, add_zero]

/-! ### Quotient Ring $S_n = R[x]/(x^n - (1 + u))$ and Isomorphism $\varphi : R^n \simeq_R S_n$ -/

/-- The modulus polynomial $x^n - (1 + u) \in R[x]$. -/
noncomputable def modulusPoly (n : ℕ) : R[X] :=
  X ^ n - C (1 + uElem)

theorem modulusPoly_def (n : ℕ) : modulusPoly n = X ^ n - C (1 + uElem) := by rfl

theorem monic_modulusPoly (n : ℕ) [NeZero n] : (modulusPoly n).Monic := by
  rw [modulusPoly_def]
  exact Polynomial.monic_X_pow_sub_C (1 + uElem) (NeZero.ne n)

theorem natDegree_modulusPoly (n : ℕ) : (modulusPoly n).natDegree = n := by
  rw [modulusPoly_def]
  exact Polynomial.natDegree_X_pow_sub_C (1 + uElem)

theorem degree_modulusPoly (n : ℕ) [NeZero n] : (modulusPoly n).degree = (n : WithBot ℕ) := by
  rw [modulusPoly_def]
  exact Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 + uElem)

/-- The ideal $(x^n - (1 + u)) \subseteq R[x]$. -/
noncomputable def modulusIdeal (n : ℕ) : Ideal R[X] :=
  Ideal.span {modulusPoly n}

/-- The ambient quotient ring $S_n = R[x] / (x^n - (1 + u))$ from Section 2. -/
abbrev S (n : ℕ) : Type :=
  R[X] ⧸ modulusIdeal n

/-- Canonical quotient homomorphism $R[x] \to+* S_n$. -/
noncomputable def mkS (n : ℕ) : R[X] →+* S n :=
  Ideal.Quotient.mk (modulusIdeal n)

theorem mkS_def (n : ℕ) : mkS n = Ideal.Quotient.mk (modulusIdeal n) := by rfl

/-- The indeterminate $\bar{x} \in S_n$. -/
noncomputable def xS (n : ℕ) : S n :=
  mkS n X

theorem xS_def (n : ℕ) : xS n = mkS n X := by rfl

/-- The nilpotent element $u \in S_n$. -/
noncomputable def uS (n : ℕ) : S n :=
  mkS n (C uElem)

theorem uS_def (n : ℕ) : uS n = mkS n (C uElem) := by rfl

theorem S_induction_on {n : ℕ} {P : S n → Prop} (s : S n)
    (h : ∀ p : R[X], P (mkS n p)) : P s := by
  induction s using Submodule.Quotient.induction_on with
  | H p => exact h p

@[simp]
theorem uS_mul_self (n : ℕ) : uS n * uS n = 0 := by
  rw [uS, ← map_mul, ← Polynomial.C_mul, uElem_mul_self]
  simp

@[simp]
theorem uS_sq (n : ℕ) : uS n ^ 2 = 0 := by
  rw [sq, uS_mul_self]

theorem mkS_eq_zero_iff_dvd (n : ℕ) (p : R[X]) :
    mkS n p = 0 ↔ modulusPoly n ∣ p := by
  rw [mkS_def, Ideal.Quotient.eq_zero_iff_mem, modulusIdeal, Ideal.mem_span_singleton]

@[simp]
theorem mkS_modulusPoly (n : ℕ) : mkS n (modulusPoly n) = 0 :=
  (mkS_eq_zero_iff_dvd n (modulusPoly n)).mpr dvd_rfl

/-- In $S_n$, $\bar{x}^n = 1 + u$. -/
theorem xS_pow_eq_one_add_uS (n : ℕ) : (xS n) ^ n = 1 + uS n := by
  have h0 : mkS n (modulusPoly n) = 0 := mkS_modulusPoly n
  rw [modulusPoly_def, map_sub, map_pow, Polynomial.C_add, Polynomial.C_1,
    map_add, map_one, sub_eq_zero] at h0
  exact h0

/-- In $S_n$, $\bar{x}^n - 1 = u$. -/
theorem xS_pow_sub_one_eq_uS (n : ℕ) : (xS n) ^ n - 1 = uS n := by
  rw [xS_pow_eq_one_add_uS, add_sub_cancel_left]

/-- For $X^n - 1 \in \mathbb{F}_2[x]$, its image in $S_n$ is $u$. -/
theorem mkS_liftF2Poly_X_pow_sub_one (n : ℕ) :
    mkS n (liftF2Poly (X ^ n - 1)) = uS n := by
  rw [map_sub, map_pow, liftF2Poly_X, map_one, map_sub, map_pow, map_one]
  exact xS_pow_sub_one_eq_uS n

private lemma monic_degree_le_of_dvd_R {m p : R[X]} (hm : m.Monic) (hdvd : m ∣ p) (hp : p ≠ 0) :
    m.degree ≤ p.degree := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : q ≠ 0 := by
    rintro rfl
    exact hp (mul_zero m)
  rw [mul_comm m q, hm.degree_mul]
  exact le_add_of_nonneg_left (Polynomial.zero_le_degree_iff.mpr hq)

private lemma degree_smul_le_R (r : R) (p : R[X]) : (r • p).degree ≤ p.degree := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_degree_lt hk,
    mul_zero]

/-- A polynomial $p \in R[x]$ of degree $< n$ maps to $0$ in $S_n$ if and only if $p = 0$. -/
theorem mkS_eq_zero_iff_of_degree_lt {n : ℕ} [NeZero n] {p : R[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    mkS n p = 0 ↔ p = 0 := by
  constructor
  · intro h0
    rw [mkS_eq_zero_iff_dvd] at h0
    by_contra hne
    have hdeg := monic_degree_le_of_dvd_R (monic_modulusPoly n) h0 hne
    rw [degree_modulusPoly n] at hdeg
    exact not_lt_of_ge hdeg hp
  · intro h0
    simp [h0]

/-- Two polynomials $p, q \in R[x]$ of degree $< n$ have equal images in $S_n$ if and only if
$p = q$. -/
theorem mkS_eq_iff_of_degree_lt {n : ℕ} [NeZero n] {p q : R[X]}
    (hp : p.degree < (n : WithBot ℕ)) (hq : q.degree < (n : WithBot ℕ)) :
    mkS n p = mkS n q ↔ p = q := by
  rw [← sub_eq_zero, ← map_sub, mkS_eq_zero_iff_of_degree_lt (lt_of_le_of_lt (degree_sub_le p q)
    (max_lt hp hq)), sub_eq_zero]

/-- Reduction modulo the monic polynomial $x^n - (1 + u)$ preserves the image in $S_n$. -/
theorem mkS_modByMonic (n : ℕ) (p : R[X]) :
    mkS n (p %ₘ modulusPoly n) = mkS n p := by
  have hdiv := Polynomial.modByMonic_add_div p (modulusPoly n)
  have h0 : mkS n (p %ₘ modulusPoly n + modulusPoly n * (p /ₘ modulusPoly n)) = mkS n p :=
    congr_arg (mkS n) hdiv
  rw [map_add, map_mul, mkS_modulusPoly, zero_mul, add_zero] at h0
  exact h0

private lemma smul_modByMonic_R (r : R) (p : R[X]) (m : R[X]) (hm : m.Monic) :
    (r • p) %ₘ m = r • (p %ₘ m) := by
  have h1 := Polynomial.modByMonic_add_div (r • p) m
  have h2 := Polynomial.modByMonic_add_div p m
  have h3 : r • (p %ₘ m) + m * (r • (p /ₘ m)) = r • p := by
    calc
      r • (p %ₘ m) + m * (r • (p /ₘ m)) = r • (p %ₘ m + m * (p /ₘ m)) := by
        rw [smul_add, mul_smul_comm]
      _ = r • p := by rw [h2]
  have hsub : r • (p %ₘ m) - (r • p) %ₘ m = m * ((r • p) /ₘ m - r • (p /ₘ m)) := by
    calc
      r • (p %ₘ m) - (r • p) %ₘ m
          = (r • (p %ₘ m) + m * (r • (p /ₘ m))) - ((r • p) %ₘ m + m * ((r • p) /ₘ m)) +
              m * ((r • p) /ₘ m - r • (p /ₘ m)) := by ring
      _ = r • p - r • p + m * ((r • p) /ₘ m - r • (p /ₘ m)) := by rw [h3, h1]
      _ = m * ((r • p) /ₘ m - r • (p /ₘ m)) := by simp
  by_contra hne
  have hne' : r • (p %ₘ m) - (r • p) %ₘ m ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hdeg1 : (r • (p %ₘ m) - (r • p) %ₘ m).degree < m.degree := by
    apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (degree_smul_le_R r _) (Polynomial.degree_modByMonic_lt p hm)
    · exact Polynomial.degree_modByMonic_lt (r • p) hm
  have hdvd : m ∣ r • (p %ₘ m) - (r • p) %ₘ m := ⟨_, hsub⟩
  exact not_lt_of_ge (monic_degree_le_of_dvd_R hm hdvd hne') hdeg1

/-- The $R$-linear map $\varphi : R^n \to_R S_n$ sending
$(c_0, c_1, \ldots, c_{n-1}) \mapsto \overline{c_0 + c_1 x + \cdots + c_{n-1} x^{n-1}}$. -/
noncomputable def phiMap (n : ℕ) : (Fin n → R) →ₗ[R] S n :=
  ((modulusIdeal n).restrictScalars R).mkQ.comp (TauCeti.codewordToPoly (R := R) (n := n))

theorem phiMap_apply (n : ℕ) (c : Fin n → R) :
    phiMap n c = mkS n (TauCeti.codewordToPoly c) := by rfl

/-- Auxiliary $R$-linear remainder map `p ↦ p %ₘ modulusPoly n`. -/
noncomputable def modModulusLin (n : ℕ) [NeZero n] : R[X] →ₗ[R] R[X] where
  toFun p := p %ₘ modulusPoly n
  map_add' p q := Polynomial.add_modByMonic p q
  map_smul' r p := smul_modByMonic_R r p (modulusPoly n) (monic_modulusPoly n)

/-- The inverse $R$-linear map $S_n \to_R R^n$ taking the unique representative of degree $< n$. -/
noncomputable def phiInvMap (n : ℕ) [NeZero n] : S n →ₗ[R] (Fin n → R) :=
  ((modulusIdeal n).restrictScalars R).liftQ
    ((TauCeti.polyToCodeword (R := R) n).comp (modModulusLin n))
    (by
      intro p hp
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      change TauCeti.polyToCodeword n (p %ₘ modulusPoly n) = 0
      have hp' : p ∈ modulusIdeal n := hp
      rw [modulusIdeal, Ideal.mem_span_singleton] at hp'
      have hmod : p %ₘ modulusPoly n = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd (monic_modulusPoly n)).mpr hp'
      rw [hmod, map_zero])

private lemma phiInvMap_mkS (n : ℕ) [NeZero n] (p : R[X]) :
    phiInvMap n (mkS n p) = TauCeti.polyToCodeword n (p %ₘ modulusPoly n) := rfl

private lemma phiMap_comp_phiInvMap (n : ℕ) [NeZero n] :
    (phiMap n).comp (phiInvMap n) = LinearMap.id := by
  apply LinearMap.ext
  intro s
  induction s using Submodule.Quotient.induction_on with
  | H p =>
    change (phiMap n) ((phiInvMap n) (mkS n p)) = mkS n p
    rw [phiInvMap_mkS, phiMap_apply]
    have hdeg : (p %ₘ modulusPoly n).degree < (n : WithBot ℕ) := by
      rw [← degree_modulusPoly n]
      exact Polynomial.degree_modByMonic_lt p (monic_modulusPoly n)
    rw [TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg]
    exact mkS_modByMonic n p

private lemma phiInvMap_comp_phiMap (n : ℕ) [NeZero n] :
    (phiInvMap n).comp (phiMap n) = LinearMap.id := by
  apply LinearMap.ext
  intro c
  change (phiInvMap n) ((phiMap n) c) = c
  rw [phiMap_apply, phiInvMap_mkS]
  have hdeg : (TauCeti.codewordToPoly c).degree < (n : WithBot ℕ) :=
    TauCeti.degree_codewordToPoly_lt c
  have hmod : TauCeti.codewordToPoly c %ₘ modulusPoly n = TauCeti.codewordToPoly c := by
    apply (Polynomial.modByMonic_eq_self_iff (monic_modulusPoly n)).mpr
    rw [degree_modulusPoly n]
    exact hdeg
  rw [hmod, TauCeti.polyToCodeword_codewordToPoly]

/-- The canonical $R$-module isomorphism $\varphi : R^n \simeq_R S_n$ from Section 2. -/
noncomputable def phiEquiv (n : ℕ) [NeZero n] : (Fin n → R) ≃ₗ[R] S n :=
  LinearEquiv.ofLinearMap (phiMap n) (phiInvMap n)
    (phiMap_comp_phiInvMap n) (phiInvMap_comp_phiMap n)

theorem phiEquiv_apply (n : ℕ) [NeZero n] (c : Fin n → R) :
    phiEquiv n c = mkS n (TauCeti.codewordToPoly c) := by rfl

theorem phiEquiv_symm_mkS (n : ℕ) [NeZero n] (p : R[X]) :
    (phiEquiv n).symm (mkS n p) = TauCeti.polyToCodeword n (p %ₘ modulusPoly n) := by rfl

/-- Under $\varphi : R^n \simeq_R S_n$, the $(1+u)$-constacyclic shift $T$ corresponds to
multiplication by $\bar{x} \in S_n$: $\varphi(T(c)) = \bar{x} \cdot \varphi(c)$. -/
theorem phiEquiv_shiftT {n : ℕ} [NeZero n] (c : Fin n → R) :
    phiEquiv n (shiftT n c) = xS n * phiEquiv n c := by
  rw [phiEquiv_apply, phiEquiv_apply, xS]
  rw [TauCeti.codewordToPoly_constacyclicShift]
  simp only [coe_oneAddUUnit, map_sub, map_mul]
  change mkS n X * mkS n (codewordToPoly c) -
      mkS n (Polynomial.C _) * mkS n (modulusPoly n) = mkS n X * mkS n (codewordToPoly c)
  rw [mkS_modulusPoly, mul_zero, sub_zero]

/-- A linear code $C \le R^n$ is a $(1+u)$-constacyclic code if and only if $\varphi(C)$ is closed
under multiplication by elements of $S_n$ (i.e., forms an ideal of $S_n$). -/
theorem isOneAddUConstacyclicCode_iff_ideal {n : ℕ} [NeZero n] (C : LinearCode R (Fin n)) :
    IsOneAddUConstacyclicCode C ↔
      ∀ s : S n, ∀ y ∈ C.map (phiEquiv n).toLinearMap, s * y ∈ C.map (phiEquiv n).toLinearMap := by
  constructor
  · intro hC s y hy
    rcases hy with ⟨c, hc, hyc⟩
    rw [← hyc]
    induction s using Submodule.Quotient.induction_on with
    | H p =>
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        change mkS n (p + q) * phiEquiv n c ∈ _
        rw [map_add, add_mul]
        exact Submodule.add_mem _ ihp ihq
      | monomial k r =>
        change mkS n (monomial k r) * phiEquiv n c ∈ _
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_assoc]
        have hxpow : ∀ m : ℕ, (mkS n X) ^ m * phiEquiv n c ∈ C.map (phiEquiv n).toLinearMap := by
          intro m
          induction m with
          | zero =>
            simp only [pow_zero, one_mul]
            exact ⟨c, hc, rfl⟩
          | succ m ihm =>
            rcases ihm with ⟨c', hc', hce⟩
            change c' ∈ C at hc'
            change phiEquiv n c' = (mkS n X) ^ m * phiEquiv n c at hce
            rw [pow_succ', mul_assoc, ← hce, ← xS, ← phiEquiv_shiftT]
            exact ⟨shiftT n c', hC c' hc', rfl⟩
        rcases hxpow k with ⟨c₁, hc₁, hce₁⟩
        change c₁ ∈ C at hc₁
        change phiEquiv n c₁ = (mkS n X) ^ k * phiEquiv n c at hce₁
        rw [← hce₁]
        have hsmul : mkS n (Polynomial.C r) * phiEquiv n c₁ = phiEquiv n (r • c₁) := by
          rw [phiEquiv_apply, phiEquiv_apply, ← map_mul, ← Polynomial.smul_eq_C_mul,
            ← LinearMap.map_smul]
        rw [hsmul]
        exact ⟨r • c₁, C.smul_mem r hc₁, rfl⟩
  · intro hideal c hc
    have hmem : xS n * phiEquiv n c ∈ C.map (phiEquiv n).toLinearMap :=
      hideal (xS n) (phiEquiv n c) ⟨c, hc, rfl⟩
    rw [← phiEquiv_shiftT] at hmem
    rcases hmem with ⟨c', hc', hce⟩
    exact (phiEquiv n).injective hce ▸ hc'

/-- The ideal of $S_n$ corresponding to a $(1+u)$-constacyclic code $C \le R^n$. -/
noncomputable def idealOfConstacyclicCode {n : ℕ} [NeZero n]
    (C : LinearCode R (Fin n)) (hC : IsOneAddUConstacyclicCode C) : Ideal (S n) where
  carrier := (C.map (phiEquiv n).toLinearMap : Set (S n))
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' s {y} hy := (isOneAddUConstacyclicCode_iff_ideal C).mp hC s y hy

end

end Papers.arxiv_1307_0180
