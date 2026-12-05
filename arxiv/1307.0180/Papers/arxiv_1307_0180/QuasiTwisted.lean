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

public import Papers.arxiv_1307_0180.ConstacyclicTypes

/-!
# Section 3: One-Generator $(1+u)$-Quasi-Twisted Codes of Types $A_1$ and $A_2$

This module formalizes Section 3 (Theorems 3.1 and 3.2) of
Jian Gao and Qiong Kong, *"One generator $(1+u)$-quasi twisted codes over $F_2+uF_2$"*
(`arXiv:1307.0180v1`):

* Shift compatibility $\rho(T^l(v)) = \bar{x} \cdot \rho(v)$ (`qtBlockExtract_shiftTEquiv_pow`,
  `rhoEquiv_shiftTEquiv_pow`) and full equivalence between index-$l$ $(1+u)$-quasi-twisted codes in
  $R^{n l}$ and $S_n$-submodules of $S_n^l$ (`isQuasiTwistedCode_iff_smul_xS`,
  `isQuasiTwistedCode_iff_smul_S`, `submoduleOfQTCode`, `isQuasiTwistedCode_qtCodeOfSubmodule`,
  `isQuasiTwistedCode_oneGenQTCode`).
* **Theorem 3.1** (Type $A_1$ one-generator $(1+u)$-QT codes):
  spanning `((oneGenQTSubmodule (typeA1Gen n gVec)).restrictScalars R) =
  Submodule.span R (S1 ∪ S2)` (`theorem_3_1_span`), automatic coprimality from the Type $A_1$
  hypothesis (`typeA1_coprime_of_exists_isTypeA1Ideal`), disjointness
  $\mathrm{Span}_R(S_1) \cap \mathrm{Span}_R(S_2) = \{0\}$ (`theorem_3_1_disjoint`), and exact
  cardinality $|C| = 4^r 2^{n - r}$ (`theorem_3_1_natCard`).
* **Theorem 3.2** (Type $A_2$ one-generator $(1+u)$-QT codes):
  spanning (`theorem_3_2_span`), unique $\mathbb{F}_2$-linear representation / minimality of
  $S = \{G, xG, \ldots, x^{r-1}G\}$ (`theorem_3_2_linearIndependent`), and exact cardinality
  $|C| = 2^r$ (`theorem_3_2_natCard`).
-/

namespace Papers.arxiv_1307_0180

open Polynomial DualNumber TauCeti

public section

/-! ### Shift Compatibility of $\rho : R^{n l} \simeq_R S_n^l$ and $(1+u)$-QT Characterization -/

private lemma cyclicShiftPerm_pow_apply_val_local {m : ℕ} [NeZero m] (k : ℕ) (x : Fin m) :
    (((TauCeti.cyclicShiftPerm m) ^ k) x : ℕ) = ((x : ℕ) + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih,
      Nat.mod_add_mod, Nat.add_assoc]

/-- Applying the $l$-th power of the $(1+u)$-constacyclic shift on $R^{n l}$ and extracting the
$j$-th column coincides with applying the $(1+u)$-constacyclic shift $T$ on $R^n$ to the $j$-th
column. -/
theorem qtBlockExtract_shiftTEquiv_pow (n l : ℕ) [NeZero n] [NeZero l]
    (v : Fin (n * l) → R) (j : Fin l) :
    qtBlockExtract n l j (((shiftTEquiv (n * l)) ^ l) v) =
      shiftT n (qtBlockExtract n l j v) := by
  have hn : 0 < n := NeZero.pos n
  have hl : 0 < l := NeZero.pos l
  have : NeZero (n * l) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne l)⟩
  funext i
  rw [qtBlockExtract_apply, TauCeti.constacyclicShift_apply, qtBlockExtract_apply]
  set i' : Fin n := (TauCeti.cyclicShiftPerm n).symm i
  set x : Fin (n * l) := qtIndexEquiv n l (i', j)
  have hx_val : (x : ℕ) = (i' : ℕ) * l + (j : ℕ) := qtIndexEquiv_apply_val n l i' j
  have hi'_val : (i' : ℕ) = ((i : ℕ) + (n - 1)) % n :=
    TauCeti.cyclicShiftPerm_symm_apply_val i
  split_ifs with hi0
  · have hi'_eq : (i' : ℕ) = n - 1 := by
      rw [hi'_val, hi0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)]
    have hxl : (x : ℕ) + l = (j : ℕ) + n * l := by
      rw [hx_val, hi'_eq]
      have h1 : (n - 1) * l + l = n * l := by
        calc
          (n - 1) * l + l = ((n - 1) + 1) * l := by ring
          _ = n * l := by rw [Nat.sub_add_cancel hn]
      omega
    have hshift : ((TauCeti.cyclicShiftPerm (n * l)) ^ l) x = qtIndexEquiv n l (i, j) := by
      ext
      rw [cyclicShiftPerm_pow_apply_val_local, hxl, qtIndexEquiv_apply_val, hi0, zero_mul,
        zero_add, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left l hn))
    have hdiv : ((x : ℕ) + l) / (n * l) = 1 := by
      rw [hxl, Nat.add_div_right _ (Nat.mul_pos hn hl),
        Nat.div_eq_of_lt (lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left l hn)), zero_add]
    rw [← hshift, TauCeti.constacyclicShiftEquiv_pow_apply_shift, hdiv, pow_one]
  · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
    have hi'_eq : (i' : ℕ) = (i : ℕ) - 1 := by
      have hsum : (i : ℕ) + (n - 1) = ((i : ℕ) - 1) + n := by omega
      have hlt : (i : ℕ) - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2
      rw [hi'_val, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have hxl : (x : ℕ) + l = (i : ℕ) * l + (j : ℕ) := by
      rw [hx_val, hi'_eq]
      have h1 : ((i : ℕ) - 1) * l + l = (i : ℕ) * l := by
        calc
          ((i : ℕ) - 1) * l + l = (((i : ℕ) - 1) + 1) * l := by ring
          _ = (i : ℕ) * l := by rw [Nat.sub_add_cancel hi_pos]
      omega
    have hlt_nl : (i : ℕ) * l + (j : ℕ) < n * l := by
      rw [← qtIndexEquiv_apply_val n l i j]
      exact (qtIndexEquiv n l (i, j)).2
    have hshift : ((TauCeti.cyclicShiftPerm (n * l)) ^ l) x = qtIndexEquiv n l (i, j) := by
      ext
      rw [cyclicShiftPerm_pow_apply_val_local, hxl, qtIndexEquiv_apply_val,
        Nat.mod_eq_of_lt hlt_nl]
    have hdiv : ((x : ℕ) + l) / (n * l) = 0 := by
      rw [hxl, Nat.div_eq_of_lt hlt_nl]
    rw [← hshift, TauCeti.constacyclicShiftEquiv_pow_apply_shift, hdiv, pow_zero,
      Units.val_one, mul_one]

/-- Under $\rho : R^{n l} \simeq_R S_n^l$, the $l$-th iterate $T^l$ of the $(1+u)$-constacyclic
shift corresponds to scalar multiplication by $\bar{x} \in S_n$. -/
theorem rhoEquiv_shiftTEquiv_pow (n l : ℕ) [NeZero n] [NeZero l]
    (v : Fin (n * l) → R) :
    rhoEquiv n l (((shiftTEquiv (n * l)) ^ l) v) = xS n • rhoEquiv n l v := by
  ext j
  rw [rhoEquiv_apply, qtBlockExtract_shiftTEquiv_pow, phiEquiv_shiftT,
    Pi.smul_apply, smul_eq_mul, rhoEquiv_apply]

/-- A linear code $C \le R^{n l}$ is an index-$l$ $(1+u)$-quasi-twisted code if and only if its
image $\rho(C) \le S_n^l$ is closed under multiplication by $\bar{x} \in S_n$. -/
theorem isQuasiTwistedCode_iff_smul_xS {n l : ℕ} [NeZero n] [NeZero l]
    (C : LinearCode R (Fin (n * l))) :
    TauCeti.IsQuasiTwistedCode oneAddUUnit l C ↔
      ∀ f ∈ C.map (rhoEquiv n l).toLinearMap,
        xS n • f ∈ C.map (rhoEquiv n l).toLinearMap := by
  rw [TauCeti.isQuasiTwistedCode_iff]
  constructor
  · intro hC f hf
    rcases hf with ⟨v, hv, rfl⟩
    refine ⟨((shiftTEquiv (n * l)) ^ l) v, hC v hv, ?_⟩
    exact rhoEquiv_shiftTEquiv_pow n l v
  · intro h v hv
    have hf : rhoEquiv n l v ∈ C.map (rhoEquiv n l).toLinearMap := ⟨v, hv, rfl⟩
    rcases h (rhoEquiv n l v) hf with ⟨w, hw, hw_eq⟩
    rw [← rhoEquiv_shiftTEquiv_pow] at hw_eq
    have hvw : w = ((shiftTEquiv (n * l)) ^ l) v := (rhoEquiv n l).injective hw_eq
    exact hvw ▸ hw

/-- A linear code $C \le R^{n l}$ is an index-$l$ $(1+u)$-quasi-twisted code if and only if its
image $\rho(C) \le S_n^l$ is closed under scalar multiplication by all elements of $S_n$ (i.e.,
forms an $S_n$-submodule of $S_n^l$). -/
theorem isQuasiTwistedCode_iff_smul_S {n l : ℕ} [NeZero n] [NeZero l]
    (C : LinearCode R (Fin (n * l))) :
    TauCeti.IsQuasiTwistedCode oneAddUUnit l C ↔
      ∀ s : S n, ∀ f ∈ C.map (rhoEquiv n l).toLinearMap,
        s • f ∈ C.map (rhoEquiv n l).toLinearMap := by
  rw [isQuasiTwistedCode_iff_smul_xS]
  constructor
  · intro hxS s f hf
    rcases f2ToS_surjective n s with ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, add_smul]
      exact Submodule.add_mem _ ihp ihq
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, f2ToS_X, mul_smul]
      have hxpow : ∀ m : ℕ, (xS n ^ m) • f ∈ C.map (rhoEquiv n l).toLinearMap := by
        intro m
        induction m with
        | zero => simpa using hf
        | succ m ihm =>
          rw [pow_succ', mul_smul]
          exact hxS _ ihm
      have hsmul : (f2ToS n (Polynomial.C a)) • ((xS n ^ k) • f) =
          (algebraMap F2 R a) • ((xS n ^ k) • f) := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, f2ToS_apply, liftF2Poly_C]
        generalize xS n ^ k * f j = y
        induction y using S_induction_on with
        | h q =>
          rw [mkS_def]
          change Ideal.Quotient.mk (modulusIdeal n) (Polynomial.C (algebraMap F2 R a)) *
              Ideal.Quotient.mk (modulusIdeal n) q =
            Ideal.Quotient.mk (modulusIdeal n) ((algebraMap F2 R a) • q)
          rw [← map_mul, Polynomial.smul_eq_C_mul]
      rw [hsmul]
      exact Submodule.smul_mem _ (algebraMap F2 R a) (hxpow k)
  · intro hS f hf
    exact hS (xS n) f hf

/-- The $S_n$-submodule of $S_n^l$ corresponding to an index-$l$ $(1+u)$-quasi-twisted code
$C \le R^{n l}$ under $\rho : R^{n l} \simeq_R S_n^l$. -/
noncomputable def submoduleOfQTCode {n l : ℕ} [NeZero n] [NeZero l]
    (C : LinearCode R (Fin (n * l))) (hC : TauCeti.IsQuasiTwistedCode oneAddUUnit l C) :
    Submodule (S n) (Fin l → S n) where
  carrier := (C.map (rhoEquiv n l).toLinearMap : Set (Fin l → S n))
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' s {f} hf := (isQuasiTwistedCode_iff_smul_S C).mp hC s f hf

/-- Every $S_n$-submodule $M \le S_n^l$ defines an index-$l$ $(1+u)$-quasi-twisted code
$\rho^{-1}(M) \le R^{n l}$. -/
theorem isQuasiTwistedCode_qtCodeOfSubmodule {n l : ℕ} [NeZero n] [NeZero l]
    (M : Submodule (S n) (Fin l → S n)) :
    TauCeti.IsQuasiTwistedCode oneAddUUnit l (qtCodeOfSubmodule M) := by
  rw [TauCeti.isQuasiTwistedCode_iff]
  intro v hv
  rw [mem_qtCodeOfSubmodule_iff] at hv ⊢
  rw [rhoEquiv_shiftTEquiv_pow]
  exact M.smul_mem (xS n) hv

/-- Every one-generator submodule $S_n G \le S_n^l$ defines an index-$l$ $(1+u)$-quasi-twisted
code `oneGenQTCode G` in $R^{n l}$. -/
theorem isQuasiTwistedCode_oneGenQTCode {n l : ℕ} [NeZero n] [NeZero l]
    (G : Fin l → S n) :
    TauCeti.IsQuasiTwistedCode oneAddUUnit l (oneGenQTCode G) := by
  rw [oneGenQTCode_def]
  exact isQuasiTwistedCode_qtCodeOfSubmodule (oneGenQTSubmodule G)

/-! ### Polynomial and GCD Helpers for One-Generator $(1+u)$-QT Codes -/

private noncomputable def qtGcdList (m : F2[X]) : ∀ {l : ℕ}, (Fin l → F2[X]) → F2[X]
  | 0, _ => m
  | _ + 1, gVec => EuclideanDomain.gcd (gVec 0) (qtGcdList m (fun i ↦ gVec i.succ))

private lemma qtGcdList_dvd_init (m : F2[X]) :
    ∀ {l : ℕ} (gVec : Fin l → F2[X]), qtGcdList m gVec ∣ m
  | 0, _ => dvd_rfl
  | _ + 1, gVec =>
    dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (qtGcdList_dvd_init m (fun i ↦ gVec i.succ))

private lemma qtGcdList_dvd_vec (m : F2[X]) :
    ∀ {l : ℕ} (gVec : Fin l → F2[X]) (i : Fin l), qtGcdList m gVec ∣ gVec i
  | 0, _, i => Fin.elim0 i
  | _ + 1, gVec, i =>
    i.cases (EuclideanDomain.gcd_dvd_left _ _) (fun j ↦
      dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
        (qtGcdList_dvd_vec m (fun k ↦ gVec k.succ) j))

private lemma dvd_qtGcdList (m : F2[X]) :
    ∀ {l : ℕ} (gVec : Fin l → F2[X]) (d : F2[X]),
      (∀ i, d ∣ gVec i) → d ∣ m → d ∣ qtGcdList m gVec
  | 0, _, _, _, hdm => hdm
  | _ + 1, gVec, d, hvec, hdm =>
    EuclideanDomain.dvd_gcd (hvec 0)
      (dvd_qtGcdList m (fun i ↦ gVec i.succ) d (fun i ↦ hvec i.succ) hdm)

/-- The canonical monic greatest common divisor $\gcd(g_0, \ldots, g_{l-1}, x^n - 1)$ in
$\mathbb{F}_2[x]$. -/
noncomputable def qtGcdPoly (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) : F2[X] :=
  normalize (qtGcdList (X ^ n - 1) gVec)

theorem qtGcdPoly_dvd_X_pow_sub_one (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) :
    qtGcdPoly n gVec ∣ (X ^ n - 1 : F2[X]) :=
  normalize_dvd_iff.mpr (qtGcdList_dvd_init (X ^ n - 1) gVec)

theorem qtGcdPoly_dvd_gVec (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) (i : Fin l) :
    qtGcdPoly n gVec ∣ gVec i :=
  normalize_dvd_iff.mpr (qtGcdList_dvd_vec (X ^ n - 1) gVec i)

theorem dvd_qtGcdPoly (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) (d : F2[X])
    (hvec : ∀ i, d ∣ gVec i) (hd : d ∣ (X ^ n - 1 : F2[X])) :
    d ∣ qtGcdPoly n gVec :=
  dvd_normalize_iff.mpr (dvd_qtGcdList (X ^ n - 1) gVec d hvec hd)

theorem qtGcdPoly_monic (n : ℕ) [NeZero n] {l : ℕ} (gVec : Fin l → F2[X]) :
    (qtGcdPoly n gVec).Monic := by
  have hm : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hne : qtGcdList (X ^ n - 1) gVec ≠ 0 := by
    intro h0
    have hdvd := qtGcdList_dvd_init (X ^ n - 1) gVec
    rw [h0] at hdvd
    exact hm.ne_zero (zero_dvd_iff.mp hdvd)
  exact Polynomial.monic_normalize hne

private lemma dvd_of_mul_dvd_of_gcd_cond {l : ℕ} {m g A : F2[X]} {v : Fin l → F2[X]}
    (hm0 : m ≠ 0)
    (hgcd : ∀ d : F2[X], (∀ i, d ∣ v i) → d ∣ m → d ∣ g)
    (hdiv : ∀ i, m ∣ A * v i) :
    m ∣ A * g := by
  let c : F2[X] := EuclideanDomain.gcd m A
  rcases EuclideanDomain.gcd_dvd_left m A with ⟨d, hd⟩
  rcases EuclideanDomain.gcd_dvd_right m A with ⟨a, ha⟩
  change m = c * d at hd
  change A = c * a at ha
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hd
    exact hm0 hd
  have hbez := EuclideanDomain.gcd_eq_gcd_ab m A
  change c = m * EuclideanDomain.gcdA m A + A * EuclideanDomain.gcdB m A at hbez
  have hcop : IsCoprime d a := by
    refine ⟨EuclideanDomain.gcdA m A, EuclideanDomain.gcdB m A, ?_⟩
    apply mul_left_cancel₀ hc0
    calc
      c * (EuclideanDomain.gcdA m A * d + EuclideanDomain.gcdB m A * a)
          = (c * d) * EuclideanDomain.gcdA m A + (c * a) * EuclideanDomain.gcdB m A := by ring
      _ = m * EuclideanDomain.gcdA m A + A * EuclideanDomain.gcdB m A := by rw [← hd, ← ha]
      _ = c * 1 := by rw [← hbez, mul_one]
  have hdv : ∀ i, d ∣ v i := by
    intro i
    have h1 : c * d ∣ c * (a * v i) := by
      calc
        c * d = m := hd.symm
        _ ∣ A * v i := hdiv i
        _ = c * (a * v i) := by rw [ha, mul_assoc]
    have h2 : d ∣ a * v i := (mul_dvd_mul_iff_left hc0).mp h1
    exact hcop.dvd_of_dvd_mul_left h2
  have hdm : d ∣ m := ⟨c, by rw [hd, mul_comm]⟩
  have hdg : d ∣ g := hgcd d hdv hdm
  calc
    m = c * d := hd
    _ ∣ c * g := mul_dvd_mul_left c hdg
    _ ∣ A * g := mul_dvd_mul_right ⟨a, ha⟩ g

private lemma mul_divByMonic_eq_of_dvd {A : Type*} [CommRing A] {p g : A[X]}
    (hg : g.Monic) (hdvd : g ∣ p) :
    g * (p /ₘ g) = p := by
  have h1 := Polynomial.modByMonic_add_div p g
  have h0 : p %ₘ g = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr hdvd
  rw [h0, zero_add] at h1
  exact h1

private lemma monic_divByMonic_of_dvd {n : ℕ} [NeZero n] {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) :
    ((X ^ n - 1 : F2[X]) /ₘ g).Monic := by
  have hm : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hmul : g * ((X ^ n - 1 : F2[X]) /ₘ g) = X ^ n - 1 :=
    mul_divByMonic_eq_of_dvd hg_monic hg_dvd
  rw [Polynomial.Monic.def]
  have hlc : (g * ((X ^ n - 1 : F2[X]) /ₘ g)).leadingCoeff = 1 := by
    rw [hmul]
    exact hm.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, hg_monic.leadingCoeff, one_mul] at hlc
  exact hlc

private lemma natDegree_add_divByMonic_of_dvd {n : ℕ} [NeZero n] {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) :
    g.natDegree + ((X ^ n - 1 : F2[X]) /ₘ g).natDegree = n := by
  have hh_monic := monic_divByMonic_of_dvd hg_monic hg_dvd
  have hmul := mul_divByMonic_eq_of_dvd hg_monic hg_dvd
  have hdeg := congr_arg Polynomial.natDegree hmul
  have hxn : (X ^ n - 1 : F2[X]).natDegree = n := by
    simpa using Polynomial.natDegree_X_pow_sub_C (R := F2) (n := n) (a := 1)
  rw [Polynomial.natDegree_mul hg_monic.ne_zero hh_monic.ne_zero, hxn] at hdeg
  exact hdeg

private lemma poly_eq_sum_fin_of_degree_lt {A : Type*} [Semiring A] {m : ℕ} {q : A[X]}
    (hq : q.degree < (m : WithBot ℕ)) :
    q = ∑ k : Fin m, C (q.coeff (k : ℕ)) * X ^ (k : ℕ) := by
  ext i
  change q.coeff i = Polynomial.lcoeff A i (∑ k : Fin m, C (q.coeff (k : ℕ)) * X ^ (k : ℕ))
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hi : i < m
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin m)]
    · simp
    · intro b _ hne
      have hval : i ≠ (b : ℕ) := fun h ↦ hne (Fin.ext h.symm)
      simp [hval]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [Finset.sum_eq_zero]
    · apply Polynomial.coeff_eq_zero_of_degree_lt
      exact lt_of_lt_of_le hq (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hi))
    · intro b _
      have hval : i ≠ (b : ℕ) := Nat.ne_of_gt (lt_of_lt_of_le b.2 (Nat.le_of_not_lt hi))
      simp [hval]

private lemma coeff_sum_fin {A : Type*} [Semiring A] {m : ℕ} (c : Fin m → A) (k : Fin m) :
    (∑ j : Fin m, C (c j) * X ^ (j : ℕ)).coeff (k : ℕ) = c k := by
  change Polynomial.lcoeff A (k : ℕ) (∑ j : Fin m, C (c j) * X ^ (j : ℕ)) = c k
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hne
    have hval : (k : ℕ) ≠ (b : ℕ) := fun h ↦ hne (Fin.ext h.symm)
    simp [hval]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma degree_sum_fin_lt {A : Type*} [Semiring A] {m : ℕ} (c : Fin m → A) :
    (∑ j : Fin m, C (c j) * X ^ (j : ℕ)).degree < (m : WithBot ℕ) := by
  set p : A[X] := ∑ j : Fin m, C (c j) * X ^ (j : ℕ)
  by_cases hp : p = 0
  · rw [hp, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe m
  · rw [Polynomial.degree_eq_natDegree hp, Nat.cast_lt]
    by_contra hge
    have hcoeff : p.coeff p.natDegree = 0 := by
      change Polynomial.lcoeff A p.natDegree (∑ j : Fin m, C (c j) * X ^ (j : ℕ)) = 0
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      apply Finset.sum_eq_zero
      intro b _
      have hne : p.natDegree ≠ (b : ℕ) :=
        Nat.ne_of_gt (lt_of_lt_of_le b.2 (Nat.le_of_not_lt hge))
      simp [hne]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp hcoeff

private lemma degree_le_of_monic_dvd {A : Type*} [CommRing A] {m p : A[X]}
    (hm : m.Monic) (hdvd : m ∣ p) (hp : p ≠ 0) :
    m.degree ≤ p.degree := by
  rcases hdvd with ⟨q, rfl⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hp (mul_zero m)
  rw [mul_comm m q, hm.degree_mul]
  exact le_add_of_nonneg_left (Polynomial.zero_le_degree_iff.mpr hq0)

private lemma mkS_C_smul_vec {n l : ℕ} (a : R) (V : Fin l → S n) :
    (mkS n (C a)) • V = a • V := by
  funext i
  change mkS n (C a) * V i = a • V i
  induction V i using S_induction_on with
  | h p =>
    rw [mkS_def]
    change Ideal.Quotient.mk (modulusIdeal n) (C a) * Ideal.Quotient.mk (modulusIdeal n) p =
      Ideal.Quotient.mk (modulusIdeal n) (a • p)
    rw [← map_mul, Polynomial.smul_eq_C_mul]

private lemma mkS_sum_fin_smul_vec {n l m : ℕ} (α : Fin m → R) (V : Fin l → S n) :
    (mkS n (∑ k : Fin m, C (α k) * X ^ (k : ℕ))) • V =
      ∑ k : Fin m, (α k) • ((xS n ^ (k : ℕ)) • V) := by
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, ← xS_def, mul_smul, mkS_C_smul_vec]

private lemma f2ToS_sum_fin_smul_vec {n l m : ℕ} (β : Fin m → F2) (V : Fin l → S n) :
    (f2ToS n (∑ k : Fin m, C (β k) * X ^ (k : ℕ))) • V =
      ∑ k : Fin m, (algebraMap F2 R (β k)) • ((xS n ^ (k : ℕ)) • V) := by
  rw [← mkS_sum_fin_smul_vec, f2ToS_apply, map_sum liftF2Poly]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, liftF2Poly_C, liftF2Poly_X]

private lemma sum_fin_smul_mem_span {n l m : ℕ} (α : Fin m → R) (V : Fin l → S n) :
    (∑ k : Fin m, (α k) • ((xS n ^ (k : ℕ)) • V)) ∈
      Submodule.span R ((fun k : Fin m ↦ (xS n ^ (k : ℕ)) • V) '' Set.univ) := by
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  refine Submodule.smul_mem _ (α k) (Submodule.subset_span ?_)
  exact ⟨k, Set.mem_univ k, rfl⟩

private lemma mkS_smul_mem_span_image {n l m : ℕ} {q : R[X]}
    (hq : q.degree < (m : WithBot ℕ)) (V : Fin l → S n) :
    (mkS n q) • V ∈
      Submodule.span R ((fun k : Fin m ↦ (xS n ^ (k : ℕ)) • V) '' Set.univ) := by
  rw [poly_eq_sum_fin_of_degree_lt hq, mkS_sum_fin_smul_vec]
  exact sum_fin_smul_mem_span (fun k ↦ q.coeff (k : ℕ)) V

private lemma mem_span_xS_pow_image_iff {n l m : ℕ} (V : Fin l → S n) (e : Fin l → S n) :
    e ∈ Submodule.span R ((fun k : Fin m ↦ (xS n ^ (k : ℕ)) • V) '' Set.univ) ↔
      ∃ α : Fin m → R, e = ∑ k : Fin m, (α k) • ((xS n ^ (k : ℕ)) • V) := by
  constructor
  · intro he
    refine Submodule.span_induction ?_ ?_ ?_ ?_ he
    · rintro _ ⟨k, _, rfl⟩
      classical
      exact ⟨fun j ↦ if j = k then 1 else 0, by simp⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
      exact ⟨α₁ + α₂, by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro a x _ ⟨α, rfl⟩
      exact ⟨a • α, by simp [Finset.smul_sum, mul_smul]⟩
  · rintro ⟨α, rfl⟩
    exact sum_fin_smul_mem_span α V

private lemma exists_f2_sum_of_mem_span_of_uS_smul_eq_zero {n l m : ℕ}
    {V : Fin l → S n} (huV : (uS n) • V = 0) {e : Fin l → S n}
    (he : e ∈ Submodule.span R ((fun k : Fin m ↦ (xS n ^ (k : ℕ)) • V) '' Set.univ)) :
    ∃ β : Fin m → F2,
      e = ∑ k : Fin m, (algebraMap F2 R (β k)) • ((xS n ^ (k : ℕ)) • V) := by
  rcases (mem_span_xS_pow_image_iff V e).mp he with ⟨γ, rfl⟩
  set p : R[X] := ∑ k : Fin m, C (γ k) * X ^ (k : ℕ)
  set B : F2[X] := fstPolyHom p
  have hB : B.degree < (m : WithBot ℕ) :=
    lt_of_le_of_lt (degree_fstPolyHom_le p) (degree_sum_fin_lt γ)
  refine ⟨fun k ↦ B.coeff (k : ℕ), ?_⟩
  rw [← mkS_sum_fin_smul_vec, ← f2ToS_sum_fin_smul_vec, ← poly_eq_sum_fin_of_degree_lt hB]
  change (mkS n p) • V = (f2ToS n (fstPolyHom p)) • V
  conv_lhs => rw [poly_decomp_R p]
  rw [map_add, map_mul, add_smul, ← f2ToS_apply, ← uS_def, mul_comm (uS n), mul_smul,
    huV, smul_zero, add_zero]

/-! ### Theorem 3.1: Type $A_1$ One-Generator $(1+u)$-QT Codes -/

/-- The Type $A_1$ generator vector $G = (g_0(\bar{x}), \ldots, g_{l-1}(\bar{x})) \in S_n^l$
associated to $g_0, \ldots, g_{l-1} \in \mathbb{F}_2[x]$. -/
noncomputable def typeA1Gen (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) : Fin l → S n :=
  fun i ↦ f2ToS n (gVec i)

@[simp]
theorem typeA1Gen_apply (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) (i : Fin l) :
    typeA1Gen n gVec i = f2ToS n (gVec i) := by rfl

/-- The auxiliary vector $F = (u f_0(\bar{x}), \ldots, u f_{l-1}(\bar{x})) \in S_n^l$ in
Theorem 3.1, where $f_i = g_i /ₘ g$. -/
noncomputable def typeA1AuxF (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) (g : F2[X]) :
    Fin l → S n :=
  fun i ↦ uS n * f2ToS n (gVec i /ₘ g)

@[simp]
theorem typeA1AuxF_apply (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) (g : F2[X]) (i : Fin l) :
    typeA1AuxF n gVec g i = uS n * f2ToS n (gVec i /ₘ g) := by rfl

/-- In Theorem 3.1, multiplying the Type $A_1$ generator $G$ by $h(\bar{x})$ in $S_n$ yields
$F = (u f_0(\bar{x}), \ldots, u f_{l-1}(\bar{x}))$ because $g h = x^n - 1 = u$ in $S_n$. -/
theorem f2ToS_divByMonic_smul_typeA1Gen {n l : ℕ} (gVec : Fin l → F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) (hg_vec : ∀ i, g ∣ gVec i) :
    (f2ToS n ((X ^ n - 1 : F2[X]) /ₘ g)) • typeA1Gen n gVec = typeA1AuxF n gVec g := by
  funext i
  change f2ToS n ((X ^ n - 1 : F2[X]) /ₘ g) * f2ToS n (gVec i) = uS n * f2ToS n (gVec i /ₘ g)
  rw [← map_mul, ← f2ToS_X_pow_sub_one, ← map_mul]
  congr 1
  have hgh : g * ((X ^ n - 1 : F2[X]) /ₘ g) = X ^ n - 1 :=
    mul_divByMonic_eq_of_dvd hg_monic hg_dvd
  have hgf : g * (gVec i /ₘ g) = gVec i :=
    mul_divByMonic_eq_of_dvd hg_monic (hg_vec i)
  calc
    ((X ^ n - 1 : F2[X]) /ₘ g) * gVec i
        = ((X ^ n - 1 : F2[X]) /ₘ g) * (g * (gVec i /ₘ g)) := by rw [hgf]
    _ = (g * ((X ^ n - 1 : F2[X]) /ₘ g)) * (gVec i /ₘ g) := by ring
    _ = (X ^ n - 1 : F2[X]) * (gVec i /ₘ g) := by rw [hgh]

/-- **Theorem 3.1 (Spanning Part)**: For a Type $A_1$ one-generator $(1+u)$-QT code
$C = S_n G \le S_n^l$ with $G = (g_0, \ldots, g_{l-1})$ ($g_i \in \mathbb{F}_2[x]$), and any
monic common divisor $g$ of $g_0, \ldots, g_{l-1}, x^n - 1$, let $h = (x^n - 1) /ₘ g$,
$r = \deg h$, $f_i = g_i /ₘ g$, and $F = (u f_0, \ldots, u f_{l-1})$. Then $S_1 \cup S_2$
spans $C$ as an $R$-submodule, where $S_1 = \{G, xG, \ldots, x^{r-1}G\}$ and
$S_2 = \{F, xF, \ldots, x^{n-r-1}F\}$. -/
theorem theorem_3_1_span {n l : ℕ} [NeZero n] (gVec : Fin l → F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) (hg_vec : ∀ i, g ∣ gVec i) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    let r : ℕ := h.natDegree
    let G : Fin l → S n := typeA1Gen n gVec
    let F : Fin l → S n := typeA1AuxF n gVec g
    let S1 : Set (Fin l → S n) := (fun k : Fin r ↦ (xS n ^ (k : ℕ)) • G) '' Set.univ
    let S2 : Set (Fin l → S n) := (fun k : Fin (n - r) ↦ (xS n ^ (k : ℕ)) • F) '' Set.univ
    (oneGenQTSubmodule G).restrictScalars R = Submodule.span R (S1 ∪ S2) := by
  intro h r G F S1 S2
  have hh_monic : h.Monic := monic_divByMonic_of_dvd hg_monic hg_dvd
  have hlift_monic : (liftF2Poly h).Monic := Monic.liftF2Poly hh_monic
  have hr_le : r ≤ n := by
    have hsum : g.natDegree + r = n := natDegree_add_divByMonic_of_dvd hg_monic hg_dvd
    omega
  have hh_deg : (liftF2Poly h).degree = (r : WithBot ℕ) := by
    rw [degree_liftF2Poly, Polynomial.degree_eq_natDegree hh_monic.ne_zero]
  have hhG : (f2ToS n h) • G = F :=
    f2ToS_divByMonic_smul_typeA1Gen gVec hg_monic hg_dvd hg_vec
  apply le_antisymm
  · intro c hc
    change c ∈ oneGenQTSubmodule G at hc
    rw [mem_oneGenQTSubmodule_iff] at hc
    rcases hc with ⟨s, rfl⟩
    induction s using S_induction_on with
    | h p₀ =>
      set p : R[X] := p₀ %ₘ modulusPoly n
      have hp_mk : mkS n p₀ = mkS n p := (mkS_modByMonic n p₀).symm
      have hp_deg : p.degree < (n : WithBot ℕ) := by
        rw [← degree_modulusPoly n]
        exact Polynomial.degree_modByMonic_lt p₀ (monic_modulusPoly n)
      set R₁ : R[X] := p %ₘ liftF2Poly h
      set Q₁ : R[X] := p /ₘ liftF2Poly h
      have hdiv : R₁ + liftF2Poly h * Q₁ = p :=
        Polynomial.modByMonic_add_div p (liftF2Poly h)
      have hR₁_deg : R₁.degree < (r : WithBot ℕ) := by
        rw [← hh_deg]
        exact Polynomial.degree_modByMonic_lt p hlift_monic
      have hQ₁_deg : Q₁.degree < ((n - r : ℕ) : WithBot ℕ) := by
        by_cases hQ0 : Q₁ = 0
        · rw [hQ0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe (n - r)
        · have hmul_deg : (liftF2Poly h * Q₁).degree = (r : WithBot ℕ) + Q₁.degree := by
            rw [mul_comm (liftF2Poly h) Q₁, hlift_monic.degree_mul, hh_deg, add_comm]
          have hlt_mul : R₁.degree < (liftF2Poly h * Q₁).degree := by
            rw [hmul_deg]
            exact lt_of_lt_of_le hR₁_deg
              (le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hQ0))
          have hp_eq_deg : p.degree = (r : WithBot ℕ) + Q₁.degree := by
            rw [← hdiv, add_comm R₁, Polynomial.degree_add_eq_left_of_degree_lt hlt_mul,
              hmul_deg]
          rw [Polynomial.degree_eq_natDegree hQ0] at hp_eq_deg ⊢
          have hlt_n : ((r + Q₁.natDegree : ℕ) : WithBot ℕ) < (n : WithBot ℕ) := by
            simpa [hp_eq_deg] using hp_deg
          rw [Nat.cast_lt] at hlt_n ⊢
          omega
      have hdecomp :
          (mkS n p₀) • G = (mkS n R₁) • G + (mkS n Q₁) • F := by
        rw [hp_mk, ← hdiv, map_add, map_mul, add_smul, mul_comm (mkS n (liftF2Poly h)),
          mul_smul, ← f2ToS_apply, hhG]
      rw [hdecomp, Submodule.span_union]
      refine Submodule.add_mem_sup ?_ ?_
      · exact mkS_smul_mem_span_image hR₁_deg G
      · exact mkS_smul_mem_span_image hQ₁_deg F
  · rw [Submodule.span_le]
    rintro c (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩)
    · change (xS n ^ (k : ℕ)) • G ∈ oneGenQTSubmodule G
      rw [mem_oneGenQTSubmodule_iff]
      exact ⟨xS n ^ (k : ℕ), rfl⟩
    · change (xS n ^ (k : ℕ)) • F ∈ oneGenQTSubmodule G
      rw [mem_oneGenQTSubmodule_iff]
      refine ⟨(xS n ^ (k : ℕ)) * f2ToS n h, ?_⟩
      rw [mul_smul, hhG]

/-- Under the Type $A_1$ hypothesis of Theorem 3.1 (even when at least one projection ideal
$\psi_i(C)$ is Type $A_1$), any common divisor of $f_0, \ldots, f_{l-1}$ ($f_i = g_i /ₘ g$)
and $g = \gcd(g_0, \ldots, g_{l-1}, x^n - 1)$ is automatically a unit in $\mathbb{F}_2[x]$. -/
theorem typeA1_coprime_of_exists_isTypeA1Ideal {n l : ℕ} [NeZero n] (gVec : Fin l → F2[X])
    {g : F2[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hg_vec : ∀ i, g ∣ gVec i)
    (hg_gcd : ∀ d : F2[X], (∀ i, d ∣ gVec i) → d ∣ (X ^ n - 1 : F2[X]) → d ∣ g)
    (hA1 : ∃ i : Fin l,
      IsTypeA1Ideal n ((oneGenQTSubmodule (typeA1Gen n gVec)).map (psiProj n l i))) :
    ∀ d : F2[X], (∀ i, d ∣ gVec i /ₘ g) → d ∣ g → IsUnit d := by
  intro d hdf hdg
  rcases hA1 with ⟨i₀, hi₀⟩
  rw [isTypeA1Ideal_iff] at hi₀
  rcases hi₀ with ⟨d₀, hd₀_dvd, hspan_eq⟩
  rw [map_psiProj_oneGenQTSubmodule, typeA1Gen_apply] at hspan_eq
  have hd₀_mem : f2ToS n d₀ ∈ Ideal.span {f2ToS n (gVec i₀)} := by
    rw [hspan_eq]
    exact Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at hd₀_mem
  rcases hd₀_mem with ⟨s, hs⟩
  rcases f2ToS_surjective n s with ⟨q, rfl⟩
  rw [← map_mul, ← sub_eq_zero, ← map_sub, f2ToS_eq_zero_iff] at hs
  have hdg_vec : ∀ i, d * g ∣ gVec i := by
    intro i
    have hmul : g * (gVec i /ₘ g) = gVec i := mul_divByMonic_eq_of_dvd hg_monic (hg_vec i)
    rw [← hmul, mul_comm d g]
    exact mul_dvd_mul_left g (hdf i)
  have hdg_sq : d * g ∣ (X ^ n - 1 : F2[X]) ^ 2 := by
    rw [sq]
    exact mul_dvd_mul (dvd_trans hdg hg_dvd) hg_dvd
  have hdg_d0 : d * g ∣ d₀ := by
    have h1 : d * g ∣ d₀ - gVec i₀ * q := dvd_trans hdg_sq hs
    have h2 : d * g ∣ gVec i₀ * q := dvd_mul_of_dvd_left (hdg_vec i₀) q
    have h3 : d₀ = (d₀ - gVec i₀ * q) + gVec i₀ * q := by ring
    rw [h3]
    exact dvd_add h1 h2
  have hdg_Xn : d * g ∣ (X ^ n - 1 : F2[X]) := dvd_trans hdg_d0 hd₀_dvd
  have hdg_dvd_g : d * g ∣ g := hg_gcd (d * g) hdg_vec hdg_Xn
  rcases hdg_dvd_g with ⟨k, hk⟩
  have h1 : g * 1 = g * (d * k) := by
    calc
      g * 1 = g := mul_one g
      _ = d * g * k := hk
      _ = g * (d * k) := by ring
  exact isUnit_iff_exists_inv.mpr ⟨k, (mul_left_cancel₀ hg_monic.ne_zero h1).symm⟩

private lemma uS_smul_typeA1AuxF {n l : ℕ} (gVec : Fin l → F2[X]) (g : F2[X]) :
    (uS n) • typeA1AuxF n gVec g = 0 := by
  funext i
  change uS n * (uS n * f2ToS n (gVec i /ₘ g)) = 0
  rw [← mul_assoc, uS_mul_self, zero_mul]

private lemma typeA1_poly_eq_zero_of_smul_eq {n l : ℕ} [NeZero n] (gVec : Fin l → F2[X])
    {g : F2[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hg_vec : ∀ i, g ∣ gVec i)
    (hg_gcd : ∀ d : F2[X], (∀ i, d ∣ gVec i) → d ∣ (X ^ n - 1 : F2[X]) → d ∣ g)
    (hcop : ∀ d : F2[X], (∀ i, d ∣ gVec i /ₘ g) → d ∣ g → IsUnit d)
    {A : R[X]} {B : F2[X]}
    (hA_deg : A.degree < (((X ^ n - 1 : F2[X]) /ₘ g).natDegree : WithBot ℕ))
    (hB_deg : B.degree < ((n - ((X ^ n - 1 : F2[X]) /ₘ g).natDegree : ℕ) : WithBot ℕ))
    (heq : (mkS n A) • typeA1Gen n gVec = (f2ToS n B) • typeA1AuxF n gVec g) :
    A = 0 ∧ B = 0 := by
  set h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
  set r : ℕ := h.natDegree
  have hm_monic : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hh_monic : h.Monic := monic_divByMonic_of_dvd hg_monic hg_dvd
  have hgh : g * h = X ^ n - 1 := mul_divByMonic_eq_of_dvd hg_monic hg_dvd
  have hdeg_sum : g.natDegree + r = n := natDegree_add_divByMonic_of_dvd hg_monic hg_dvd
  have hg_deg : g.degree = ((n - r : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero]
    congr 1
    omega
  have hh_deg : h.degree = (r : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree hh_monic.ne_zero
  set A₀ : F2[X] := fstPolyHom A
  set A₁ : F2[X] := sndPoly A
  have hA₀_deg : A₀.degree < h.degree := by
    rw [hh_deg]
    exact lt_of_le_of_lt (degree_fstPolyHom_le A) hA_deg
  have hA₁_deg : A₁.degree < h.degree := by
    rw [hh_deg]
    exact lt_of_le_of_lt (degree_sndPoly_le A) hA_deg
  have hA₀_dvd : ∀ i, (X ^ n - 1 : F2[X]) ∣ A₀ * gVec i := by
    intro i
    rw [← uS_mul_f2ToS_eq_zero_iff]
    have hi := congr_arg (fun v : Fin l → S n ↦ uS n * v i) heq
    simp only [Pi.smul_apply, smul_eq_mul, typeA1Gen_apply, typeA1AuxF_apply] at hi
    have hrhs : uS n * (f2ToS n B * (uS n * f2ToS n (gVec i /ₘ g))) = 0 := by
      calc
        uS n * (f2ToS n B * (uS n * f2ToS n (gVec i /ₘ g)))
            = (uS n * uS n) * (f2ToS n B * f2ToS n (gVec i /ₘ g)) := by ring
        _ = 0 := by rw [uS_mul_self, zero_mul]
    rw [hrhs] at hi
    have hlhs : uS n * (mkS n A * f2ToS n (gVec i)) = uS n * f2ToS n (A₀ * gVec i) := by
      rw [← mul_assoc, uS_def, ← map_mul, C_uElem_mul_eq_liftF2Poly_fstPolyHom, map_mul,
        ← uS_def, ← f2ToS_apply, mul_assoc, ← map_mul]
    rw [← hlhs]
    exact hi
  have hh_dvd_A₀ : h ∣ A₀ := by
    have hm_dvd := dvd_of_mul_dvd_of_gcd_cond hm_monic.ne_zero hg_gcd hA₀_dvd
    rw [← hgh, mul_comm A₀ g] at hm_dvd
    exact (mul_dvd_mul_iff_left hg_monic.ne_zero).mp hm_dvd
  have hA₀_zero : A₀ = 0 := by
    by_contra hne
    exact not_lt_of_ge (degree_le_of_monic_dvd hh_monic hh_dvd_A₀ hne) hA₀_deg
  have hA_eq : A = C uElem * liftF2Poly A₁ := by
    have h1 := poly_decomp_R A
    change A = liftF2Poly A₀ + C uElem * liftF2Poly A₁ at h1
    rw [hA₀_zero, map_zero, zero_add] at h1
    exact h1
  have hA₁B_dvd : ∀ i, (X ^ n - 1 : F2[X]) ∣ (A₁ * g - B) * (gVec i /ₘ g) := by
    intro i
    rw [← uS_mul_f2ToS_eq_zero_iff]
    have hi := congr_fun heq i
    simp only [Pi.smul_apply, smul_eq_mul, typeA1Gen_apply, typeA1AuxF_apply] at hi
    have hgf : gVec i = g * (gVec i /ₘ g) :=
      (mul_divByMonic_eq_of_dvd hg_monic (hg_vec i)).symm
    have hi' :
        (uS n * f2ToS n A₁) * f2ToS n (g * (gVec i /ₘ g)) =
          f2ToS n B * (uS n * f2ToS n (gVec i /ₘ g)) := by
      have hA_mk : mkS n A = uS n * f2ToS n A₁ := by
        rw [hA_eq, map_mul, ← uS_def, ← f2ToS_apply]
      rw [← hgf, ← hA_mk, hi]
    have hsub : uS n * (f2ToS n A₁ * f2ToS n (g * (gVec i /ₘ g))) -
        uS n * (f2ToS n B * f2ToS n (gVec i /ₘ g)) = 0 := by
      calc
        uS n * (f2ToS n A₁ * f2ToS n (g * (gVec i /ₘ g))) -
            uS n * (f2ToS n B * f2ToS n (gVec i /ₘ g))
            = (uS n * f2ToS n A₁) * f2ToS n (g * (gVec i /ₘ g)) -
                f2ToS n B * (uS n * f2ToS n (gVec i /ₘ g)) := by ring
        _ = 0 := sub_eq_zero.mpr hi'
    rw [← map_mul, ← map_mul, ← mul_sub, ← map_sub] at hsub
    have hring : A₁ * (g * (gVec i /ₘ g)) - B * (gVec i /ₘ g) =
        (A₁ * g - B) * (gVec i /ₘ g) := by ring
    rwa [← hring]
  have hg_dvd_B : g ∣ B := by
    have hg_div_f : ∀ i, g ∣ B * (gVec i /ₘ g) := by
      intro i
      have h1 : g ∣ (A₁ * g - B) * (gVec i /ₘ g) :=
        dvd_trans ⟨h, hgh.symm⟩ (hA₁B_dvd i)
      have h2 : g ∣ A₁ * g * (gVec i /ₘ g) :=
        ⟨A₁ * (gVec i /ₘ g), by ring⟩
      have h3 : B * (gVec i /ₘ g) = A₁ * g * (gVec i /ₘ g) - (A₁ * g - B) * (gVec i /ₘ g) := by
        ring
      rw [h3]
      exact dvd_sub h2 h1
    have hcop1 : ∀ d : F2[X], (∀ i, d ∣ gVec i /ₘ g) → d ∣ g → d ∣ (1 : F2[X]) :=
      fun d hdf hdg ↦ isUnit_iff_dvd_one.mp (hcop d hdf hdg)
    simpa only [mul_one] using dvd_of_mul_dvd_of_gcd_cond hg_monic.ne_zero hcop1 hg_div_f
  rcases hg_dvd_B with ⟨B', hB'⟩
  have hm_dvd_diff : (X ^ n - 1 : F2[X]) ∣ (A₁ * g - B) := by
    have hdiv_gVec : ∀ i, (X ^ n - 1 : F2[X]) ∣ (A₁ - B') * gVec i := by
      intro i
      have hgf : gVec i = g * (gVec i /ₘ g) :=
        (mul_divByMonic_eq_of_dvd hg_monic (hg_vec i)).symm
      have hrew : (A₁ - B') * gVec i = (A₁ * g - B) * (gVec i /ₘ g) := by
        calc
          (A₁ - B') * gVec i = (A₁ - B') * (g * (gVec i /ₘ g)) := by rw [← hgf]
          _ = (A₁ * g - g * B') * (gVec i /ₘ g) := by ring
          _ = (A₁ * g - B) * (gVec i /ₘ g) := by rw [← hB']
      rw [hrew]
      exact hA₁B_dvd i
    have hm_dvd_g := dvd_of_mul_dvd_of_gcd_cond hm_monic.ne_zero hg_gcd hdiv_gVec
    have hrew2 : (A₁ - B') * g = A₁ * g - B := by
      rw [hB']
      ring
    rwa [← hrew2]
  have hdiff_zero : A₁ * g - B = 0 := by
    by_contra hne
    have hdiff_deg : (A₁ * g - B).degree < (X ^ n - 1 : F2[X]).degree := by
      have hxn_deg : (X ^ n - 1 : F2[X]).degree = (n : WithBot ℕ) := by
        simpa using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : F2)
      rw [hxn_deg]
      apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      apply max_lt
      · by_cases hA₁0 : A₁ = 0
        · rw [hA₁0, zero_mul, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe n
        · rw [hg_monic.degree_mul, Polynomial.degree_eq_natDegree hA₁0, hg_deg,
            ← Nat.cast_add, Nat.cast_lt]
          have hlt_r : A₁.natDegree < r := by
            rw [Polynomial.degree_eq_natDegree hA₁0, hh_deg, Nat.cast_lt] at hA₁_deg
            exact hA₁_deg
          omega
      · exact lt_of_lt_of_le hB_deg (WithBot.coe_le_coe.mpr (Nat.sub_le n r))
    exact not_lt_of_ge (degree_le_of_monic_dvd hm_monic hm_dvd_diff hne) hdiff_deg
  have hB_eq : B = A₁ * g := (sub_eq_zero.mp hdiff_zero).symm
  have hA₁_zero : A₁ = 0 := by
    by_contra hne
    have hB_ne : B ≠ 0 := by
      rw [hB_eq]
      exact mul_ne_zero hne hg_monic.ne_zero
    have hle := degree_le_of_monic_dvd hg_monic ⟨A₁, by rw [hB_eq, mul_comm]⟩ hB_ne
    rw [hg_deg] at hle
    exact not_lt_of_ge hle hB_deg
  have hB_zero : B = 0 := by
    rw [hB_eq, hA₁_zero, zero_mul]
  have hA_zero : A = 0 := by
    rw [hA_eq, hA₁_zero, map_zero, mul_zero]
  exact ⟨hA_zero, hB_zero⟩

/-- **Theorem 3.1 (Disjointness)** (Section 3, lines 164–186):
For a Type $A_1$ one-generator $(1+u)$-QT code generated by $G = (g_0, \ldots, g_{l-1})$
(at least one projection $\psi_i(C)$ is Type $A_1$) with $g = \gcd(g_0, \ldots, g_{l-1}, x^n - 1)$,
the spans $\mathrm{Span}_R(S_1)$ and $\mathrm{Span}_R(S_2)$ intersect trivially:
$\mathrm{Span}_R(S_1) \cap \mathrm{Span}_R(S_2) = \{0\}$. -/
theorem theorem_3_1_disjoint {n l : ℕ} [NeZero n] (gVec : Fin l → F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) (hg_vec : ∀ i, g ∣ gVec i)
    (hg_gcd : ∀ d : F2[X], (∀ i, d ∣ gVec i) → d ∣ (X ^ n - 1 : F2[X]) → d ∣ g)
    (hA1 : ∃ i : Fin l,
      IsTypeA1Ideal n ((oneGenQTSubmodule (typeA1Gen n gVec)).map (psiProj n l i))) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    let r : ℕ := h.natDegree
    let G : Fin l → S n := typeA1Gen n gVec
    let F : Fin l → S n := typeA1AuxF n gVec g
    let S1 : Set (Fin l → S n) := (fun k : Fin r ↦ (xS n ^ (k : ℕ)) • G) '' Set.univ
    let S2 : Set (Fin l → S n) := (fun k : Fin (n - r) ↦ (xS n ^ (k : ℕ)) • F) '' Set.univ
    Submodule.span R S1 ⊓ Submodule.span R S2 = ⊥ := by
  intro h r G F S1 S2
  have hcop := typeA1_coprime_of_exists_isTypeA1Ideal gVec hg_monic hg_dvd hg_vec hg_gcd hA1
  rw [eq_bot_iff]
  rintro e ⟨he1, he2⟩
  rcases (mem_span_xS_pow_image_iff G e).mp he1 with ⟨α, hα⟩
  rcases exists_f2_sum_of_mem_span_of_uS_smul_eq_zero
    (uS_smul_typeA1AuxF gVec g) he2 with ⟨β, hβ⟩
  rw [← mkS_sum_fin_smul_vec] at hα
  rw [← f2ToS_sum_fin_smul_vec] at hβ
  have heq :
      (mkS n (∑ k : Fin r, C (α k) * X ^ (k : ℕ))) • G =
        (f2ToS n (∑ k : Fin (n - r), C (β k) * X ^ (k : ℕ))) • F :=
    hα.symm.trans hβ
  have hzero := typeA1_poly_eq_zero_of_smul_eq gVec hg_monic hg_dvd hg_vec hg_gcd hcop
    (degree_sum_fin_lt α) (degree_sum_fin_lt β) heq
  rw [Submodule.mem_bot, hα, hzero.1, map_zero]
  exact zero_smul (S n) G

/-- **Theorem 3.1 (Cardinality)** (Section 3, lines 164–186):
Under the hypotheses of Theorem 3.1, the Type $A_1$ one-generator $(1+u)$-QT submodule and code
have exact cardinality $4^r \cdot 2^{n - r}$. -/
theorem theorem_3_1_natCard {n l : ℕ} [NeZero n] [NeZero l] (gVec : Fin l → F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) (hg_vec : ∀ i, g ∣ gVec i)
    (hg_gcd : ∀ d : F2[X], (∀ i, d ∣ gVec i) → d ∣ (X ^ n - 1 : F2[X]) → d ∣ g)
    (hA1 : ∃ i : Fin l,
      IsTypeA1Ideal n ((oneGenQTSubmodule (typeA1Gen n gVec)).map (psiProj n l i))) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    let r : ℕ := h.natDegree
    let G : Fin l → S n := typeA1Gen n gVec
    Nat.card (oneGenQTSubmodule G) = 4 ^ r * 2 ^ (n - r) ∧
      Nat.card (oneGenQTCode G) = 4 ^ r * 2 ^ (n - r) := by
  intro h r G
  have hcop := typeA1_coprime_of_exists_isTypeA1Ideal gVec hg_monic hg_dvd hg_vec hg_gcd hA1
  set F : Fin l → S n := typeA1AuxF n gVec g
  have hspan := theorem_3_1_span gVec hg_monic hg_dvd hg_vec
  dsimp only at hspan
  let φ : (Fin r → R) × (Fin (n - r) → F2) → oneGenQTSubmodule G := fun p ↦
    ⟨(∑ k : Fin r, (p.1 k) • ((xS n ^ (k : ℕ)) • G)) +
        (∑ k : Fin (n - r), (algebraMap F2 R (p.2 k)) • ((xS n ^ (k : ℕ)) • F)), by
      change _ ∈ (oneGenQTSubmodule G).restrictScalars R
      rw [hspan, Submodule.span_union]
      exact Submodule.add_mem_sup
        (sum_fin_smul_mem_span p.1 G)
        (sum_fin_smul_mem_span (fun k ↦ algebraMap F2 R (p.2 k)) F)⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ hφ
      have heq_val := congr_arg Subtype.val hφ
      dsimp only [φ] at heq_val
      have hdiff :
          (∑ k : Fin r, ((α₁ - α₂) k) • ((xS n ^ (k : ℕ)) • G)) =
            ∑ k : Fin (n - r), (algebraMap F2 R ((β₂ - β₁) k)) • ((xS n ^ (k : ℕ)) • F) := by
        simp only [Pi.sub_apply, sub_smul, map_sub, Finset.sum_sub_distrib]
        calc
          (∑ k : Fin r, (α₁ k) • ((xS n ^ (k : ℕ)) • G)) -
              (∑ k : Fin r, (α₂ k) • ((xS n ^ (k : ℕ)) • G))
              = ((∑ k : Fin r, (α₁ k) • ((xS n ^ (k : ℕ)) • G)) +
                  (∑ k : Fin (n - r), (algebraMap F2 R (β₁ k)) • ((xS n ^ (k : ℕ)) • F))) -
                ((∑ k : Fin r, (α₂ k) • ((xS n ^ (k : ℕ)) • G)) +
                  (∑ k : Fin (n - r), (algebraMap F2 R (β₁ k)) • ((xS n ^ (k : ℕ)) • F))) := by
                abel
          _ = ((∑ k : Fin r, (α₂ k) • ((xS n ^ (k : ℕ)) • G)) +
                  (∑ k : Fin (n - r), (algebraMap F2 R (β₂ k)) • ((xS n ^ (k : ℕ)) • F))) -
                ((∑ k : Fin r, (α₂ k) • ((xS n ^ (k : ℕ)) • G)) +
                  (∑ k : Fin (n - r), (algebraMap F2 R (β₁ k)) • ((xS n ^ (k : ℕ)) • F))) := by
                rw [heq_val]
          _ = (∑ k : Fin (n - r), (algebraMap F2 R (β₂ k)) • ((xS n ^ (k : ℕ)) • F)) -
              (∑ k : Fin (n - r), (algebraMap F2 R (β₁ k)) • ((xS n ^ (k : ℕ)) • F)) := by
                abel
      rw [← mkS_sum_fin_smul_vec, ← f2ToS_sum_fin_smul_vec] at hdiff
      have hzero := typeA1_poly_eq_zero_of_smul_eq gVec hg_monic hg_dvd hg_vec hg_gcd hcop
        (degree_sum_fin_lt (α₁ - α₂)) (degree_sum_fin_lt (β₂ - β₁)) hdiff
      have hα_eq : α₁ = α₂ := by
        funext k
        have hk := congr_arg (fun p : R[X] ↦ p.coeff (k : ℕ)) hzero.1
        rw [coeff_sum_fin, Polynomial.coeff_zero, Pi.sub_apply, sub_eq_zero] at hk
        exact hk
      have hβ_eq : β₁ = β₂ := by
        funext k
        have hk := congr_arg (fun p : F2[X] ↦ p.coeff (k : ℕ)) hzero.2
        rw [coeff_sum_fin, Polynomial.coeff_zero, Pi.sub_apply, sub_eq_zero] at hk
        exact hk.symm
      rw [hα_eq, hβ_eq]
    · rintro ⟨c, hc⟩
      have hc' : c ∈ (oneGenQTSubmodule G).restrictScalars R := hc
      rw [hspan, Submodule.span_union, Submodule.mem_sup] at hc'
      rcases hc' with ⟨e1, he1, e2, he2, rfl⟩
      rcases (mem_span_xS_pow_image_iff G e1).mp he1 with ⟨α, rfl⟩
      rcases exists_f2_sum_of_mem_span_of_uS_smul_eq_zero
        (uS_smul_typeA1AuxF gVec g) he2 with ⟨β, rfl⟩
      exact ⟨(α, β), rfl⟩
  let eRing : R ≃ F2 × F2 :=
    { toFun := fun a ↦ (a.fst, a.snd)
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun a ↦ TrivSqZeroExt.inl_fst_add_inr_snd_eq a
      right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
  have hcard_R : Nat.card R = 4 := by
    rw [Nat.card_congr eRing, Nat.card_prod, Nat.card_zmod]
  have hcard_sub : Nat.card (oneGenQTSubmodule G) = 4 ^ r * 2 ^ (n - r) := by
    rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod, Nat.card_fun, Nat.card_fun,
      hcard_R, Nat.card_zmod, Nat.card_fin, Nat.card_fin]
  refine ⟨hcard_sub, ?_⟩
  rw [oneGenQTCode_def, natCard_qtCodeOfSubmodule, hcard_sub]

/-! ### Theorem 3.2: Type $A_2$ One-Generator $(1+u)$-QT Codes -/

/-- The Type $A_2$ generator vector $G = (u g_0(\bar{x}), \ldots, u g_{l-1}(\bar{x})) \in S_n^l$
associated to $g_0, \ldots, g_{l-1} \in \mathbb{F}_2[x]$. -/
noncomputable def typeA2Gen (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) : Fin l → S n :=
  fun i ↦ uS n * f2ToS n (gVec i)

@[simp]
theorem typeA2Gen_apply (n : ℕ) {l : ℕ} (gVec : Fin l → F2[X]) (i : Fin l) :
    typeA2Gen n gVec i = uS n * f2ToS n (gVec i) := by rfl

/-- In Theorem 3.2, multiplying the Type $A_2$ generator $G = (u g_0, \ldots, u g_{l-1})$ by
$h(\bar{x})$ in $S_n$ yields $0$ because $u h g_i = u^2 f_i = 0$ in $S_n$. -/
theorem f2ToS_divByMonic_smul_typeA2Gen {n l : ℕ} [NeZero n] (gVec : Fin l → F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) (hg_vec : ∀ i, g ∣ gVec i) :
    (f2ToS n ((X ^ n - 1 : F2[X]) /ₘ g)) • typeA2Gen n gVec = 0 := by
  funext i
  change f2ToS n ((X ^ n - 1 : F2[X]) /ₘ g) * (uS n * f2ToS n (gVec i)) = 0
  have hcomm :
      f2ToS n ((X ^ n - 1 : F2[X]) /ₘ g) * (uS n * f2ToS n (gVec i)) =
        uS n * f2ToS n (((X ^ n - 1 : F2[X]) /ₘ g) * gVec i) := by
    rw [map_mul]
    ring
  rw [hcomm, uS_mul_f2ToS_eq_zero_iff]
  have hgh : g * ((X ^ n - 1 : F2[X]) /ₘ g) = X ^ n - 1 :=
    mul_divByMonic_eq_of_dvd hg_monic hg_dvd
  rcases hg_vec i with ⟨f, hf⟩
  refine ⟨f, ?_⟩
  calc
    ((X ^ n - 1 : F2[X]) /ₘ g) * gVec i
        = ((X ^ n - 1 : F2[X]) /ₘ g) * (g * f) := by rw [hf]
    _ = (g * ((X ^ n - 1 : F2[X]) /ₘ g)) * f := by ring
    _ = (X ^ n - 1 : F2[X]) * f := by rw [hgh]

/-- **Theorem 3.2 (Spanning Part)**: For a Type $A_2$ one-generator $(1+u)$-QT code
$C = S_n G \le S_n^l$ with $G = (u g_0, \ldots, u g_{l-1})$ ($g_i \in \mathbb{F}_2[x]$), and any
monic common divisor $g$ of $g_0, \ldots, g_{l-1}, x^n - 1$, let $h = (x^n - 1) /ₘ g$ and
$r = \deg h$. Then $S = \{G, xG, \ldots, x^{r-1}G\}$ spans $C$ as an $R$-submodule. -/
theorem theorem_3_2_span {n l : ℕ} [NeZero n] (gVec : Fin l → F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) (hg_vec : ∀ i, g ∣ gVec i) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    let r : ℕ := h.natDegree
    let G : Fin l → S n := typeA2Gen n gVec
    let S_set : Set (Fin l → S n) := (fun k : Fin r ↦ (xS n ^ (k : ℕ)) • G) '' Set.univ
    (oneGenQTSubmodule G).restrictScalars R = Submodule.span R S_set := by
  intro h r G S_set
  have hh_monic : h.Monic := monic_divByMonic_of_dvd hg_monic hg_dvd
  have hlift_monic : (liftF2Poly h).Monic := Monic.liftF2Poly hh_monic
  have hh_deg : (liftF2Poly h).degree = (r : WithBot ℕ) := by
    rw [degree_liftF2Poly, Polynomial.degree_eq_natDegree hh_monic.ne_zero]
  have hhG : (f2ToS n h) • G = 0 :=
    f2ToS_divByMonic_smul_typeA2Gen gVec hg_monic hg_dvd hg_vec
  apply le_antisymm
  · intro c hc
    change c ∈ oneGenQTSubmodule G at hc
    rw [mem_oneGenQTSubmodule_iff] at hc
    rcases hc with ⟨s, rfl⟩
    induction s using S_induction_on with
    | h p =>
      set R₁ : R[X] := p %ₘ liftF2Poly h
      set Q₁ : R[X] := p /ₘ liftF2Poly h
      have hdiv : R₁ + liftF2Poly h * Q₁ = p :=
        Polynomial.modByMonic_add_div p (liftF2Poly h)
      have hR₁_deg : R₁.degree < (r : WithBot ℕ) := by
        rw [← hh_deg]
        exact Polynomial.degree_modByMonic_lt p hlift_monic
      have hdecomp : (mkS n p) • G = (mkS n R₁) • G := by
        rw [← hdiv, map_add, map_mul, add_smul, mul_comm (mkS n (liftF2Poly h)),
          mul_smul, ← f2ToS_apply, hhG, smul_zero, add_zero]
      rw [hdecomp]
      exact mkS_smul_mem_span_image hR₁_deg G
  · rw [Submodule.span_le]
    rintro c ⟨k, _, rfl⟩
    change (xS n ^ (k : ℕ)) • G ∈ oneGenQTSubmodule G
    rw [mem_oneGenQTSubmodule_iff]
    exact ⟨xS n ^ (k : ℕ), rfl⟩

private lemma uS_smul_typeA2Gen {n l : ℕ} (gVec : Fin l → F2[X]) :
    (uS n) • typeA2Gen n gVec = 0 := by
  funext i
  change uS n * (uS n * f2ToS n (gVec i)) = 0
  rw [← mul_assoc, uS_mul_self, zero_mul]

/-- **Theorem 3.2 (Unique $\mathbb{F}_2$-Linear Representation / Minimality)**:
With $g = \gcd(g_0, \ldots, g_{l-1}, x^n - 1)$, $h = (x^n - 1) /ₘ g$, and $r = \deg h$, every
codeword $c \in S_n G$ of a Type $A_2$ one-generator $(1+u)$-QT code has a unique representation
$c = \sum_{k=0}^{r-1} \alpha_k (x^k G)$ with $\alpha_k \in \mathbb{F}_2$. -/
theorem theorem_3_2_linearIndependent {n l : ℕ} [NeZero n] (gVec : Fin l → F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) (hg_vec : ∀ i, g ∣ gVec i)
    (hg_gcd : ∀ d : F2[X], (∀ i, d ∣ gVec i) → d ∣ (X ^ n - 1 : F2[X]) → d ∣ g) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    let r : ℕ := h.natDegree
    let G : Fin l → S n := typeA2Gen n gVec
    Function.Bijective (fun α : Fin r → F2 ↦
      (⟨∑ k : Fin r, (algebraMap F2 R (α k)) • ((xS n ^ (k : ℕ)) • G), by
        change _ ∈ (oneGenQTSubmodule G).restrictScalars R
        rw [theorem_3_2_span gVec hg_monic hg_dvd hg_vec]
        exact sum_fin_smul_mem_span (fun k ↦ algebraMap F2 R (α k)) G⟩ :
          oneGenQTSubmodule G)) := by
  intro h r G
  have hm_monic : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hh_monic : h.Monic := monic_divByMonic_of_dvd hg_monic hg_dvd
  have hgh : g * h = X ^ n - 1 := mul_divByMonic_eq_of_dvd hg_monic hg_dvd
  have hh_deg : h.degree = (r : WithBot ℕ) :=
    Polynomial.degree_eq_natDegree hh_monic.ne_zero
  constructor
  · intro α₁ α₂ hα
    have heq := congr_arg Subtype.val hα
    dsimp only at heq
    have hdiff :
        ∑ k : Fin r, (algebraMap F2 R ((α₁ - α₂) k)) • ((xS n ^ (k : ℕ)) • G) = 0 := by
      simp only [Pi.sub_apply, map_sub, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    rw [← f2ToS_sum_fin_smul_vec] at hdiff
    set A₀ : F2[X] := ∑ k : Fin r, C ((α₁ - α₂) k) * X ^ (k : ℕ)
    have hA₀_deg : A₀.degree < h.degree := by
      rw [hh_deg]
      exact degree_sum_fin_lt (α₁ - α₂)
    have hA₀_dvd : ∀ i, (X ^ n - 1 : F2[X]) ∣ A₀ * gVec i := by
      intro i
      rw [← uS_mul_f2ToS_eq_zero_iff]
      have hi := congr_fun hdiff i
      change f2ToS n A₀ * (uS n * f2ToS n (gVec i)) = 0 at hi
      have hcomm : uS n * f2ToS n (A₀ * gVec i) = f2ToS n A₀ * (uS n * f2ToS n (gVec i)) := by
        rw [map_mul]
        ring
      rw [hcomm, hi]
    have hh_dvd : h ∣ A₀ := by
      have hm_dvd := dvd_of_mul_dvd_of_gcd_cond hm_monic.ne_zero hg_gcd hA₀_dvd
      rw [← hgh, mul_comm A₀ g] at hm_dvd
      exact (mul_dvd_mul_iff_left hg_monic.ne_zero).mp hm_dvd
    have hA₀_zero : A₀ = 0 := by
      by_contra hne
      exact not_lt_of_ge (degree_le_of_monic_dvd hh_monic hh_dvd hne) hA₀_deg
    funext k
    have hk := congr_arg (fun p : F2[X] ↦ p.coeff (k : ℕ)) hA₀_zero
    rw [coeff_sum_fin, Polynomial.coeff_zero, Pi.sub_apply, sub_eq_zero] at hk
    exact hk
  · rintro ⟨c, hc⟩
    have hc' : c ∈ (oneGenQTSubmodule G).restrictScalars R := hc
    rw [theorem_3_2_span gVec hg_monic hg_dvd hg_vec] at hc'
    rcases exists_f2_sum_of_mem_span_of_uS_smul_eq_zero
      (uS_smul_typeA2Gen gVec) hc' with ⟨β, rfl⟩
    exact ⟨β, rfl⟩

/-- **Theorem 3.2 (Cardinality)**: The Type $A_2$ one-generator $(1+u)$-QT submodule and code have
exact cardinality $2^r$, where $r = \deg((x^n - 1) /ₘ \gcd(g_0, \ldots, g_{l-1}, x^n - 1))$. -/
theorem theorem_3_2_natCard {n l : ℕ} [NeZero n] [NeZero l] (gVec : Fin l → F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) (hg_vec : ∀ i, g ∣ gVec i)
    (hg_gcd : ∀ d : F2[X], (∀ i, d ∣ gVec i) → d ∣ (X ^ n - 1 : F2[X]) → d ∣ g) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    let r : ℕ := h.natDegree
    let G : Fin l → S n := typeA2Gen n gVec
    Nat.card (oneGenQTSubmodule G) = 2 ^ r ∧
      Nat.card (oneGenQTCode G) = 2 ^ r := by
  intro h r G
  have hbij := theorem_3_2_linearIndependent gVec hg_monic hg_dvd hg_vec hg_gcd
  have hcard_sub : Nat.card (oneGenQTSubmodule G) = 2 ^ r := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  refine ⟨hcard_sub, ?_⟩
  rw [oneGenQTCode_def, natCard_qtCodeOfSubmodule, hcard_sub]

end

end Papers.arxiv_1307_0180
