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
# Section 3.3: Type $B$ One-Generator $(1+u)$-QT Codes (Theorem 3.3 and Example 3.4 Bullet 3)

This module formalizes Theorem 3.3 and Example 3.4 Bullet 3 from Section 3 of
Jian Gao and Qiong Kong, *"One generator $(1+u)$-quasi twisted codes over $F_2+uF_2$"*
(`arXiv:1307.0180v1`):

* **Theorem 3.3** (Type $B$ one-generator $(1+u)$-QT codes, Section 3 lines 199–209):
  * Equivalence `isCoprime_divByMonic_iff_maximal_dvd` between Theorem 3.3's maximal-degree
    hypothesis on $g$ ($\forall g',\, g' \mid f g \to g' \mid (x^n - 1) \to g' \mid g$) and
    $\gcd(f, (x^n - 1) / g) = 1$.
  * Faithful spanning theorem `theorem_3_3_span` under the maximal-degree hypothesis on $g$.
  * Genuine-carrier counterexample `theorem_3_3_disjoint_counterexample` at $n = 9, l = 1$
    satisfying all hypotheses of Theorem 3.3 (strictly Type $B$, maximal $g$, $\gcd(q_0, h) = 1$),
    showing $\mathrm{Span}_R(S_1) \cap \mathrm{Span}_R(S_2) \neq \{0\}$ when
    $\gcd(q_0, \ldots, q_{l-1}, g / f) \neq 1$.
  * Sharp repaired disjointness theorem `theorem_3_3_disjoint` and cardinality formula
    `theorem_3_3_natCard` ($|C| = 4^{n - r} 2^{r - t}$) under collective coprimality
    $\gcd(q_0, \ldots, q_{l-1}, g / f) = 1$.
* **Example 3.4 Bullet 3** (Section 3 line 216): Type $B$ code for $n = 9, l = 2$ with
  $|C| = 4^2 \cdot 2^6 = 1024$, minimum Lee distance $8$, and binary Gray image $[36, 10, 8]$
  over $\mathbb{F}_2$.
-/

namespace Papers.arxiv_1307_0180

open Polynomial DualNumber TauCeti

public section

/-! ### Section 3.3: Type $B$ One-Generator $(1+u)$-QT Codes (Theorem 3.3) -/

/-- The primary generator tuple $G = (q_0 f g, \ldots, q_{l-1} f g) \in S_n^l$ of a Type $B$
one-generator $(1+u)$-QT code from Theorem 3.3. -/
noncomputable def typeBGen (n : ℕ) {l : ℕ} (qVec : Fin l → F2[X]) (f g : F2[X]) :
    Fin l → S n :=
  fun i ↦ f2ToS n (qVec i * f * g)

/-- The auxiliary generator tuple $F = (u q_0 f, \ldots, u q_{l-1} f) \in S_n^l$ of a Type $B$
one-generator $(1+u)$-QT code from Theorem 3.3. -/
noncomputable def typeBAuxGen (n : ℕ) {l : ℕ} (qVec : Fin l → F2[X]) (f : F2[X]) :
    Fin l → S n :=
  fun i ↦ uS n * f2ToS n (qVec i * f)

@[simp]
theorem typeBGen_apply (n : ℕ) {l : ℕ} (qVec : Fin l → F2[X]) (f g : F2[X]) (i : Fin l) :
    typeBGen n qVec f g i = f2ToS n (qVec i * f * g) := by rfl

@[simp]
theorem typeBAuxGen_apply (n : ℕ) {l : ℕ} (qVec : Fin l → F2[X]) (f : F2[X]) (i : Fin l) :
    typeBAuxGen n qVec f i = uS n * f2ToS n (qVec i * f) := by rfl

/-! ### Internal Polynomial and Span Reduction Helpers -/

private lemma r_smul_eq_mkS_C_mul (n : ℕ) (r : R) (s : S n) :
    r • s = mkS n (C r) * s := by
  induction s using S_induction_on with
  | h p =>
    rw [mkS_def]
    change Ideal.Quotient.mk (modulusIdeal n) (r • p) =
      Ideal.Quotient.mk (modulusIdeal n) (C r) * Ideal.Quotient.mk (modulusIdeal n) p
    rw [← map_mul, Polynomial.smul_eq_C_mul]

private lemma uElem_smul_eq_uS_mul (n : ℕ) (s : S n) :
    uElem • s = uS n * s := by
  rw [r_smul_eq_mkS_C_mul, uS_def]

private lemma algebraMap_smul_eq_f2ToS_C_mul (n : ℕ) (a : F2) (s : S n) :
    (algebraMap F2 R a) • s = f2ToS n (C a) * s := by
  rw [r_smul_eq_mkS_C_mul, f2ToS_apply, liftF2Poly_C]

private noncomputable def polyOfFinCoeffs {m : ℕ} (γ : Fin m → F2) : F2[X] :=
  ∑ k : Fin m, Polynomial.monomial (k : ℕ) (γ k)

private lemma coeff_polyOfFinCoeffs_lt {m : ℕ} (γ : Fin m → F2) {k : ℕ} (hk : k < m) :
    (polyOfFinCoeffs γ).coeff k = γ ⟨k, hk⟩ := by
  change Polynomial.lcoeff F2 k (polyOfFinCoeffs γ) = γ ⟨k, hk⟩
  rw [polyOfFinCoeffs, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin m)]
  · simp
  · intro b _ hb
    have hne : (b : ℕ) ≠ k := fun h ↦ hb (Fin.ext h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma coeff_polyOfFinCoeffs_ge {m : ℕ} (γ : Fin m → F2) {k : ℕ} (hk : m ≤ k) :
    (polyOfFinCoeffs γ).coeff k = 0 := by
  change Polynomial.lcoeff F2 k (polyOfFinCoeffs γ) = 0
  rw [polyOfFinCoeffs, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hne : (b : ℕ) ≠ k := ne_of_lt (lt_of_lt_of_le b.2 hk)
  simp [hne]

private lemma polyOfFinCoeffs_eq_zero_iff {m : ℕ} (γ : Fin m → F2) :
    polyOfFinCoeffs γ = 0 ↔ γ = 0 := by
  constructor
  · intro h0
    ext k
    have hk := congr_arg (fun p : F2[X] ↦ p.coeff (k : ℕ)) h0
    simpa [coeff_polyOfFinCoeffs_lt γ k.2] using hk
  · rintro rfl
    ext k
    by_cases hk : k < m
    · simp [coeff_polyOfFinCoeffs_lt _ hk]
    · simp [coeff_polyOfFinCoeffs_ge _ (le_of_not_gt hk)]

private lemma eq_zero_of_natDegree_dvd_polyOfFinCoeffs {m : ℕ} {h : F2[X]}
    (hdeg : h.natDegree = m) (γ : Fin m → F2)
    (hdvd : h ∣ polyOfFinCoeffs γ) : γ = 0 := by
  rw [← polyOfFinCoeffs_eq_zero_iff]
  by_contra hne
  have hle : h.natDegree ≤ (polyOfFinCoeffs γ).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hne
  rw [hdeg] at hle
  have hcoeff : (polyOfFinCoeffs γ).coeff (polyOfFinCoeffs γ).natDegree = 0 :=
    coeff_polyOfFinCoeffs_ge γ hle
  exact Polynomial.leadingCoeff_ne_zero.mpr hne hcoeff

private lemma modByMonic_eq_polyOfFinCoeffs {m : ℕ} {h : F2[X]} (hh : h.Monic)
    (hdeg : h.natDegree = m) (p : F2[X]) :
    p %ₘ h = polyOfFinCoeffs (fun k : Fin m ↦ (p %ₘ h).coeff (k : ℕ)) := by
  ext k
  by_cases hk : k < m
  · rw [coeff_polyOfFinCoeffs_lt _ hk]
  · rw [coeff_polyOfFinCoeffs_ge _ (le_of_not_gt hk)]
    by_cases hr0 : p %ₘ h = 0
    · simp [hr0]
    · have hlt : (p %ₘ h).natDegree < h.natDegree :=
        Polynomial.natDegree_modByMonic_lt p hh
          (fun h1 ↦ hr0 (by rw [h1, Polynomial.modByMonic_one]))
      rw [hdeg] at hlt
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (le_of_not_gt hk))

private lemma f2ToS_polyOfFinCoeffs_smul (n : ℕ) {l m : ℕ} (γ : Fin m → F2) (V : Fin l → S n) :
    (f2ToS n (polyOfFinCoeffs γ)) • V =
      ∑ k : Fin m, (algebraMap F2 R (γ k)) • ((xS n ^ (k : ℕ)) • V) := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, polyOfFinCoeffs, map_sum, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, algebraMap_smul_eq_f2ToS_C_mul,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, f2ToS_X, mul_assoc]

private lemma r_sum_xS_pow_smul_eq (n : ℕ) {l m : ℕ} (α : Fin m → R) (V : Fin l → S n) :
    ∑ k : Fin m, (α k) • ((xS n ^ (k : ℕ)) • V) =
      (f2ToS n (polyOfFinCoeffs (fun k ↦ (α k).fst)) +
        uS n * f2ToS n (polyOfFinCoeffs (fun k ↦ (α k).snd))) • V := by
  rw [add_smul, mul_smul, f2ToS_polyOfFinCoeffs_smul, f2ToS_polyOfFinCoeffs_smul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ← uElem_smul_eq_uS_mul]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, ← add_smul, ← eq_algebraMap_add_uElem_mul (α k)]

private lemma mem_span_xS_pow_smul_iff (n : ℕ) {l m : ℕ} (V : Fin l → S n) (c : Fin l → S n) :
    c ∈ Submodule.span R ((fun k : Fin m ↦ (xS n ^ (k : ℕ)) • V) '' Set.univ) ↔
      ∃ α : Fin m → R, ∑ k : Fin m, α k • ((xS n ^ (k : ℕ)) • V) = c := by
  constructor
  · intro hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k₀, _, rfl⟩
      classical
      refine ⟨fun k ↦ if k = k₀ then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hnot
        exact absurd (Finset.mem_univ k₀) hnot
    | zero =>
      exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨α₁, rfl⟩
      rcases ihy with ⟨α₂, rfl⟩
      refine ⟨α₁ + α₂, ?_⟩
      simp [add_smul, Finset.sum_add_distrib]
    | smul r x _ ihx =>
      rcases ihx with ⟨α, rfl⟩
      refine ⟨fun k ↦ r * α k, ?_⟩
      simp [mul_smul, Finset.smul_sum]
  · rintro ⟨α, rfl⟩
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    exact Submodule.smul_mem _ (α k) (Submodule.subset_span ⟨k, Set.mem_univ k, rfl⟩)

private lemma mem_span_xS_pow_smul_iff_f2 (n : ℕ) {l m : ℕ} (V : Fin l → S n)
    (hV : ∀ i, uS n * V i = 0) (c : Fin l → S n) :
    c ∈ Submodule.span R ((fun k : Fin m ↦ (xS n ^ (k : ℕ)) • V) '' Set.univ) ↔
      ∃ β : Fin m → F2,
        ∑ k : Fin m, (algebraMap F2 R (β k)) • ((xS n ^ (k : ℕ)) • V) = c := by
  rw [mem_span_xS_pow_smul_iff]
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨fun k ↦ (α k).fst, ?_⟩
    rw [← f2ToS_polyOfFinCoeffs_smul, r_sum_xS_pow_smul_eq]
    have hu0 : (uS n * f2ToS n (polyOfFinCoeffs (fun k ↦ (α k).snd))) • V = 0 := by
      ext i
      rw [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_right_comm, hV i, zero_mul]
    rw [add_smul, hu0, add_zero]
  · rintro ⟨β, rfl⟩
    exact ⟨fun k ↦ algebraMap F2 R (β k), rfl⟩

private lemma divByMonic_mul_self {f g : F2[X]} (hf : f.Monic) (hdvd : f ∣ g) :
    f * (g /ₘ f) = g := by
  have hdiv := Polynomial.modByMonic_add_div g f
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hf).mpr hdvd, zero_add] at hdiv

private lemma monic_divByMonic_of_dvd {f g : F2[X]} (hf : f.Monic) (hg : g.Monic)
    (hdvd : f ∣ g) : (g /ₘ f).Monic := by
  have hmul := divByMonic_mul_self hf hdvd
  have hlead : f.leadingCoeff * (g /ₘ f).leadingCoeff = g.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_mul, hmul]
  rw [hf.leadingCoeff, hg.leadingCoeff, one_mul] at hlead
  exact hlead

private lemma natDegree_divByMonic_of_dvd {f g : F2[X]} (hf : f.Monic) (hg : g.Monic)
    (hdvd : f ∣ g) : (g /ₘ f).natDegree = g.natDegree - f.natDegree := by
  have hmul := divByMonic_mul_self hf hdvd
  have hqd : (g /ₘ f).Monic := monic_divByMonic_of_dvd hf hg hdvd
  have hdeg : f.natDegree + (g /ₘ f).natDegree = g.natDegree := by
    rw [← Polynomial.natDegree_mul hf.ne_zero hqd.ne_zero, hmul]
  omega

private lemma two_eq_zero_poly_F2 : (2 : F2[X]) = 0 := by
  have h : (1 : F2[X]) + 1 = 2 := one_add_one_eq_two
  rw [← h, add_self_poly_F2]

private lemma poly_f2_eq_of_sub_eq_two_mul {a b : F2[X]} (p : F2[X]) (h : a = b + 2 * p) :
    a = b := by
  rw [h, two_eq_zero_poly_F2, zero_mul, add_zero]

private lemma natDegree_X_pow_sub_one_f2 (n : ℕ) : (X ^ n - 1 : F2[X]).natDegree = n := by
  simpa using Polynomial.natDegree_X_pow_sub_C (R := F2) (n := n) (a := 1)

private lemma divByMonic_eq_of_mul_eq {f q p : F2[X]} (hf : f.Monic) (h : f * q = p) :
    p /ₘ f = q := by
  have h1 : f * (p /ₘ f) = f * q := by
    rw [divByMonic_mul_self hf ⟨q, h.symm⟩, h]
  exact mul_left_cancel₀ hf.ne_zero h1

/-- Equivalence between Theorem 3.3's maximal-degree hypothesis on $g$ for $f g$
($\forall g' \in \mathbb{F}_2[x],\, g' \mid f g \to g' \mid (x^n - 1) \to g' \mid g$) and the
coprimality condition $\gcd(f, (x^n - 1) / g) = 1$. -/
theorem isCoprime_divByMonic_iff_maximal_dvd {n : ℕ} {f g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) :
    IsCoprime f ((X ^ n - 1 : F2[X]) /ₘ g) ↔
      ∀ g' : F2[X], g' ∣ f * g → g' ∣ (X ^ n - 1 : F2[X]) → g' ∣ g := by
  set h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
  have hgh : g * h = X ^ n - 1 := divByMonic_mul_self hg_monic hg_dvd
  constructor
  · rintro ⟨a, b, hab⟩ g' hfg hXn
    have hg_eq : g = a * (f * g) + b * (X ^ n - 1) := by
      calc
        g = (a * f + b * h) * g := by rw [hab, one_mul]
        _ = a * (f * g) + b * (g * h) := by ring
        _ = a * (f * g) + b * (X ^ n - 1) := by rw [hgh]
    rw [hg_eq]
    exact dvd_add (dvd_mul_of_dvd_right hfg a) (dvd_mul_of_dvd_right hXn b)
  · intro hmax
    set d : F2[X] := EuclideanDomain.gcd f h
    have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f h
    have hdh : d ∣ h := EuclideanDomain.gcd_dvd_right f h
    have hdg_fg : d * g ∣ f * g := mul_dvd_mul_right hdf g
    have hdg_Xn : d * g ∣ X ^ n - 1 := by
      rw [← hgh, mul_comm d g]
      exact mul_dvd_mul_left g hdh
    rcases hmax (d * g) hdg_fg hdg_Xn with ⟨k, hk⟩
    have hdk : d * k = 1 := by
      have h1 : g * (d * k) = g * 1 := by
        calc
          g * (d * k) = d * g * k := by ring
          _ = g := hk.symm
          _ = g * 1 := (mul_one g).symm
      exact mul_left_cancel₀ hg_monic.ne_zero h1
    refine ⟨k * EuclideanDomain.gcdA f h, k * EuclideanDomain.gcdB f h, ?_⟩
    calc
      k * EuclideanDomain.gcdA f h * f + k * EuclideanDomain.gcdB f h * h
          = (f * EuclideanDomain.gcdA f h + h * EuclideanDomain.gcdB f h) * k := by ring
      _ = d * k := by rw [← EuclideanDomain.gcd_eq_gcd_ab f h]
      _ = 1 := hdk

/-! ### Counterexample to Unconditional Disjointness in Theorem 3.3 -/

/-- Counterexample to the unconditional disjointness claim of Theorem 3.3 (Section 3,
lines 199–209): for $n = 9 = 2^0 \cdot 9$ ($\gcd(2, 9) = 1$), $l = 1$, $f = X + 1$,
$g = (X + 1)(X^6 + X^3 + 1)$, $h = (X^9 - 1) / g = X^2 + X + 1$, and
$q_0 = X^6 + X^3 + 1$, all standing and local hypotheses of Theorem 3.3 hold — including
maximality of $g$, $\gcd(q_0, h) = 1$, and strict Type $B$ membership (neither Type $A_1$
nor Type $A_2$) — yet the nonzero auxiliary generator $F = u q_0 f$ satisfies
$F = u \cdot (\bar{x} G) \in \mathrm{Span}_R(S_1) \cap \mathrm{Span}_R(S_2)$. -/
theorem theorem_3_3_disjoint_counterexample :
    let qVec : Fin 1 → F2[X] := ![X ^ 6 + X ^ 3 + 1]
    let f : F2[X] := X + 1
    let g : F2[X] := (X + 1) * (X ^ 6 + X ^ 3 + 1)
    let h : F2[X] := (X ^ 9 - 1) /ₘ g
    let r : ℕ := g.natDegree
    let t : ℕ := f.natDegree
    let G : Fin 1 → S 9 := typeBGen 9 qVec f g
    let I : Ideal (S 9) := (oneGenQTSubmodule G).map (psiProj 9 1 0)
    let S1 : Set (Fin 1 → S 9) :=
      (fun k : Fin (9 - r) ↦ (xS 9 ^ (k : ℕ)) • G) '' Set.univ
    let S2 : Set (Fin 1 → S 9) :=
      (fun k : Fin (r - t) ↦ (xS 9 ^ (k : ℕ)) • typeBAuxGen 9 qVec f) '' Set.univ
    f.Monic ∧ g.Monic ∧ f ∣ g ∧ g ∣ (X ^ 9 - 1 : F2[X]) ∧
      (∀ g' : F2[X], g' ∣ f * g → g' ∣ (X ^ 9 - 1 : F2[X]) → g' ∣ g) ∧
      (∀ i, IsCoprime (qVec i) h) ∧
      IsTypeBFactorPowerIdeal 9 0 I ∧ ¬ IsTypeA1Ideal 9 I ∧ ¬ IsTypeA2Ideal 9 I ∧
      typeBAuxGen 9 qVec f ≠ 0 ∧
      typeBAuxGen 9 qVec f ∈ Submodule.span R S1 ⊓ Submodule.span R S2 ∧
      Submodule.span R S1 ⊓ Submodule.span R S2 ≠ ⊥ := by
  intro qVec f g h r t G I S1 S2
  have hf_monic : f.Monic := Polynomial.monic_X_add_C 1
  have hd_deg_eq : (X ^ 6 + X ^ 3 + 1 : F2[X]).degree = 6 := by
    have hdeg63 : (X ^ 6 + X ^ 3 : F2[X]).degree = 6 := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow 6
      · rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; decide
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hdeg63
    · rw [hdeg63]; exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
  have hd_deg : (X ^ 6 + X ^ 3 + 1 : F2[X]).natDegree = 6 :=
    Polynomial.natDegree_eq_of_degree_eq_some hd_deg_eq
  have hd_monic : (X ^ 6 + X ^ 3 + 1 : F2[X]).Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hd_deg]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rw [← Polynomial.C_1, Polynomial.coeff_C]; decide
  have hg_monic : g.Monic := hf_monic.mul hd_monic
  have hf_dvd_g : f ∣ g := dvd_mul_right f (X ^ 6 + X ^ 3 + 1)
  have hgh : g * (X ^ 2 + X + 1) = (X ^ 9 - 1 : F2[X]) :=
    poly_f2_eq_of_sub_eq_two_mul (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
      (by ring)
  have hg_dvd : g ∣ (X ^ 9 - 1 : F2[X]) := ⟨X ^ 2 + X + 1, hgh.symm⟩
  have hh_eq : h = X ^ 2 + X + 1 := divByMonic_eq_of_mul_eq hg_monic hgh
  have hh_monic : h.Monic := by
    have hXn_monic : (X ^ 9 - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by decide)
    exact monic_divByMonic_of_dvd hg_monic hXn_monic hg_dvd
  have ht : t = 1 := Polynomial.natDegree_X_add_C 1
  have hr : r = 7 := by
    change ((X + 1 : F2[X]) * (X ^ 6 + X ^ 3 + 1)).natDegree = 7
    rw [Polynomial.natDegree_mul hf_monic.ne_zero hd_monic.ne_zero]
    change t + (X ^ 6 + X ^ 3 + 1 : F2[X]).natDegree = 7
    rw [ht, hd_deg]
  have hh_deg : h.natDegree = 2 := by
    have hXn_monic : (X ^ 9 - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by decide)
    rw [natDegree_divByMonic_of_dvd hg_monic hXn_monic hg_dvd, natDegree_X_pow_sub_one_f2]
    change 9 - r = 2
    omega
  have hcop_fh : IsCoprime f h := by
    rw [hh_eq]
    exact ⟨X, 1, poly_f2_eq_of_sub_eq_two_mul (X ^ 2 + X) (by ring)⟩
  have hmax : ∀ g' : F2[X], g' ∣ f * g → g' ∣ (X ^ 9 - 1 : F2[X]) → g' ∣ g :=
    (isCoprime_divByMonic_iff_maximal_dvd hg_monic hg_dvd).mp hcop_fh
  have hcop_dh : IsCoprime (X ^ 6 + X ^ 3 + 1 : F2[X]) h := by
    rw [hh_eq]
    exact ⟨1, X ^ 4 + X ^ 3, poly_f2_eq_of_sub_eq_two_mul (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3) (by ring)⟩
  have hcop_qh : ∀ i, IsCoprime (qVec i) h := fun i ↦ by
    fin_cases i
    exact hcop_dh
  have hcop_gh : IsCoprime g h := hcop_fh.mul_left hcop_dh
  have hI_eq : I = Ideal.span {f2ToS 9 (g ^ 2)} := by
    change (oneGenQTSubmodule G).map (psiProj 9 1 0) = Ideal.span {f2ToS 9 (g ^ 2)}
    rw [map_psiProj_oneGenQTSubmodule]
    dsimp only [G]
    rw [typeBGen_apply]
    have hqfg : qVec 0 * f * g = g ^ 2 := by dsimp [qVec, f, g]; ring
    rw [hqfg]
  have htypeB : IsTypeBFactorPowerIdeal 9 0 I := by
    rw [isTypeBFactorPowerIdeal_iff, hI_eq]
    refine ⟨2, ![X + 1, X ^ 6 + X ^ 3 + 1], ![2, 2], ?_, ⟨0, by decide, by decide⟩, ?_⟩
    · intro k
      fin_cases k
      · exact dvd_trans hf_dvd_g hg_dvd
      · exact dvd_trans (dvd_mul_left (X ^ 6 + X ^ 3 + 1) f) hg_dvd
    · have hprod : (∏ k : Fin 2, (![X + 1, X ^ 6 + X ^ 3 + 1] : Fin 2 → F2[X]) k ^
          (![2, 2] : Fin 2 → ℕ) k) = g ^ 2 := by
        rw [Fin.prod_univ_two]
        dsimp [g]
        ring
      rw [hprod]
  have hnotA1 : ¬ IsTypeA1Ideal 9 I := by
    rw [isTypeA1Ideal_iff, hI_eq]
    rintro ⟨d₀, hd₀_dvd, hspan⟩
    have hd₀_mem : f2ToS 9 d₀ ∈ Ideal.span {f2ToS 9 (g ^ 2)} := by
      rw [hspan]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hd₀_mem
    rcases hd₀_mem with ⟨s, hs⟩
    rcases f2ToS_surjective 9 s with ⟨q, rfl⟩
    rw [← map_mul, ← sub_eq_zero, ← map_sub, f2ToS_eq_zero_iff] at hs
    have hg2_sq : g ^ 2 ∣ (X ^ 9 - 1 : F2[X]) ^ 2 := pow_dvd_pow_of_dvd hg_dvd 2
    have hg2_d0 : g ^ 2 ∣ d₀ := by
      have h1 : g ^ 2 ∣ d₀ - g ^ 2 * q := dvd_trans hg2_sq hs
      have h2 : g ^ 2 ∣ g ^ 2 * q := dvd_mul_right (g ^ 2) q
      have h3 : d₀ = (d₀ - g ^ 2 * q) + g ^ 2 * q := by ring
      rw [h3]
      exact dvd_add h1 h2
    have hg2_Xn : g ^ 2 ∣ g * h := by
      rw [divByMonic_mul_self hg_monic hg_dvd]
      exact dvd_trans hg2_d0 hd₀_dvd
    have hg_h : g ∣ h := by
      rw [sq] at hg2_Xn
      exact (mul_dvd_mul_iff_left hg_monic.ne_zero).mp hg2_Xn
    have hle := Polynomial.natDegree_le_of_dvd hg_h hh_monic.ne_zero
    change r ≤ h.natDegree at hle
    omega
  have hnotA2 : ¬ IsTypeA2Ideal 9 I := by
    rw [isTypeA2Ideal_iff, hI_eq]
    rintro ⟨d₀, _, hspan⟩
    have hg2_mem : f2ToS 9 (g ^ 2) ∈ Ideal.span {uS 9 * f2ToS 9 d₀} := by
      rw [← hspan]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hg2_mem
    rcases hg2_mem with ⟨s, hs⟩
    have hu0 : uS 9 * f2ToS 9 (g ^ 2) = 0 := by
      rw [hs]
      calc
        uS 9 * (uS 9 * f2ToS 9 d₀ * s) = (uS 9 * uS 9) * (f2ToS 9 d₀ * s) := by ring
        _ = 0 := by rw [uS_mul_self, zero_mul]
    rw [uS_mul_f2ToS_eq_zero_iff, ← divByMonic_mul_self hg_monic hg_dvd, sq,
      mul_dvd_mul_iff_left hg_monic.ne_zero] at hu0
    have hunit : IsUnit h := hcop_gh.symm.isUnit_of_dvd' dvd_rfl hu0
    have hdeg0 : h.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  have hF_ne : typeBAuxGen 9 qVec f ≠ 0 := by
    intro h0
    have h00 := congr_fun h0 0
    change uS 9 * f2ToS 9 ((X ^ 6 + X ^ 3 + 1) * (X + 1)) = 0 at h00
    rw [mul_comm (X ^ 6 + X ^ 3 + 1), uS_mul_f2ToS_eq_zero_iff] at h00
    have hdeg := Polynomial.natDegree_le_of_dvd h00 hg_monic.ne_zero
    rw [natDegree_X_pow_sub_one_f2] at hdeg
    change 9 ≤ r at hdeg
    omega
  have hF_S1 : typeBAuxGen 9 qVec f ∈ Submodule.span R S1 := by
    have hk1 : 1 < 9 - r := by omega
    have hgen_mem : (xS 9 ^ (1 : ℕ)) • G ∈ S1 := ⟨⟨1, hk1⟩, Set.mem_univ _, rfl⟩
    have hsmul_mem : uElem • ((xS 9 ^ (1 : ℕ)) • G) ∈ Submodule.span R S1 :=
      Submodule.smul_mem _ uElem (Submodule.subset_span hgen_mem)
    convert hsmul_mem using 1
    ext i
    fin_cases i
    change uS 9 * f2ToS 9 (qVec 0 * f) =
      uElem • (xS 9 ^ (1 : ℕ) * f2ToS 9 (qVec 0 * f * g))
    have hXg : X * g - 1 = (X ^ 2 + X + 1 : F2[X]) * (X ^ 6 + X ^ 4 + 1) :=
      poly_f2_eq_of_sub_eq_two_mul (-(X ^ 6 + 1)) (by dsimp [g]; ring)
    have hpoly : X * (qVec 0 * f * g) =
        (X ^ 9 - 1) * (X ^ 6 + X ^ 4 + 1) + (qVec 0 * f) := by
      have hqf : qVec 0 * f = g := by dsimp [qVec, f, g]; ring
      rw [hqf, ← hgh]
      have h1 : g * (X * g - 1) = g * ((X ^ 2 + X + 1) * (X ^ 6 + X ^ 4 + 1)) :=
        congr_arg (g * ·) hXg
      calc
        X * (g * g) = g * (X * g - 1) + g := by ring
        _ = g * ((X ^ 2 + X + 1) * (X ^ 6 + X ^ 4 + 1)) + g := by rw [h1]
        _ = g * (X ^ 2 + X + 1) * (X ^ 6 + X ^ 4 + 1) + g := by ring
    rw [uElem_smul_eq_uS_mul, pow_one, ← f2ToS_X, ← RingHom.map_mul, hpoly,
      RingHom.map_add, RingHom.map_mul (f2ToS 9) (X ^ 9 - 1), f2ToS_X_pow_sub_one,
      mul_add (uS 9), ← mul_assoc, uS_mul_self, zero_mul, zero_add]
  have hF_S2 : typeBAuxGen 9 qVec f ∈ Submodule.span R S2 := by
    have hk0 : 0 < r - t := by omega
    have hgen_mem : (xS 9 ^ (0 : ℕ)) • typeBAuxGen 9 qVec f ∈ S2 :=
      ⟨⟨0, hk0⟩, Set.mem_univ _, rfl⟩
    simpa using Submodule.subset_span hgen_mem
  have hmem_inf : typeBAuxGen 9 qVec f ∈ Submodule.span R S1 ⊓ Submodule.span R S2 :=
    ⟨hF_S1, hF_S2⟩
  refine ⟨hf_monic, hg_monic, hf_dvd_g, hg_dvd, hmax, hcop_qh, htypeB, hnotA1, hnotA2,
    hF_ne, hmem_inf, ?_⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem_inf
  exact hF_ne hmem_inf

/-! ### Theorem 3.3: Spanning, Sharp Repaired Disjointness, and Cardinality -/

private lemma typeB_f2ToS_h_smul (n : ℕ) {l : ℕ} (qVec : Fin l → F2[X]) (f : F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) :
    (f2ToS n ((X ^ n - 1) /ₘ g)) • typeBGen n qVec f g = typeBAuxGen n qVec f := by
  ext i
  change f2ToS n ((X ^ n - 1) /ₘ g) * f2ToS n (qVec i * f * g) =
    uS n * f2ToS n (qVec i * f)
  rw [← RingHom.map_mul, show ((X ^ n - 1) /ₘ g) * (qVec i * f * g) =
    (g * ((X ^ n - 1) /ₘ g)) * (qVec i * f) by ring,
    divByMonic_mul_self hg_monic hg_dvd, RingHom.map_mul, f2ToS_X_pow_sub_one]

private lemma typeB_uS_mul_auxGen (n : ℕ) {l : ℕ} (qVec : Fin l → F2[X]) (f : F2[X]) (i : Fin l) :
    uS n * typeBAuxGen n qVec f i = 0 := by
  rw [typeBAuxGen_apply, ← mul_assoc, uS_mul_self, zero_mul]

private lemma typeB_uS_f2ToS_h_smul (n : ℕ) {l : ℕ} (qVec : Fin l → F2[X]) (f : F2[X]) {g : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) :
    (uS n * f2ToS n ((X ^ n - 1) /ₘ g)) • typeBGen n qVec f g = 0 := by
  rw [mul_smul, typeB_f2ToS_h_smul n qVec f hg_monic hg_dvd]
  ext i
  exact typeB_uS_mul_auxGen n qVec f i

private lemma typeB_f2ToS_d_smul_auxGen (n : ℕ) {l : ℕ} (qVec : Fin l → F2[X]) {f g : F2[X]}
    (hf_monic : f.Monic) (hg_monic : g.Monic) (hf_dvd_g : f ∣ g)
    (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) {U V : F2[X]}
    (hUV : U * f + V * ((X ^ n - 1) /ₘ g) = 1) :
    (f2ToS n (g /ₘ f)) • typeBAuxGen n qVec f =
      (uS n * f2ToS n U) • typeBGen n qVec f g := by
  ext i
  change f2ToS n (g /ₘ f) * (uS n * f2ToS n (qVec i * f)) =
    (uS n * f2ToS n U) * f2ToS n (qVec i * f * g)
  have h1 : f2ToS n (U * f + V * ((X ^ n - 1) /ₘ g)) = 1 := by
    rw [hUV, RingHom.map_one]
  calc
    f2ToS n (g /ₘ f) * (uS n * f2ToS n (qVec i * f))
        = uS n * (f2ToS n (U * f + V * ((X ^ n - 1) /ₘ g)) *
            (f2ToS n (g /ₘ f) * f2ToS n (qVec i * f))) := by
          rw [h1, one_mul, mul_left_comm]
    _ = uS n * f2ToS n (U * (qVec i * f * (f * (g /ₘ f)))) +
          uS n * f2ToS n ((V * qVec i) * ((f * (g /ₘ f)) * ((X ^ n - 1) /ₘ g))) := by
          rw [← RingHom.map_mul, ← RingHom.map_mul, ← mul_add, ← RingHom.map_add]
          congr 2
          ring
    _ = (uS n * f2ToS n U) * f2ToS n (qVec i * f * g) := by
          rw [divByMonic_mul_self hf_monic hf_dvd_g, divByMonic_mul_self hg_monic hg_dvd,
            RingHom.map_mul, RingHom.map_mul (f2ToS n) (V * qVec i), f2ToS_X_pow_sub_one]
          have hzero : uS n * (f2ToS n (V * qVec i) * uS n) = 0 := by
            rw [mul_comm (f2ToS n _), ← mul_assoc, uS_mul_self, zero_mul]
          rw [hzero, add_zero, ← mul_assoc]

private lemma typeB_decomp (n : ℕ) [NeZero n] {l : ℕ} (qVec : Fin l → F2[X]) {f g : F2[X]}
    (hf_monic : f.Monic) (hg_monic : g.Monic) (hf_dvd_g : f ∣ g)
    (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) (hcop_fh : IsCoprime f ((X ^ n - 1) /ₘ g))
    (s : S n) :
    ∃ (α : Fin (n - g.natDegree) → R) (β : Fin (g.natDegree - f.natDegree) → F2),
      (∑ k : Fin (n - g.natDegree), α k • ((xS n ^ (k : ℕ)) • typeBGen n qVec f g)) +
        (∑ j : Fin (g.natDegree - f.natDegree),
          (algebraMap F2 R (β j)) • ((xS n ^ (j : ℕ)) • typeBAuxGen n qVec f)) =
        s • typeBGen n qVec f g := by
  let h : F2[X] := (X ^ n - 1) /ₘ g
  let d : F2[X] := g /ₘ f
  have hXn_monic : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hh_monic : h.Monic := monic_divByMonic_of_dvd hg_monic hXn_monic hg_dvd
  have hh_deg : h.natDegree = n - g.natDegree := by
    rw [natDegree_divByMonic_of_dvd hg_monic hXn_monic hg_dvd,
      natDegree_X_pow_sub_one_f2]
  have hd_monic : d.Monic := monic_divByMonic_of_dvd hf_monic hg_monic hf_dvd_g
  have hd_deg : d.natDegree = g.natDegree - f.natDegree :=
    natDegree_divByMonic_of_dvd hf_monic hg_monic hf_dvd_g
  obtain ⟨p, rfl⟩ := f2ToS_surjective n s
  obtain ⟨U, V, hUV⟩ := hcop_fh
  let R₀ : F2[X] := p %ₘ h
  let Q₀ : F2[X] := p /ₘ h
  let R₁ : F2[X] := Q₀ %ₘ d
  let Q₁ : F2[X] := Q₀ /ₘ d
  let R₂ : F2[X] := (Q₁ * U) %ₘ h
  let Q₂ : F2[X] := (Q₁ * U) /ₘ h
  have hp : p = R₀ + Q₀ * h := by
    simpa [R₀, Q₀, mul_comm] using (Polynomial.modByMonic_add_div p h).symm
  have hQ₀ : Q₀ = R₁ + Q₁ * d := by
    simpa [R₁, Q₁, mul_comm] using (Polynomial.modByMonic_add_div Q₀ d).symm
  have hQ₁U : Q₁ * U = R₂ + Q₂ * h := by
    simpa [R₂, Q₂, mul_comm] using (Polynomial.modByMonic_add_div (Q₁ * U) h).symm
  refine ⟨fun k ↦ algebraMap F2 R (R₀.coeff (k : ℕ)) + uElem * algebraMap F2 R (R₂.coeff (k : ℕ)),
    fun j ↦ R₁.coeff (j : ℕ), ?_⟩
  rw [r_sum_xS_pow_smul_eq, ← f2ToS_polyOfFinCoeffs_smul]
  have hfst :
      (fun k : Fin (n - g.natDegree) ↦
        (algebraMap F2 R (R₀.coeff (k : ℕ)) + uElem * algebraMap F2 R (R₂.coeff (k : ℕ))).fst) =
      fun k : Fin (n - g.natDegree) ↦ R₀.coeff (k : ℕ) := by
    ext k
    simp [algebraMap_F2_R_fst]
  have hsnd :
      (fun k : Fin (n - g.natDegree) ↦
        (algebraMap F2 R (R₀.coeff (k : ℕ)) + uElem * algebraMap F2 R (R₂.coeff (k : ℕ))).snd) =
      fun k : Fin (n - g.natDegree) ↦ R₂.coeff (k : ℕ) := by
    ext k
    simp [algebraMap_F2_R_fst, algebraMap_F2_R_snd]
  rw [hfst, hsnd, ← modByMonic_eq_polyOfFinCoeffs hh_monic hh_deg p,
    ← modByMonic_eq_polyOfFinCoeffs hh_monic hh_deg (Q₁ * U),
    ← modByMonic_eq_polyOfFinCoeffs hd_monic hd_deg Q₀]
  change (f2ToS n R₀ + uS n * f2ToS n R₂) • typeBGen n qVec f g +
      (f2ToS n R₁) • typeBAuxGen n qVec f =
    (f2ToS n p) • typeBGen n qVec f g
  have hstep3 : (uS n * f2ToS n (Q₁ * U)) • typeBGen n qVec f g =
      (uS n * f2ToS n R₂) • typeBGen n qVec f g := by
    have hzero : (uS n * (f2ToS n Q₂ * f2ToS n h)) • typeBGen n qVec f g = 0 := by
      have hcomm : uS n * (f2ToS n Q₂ * f2ToS n h) = f2ToS n Q₂ * (uS n * f2ToS n h) := by ring
      rw [hcomm, mul_smul, typeB_uS_f2ToS_h_smul n qVec f hg_monic hg_dvd, smul_zero]
    rw [hQ₁U, RingHom.map_add, RingHom.map_mul, mul_add, add_smul, hzero, add_zero]
  have hstep2 : (f2ToS n Q₀) • typeBAuxGen n qVec f =
      (f2ToS n R₁) • typeBAuxGen n qVec f +
        (uS n * f2ToS n R₂) • typeBGen n qVec f g := by
    have hQU : (f2ToS n Q₁ * f2ToS n d) • typeBAuxGen n qVec f =
        (uS n * f2ToS n R₂) • typeBGen n qVec f g := by
      rw [mul_smul, typeB_f2ToS_d_smul_auxGen n qVec hf_monic hg_monic hf_dvd_g hg_dvd hUV,
        smul_smul,
        show f2ToS n Q₁ * (uS n * f2ToS n U) = uS n * (f2ToS n Q₁ * f2ToS n U) by ring,
        ← RingHom.map_mul, hstep3]
    rw [hQ₀, RingHom.map_add, RingHom.map_mul, add_smul, hQU]
  have hstep1 : (f2ToS n Q₀ * f2ToS n h) • typeBGen n qVec f g =
      (f2ToS n Q₀) • typeBAuxGen n qVec f := by
    rw [mul_smul, typeB_f2ToS_h_smul n qVec f hg_monic hg_dvd]
  calc
    (f2ToS n R₀ + uS n * f2ToS n R₂) • typeBGen n qVec f g +
        (f2ToS n R₁) • typeBAuxGen n qVec f
        = (f2ToS n R₀) • typeBGen n qVec f g +
            ((f2ToS n R₁) • typeBAuxGen n qVec f +
              (uS n * f2ToS n R₂) • typeBGen n qVec f g) := by
          rw [add_smul]; abel
    _ = (f2ToS n R₀) • typeBGen n qVec f g +
          (f2ToS n Q₀) • typeBAuxGen n qVec f := by rw [← hstep2]
    _ = (f2ToS n R₀) • typeBGen n qVec f g +
          (f2ToS n Q₀ * f2ToS n h) • typeBGen n qVec f g := by rw [← hstep1]
    _ = (f2ToS n p) • typeBGen n qVec f g := by
          rw [hp, RingHom.map_add, RingHom.map_mul, add_smul]

private lemma dvd_of_collective_coprime {l : ℕ} (qVec : Fin l → F2[X]) {d B : F2[X]}
    (hcop : ∀ c : F2[X], (∀ i, c ∣ qVec i) → c ∣ d → IsUnit c)
    (hdvd : ∀ i, d ∣ B * qVec i) : d ∣ B := by
  let I : Ideal F2[X] := Ideal.span (Set.range qVec ∪ {d})
  let c : F2[X] := Submodule.IsPrincipal.generator I
  have hc_span : I = Ideal.span {c} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hc_q : ∀ i, c ∣ qVec i := fun i ↦ by
    have hmem : qVec i ∈ Ideal.span {c} := by
      rw [← hc_span]
      exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    exact Ideal.mem_span_singleton.mp hmem
  have hc_d : c ∣ d := by
    have hmem : d ∈ Ideal.span {c} := by
      rw [← hc_span]
      exact Ideal.subset_span (Or.inr rfl)
    exact Ideal.mem_span_singleton.mp hmem
  have hunit : IsUnit c := hcop c hc_q hc_d
  have h1_mem : (1 : F2[X]) ∈ I := by
    rw [hc_span, Ideal.mem_span_singleton]
    exact isUnit_iff_dvd_one.mp hunit
  let J : Ideal F2[X] :=
    { carrier := {a : F2[X] | d ∣ B * a}
      add_mem' := fun {a b} ha hb ↦ by
        change d ∣ B * (a + b)
        rw [mul_add]
        exact dvd_add ha hb
      zero_mem' := by
        change d ∣ B * 0
        rw [mul_zero]
        exact dvd_zero d
      smul_mem' := fun r {a} ha ↦ by
        change d ∣ B * (r * a)
        rw [mul_left_comm]
        exact dvd_mul_of_dvd_right ha r }
  have hIJ : I ≤ J := by
    rw [Ideal.span_le]
    rintro a (⟨i, rfl⟩ | ha)
    · exact hdvd i
    · rw [Set.mem_singleton_iff] at ha
      rw [ha]
      change d ∣ B * d
      exact dvd_mul_left d B
  have h1J : (1 : F2[X]) ∈ J := hIJ h1_mem
  simpa [J] using h1J

private lemma typeB_eq_zero_of_sum_eq (n : ℕ) [NeZero n] {l : ℕ} [Nonempty (Fin l)]
    (qVec : Fin l → F2[X])
    {f g : F2[X]} (hf_monic : f.Monic) (hg_monic : g.Monic) (hf_dvd_g : f ∣ g)
    (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop_qh : ∀ i, IsCoprime (qVec i) ((X ^ n - 1) /ₘ g))
    (hcop_fh : IsCoprime f ((X ^ n - 1) /ₘ g))
    (hcop_qg : ∀ d : F2[X], (∀ i, d ∣ qVec i) → d ∣ (g /ₘ f) → IsUnit d)
    (α : Fin (n - g.natDegree) → R) (β : Fin (g.natDegree - f.natDegree) → F2)
    (heq : ∑ k : Fin (n - g.natDegree), α k • ((xS n ^ (k : ℕ)) • typeBGen n qVec f g) =
      ∑ j : Fin (g.natDegree - f.natDegree),
        (algebraMap F2 R (β j)) • ((xS n ^ (j : ℕ)) • typeBAuxGen n qVec f)) :
    α = 0 ∧ β = 0 := by
  let h : F2[X] := (X ^ n - 1) /ₘ g
  let d : F2[X] := g /ₘ f
  have hXn_monic : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hh_monic : h.Monic := monic_divByMonic_of_dvd hg_monic hXn_monic hg_dvd
  have hh_deg : h.natDegree = n - g.natDegree := by
    rw [natDegree_divByMonic_of_dvd hg_monic hXn_monic hg_dvd,
      natDegree_X_pow_sub_one_f2]
  have hd_monic : d.Monic := monic_divByMonic_of_dvd hf_monic hg_monic hf_dvd_g
  have hd_deg : d.natDegree = g.natDegree - f.natDegree :=
    natDegree_divByMonic_of_dvd hf_monic hg_monic hf_dvd_g
  obtain ⟨i₀⟩ := ‹Nonempty (Fin l)›
  have hcop_qfi₀_h : IsCoprime (qVec i₀ * f) h := (hcop_qh i₀).mul_left hcop_fh
  let γ₀ : Fin (n - g.natDegree) → F2 := fun k ↦ (α k).fst
  let γ₁ : Fin (n - g.natDegree) → F2 := fun k ↦ (α k).snd
  let A₀ : F2[X] := polyOfFinCoeffs γ₀
  let A₁ : F2[X] := polyOfFinCoeffs γ₁
  let B : F2[X] := polyOfFinCoeffs β
  have hcoord : ∀ i : Fin l,
      (f2ToS n A₀ + uS n * f2ToS n A₁) * f2ToS n (qVec i * f * g) =
        f2ToS n B * (uS n * f2ToS n (qVec i * f)) := fun i ↦ by
    have hi := congr_fun heq i
    rw [r_sum_xS_pow_smul_eq, ← f2ToS_polyOfFinCoeffs_smul] at hi
    exact hi
  have hu_hi₀ := congr_arg (fun s : S n ↦ uS n * s) (hcoord i₀)
  have hu_lhs : uS n * ((f2ToS n A₀ + uS n * f2ToS n A₁) * f2ToS n (qVec i₀ * f * g)) =
      uS n * f2ToS n (g * (A₀ * (qVec i₀ * f))) := by
    rw [add_mul, mul_add, ← mul_assoc (uS n) (uS n * _), ← mul_assoc (uS n) (uS n),
      uS_mul_self, zero_mul, zero_mul, add_zero, ← RingHom.map_mul]
    congr 2
    ring
  have hu_rhs : uS n * (f2ToS n B * (uS n * f2ToS n (qVec i₀ * f))) = 0 := by
    rw [← mul_assoc (f2ToS n B), mul_comm (f2ToS n B) (uS n), mul_assoc (uS n),
      ← mul_assoc (uS n) (uS n), uS_mul_self, zero_mul]
  rw [hu_lhs, hu_rhs, uS_mul_f2ToS_eq_zero_iff,
    ← divByMonic_mul_self hg_monic hg_dvd,
    mul_dvd_mul_iff_left hg_monic.ne_zero] at hu_hi₀
  have hA₀_dvd : h ∣ A₀ := hcop_qfi₀_h.symm.dvd_of_dvd_mul_right hu_hi₀
  have hγ₀ : γ₀ = 0 := eq_zero_of_natDegree_dvd_polyOfFinCoeffs hh_deg γ₀ hA₀_dvd
  have hA₀_zero : A₀ = 0 := (polyOfFinCoeffs_eq_zero_iff γ₀).mpr hγ₀
  have hXn_eq : (X ^ n - 1 : F2[X]) = f * (d * h) := by
    calc
      (X ^ n - 1 : F2[X]) = g * h := (divByMonic_mul_self hg_monic hg_dvd).symm
      _ = (f * d) * h := by rw [divByMonic_mul_self hf_monic hf_dvd_g]
      _ = f * (d * h) := by ring
  have hdh_dvd : ∀ i : Fin l, d * h ∣ (A₁ * g - B) * qVec i := fun i ↦ by
    have hi := hcoord i
    rw [hA₀_zero, RingHom.map_zero, zero_add] at hi
    have hi_sub : uS n * f2ToS n (f * ((A₁ * g - B) * qVec i)) = 0 := by
      have hrew : uS n * f2ToS n (f * ((A₁ * g - B) * qVec i)) =
          (uS n * f2ToS n A₁) * f2ToS n (qVec i * f * g) -
            f2ToS n B * (uS n * f2ToS n (qVec i * f)) := by
        rw [mul_assoc (uS n), ← RingHom.map_mul, mul_left_comm (f2ToS n B), ← RingHom.map_mul,
          ← mul_sub, ← RingHom.map_sub]
        congr 2
        ring
      rw [hrew, hi, sub_self]
    rw [uS_mul_f2ToS_eq_zero_iff, hXn_eq, mul_dvd_mul_iff_left hf_monic.ne_zero] at hi_sub
    exact hi_sub
  have hd_dvd_Bq : ∀ i : Fin l, d ∣ B * qVec i := fun i ↦ by
    have h1 : d ∣ (A₁ * g - B) * qVec i := dvd_trans (dvd_mul_right d h) (hdh_dvd i)
    have h2 : d ∣ A₁ * g * qVec i := ⟨A₁ * f * qVec i, by
      calc
        A₁ * g * qVec i = A₁ * (f * d) * qVec i := by rw [divByMonic_mul_self hf_monic hf_dvd_g]
        _ = d * (A₁ * f * qVec i) := by ring⟩
    have h3 : B * qVec i = A₁ * g * qVec i - (A₁ * g - B) * qVec i := by ring
    rw [h3]
    exact dvd_sub h2 h1
  have hd_dvd_B : d ∣ B := dvd_of_collective_coprime qVec hcop_qg hd_dvd_Bq
  have hβ : β = 0 := eq_zero_of_natDegree_dvd_polyOfFinCoeffs hd_deg β hd_dvd_B
  have hB_zero : B = 0 := (polyOfFinCoeffs_eq_zero_iff β).mpr hβ
  have hi₀_sub := hdh_dvd i₀
  rw [hB_zero, sub_zero, show A₁ * g * qVec i₀ = d * (A₁ * (qVec i₀ * f)) by
    calc
      A₁ * g * qVec i₀ = A₁ * (f * d) * qVec i₀ := by rw [divByMonic_mul_self hf_monic hf_dvd_g]
      _ = d * (A₁ * (qVec i₀ * f)) := by ring,
    mul_dvd_mul_iff_left hd_monic.ne_zero] at hi₀_sub
  have hA₁_dvd : h ∣ A₁ := hcop_qfi₀_h.symm.dvd_of_dvd_mul_right hi₀_sub
  have hγ₁ : γ₁ = 0 := eq_zero_of_natDegree_dvd_polyOfFinCoeffs hh_deg γ₁ hA₁_dvd
  refine ⟨?_, hβ⟩
  ext k
  · exact congr_fun hγ₀ k
  · exact congr_fun hγ₁ k

/-- **Theorem 3.3 (Spanning)** (Section 3, lines 199–200):
For a Type $B$ one-generator $(1+u)$-QT code generated by
$G = (q_0 f g, \ldots, q_{l-1} f g) \in S_n^l$ with monic $f \mid g \mid (X^n - 1)$ and $g$ of
maximal degree satisfying $f \mid g \mid (X^n - 1)$ for $f g$
($\forall g',\, g' \mid f g \to g' \mid (X^n - 1) \to g' \mid g$), the set $S_1 \cup S_2$
generates $C = S_n G$ over $R$. -/
theorem theorem_3_3_span (n : ℕ) [NeZero n] {l : ℕ} (qVec : Fin l → F2[X]) {f g : F2[X]}
    (hf_monic : f.Monic) (hg_monic : g.Monic) (hf_dvd_g : f ∣ g)
    (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hmax : ∀ g' : F2[X], g' ∣ f * g → g' ∣ (X ^ n - 1 : F2[X]) → g' ∣ g) :
    let r : ℕ := g.natDegree
    let t : ℕ := f.natDegree
    let S1 : Set (Fin l → S n) :=
      (fun k : Fin (n - r) ↦ (xS n ^ (k : ℕ)) • typeBGen n qVec f g) '' Set.univ
    let S2 : Set (Fin l → S n) :=
      (fun k : Fin (r - t) ↦ (xS n ^ (k : ℕ)) • typeBAuxGen n qVec f) '' Set.univ
    ((oneGenQTSubmodule (typeBGen n qVec f g)).restrictScalars R) =
      Submodule.span R (S1 ∪ S2) := by
  intro r t S1 S2
  have hcop_fh : IsCoprime f ((X ^ n - 1 : F2[X]) /ₘ g) :=
    (isCoprime_divByMonic_iff_maximal_dvd hg_monic hg_dvd).mpr hmax
  apply le_antisymm
  · intro c hc
    change c ∈ oneGenQTSubmodule (typeBGen n qVec f g) at hc
    rw [mem_oneGenQTSubmodule_iff] at hc
    rcases hc with ⟨s, rfl⟩
    obtain ⟨α, β, hαβ⟩ := typeB_decomp n qVec hf_monic hg_monic hf_dvd_g hg_dvd hcop_fh s
    rw [← hαβ, Submodule.span_union]
    refine Submodule.add_mem_sup ?_ ?_
    · dsimp only [S1]
      rw [mem_span_xS_pow_smul_iff]
      exact ⟨α, rfl⟩
    · dsimp only [S2]
      rw [mem_span_xS_pow_smul_iff_f2 n (typeBAuxGen n qVec f) (typeB_uS_mul_auxGen n qVec f)]
      exact ⟨β, rfl⟩
  · rw [Submodule.span_le]
    rintro c (⟨k, _, rfl⟩ | ⟨j, _, rfl⟩)
    · change (xS n ^ (k : ℕ)) • typeBGen n qVec f g ∈ oneGenQTSubmodule (typeBGen n qVec f g)
      rw [mem_oneGenQTSubmodule_iff]
      exact ⟨xS n ^ (k : ℕ), rfl⟩
    · change (xS n ^ (j : ℕ)) • typeBAuxGen n qVec f ∈ oneGenQTSubmodule (typeBGen n qVec f g)
      rw [mem_oneGenQTSubmodule_iff, ← typeB_f2ToS_h_smul n qVec f hg_monic hg_dvd, smul_smul]
      exact ⟨xS n ^ (j : ℕ) * f2ToS n ((X ^ n - 1) /ₘ g), rfl⟩

/-- **Theorem 3.3 (Disjointness, Sharp Repaired Form)** (Section 3, lines 199–209):
Under maximal-degree $g$ (`hmax`), $\gcd(q_i, h) = 1$, and the sharp collective coprimality
condition $\gcd(q_0, \ldots, q_{l-1}, g / f) = 1$, the $R$-spans of $S_1$ and $S_2$ intersect
trivially: $\mathrm{Span}_R(S_1) \cap \mathrm{Span}_R(S_2) = \{0\}$. -/
theorem theorem_3_3_disjoint (n : ℕ) [NeZero n] {l : ℕ} (qVec : Fin l → F2[X]) {f g : F2[X]}
    (hf_monic : f.Monic) (hg_monic : g.Monic) (hf_dvd_g : f ∣ g)
    (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hmax : ∀ g' : F2[X], g' ∣ f * g → g' ∣ (X ^ n - 1 : F2[X]) → g' ∣ g)
    (hcop_qh : ∀ i, IsCoprime (qVec i) ((X ^ n - 1) /ₘ g))
    (hcop_qg : ∀ d : F2[X], (∀ i, d ∣ qVec i) → d ∣ (g /ₘ f) → IsUnit d) :
    let r : ℕ := g.natDegree
    let t : ℕ := f.natDegree
    let S1 : Set (Fin l → S n) :=
      (fun k : Fin (n - r) ↦ (xS n ^ (k : ℕ)) • typeBGen n qVec f g) '' Set.univ
    let S2 : Set (Fin l → S n) :=
      (fun k : Fin (r - t) ↦ (xS n ^ (k : ℕ)) • typeBAuxGen n qVec f) '' Set.univ
    Submodule.span R S1 ⊓ Submodule.span R S2 = ⊥ := by
  intro r t S1 S2
  rw [eq_bot_iff]
  rintro e ⟨he1, he2⟩
  by_cases hl : l = 0
  · subst hl
    rw [Submodule.mem_bot]
    exact Subsingleton.elim e 0
  · have : Nonempty (Fin l) := ⟨⟨0, Nat.pos_of_ne_zero hl⟩⟩
    have hcop_fh : IsCoprime f ((X ^ n - 1 : F2[X]) /ₘ g) :=
      (isCoprime_divByMonic_iff_maximal_dvd hg_monic hg_dvd).mpr hmax
    change e ∈ Submodule.span R ((fun k : Fin (n - r) ↦
      (xS n ^ (k : ℕ)) • typeBGen n qVec f g) '' Set.univ) at he1
    change e ∈ Submodule.span R ((fun k : Fin (r - t) ↦
      (xS n ^ (k : ℕ)) • typeBAuxGen n qVec f) '' Set.univ) at he2
    rw [mem_span_xS_pow_smul_iff] at he1
    rw [mem_span_xS_pow_smul_iff_f2 n (typeBAuxGen n qVec f) (typeB_uS_mul_auxGen n qVec f)] at he2
    rcases he1 with ⟨α, hα⟩
    rcases he2 with ⟨β, hβ⟩
    have hzero :=
      typeB_eq_zero_of_sum_eq n qVec hf_monic hg_monic hf_dvd_g hg_dvd hcop_qh hcop_fh hcop_qg
        α β (hα.trans hβ.symm)
    rw [Submodule.mem_bot, ← hα, hzero.1]
    simp

private lemma natCard_R : Nat.card R = 4 := by
  let e : R ≃ F2 × F2 :=
    { toFun := fun a ↦ (a.fst, a.snd)
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun a ↦ TrivSqZeroExt.inl_fst_add_inr_snd_eq a
      right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

/-- **Theorem 3.3 (Cardinality, Sharp Repaired Form)** (Section 3, lines 199–209):
Under maximal-degree $g$ (`hmax`), $\gcd(q_i, h) = 1$, and the sharp collective coprimality
condition $\gcd(q_0, \ldots, q_{l-1}, g / f) = 1$, the Type $B$ one-generator $(1+u)$-QT code
has cardinality $|C| = 4^{n - r} 2^{r - t}$. -/
theorem theorem_3_3_natCard (n : ℕ) [NeZero n] {l : ℕ} [NeZero l] (qVec : Fin l → F2[X])
    {f g : F2[X]} (hf_monic : f.Monic) (hg_monic : g.Monic) (hf_dvd_g : f ∣ g)
    (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hmax : ∀ g' : F2[X], g' ∣ f * g → g' ∣ (X ^ n - 1 : F2[X]) → g' ∣ g)
    (hcop_qh : ∀ i, IsCoprime (qVec i) ((X ^ n - 1) /ₘ g))
    (hcop_qg : ∀ d : F2[X], (∀ i, d ∣ qVec i) → d ∣ (g /ₘ f) → IsUnit d) :
    let r : ℕ := g.natDegree
    let t : ℕ := f.natDegree
    Nat.card (oneGenQTSubmodule (typeBGen n qVec f g)) = 4 ^ (n - r) * 2 ^ (r - t) ∧
      Nat.card (oneGenQTCode (typeBGen n qVec f g)) = 4 ^ (n - r) * 2 ^ (r - t) := by
  intro r t
  have : Nonempty (Fin l) := ⟨⟨0, NeZero.pos l⟩⟩
  have hcop_fh : IsCoprime f ((X ^ n - 1 : F2[X]) /ₘ g) :=
    (isCoprime_divByMonic_iff_maximal_dvd hg_monic hg_dvd).mpr hmax
  have hcard_sub :
      Nat.card (oneGenQTSubmodule (typeBGen n qVec f g)) = 4 ^ (n - r) * 2 ^ (r - t) := by
    let Φ_val : (Fin (n - r) → R) × (Fin (r - t) → F2) → (Fin l → S n) := fun p ↦
      (∑ k : Fin (n - r), p.1 k • ((xS n ^ (k : ℕ)) • typeBGen n qVec f g)) +
        (∑ j : Fin (r - t),
          (algebraMap F2 R (p.2 j)) • ((xS n ^ (j : ℕ)) • typeBAuxGen n qVec f))
    have hΦ_mem : ∀ p, Φ_val p ∈ oneGenQTSubmodule (typeBGen n qVec f g) := fun p ↦ by
      change Φ_val p ∈ (oneGenQTSubmodule (typeBGen n qVec f g)).restrictScalars R
      rw [theorem_3_3_span n qVec hf_monic hg_monic hf_dvd_g hg_dvd hmax,
        Submodule.span_union]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [mem_span_xS_pow_smul_iff]
        exact ⟨p.1, rfl⟩
      · rw [mem_span_xS_pow_smul_iff_f2 n (typeBAuxGen n qVec f) (typeB_uS_mul_auxGen n qVec f)]
        exact ⟨p.2, rfl⟩
    let Φ : (Fin (n - r) → R) × (Fin (r - t) → F2) →
        oneGenQTSubmodule (typeBGen n qVec f g) := fun p ↦ ⟨Φ_val p, hΦ_mem p⟩
    have hbij : Function.Bijective Φ := by
      constructor
      · rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ hEq
        have hval : Φ_val (α₁, β₁) = Φ_val (α₂, β₂) := Subtype.ext_iff.mp hEq
        have hsub :
            ∑ k : Fin (n - r), (α₁ k - α₂ k) • ((xS n ^ (k : ℕ)) • typeBGen n qVec f g) =
              ∑ j : Fin (r - t),
                (algebraMap F2 R (β₂ j - β₁ j)) • ((xS n ^ (j : ℕ)) • typeBAuxGen n qVec f) := by
          simp only [sub_smul, map_sub, Finset.sum_sub_distrib]
          calc
            (∑ k : Fin (n - r), (α₁ k) • ((xS n ^ (k : ℕ)) • typeBGen n qVec f g)) -
                (∑ k : Fin (n - r), (α₂ k) • ((xS n ^ (k : ℕ)) • typeBGen n qVec f g))
                = Φ_val (α₁, β₁) -
                    ((∑ k : Fin (n - r), (α₂ k) • ((xS n ^ (k : ℕ)) • typeBGen n qVec f g)) +
                      (∑ j : Fin (r - t),
                        (algebraMap F2 R (β₁ j)) • ((xS n ^ (j : ℕ)) • typeBAuxGen n qVec f))) := by
                  dsimp only [Φ_val]; abel
            _ = Φ_val (α₂, β₂) -
                    ((∑ k : Fin (n - r), (α₂ k) • ((xS n ^ (k : ℕ)) • typeBGen n qVec f g)) +
                      (∑ j : Fin (r - t),
                        (algebraMap F2 R (β₁ j)) • ((xS n ^ (j : ℕ)) • typeBAuxGen n qVec f))) := by
                  rw [hval]
            _ = (∑ j : Fin (r - t),
                  (algebraMap F2 R (β₂ j)) • ((xS n ^ (j : ℕ)) • typeBAuxGen n qVec f)) -
                (∑ j : Fin (r - t),
                  (algebraMap F2 R (β₁ j)) • ((xS n ^ (j : ℕ)) • typeBAuxGen n qVec f)) := by
                  dsimp only [Φ_val]; abel
        have hzero :=
          typeB_eq_zero_of_sum_eq n qVec hf_monic hg_monic hf_dvd_g hg_dvd
            hcop_qh hcop_fh hcop_qg (fun k ↦ α₁ k - α₂ k) (fun j ↦ β₂ j - β₁ j) hsub
        have hα_eq : α₁ = α₂ := by
          funext k
          exact sub_eq_zero.mp (congr_fun hzero.1 k)
        have hβ_eq : β₁ = β₂ := by
          funext j
          exact (sub_eq_zero.mp (congr_fun hzero.2 j)).symm
        exact Prod.ext hα_eq hβ_eq
      · rintro ⟨c, hc⟩
        rw [mem_oneGenQTSubmodule_iff] at hc
        rcases hc with ⟨s, rfl⟩
        obtain ⟨α, β, hαβ⟩ := typeB_decomp n qVec hf_monic hg_monic hf_dvd_g hg_dvd hcop_fh s
        exact ⟨(α, β), Subtype.ext hαβ⟩
    rw [← Nat.card_congr (Equiv.ofBijective Φ hbij), Nat.card_prod,
      Nat.card_pi, Nat.card_pi, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin,
      natCard_R, Nat.card_zmod]
  refine ⟨hcard_sub, ?_⟩
  rw [oneGenQTCode_def, natCard_qtCodeOfSubmodule, hcard_sub]

/-! ### Minimum Lee Distance Helpers for Example 3.4 Bullet 3 -/

private lemma leeWeightElem_ge_fst_val (a : R) : a.fst.val ≤ TauCeti.leeWeightElem a := by
  rcases a with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

private lemma leeWeightElem_of_fst_zero (a : R) (h : a.fst = 0) :
    TauCeti.leeWeightElem a = 2 * a.snd.val := by
  rcases a with ⟨x, y⟩
  change x = 0 at h
  subst h
  fin_cases y <;> decide

private lemma phiEquiv_symm_f2ToS_add_uS_apply_local {n : ℕ} [NeZero n] {p₀ p₁ : F2[X]}
    (hp₀ : p₀.degree < (n : WithBot ℕ)) (hp₁ : p₁.degree < (n : WithBot ℕ)) (i : Fin n) :
    (phiEquiv n).symm (f2ToS n p₀ + uS n * f2ToS n p₁) i =
      algebraMap F2 R (p₀.coeff (i : ℕ)) + uElem * algebraMap F2 R (p₁.coeff (i : ℕ)) := by
  set p : R[X] := liftF2Poly p₀ + Polynomial.C uElem * liftF2Poly p₁
  have hp_deg : p.degree < (n : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    apply max_lt
    · rwa [degree_liftF2Poly]
    · calc
        (Polynomial.C uElem * liftF2Poly p₁).degree ≤
            (Polynomial.C uElem).degree + (liftF2Poly p₁).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + p₁.degree := by
          rw [degree_liftF2Poly]; exact add_le_add_left Polynomial.degree_C_le _
        _ = p₁.degree := zero_add _
        _ < (n : WithBot ℕ) := hp₁
  have hmk : f2ToS n p₀ + uS n * f2ToS n p₁ = mkS n p := by
    rw [f2ToS_apply, f2ToS_apply, uS_def, ← map_mul, ← map_add]
  have hmod : p %ₘ modulusPoly n = p := by
    apply (Polynomial.modByMonic_eq_self_iff (monic_modulusPoly n)).mpr
    rw [degree_modulusPoly n]; exact hp_deg
  rw [hmk, phiEquiv_symm_mkS, hmod, TauCeti.polyToCodeword_apply]
  simp [p]

private lemma degree_modByMonic_X_pow_sub_one_lt {n : ℕ} [NeZero n] (q : F2[X]) :
    (q %ₘ (X ^ n - 1 : F2[X])).degree < (n : WithBot ℕ) := by
  have hm : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hlt := Polynomial.degree_modByMonic_lt q hm
  have hdeg : (X ^ n - 1 : F2[X]).degree = (n : WithBot ℕ) := by
    simpa using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : F2)
  rwa [hdeg] at hlt

private lemma uS_mul_f2ToS_modByMonic (n : ℕ) (q : F2[X]) :
    uS n * f2ToS n q = uS n * f2ToS n (q %ₘ (X ^ n - 1 : F2[X])) := by
  have hdiv := (Polynomial.modByMonic_add_div q (X ^ n - 1 : F2[X])).symm
  conv_lhs => rw [hdiv]
  rw [RingHom.map_add, RingHom.map_mul, f2ToS_X_pow_sub_one, mul_add, ← mul_assoc,
    uS_mul_self, zero_mul, add_zero]

private lemma leeWeight_phiEquiv_symm_ge_coeff_sum {n : ℕ} [NeZero n] {p₀ : F2[X]}
    (hp₀ : p₀.degree < (n : WithBot ℕ)) (y : S n) :
    (∑ i : Fin n, (p₀.coeff (i : ℕ)).val) ≤
      TauCeti.leeWeight ((phiEquiv n).symm (f2ToS n p₀ + uS n * y)) := by
  rcases f2ToS_surjective n y with ⟨q, rfl⟩
  rw [uS_mul_f2ToS_modByMonic n q, TauCeti.leeWeight_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [phiEquiv_symm_f2ToS_add_uS_apply_local hp₀ (degree_modByMonic_X_pow_sub_one_lt q) i]
  have hfst : (algebraMap F2 R (p₀.coeff (i : ℕ)) +
      uElem * algebraMap F2 R ((q %ₘ (X ^ n - 1 : F2[X])).coeff (i : ℕ))).fst =
      p₀.coeff (i : ℕ) := by
    simp [algebraMap_F2_R_fst]
  calc
    (p₀.coeff (i : ℕ)).val = (algebraMap F2 R (p₀.coeff (i : ℕ)) +
        uElem * algebraMap F2 R ((q %ₘ (X ^ n - 1 : F2[X])).coeff (i : ℕ))).fst.val := by
      rw [hfst]
    _ ≤ TauCeti.leeWeightElem _ := leeWeightElem_ge_fst_val _

private lemma leeWeight_phiEquiv_symm_uS_eq_two_mul_sum {n : ℕ} [NeZero n] {p : F2[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    TauCeti.leeWeight ((phiEquiv n).symm (uS n * f2ToS n p)) =
      2 * ∑ i : Fin n, (p.coeff (i : ℕ)).val := by
  have h0 : (0 : F2[X]).degree < (n : WithBot ℕ) := by
    rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  have hrew : uS n * f2ToS n p = f2ToS n 0 + uS n * f2ToS n p := by simp
  rw [hrew, TauCeti.leeWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phiEquiv_symm_f2ToS_add_uS_apply_local h0 hp i]
  have hfst : (algebraMap F2 R ((0 : F2[X]).coeff (i : ℕ)) +
      uElem * algebraMap F2 R (p.coeff (i : ℕ))).fst = 0 := by simp [algebraMap_F2_R_fst]
  have hsnd : (algebraMap F2 R ((0 : F2[X]).coeff (i : ℕ)) +
      uElem * algebraMap F2 R (p.coeff (i : ℕ))).snd = p.coeff (i : ℕ) := by
    simp [algebraMap_F2_R_fst, algebraMap_F2_R_snd]
  rw [leeWeightElem_of_fst_zero _ hfst, hsnd]

private lemma two_le_coeff_sum_of_eval_one_zero {n : ℕ} {p : F2[X]}
    (hp : p.degree < (n : WithBot ℕ)) (hne : p ≠ 0) (heval : p.eval 1 = 0) :
    2 ≤ ∑ i : Fin n, (p.coeff (i : ℕ)).val := by
  have hp_eq : p = polyOfFinCoeffs (fun i : Fin n ↦ p.coeff (i : ℕ)) := by
    ext k
    by_cases hk : k < n
    · exact (coeff_polyOfFinCoeffs_lt (fun i : Fin n ↦ p.coeff (i : ℕ)) hk).symm
    · rw [coeff_polyOfFinCoeffs_ge _ (le_of_not_gt hk)]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hp (Nat.cast_le.mpr (le_of_not_gt hk)))
  have heval_sum : (∑ i : Fin n, p.coeff (i : ℕ)) = 0 := by
    have h1 : Polynomial.evalRingHom (1 : F2) p = 0 := heval
    conv_lhs at h1 => rw [hp_eq, polyOfFinCoeffs]
    rw [map_sum] at h1
    simpa [Polynomial.coe_evalRingHom, Polynomial.eval_monomial] using h1
  have hS_ne : ∃ i : Fin n, p.coeff (i : ℕ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [hp_eq, polyOfFinCoeffs]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, Polynomial.monomial_zero_right]
  rcases hS_ne with ⟨i₀, hi₀⟩
  have hex2 : ∃ i₁ : Fin n, i₁ ≠ i₀ ∧ p.coeff (i₁ : ℕ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : (∑ i : Fin n, p.coeff (i : ℕ)) = p.coeff (i₀ : ℕ) := by
      rw [Finset.sum_eq_single i₀]
      · intro b _ hb; exact hall b hb
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    rw [hsum] at heval_sum
    exact hi₀ heval_sum
  rcases hex2 with ⟨i₁, hi₁_ne, hi₁⟩
  have hval_one : ∀ a : F2, a ≠ 0 → a.val = 1 := fun a ha ↦ by
    fin_cases a
    · exact absurd rfl ha
    · rfl
  calc
    2 = (p.coeff (i₀ : ℕ)).val + (p.coeff (i₁ : ℕ)).val := by
      rw [hval_one _ hi₀, hval_one _ hi₁]
    _ = ∑ i ∈ ({i₀, i₁} : Finset (Fin n)), (p.coeff (i : ℕ)).val := by
      rw [Finset.sum_pair hi₁_ne.symm]
    _ ≤ ∑ i : Fin n, (p.coeff (i : ℕ)).val :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

private lemma poly_degree_lt_nine_of_le_eight {p : F2[X]} (h : ∀ k ≥ 9, p.coeff k = 0) :
    p.degree < (9 : WithBot ℕ) := by
  by_cases hp0 : p = 0
  · rw [hp0, Polynomial.degree_zero]; decide
  · rw [Polynomial.degree_eq_natDegree hp0]
    exact Nat.cast_lt.mpr (by
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (h p.natDegree hge))

/-- **Example 3.4 Bullet 3** (Section 3, line 216):
For $n = 9$, $l = 2$, $f = X + 1$, $g = (X + 1)(X^6 + X^3 + 1)$, $q_0 = X$, $q_1 = X + X^2$,
the Type $B$ one-generator $(1+u)$-QT code $C$ satisfies all hypotheses of Theorem 3.3 with
$h = X^2 + X + 1$, $r = 7$, $t = 1$, has $|C| = 4^2 \cdot 2^6 = 1024$, minimum Lee distance $8$,
and its binary Gray image $\phi(C)$ is a $[36, 10, 8]$ linear code over $\mathbb{F}_2$. -/
theorem example_3_4_bullet_3 :
    let qVec : Fin 2 → F2[X] := ![X, X + X ^ 2]
    let f : F2[X] := X + 1
    let g : F2[X] := (X + 1) * (X ^ 6 + X ^ 3 + 1)
    let h : F2[X] := (X ^ 9 - 1) /ₘ g
    let r : ℕ := g.natDegree
    let t : ℕ := f.natDegree
    let S1 : Set (Fin 2 → S 9) :=
      (fun k : Fin (9 - r) ↦ (xS 9 ^ (k : ℕ)) • typeBGen 9 qVec f g) '' Set.univ
    let S2 : Set (Fin 2 → S 9) :=
      (fun k : Fin (r - t) ↦ (xS 9 ^ (k : ℕ)) • typeBAuxGen 9 qVec f) '' Set.univ
    f.Monic ∧ g.Monic ∧ f ∣ g ∧ g ∣ (X ^ 9 - 1 : F2[X]) ∧ h = X ^ 2 + X + 1 ∧
      (∀ g' : F2[X], g' ∣ f * g → g' ∣ (X ^ 9 - 1 : F2[X]) → g' ∣ g) ∧
      (∀ i, IsCoprime (qVec i) h) ∧
      (∀ d : F2[X], (∀ i, d ∣ qVec i) → d ∣ (g /ₘ f) → IsUnit d) ∧
      ((oneGenQTSubmodule (typeBGen 9 qVec f g)).restrictScalars R) =
        Submodule.span R (S1 ∪ S2) ∧
      Submodule.span R S1 ⊓ Submodule.span R S2 = ⊥ ∧
      Nat.card (oneGenQTCode (typeBGen 9 qVec f g)) = 1024 ∧
      Module.finrank F2 (TauCeti.grayImage (oneGenQTCode (typeBGen 9 qVec f g))) = 10 ∧
      minLeeDist (oneGenQTCode (typeBGen 9 qVec f g) : Set (Fin 18 → R)) = 8 ∧
      Set.hammingMinDist
        (TauCeti.grayImage (oneGenQTCode (typeBGen 9 qVec f g)) :
          Set (Fin 18 ⊕ Fin 18 → F2)) = 8 := by
  intro qVec f g h r t S1 S2
  have hf_monic : f.Monic := Polynomial.monic_X_add_C 1
  have hd_deg_eq : (X ^ 6 + X ^ 3 + 1 : F2[X]).degree = 6 := by
    have hdeg63 : (X ^ 6 + X ^ 3 : F2[X]).degree = 6 := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow 6
      · rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; decide
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hdeg63
    · rw [hdeg63]; exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)
  have hd_deg : (X ^ 6 + X ^ 3 + 1 : F2[X]).natDegree = 6 :=
    Polynomial.natDegree_eq_of_degree_eq_some hd_deg_eq
  have hd_monic : (X ^ 6 + X ^ 3 + 1 : F2[X]).Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hd_deg]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rw [← Polynomial.C_1, Polynomial.coeff_C]; decide
  have hg_monic : g.Monic := hf_monic.mul hd_monic
  have hf_dvd_g : f ∣ g := dvd_mul_right f (X ^ 6 + X ^ 3 + 1)
  have hgh : g * (X ^ 2 + X + 1) = (X ^ 9 - 1 : F2[X]) :=
    poly_f2_eq_of_sub_eq_two_mul (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
      (by ring)
  have hg_dvd : g ∣ (X ^ 9 - 1 : F2[X]) := ⟨X ^ 2 + X + 1, hgh.symm⟩
  have hh_eq : h = X ^ 2 + X + 1 := divByMonic_eq_of_mul_eq hg_monic hgh
  have hcop_fh : IsCoprime f h := by
    rw [hh_eq]; exact ⟨X, 1, poly_f2_eq_of_sub_eq_two_mul (X ^ 2 + X) (by ring)⟩
  have hmax : ∀ g' : F2[X], g' ∣ f * g → g' ∣ (X ^ 9 - 1 : F2[X]) → g' ∣ g :=
    (isCoprime_divByMonic_iff_maximal_dvd hg_monic hg_dvd).mp hcop_fh
  have hcop_Xh : IsCoprime (X : F2[X]) h := by
    rw [hh_eq]; exact ⟨X + 1, 1, poly_f2_eq_of_sub_eq_two_mul (X ^ 2 + X) (by ring)⟩
  have hcop_qh : ∀ i, IsCoprime (qVec i) h := fun i ↦ by
    fin_cases i
    · simpa [qVec] using hcop_Xh
    · dsimp [qVec]
      have hq1 : (X + X ^ 2 : F2[X]) = X * f := by ring
      rw [hq1]; exact hcop_Xh.mul_left hcop_fh
  have hd_eq : g /ₘ f = X ^ 6 + X ^ 3 + 1 := divByMonic_eq_of_mul_eq hf_monic rfl
  have hcop_q0d : IsCoprime (qVec 0) (g /ₘ f) := by
    dsimp [qVec]; rw [hd_eq]
    exact ⟨X ^ 5 + X ^ 2, 1, poly_f2_eq_of_sub_eq_two_mul (X ^ 6 + X ^ 3) (by ring)⟩
  have hcop_qg : ∀ d : F2[X], (∀ i, d ∣ qVec i) → d ∣ (g /ₘ f) → IsUnit d :=
    fun _ hdq hdd ↦ hcop_q0d.isUnit_of_dvd' (hdq 0) hdd
  have hspan := theorem_3_3_span 9 qVec hf_monic hg_monic hf_dvd_g hg_dvd hmax
  have hdisj :=
    theorem_3_3_disjoint 9 qVec hf_monic hg_monic hf_dvd_g hg_dvd hmax hcop_qh hcop_qg
  have hcard_pair :=
    theorem_3_3_natCard 9 qVec hf_monic hg_monic hf_dvd_g hg_dvd hmax hcop_qh hcop_qg
  have ht : t = 1 := Polynomial.natDegree_X_add_C 1
  have hr : r = 7 := by
    change ((X + 1 : F2[X]) * (X ^ 6 + X ^ 3 + 1)).natDegree = 7
    rw [Polynomial.natDegree_mul hf_monic.ne_zero hd_monic.ne_zero]
    change t + (X ^ 6 + X ^ 3 + 1 : F2[X]).natDegree = 7
    rw [ht, hd_deg]
  have hcard : Nat.card (oneGenQTCode (typeBGen 9 qVec f g)) = 1024 := by
    have hc : Nat.card (oneGenQTCode (typeBGen 9 qVec f g)) = 4 ^ (9 - r) * 2 ^ (r - t) :=
      hcard_pair.2
    rw [hc, hr, ht]; rfl
  have hfinrank :
      Module.finrank F2 (TauCeti.grayImage (oneGenQTCode (typeBGen 9 qVec f g))) = 10 :=
    TauCeti.finrank_grayImage_eq_of_natCard_eq _ (k := 10) (by rw [hcard]; rfl)
  -- Minimum Lee distance = 8
  set C := oneGenQTCode (typeBGen 9 qVec f g)
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by
    have hc1 : Nat.card C = 1 := by rw [hbot]; exact Nat.card_unique
    omega
  have hXn_monic : (X ^ 9 - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by decide)
  have hh_monic : h.Monic := monic_divByMonic_of_dvd hg_monic hXn_monic hg_dvd
  have hh_deg : h.natDegree = 2 := by
    rw [natDegree_divByMonic_of_dvd hg_monic hXn_monic hg_dvd, natDegree_X_pow_sub_one_f2]
    change 9 - r = 2; omega
  have hmin_ge : 8 ≤ minLeeDist (C : Set (Fin 18 → R)) := by
    rw [le_minLeeDist_iff_leeWeight C hC_ne]
    intro v hv hv_ne
    dsimp only [C] at hv
    rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff, mem_oneGenQTSubmodule_iff] at hv
    rcases hv with ⟨s, hs⟩
    rcases f2ToS_surjective 9 s with ⟨p, rfl⟩
    set R₀ : F2[X] := p %ₘ h
    set Q₀ : F2[X] := p /ₘ h
    have hp_eq : p = R₀ + Q₀ * h := by
      simpa [R₀, Q₀, mul_comm] using (Polynomial.modByMonic_add_div p h).symm
    have hR₀_eq : R₀ = Polynomial.C (R₀.coeff 0) + Polynomial.C (R₀.coeff 1) * X := by
      have hR₀_fin := modByMonic_eq_polyOfFinCoeffs hh_monic hh_deg p
      ext k
      rcases k with _ | _ | k
      · simp
      · simp
      · change (p %ₘ h).coeff (k + 2) = _
        rw [hR₀_fin, coeff_polyOfFinCoeffs_ge _ (by omega : 2 ≤ k + 2)]
        simp
    set a₀ : F2 := R₀.coeff 0
    set a₁ : F2 := R₀.coeff 1
    have hlee_sum : TauCeti.leeWeight v =
        TauCeti.leeWeight (qtBlockExtract 9 2 0 v) +
          TauCeti.leeWeight (qtBlockExtract 9 2 1 v) := by
      rw [leeWeight_eq_sum_qtBlockExtract (n := 9) (l := 2) v, Fin.sum_univ_two]
    have hblk : ∀ j : Fin 2, qtBlockExtract 9 2 j v = (phiEquiv 9).symm (rhoEquiv 9 2 v j) :=
      fun j ↦ by rw [rhoEquiv_apply, LinearEquiv.symm_apply_apply]
    have hcoord : ∀ j : Fin 2, rhoEquiv 9 2 v j =
        f2ToS 9 (R₀ * (qVec j * f * g)) + uS 9 * f2ToS 9 (Q₀ * (qVec j * f)) := fun j ↦ by
      rw [← hs, Pi.smul_apply, smul_eq_mul, typeBGen_apply, hp_eq, map_add, map_mul, add_mul,
        ← map_mul, mul_assoc (f2ToS 9 Q₀), ← map_mul,
        show h * (qVec j * f * g) = (g * h) * (qVec j * f) by ring,
        hh_eq, hgh, RingHom.map_mul (f2ToS 9) (X ^ 9 - 1), f2ToS_X_pow_sub_one,
        mul_left_comm (f2ToS 9 Q₀), ← map_mul]
    have eq01 : ∀ x : F2, x = 0 ∨ x = 1 := by decide
    by_cases ha : a₀ = 0 ∧ a₁ = 0
    · have hR₀_zero : R₀ = 0 := by rw [hR₀_eq, ha.1, ha.2]; simp
      set p₀ : F2[X] := (X * (X + 1) * Q₀) %ₘ (X ^ 9 - 1 : F2[X])
      set p₁ : F2[X] := ((X + 1) * p₀) %ₘ (X ^ 9 - 1 : F2[X])
      have hp₀_deg : p₀.degree < (9 : WithBot ℕ) := degree_modByMonic_X_pow_sub_one_lt _
      have hp₁_deg : p₁.degree < (9 : WithBot ℕ) := degree_modByMonic_X_pow_sub_one_lt _
      have hblk0_p₀ : rhoEquiv 9 2 v 0 = uS 9 * f2ToS 9 p₀ := by
        rw [hcoord 0, hR₀_zero, zero_mul, map_zero, zero_add]
        have hq : Q₀ * (qVec 0 * f) = X * (X + 1) * Q₀ := by dsimp [qVec, f]; ring
        rw [hq, uS_mul_f2ToS_modByMonic]
      have hblk1_p₁ : rhoEquiv 9 2 v 1 = uS 9 * f2ToS 9 p₁ := by
        rw [hcoord 1, hR₀_zero, zero_mul, map_zero, zero_add]
        have hq : Q₀ * (qVec 1 * f) = (X + 1) * (X * (X + 1) * Q₀) := by dsimp [qVec, f]; ring
        rw [hq, map_mul, mul_left_comm (uS 9), uS_mul_f2ToS_modByMonic 9 (X * (X + 1) * Q₀),
          mul_left_comm (f2ToS 9 (X + 1)), ← map_mul, uS_mul_f2ToS_modByMonic]
      have hp₀_ne : p₀ ≠ 0 := fun hp₀0 ↦ hv_ne ((rhoEquiv 9 2).injective (by
        rw [map_zero]; ext j; fin_cases j
        · change rhoEquiv 9 2 v 0 = 0
          rw [hblk0_p₀, hp₀0, map_zero, mul_zero]
        · change rhoEquiv 9 2 v 1 = 0
          rw [hblk1_p₁, show p₁ = 0 by simp [p₁, hp₀0], map_zero, mul_zero]))
      have hX1_dvd_Xn : (X + 1 : F2[X]) ∣ (X ^ 9 - 1 : F2[X]) := dvd_trans hf_dvd_g hg_dvd
      have hX1_eval : ∀ p : F2[X], (X + 1 : F2[X]) ∣ p → p.eval 1 = 0 := by
        rintro p ⟨k, rfl⟩
        simp [Polynomial.eval_mul, show (1 : F2) + 1 = 0 by decide]
      have hX1_dvd_p₀ : (X + 1 : F2[X]) ∣ p₀ := by
        have hdiv := Polynomial.modByMonic_add_div (X * (X + 1) * Q₀) (X ^ 9 - 1 : F2[X])
        have hp₀_sub : p₀ = X * (X + 1) * Q₀ -
            (X ^ 9 - 1 : F2[X]) * ((X * (X + 1) * Q₀) /ₘ (X ^ 9 - 1 : F2[X])) :=
          eq_sub_of_add_eq hdiv
        rw [hp₀_sub]
        exact dvd_sub ⟨X * Q₀, by ring⟩ (dvd_mul_of_dvd_left hX1_dvd_Xn _)
      have hp₀_eval1 : p₀.eval 1 = 0 := hX1_eval p₀ hX1_dvd_p₀
      have hp₁_ne : p₁ ≠ 0 := by
        intro hp₁0
        have hdvd_Xn : (X ^ 9 - 1 : F2[X]) ∣ (X + 1) * p₀ :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hXn_monic).mp hp₁0
        let S8 : F2[X] := X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1
        have hfac : (X + 1 : F2[X]) * S8 = X ^ 9 - 1 :=
          poly_f2_eq_of_sub_eq_two_mul S8 (by dsimp [S8]; ring)
        rw [← hfac, mul_dvd_mul_iff_left hf_monic.ne_zero] at hdvd_Xn
        rcases hdvd_Xn with ⟨k, hk⟩
        have hk_ne : k ≠ 0 := fun hk0 ↦ hp₀_ne (by rw [hk, hk0, mul_zero])
        have hS8_ne : S8 ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hfac
          exact hXn_monic.ne_zero hfac.symm
        have hS8_deg : S8.natDegree = 8 := by
          have hmul := Polynomial.natDegree_mul hf_monic.ne_zero hS8_ne
          rw [hfac, natDegree_X_pow_sub_one_f2] at hmul
          have hf1 : (X + 1 : F2[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
          omega
        have hp₀_nd : p₀.natDegree < 9 := by
          rw [Polynomial.degree_eq_natDegree hp₀_ne] at hp₀_deg; exact Nat.cast_lt.mp hp₀_deg
        have hk_nd : k.natDegree = 0 := by
          have := Polynomial.natDegree_mul hS8_ne hk_ne; rw [← hk, hS8_deg] at this; omega
        have hk_eq1 : k = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hk_nd]
          have hc_ne : k.coeff 0 ≠ 0 := fun h0 ↦ hk_ne (by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hk_nd, h0, map_zero])
          have hc1 : k.coeff 0 = 1 := by
            rcases eq01 (k.coeff 0) with h0 | h1
            · exact absurd h0 hc_ne
            · exact h1
          rw [hc1, map_one]
        rw [hk_eq1, mul_one] at hk
        have hS8_eval1 : S8.eval 1 = 1 := by
          dsimp [S8]; simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one, one_pow]; decide
        rw [hk, hS8_eval1] at hp₀_eval1
        exact absurd hp₀_eval1 (by decide)
      have hX1_dvd_p₁ : (X + 1 : F2[X]) ∣ p₁ := by
        have hdiv := Polynomial.modByMonic_add_div ((X + 1) * p₀) (X ^ 9 - 1 : F2[X])
        have hp₁_sub : p₁ = (X + 1) * p₀ -
            (X ^ 9 - 1 : F2[X]) * (((X + 1) * p₀) /ₘ (X ^ 9 - 1 : F2[X])) :=
          eq_sub_of_add_eq hdiv
        rw [hp₁_sub]
        exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hX1_dvd_Xn _)
      have h2_p₀ : 2 ≤ ∑ i : Fin 9, (p₀.coeff (i : ℕ)).val :=
        two_le_coeff_sum_of_eval_one_zero hp₀_deg hp₀_ne hp₀_eval1
      have h2_p₁ : 2 ≤ ∑ i : Fin 9, (p₁.coeff (i : ℕ)).val :=
        two_le_coeff_sum_of_eval_one_zero hp₁_deg hp₁_ne (hX1_eval p₁ hX1_dvd_p₁)
      rw [hlee_sum, hblk 0, hblk 1, hblk0_p₀, hblk1_p₁,
        leeWeight_phiEquiv_symm_uS_eq_two_mul_sum hp₀_deg,
        leeWeight_phiEquiv_symm_uS_eq_two_mul_sum hp₁_deg]
      exact add_le_add (Nat.mul_le_mul_left 2 h2_p₀) (Nat.mul_le_mul_left 2 h2_p₁)
    · let P₀ : F2[X] := X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + 1
      let P₁ : F2[X] := X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1
      let P₂ : F2[X] := X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2 + X
      have hP₀_deg : P₀.degree < (9 : WithBot ℕ) := poly_degree_lt_nine_of_le_eight fun k hk ↦ by
        simp only [P₀, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have : k ≠ 8 ∧ k ≠ 6 ∧ k ≠ 5 ∧ k ≠ 3 ∧ k ≠ 2 ∧ k ≠ 0 := by omega
        simp [this]
      have hP₁_deg : P₁.degree < (9 : WithBot ℕ) := poly_degree_lt_nine_of_le_eight fun k hk ↦ by
        simp only [P₁, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          Polynomial.coeff_one]
        have : k ≠ 7 ∧ k ≠ 6 ∧ k ≠ 4 ∧ k ≠ 3 ∧ 1 ≠ k ∧ k ≠ 0 := by omega
        simp [this]
      have hP₂_deg : P₂.degree < (9 : WithBot ℕ) := poly_degree_lt_nine_of_le_eight fun k hk ↦ by
        simp only [P₂, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        have : k ≠ 8 ∧ k ≠ 7 ∧ k ≠ 5 ∧ k ≠ 4 ∧ k ≠ 2 ∧ 1 ≠ k := by omega
        simp [this]
      have hP₀_wt : 6 ≤ ∑ i : Fin 9, (P₀.coeff (i : ℕ)).val := by
        simp only [P₀, Fin.sum_univ_succ, Fin.sum_univ_zero, Polynomial.coeff_add,
          Polynomial.coeff_X_pow, Polynomial.coeff_one]; decide
      have hP₁_wt : 6 ≤ ∑ i : Fin 9, (P₁.coeff (i : ℕ)).val := by
        simp only [P₁, Fin.sum_univ_succ, Fin.sum_univ_zero, Polynomial.coeff_add,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
      have hP₂_wt : 6 ≤ ∑ i : Fin 9, (P₂.coeff (i : ℕ)).val := by
        simp only [P₂, Fin.sum_univ_succ, Fin.sum_univ_zero, Polynomial.coeff_add,
          Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
      have hmod_step : ∀ (j : Fin 2) (P K : F2[X]),
          R₀ * (qVec j * f * g) = P + (X ^ 9 - 1) * K →
          P.degree < (9 : WithBot ℕ) →
          (∑ i : Fin 9, (P.coeff (i : ℕ)).val) ≤ TauCeti.leeWeight (qtBlockExtract 9 2 j v) := by
        intro j P K hPK hPdeg
        rw [hblk j, hcoord j]
        have hrew : f2ToS 9 (R₀ * (qVec j * f * g)) + uS 9 * f2ToS 9 (Q₀ * (qVec j * f)) =
            f2ToS 9 P + uS 9 * (f2ToS 9 K + f2ToS 9 (Q₀ * (qVec j * f))) := by
          rw [hPK, RingHom.map_add, RingHom.map_mul, f2ToS_X_pow_sub_one]; ring
        rw [hrew]
        exact leeWeight_phiEquiv_symm_ge_coeff_sum hPdeg _
      have hfg_eq : f * g = X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + 1 :=
        poly_f2_eq_of_sub_eq_two_mul (X ^ 7 + X ^ 4 + X) (by dsimp [f, g]; ring)
      rw [hlee_sum]
      rcases eq01 a₀ with ha₀ | ha₀ <;> rcases eq01 a₁ with ha₁ | ha₁
      · exact absurd ⟨ha₀, ha₁⟩ ha
      · have hR₀X : R₀ = X := by rw [hR₀_eq, ha₀, ha₁]; simp
        have h0 := hmod_step 0 P₂ X (by
          rw [hR₀X, show qVec 0 = X from rfl, mul_assoc, hfg_eq]; dsimp [P₂]; ring) hP₂_deg
        have h1 := hmod_step 1 P₁ (X ^ 2 + X + 1) (by
          rw [hR₀X, show qVec 1 = X + X ^ 2 from rfl, mul_assoc, hfg_eq]
          exact poly_f2_eq_of_sub_eq_two_mul (X ^ 8 + X ^ 5 + X ^ 2) (by dsimp [P₁]; ring)) hP₁_deg
        omega
      · have hR₀1 : R₀ = 1 := by rw [hR₀_eq, ha₀, ha₁]; simp
        have h0 := hmod_step 0 P₁ 1 (by
          rw [hR₀1, one_mul, show qVec 0 = X from rfl, mul_assoc, hfg_eq]; dsimp [P₁]; ring) hP₁_deg
        have h1 := hmod_step 1 P₀ (X + 1) (by
          rw [hR₀1, one_mul, show qVec 1 = X + X ^ 2 from rfl, mul_assoc, hfg_eq]
          exact poly_f2_eq_of_sub_eq_two_mul (X ^ 7 + X ^ 4 + X) (by dsimp [P₀]; ring)) hP₀_deg
        omega
      · have hR₀1X : R₀ = 1 + X := by rw [hR₀_eq, ha₀, ha₁]; simp
        have h0 := hmod_step 0 P₀ (X + 1) (by
          rw [hR₀1X, show qVec 0 = X from rfl, mul_assoc, hfg_eq]
          exact poly_f2_eq_of_sub_eq_two_mul (X ^ 7 + X ^ 4 + X) (by dsimp [P₀]; ring)) hP₀_deg
        have h1 := hmod_step 1 P₂ (X ^ 2) (by
          rw [hR₀1X, show qVec 1 = X + X ^ 2 from rfl, mul_assoc, hfg_eq]
          exact poly_f2_eq_of_sub_eq_two_mul
            (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2)
            (by dsimp [P₂]; ring)) hP₂_deg
        omega
  have hmin_le : minLeeDist (C : Set (Fin 18 → R)) ≤ 8 := by
    let vF : Fin 18 → R := (rhoEquiv 9 2).symm (typeBAuxGen 9 qVec f)
    have hvF_mem : vF ∈ C := by
      dsimp only [C]
      rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff, mem_oneGenQTSubmodule_iff,
        LinearEquiv.apply_symm_apply, ← typeB_f2ToS_h_smul 9 qVec f hg_monic hg_dvd]
      exact ⟨f2ToS 9 ((X ^ 9 - 1) /ₘ g), rfl⟩
    have hq0f : qVec 0 * f = X ^ 2 + X := by dsimp [qVec, f]; ring
    have hq1f : qVec 1 * f = X ^ 3 + X :=
      poly_f2_eq_of_sub_eq_two_mul (X ^ 2) (by dsimp [qVec, f]; ring)
    have hq0f_deg : (X ^ 2 + X : F2[X]).degree < (9 : WithBot ℕ) :=
      poly_degree_lt_nine_of_le_eight fun k hk ↦ by
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        have : k ≠ 2 ∧ 1 ≠ k := by omega
        simp [this]
    have hq1f_deg : (X ^ 3 + X : F2[X]).degree < (9 : WithBot ℕ) :=
      poly_degree_lt_nine_of_le_eight fun k hk ↦ by
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        have : k ≠ 3 ∧ 1 ≠ k := by omega
        simp [this]
    have hvF_wt : TauCeti.leeWeight vF = 8 := by
      rw [leeWeight_eq_sum_qtBlockExtract (n := 9) (l := 2) vF, Fin.sum_univ_two]
      have hblkF : ∀ j : Fin 2, qtBlockExtract 9 2 j vF =
          (phiEquiv 9).symm (typeBAuxGen 9 qVec f j) := fun j ↦ by
        have h := congr_fun (LinearEquiv.apply_symm_apply (rhoEquiv 9 2) (typeBAuxGen 9 qVec f)) j
        rw [rhoEquiv_apply] at h
        exact (phiEquiv 9).injective (by simpa [vF] using h)
      rw [hblkF 0, hblkF 1, typeBAuxGen_apply, typeBAuxGen_apply, hq0f, hq1f,
        leeWeight_phiEquiv_symm_uS_eq_two_mul_sum hq0f_deg,
        leeWeight_phiEquiv_symm_uS_eq_two_mul_sum hq1f_deg]
      have hw0 : (∑ i : Fin 9, ((X ^ 2 + X : F2[X]).coeff (i : ℕ)).val) = 2 := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Polynomial.coeff_add,
          Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
      have hw1 : (∑ i : Fin 9, ((X ^ 3 + X : F2[X]).coeff (i : ℕ)).val) = 2 := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Polynomial.coeff_add,
          Polynomial.coeff_X_pow, Polynomial.coeff_X]; decide
      rw [hw0, hw1]
    have hvF_ne : vF ≠ 0 := fun h0 ↦ by
      rw [h0, TauCeti.leeWeight_zero] at hvF_wt; exact absurd hvF_wt (by decide)
    rw [minLeeDist_eq_sInf_leeDist (C : Set (Fin 18 → R))]
    calc
      sInf {d : ℕ | ∃ x ∈ (C : Set (Fin 18 → R)), ∃ y ∈ (C : Set (Fin 18 → R)),
          x ≠ y ∧ TauCeti.leeDist x y = d}
          ≤ TauCeti.leeWeight vF := by
        apply Nat.sInf_le
        refine ⟨vF, hvF_mem, 0, C.zero_mem, hvF_ne, ?_⟩
        rw [TauCeti.leeDist_def, sub_zero]
      _ = 8 := hvF_wt
  have hminLee : minLeeDist (oneGenQTCode (typeBGen 9 qVec f g) : Set (Fin 18 → R)) = 8 :=
    le_antisymm hmin_le hmin_ge
  have hminHam :
      Set.hammingMinDist
        (TauCeti.grayImage (oneGenQTCode (typeBGen 9 qVec f g)) :
          Set (Fin 18 ⊕ Fin 18 → F2)) = 8 := by
    rw [hammingMinDist_grayImage_eq_minLeeDist, hminLee]
  exact ⟨hf_monic, hg_monic, hf_dvd_g, hg_dvd, hh_eq, hmax, hcop_qh, hcop_qg,
    hspan, hdisj, hcard, hfinrank, hminLee, hminHam⟩

end

end Papers.arxiv_1307_0180
