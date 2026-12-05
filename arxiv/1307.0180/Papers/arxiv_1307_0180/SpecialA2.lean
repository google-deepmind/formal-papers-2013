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

public import Papers.arxiv_1307_0180.QuasiTwisted

/-!
# Section 4: Special $A_2$ Type One-Generator $(1+u)$-QT Codes and Examples 3.4 & 4.2

This module formalizes Section 4 (Theorem 4.1 and Example 4.2) together with Example 3.4 Bullets 1
and 2 of Jian Gao and Qiong Kong, *"One generator $(1+u)$-quasi twisted codes over $F_2+uF_2$"*
(`arXiv:1307.0180v1`):

* **Theorem 4.1** (Special $A_2$ type one-generator $(1+u)$-QT codes, Section 4 lines 220–221):
  For $G = (u g f_0, u g f_1, \ldots, u g f_{l-1}) \in S_n^l$ with $g \mid (x^n - 1)$ and
  $\gcd(f_i, (x^n - 1) / g) = 1$ for $i = 0, \ldots, l - 1$, and $r = \deg((x^n - 1) / g)$
  (so $\deg g = n - r$):
  * `theorem_4_1_span`, `theorem_4_1_linearIndependent`, `theorem_4_1_natCard`:
    the minimum generating set of $C = S_n G$ is $\{G, xG, \ldots, x^{r-1}G\}$ and $|C| = 2^r$.
  * `specialA2_span_component`, `theorem_4_1_psiProj`:
    $(u g f_i) = (u g)$ in $S_n$ and $\psi_i(C) = \widetilde{C}$ for every $i = 0, \ldots, l - 1$,
    where $\widetilde{C} = (u g)$.
  * `theorem_4_1_component_eq_zero_iff`, `theorem_4_1_psiProj_ne_zero`:
    $u g f_i a(x) = 0 \iff (x^n - 1) \mid g f_i a(x) \iff h \mid f_i a(x) \iff h \mid a(x)$, so
    every nonzero codeword $c \in C$ satisfies $\psi_i(c) \ne 0$ for all $i = 0, \ldots, l - 1$.
  * `theorem_4_1_minLeeDist_bound`:
    the minimum Lee distance of $C$ satisfies $d_L(C) \ge l \, d_L(\widetilde{C})$.
* **Example 3.4 Bullets 1 & 2** (Section 3 lines 214–215):
  concrete $[12, 5, 4]$ Type $A_1$ and $[18, 2, 12]$ Type $A_2$ binary Gray images (plus a witness
  for the printed $g_1$ typo in Bullet 2).
* **Example 4.2 Bullets 1, 2, 3** (Section 4 lines 225–228):
  concrete $[12, 2, 8]$, $[16, 3, 8]$, and $[24, 3, 12]$ binary Gray images from Theorem 4.1.
-/

namespace Papers.arxiv_1307_0180

open Polynomial DualNumber TauCeti

public section

/-! ### Section 4: Special $A_2$ Type One-Generator $(1+u)$-QT Codes (Theorem 4.1) -/

/-- The Special Type $A_2$ generator vector
$G = (u g f_0(\bar{x}), \ldots, u g f_{l-1}(\bar{x})) \in S_n^l$ from Theorem 4.1. -/
noncomputable def specialA2Gen (n : ℕ) {l : ℕ} (g : F2[X]) (fVec : Fin l → F2[X]) :
    Fin l → S n :=
  typeA2Gen n (fun i ↦ g * fVec i)

@[simp]
theorem specialA2Gen_apply (n : ℕ) {l : ℕ} (g : F2[X]) (fVec : Fin l → F2[X]) (i : Fin l) :
    specialA2Gen n g fVec i = uS n * f2ToS n (g * fVec i) :=
  typeA2Gen_apply n (fun j ↦ g * fVec j) i

/-- The component ideal $\widetilde{C} = (u g(\bar{x})) \le S_n$ from Theorem 4.1. -/
noncomputable def specialA2ComponentIdeal (n : ℕ) (g : F2[X]) : Ideal (S n) :=
  Ideal.span {uS n * f2ToS n g}

theorem mem_specialA2ComponentIdeal_iff (n : ℕ) (g : F2[X]) (s : S n) :
    s ∈ specialA2ComponentIdeal n g ↔ ∃ a : S n, a * (uS n * f2ToS n g) = s := by
  rw [specialA2ComponentIdeal, Ideal.mem_span_singleton']

/-- The $(1+u)$-constacyclic linear code $\widetilde{C} = \varphi^{-1}((u g)) \le R^n$ from
Theorem 4.1. -/
noncomputable def specialA2ComponentCode (n : ℕ) [NeZero n] (g : F2[X]) :
    LinearCode R (Fin n) :=
  ((specialA2ComponentIdeal n g).restrictScalars R).map (phiEquiv n).symm.toLinearMap

theorem mem_specialA2ComponentCode_iff (n : ℕ) [NeZero n] (g : F2[X]) (c : Fin n → R) :
    c ∈ specialA2ComponentCode n g ↔ phiEquiv n c ∈ specialA2ComponentIdeal n g := by
  rw [specialA2ComponentCode, Submodule.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    change s ∈ specialA2ComponentIdeal n g at hs
    simpa using hs
  · intro hc
    exact ⟨phiEquiv n c, hc, (phiEquiv n).symm_apply_apply c⟩

/-- The component code $\widetilde{C} = \varphi^{-1}((u g)) \le R^n$ is a $(1+u)$-constacyclic
code of length $n$ over $R$. -/
theorem isOneAddUConstacyclicCode_specialA2ComponentCode (n : ℕ) [NeZero n] (g : F2[X]) :
    IsOneAddUConstacyclicCode (specialA2ComponentCode n g) := by
  intro c hc
  rw [mem_specialA2ComponentCode_iff] at hc ⊢
  rw [phiEquiv_shiftT]
  exact (specialA2ComponentIdeal n g).mul_mem_left (xS n) hc

private lemma mul_divByMonic_eq_self_local {p g : F2[X]} (hg : g.Monic) (hdvd : g ∣ p) :
    g * (p /ₘ g) = p := by
  have h1 := Polynomial.modByMonic_add_div p g
  have h0 : p %ₘ g = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr hdvd
  rw [h0, zero_add] at h1
  exact h1

/-- Under the hypotheses of Theorem 4.1 ($g \mid (x^n - 1)$ and $\gcd(f_i, (x^n - 1)/g) = 1$),
$g$ is the greatest common divisor of $g f_0, \ldots, g f_{l-1}, x^n - 1$. -/
theorem specialA2_gcd_cond {n l : ℕ} [NeZero l] {g : F2[X]} (fVec : Fin l → F2[X])
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : ∀ i, IsCoprime (fVec i) ((X ^ n - 1 : F2[X]) /ₘ g)) :
    ∀ d : F2[X], (∀ i, d ∣ g * fVec i) → d ∣ (X ^ n - 1 : F2[X]) → d ∣ g := by
  intro d hvec hdm
  have i₀ : Fin l := ⟨0, NeZero.pos l⟩
  have hgh : g * ((X ^ n - 1 : F2[X]) /ₘ g) = X ^ n - 1 :=
    mul_divByMonic_eq_self_local hg_monic hg_dvd
  rcases hcop i₀ with ⟨U, V, hUV⟩
  rcases hvec i₀ with ⟨k₁, hk₁⟩
  rcases hdm with ⟨k₂, hk₂⟩
  rw [← hgh] at hk₂
  refine ⟨U * k₁ + V * k₂, ?_⟩
  calc
    g = g * (U * fVec i₀ + V * ((X ^ n - 1 : F2[X]) /ₘ g)) := by rw [hUV, mul_one]
    _ = U * (g * fVec i₀) + V * (g * ((X ^ n - 1 : F2[X]) /ₘ g)) := by ring
    _ = U * (d * k₁) + V * (d * k₂) := by rw [hk₁, hk₂]
    _ = d * (U * k₁ + V * k₂) := by ring

/-- **Theorem 4.1 (Spanning Part)** (Section 4, lines 220–221):
For a Special Type $A_2$ one-generator $(1+u)$-QT code $C = S_n G \le S_n^l$ with
$G = (u g f_0, \ldots, u g f_{l-1})$ and $g \mid (x^n - 1)$, $S = \{G, xG, \ldots, x^{r-1}G\}$
spans $C$ over $R$, where $r = \deg((x^n - 1) /ₘ g)$. -/
theorem theorem_4_1_span {n l : ℕ} [NeZero n] {g : F2[X]} (fVec : Fin l → F2[X])
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X])) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    let r : ℕ := h.natDegree
    let G : Fin l → S n := specialA2Gen n g fVec
    let S_set : Set (Fin l → S n) := (fun k : Fin r ↦ (xS n ^ (k : ℕ)) • G) '' Set.univ
    (oneGenQTSubmodule G).restrictScalars R = Submodule.span R S_set :=
  theorem_3_2_span (fun i ↦ g * fVec i) hg_monic hg_dvd (fun i ↦ dvd_mul_right g (fVec i))

/-- **Theorem 4.1 (Unique $\mathbb{F}_2$-Linear Representation / Minimality)** (Section 4,
lines 220–221): Under the hypotheses of Theorem 4.1, every codeword of $C = S_n G$ has a unique
representation $\sum_{k=0}^{r-1} \alpha_k (x^k G)$ with $\alpha_k \in \mathbb{F}_2$. -/
theorem theorem_4_1_linearIndependent {n l : ℕ} [NeZero n] [NeZero l] {g : F2[X]}
    (fVec : Fin l → F2[X]) (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : ∀ i, IsCoprime (fVec i) ((X ^ n - 1 : F2[X]) /ₘ g)) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    let r : ℕ := h.natDegree
    let G : Fin l → S n := specialA2Gen n g fVec
    Function.Bijective (fun α : Fin r → F2 ↦
      (⟨∑ k : Fin r, (algebraMap F2 R (α k)) • ((xS n ^ (k : ℕ)) • G), by
        change _ ∈ (oneGenQTSubmodule G).restrictScalars R
        rw [theorem_4_1_span fVec hg_monic hg_dvd]
        refine Submodule.sum_mem _ fun k _ ↦ ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Set.mem_univ k, rfl⟩)⟩ :
          oneGenQTSubmodule G)) :=
  theorem_3_2_linearIndependent (fun i ↦ g * fVec i) hg_monic hg_dvd
    (fun i ↦ dvd_mul_right g (fVec i)) (specialA2_gcd_cond fVec hg_monic hg_dvd hcop)

/-- **Theorem 4.1 (Cardinality)** (Section 4, lines 220–221):
Under the hypotheses of Theorem 4.1, the Special Type $A_2$ one-generator $(1+u)$-QT submodule and
code have exact cardinality $2^r$, where $r = \deg((x^n - 1) /ₘ g) = n - \deg g$. -/
theorem theorem_4_1_natCard {n l : ℕ} [NeZero n] [NeZero l] {g : F2[X]}
    (fVec : Fin l → F2[X]) (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : ∀ i, IsCoprime (fVec i) ((X ^ n - 1 : F2[X]) /ₘ g)) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    let r : ℕ := h.natDegree
    let G : Fin l → S n := specialA2Gen n g fVec
    Nat.card (oneGenQTSubmodule G) = 2 ^ r ∧
      Nat.card (oneGenQTCode G) = 2 ^ r :=
  theorem_3_2_natCard (fun i ↦ g * fVec i) hg_monic hg_dvd
    (fun i ↦ dvd_mul_right g (fVec i)) (specialA2_gcd_cond fVec hg_monic hg_dvd hcop)

/-- In Theorem 4.1, $\gcd(f_i, (x^n - 1)/g) = 1$ implies $(u g f_i) = (u g)$ as ideals of
$S_n$. -/
theorem specialA2_span_component {n : ℕ} {g f : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : IsCoprime f ((X ^ n - 1 : F2[X]) /ₘ g)) :
    Ideal.span {uS n * f2ToS n (g * f)} = specialA2ComponentIdeal n g := by
  rw [specialA2ComponentIdeal]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    refine ⟨f2ToS n f, ?_⟩
    rw [map_mul, mul_assoc]
  · rw [Ideal.span_singleton_le_span_singleton]
    have hgh : g * ((X ^ n - 1 : F2[X]) /ₘ g) = X ^ n - 1 :=
      mul_divByMonic_eq_self_local hg_monic hg_dvd
    rcases hcop with ⟨U, V, hUV⟩
    refine ⟨f2ToS n U, ?_⟩
    have h1 : f2ToS n (U * f + V * ((X ^ n - 1 : F2[X]) /ₘ g)) = 1 := by
      rw [hUV, map_one]
    calc
      uS n * f2ToS n g = (uS n * f2ToS n g) * 1 := (mul_one _).symm
      _ = (uS n * f2ToS n g) * f2ToS n (U * f + V * ((X ^ n - 1 : F2[X]) /ₘ g)) := by
            rw [← h1]
      _ = (uS n * f2ToS n (g * f)) * f2ToS n U +
            uS n * (f2ToS n (g * ((X ^ n - 1 : F2[X]) /ₘ g)) * f2ToS n V) := by
            simp only [map_add, map_mul]
            ring
      _ = (uS n * f2ToS n (g * f)) * f2ToS n U := by
            rw [hgh, f2ToS_X_pow_sub_one, ← mul_assoc, uS_mul_self, zero_mul, add_zero]

/-- **Theorem 4.1 (Projection Identity $\psi_i(C) = \widetilde{C}$)** (Section 4, line 221):
Under the hypotheses of Theorem 4.1, for every coordinate $i \in \{0, \ldots, l - 1\}$,
$\psi_i(C) = (u g) = \widetilde{C}$ in $S_n$. -/
theorem theorem_4_1_psiProj {n l : ℕ} {g : F2[X]} (fVec : Fin l → F2[X])
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : ∀ i, IsCoprime (fVec i) ((X ^ n - 1 : F2[X]) /ₘ g)) (i : Fin l) :
    (oneGenQTSubmodule (specialA2Gen n g fVec)).map (psiProj n l i) =
      specialA2ComponentIdeal n g := by
  rw [map_psiProj_oneGenQTSubmodule, specialA2Gen_apply]
  exact specialA2_span_component hg_monic hg_dvd (hcop i)

/-- **Theorem 4.1 (Divisibility Chain in the Proof of Theorem 4.1)** (Section 4, line 221):
For $g \mid (x^n - 1)$, $h = (x^n - 1) /ₘ g$, and $\gcd(f_i, h) = 1$, any polynomial
$a \in \mathbb{F}_2[x]$ satisfies the equivalence chain:
$u g f_i a = 0$ in $S_n \iff (x^n - 1) \mid g f_i a \iff g h \mid g f_i a \iff h \mid f_i a
\iff h \mid a$. -/
theorem theorem_4_1_component_eq_zero_iff {n : ℕ} [NeZero n] {g f a : F2[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : IsCoprime f ((X ^ n - 1 : F2[X]) /ₘ g)) :
    let h : F2[X] := (X ^ n - 1 : F2[X]) /ₘ g
    (uS n * f2ToS n (g * f) * f2ToS n a = 0 ↔ (X ^ n - 1 : F2[X]) ∣ g * f * a) ∧
      ((X ^ n - 1 : F2[X]) ∣ g * f * a ↔ g * h ∣ g * (f * a)) ∧
      (g * h ∣ g * (f * a) ↔ h ∣ f * a) ∧
      (h ∣ f * a ↔ h ∣ a) := by
  intro h
  have hgh : g * h = X ^ n - 1 := mul_divByMonic_eq_self_local hg_monic hg_dvd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← map_mul, uS_mul_f2ToS_eq_zero_iff]
  · rw [hgh, mul_assoc]
  · exact mul_dvd_mul_iff_left hg_monic.ne_zero
  · constructor
    · intro hdvd
      exact hcop.symm.dvd_of_dvd_mul_left hdvd
    · intro hdvd
      exact dvd_mul_of_dvd_right hdvd f

/-- **Theorem 4.1 (Nonvanishing of Coordinate Projections)** (Section 4, line 221):
For any codeword $c \in C = S_n G$ of a Special Type $A_2$ one-generator $(1+u)$-QT code and any
index $i \in \{0, \ldots, l - 1\}$, $\psi_i(c) = 0$ if and only if $c = 0$. Consequently, for any
nonzero codeword $c \in C$, $\psi_i(c) \ne 0$ for every $i = 0, \ldots, l - 1$. -/
theorem theorem_4_1_psiProj_ne_zero {n l : ℕ} [NeZero n] {g : F2[X]} (fVec : Fin l → F2[X])
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : ∀ i, IsCoprime (fVec i) ((X ^ n - 1 : F2[X]) /ₘ g))
    {c : Fin l → S n} (hc : c ∈ oneGenQTSubmodule (specialA2Gen n g fVec))
    (hc_ne : c ≠ 0) (i : Fin l) :
    psiProj n l i c ≠ 0 := by
  intro hi0
  apply hc_ne
  rw [mem_oneGenQTSubmodule_iff] at hc
  rcases hc with ⟨s, rfl⟩
  rcases f2ToS_surjective n s with ⟨a, rfl⟩
  rw [psiProj_apply, Pi.smul_apply, smul_eq_mul, specialA2Gen_apply, mul_comm] at hi0
  have hchain := theorem_4_1_component_eq_zero_iff (a := a) hg_monic hg_dvd (hcop i)
  have h_dvd_a : ((X ^ n - 1 : F2[X]) /ₘ g) ∣ a :=
    hchain.2.2.2.mp (hchain.2.2.1.mp (hchain.2.1.mp (hchain.1.mp hi0)))
  funext j
  rw [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, specialA2Gen_apply, mul_comm]
  have hchain_j := theorem_4_1_component_eq_zero_iff (a := a) hg_monic hg_dvd (hcop j)
  exact hchain_j.1.mpr (hchain_j.2.1.mpr (hchain_j.2.2.1.mpr (hchain_j.2.2.2.mpr h_dvd_a)))

/-- For any nonzero codeword $v \in \mathrm{oneGenQTCode}(\mathrm{specialA2Gen}\,n\,g\,fVec)$,
each of its $l$ column blocks belongs to $\widetilde{C} = \mathrm{specialA2ComponentCode}\,n\,g$
and is nonzero. -/
theorem qtBlockExtract_mem_and_ne_zero_of_mem_specialA2 {n l : ℕ} [NeZero n] [NeZero l]
    {g : F2[X]} (fVec : Fin l → F2[X])
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : ∀ i, IsCoprime (fVec i) ((X ^ n - 1 : F2[X]) /ₘ g))
    {v : Fin (n * l) → R} (hv : v ∈ oneGenQTCode (specialA2Gen n g fVec))
    (hv_ne : v ≠ 0) (i : Fin l) :
    qtBlockExtract n l i v ∈ specialA2ComponentCode n g ∧ qtBlockExtract n l i v ≠ 0 := by
  rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff] at hv
  have hrho_ne : rhoEquiv n l v ≠ 0 := by
    intro h0
    exact hv_ne ((map_eq_zero_iff (rhoEquiv n l) (rhoEquiv n l).injective).mp h0)
  constructor
  · rw [mem_specialA2ComponentCode_iff, ← rhoEquiv_apply,
      ← theorem_4_1_psiProj fVec hg_monic hg_dvd hcop i]
    exact ⟨rhoEquiv n l v, hv, psiProj_apply n l i (rhoEquiv n l v)⟩
  · intro hblock0
    have hpsi0 : psiProj n l i (rhoEquiv n l v) = 0 := by
      rw [psiProj_apply, rhoEquiv_apply, hblock0, map_zero]
    exact theorem_4_1_psiProj_ne_zero fVec hg_monic hg_dvd hcop hv hrho_ne i hpsi0

/-- Every nonzero codeword $v \in \mathrm{oneGenQTCode}(\mathrm{specialA2Gen}\,n\,g\,fVec)$ has
Lee weight at least $l \cdot d_L(\widetilde{C})$. -/
theorem mul_minLeeDist_le_leeWeight_of_mem_specialA2 {n l : ℕ} [NeZero n] [NeZero l]
    {g : F2[X]} (fVec : Fin l → F2[X])
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : ∀ i, IsCoprime (fVec i) ((X ^ n - 1 : F2[X]) /ₘ g))
    {v : Fin (n * l) → R} (hv : v ∈ oneGenQTCode (specialA2Gen n g fVec))
    (hv_ne : v ≠ 0) :
    l * minLeeDist (specialA2ComponentCode n g : Set (Fin n → R)) ≤ TauCeti.leeWeight v := by
  have hblock := fun i ↦
    qtBlockExtract_mem_and_ne_zero_of_mem_specialA2 fVec hg_monic hg_dvd hcop hv hv_ne i
  have hcomp_ne_bot : specialA2ComponentCode n g ≠ ⊥ := by
    intro hbot
    have i₀ : Fin l := ⟨0, NeZero.pos l⟩
    have hmem0 := (hblock i₀).1
    rw [hbot, Submodule.mem_bot] at hmem0
    exact (hblock i₀).2 hmem0
  have hle_each : ∀ i : Fin l,
      minLeeDist (specialA2ComponentCode n g : Set (Fin n → R)) ≤
        TauCeti.leeWeight (qtBlockExtract n l i v) := by
    intro i
    exact (le_minLeeDist_iff_leeWeight (specialA2ComponentCode n g) hcomp_ne_bot).mp le_rfl
      (qtBlockExtract n l i v) (hblock i).1 (hblock i).2
  rw [leeWeight_eq_sum_qtBlockExtract]
  calc
    l * minLeeDist (specialA2ComponentCode n g : Set (Fin n → R))
        = ∑ _i : Fin l, minLeeDist (specialA2ComponentCode n g : Set (Fin n → R)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i : Fin l, TauCeti.leeWeight (qtBlockExtract n l i v) :=
          Finset.sum_le_sum (fun i _ ↦ hle_each i)

/-- **Theorem 4.1 (Minimum Lee Distance Bound $d_L(C) \ge l \, d_L(\widetilde{C})$)** (Section 4,
lines 220–221): For any Special Type $A_2$ one-generator $(1+u)$-QT code
$C = \mathrm{oneGenQTCode}(\mathrm{specialA2Gen}\,n\,g\,fVec)$ with $g \mid (x^n - 1)$ and
$\gcd(f_i, (x^n - 1) / g) = 1$, the minimum Lee distance satisfies
$d_L(C) \ge l \, d_L(\widetilde{C})$, where $\widetilde{C} = (u g)$. -/
theorem theorem_4_1_minLeeDist_bound {n l : ℕ} [NeZero n] [NeZero l]
    {g : F2[X]} (fVec : Fin l → F2[X])
    (hg_monic : g.Monic) (hg_dvd : g ∣ (X ^ n - 1 : F2[X]))
    (hcop : ∀ i, IsCoprime (fVec i) ((X ^ n - 1 : F2[X]) /ₘ g)) :
    l * minLeeDist (specialA2ComponentCode n g : Set (Fin n → R)) ≤
      minLeeDist (oneGenQTCode (specialA2Gen n g fVec) : Set (Fin (n * l) → R)) := by
  by_cases hC : oneGenQTCode (specialA2Gen n g fVec) = ⊥
  · have hcomp_bot : specialA2ComponentCode n g = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      rw [Submodule.mem_bot]
      rw [mem_specialA2ComponentCode_iff] at hc
      have i₀ : Fin l := ⟨0, NeZero.pos l⟩
      rw [← theorem_4_1_psiProj fVec hg_monic hg_dvd hcop i₀] at hc
      rcases hc with ⟨f, hf, hfc⟩
      have hv_mem : (rhoEquiv n l).symm f ∈ oneGenQTCode (specialA2Gen n g fVec) := by
        rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff, LinearEquiv.apply_symm_apply]
        exact hf
      rw [hC, Submodule.mem_bot] at hv_mem
      have hf0 : f = 0 := by
        rw [← (rhoEquiv n l).apply_symm_apply f, hv_mem, map_zero]
      rw [hf0, map_zero] at hfc
      exact (map_eq_zero_iff (phiEquiv n) (phiEquiv n).injective).mp hfc.symm
    have hempty :
        {d | ∃ x ∈ (specialA2ComponentCode n g : Set (Fin n → R)),
          ∃ y ∈ (specialA2ComponentCode n g : Set (Fin n → R)),
            x ≠ y ∧ TauCeti.leeDist x y = d} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx y hy hne _
      rw [hcomp_bot] at hx hy
      change x = 0 at hx
      change y = 0 at hy
      exact hne (hx.trans hy.symm)
    rw [minLeeDist_eq_sInf_leeDist (specialA2ComponentCode n g : Set (Fin n → R)),
      hempty, Nat.sInf_empty, mul_zero]
    exact Nat.zero_le _
  · rw [le_minLeeDist_iff_leeWeight (oneGenQTCode (specialA2Gen n g fVec)) hC]
    intro v hv hv_ne
    exact mul_minLeeDist_le_leeWeight_of_mem_specialA2 fVec hg_monic hg_dvd hcop hv hv_ne

/-! ### Explicit Lee Weight Evaluation and Minimum Lee Distance of $\widetilde{C} = (u(x+1))$ -/

private lemma two_eq_zero_poly_F2_local : (2 : F2[X]) = 0 := by
  have h : (1 : F2[X]) + 1 = 2 := one_add_one_eq_two
  rw [← h, add_self_poly_F2]

private lemma poly_f2_eq_of_sub_eq_two_mul_local {a b : F2[X]} (p : F2[X])
    (h : a = b + 2 * p) : a = b := by
  rw [h, two_eq_zero_poly_F2_local, zero_mul, add_zero]

private lemma divByMonic_eq_of_mul_eq_local {f q p : F2[X]} (hf : f.Monic) (h : f * q = p) :
    p /ₘ f = q := by
  have h1 : f * (p /ₘ f) = f * q := by
    rw [mul_divByMonic_eq_self_local hf ⟨q, h.symm⟩, h]
  exact mul_left_cancel₀ hf.ne_zero h1

/-- Explicit decomposition of an element of $R = \mathbb{F}_2 + u\mathbb{F}_2$ from its two
$\mathbb{F}_2$ coordinates. -/
def mkRElem (a b : F2) : R :=
  algebraMap F2 R a + uElem * algebraMap F2 R b

/-- For $p_0, p_1 \in \mathbb{F}_2[x]$ of degree $< n$, the $i$-th coordinate of
$\varphi_n^{-1}(p_0(\bar{x}) + u p_1(\bar{x})) \in R^n$ is
`mkRElem (p₀.coeff i) (p₁.coeff i)`. -/
theorem phiEquiv_symm_f2ToS_add_uS_apply {n : ℕ} [NeZero n] {p₀ p₁ : F2[X]}
    (hp₀ : p₀.degree < (n : WithBot ℕ)) (hp₁ : p₁.degree < (n : WithBot ℕ)) (i : Fin n) :
    (phiEquiv n).symm (f2ToS n p₀ + uS n * f2ToS n p₁) i =
      mkRElem (p₀.coeff (i : ℕ)) (p₁.coeff (i : ℕ)) := by
  set p : R[X] := liftF2Poly p₀ + C uElem * liftF2Poly p₁
  have hp_deg : p.degree < (n : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    apply max_lt
    · rwa [degree_liftF2Poly]
    · calc
        (C uElem * liftF2Poly p₁).degree ≤
            (C uElem).degree + (liftF2Poly p₁).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + p₁.degree := by
          rw [degree_liftF2Poly]
          exact add_le_add_left Polynomial.degree_C_le _
        _ = p₁.degree := zero_add _
        _ < (n : WithBot ℕ) := hp₁
  have hmk : f2ToS n p₀ + uS n * f2ToS n p₁ = mkS n p := by
    rw [f2ToS_apply, f2ToS_apply, uS_def, ← map_mul, ← map_add]
  have hmod : p %ₘ modulusPoly n = p := by
    apply (Polynomial.modByMonic_eq_self_iff (monic_modulusPoly n)).mpr
    rw [degree_modulusPoly n]
    exact hp_deg
  rw [hmk, phiEquiv_symm_mkS, hmod, TauCeti.polyToCodeword_apply]
  simp [p, mkRElem]

/-- For $p_0, p_1 \in \mathbb{F}_2[x]$ of degree $< n$, the Lee weight of
$\varphi_n^{-1}(p_0(\bar{x}) + u p_1(\bar{x})) \in R^n$ is the sum of the Lee weights of
`mkRElem (p₀.coeff i) (p₁.coeff i)` over $i \in \mathrm{Fin}\,n$. -/
theorem leeWeight_phiEquiv_symm_f2ToS_add_uS {n : ℕ} [NeZero n] {p₀ p₁ : F2[X]}
    (hp₀ : p₀.degree < (n : WithBot ℕ)) (hp₁ : p₁.degree < (n : WithBot ℕ)) :
    TauCeti.leeWeight ((phiEquiv n).symm (f2ToS n p₀ + uS n * f2ToS n p₁)) =
      ∑ i : Fin n, TauCeti.leeWeightElem (mkRElem (p₀.coeff (i : ℕ)) (p₁.coeff (i : ℕ))) := by
  rw [TauCeti.leeWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phiEquiv_symm_f2ToS_add_uS_apply hp₀ hp₁ i]

/-- For $p \in \mathbb{F}_2[x]$ of degree $< n$, the Lee weight of
$\varphi_n^{-1}(u p(\bar{x})) \in R^n$ is the sum of the Lee weights of
`mkRElem 0 (p.coeff i)` over $i \in \mathrm{Fin}\,n$. -/
theorem leeWeight_phiEquiv_symm_uS_mul_f2ToS {n : ℕ} [NeZero n] {p : F2[X]}
    (hp : p.degree < (n : WithBot ℕ)) :
    TauCeti.leeWeight ((phiEquiv n).symm (uS n * f2ToS n p)) =
      ∑ i : Fin n, TauCeti.leeWeightElem (mkRElem 0 (p.coeff (i : ℕ))) := by
  have h0 : (0 : F2[X]).degree < (n : WithBot ℕ) := by
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe n
  have hrew : uS n * f2ToS n p = f2ToS n 0 + uS n * f2ToS n p := by simp
  rw [hrew, leeWeight_phiEquiv_symm_f2ToS_add_uS h0 hp]
  simp

private lemma degree_C_add_C_mul_X_lt_two (a₀ a₁ : F2) :
    (C a₀ + C a₁ * X : F2[X]).degree < (2 : WithBot ℕ) := by
  apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  · calc
      (C a₁ * X : F2[X]).degree ≤ (C a₁).degree + (X : F2[X]).degree :=
        Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
      _ < 2 := by decide

private lemma degree_X_add_one_mul_linear_lt_three (a₀ a₁ : F2) :
    ((X + 1 : F2[X]) * (C a₀ + C a₁ * X)).degree < (3 : WithBot ℕ) := by
  calc
    ((X + 1 : F2[X]) * (C a₀ + C a₁ * X)).degree ≤
        (X + 1 : F2[X]).degree + (C a₀ + C a₁ * X).degree := Polynomial.degree_mul_le _ _
    _ ≤ 1 + (C a₀ + C a₁ * X).degree := by
      have h1 : (X + 1 : F2[X]).degree = 1 := by
        simpa using Polynomial.degree_X_add_C (1 : F2)
      rw [h1]
    _ < 1 + 2 := WithBot.add_lt_add_left (by decide) (degree_C_add_C_mul_X_lt_two a₀ a₁)
    _ = 3 := rfl

private lemma eq_C_add_C_mul_X_of_degree_lt_two {r : F2[X]}
    (hr : r.degree < (2 : WithBot ℕ)) :
    r = C (r.coeff 0) + C (r.coeff 1) * X := by
  ext k
  rcases k with _ | _ | k
  · simp
  · simp
  · have hge : (2 : WithBot ℕ) ≤ ((k + 2 : ℕ) : WithBot ℕ) := by
      change ((2 : ℕ) : WithBot ℕ) ≤ ((k + 2 : ℕ) : WithBot ℕ)
      exact Nat.cast_le.mpr (Nat.le_add_left 2 k)
    have h0 : r.coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr hge)
    rw [h0]
    simp

@[simp]
private lemma mkRElem_zero_zero : mkRElem 0 0 = 0 := by
  simp [mkRElem]

@[simp]
private lemma mkRElem_zero_one : mkRElem 0 1 = DualNumber.eps := by
  simp [mkRElem, uElem_def]

private lemma leeWeightElem_mkRElem_zero (b : F2) :
    TauCeti.leeWeightElem (mkRElem 0 b) = 2 * b.val := by
  fin_cases b
  · change TauCeti.leeWeightElem (mkRElem 0 0) = 2 * (0 : F2).val
    rw [mkRElem_zero_zero, TauCeti.leeWeightElem_zero]
    rfl
  · change TauCeti.leeWeightElem (mkRElem 0 1) = 2 * (1 : F2).val
    rw [mkRElem_zero_one, TauCeti.leeWeightElem_eps]
    rfl

private lemma sum_fin3_leeWeightElem_quad (c₀ c₁ c₂ : F2) :
    (∑ i : Fin 3, TauCeti.leeWeightElem
      (mkRElem 0 ((C c₀ + C c₁ * X + C c₂ * X ^ 2 : F2[X]).coeff (i : ℕ)))) =
      2 * c₀.val + 2 * c₁.val + 2 * c₂.val := by
  rw [Fin.sum_univ_three]
  have h0 : (C c₀ + C c₁ * X + C c₂ * X ^ 2 : F2[X]).coeff 0 = c₀ := by simp
  have h1 : (C c₀ + C c₁ * X + C c₂ * X ^ 2 : F2[X]).coeff 1 = c₁ := by simp
  have h2 : (C c₀ + C c₁ * X + C c₂ * X ^ 2 : F2[X]).coeff 2 = c₂ := by simp
  change TauCeti.leeWeightElem
      (mkRElem 0 ((C c₀ + C c₁ * X + C c₂ * X ^ 2 : F2[X]).coeff 0)) +
    TauCeti.leeWeightElem
      (mkRElem 0 ((C c₀ + C c₁ * X + C c₂ * X ^ 2 : F2[X]).coeff 1)) +
    TauCeti.leeWeightElem
      (mkRElem 0 ((C c₀ + C c₁ * X + C c₂ * X ^ 2 : F2[X]).coeff 2)) = _
  rw [h0, h1, h2, leeWeightElem_mkRElem_zero, leeWeightElem_mkRElem_zero,
    leeWeightElem_mkRElem_zero]

private lemma leeWeight_X_add_one_mul_linear_eq_four (a₀ a₁ : F2)
    (hne : ¬ (a₀ = 0 ∧ a₁ = 0)) :
    TauCeti.leeWeight
      ((phiEquiv 3).symm (uS 3 * f2ToS 3 ((X + 1) * (C a₀ + C a₁ * X)))) = 4 := by
  rw [leeWeight_phiEquiv_symm_uS_mul_f2ToS (degree_X_add_one_mul_linear_lt_three a₀ a₁)]
  have hpoly : (X + 1 : F2[X]) * (C a₀ + C a₁ * X) =
      C a₀ + C (a₀ + a₁) * X + C a₁ * X ^ 2 := by
    simp only [map_add]
    ring
  rw [hpoly, sum_fin3_leeWeightElem_quad]
  clear hpoly
  revert a₀ a₁ hne
  decide

private lemma degree_X_sq_add_X_add_one :
    (X ^ 2 + X + 1 : F2[X]).degree = 2 := by
  have h1 : (X ^ 2 + X : F2[X]).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · exact h1
  · rw [h1]
    exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)

private lemma natDegree_X_sq_add_X_add_one :
    (X ^ 2 + X + 1 : F2[X]).natDegree = 2 :=
  Polynomial.natDegree_eq_of_degree_eq_some degree_X_sq_add_X_add_one

/-- Every nonzero codeword in $\widetilde{C} = \mathrm{specialA2ComponentCode}\,3\,(X + 1)$ has
exact Lee weight $4$. -/
theorem leeWeight_eq_four_of_mem_specialA2ComponentCode_three
    {c : Fin 3 → R} (hc : c ∈ specialA2ComponentCode 3 (X + 1)) (hc_ne : c ≠ 0) :
    TauCeti.leeWeight c = 4 := by
  rw [mem_specialA2ComponentCode_iff, mem_specialA2ComponentIdeal_iff] at hc
  rcases hc with ⟨s, hs⟩
  rcases f2ToS_surjective 3 s with ⟨a, rfl⟩
  let h : F2[X] := X ^ 2 + X + 1
  have hh_deg : h.degree = 2 := degree_X_sq_add_X_add_one
  have hh_monic : h.Monic := by
    have hnd : h.natDegree = 2 := natDegree_X_sq_add_X_add_one
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hnd]
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rw [← Polynomial.C_1, Polynomial.coeff_C]
    decide
  have hgh : (X + 1 : F2[X]) * h = X ^ 3 - 1 :=
    poly_f2_eq_of_sub_eq_two_mul_local (X ^ 2 + X + 1) (by ring)
  set r : F2[X] := a %ₘ h
  have hr_deg : r.degree < (2 : WithBot ℕ) := by
    rw [← hh_deg]
    exact Polynomial.degree_modByMonic_lt a hh_monic
  have hdiv : r + h * (a /ₘ h) = a := Polynomial.modByMonic_add_div a h
  have hphi_eq : phiEquiv 3 c = uS 3 * f2ToS 3 ((X + 1) * r) := by
    rw [← hs, ← hdiv]
    have hkill : uS 3 * f2ToS 3 ((X + 1) * h * (a /ₘ h)) = 0 := by
      rw [hgh, map_mul, f2ToS_X_pow_sub_one, ← mul_assoc, uS_mul_self, zero_mul]
    calc
      f2ToS 3 (r + h * (a /ₘ h)) * (uS 3 * f2ToS 3 (X + 1))
          = uS 3 * f2ToS 3 ((X + 1) * r) +
              uS 3 * f2ToS 3 ((X + 1) * h * (a /ₘ h)) := by
            simp only [map_add, map_mul]
            ring
      _ = uS 3 * f2ToS 3 ((X + 1) * r) := by rw [hkill, add_zero]
  have hc_eq : c = (phiEquiv 3).symm (uS 3 * f2ToS 3 ((X + 1) * r)) := by
    rw [← hphi_eq, LinearEquiv.symm_apply_apply]
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := eq_C_add_C_mul_X_of_degree_lt_two hr_deg
  have hne0 : ¬ (r.coeff 0 = 0 ∧ r.coeff 1 = 0) := by
    rintro ⟨ha₀, ha₁⟩
    apply hc_ne
    rw [hc_eq, hr_eq, ha₀, ha₁]
    simp
  rw [hc_eq, hr_eq]
  exact leeWeight_X_add_one_mul_linear_eq_four (r.coeff 0) (r.coeff 1) hne0

/-- The component code $\widetilde{C} = \mathrm{specialA2ComponentCode}\,3\,(X + 1)$ has minimum
Lee distance $4$. -/
theorem minLeeDist_specialA2ComponentCode_three :
    minLeeDist (specialA2ComponentCode 3 (X + 1) : Set (Fin 3 → R)) = 4 := by
  let c₀ : Fin 3 → R := (phiEquiv 3).symm (uS 3 * f2ToS 3 (X + 1))
  have hc₀_mem : c₀ ∈ specialA2ComponentCode 3 (X + 1) := by
    rw [mem_specialA2ComponentCode_iff, LinearEquiv.apply_symm_apply,
      specialA2ComponentIdeal]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hc₀_wt : TauCeti.leeWeight c₀ = 4 := by
    have hrew : (X + 1 : F2[X]) = (X + 1) * (C 1 + C 0 * X) := by simp
    change TauCeti.leeWeight ((phiEquiv 3).symm (uS 3 * f2ToS 3 (X + 1))) = 4
    rw [hrew]
    exact leeWeight_X_add_one_mul_linear_eq_four 1 0 (by decide)
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, TauCeti.leeWeight_zero] at hc₀_wt
    exact absurd hc₀_wt (by decide)
  have hne_bot : specialA2ComponentCode 3 (X + 1) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hc₀_mem
    exact hc₀_ne hc₀_mem
  apply le_antisymm
  · rw [minLeeDist_eq_sInf_leeDist]
    apply Nat.sInf_le
    refine ⟨c₀, hc₀_mem, 0, Submodule.zero_mem _, hc₀_ne, ?_⟩
    rw [TauCeti.leeDist_def, sub_zero, hc₀_wt]
  · rw [le_minLeeDist_iff_leeWeight (specialA2ComponentCode 3 (X + 1)) hne_bot]
    intro c hc hc_ne
    rw [leeWeight_eq_four_of_mem_specialA2ComponentCode_three hc hc_ne]

private lemma degree_quad_lt_three (a₀ a₁ a₂ : F2) :
    (C a₀ + C a₁ * X + C a₂ * X ^ 2 : F2[X]).degree < (3 : WithBot ℕ) := by
  apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
  apply max_lt
  · exact lt_trans (degree_C_add_C_mul_X_lt_two a₀ a₁) (by decide)
  · calc
      (C a₂ * X ^ 2 : F2[X]).degree ≤ (C a₂).degree + (X ^ 2 : F2[X]).degree :=
        Polynomial.degree_mul_le _ _
      _ ≤ 0 + 2 := add_le_add Polynomial.degree_C_le (by simp)
      _ < 3 := by decide

private lemma degree_cubic_lt_four (c₀ c₁ c₂ c₃ : F2) :
    (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).degree < (4 : WithBot ℕ) := by
  apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
  apply max_lt
  · exact lt_trans (degree_quad_lt_three c₀ c₁ c₂) (by decide)
  · calc
      (C c₃ * X ^ 3 : F2[X]).degree ≤ (C c₃).degree + (X ^ 3 : F2[X]).degree :=
        Polynomial.degree_mul_le _ _
      _ ≤ 0 + 3 := add_le_add Polynomial.degree_C_le (by simp)
      _ < 4 := by decide

private lemma degree_X_add_one_mul_quad_lt_four (a₀ a₁ a₂ : F2) :
    ((X + 1 : F2[X]) * (C a₀ + C a₁ * X + C a₂ * X ^ 2)).degree < (4 : WithBot ℕ) := by
  calc
    ((X + 1 : F2[X]) * (C a₀ + C a₁ * X + C a₂ * X ^ 2)).degree ≤
        (X + 1 : F2[X]).degree + (C a₀ + C a₁ * X + C a₂ * X ^ 2).degree :=
      Polynomial.degree_mul_le _ _
    _ ≤ 1 + (C a₀ + C a₁ * X + C a₂ * X ^ 2).degree := by
      have h1 : (X + 1 : F2[X]).degree = 1 := by
        simpa using Polynomial.degree_X_add_C (1 : F2)
      rw [h1]
    _ < 1 + 3 := WithBot.add_lt_add_left (by decide) (degree_quad_lt_three a₀ a₁ a₂)
    _ = 4 := rfl

private lemma eq_quad_of_degree_lt_three {r : F2[X]}
    (hr : r.degree < (3 : WithBot ℕ)) :
    r = C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · have hge : (3 : WithBot ℕ) ≤ ((k + 3 : ℕ) : WithBot ℕ) := by
      change ((3 : ℕ) : WithBot ℕ) ≤ ((k + 3 : ℕ) : WithBot ℕ)
      exact Nat.cast_le.mpr (Nat.le_add_left 3 k)
    have h0 : r.coeff (k + 3) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr hge)
    rw [h0]
    simp

private lemma sum_fin4_leeWeightElem_cubic (c₀ c₁ c₂ c₃ : F2) :
    (∑ i : Fin 4, TauCeti.leeWeightElem
      (mkRElem 0 ((C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).coeff (i : ℕ)))) =
      2 * c₀.val + 2 * c₁.val + 2 * c₂.val + 2 * c₃.val := by
  rw [Fin.sum_univ_four]
  have h0 : (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).coeff 0 = c₀ := by simp
  have h1 : (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).coeff 1 = c₁ := by simp
  have h2 : (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).coeff 2 = c₂ := by simp
  have h3 : (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).coeff 3 = c₃ := by simp
  change TauCeti.leeWeightElem
      (mkRElem 0 ((C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).coeff 0)) +
    TauCeti.leeWeightElem
      (mkRElem 0 ((C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).coeff 1)) +
    TauCeti.leeWeightElem
      (mkRElem 0 ((C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).coeff 2)) +
    TauCeti.leeWeightElem
      (mkRElem 0 ((C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 : F2[X]).coeff 3)) = _
  rw [h0, h1, h2, h3, leeWeightElem_mkRElem_zero, leeWeightElem_mkRElem_zero,
    leeWeightElem_mkRElem_zero, leeWeightElem_mkRElem_zero]

private lemma leeWeight_uS_cubic_four (c₀ c₁ c₂ c₃ : F2) :
    TauCeti.leeWeight
      ((phiEquiv 4).symm
        (uS 4 * f2ToS 4 (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3))) =
      2 * c₀.val + 2 * c₁.val + 2 * c₂.val + 2 * c₃.val := by
  rw [leeWeight_phiEquiv_symm_uS_mul_f2ToS (degree_cubic_lt_four c₀ c₁ c₂ c₃),
    sum_fin4_leeWeightElem_cubic]

private lemma four_le_leeWeight_X_add_one_mul_quad (a₀ a₁ a₂ : F2)
    (hne : ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0)) :
    4 ≤ TauCeti.leeWeight
      ((phiEquiv 4).symm (uS 4 * f2ToS 4 ((X + 1) * (C a₀ + C a₁ * X + C a₂ * X ^ 2)))) := by
  have hpoly : (X + 1 : F2[X]) * (C a₀ + C a₁ * X + C a₂ * X ^ 2) =
      C a₀ + C (a₀ + a₁) * X + C (a₁ + a₂) * X ^ 2 + C a₂ * X ^ 3 := by
    simp only [map_add]
    ring
  rw [hpoly, leeWeight_uS_cubic_four]
  clear hpoly
  revert a₀ a₁ a₂ hne
  decide

private lemma degree_X_cubed_add_X_sq_add_X_add_one :
    (X ^ 3 + X ^ 2 + X + 1 : F2[X]).degree = 3 := by
  have h32 : (X ^ 3 + X ^ 2 : F2[X]).degree = 3 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · simp
    · simp only [Polynomial.degree_X_pow]; decide
  have h321 : (X ^ 3 + X ^ 2 + X : F2[X]).degree = 3 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact h32
    · rw [h32]; simp
  rw [Polynomial.degree_add_eq_left_of_degree_lt]
  · exact h321
  · rw [h321]
    exact lt_of_le_of_lt Polynomial.degree_one_le (by decide)

private lemma natDegree_X_cubed_add_X_sq_add_X_add_one :
    (X ^ 3 + X ^ 2 + X + 1 : F2[X]).natDegree = 3 :=
  Polynomial.natDegree_eq_of_degree_eq_some degree_X_cubed_add_X_sq_add_X_add_one

/-- Every nonzero codeword in $\widetilde{C} = \mathrm{specialA2ComponentCode}\,4\,(X + 1)$ has
Lee weight at least $4$. -/
theorem four_le_leeWeight_of_mem_specialA2ComponentCode_four
    {c : Fin 4 → R} (hc : c ∈ specialA2ComponentCode 4 (X + 1)) (hc_ne : c ≠ 0) :
    4 ≤ TauCeti.leeWeight c := by
  rw [mem_specialA2ComponentCode_iff, mem_specialA2ComponentIdeal_iff] at hc
  rcases hc with ⟨s, hs⟩
  rcases f2ToS_surjective 4 s with ⟨a, rfl⟩
  let h : F2[X] := X ^ 3 + X ^ 2 + X + 1
  have hh_deg : h.degree = 3 := degree_X_cubed_add_X_sq_add_X_add_one
  have hh_monic : h.Monic := by
    have hnd : h.natDegree = 3 := natDegree_X_cubed_add_X_sq_add_X_add_one
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hnd]
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rw [← Polynomial.C_1, Polynomial.coeff_C]
    decide
  have hgh : (X + 1 : F2[X]) * h = X ^ 4 - 1 :=
    poly_f2_eq_of_sub_eq_two_mul_local (X ^ 3 + X ^ 2 + X + 1) (by ring)
  set r : F2[X] := a %ₘ h
  have hr_deg : r.degree < (3 : WithBot ℕ) := by
    rw [← hh_deg]
    exact Polynomial.degree_modByMonic_lt a hh_monic
  have hdiv : r + h * (a /ₘ h) = a := Polynomial.modByMonic_add_div a h
  have hphi_eq : phiEquiv 4 c = uS 4 * f2ToS 4 ((X + 1) * r) := by
    rw [← hs, ← hdiv]
    have hkill : uS 4 * f2ToS 4 ((X + 1) * h * (a /ₘ h)) = 0 := by
      rw [hgh, map_mul, f2ToS_X_pow_sub_one, ← mul_assoc, uS_mul_self, zero_mul]
    calc
      f2ToS 4 (r + h * (a /ₘ h)) * (uS 4 * f2ToS 4 (X + 1))
          = uS 4 * f2ToS 4 ((X + 1) * r) +
              uS 4 * f2ToS 4 ((X + 1) * h * (a /ₘ h)) := by
            simp only [map_add, map_mul]
            ring
      _ = uS 4 * f2ToS 4 ((X + 1) * r) := by rw [hkill, add_zero]
  have hc_eq : c = (phiEquiv 4).symm (uS 4 * f2ToS 4 ((X + 1) * r)) := by
    rw [← hphi_eq, LinearEquiv.symm_apply_apply]
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 :=
    eq_quad_of_degree_lt_three hr_deg
  have hne0 : ¬ (r.coeff 0 = 0 ∧ r.coeff 1 = 0 ∧ r.coeff 2 = 0) := by
    rintro ⟨ha₀, ha₁, ha₂⟩
    apply hc_ne
    rw [hc_eq, hr_eq, ha₀, ha₁, ha₂]
    simp
  rw [hc_eq, hr_eq]
  exact four_le_leeWeight_X_add_one_mul_quad (r.coeff 0) (r.coeff 1) (r.coeff 2) hne0

/-- The component code $\widetilde{C} = \mathrm{specialA2ComponentCode}\,4\,(X + 1)$ has minimum
Lee distance $4$. -/
theorem minLeeDist_specialA2ComponentCode_four :
    minLeeDist (specialA2ComponentCode 4 (X + 1) : Set (Fin 4 → R)) = 4 := by
  let c₀ : Fin 4 → R := (phiEquiv 4).symm (uS 4 * f2ToS 4 (X + 1))
  have hc₀_mem : c₀ ∈ specialA2ComponentCode 4 (X + 1) := by
    rw [mem_specialA2ComponentCode_iff, LinearEquiv.apply_symm_apply,
      specialA2ComponentIdeal]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hc₀_wt : TauCeti.leeWeight c₀ = 4 := by
    have hrew : (X + 1 : F2[X]) = C 1 + C 1 * X + C 0 * X ^ 2 + C 0 * X ^ 3 := by
      simp [add_comm]
    change TauCeti.leeWeight ((phiEquiv 4).symm (uS 4 * f2ToS 4 (X + 1))) = 4
    rw [hrew, leeWeight_uS_cubic_four]
    decide
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, TauCeti.leeWeight_zero] at hc₀_wt
    exact absurd hc₀_wt (by decide)
  have hne_bot : specialA2ComponentCode 4 (X + 1) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hc₀_mem
    exact hc₀_ne hc₀_mem
  apply le_antisymm
  · rw [minLeeDist_eq_sInf_leeDist]
    apply Nat.sInf_le
    refine ⟨c₀, hc₀_mem, 0, Submodule.zero_mem _, hc₀_ne, ?_⟩
    rw [TauCeti.leeDist_def, sub_zero, hc₀_wt]
  · rw [le_minLeeDist_iff_leeWeight (specialA2ComponentCode 4 (X + 1)) hne_bot]
    intro c hc hc_ne
    exact four_le_leeWeight_of_mem_specialA2ComponentCode_four hc hc_ne

/-- Any Special Type $A_2$ code at length $n = 3$ with $g = X + 1$ and
$\gcd(f_i, X^2 + X + 1) = 1$ has minimum Lee distance equal to $4 l$. -/
theorem minLeeDist_specialA2_three {l : ℕ} [NeZero l] (fVec : Fin l → F2[X])
    (hcop : ∀ i, IsCoprime (fVec i) ((X ^ 3 - 1 : F2[X]) /ₘ (X + 1))) :
    minLeeDist (oneGenQTCode (specialA2Gen 3 (X + 1) fVec) : Set (Fin (3 * l) → R)) = 4 * l := by
  have hg_monic : (X + 1 : F2[X]).Monic := Polynomial.monic_X_add_C 1
  have hgh : (X + 1 : F2[X]) * (X ^ 2 + X + 1) = X ^ 3 - 1 :=
    poly_f2_eq_of_sub_eq_two_mul_local (X ^ 2 + X + 1) (by ring)
  have hg_dvd : (X + 1 : F2[X]) ∣ (X ^ 3 - 1 : F2[X]) := ⟨X ^ 2 + X + 1, hgh.symm⟩
  have hh_eq : ((X ^ 3 - 1 : F2[X]) /ₘ (X + 1)) = X ^ 2 + X + 1 :=
    divByMonic_eq_of_mul_eq_local hg_monic hgh
  have hcard := (theorem_4_1_natCard fVec hg_monic hg_dvd hcop).2
  rw [hh_eq, natDegree_X_sq_add_X_add_one] at hcard
  have hne_bot : oneGenQTCode (specialA2Gen 3 (X + 1) fVec) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcard
    have hbot_card : Nat.card (⊥ : LinearCode R (Fin (3 * l))) = 1 := Nat.card_unique
    rw [hbot_card] at hcard
    exact absurd hcard (by decide)
  apply le_antisymm
  · let v₀ : Fin (3 * l) → R := (rhoEquiv 3 l).symm (specialA2Gen 3 (X + 1) fVec)
    have hv₀_mem : v₀ ∈ oneGenQTCode (specialA2Gen 3 (X + 1) fVec) := by
      rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff, LinearEquiv.apply_symm_apply,
        mem_oneGenQTSubmodule_iff]
      exact ⟨1, one_smul _ _⟩
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      apply hne_bot
      rw [eq_bot_iff]
      intro v hv
      rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff, mem_oneGenQTSubmodule_iff] at hv
      rcases hv with ⟨s, hsf⟩
      have hG0 : specialA2Gen 3 (X + 1) fVec = 0 := by
        rw [← (rhoEquiv 3 l).apply_symm_apply (specialA2Gen 3 (X + 1) fVec),
          show (rhoEquiv 3 l).symm (specialA2Gen 3 (X + 1) fVec) = 0 from h0, map_zero]
      rw [hG0, smul_zero] at hsf
      exact (map_eq_zero_iff (rhoEquiv 3 l) (rhoEquiv 3 l).injective).mp hsf.symm
    have hv₀_wt : TauCeti.leeWeight v₀ = 4 * l := by
      rw [leeWeight_eq_sum_qtBlockExtract]
      have hblock_wt : ∀ i : Fin l, TauCeti.leeWeight (qtBlockExtract 3 l i v₀) = 4 := by
        intro i
        have hb := qtBlockExtract_mem_and_ne_zero_of_mem_specialA2
          fVec hg_monic hg_dvd hcop hv₀_mem hv₀_ne i
        exact leeWeight_eq_four_of_mem_specialA2ComponentCode_three hb.1 hb.2
      simp only [hblock_wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    rw [minLeeDist_eq_sInf_leeDist]
    apply Nat.sInf_le
    refine ⟨v₀, hv₀_mem, 0, Submodule.zero_mem _, hv₀_ne, ?_⟩
    rw [TauCeti.leeDist_def, sub_zero, hv₀_wt]
  · have hbound := theorem_4_1_minLeeDist_bound fVec hg_monic hg_dvd hcop
    rwa [minLeeDist_specialA2ComponentCode_three, mul_comm] at hbound

/-! ### Example 3.4 Bullets 1, 2 and Example 4.2 Bullets 1, 2, 3 -/

private lemma four_le_two_mul_quad_pair (c₀ c₁ c₂ : F2)
    (hne : ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)) :
    4 ≤ 2 * c₀.val + 2 * c₁.val + 2 * c₂.val +
      (2 * (c₀ + c₂).val + 2 * (c₀ + c₁).val + 2 * (c₁ + c₂).val) := by
  revert c₀ c₁ c₂ hne
  decide

private lemma eq_zero_or_one_F2 (x : F2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma leeWeightElem_mkRElem_ge_fst (a b : F2) :
    a.val ≤ TauCeti.leeWeightElem (mkRElem a b) := by
  rcases eq_zero_or_one_F2 a with rfl | rfl <;> rcases eq_zero_or_one_F2 b with rfl | rfl
  · rw [mkRElem_zero_zero, TauCeti.leeWeightElem_zero]; decide
  · rw [mkRElem_zero_one, TauCeti.leeWeightElem_eps]; decide
  · rw [show mkRElem 1 0 = 1 by simp [mkRElem], TauCeti.leeWeightElem_one]; decide
  · rw [show mkRElem 1 1 = 1 + DualNumber.eps by simp [mkRElem, uElem_def],
      TauCeti.leeWeightElem_one_add_eps]; decide

private lemma leeWeight_phiEquiv_symm_f2ToS_add_uS_ge_fst {n : ℕ} [NeZero n] {p₀ : F2[X]}
    (hp₀ : p₀.degree < (n : WithBot ℕ)) (y : S n) :
    (∑ i : Fin n, (p₀.coeff (i : ℕ)).val) ≤
      TauCeti.leeWeight ((phiEquiv n).symm (f2ToS n p₀ + uS n * y)) := by
  rcases f2ToS_surjective n y with ⟨q, rfl⟩
  have hm_monic : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  set p₁ : F2[X] := q %ₘ (X ^ n - 1 : F2[X])
  have hp₁ : p₁.degree < (n : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt q hm_monic
    have hdegXn : (X ^ n - 1 : F2[X]).degree = (n : WithBot ℕ) := by
      simpa using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : F2)
    rwa [hdegXn] at hlt
  have huy : uS n * f2ToS n q = uS n * f2ToS n p₁ := by
    have hdiv := (Polynomial.modByMonic_add_div q (X ^ n - 1 : F2[X])).symm
    conv_lhs => rw [hdiv]
    rw [RingHom.map_add, RingHom.map_mul, f2ToS_X_pow_sub_one, mul_add, ← mul_assoc,
      uS_mul_self, zero_mul, add_zero]
  rw [huy, leeWeight_phiEquiv_symm_f2ToS_add_uS hp₀ hp₁]
  exact Finset.sum_le_sum fun i _ ↦ leeWeightElem_mkRElem_ge_fst _ _

/-- **Example 3.4 Bullet 1** (Section 3, line 214):
For $n = 3, l = 2$ with $g_0 = X + 1$ and $g_1 = X^2 + 1$, the Type $A_1$ one-generator
$(1+u)$-QT code $C$ of length $6$ with index $2$ over $R$ has $g = X + 1$, $f_0 = 1$,
$f_1 = X + 1$, $h = (X^3 - 1) /ₘ g = X^2 + X + 1$, generating set
$\{G, xG\} \cup \{F\}$, $|C| = 4^2 \cdot 2 = 32$, minimum Lee distance $4$, and its binary Gray
image $\phi(C) \le \mathbb{F}_2^{12}$ is a $[12, 5, 4]$ linear code over $\mathbb{F}_2$. -/
theorem example_3_4_bullet_1 :
    let gVec : Fin 2 → F2[X] := ![X + 1, X ^ 2 + 1]
    let g : F2[X] := X + 1
    let h : F2[X] := (X ^ 3 - 1 : F2[X]) /ₘ g
    let G : Fin 2 → S 3 := typeA1Gen 3 gVec
    let F : Fin 2 → S 3 := typeA1AuxF 3 gVec g
    let S1 : Set (Fin 2 → S 3) := (fun k : Fin 2 ↦ (xS 3 ^ (k : ℕ)) • G) '' Set.univ
    let S2 : Set (Fin 2 → S 3) := (fun k : Fin 1 ↦ (xS 3 ^ (k : ℕ)) • F) '' Set.univ
    g.Monic ∧ g ∣ (X ^ 3 - 1 : F2[X]) ∧ (∀ i, g ∣ gVec i) ∧
      gVec 0 /ₘ g = 1 ∧ gVec 1 /ₘ g = X + 1 ∧ h = X ^ 2 + X + 1 ∧
      (oneGenQTSubmodule G).restrictScalars R = Submodule.span R (S1 ∪ S2) ∧
      Submodule.span R S1 ⊓ Submodule.span R S2 = ⊥ ∧
      Nat.card (oneGenQTCode G) = 32 ∧
      Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 5 ∧
      minLeeDist (oneGenQTCode G : Set (Fin 6 → R)) = 4 ∧
      Set.hammingMinDist
        (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 6 ⊕ Fin 6 → F2)) = 4 := by
  intro gVec g h G F S1 S2
  have hg_monic : g.Monic := Polynomial.monic_X_add_C 1
  have hgh : g * (X ^ 2 + X + 1) = (X ^ 3 - 1 : F2[X]) :=
    poly_f2_eq_of_sub_eq_two_mul_local (X ^ 2 + X + 1) (by dsimp [g]; ring)
  have hg_dvd : g ∣ (X ^ 3 - 1 : F2[X]) := ⟨X ^ 2 + X + 1, hgh.symm⟩
  have hh_eq : h = X ^ 2 + X + 1 := divByMonic_eq_of_mul_eq_local hg_monic hgh
  have hg1_mul : g * (X + 1) = gVec 1 :=
    poly_f2_eq_of_sub_eq_two_mul_local X (by dsimp [g, gVec]; ring)
  have hg_vec : ∀ i, g ∣ gVec i := fun i ↦ by
    fin_cases i
    · exact dvd_rfl
    · exact ⟨X + 1, hg1_mul.symm⟩
  have hf0 : gVec 0 /ₘ g = 1 := divByMonic_eq_of_mul_eq_local hg_monic (mul_one g)
  have hf1 : gVec 1 /ₘ g = X + 1 := divByMonic_eq_of_mul_eq_local hg_monic hg1_mul
  have hg_gcd : ∀ d : F2[X], (∀ i, d ∣ gVec i) → d ∣ (X ^ 3 - 1 : F2[X]) → d ∣ g :=
    fun _ hvec _ ↦ hvec 0
  have hA1 : ∃ i : Fin 2, IsTypeA1Ideal 3 ((oneGenQTSubmodule G).map (psiProj 3 2 i)) := by
    refine ⟨0, ?_⟩
    rw [isTypeA1Ideal_iff, map_psiProj_oneGenQTSubmodule]
    dsimp only [G]; rw [typeA1Gen_apply]; exact ⟨g, hg_dvd, rfl⟩
  have hdeg2 : h.natDegree = 2 := by rw [hh_eq]; exact natDegree_X_sq_add_X_add_one
  have hspan0 := theorem_3_1_span gVec hg_monic hg_dvd hg_vec
  dsimp only at hspan0
  change (oneGenQTSubmodule G).restrictScalars R =
    Submodule.span R
      (((fun k : Fin h.natDegree ↦ (xS 3 ^ (k : ℕ)) • G) '' Set.univ) ∪
        ((fun k : Fin (3 - h.natDegree) ↦ (xS 3 ^ (k : ℕ)) • F) '' Set.univ)) at hspan0
  rw [hdeg2] at hspan0
  have hdisj0 := theorem_3_1_disjoint gVec hg_monic hg_dvd hg_vec hg_gcd hA1
  dsimp only at hdisj0
  change Submodule.span R ((fun k : Fin h.natDegree ↦ (xS 3 ^ (k : ℕ)) • G) '' Set.univ) ⊓
    Submodule.span R ((fun k : Fin (3 - h.natDegree) ↦ (xS 3 ^ (k : ℕ)) • F) '' Set.univ) = ⊥
    at hdisj0
  rw [hdeg2] at hdisj0
  have hcard0 := (theorem_3_1_natCard gVec hg_monic hg_dvd hg_vec hg_gcd hA1).2
  change Nat.card (oneGenQTCode G) = 4 ^ h.natDegree * 2 ^ (3 - h.natDegree) at hcard0
  rw [hdeg2] at hcard0
  have hfinrank : Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 5 :=
    TauCeti.finrank_grayImage_eq_of_natCard_eq _ (k := 5) (by rw [hcard0]; rfl)
  have hC_ne : oneGenQTCode G ≠ ⊥ := fun hbot ↦ by
    have hc1 : Nat.card (oneGenQTCode G) = 1 := by rw [hbot]; exact Nat.card_unique
    omega
  have hh_monic : h.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg2, hh_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rw [← Polynomial.C_1, Polynomial.coeff_C]; decide
  have hmin_ge : 4 ≤ minLeeDist (oneGenQTCode G : Set (Fin 6 → R)) := by
    rw [le_minLeeDist_iff_leeWeight (oneGenQTCode G) hC_ne]
    intro v hv hv_ne
    rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff, mem_oneGenQTSubmodule_iff] at hv
    rcases hv with ⟨s, hs⟩
    rcases f2ToS_surjective 3 s with ⟨p, rfl⟩
    set R₀ : F2[X] := p %ₘ h
    set Q₀ : F2[X] := p /ₘ h
    have hp_eq : p = R₀ + Q₀ * h := by
      simpa [R₀, Q₀, mul_comm] using (Polynomial.modByMonic_add_div p h).symm
    have hR₀_deg : R₀.degree < (2 : WithBot ℕ) :=
      lt_of_lt_of_eq (Polynomial.degree_modByMonic_lt p hh_monic)
        (by rw [hh_eq, degree_X_sq_add_X_add_one])
    have hR₀_lin := eq_C_add_C_mul_X_of_degree_lt_two hR₀_deg
    set a₀ : F2 := R₀.coeff 0
    set a₁ : F2 := R₀.coeff 1
    have hblk : ∀ j : Fin 2, qtBlockExtract 3 2 j v = (phiEquiv 3).symm (rhoEquiv 3 2 v j) :=
      fun j ↦ by rw [rhoEquiv_apply, LinearEquiv.symm_apply_apply]
    have hlee_sum : TauCeti.leeWeight v =
        TauCeti.leeWeight (qtBlockExtract 3 2 0 v) +
          TauCeti.leeWeight (qtBlockExtract 3 2 1 v) := by
      rw [leeWeight_eq_sum_qtBlockExtract (n := 3) (l := 2) v, Fin.sum_univ_two]
    have hcoord0 : rhoEquiv 3 2 v 0 = f2ToS 3 (R₀ * (X + 1)) + uS 3 * f2ToS 3 Q₀ := by
      rw [← hs, Pi.smul_apply, smul_eq_mul]; dsimp only [G]
      rw [typeA1Gen_apply, hp_eq, map_add, map_mul, add_mul]; dsimp [gVec]
      rw [← map_mul, mul_assoc (f2ToS 3 Q₀), ← map_mul, mul_comm h (X + 1), hh_eq, hgh,
        f2ToS_X_pow_sub_one, mul_comm (f2ToS 3 Q₀)]
    have hcoord1 : rhoEquiv 3 2 v 1 =
        f2ToS 3 (R₀ * (X ^ 2 + 1)) + uS 3 * f2ToS 3 (Q₀ * (X + 1)) := by
      rw [← hs, Pi.smul_apply, smul_eq_mul]; dsimp only [G]
      rw [typeA1Gen_apply, hp_eq, map_add, map_mul, add_mul]; dsimp [gVec]
      have hrew : Q₀ * h * (X ^ 2 + 1) = (X ^ 3 - 1) * (Q₀ * (X + 1)) := by
        have hg1' : g * (X + 1) = X ^ 2 + 1 := hg1_mul
        calc
          Q₀ * h * (X ^ 2 + 1) = Q₀ * h * (g * (X + 1)) := by rw [← hg1']
          _ = (g * h) * (Q₀ * (X + 1)) := by ring
          _ = (X ^ 3 - 1) * (Q₀ * (X + 1)) := by rw [hh_eq, hgh]
      rw [← map_mul, ← map_mul, ← map_mul, hrew, RingHom.map_mul (f2ToS 3) (X ^ 3 - 1),
        f2ToS_X_pow_sub_one]
    by_cases ha : a₀ = 0 ∧ a₁ = 0
    · have hR₀_zero : R₀ = 0 := by rw [hR₀_lin, ha.1, ha.2]; simp
      have hX3_monic : (X ^ 3 - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by decide)
      set q₀ : F2[X] := Q₀ %ₘ (X ^ 3 - 1 : F2[X])
      have hq₀_deg : q₀.degree < (3 : WithBot ℕ) :=
        lt_of_lt_of_eq (Polynomial.degree_modByMonic_lt Q₀ hX3_monic)
          (by simpa using Polynomial.degree_X_pow_sub_C (by decide : 0 < 3) (1 : F2))
      have hq₀_quad := eq_quad_of_degree_lt_three hq₀_deg
      set c₀ : F2 := q₀.coeff 0
      set c₁ : F2 := q₀.coeff 1
      set c₂ : F2 := q₀.coeff 2
      have hu_mod : ∀ q : F2[X], uS 3 * f2ToS 3 q = uS 3 * f2ToS 3 (q %ₘ (X ^ 3 - 1 : F2[X])) :=
        fun q ↦ by
          have hdiv := (Polynomial.modByMonic_add_div q (X ^ 3 - 1 : F2[X])).symm
          conv_lhs => rw [hdiv]
          rw [map_add, map_mul, f2ToS_X_pow_sub_one, mul_add, ← mul_assoc, uS_mul_self,
            zero_mul, add_zero]
      have hv0_eq : rhoEquiv 3 2 v 0 = uS 3 * f2ToS 3 q₀ := by
        rw [hcoord0, hR₀_zero, zero_mul, map_zero, zero_add]; exact hu_mod Q₀
      let q₁ : F2[X] := C (c₀ + c₂) + C (c₀ + c₁) * X + C (c₁ + c₂) * X ^ 2
      have hv1_eq : rhoEquiv 3 2 v 1 = uS 3 * f2ToS 3 q₁ := by
        rw [hcoord1, hR₀_zero, zero_mul, map_zero, zero_add, map_mul, ← mul_assoc, hu_mod Q₀,
          mul_assoc, ← map_mul]
        have hrel : q₀ * (X + 1) = q₁ + (X ^ 3 - 1) * C c₂ := by
          rw [hq₀_quad]; dsimp [q₁]; simp only [map_add]; ring
        rw [hrel, map_add, map_mul, f2ToS_X_pow_sub_one, mul_add, ← mul_assoc, uS_mul_self,
          zero_mul, add_zero]
      have hq₀_ne : ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) := by
        rintro ⟨hc₀, hc₁, hc₂⟩
        apply hv_ne; apply (rhoEquiv 3 2).injective; rw [map_zero]; ext j; fin_cases j
        · change rhoEquiv 3 2 v 0 = 0; rw [hv0_eq, hq₀_quad, hc₀, hc₁, hc₂]; simp
        · change rhoEquiv 3 2 v 1 = 0; rw [hv1_eq]; dsimp [q₁]; rw [hc₀, hc₁, hc₂]; simp
      rw [hlee_sum, hblk 0, hblk 1, hv0_eq, hv1_eq,
        leeWeight_phiEquiv_symm_uS_mul_f2ToS hq₀_deg,
        leeWeight_phiEquiv_symm_uS_mul_f2ToS (degree_quad_lt_three _ _ _)]
      conv_rhs => rw [hq₀_quad]
      rw [sum_fin3_leeWeightElem_quad, sum_fin3_leeWeightElem_quad]
      exact four_le_two_mul_quad_pair c₀ c₁ c₂ hq₀_ne
    · have hmod_step : ∀ (j : Fin 2) (P K : F2[X]),
          R₀ * gVec j = P + (X ^ 3 - 1) * K → P.degree < (3 : WithBot ℕ) →
          (∑ i : Fin 3, (P.coeff (i : ℕ)).val) ≤ TauCeti.leeWeight (qtBlockExtract 3 2 j v) := by
        intro j P K hPK hPdeg
        rw [hblk j]; fin_cases j
        · change _ ≤ TauCeti.leeWeight ((phiEquiv 3).symm (rhoEquiv 3 2 v 0))
          rw [hcoord0]; dsimp [gVec] at hPK
          rw [show f2ToS 3 (R₀ * (X + 1)) + uS 3 * f2ToS 3 Q₀ =
              f2ToS 3 P + uS 3 * (f2ToS 3 K + f2ToS 3 Q₀) by
            rw [hPK, map_add, map_mul, f2ToS_X_pow_sub_one]; ring]
          exact leeWeight_phiEquiv_symm_f2ToS_add_uS_ge_fst hPdeg _
        · change _ ≤ TauCeti.leeWeight ((phiEquiv 3).symm (rhoEquiv 3 2 v 1))
          rw [hcoord1]; dsimp [gVec] at hPK
          rw [show f2ToS 3 (R₀ * (X ^ 2 + 1)) + uS 3 * f2ToS 3 (Q₀ * (X + 1)) =
              f2ToS 3 P + uS 3 * (f2ToS 3 K + f2ToS 3 (Q₀ * (X + 1))) by
            rw [hPK, map_add, map_mul, f2ToS_X_pow_sub_one]; ring]
          exact leeWeight_phiEquiv_symm_f2ToS_add_uS_ge_fst hPdeg _
      have hdeg_X1 : (X + 1 : F2[X]).degree < (3 : WithBot ℕ) := by
        rw [show (X + 1 : F2[X]) = C 1 + C 1 * X + C 0 * X ^ 2 by simp; ring]
        exact degree_quad_lt_three 1 1 0
      have hdeg_X21 : (X ^ 2 + 1 : F2[X]).degree < (3 : WithBot ℕ) := by
        rw [show (X ^ 2 + 1 : F2[X]) = C 1 + C 0 * X + C 1 * X ^ 2 by simp; ring]
        exact degree_quad_lt_three 1 0 1
      have hdeg_X2X : (X ^ 2 + X : F2[X]).degree < (3 : WithBot ℕ) := by
        rw [show (X ^ 2 + X : F2[X]) = C 0 + C 1 * X + C 1 * X ^ 2 by simp; ring]
        exact degree_quad_lt_three 0 1 1
      have hwt_X1 : (∑ i : Fin 3, ((X + 1 : F2[X]).coeff (i : ℕ)).val) = 2 := by
        simp only [Fin.sum_univ_three, Polynomial.coeff_add, Polynomial.coeff_X,
          Polynomial.coeff_one]; decide
      have hwt_X21 : (∑ i : Fin 3, ((X ^ 2 + 1 : F2[X]).coeff (i : ℕ)).val) = 2 := by
        simp only [Fin.sum_univ_three, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_one]; decide
      have hwt_X2X : (∑ i : Fin 3, ((X ^ 2 + X : F2[X]).coeff (i : ℕ)).val) = 2 := by
        simp only [Fin.sum_univ_three, Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_X]; decide
      rw [hlee_sum]
      rcases eq_zero_or_one_F2 a₀ with ha₀ | ha₀ <;> rcases eq_zero_or_one_F2 a₁ with ha₁ | ha₁
      · exact absurd ⟨ha₀, ha₁⟩ ha
      · have hR₀X : R₀ = X := by rw [hR₀_lin, ha₀, ha₁]; simp
        have h0 := hmod_step 0 (X ^ 2 + X) 0 (by rw [hR₀X]; dsimp [gVec]; ring) hdeg_X2X
        have h1 := hmod_step 1 (X + 1) 1 (by rw [hR₀X]; dsimp [gVec]; ring) hdeg_X1
        rw [hwt_X2X] at h0; rw [hwt_X1] at h1; omega
      · have hR₀1 : R₀ = 1 := by rw [hR₀_lin, ha₀, ha₁]; simp
        have h0 := hmod_step 0 (X + 1) 0 (by rw [hR₀1]; dsimp [gVec]; ring) hdeg_X1
        have h1 := hmod_step 1 (X ^ 2 + 1) 0 (by rw [hR₀1]; dsimp [gVec]; ring) hdeg_X21
        rw [hwt_X1] at h0; rw [hwt_X21] at h1; omega
      · have hR₀1X : R₀ = 1 + X := by rw [hR₀_lin, ha₀, ha₁]; simp
        have h0 := hmod_step 0 (X ^ 2 + 1) 0 (by
          rw [hR₀1X]; dsimp [gVec]
          exact poly_f2_eq_of_sub_eq_two_mul_local X (by ring)) hdeg_X21
        have h1 := hmod_step 1 (X ^ 2 + X) 1 (by
          rw [hR₀1X]; dsimp [gVec]
          exact poly_f2_eq_of_sub_eq_two_mul_local 1 (by ring)) hdeg_X2X
        rw [hwt_X21] at h0; rw [hwt_X2X] at h1; omega
  have hmin_le : minLeeDist (oneGenQTCode G : Set (Fin 6 → R)) ≤ 4 := by
    let vG : Fin 6 → R := (rhoEquiv 3 2).symm G
    have hvG_mem : vG ∈ oneGenQTCode G := by
      rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff, mem_oneGenQTSubmodule_iff,
        LinearEquiv.apply_symm_apply]
      exact ⟨1, one_smul (S 3) G⟩
    have hvG_wt : TauCeti.leeWeight vG = 4 := by
      rw [leeWeight_eq_sum_qtBlockExtract (n := 3) (l := 2) vG, Fin.sum_univ_two]
      have hblkG : ∀ j : Fin 2, qtBlockExtract 3 2 j vG = (phiEquiv 3).symm (G j) := fun j ↦ by
        have h := congr_fun (LinearEquiv.apply_symm_apply (rhoEquiv 3 2) G) j
        rw [rhoEquiv_apply] at h; exact (phiEquiv 3).injective (by simpa [vG] using h)
      have h0deg : (0 : F2[X]).degree < (3 : WithBot ℕ) := by rw [Polynomial.degree_zero]; decide
      have hdeg_X1 : (X + 1 : F2[X]).degree < (3 : WithBot ℕ) := by
        rw [show (X + 1 : F2[X]) = C 1 + C 1 * X + C 0 * X ^ 2 by simp; ring]
        exact degree_quad_lt_three 1 1 0
      have hdeg_X21 : (X ^ 2 + 1 : F2[X]).degree < (3 : WithBot ℕ) := by
        rw [show (X ^ 2 + 1 : F2[X]) = C 1 + C 0 * X + C 1 * X ^ 2 by simp; ring]
        exact degree_quad_lt_three 1 0 1
      have hrew0 : G 0 = f2ToS 3 (X + 1) + uS 3 * f2ToS 3 0 := by
        dsimp only [G]; rw [typeA1Gen_apply]; simp [gVec]
      have hrew1 : G 1 = f2ToS 3 (X ^ 2 + 1) + uS 3 * f2ToS 3 0 := by
        dsimp only [G]; rw [typeA1Gen_apply]; simp [gVec]
      rw [hblkG 0, hblkG 1, hrew0, hrew1,
        leeWeight_phiEquiv_symm_f2ToS_add_uS hdeg_X1 h0deg,
        leeWeight_phiEquiv_symm_f2ToS_add_uS hdeg_X21 h0deg]
      have hmk0 : ∀ a : F2, TauCeti.leeWeightElem (mkRElem a 0) = a.val := fun a ↦ by
        rcases eq_zero_or_one_F2 a with rfl | rfl
        · rw [mkRElem_zero_zero, TauCeti.leeWeightElem_zero]; rfl
        · rw [show mkRElem 1 0 = 1 by simp [mkRElem], TauCeti.leeWeightElem_one]; rfl
      simp only [Polynomial.coeff_zero, hmk0, Fin.sum_univ_three, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]; decide
    have hvG_ne : vG ≠ 0 := fun h0 ↦ by
      rw [h0, TauCeti.leeWeight_zero] at hvG_wt
      exact absurd hvG_wt (by decide)
    rw [minLeeDist_eq_sInf_leeDist (oneGenQTCode G : Set (Fin 6 → R))]
    calc
      sInf {d : ℕ | ∃ x ∈ (oneGenQTCode G : Set (Fin 6 → R)),
          ∃ y ∈ (oneGenQTCode G : Set (Fin 6 → R)), x ≠ y ∧ TauCeti.leeDist x y = d}
          ≤ TauCeti.leeWeight vG := by
        apply Nat.sInf_le
        refine ⟨vG, hvG_mem, 0, (oneGenQTCode G).zero_mem, hvG_ne, ?_⟩
        rw [TauCeti.leeDist_def, sub_zero]
      _ = 4 := hvG_wt
  have hminLee : minLeeDist (oneGenQTCode G : Set (Fin 6 → R)) = 4 :=
    le_antisymm hmin_le hmin_ge
  have hminHam :
      Set.hammingMinDist (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 6 ⊕ Fin 6 → F2)) = 4 := by
    rw [hammingMinDist_grayImage_eq_minLeeDist, hminLee]
  exact ⟨hg_monic, hg_dvd, hg_vec, hf0, hf1, hh_eq, hspan0, hdisj0, hcard0, hfinrank,
    hminLee, hminHam⟩

/-- **Example 3.4 Bullet 2** (Section 3, line 215):
For $n = 3, l = 3$ with $g = X + 1$, $f_0 = X^3 + X + 1$, $f_1 = X^3 + X^2 + 1$, $f_2 = 1$,
and $g_i = g f_i$ ($g_0 = X^4 + X^3 + X^2 + 1, g_1 = X^4 + X^2 + X + 1, g_2 = X + 1$), the
Type $A_2$ one-generator $(1+u)$-QT code $C$ has generating set $\{G, xG\}$, $|C| = 2^2 = 4$,
minimum Lee distance $12$, and its binary Gray image $\phi(C) \le \mathbb{F}_2^{18}$ is a
$[18, 2, 12]$ linear code over $\mathbb{F}_2$. (The source prints a typo $g_1 = x^4 + x^3 + x + 1$
instead of $g f_1 = x^4 + x^2 + x + 1$ and omits $u g_2$ from the tuple display; see
`example_3_4_bullet_2_literal_g1_zero`.) -/
theorem example_3_4_bullet_2 :
    let g : F2[X] := X + 1
    let fVec : Fin 3 → F2[X] := ![X ^ 3 + X + 1, X ^ 3 + X ^ 2 + 1, 1]
    let gVec : Fin 3 → F2[X] := fun i ↦ g * fVec i
    let G : Fin 3 → S 3 := typeA2Gen 3 gVec
    let S_set : Set (Fin 3 → S 3) := (fun k : Fin 2 ↦ (xS 3 ^ (k : ℕ)) • G) '' Set.univ
    gVec 0 = X ^ 4 + X ^ 3 + X ^ 2 + 1 ∧
      gVec 1 = X ^ 4 + X ^ 2 + X + 1 ∧
      gVec 2 = X + 1 ∧
      (oneGenQTSubmodule G).restrictScalars R = Submodule.span R S_set ∧
      Nat.card (oneGenQTCode G) = 4 ∧
      Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 2 ∧
      minLeeDist (oneGenQTCode G : Set (Fin 9 → R)) = 12 ∧
      Set.hammingMinDist (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 9 ⊕ Fin 9 → F2)) = 12 := by
  intro g fVec gVec G S_set
  have hg0 : gVec 0 = X ^ 4 + X ^ 3 + X ^ 2 + 1 :=
    poly_f2_eq_of_sub_eq_two_mul_local X (by dsimp [gVec, g, fVec]; ring)
  have hg1 : gVec 1 = X ^ 4 + X ^ 2 + X + 1 :=
    poly_f2_eq_of_sub_eq_two_mul_local (X ^ 3) (by dsimp [gVec, g, fVec]; ring)
  have hg2 : gVec 2 = X + 1 := by dsimp [gVec, g, fVec]; ring
  have hg_monic : g.Monic := Polynomial.monic_X_add_C 1
  have hgh : g * (X ^ 2 + X + 1) = (X ^ 3 - 1 : F2[X]) :=
    poly_f2_eq_of_sub_eq_two_mul_local (X ^ 2 + X + 1) (by dsimp [g]; ring)
  have hg_dvd : g ∣ (X ^ 3 - 1 : F2[X]) := ⟨X ^ 2 + X + 1, hgh.symm⟩
  have hh_eq : ((X ^ 3 - 1 : F2[X]) /ₘ g) = X ^ 2 + X + 1 :=
    divByMonic_eq_of_mul_eq_local hg_monic hgh
  have hdeg2 : ((X ^ 3 - 1 : F2[X]) /ₘ g).natDegree = 2 := by
    rw [hh_eq]
    exact natDegree_X_sq_add_X_add_one
  have hcop : ∀ i, IsCoprime (fVec i) ((X ^ 3 - 1 : F2[X]) /ₘ g) := by
    intro i
    rw [hh_eq]
    fin_cases i
    · dsimp [fVec]
      exact ⟨X + 1, X ^ 2,
        poly_f2_eq_of_sub_eq_two_mul_local (X ^ 4 + X ^ 3 + X ^ 2 + X) (by ring)⟩
    · dsimp [fVec]
      exact ⟨X, X ^ 2 + 1,
        poly_f2_eq_of_sub_eq_two_mul_local (X ^ 4 + X ^ 3 + X ^ 2 + X) (by ring)⟩
    · dsimp [fVec]
      exact isCoprime_one_left
  have hG_eq : G = specialA2Gen 3 g fVec := rfl
  have hspan0 := theorem_4_1_span fVec hg_monic hg_dvd
  dsimp only at hspan0
  rw [hdeg2, ← hG_eq] at hspan0
  have hcard0 := (theorem_4_1_natCard fVec hg_monic hg_dvd hcop).2
  rw [hdeg2, ← hG_eq] at hcard0
  have hfinrank : Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 2 :=
    TauCeti.finrank_grayImage_eq_of_natCard_eq _ (k := 2) hcard0
  have hminLee : minLeeDist (oneGenQTCode G : Set (Fin 9 → R)) = 12 := by
    rw [hG_eq]
    exact minLeeDist_specialA2_three fVec hcop
  have hminHam :
      Set.hammingMinDist (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 9 ⊕ Fin 9 → F2)) = 12 := by
    rw [hammingMinDist_grayImage_eq_minLeeDist, hminLee]
  exact ⟨hg0, hg1, hg2, hspan0, hcard0, hfinrank, hminLee, hminHam⟩

/-- Witness for the printed typo in Example 3.4 Bullet 2 (`main.tex:215`): the printed polynomial
$g_1 = x^4 + x^3 + x + 1$ differs from $g f_1 = (x + 1)(x^3 + x^2 + 1) = x^4 + x^2 + x + 1$ and
satisfies $(x^3 - 1) \mid g_1$, so $u g_1(\bar{x}) = 0$ in $S_3$. -/
theorem example_3_4_bullet_2_literal_g1_zero :
    (X ^ 3 - 1 : F2[X]) ∣ (X ^ 4 + X ^ 3 + X + 1 : F2[X]) ∧
      uS 3 * f2ToS 3 (X ^ 4 + X ^ 3 + X + 1 : F2[X]) = 0 := by
  have hdvd : (X ^ 3 - 1 : F2[X]) ∣ (X ^ 4 + X ^ 3 + X + 1 : F2[X]) :=
    ⟨X + 1, poly_f2_eq_of_sub_eq_two_mul_local (X + 1) (by ring)⟩
  exact ⟨hdvd, (uS_mul_f2ToS_eq_zero_iff 3 _).mpr hdvd⟩

/-- **Example 4.2 Bullet 1** (Section 4, line 226):
For $n = 3, l = 2$ with $g = X + 1$, $f_0 = X^3 + X + 1$, $f_1 = X^3 + X^2 + 1$, the Special Type
$A_2$ one-generator $(1+u)$-QT code $C$ has $|C| = 4$, minimum Lee distance $8$, and its binary
Gray image $\phi(C) \le \mathbb{F}_2^{12}$ is a $[12, 2, 8]$ linear code over $\mathbb{F}_2$. -/
theorem example_4_2_bullet_1 :
    let g : F2[X] := X + 1
    let fVec : Fin 2 → F2[X] := ![X ^ 3 + X + 1, X ^ 3 + X ^ 2 + 1]
    let G : Fin 2 → S 3 := specialA2Gen 3 g fVec
    g.Monic ∧ g ∣ (X ^ 3 - 1 : F2[X]) ∧
      (∀ i, IsCoprime (fVec i) ((X ^ 3 - 1 : F2[X]) /ₘ g)) ∧
      Nat.card (oneGenQTCode G) = 4 ∧
      Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 2 ∧
      minLeeDist (oneGenQTCode G : Set (Fin 6 → R)) = 8 ∧
      Set.hammingMinDist (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 6 ⊕ Fin 6 → F2)) = 8 := by
  intro g fVec G
  have hg_monic : g.Monic := Polynomial.monic_X_add_C 1
  have hgh : g * (X ^ 2 + X + 1) = (X ^ 3 - 1 : F2[X]) :=
    poly_f2_eq_of_sub_eq_two_mul_local (X ^ 2 + X + 1) (by dsimp [g]; ring)
  have hg_dvd : g ∣ (X ^ 3 - 1 : F2[X]) := ⟨X ^ 2 + X + 1, hgh.symm⟩
  have hh_eq : ((X ^ 3 - 1 : F2[X]) /ₘ g) = X ^ 2 + X + 1 :=
    divByMonic_eq_of_mul_eq_local hg_monic hgh
  have hdeg2 : ((X ^ 3 - 1 : F2[X]) /ₘ g).natDegree = 2 := by
    rw [hh_eq]
    exact natDegree_X_sq_add_X_add_one
  have hcop : ∀ i, IsCoprime (fVec i) ((X ^ 3 - 1 : F2[X]) /ₘ g) := by
    intro i
    rw [hh_eq]
    fin_cases i
    · dsimp [fVec]
      exact ⟨X + 1, X ^ 2,
        poly_f2_eq_of_sub_eq_two_mul_local (X ^ 4 + X ^ 3 + X ^ 2 + X) (by ring)⟩
    · dsimp [fVec]
      exact ⟨X, X ^ 2 + 1,
        poly_f2_eq_of_sub_eq_two_mul_local (X ^ 4 + X ^ 3 + X ^ 2 + X) (by ring)⟩
  have hcard0 := (theorem_4_1_natCard fVec hg_monic hg_dvd hcop).2
  rw [hdeg2] at hcard0
  have hfinrank : Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 2 :=
    TauCeti.finrank_grayImage_eq_of_natCard_eq _ (k := 2) hcard0
  have hminLee : minLeeDist (oneGenQTCode G : Set (Fin 6 → R)) = 8 :=
    minLeeDist_specialA2_three fVec hcop
  have hminHam :
      Set.hammingMinDist (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 6 ⊕ Fin 6 → F2)) = 8 := by
    rw [hammingMinDist_grayImage_eq_minLeeDist, hminLee]
  exact ⟨hg_monic, hg_dvd, hcop, hcard0, hfinrank, hminLee, hminHam⟩

/-- **Example 4.2 Bullet 2** (Section 4, line 227):
For $n = 4, l = 2$ with $g = X + 1$, $f_0 = X^4 + X + 1$, $f_1 = X^2 + X + 1$, the Special Type
$A_2$ one-generator $(1+u)$-QT code $C$ has $|C| = 8$, minimum Lee distance $8$, and its binary
Gray image $\phi(C) \le \mathbb{F}_2^{16}$ is a $[16, 3, 8]$ linear code over $\mathbb{F}_2$. -/
theorem example_4_2_bullet_2 :
    let g : F2[X] := X + 1
    let fVec : Fin 2 → F2[X] := ![X ^ 4 + X + 1, X ^ 2 + X + 1]
    let G : Fin 2 → S 4 := specialA2Gen 4 g fVec
    g.Monic ∧ g ∣ (X ^ 4 - 1 : F2[X]) ∧
      (∀ i, IsCoprime (fVec i) ((X ^ 4 - 1 : F2[X]) /ₘ g)) ∧
      Nat.card (oneGenQTCode G) = 8 ∧
      Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 3 ∧
      minLeeDist (oneGenQTCode G : Set (Fin 8 → R)) = 8 ∧
      Set.hammingMinDist (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 8 ⊕ Fin 8 → F2)) = 8 := by
  intro g fVec G
  have hg_monic : g.Monic := Polynomial.monic_X_add_C 1
  have hgh : g * (X ^ 3 + X ^ 2 + X + 1) = (X ^ 4 - 1 : F2[X]) :=
    poly_f2_eq_of_sub_eq_two_mul_local (X ^ 3 + X ^ 2 + X + 1) (by dsimp [g]; ring)
  have hg_dvd : g ∣ (X ^ 4 - 1 : F2[X]) := ⟨X ^ 3 + X ^ 2 + X + 1, hgh.symm⟩
  have hh_eq : ((X ^ 4 - 1 : F2[X]) /ₘ g) = X ^ 3 + X ^ 2 + X + 1 :=
    divByMonic_eq_of_mul_eq_local hg_monic hgh
  have hdeg3 : ((X ^ 4 - 1 : F2[X]) /ₘ g).natDegree = 3 := by
    rw [hh_eq]
    exact natDegree_X_cubed_add_X_sq_add_X_add_one
  have hcop : ∀ i, IsCoprime (fVec i) ((X ^ 4 - 1 : F2[X]) /ₘ g) := by
    intro i
    rw [hh_eq]
    fin_cases i
    · dsimp [fVec]
      exact ⟨X ^ 2 + X + 1, X ^ 3,
        poly_f2_eq_of_sub_eq_two_mul_local (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) (by ring)⟩
    · dsimp [fVec]
      exact ⟨X, 1,
        poly_f2_eq_of_sub_eq_two_mul_local (X ^ 3 + X ^ 2 + X) (by ring)⟩
  have hcard0 := (theorem_4_1_natCard fVec hg_monic hg_dvd hcop).2
  rw [hdeg3] at hcard0
  have hfinrank : Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 3 :=
    TauCeti.finrank_grayImage_eq_of_natCard_eq _ (k := 3) hcard0
  have hminLee : minLeeDist (oneGenQTCode G : Set (Fin 8 → R)) = 8 := by
    apply le_antisymm
    · let v₀ : Fin 8 → R := (rhoEquiv 4 2).symm G
      have hv₀_mem : v₀ ∈ oneGenQTCode G := by
        rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff, LinearEquiv.apply_symm_apply,
          mem_oneGenQTSubmodule_iff]
        exact ⟨1, one_smul _ _⟩
      have hb0_eq : G 0 = uS 4 * f2ToS 4 (C 0 + C 1 * X + C 1 * X ^ 2 + C 0 * X ^ 3) := by
        dsimp only [G]
        rw [specialA2Gen_apply]
        dsimp only [g, fVec, Matrix.cons_val_zero]
        rw [← sub_eq_zero, ← mul_sub, ← map_sub, uS_mul_f2ToS_eq_zero_iff]
        refine ⟨X + 1, ?_⟩
        simp only [map_zero, map_one, one_mul, zero_add, zero_mul, add_zero]
        exact poly_f2_eq_of_sub_eq_two_mul_local (X + 1) (by ring)
      have hb1_eq : G 1 = uS 4 * f2ToS 4 (C 1 + C 0 * X + C 0 * X ^ 2 + C 1 * X ^ 3) := by
        dsimp only [G]
        rw [specialA2Gen_apply]
        dsimp only [g, fVec, Matrix.cons_val_one, Matrix.head_cons]
        congr 2
        simp only [Fin.isValue, Matrix.cons_val_fin_one, map_one, map_zero, zero_mul, add_zero,
          one_mul]
        exact poly_f2_eq_of_sub_eq_two_mul_local (X ^ 2 + X) (by ring)
      have hb0_wt : TauCeti.leeWeight (qtBlockExtract 4 2 0 v₀) = 4 := by
        rw [qtBlockExtract_rhoEquiv_symm, hb0_eq, leeWeight_uS_cubic_four]
        decide
      have hb1_wt : TauCeti.leeWeight (qtBlockExtract 4 2 1 v₀) = 4 := by
        rw [qtBlockExtract_rhoEquiv_symm, hb1_eq, leeWeight_uS_cubic_four]
        decide
      have hv₀_wt : TauCeti.leeWeight v₀ = 8 := by
        rw [leeWeight_eq_sum_qtBlockExtract, Fin.sum_univ_two, hb0_wt, hb1_wt]
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        rw [h0, TauCeti.leeWeight_zero] at hv₀_wt
        exact absurd hv₀_wt (by decide)
      rw [minLeeDist_eq_sInf_leeDist]
      apply Nat.sInf_le
      refine ⟨v₀, hv₀_mem, 0, Submodule.zero_mem _, hv₀_ne, ?_⟩
      rw [TauCeti.leeDist_def, sub_zero, hv₀_wt]
    · have hbound := theorem_4_1_minLeeDist_bound fVec hg_monic hg_dvd hcop
      rwa [minLeeDist_specialA2ComponentCode_four] at hbound
  have hminHam :
      Set.hammingMinDist (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 8 ⊕ Fin 8 → F2)) = 8 := by
    rw [hammingMinDist_grayImage_eq_minLeeDist, hminLee]
  exact ⟨hg_monic, hg_dvd, hcop, hcard0, hfinrank, hminLee, hminHam⟩

/-- **Example 4.2 Bullet 3** (Section 4, line 228):
For $n = 4, l = 3$ with $g = X + 1$, $f_0 = X^4 + X + 1$, $f_1 = X^2 + X + 1$, $f_2 = X^2$,
the Special Type $A_2$ one-generator $(1+u)$-QT code $C$ has $|C| = 8$, minimum Lee distance $12$,
and its binary Gray image $\phi(C) \le \mathbb{F}_2^{24}$ is a $[24, 3, 12]$ linear code over
$\mathbb{F}_2$. -/
theorem example_4_2_bullet_3 :
    let g : F2[X] := X + 1
    let fVec : Fin 3 → F2[X] := ![X ^ 4 + X + 1, X ^ 2 + X + 1, X ^ 2]
    let G : Fin 3 → S 4 := specialA2Gen 4 g fVec
    g.Monic ∧ g ∣ (X ^ 4 - 1 : F2[X]) ∧
      (∀ i, IsCoprime (fVec i) ((X ^ 4 - 1 : F2[X]) /ₘ g)) ∧
      Nat.card (oneGenQTCode G) = 8 ∧
      Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 3 ∧
      minLeeDist (oneGenQTCode G : Set (Fin 12 → R)) = 12 ∧
      Set.hammingMinDist
        (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 12 ⊕ Fin 12 → F2)) = 12 := by
  intro g fVec G
  have hg_monic : g.Monic := Polynomial.monic_X_add_C 1
  have hgh : g * (X ^ 3 + X ^ 2 + X + 1) = (X ^ 4 - 1 : F2[X]) :=
    poly_f2_eq_of_sub_eq_two_mul_local (X ^ 3 + X ^ 2 + X + 1) (by dsimp [g]; ring)
  have hg_dvd : g ∣ (X ^ 4 - 1 : F2[X]) := ⟨X ^ 3 + X ^ 2 + X + 1, hgh.symm⟩
  have hh_eq : ((X ^ 4 - 1 : F2[X]) /ₘ g) = X ^ 3 + X ^ 2 + X + 1 :=
    divByMonic_eq_of_mul_eq_local hg_monic hgh
  have hdeg3 : ((X ^ 4 - 1 : F2[X]) /ₘ g).natDegree = 3 := by
    rw [hh_eq]
    exact natDegree_X_cubed_add_X_sq_add_X_add_one
  have hcop : ∀ i, IsCoprime (fVec i) ((X ^ 4 - 1 : F2[X]) /ₘ g) := by
    intro i
    rw [hh_eq]
    fin_cases i
    · dsimp [fVec]
      exact ⟨X ^ 2 + X + 1, X ^ 3,
        poly_f2_eq_of_sub_eq_two_mul_local (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X) (by ring)⟩
    · dsimp [fVec]
      exact ⟨X, 1,
        poly_f2_eq_of_sub_eq_two_mul_local (X ^ 3 + X ^ 2 + X) (by ring)⟩
    · dsimp [fVec]
      exact ⟨X ^ 2, X + 1,
        poly_f2_eq_of_sub_eq_two_mul_local (X ^ 4 + X ^ 3 + X ^ 2 + X) (by ring)⟩
  have hcard0 := (theorem_4_1_natCard fVec hg_monic hg_dvd hcop).2
  rw [hdeg3] at hcard0
  have hfinrank : Module.finrank F2 (TauCeti.grayImage (oneGenQTCode G)) = 3 :=
    TauCeti.finrank_grayImage_eq_of_natCard_eq _ (k := 3) hcard0
  have hminLee : minLeeDist (oneGenQTCode G : Set (Fin 12 → R)) = 12 := by
    apply le_antisymm
    · let v₀ : Fin 12 → R := (rhoEquiv 4 3).symm G
      have hv₀_mem : v₀ ∈ oneGenQTCode G := by
        rw [oneGenQTCode_def, mem_qtCodeOfSubmodule_iff, LinearEquiv.apply_symm_apply,
          mem_oneGenQTSubmodule_iff]
        exact ⟨1, one_smul _ _⟩
      have hb0_eq : G 0 = uS 4 * f2ToS 4 (C 0 + C 1 * X + C 1 * X ^ 2 + C 0 * X ^ 3) := by
        dsimp only [G]
        rw [specialA2Gen_apply]
        dsimp only [g, fVec, Matrix.cons_val_zero]
        rw [← sub_eq_zero, ← mul_sub, ← map_sub, uS_mul_f2ToS_eq_zero_iff]
        refine ⟨X + 1, ?_⟩
        simp only [map_zero, map_one, one_mul, zero_add, zero_mul, add_zero]
        exact poly_f2_eq_of_sub_eq_two_mul_local (X + 1) (by ring)
      have hb1_eq : G 1 = uS 4 * f2ToS 4 (C 1 + C 0 * X + C 0 * X ^ 2 + C 1 * X ^ 3) := by
        dsimp only [G]
        rw [specialA2Gen_apply]
        dsimp only [g, fVec, Matrix.cons_val_one]
        change uS 4 * f2ToS 4 ((X + 1) * (X ^ 2 + X + 1)) =
          uS 4 * f2ToS 4 (C 1 + C 0 * X + C 0 * X ^ 2 + C 1 * X ^ 3)
        congr 2
        simp only [map_one, map_zero, zero_mul, add_zero, one_mul]
        exact poly_f2_eq_of_sub_eq_two_mul_local (X ^ 2 + X) (by ring)
      have hb2_eq : G 2 = uS 4 * f2ToS 4 (C 0 + C 0 * X + C 1 * X ^ 2 + C 1 * X ^ 3) := by
        dsimp only [G]
        rw [specialA2Gen_apply]
        dsimp only [g, fVec]
        change uS 4 * f2ToS 4 ((X + 1) * X ^ 2) =
          uS 4 * f2ToS 4 (C 0 + C 0 * X + C 1 * X ^ 2 + C 1 * X ^ 3)
        congr 2
        simp only [map_zero, zero_mul, map_one, one_mul, zero_add]
        ring
      have hb0_wt : TauCeti.leeWeight (qtBlockExtract 4 3 0 v₀) = 4 := by
        rw [qtBlockExtract_rhoEquiv_symm, hb0_eq, leeWeight_uS_cubic_four]
        decide
      have hb1_wt : TauCeti.leeWeight (qtBlockExtract 4 3 1 v₀) = 4 := by
        rw [qtBlockExtract_rhoEquiv_symm, hb1_eq, leeWeight_uS_cubic_four]
        decide
      have hb2_wt : TauCeti.leeWeight (qtBlockExtract 4 3 2 v₀) = 4 := by
        rw [qtBlockExtract_rhoEquiv_symm, hb2_eq, leeWeight_uS_cubic_four]
        decide
      have hv₀_wt : TauCeti.leeWeight v₀ = 12 := by
        rw [leeWeight_eq_sum_qtBlockExtract, Fin.sum_univ_three, hb0_wt, hb1_wt, hb2_wt]
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        rw [h0, TauCeti.leeWeight_zero] at hv₀_wt
        exact absurd hv₀_wt (by decide)
      rw [minLeeDist_eq_sInf_leeDist]
      apply Nat.sInf_le
      refine ⟨v₀, hv₀_mem, 0, Submodule.zero_mem _, hv₀_ne, ?_⟩
      rw [TauCeti.leeDist_def, sub_zero, hv₀_wt]
    · have hbound := theorem_4_1_minLeeDist_bound fVec hg_monic hg_dvd hcop
      rwa [minLeeDist_specialA2ComponentCode_four] at hbound
  have hminHam :
      Set.hammingMinDist
        (TauCeti.grayImage (oneGenQTCode G) : Set (Fin 12 ⊕ Fin 12 → F2)) = 12 := by
    rw [hammingMinDist_grayImage_eq_minLeeDist, hminLee]
  exact ⟨hg_monic, hg_dvd, hcop, hcard0, hfinrank, hminLee, hminHam⟩

end

end Papers.arxiv_1307_0180
