module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eszter Gselmann, "Stability type results concerning the fundamental equation of information of
multiplicative type", arXiv:1307.0666 (v1), https://arxiv.org/abs/1307.0666 (DOI:
10.4064/cm114-1-4). Original paper copyright (c) 2013 Eszter Gselmann, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1307_0666.Stability

/-!
# Stability of Recursive Information Measure Systems (`arXiv:1307.0666v1`)

This module formalizes Theorem 3.2 in Section 3 (`main.tex`, lines 340–500) of Eszter Gselmann's
paper *"Stability type results concerning the fundamental equation of information of multiplicative
type"* (`arXiv:1307.0666v1`): the telescopic stability kernel `systemStabilityKernel`, the repaired
Hyers–Ulam stability theorem for $M$-recursive and $3$-semisymmetric information measure systems on
the open simplices $\Gamma^\circ_{m + 2}$, its unconditional $k = 1$ specialization, the uniform
polynomial-growth bound when $M$ is bounded above, the $\varepsilon = 0$ exact characterization,
and counterexamples documenting the source statement discrepancies.

## Main declarations

- `Papers.arxiv_1307_0666.systemStabilityKernel`,
  `Papers.arxiv_1307_0666.systemStabilityKernel_zero`,
  `Papers.arxiv_1307_0666.systemStabilityKernel_succ`,
  `Papers.arxiv_1307_0666.systemStabilityKernel_nonneg`,
  `Papers.arxiv_1307_0666.systemStabilityKernel_zero_tol`,
  `Papers.arxiv_1307_0666.systemStabilityKernel_le_of_bddAbove`,
  `Papers.arxiv_1307_0666.systemStabilityKernel_eq_sum`: recursive telescopic stability kernel
  and its positivity, zero-tolerance, bounded-$M$, and explicit prefix-sum properties.
- `Papers.arxiv_1307_0666.exists_abs_sub_multEntropyModel_le_of_openWitness`,
  `Papers.arxiv_1307_0666.exists_abs_sub_multEntropyModel_le_one`: repaired system stability
  theorem on $\Gamma^\circ_{m + 2}$ given an interior witness $q^* \in ]0, 1[^k$ with
  $M(q^*) + M(\mathbf{1} - q^*) \neq 1$, and its $k = 1$ specialization under
  `¬ IsAddOnSubsimplex 1 M`.
- `Papers.arxiv_1307_0666.exists_abs_sub_multEntropyModel_le_bddAbove`: uniform linear-in-$m$
  error bound when $M$ is bounded above on $[0, 1]^k$.
- `Papers.arxiv_1307_0666.exists_eq_multEntropyModel_on_openProbSimplexVec_of_exact`,
  `Papers.arxiv_1307_0666.exists_eq_multEntropyModel_on_openProbSimplexVec_one_of_exact`: exact
  ($\varepsilon = 0$) characterization on $\Gamma^\circ_{m + 2}$ for $M$-recursive,
  $3$-semisymmetric information measures.
- `Papers.arxiv_1307_0666.not_thm_system_bound_sq`,
  `Papers.arxiv_1307_0666.not_thm_system_const_one_closed`: counterexamples to the unguarded
  telescopic bound and closed-simplex claim in Theorem 3.2.

## Source correspondence

- Section 3 (`main.tex`, lines 340–500, Theorem 3.2, equations `(19)` and `(20)`):
  `systemStabilityKernel`, `exists_abs_sub_multEntropyModel_le_of_openWitness`,
  `exists_abs_sub_multEntropyModel_le_one`, `exists_abs_sub_multEntropyModel_le_bddAbove`,
  `exists_eq_multEntropyModel_on_openProbSimplexVec_of_exact`.

## Formalization notes

- **Telescopic bound in Theorem 3.2, equation `(20)` (`main.tex`, lines 370 and 473–496)**: The
  source prints the error bound $\sum_{j=2}^{n-1} \varepsilon_j + (1 + (n - 2) M(p_1 + p_2))
  K(p_2)$. In the induction step (lines 483 and 488–495), applying the induction hypothesis to the
  contracted tuple $(p_1 + p_2, p_3, \dots, p_{n+1})$ yields $M(p_1 + p_2 + p_3)$ and $K(p_3)$,
  while the two-outcome term yields $M(p_1 + p_2) K(p_2 / (p_1 + p_2))$, not
  $(1 + (n - 2) M(p_1 + p_2)) K(p_2)$ and $M(p_1 + p_2) K(p_2)$. For $k = 1$, $M(x) = x^2$,
  $\varepsilon_1 = 1$ with $\varepsilon_j = 0$ ($j \ge 2$), and $I_n$ defined recursively from
  $I_2 \equiv 1$, the true deviation on uniform distributions grows linearly in $n$ while the
  printed bound stays bounded (`not_thm_system_bound_sq`). Replacing that term by
  `systemStabilityKernel` gives the sharp valid bound
  (`exists_abs_sub_multEntropyModel_le_of_openWitness`).
- **Closed vs. open simplex (`main.tex`, lines 360–375)**: For $k = 1$, $M \equiv 1$, and
  $\varepsilon \equiv 0$, the support-size measure
  $I_n(p) = |\{i \mid p_i > 0\}| - 1$ (on $\Gamma_n$) is exactly $1$-recursive and
  $3$-semisymmetric on all of $\Gamma_n$, yet takes distinct values $0$ at $(1, 0)$ and $1$ at
  $(1/2, 1/2)$, so it cannot be approximated by `multEntropyModel c d 1` on closed $\Gamma_2$
  (`not_thm_system_const_one_closed`). Restricting the conclusion to $\Gamma^\circ_{m + 2}$
  yields the valid theorem.
- **Sign and typographical notes in the proof (`main.tex`, lines 357, 406, 418, 443–465,
  475–498)**: Line 447 writes $d = b - a$ and line 465 writes $+ d (M(p_1) - 1)$ in $J_n$, whereas
  line 367 uses $- d (M(p_1) - 1)$ (corresponding to $d = a - b$); lines 357, 406, 418, 443, 452,
  458, 475–476, 483, 491, and 498 also contain minor index/sign/argument slips.
- **Interior witness (`main.tex`, lines 361 and 424–425)**: Inherited from Theorem 3.1
  (`Stability.lean`), an interior witness $q^* \in ]0, 1[^k$ with
  $M(q^*) + M(\mathbf{1} - q^*) \neq 1$ is made explicit in general dimension $k$ and derived from
  `¬ IsAddOnSubsimplex 1 M` when $k = 1$.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1307_0666

/-! ### Telescopic Stability Kernel -/

/-- Recursive telescopic stability kernel accumulating the contracted and normalized two-outcome
error terms `stabilityBoundK` along an $(m + 2)$-tuple of probability vectors. -/
@[nolint defsWithUnderscore]
def systemStabilityKernel (k : ℕ) (M : (Fin k → ℝ) → ℝ) (tol : ℝ) (qstar : Fin k → ℝ) :
    ∀ m : ℕ, (Fin (m + 2) → Fin k → ℝ) → ℝ
  | 0, p => stabilityBoundK k M tol qstar (p 1)
  | m + 1, p =>
      systemStabilityKernel k M tol qstar m (contractFirstTwoVec p) +
        M (p 0 + p 1) * stabilityBoundK k M tol qstar (fun j ↦ p 1 j / (p 0 j + p 1 j))

lemma systemStabilityKernel_zero_def (k : ℕ) (M : (Fin k → ℝ) → ℝ) (tol : ℝ)
    (qstar : Fin k → ℝ) :
    systemStabilityKernel k M tol qstar 0 = fun p ↦ stabilityBoundK k M tol qstar (p 1) := by
  rfl

lemma systemStabilityKernel_succ_def (k : ℕ) (M : (Fin k → ℝ) → ℝ) (tol : ℝ)
    (qstar : Fin k → ℝ) (m : ℕ) :
    systemStabilityKernel k M tol qstar (m + 1) = fun p ↦
      systemStabilityKernel k M tol qstar m (contractFirstTwoVec p) +
        M (p 0 + p 1) * stabilityBoundK k M tol qstar (fun j ↦ p 1 j / (p 0 j + p 1 j)) := by
  rfl

@[simp, grind =]
lemma systemStabilityKernel_zero (k : ℕ) (M : (Fin k → ℝ) → ℝ) (tol : ℝ)
    (qstar : Fin k → ℝ) (p : Fin 2 → Fin k → ℝ) :
    systemStabilityKernel k M tol qstar 0 p = stabilityBoundK k M tol qstar (p 1) := by
  rfl

@[simp, grind =]
lemma systemStabilityKernel_succ (k : ℕ) (M : (Fin k → ℝ) → ℝ) (tol : ℝ)
    (qstar : Fin k → ℝ) (m : ℕ) (p : Fin (m + 3) → Fin k → ℝ) :
    systemStabilityKernel k M tol qstar (m + 1) p =
      systemStabilityKernel k M tol qstar m (contractFirstTwoVec p) +
        M (p 0 + p 1) * stabilityBoundK k M tol qstar (fun j ↦ p 1 j / (p 0 j + p 1 j)) := by
  rfl

private lemma add_first_two_mem_unitBoxVec {k m : ℕ} {p : Fin (m + 3) → Fin k → ℝ}
    (hp : p ∈ probSimplexVec k (m + 3)) :
    p 0 + p 1 ∈ unitBoxVec k := by
  simpa only [contractFirstTwoVec_zero] using
    mem_probSimplexVec_unitBoxVec (contractFirstTwoVec_mem_probSimplexVec hp) 0

private lemma normalizeFirstTwoVec_one_mem_unitBoxVec {k m : ℕ} {p : Fin (m + 3) → Fin k → ℝ}
    (hp : p ∈ probSimplexVec k (m + 3)) :
    (fun j ↦ p 1 j / (p 0 j + p 1 j)) ∈ unitBoxVec k :=
  div_mem_unitBoxVec_of_le (fun j ↦ hp.1 1 j) (fun j ↦ le_add_of_nonneg_left (hp.1 0 j))

/-- For a nonnegative tolerance, multiplicative $M$ on $[0, 1]^k$, $q^* \in [0, 1]^k$, and
$p \in \Gamma_{m + 2}$, `systemStabilityKernel` is nonnegative. -/
theorem systemStabilityKernel_nonneg {k : ℕ} {M : (Fin k → ℝ) → ℝ} {tol : ℝ}
    {qstar : Fin k → ℝ} (htol : 0 ≤ tol) (hM : IsMultOnBox k M) (hq : qstar ∈ unitBoxVec k) :
    ∀ (m : ℕ) ⦃p : Fin (m + 2) → Fin k → ℝ⦄, p ∈ probSimplexVec k (m + 2) →
      0 ≤ systemStabilityKernel k M tol qstar m p
  | 0, p, hp =>
      stabilityBoundK_nonneg htol hM hq (mem_probSimplexVec_unitBoxVec hp 1)
  | m + 1, p, hp => by
      rw [systemStabilityKernel_succ]
      have hrec := systemStabilityKernel_nonneg htol hM hq m
        (contractFirstTwoVec_mem_probSimplexVec hp)
      have hM_nn : 0 ≤ M (p 0 + p 1) := hM.nonneg (add_first_two_mem_unitBoxVec hp)
      have hK_nn : 0 ≤ stabilityBoundK k M tol qstar (fun j ↦ p 1 j / (p 0 j + p 1 j)) :=
        stabilityBoundK_nonneg htol hM hq (normalizeFirstTwoVec_one_mem_unitBoxVec hp)
      exact add_nonneg hrec (mul_nonneg hM_nn hK_nn)

/-- When the tolerance is $0$, `systemStabilityKernel` vanishes identically. -/
theorem systemStabilityKernel_zero_tol (k : ℕ) (M : (Fin k → ℝ) → ℝ) (qstar : Fin k → ℝ) :
    ∀ (m : ℕ) (p : Fin (m + 2) → Fin k → ℝ), systemStabilityKernel k M 0 qstar m p = 0
  | 0, p => by simp
  | m + 1, p => by
      rw [systemStabilityKernel_succ, systemStabilityKernel_zero_tol k M qstar m,
        stabilityBoundK_zero, mul_zero, add_zero]

/-- Upper bound on `systemStabilityKernel` when $M$ is bounded above by $B$ on $[0, 1]^k$. -/
theorem systemStabilityKernel_le_of_bddAbove {k : ℕ} {M : (Fin k → ℝ) → ℝ} {tol B : ℝ}
    {qstar : Fin k → ℝ} (htol : 0 ≤ tol) (hM : IsMultOnBox k M)
    (hB : ∀ x ∈ unitBoxVec k, M x ≤ B) (hq : qstar ∈ unitBoxVec k) :
    ∀ (m : ℕ) ⦃p : Fin (m + 2) → Fin k → ℝ⦄, p ∈ probSimplexVec k (m + 2) →
      systemStabilityKernel k M tol qstar m p ≤
        (1 + (m : ℝ) * B) * ((4 * tol + 3 * B * tol) / |M qstar + M (1 - qstar) - 1|) := by
  let C : ℝ := (4 * tol + 3 * B * tol) / |M qstar + M (1 - qstar) - 1|
  have hK_le : ∀ {x : Fin k → ℝ}, x ∈ unitBoxVec k →
      stabilityBoundK k M tol qstar x ≤ C := by
    intro x hx
    have h1xq : 1 - x * qstar ∈ unitBoxVec k :=
      one_sub_mem_unitBoxVec_iff.mpr (mul_mem_unitBoxVec hx hq)
    have hMx : M (1 - x * qstar) ≤ B := hB (1 - x * qstar) h1xq
    rw [stabilityBoundK_apply]
    exact div_le_div_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have hC_nn : 0 ≤ C := by
    have h0 : 0 ≤ M 0 := hM.nonneg zero_mem_unitBoxVec
    have hB_nn : 0 ≤ B := h0.trans (hB 0 zero_mem_unitBoxVec)
    exact div_nonneg (by positivity) (abs_nonneg _)
  intro m
  induction m with
  | zero =>
      intro p hp
      rw [systemStabilityKernel_zero]
      have h := hK_le (mem_probSimplexVec_unitBoxVec hp 1)
      simpa using h
  | succ m ih =>
      intro p hp
      rw [systemStabilityKernel_succ]
      have h1 := ih (contractFirstTwoVec_mem_probSimplexVec hp)
      have hp01_box : p 0 + p 1 ∈ unitBoxVec k := add_first_two_mem_unitBoxVec hp
      have hnorm_box : (fun j ↦ p 1 j / (p 0 j + p 1 j)) ∈ unitBoxVec k :=
        normalizeFirstTwoVec_one_mem_unitBoxVec hp
      have hM_nn : 0 ≤ M (p 0 + p 1) := hM.nonneg hp01_box
      have hM_le : M (p 0 + p 1) ≤ B := hB (p 0 + p 1) hp01_box
      have hK_nn : 0 ≤ stabilityBoundK k M tol qstar (fun j ↦ p 1 j / (p 0 j + p 1 j)) :=
        stabilityBoundK_nonneg htol hM hq hnorm_box
      have hK2 := hK_le hnorm_box
      have hmul : M (p 0 + p 1) * stabilityBoundK k M tol qstar (fun j ↦ p 1 j / (p 0 j + p 1 j)) ≤
          B * C :=
        mul_le_mul hM_le hK2 hK_nn (hM_nn.trans hM_le)
      have hsum : (1 + ((m : ℝ)) * B) * C + B * C = (1 + ((m + 1 : ℕ) : ℝ) * B) * C := by
        push_cast
        ring
      linarith

/-- Explicit closed-form prefix-sum identity for `systemStabilityKernel`:
$\sum_{r = 0}^{m - 1} M(p_0 + \dots + p_{r + 1})\,
K\bigl(p_{r + 1} / (p_0 + \dots + p_{r + 1})\bigr) + K(p_{m + 1})$. -/
theorem systemStabilityKernel_eq_sum (k : ℕ) (M : (Fin k → ℝ) → ℝ) (tol : ℝ)
    (qstar : Fin k → ℝ) :
    ∀ (m : ℕ) (p : Fin (m + 2) → Fin k → ℝ),
      systemStabilityKernel k M tol qstar m p =
        (∑ r : Fin m,
          let s := ∑ i : Fin (r.val + 2), p (Fin.castLE (by omega) i)
          M s * stabilityBoundK k M tol qstar (fun j ↦ p r.succ.castSucc j / s j)) +
        stabilityBoundK k M tol qstar (p (Fin.last (m + 1)))
  | 0, p => by
      simp [Fin.last]
  | m + 1, p => by
      have ih := systemStabilityKernel_eq_sum k M tol qstar m (contractFirstTwoVec p)
      rw [systemStabilityKernel_succ, ih, Fin.sum_univ_succ]
      have hlast : contractFirstTwoVec p (Fin.last (m + 1)) = p (Fin.last (m + 2)) := by
        rw [contractFirstTwoVec_def]
        rfl
      have hterm :
          ∑ r : Fin m,
            (let s := ∑ i : Fin (r.val + 2), contractFirstTwoVec p (Fin.castLE (by omega) i)
            M s * stabilityBoundK k M tol qstar
              (fun j ↦ contractFirstTwoVec p r.succ.castSucc j / s j)) =
          ∑ r : Fin m,
            (let s := ∑ i : Fin (r.succ.val + 2), p (Fin.castLE (by omega) i)
            M s * stabilityBoundK k M tol qstar
              (fun j ↦ p r.succ.succ.castSucc j / s j)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hs :
            (∑ i : Fin (r.val + 2), contractFirstTwoVec p (Fin.castLE (by omega) i)) =
              ∑ i : Fin (r.succ.val + 2), p (Fin.castLE (by omega) i) := by
          conv_lhs => rw [Fin.sum_univ_succ]
          conv_rhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.castLE_zero, contractFirstTwoVec_zero, Fin.val_succ, add_assoc]
          congr 1
          rw [contractFirstTwoVec_def]
          rfl
        have hp_succ : contractFirstTwoVec p r.succ.castSucc = p r.succ.succ.castSucc := by
          rw [contractFirstTwoVec_def]
          rfl
        simp only [hs, hp_succ]
      have h1_eq : (Fin.succ (0 : Fin (m + 1))).castSucc = (1 : Fin (m + 3)) := by
        ext
        simp
      have hsum_0 :
          (∑ i : Fin ((0 : Fin (m + 1)).val + 2), p (Fin.castLE (by omega) i)) = p 0 + p 1 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hempty : ∀ i : Fin (0 : Fin (m + 1)).val, False := fun i ↦ by
          have hi := i.isLt
          simp at hi
        rw [Finset.sum_eq_zero (fun i _ ↦ False.elim (hempty i)), add_zero]
        rfl
      simp only [hlast, h1_eq, hsum_0]
      rw [hterm]
      have hdiv_eq : (fun j ↦ p 1 j / (p 0 j + p 1 j)) = (fun j ↦ p 1 j / (p 0 + p 1) j) := rfl
      rw [hdiv_eq]
      ring

/-! ### Repaired System Stability Theorem and Corollaries -/

private lemma vecCons_one_sub_eq_of_mem_openProbSimplexVec {k : ℕ} {p : Fin 2 → Fin k → ℝ}
    (hp : p ∈ openProbSimplexVec k 2) :
    ![1 - p 1, p 1] = p := by
  funext i
  fin_cases i
  · have hsum : p 0 + p 1 = 1 := by
      simpa only [Fin.sum_univ_two] using hp.2
    funext j
    have hj := congr_fun hsum j
    change 1 - p 1 j = p 0 j
    simp only [Pi.add_apply, Pi.one_apply] at hj
    linarith
  · rfl

/-- **Theorem 3.2** (`main.tex:340-376`, Eqs. (19)–(20)): repaired system
stability theorem on $\Gamma^\circ_{m + 2}$. If $M$ is multiplicative on $[0, 1]^k$,
$q^* \in ]0, 1[^k$ satisfies $M(q^*) + M(\mathbf{1} - q^*) \neq 1$, and $I_n$ satisfies
$\varepsilon_{n - 1}$-approximate $M$-recursivity on $\Gamma_n$ ($n \ge 3$) and
$\varepsilon_1$-approximate $3$-semisymmetry on $\Gamma_3$, then there exist $c, d \in \mathbb{R}$
such that for all $m \in \mathbb{N}$ and $p \in \Gamma^\circ_{m + 2}$,
$\lvert I_{m + 2}(p) - \mathrm{multEntropyModel}\; c\; d\; M\; (m + 2)\; p \rvert \le
\sum_{j = 2}^{m + 1} \varepsilon_j + \mathrm{systemStabilityKernel}\; k\; M\;
(\varepsilon_1 + 2 \varepsilon_2)\; q^*\; m\; p$. -/
theorem exists_abs_sub_multEntropyModel_le_of_openWitness
    {k : ℕ} {M : (Fin k → ℝ) → ℝ} {I : ∀ n, (Fin n → Fin k → ℝ) → ℝ} {ε : ℕ → ℝ}
    (hM : IsMultOnBox k M) {qstar : Fin k → ℝ} (hq : qstar ∈ openUnitBoxVec k)
    (hq_ne : M qstar + M (1 - qstar) ≠ 1)
    (hrec : ∀ m : ℕ, ∀ ⦃p : Fin (m + 3) → Fin k → ℝ⦄, p ∈ probSimplexVec k (m + 3) →
      |I (m + 3) p - I (m + 2) (contractFirstTwoVec p) -
        M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)| ≤ ε (m + 2))
    (hsym : ∀ ⦃p : Fin 3 → Fin k → ℝ⦄, p ∈ probSimplexVec k 3 →
      |I 3 p - I 3 (swapSecondThirdVec p)| ≤ ε 1) :
    ∃ c d : ℝ, ∀ m : ℕ, ∀ ⦃p : Fin (m + 2) → Fin k → ℝ⦄, p ∈ openProbSimplexVec k (m + 2) →
      |I (m + 2) p - multEntropyModel c d M (m + 2) p| ≤
        ∑ j ∈ Finset.Ico 2 (m + 2), ε j + systemStabilityKernel k M (ε 1 + 2 * ε 2) qstar m p := by
  have hf_approx :
      IsApproxMultInfoSolution k M (ε 1 + 2 * ε 2) (fun x ↦ I 2 ![1 - x, x]) :=
    isApproxMultInfoSolution_of_approx_recursivity (fun p hp ↦ hrec 0 hp) (fun p hp ↦ hsym hp)
  obtain ⟨a, b, hab⟩ :=
    exists_abs_sub_multInfoModel_le_of_openWitness hM hq hq_ne hf_approx
  let c : ℝ := a
  let d : ℝ := a - b
  refine ⟨c, d, ?_⟩
  have hbase : ∀ ⦃p : Fin 2 → Fin k → ℝ⦄, p ∈ openProbSimplexVec k 2 →
      |I 2 p - multEntropyModel c d M 2 p| ≤
        stabilityBoundK k M (ε 1 + 2 * ε 2) qstar (p 1) := by
    intro p hp
    have hp1_open : p 1 ∈ openUnitBoxVec k := fun j ↦ hp.1 1 j
    have hp_eq : ![1 - p 1, p 1] = p := vecCons_one_sub_eq_of_mem_openProbSimplexVec hp
    have hbound := hab hp1_open
    rw [hp_eq, ← multEntropyModel_two_vecCons_one_sub a b M (p 1), hp_eq] at hbound
    exact hbound
  intro m
  induction m with
  | zero =>
      intro p hp
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add, systemStabilityKernel_zero]
      exact hbase hp
  | succ m ih =>
      intro p hp
      have hp_closed : p ∈ probSimplexVec k (m + 3) :=
        openProbSimplexVec_subset_probSimplexVec k (m + 3) hp
      have hc_open : contractFirstTwoVec p ∈ openProbSimplexVec k (m + 2) :=
        contractFirstTwoVec_mem_openProbSimplexVec hp
      have hn_open : normalizeFirstTwoVec p ∈ openProbSimplexVec k 2 :=
        normalizeFirstTwoVec_mem_openProbSimplexVec hp
      have hJ_rec := isMRecursiveVec_multEntropyModel c d hM m hp_closed
      have hI_err := hrec m hp_closed
      have hC_err := ih hc_open
      have hN_err := hbase hn_open
      have hM_nn : 0 ≤ M (p 0 + p 1) := hM.nonneg (add_first_two_mem_unitBoxVec hp_closed)
      have hmul_err :
          |M (p 0 + p 1) * (I 2 (normalizeFirstTwoVec p) -
            multEntropyModel c d M 2 (normalizeFirstTwoVec p))| ≤
            M (p 0 + p 1) * stabilityBoundK k M (ε 1 + 2 * ε 2) qstar
              (normalizeFirstTwoVec p 1) := by
        rw [abs_mul, abs_of_nonneg hM_nn]
        exact mul_le_mul_of_nonneg_left hN_err hM_nn
      have hsplit :
          I (m + 3) p - multEntropyModel c d M (m + 3) p =
            (I (m + 3) p - I (m + 2) (contractFirstTwoVec p) -
              M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)) +
            (I (m + 2) (contractFirstTwoVec p) -
              multEntropyModel c d M (m + 2) (contractFirstTwoVec p)) +
            M (p 0 + p 1) * (I 2 (normalizeFirstTwoVec p) -
              multEntropyModel c d M 2 (normalizeFirstTwoVec p)) := by
        rw [hJ_rec]
        ring
      have htri1 := abs_add_le
        ((I (m + 3) p - I (m + 2) (contractFirstTwoVec p) -
          M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)) +
          (I (m + 2) (contractFirstTwoVec p) -
            multEntropyModel c d M (m + 2) (contractFirstTwoVec p)))
        (M (p 0 + p 1) * (I 2 (normalizeFirstTwoVec p) -
          multEntropyModel c d M 2 (normalizeFirstTwoVec p)))
      have htri2 := abs_add_le
        (I (m + 3) p - I (m + 2) (contractFirstTwoVec p) -
          M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p))
        (I (m + 2) (contractFirstTwoVec p) -
          multEntropyModel c d M (m + 2) (contractFirstTwoVec p))
      have hico : ∑ j ∈ Finset.Ico 2 (m + 3), ε j =
          ∑ j ∈ Finset.Ico 2 (m + 2), ε j + ε (m + 2) :=
        Finset.sum_Ico_succ_top (by omega) ε
      have hnorm1 : normalizeFirstTwoVec p 1 = fun j ↦ p 1 j / (p 0 j + p 1 j) := by
        funext j
        exact normalizeFirstTwoVec_one p j
      rw [hnorm1] at hmul_err
      rw [hsplit]
      have hbound :
          |(I (m + 3) p - I (m + 2) (contractFirstTwoVec p) -
              M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)) +
            (I (m + 2) (contractFirstTwoVec p) -
              multEntropyModel c d M (m + 2) (contractFirstTwoVec p)) +
            M (p 0 + p 1) * (I 2 (normalizeFirstTwoVec p) -
              multEntropyModel c d M 2 (normalizeFirstTwoVec p))| ≤
            ε (m + 2) + (∑ j ∈ Finset.Ico 2 (m + 2), ε j +
              systemStabilityKernel k M (ε 1 + 2 * ε 2) qstar m (contractFirstTwoVec p)) +
              M (p 0 + p 1) * stabilityBoundK k M (ε 1 + 2 * ε 2) qstar
                (fun j ↦ p 1 j / (p 0 j + p 1 j)) :=
        htri1.trans (add_le_add (htri2.trans (add_le_add hI_err hC_err)) hmul_err)
      rw [hico, systemStabilityKernel_succ]
      linarith

/-- **Theorem 3.2** (1D specialization, `main.tex:340-376`, Eqs. (19)–(20)): for $k = 1$, if $M$ is
multiplicative on $[0, 1]^1$ and not additive on $D_1$,
and $I_n$ satisfies $\varepsilon_{n - 1}$-approximate $M$-recursivity on $\Gamma_n$ ($n \ge 3$) and
$\varepsilon_1$-approximate $3$-semisymmetry on $\Gamma_3$, then there exist an interior witness
$q^* \in ]0, 1[^1$ with $M(q^*) + M(\mathbf{1} - q^*) \neq 1$ and scalars $c, d \in \mathbb{R}$
satisfying the telescopic stability bound on $\Gamma^\circ_{m + 2}$. -/
theorem exists_abs_sub_multEntropyModel_le_one
    {M : (Fin 1 → ℝ) → ℝ} {I : ∀ n, (Fin n → Fin 1 → ℝ) → ℝ} {ε : ℕ → ℝ}
    (hM : IsMultOnBox 1 M) (hnot : ¬ IsAddOnSubsimplex 1 M)
    (hrec : ∀ m : ℕ, ∀ ⦃p : Fin (m + 3) → Fin 1 → ℝ⦄, p ∈ probSimplexVec 1 (m + 3) →
      |I (m + 3) p - I (m + 2) (contractFirstTwoVec p) -
        M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)| ≤ ε (m + 2))
    (hsym : ∀ ⦃p : Fin 3 → Fin 1 → ℝ⦄, p ∈ probSimplexVec 1 3 →
      |I 3 p - I 3 (swapSecondThirdVec p)| ≤ ε 1) :
    ∃ qstar ∈ openUnitBoxVec 1, M qstar + M (1 - qstar) ≠ 1 ∧
      ∃ c d : ℝ, ∀ m : ℕ, ∀ ⦃p : Fin (m + 2) → Fin 1 → ℝ⦄, p ∈ openProbSimplexVec 1 (m + 2) →
        |I (m + 2) p - multEntropyModel c d M (m + 2) p| ≤
          ∑ j ∈ Finset.Ico 2 (m + 2), ε j +
            systemStabilityKernel 1 M (ε 1 + 2 * ε 2) qstar m p := by
  obtain ⟨qstar, hq, hq_ne⟩ := exists_open_add_one_sub_ne_one_of_not_isAddOnSubsimplex_one hM hnot
  exact ⟨qstar, hq, hq_ne, exists_abs_sub_multEntropyModel_le_of_openWitness hM hq hq_ne hrec hsym⟩

/-- **Uniform system stability bound for bounded multiplicative functions**: under the hypotheses of
`exists_abs_sub_multEntropyModel_le_of_openWitness` together with $M(x) \le B$ on $[0, 1]^k$,
the telescopic kernel term is bounded by
$(1 + m B)\, (4 (\varepsilon_1 + 2\varepsilon_2) + 3 B (\varepsilon_1 + 2\varepsilon_2)) /
\lvert M(q^*) + M(\mathbf{1} - q^*) - 1 \rvert$. -/
theorem exists_abs_sub_multEntropyModel_le_bddAbove
    {k : ℕ} {M : (Fin k → ℝ) → ℝ} {I : ∀ n, (Fin n → Fin k → ℝ) → ℝ} {ε : ℕ → ℝ} {B : ℝ}
    (hM : IsMultOnBox k M) (hB : ∀ x ∈ unitBoxVec k, M x ≤ B)
    {qstar : Fin k → ℝ} (hq : qstar ∈ openUnitBoxVec k) (hq_ne : M qstar + M (1 - qstar) ≠ 1)
    (hrec : ∀ m : ℕ, ∀ ⦃p : Fin (m + 3) → Fin k → ℝ⦄, p ∈ probSimplexVec k (m + 3) →
      |I (m + 3) p - I (m + 2) (contractFirstTwoVec p) -
        M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)| ≤ ε (m + 2))
    (hsym : ∀ ⦃p : Fin 3 → Fin k → ℝ⦄, p ∈ probSimplexVec k 3 →
      |I 3 p - I 3 (swapSecondThirdVec p)| ≤ ε 1) :
    ∃ c d : ℝ, ∀ m : ℕ, ∀ ⦃p : Fin (m + 2) → Fin k → ℝ⦄, p ∈ openProbSimplexVec k (m + 2) →
      |I (m + 2) p - multEntropyModel c d M (m + 2) p| ≤
        ∑ j ∈ Finset.Ico 2 (m + 2), ε j +
          (1 + (m : ℝ) * B) *
            ((4 * (ε 1 + 2 * ε 2) + 3 * B * (ε 1 + 2 * ε 2)) /
              |M qstar + M (1 - qstar) - 1|) := by
  have htol : 0 ≤ ε 1 + 2 * ε 2 :=
    (isApproxMultInfoSolution_of_approx_recursivity
      (fun p hp ↦ hrec 0 hp) (fun p hp ↦ hsym hp)).nonneg
  obtain ⟨c, d, hcd⟩ :=
    exists_abs_sub_multEntropyModel_le_of_openWitness hM hq hq_ne hrec hsym
  refine ⟨c, d, fun m p hp ↦ (hcd m hp).trans ?_⟩
  have hk := systemStabilityKernel_le_of_bddAbove htol hM hB
    (openUnitBoxVec_subset_unitBoxVec k hq) m
    (openProbSimplexVec_subset_probSimplexVec k (m + 2) hp)
  linarith

/-- **Exact system characterization ($\varepsilon = 0$) on $\Gamma^\circ_{m + 2}$**: if $M$ is
multiplicative on $[0, 1]^k$, $q^* \in ]0, 1[^k$ satisfies $M(q^*) + M(\mathbf{1} - q^*) \neq 1$,
and $I_n$ is $M$-recursive and $3$-semisymmetric, then there exist $c, d \in \mathbb{R}$ such that
$I_{m + 2}(p) = \mathrm{multEntropyModel}\; c\; d\; M\; (m + 2)\; p$ for all $m \in \mathbb{N}$
and $p \in \Gamma^\circ_{m + 2}$. -/
theorem exists_eq_multEntropyModel_on_openProbSimplexVec_of_exact
    {k : ℕ} {M : (Fin k → ℝ) → ℝ} {I : ∀ n, (Fin n → Fin k → ℝ) → ℝ}
    (hM : IsMultOnBox k M) {qstar : Fin k → ℝ} (hq : qstar ∈ openUnitBoxVec k)
    (hq_ne : M qstar + M (1 - qstar) ≠ 1)
    (hrec : IsMRecursiveVec k M I) (hsym : IsThreeSemiSymmetricVec k I) :
    ∃ c d : ℝ, ∀ m : ℕ, ∀ ⦃p : Fin (m + 2) → Fin k → ℝ⦄, p ∈ openProbSimplexVec k (m + 2) →
      I (m + 2) p = multEntropyModel c d M (m + 2) p := by
  have hrec0 : ∀ m : ℕ, ∀ ⦃p : Fin (m + 3) → Fin k → ℝ⦄, p ∈ probSimplexVec k (m + 3) →
      |I (m + 3) p - I (m + 2) (contractFirstTwoVec p) -
        M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)| ≤ (0 : ℝ) := by
    intro m p hp
    rw [hrec m hp]
    simp
  have hsym0 : ∀ ⦃p : Fin 3 → Fin k → ℝ⦄, p ∈ probSimplexVec k 3 →
      |I 3 p - I 3 (swapSecondThirdVec p)| ≤ (0 : ℝ) := by
    intro p hp
    rw [hsym hp]
    simp
  obtain ⟨c, d, hcd⟩ :=
    exists_abs_sub_multEntropyModel_le_of_openWitness (ε := fun _ ↦ 0) hM hq hq_ne hrec0 hsym0
  refine ⟨c, d, fun m p hp ↦ ?_⟩
  have hle := hcd m hp
  simp only [Finset.sum_const_zero, mul_zero, add_zero, systemStabilityKernel_zero_tol,
    abs_nonpos_iff, sub_eq_zero] at hle
  exact hle

/-- **One-dimensional exact system characterization on $\Gamma^\circ_{m + 2}$**: for $k = 1$,
if $M$ is multiplicative on $[0, 1]^1$ and not additive on $D_1$, then every $M$-recursive,
$3$-semisymmetric information measure agrees with `multEntropyModel c d M` on every open simplex
$\Gamma^\circ_{m + 2}$. -/
theorem exists_eq_multEntropyModel_on_openProbSimplexVec_one_of_exact
    {M : (Fin 1 → ℝ) → ℝ} {I : ∀ n, (Fin n → Fin 1 → ℝ) → ℝ}
    (hM : IsMultOnBox 1 M) (hnot : ¬ IsAddOnSubsimplex 1 M)
    (hrec : IsMRecursiveVec 1 M I) (hsym : IsThreeSemiSymmetricVec 1 I) :
    ∃ c d : ℝ, ∀ m : ℕ, ∀ ⦃p : Fin (m + 2) → Fin 1 → ℝ⦄, p ∈ openProbSimplexVec 1 (m + 2) →
      I (m + 2) p = multEntropyModel c d M (m + 2) p := by
  obtain ⟨qstar, hq, hq_ne⟩ := exists_open_add_one_sub_ne_one_of_not_isAddOnSubsimplex_one hM hnot
  exact exists_eq_multEntropyModel_on_openProbSimplexVec_of_exact hM hq hq_ne hrec hsym

/-! ### Counterexamples to Unguarded Source Statements -/

private def sqCounterMeasureAux : ∀ m, (Fin (m + 2) → Fin 1 → ℝ) → ℝ
  | 0, _ => 1
  | m + 1, p =>
      sqCounterMeasureAux m (contractFirstTwoVec p) +
        (p 0 0 + p 1 0) ^ 2 * sqCounterMeasureAux 0 (normalizeFirstTwoVec p)

private def sqCounterMeasure : ∀ n, (Fin n → Fin 1 → ℝ) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, p => sqCounterMeasureAux m p

private lemma sqCounterMeasure_two (p : Fin 2 → Fin 1 → ℝ) :
    sqCounterMeasure 2 p = 1 := by
  simp [sqCounterMeasure, sqCounterMeasureAux]

private lemma sqCounterMeasure_succ (m : ℕ) (p : Fin (m + 3) → Fin 1 → ℝ) :
    sqCounterMeasure (m + 3) p =
      sqCounterMeasure (m + 2) (contractFirstTwoVec p) + (p 0 0 + p 1 0) ^ 2 := by
  simp only [sqCounterMeasure, sqCounterMeasureAux]
  ring

private lemma sqCounterMeasure_const_tail (a b : ℝ) :
    ∀ m : ℕ,
      sqCounterMeasure (m + 2) (Fin.cons (fun _ ↦ a) (fun _ ↦ fun _ ↦ b)) =
        1 + ∑ j : Fin m, (a + ((j : ℕ) + 1 : ℝ) * b) ^ 2
  | 0 => by simp [sqCounterMeasure_two]
  | m + 1 => by
      let q : Fin (m + 3) → Fin 1 → ℝ :=
        Fin.cons (fun _ ↦ a) (fun _ : Fin (m + 2) ↦ fun _ : Fin 1 ↦ b)
      have hcon : contractFirstTwoVec q = Fin.cons (fun _ ↦ a + b) (fun _ ↦ fun _ ↦ b) := by
        rw [contractFirstTwoVec_def]
        funext i j
        refine Fin.cases rfl (fun i' ↦ rfl) i
      change sqCounterMeasure (m + 3) q = _
      rw [sqCounterMeasure_succ, hcon, sqCounterMeasure_const_tail (a + b) b m]
      have h0 : q 0 0 + q 1 0 = a + b := rfl
      rw [h0, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hcongr :
          ∑ j : Fin m, (a + b + ((j : ℕ) + 1 : ℝ) * b) ^ 2 =
            ∑ j : Fin m, (a + (((j : ℕ) : ℝ) + 1 + 1) * b) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hcongr]
      ring

private lemma sqCounterMeasure_uniform_ge (N : ℕ) :
    1 + (N : ℝ) / 4 ≤
      sqCounterMeasure (2 * N + 2)
        (fun _ : Fin (2 * N + 2) ↦ fun _ : Fin 1 ↦ (1 : ℝ) / (2 * N + 2)) := by
  let u : ℝ := (1 : ℝ) / (2 * N + 2)
  have hcons :
      (fun _ : Fin (2 * N + 2) ↦ fun _ : Fin 1 ↦ u) =
        Fin.cons (fun _ ↦ u) (fun _ : Fin (2 * N + 1) ↦ fun _ : Fin 1 ↦ u) := by
    funext i j
    refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [hcons, sqCounterMeasure_const_tail u u (2 * N)]
  have hsplit :
      ∑ j : Fin (2 * N), (u + ((j : ℕ) + 1 : ℝ) * u) ^ 2 =
        (∑ j : Fin N, (u + (((Fin.castAdd N j : Fin (N + N)) : ℕ) + 1 : ℝ) * u) ^ 2) +
          ∑ j : Fin N, (u + (((Fin.natAdd N j : Fin (N + N)) : ℕ) + 1 : ℝ) * u) ^ 2 := by
    let g : ℕ → ℝ := fun k ↦ (u + (k + 1 : ℝ) * u) ^ 2
    change ∑ j : Fin (2 * N), g j.val =
      (∑ j : Fin N, g (Fin.castAdd N j).val) + ∑ j : Fin N, g (Fin.natAdd N j).val
    rw [Fin.sum_univ_eq_sum_range g (2 * N), show 2 * N = N + N from two_mul N,
      ← Fin.sum_univ_eq_sum_range g (N + N), Fin.sum_univ_add]
  have h1_nn :
      0 ≤ ∑ j : Fin N, (u + (((Fin.castAdd N j : Fin (N + N)) : ℕ) + 1 : ℝ) * u) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_ge :
      (N : ℝ) / 4 ≤
        ∑ j : Fin N, (u + (((Fin.natAdd N j : Fin (N + N)) : ℕ) + 1 : ℝ) * u) ^ 2 := by
    have hterm : ∀ j : Fin N,
        (1 / 4 : ℝ) ≤ (u + (((Fin.natAdd N j : Fin (N + N)) : ℕ) + 1 : ℝ) * u) ^ 2 := by
      intro j
      have hden_pos : (0 : ℝ) < 2 * N + 2 := by positivity
      have hge_half : (1 / 2 : ℝ) ≤ u + (((Fin.natAdd N j : Fin (N + N)) : ℕ) + 1 : ℝ) * u := by
        simp only [Fin.val_natAdd, Nat.cast_add, u]
        have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        rw [show (1 / (2 * (N : ℝ) + 2) + ((N : ℝ) + (j : ℕ) + 1) * (1 / (2 * (N : ℝ) + 2))) =
            ((N : ℝ) + (j : ℕ) + 2) / (2 * (N : ℝ) + 2) by ring]
        rw [le_div_iff₀ hden_pos]
        linarith
      nlinarith
    calc
      (N : ℝ) / 4 = ∑ _j : Fin N, (1 / 4 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ j : Fin N, (u + (((Fin.natAdd N j : Fin (N + N)) : ℕ) + 1 : ℝ) * u) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm j
  linarith

/-- **Counterexample to the unguarded telescopic bound**: for $k = 1$, $M(x) = x_0^2$,
$\varepsilon_1 = 1$ with $\varepsilon_j = 0$ ($j \ge 2$), and $I_n$ defined recursively from
$I_2 \equiv 1$, all hypotheses of the system stability theorem hold (`IsMultOnBox 1 M`,
`¬ IsAddOnSubsimplex 1 M`, `qstar ∈ openUnitBoxVec 1`, exact $M$-recursivity, and $1$-approximate
$3$-semisymmetry), yet the source's claimed bound
$\sum_{j = 2}^{m + 1} \varepsilon_j + (1 + m M(p_0 + p_1)) K(p_1)$ fails on uniform distributions
for every $c, d \in \mathbb{R}$ and every $q^* \in [0, 1]^1$ with
$M(q^*) + M(\mathbf{1} - q^*) \neq 1$. -/
theorem not_thm_system_bound_sq :
    ∃ (M : (Fin 1 → ℝ) → ℝ) (I : ∀ n, (Fin n → Fin 1 → ℝ) → ℝ) (ε : ℕ → ℝ),
      (∀ n, 0 ≤ ε n) ∧ IsMultOnBox 1 M ∧ ¬ IsAddOnSubsimplex 1 M ∧
      (∃ qstar ∈ openUnitBoxVec 1, M qstar + M (1 - qstar) ≠ 1) ∧
      (∀ m : ℕ, ∀ ⦃p : Fin (m + 3) → Fin 1 → ℝ⦄, p ∈ probSimplexVec 1 (m + 3) →
        |I (m + 3) p - I (m + 2) (contractFirstTwoVec p) -
          M (p 0 + p 1) * I 2 (normalizeFirstTwoVec p)| ≤ ε (m + 2)) ∧
      (∀ ⦃p : Fin 3 → Fin 1 → ℝ⦄, p ∈ probSimplexVec 1 3 →
        |I 3 p - I 3 (swapSecondThirdVec p)| ≤ ε 1) ∧
      ¬ ∃ c d : ℝ, ∃ qstar ∈ unitBoxVec 1, M qstar + M (1 - qstar) ≠ 1 ∧
        ∀ m : ℕ, ∀ p ∈ openProbSimplexVec 1 (m + 2),
          |I (m + 2) p - multEntropyModel c d M (m + 2) p| ≤
            ∑ j ∈ Finset.Ico 2 (m + 2), ε j +
              (1 + (m : ℝ) * M (p 0 + p 1)) * stabilityBoundK 1 M (ε 1 + 2 * ε 2) qstar (p 1) := by
  let M : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
  let ε : ℕ → ℝ := fun j ↦ if j = 1 then (1 : ℝ) else 0
  refine ⟨M, sqCounterMeasure, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n = 1 <;> simp [ε, hn]
  · intro x y _ _
    simp only [M, Pi.mul_apply]
    ring
  · intro hA
    have hsub : ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)), (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) ∈
        subsimplexVec 1 := by
      rw [mem_subsimplexVec_iff]
      refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun _ ↦ by norm_num⟩
    have heq := hA hsub
    simp only [M, Pi.add_apply] at heq
    norm_num at heq
  · refine ⟨fun _ ↦ (1 / 2 : ℝ),
      mem_openUnitBoxVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [M, Pi.sub_apply, Pi.one_apply]
    norm_num
  · intro m p _
    have hrec :
        sqCounterMeasure (m + 3) p - sqCounterMeasure (m + 2) (contractFirstTwoVec p) -
          M (p 0 + p 1) * sqCounterMeasure 2 (normalizeFirstTwoVec p) = 0 := by
      rw [sqCounterMeasure_succ, sqCounterMeasure_two]
      simp only [M, Pi.add_apply]
      ring
    have hne : m + 2 ≠ 1 := by omega
    simp [ε, hne, hrec]
  · intro p hp
    have h1 : sqCounterMeasure 3 p = 1 + (p 0 0 + p 1 0) ^ 2 := by
      rw [sqCounterMeasure_succ 0 p, sqCounterMeasure_two]
    have h2 : sqCounterMeasure 3 (swapSecondThirdVec p) = 1 + (p 0 0 + p 2 0) ^ 2 := by
      rw [sqCounterMeasure_succ 0 (swapSecondThirdVec p), sqCounterMeasure_two]
      simp only [swapSecondThirdVec_zero, swapSecondThirdVec_one]
    have hp01_box : p 0 + p 1 ∈ unitBoxVec 1 := add_first_two_mem_unitBoxVec hp
    have hp02_box : p 0 + p 2 ∈ unitBoxVec 1 := by
      have hp' := swapSecondThirdVec_mem_probSimplexVec hp
      simpa only [swapSecondThirdVec_zero, swapSecondThirdVec_one] using
        add_first_two_mem_unitBoxVec hp'
    have hsq1 : (p 0 0 + p 1 0) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      have h := mem_unitBoxVec_iff.mp hp01_box 0
      simp only [Pi.add_apply] at h
      exact ⟨sq_nonneg _, by nlinarith [h.1, h.2]⟩
    have hsq2 : (p 0 0 + p 2 0) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      have h := mem_unitBoxVec_iff.mp hp02_box 0
      simp only [Pi.add_apply] at h
      exact ⟨sq_nonneg _, by nlinarith [h.1, h.2]⟩
    rw [h1, h2]
    have hdiff : |(1 + (p 0 0 + p 1 0) ^ 2) - (1 + (p 0 0 + p 2 0) ^ 2)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hsq1.1, hsq1.2, hsq2.1, hsq2.2]
    simpa [ε] using hdiff
  · rintro ⟨c, d, qstar, hq, hq_ne, hbound⟩
    let denom : ℝ := |M qstar + M (1 - qstar) - 1|
    have hdenom_pos : 0 < denom := abs_pos.mpr (sub_ne_zero.mpr hq_ne)
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (|c| + |d| + 21 / denom))
    let p : Fin (2 * N + 2) → Fin 1 → ℝ :=
      fun _ _ ↦ (1 : ℝ) / (2 * N + 2)
    have hp : p ∈ openProbSimplexVec 1 (2 * N + 2) := by
      simpa [p] using uniform_mem_openProbSimplexVec (k := 1) (n := 2 * N + 2) (by omega)
    have hb := hbound (2 * N) p hp
    have hI_ge : 1 + (N : ℝ) / 4 ≤ sqCounterMeasure (2 * N + 2) p :=
      sqCounterMeasure_uniform_ge N
    have hsum_eps : ∑ j ∈ Finset.Ico 2 (2 * N + 2), ε j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ 1 := by
        have := (Finset.mem_Ico.mp hj).1
        omega
      simp [ε, hj1]
    have hε_val : ε 1 + 2 * ε 2 = 1 := by norm_num [ε]
    have hJ_le : |multEntropyModel c d M (2 * N + 2) p| ≤ |c| + |d| := by
      rw [multEntropyModel_succ]
      have hsum_M : ∑ i : Fin (2 * N + 2), M (p i) ∈ Set.Icc (0 : ℝ) 1 := by
        have hn_pos : (0 : ℝ) < 2 * N + 2 := by positivity
        have hval : ∑ i : Fin (2 * N + 2), M (p i) = 1 / (2 * (N : ℝ) + 2) := by
          simp only [M, p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp [hn_pos.ne']
        rw [hval]
        exact ⟨by positivity, (div_le_one hn_pos).mpr (by linarith)⟩
      have hM0 : M (p 0) ∈ Set.Icc (0 : ℝ) 1 := by
        have hn_pos : (0 : ℝ) < 2 * N + 2 := by positivity
        have hle : (1 : ℝ) / (2 * N + 2) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
        have hnn : (0 : ℝ) ≤ 1 / (2 * N + 2) := by positivity
        simp only [M, p]
        exact ⟨sq_nonneg _, by nlinarith⟩
      have h1 : |∑ i : Fin (2 * N + 2), M (p i) - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hsum_M.1, hsum_M.2]
      have h2 : |M (p 0) - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hM0.1, hM0.2]
      calc
        |c * (∑ i : Fin (2 * N + 2), M (p i) - 1) - d * (M (p 0) - 1)|
          ≤ |c * (∑ i : Fin (2 * N + 2), M (p i) - 1)| + |d * (M (p 0) - 1)| := abs_sub _ _
        _ = |c| * |∑ i : Fin (2 * N + 2), M (p i) - 1| + |d| * |M (p 0) - 1| := by
            rw [abs_mul, abs_mul]
        _ ≤ |c| * 1 + |d| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = |c| + |d| := by ring
    have hK_le : stabilityBoundK 1 M 1 qstar (p 1) ≤ 7 / denom := by
      have hp1_box : p 1 ∈ unitBoxVec 1 :=
        mem_probSimplexVec_unitBoxVec (openProbSimplexVec_subset_probSimplexVec 1 _ hp) 1
      have h1xq : 1 - p 1 * qstar ∈ unitBoxVec 1 :=
        one_sub_mem_unitBoxVec_iff.mpr (mul_mem_unitBoxVec hp1_box hq)
      have hM_le1 : M (1 - p 1 * qstar) ≤ 1 := by
        have h := mem_unitBoxVec_iff.mp h1xq 0
        simp only [M]
        nlinarith [h.1, h.2]
      rw [stabilityBoundK_apply]
      exact div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
    have hcoef_le : 1 + ((2 * N : ℕ) : ℝ) * M (p 0 + p 1) ≤ 3 := by
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hval : ((2 * N : ℕ) : ℝ) * M (p 0 + p 1) = (2 * (N : ℝ)) * (1 / ((N : ℝ) + 1) ^ 2) := by
        simp only [M, p, Pi.add_apply]
        push_cast
        rw [show (1 : ℝ) / (2 * N + 2) + 1 / (2 * N + 2) = 1 / (N + 1) by
          field_simp [hN1.ne']
          ring]
        field_simp [hN1.ne']
      rw [hval]
      have hmul2 : 2 * (N : ℝ) * (1 / ((N : ℝ) + 1) ^ 2) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ (sq_pos_of_pos hN1)]
        nlinarith
      linarith
    have hK_nn : 0 ≤ stabilityBoundK 1 M 1 qstar (p 1) := by
      have hp1_box : p 1 ∈ unitBoxVec 1 :=
        mem_probSimplexVec_unitBoxVec (openProbSimplexVec_subset_probSimplexVec 1 _ hp) 1
      have hM_mult : IsMultOnBox 1 M := fun x y _ _ ↦ by
        simp only [M, Pi.mul_apply]
        ring
      exact stabilityBoundK_nonneg zero_le_one hM_mult hq hp1_box
    have hrhs_le :
        (1 + ((2 * N : ℕ) : ℝ) * M (p 0 + p 1)) * stabilityBoundK 1 M 1 qstar (p 1) ≤
          21 / denom := by
      calc
        (1 + ((2 * N : ℕ) : ℝ) * M (p 0 + p 1)) * stabilityBoundK 1 M 1 qstar (p 1)
          ≤ 3 * (7 / denom) := mul_le_mul hcoef_le hK_le hK_nn (by norm_num)
        _ = 21 / denom := by ring
    have hlhs_le : sqCounterMeasure (2 * N + 2) p - |multEntropyModel c d M (2 * N + 2) p| ≤
        |sqCounterMeasure (2 * N + 2) p - multEntropyModel c d M (2 * N + 2) p| := by
      have := le_abs_self (sqCounterMeasure (2 * N + 2) p - multEntropyModel c d M (2 * N + 2) p)
      have := le_abs_self (multEntropyModel c d M (2 * N + 2) p)
      linarith
    rw [hsum_eps, zero_add, hε_val] at hb
    linarith

private def supportCountMeasure : ∀ n, (Fin n → Fin 1 → ℝ) → ℝ
  | n, p =>
      if ∀ i : Fin n, p i 0 = 0 then 0
      else ((Finset.univ.filter (fun i : Fin n ↦ 0 < p i 0)).card : ℝ) - 1

private lemma supportCountMeasure_eq_sum {n : ℕ} {p : Fin n → Fin 1 → ℝ}
    (hpos : ∃ i : Fin n, p i 0 ≠ 0) :
    supportCountMeasure n p =
      (∑ i : Fin n, if 0 < p i 0 then (1 : ℝ) else 0) - 1 := by
  have hnot : ¬ ∀ i : Fin n, p i 0 = 0 := by
    push Not
    exact hpos
  simp only [supportCountMeasure, hnot, ↓reduceIte, Finset.card_filter]
  push_cast
  rfl

private lemma exists_ne_zero_of_mem_probSimplexVec_succ {m : ℕ}
    {p : Fin (m + 1) → Fin 1 → ℝ} (hp : p ∈ probSimplexVec 1 (m + 1)) :
    ∃ i : Fin (m + 1), p i 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsum : (∑ i : Fin (m + 1), p i 0) = 1 := by
    simpa [Finset.sum_apply] using congr_fun hp.2 0
  have hzero : (∑ i : Fin (m + 1), p i 0) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
  linarith

/-- **Closed-simplex counterexample ($M \equiv 1$, $\varepsilon \equiv 0$)**: for $k = 1$,
$M \equiv 1$, and $\varepsilon \equiv 0$, the support-size measure
$I_n(p) = \lvert \{i \mid p_{i, 0} > 0\} \rvert - 1$ (on $\Gamma_n$, $0$ at $\mathbf{0}$) is
$1$-recursive and $3$-semisymmetric on every closed simplex $\Gamma_n$, yet takes distinct values
$0$ at $(1, 0)$ and $1$ at $(1/2, 1/2)$, refuting both the closed-simplex claim in Section 3 and
any closed-simplex extension of `exists_eq_multEntropyModel_on_openProbSimplexVec_of_exact`. -/
theorem not_thm_system_const_one_closed :
    ∃ I : ∀ n, (Fin n → Fin 1 → ℝ) → ℝ,
      IsMultOnBox 1 1 ∧ ¬ IsAddOnSubsimplex 1 1 ∧
      (∃ qstar ∈ openUnitBoxVec 1,
        (1 : (Fin 1 → ℝ) → ℝ) qstar + (1 : (Fin 1 → ℝ) → ℝ) (1 - qstar) ≠ 1) ∧
      IsMRecursiveVec 1 1 I ∧ IsThreeSemiSymmetricVec 1 I ∧
      (¬ ∃ c d : ℝ, ∀ m : ℕ, ∀ p ∈ probSimplexVec 1 (m + 2),
        I (m + 2) p = multEntropyModel c d 1 (m + 2) p) ∧
      (∀ qstar : Fin 1 → ℝ, ¬ ∃ c d : ℝ, ∀ m : ℕ, ∀ p ∈ probSimplexVec 1 (m + 2),
        |I (m + 2) p - multEntropyModel c d 1 (m + 2) p| ≤
          systemStabilityKernel 1 1 0 qstar m p) ∧
      ∀ qstar : Fin 1 → ℝ, ¬ ∃ c d : ℝ, ∀ m : ℕ, ∀ p ∈ probSimplexVec 1 (m + 2),
        |I (m + 2) p - multEntropyModel c d 1 (m + 2) p| ≤
          (1 + (m : ℝ) * (1 : (Fin 1 → ℝ) → ℝ) (p 0 + p 1)) *
            stabilityBoundK 1 1 0 qstar (p 1) := by
  have hnot_eq : ¬ ∃ c d : ℝ, ∀ m : ℕ, ∀ p ∈ probSimplexVec 1 (m + 2),
      supportCountMeasure (m + 2) p = multEntropyModel c d 1 (m + 2) p := by
    rintro ⟨c, d, hcd⟩
    let pA : Fin 2 → Fin 1 → ℝ := ![1, 0]
    let pB : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ (1 / 2 : ℝ), fun _ ↦ (1 / 2 : ℝ)]
    have hpA : pA ∈ probSimplexVec 1 2 := by
      rw [vecCons_two_mem_probSimplexVec_iff]
      refine ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl, ?_⟩
      funext j
      norm_num [pA]
    have hpB : pB ∈ probSimplexVec 1 2 := by
      rw [vecCons_two_mem_probSimplexVec_iff]
      refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
      funext j
      norm_num [pB]
    have hA := hcd 0 pA hpA
    have hB := hcd 0 pB hpB
    have hIA : supportCountMeasure 2 pA = 0 := by
      rw [supportCountMeasure_eq_sum ⟨0, by norm_num [pA]⟩, Fin.sum_univ_two]
      norm_num [pA]
    have hIB : supportCountMeasure 2 pB = 1 := by
      rw [supportCountMeasure_eq_sum ⟨0, by norm_num [pB]⟩, Fin.sum_univ_two]
      norm_num [pB]
    have hJA : multEntropyModel c d 1 2 pA = c := by
      rw [multEntropyModel_two]
      simp
    have hJB : multEntropyModel c d 1 2 pB = c := by
      rw [multEntropyModel_two]
      simp
    linarith
  refine ⟨supportCountMeasure, isMultOnBox_one 1, ?_, ?_, ?_, ?_, hnot_eq, ?_, ?_⟩
  · intro hA
    have h0 := hA.apply_zero
    norm_num at h0
  · refine ⟨fun _ ↦ (1 / 2 : ℝ),
      mem_openUnitBoxVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  · intro m p hp
    have hp_nz : ∃ i : Fin (m + 3), p i 0 ≠ 0 :=
      exists_ne_zero_of_mem_probSimplexVec_succ hp
    have hc_nz : ∃ i : Fin (m + 2), contractFirstTwoVec p i 0 ≠ 0 :=
      exists_ne_zero_of_mem_probSimplexVec_succ (contractFirstTwoVec_mem_probSimplexVec hp)
    rw [supportCountMeasure_eq_sum hp_nz, supportCountMeasure_eq_sum hc_nz]
    conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Pi.one_apply, one_mul, Fin.succ_zero_eq_one, contractFirstTwoVec_zero, Pi.add_apply]
    have htail :
        (∑ i : Fin (m + 1), if 0 < contractFirstTwoVec p i.succ 0 then (1 : ℝ) else 0) =
          ∑ i : Fin (m + 1), if 0 < p i.succ.succ 0 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : 0 < p i.succ.succ 0 <;> simp [contractFirstTwoVec_succ, h]
    have hp0_nn : 0 ≤ p 0 0 := hp.1 0 0
    have hp1_nn : 0 ≤ p 1 0 := hp.1 1 0
    have hfirst :
        (if 0 < p 0 0 then (1 : ℝ) else 0) + (if 0 < p 1 0 then (1 : ℝ) else 0) =
          (if 0 < p 0 0 + p 1 0 then (1 : ℝ) else 0) +
            supportCountMeasure 2 (normalizeFirstTwoVec p) := by
      rcases hp0_nn.eq_or_lt with h0 | h0 <;> rcases hp1_nn.eq_or_lt with h1 | h1
      · have hz : ∀ i : Fin 2, normalizeFirstTwoVec p i 0 = 0 := by
          intro i
          fin_cases i <;> simp [← h0, ← h1]
        have hI2 : supportCountMeasure 2 (normalizeFirstTwoVec p) = 0 := by
          simp [supportCountMeasure, hz]
        simp [← h0, ← h1, hI2]
      · have hpos : 0 < p 0 0 + p 1 0 := by linarith
        have hnorm0 : normalizeFirstTwoVec p 0 0 = 0 := by
          simp [← h0]
        have hnorm1 : normalizeFirstTwoVec p 1 0 = 1 := by
          simp [← h0, div_self h1.ne']
        have hI2 : supportCountMeasure 2 (normalizeFirstTwoVec p) = 0 := by
          rw [supportCountMeasure_eq_sum ⟨1, by simp [hnorm1]⟩, Fin.sum_univ_two]
          simp [hnorm0, hnorm1]
        simp [← h0, h1, hI2]
      · have hpos : 0 < p 0 0 + p 1 0 := by linarith
        have hnorm0 : normalizeFirstTwoVec p 0 0 = 1 := by
          simp [← h1, div_self h0.ne']
        have hnorm1 : normalizeFirstTwoVec p 1 0 = 0 := by
          simp [← h1]
        have hI2 : supportCountMeasure 2 (normalizeFirstTwoVec p) = 0 := by
          rw [supportCountMeasure_eq_sum ⟨0, by simp [hnorm0]⟩, Fin.sum_univ_two]
          simp [hnorm0, hnorm1]
        simp [h0, ← h1, hI2]
      · have hpos : 0 < p 0 0 + p 1 0 := add_pos h0 h1
        have hnorm0 : 0 < normalizeFirstTwoVec p 0 0 := by
          simpa only [normalizeFirstTwoVec_zero] using div_pos h0 hpos
        have hnorm1 : 0 < normalizeFirstTwoVec p 1 0 := by
          simpa only [normalizeFirstTwoVec_one] using div_pos h1 hpos
        have hI2 : supportCountMeasure 2 (normalizeFirstTwoVec p) = 1 := by
          rw [supportCountMeasure_eq_sum ⟨0, hnorm0.ne'⟩, Fin.sum_univ_two]
          simp only [normalizeFirstTwoVec_zero, normalizeFirstTwoVec_one] at hnorm0 hnorm1
          simp [hnorm0, hnorm1]
        simp [h0, h1, hpos, hI2]
    rw [htail, ← add_assoc]
    calc
      (if 0 < p 0 0 then (1 : ℝ) else 0) + (if 0 < p 1 0 then (1 : ℝ) else 0) +
          (∑ i : Fin (m + 1), if 0 < p i.succ.succ 0 then (1 : ℝ) else 0) - 1
        = ((if 0 < p 0 0 + p 1 0 then (1 : ℝ) else 0) +
            supportCountMeasure 2 (normalizeFirstTwoVec p)) +
            (∑ i : Fin (m + 1), if 0 < p i.succ.succ 0 then (1 : ℝ) else 0) - 1 := by
          rw [hfirst]
      _ = ((if 0 < p 0 0 + p 1 0 then (1 : ℝ) else 0) +
            (∑ i : Fin (m + 1), if 0 < p i.succ.succ 0 then (1 : ℝ) else 0) - 1) +
            supportCountMeasure 2 (normalizeFirstTwoVec p) := by
          ring
  · intro p hp
    have hp_nz : ∃ i : Fin 3, p i 0 ≠ 0 := exists_ne_zero_of_mem_probSimplexVec_succ hp
    have hs_nz : ∃ i : Fin 3, swapSecondThirdVec p i 0 ≠ 0 :=
      exists_ne_zero_of_mem_probSimplexVec_succ (swapSecondThirdVec_mem_probSimplexVec hp)
    rw [supportCountMeasure_eq_sum hp_nz, supportCountMeasure_eq_sum hs_nz,
      Fin.sum_univ_three, Fin.sum_univ_three]
    by_cases h0 : 0 < p 0 0 <;> by_cases h1 : 0 < p 1 0 <;> by_cases h2 : 0 < p 2 0 <;>
      simp [h0, h1, h2]
  · rintro qstar ⟨c, d, hcd⟩
    exact hnot_eq ⟨c, d, fun m p hp ↦ by
      have h := hcd m p hp
      rwa [systemStabilityKernel_zero_tol, abs_nonpos_iff, sub_eq_zero] at h⟩
  · rintro qstar ⟨c, d, hcd⟩
    exact hnot_eq ⟨c, d, fun m p hp ↦ by
      have h := hcd m p hp
      rwa [stabilityBoundK_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h⟩

end Papers.arxiv_1307_0666
end
end
