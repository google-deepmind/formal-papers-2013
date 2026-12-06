module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eszter Gselmann, "Stability type results concerning the fundamental equation of information of
multiplicative type", arXiv:1307.0666 (v1), https://arxiv.org/abs/1307.0666 (DOI:
10.4064/cm114-1-4). Original paper copyright (c) 2013 Eszter Gselmann, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.InformationTheory.Entropy.ParametricEntropy.FundamentalEquation
public import Papers.arxiv_1307_0666.InformationMeasures

/-!
# Hyers–Ulam Stability and Superstability of the Fundamental Equation (`arXiv:1307.0666v1`)

This module formalizes Section 3 (`main.tex`, lines 189–336) of Eszter Gselmann's paper
*"Stability type results concerning the fundamental equation of information of multiplicative
type"* (`arXiv:1307.0666v1`): the auxiliary two-variable function $F(p, q)$ and its seven-term
cross-difference identity, the stability bound $K(x)$, the repaired main Hyers–Ulam stability
theorem on $]0, 1[^k$ (together with its unconditional $k = 1$ specialization), the exact-solution
corollary at $\varepsilon = 0$, the uniform stability, boundedness, and superstability corollaries
for bounded multiplicative functions, the bridge to Maksa's degree-$\alpha$ stability theorem for
$x \mapsto x^\alpha$ ($0 < \alpha \neq 1$), and counterexamples documenting the boundary and
higher-dimensional discrepancies in the source statements.

## Main declarations

- `Papers.arxiv_1307_0666.stabAuxF`, `Papers.arxiv_1307_0666.stabAuxF_def`,
  `Papers.arxiv_1307_0666.stabAuxF_apply`,
  `Papers.arxiv_1307_0666.abs_stabAuxF_le_of_isApproxMultInfoSolution`: auxiliary two-variable
  expression $F(p, q)$ and its uniform $\varepsilon$-bound on $]0, 1[^k \times [0, 1]^k$.
- `Papers.arxiv_1307_0666.stabAuxF_seven_term_eq`,
  `Papers.arxiv_1307_0666.abs_stab_cross_le`: repaired seven-term algebraic identity and
  cross-difference inequality $\le 4\varepsilon + 3\varepsilon M(\mathbf{1} - p q)$ on $]0, 1[^k$.
- `Papers.arxiv_1307_0666.stabilityBoundK`, `Papers.arxiv_1307_0666.stabilityBoundK_def`,
  `Papers.arxiv_1307_0666.stabilityBoundK_apply`,
  `Papers.arxiv_1307_0666.stabilityBoundK_nonneg`,
  `Papers.arxiv_1307_0666.stabilityBoundK_zero`: the error bound function $K(x)$.
- `Papers.arxiv_1307_0666.IsApproxMultInfoSolution.nonneg`: nonnegativity of any admissible error
  tolerance $\varepsilon$.
- `Papers.arxiv_1307_0666.exists_abs_sub_multInfoModel_le_of_openWitness`,
  `Papers.arxiv_1307_0666.exists_abs_sub_multInfoModel_le_one`: repaired main stability theorem
  on $]0, 1[^k$ given an interior witness $q^* \in ]0, 1[^k$ with
  $M(q^*) + M(\mathbf{1} - q^*) \neq 1$, and its $k = 1$ specialization under
  `¬ IsAddOnSubsimplex 1 M`.
- `Papers.arxiv_1307_0666.exists_eq_multInfoModel_on_openUnitBoxVec_of_isMultInfoSolution`,
  `Papers.arxiv_1307_0666.exists_eq_multInfoModel_on_openUnitBoxVec_one_of_isMultInfoSolution`,
  `Papers.arxiv_1307_0666.isMultInfoSolution_of_eq_multInfoModel_on_unitBoxVec`,
  `Papers.arxiv_1307_0666.exists_isMultInfoSolution_eq_on_openUnitBoxVec_iff`,
  `Papers.arxiv_1307_0666.not_isMultInfoSolution_of_eq_multInfoModel_on_openUnitBoxVec`: general
  solution on $]0, 1[^k$ at $\varepsilon = 0$, extension equivalence, closed-box sufficiency, and
  boundary sharpness.
- `Papers.arxiv_1307_0666.exists_abs_sub_multInfoModel_le_const_of_bddAbove`,
  `Papers.arxiv_1307_0666.exists_isMultInfoSolution_abs_sub_le_const_of_bddAbove`,
  `Papers.arxiv_1307_0666.exists_abs_le_const_on_openUnitBoxVec_of_bddAbove`,
  `Papers.arxiv_1307_0666.exists_abs_le_on_openUnitBoxVec_or_isMultInfoSolution_of_bddAbove`,
  `Papers.arxiv_1307_0666.exists_abs_le_on_openUnitBoxVec_or_isMultInfoSolution_one_of_bddAbove`:
  uniform bounds, Hyers–Ulam stability, uniform boundedness, and superstability on $]0, 1[^k$ when
  $M$ is bounded above on $[0, 1]^k$.
- `Papers.arxiv_1307_0666.isMultOnBox_rpow_one`,
  `Papers.arxiv_1307_0666.not_isAddOnSubsimplex_rpow_one`,
  `Papers.arxiv_1307_0666.exists_abs_sub_parametricInfoModel_le_of_rpow`: specialization to
  $M(x) = x^\alpha$ ($0 < \alpha \neq 1$) recovering Maksa's stability bound for
  `parametricInfoModel`.
- `Papers.arxiv_1307_0666.not_thm_main_const_one_boundary`,
  `Papers.arxiv_1307_0666.not_thm_main_const_zero_boundary`,
  `Papers.arxiv_1307_0666.not_thm_main_dim_two_open`,
  `Papers.arxiv_1307_0666.not_superstable_unitBoxVec_dim_two`: counterexamples to the unguarded
  closed-box conclusions and higher-dimensional interior-witness claim in Section 3.

## Source correspondence

- Section 3 (`main.tex`, lines 189–292, Theorem 3.1, equations `(6)`–`(15)`): `stabAuxF`,
  `abs_stabAuxF_le_of_isApproxMultInfoSolution`, `stabAuxF_seven_term_eq`, `abs_stab_cross_le`,
  `exists_abs_sub_multInfoModel_le_of_openWitness`, `exists_abs_sub_multInfoModel_le_one`.
- Section 3 (`main.tex`, lines 294–301, equation `(16)`): `stabilityBoundK`,
  `stabilityBoundK_nonneg`, `stabilityBoundK_zero`.
- Section 3 (`main.tex`, lines 305–308, Corollary 3.1):
  `exists_eq_multInfoModel_on_openUnitBoxVec_of_isMultInfoSolution`,
  `exists_eq_multInfoModel_on_openUnitBoxVec_one_of_isMultInfoSolution`,
  `exists_isMultInfoSolution_eq_on_openUnitBoxVec_iff`.
- Section 3 (`main.tex`, lines 310–321, Corollary 3.2, equation `(17)`):
  `exists_abs_sub_multInfoModel_le_const_of_bddAbove`.
- Section 3 (`main.tex`, lines 323–330, Corollary 3.3, equation `(18)`):
  `exists_isMultInfoSolution_abs_sub_le_const_of_bddAbove`,
  `exists_abs_le_const_on_openUnitBoxVec_of_bddAbove`,
  `exists_abs_le_on_openUnitBoxVec_or_isMultInfoSolution_of_bddAbove`,
  `exists_abs_le_on_openUnitBoxVec_or_isMultInfoSolution_one_of_bddAbove`,
  `not_superstable_unitBoxVec_dim_two`.
- Section 3 (`main.tex`, lines 333–336, Remark 3.1): `isMultOnBox_rpow_one`,
  `not_isAddOnSubsimplex_rpow_one`, `exists_abs_sub_parametricInfoModel_le_of_rpow`.

## Formalization notes

- **Boundary points $[0, 1]^k \setminus ]0, 1[^k$ (`main.tex`, lines 198–203, 291, 323–330)**:
  Theorem 3.1 asserts the approximation bound (equation `(7)`) on the closed box $[0, 1]^k$,
  claiming at line 291 that the boundary case $[0, 1]^k \setminus ]0, 1[^k$ follows by direct
  calculation. For $k \ge 1$, $M \equiv 1$, $f = \mathbf{1}_{\{\mathbf{0}\}}$, and
  $\varepsilon = 0$, all hypotheses of Theorem 3.1 hold (`IsMultOnBox k 1`,
  `¬ IsAddOnSubsimplex k 1`, $M(q^*) + M(\mathbf{1} - q^*) = 2 \neq 1$, and exact satisfaction of
  equation `(5)` on $D_k$), yet no parameters $a, b \in \mathbb{R}$ satisfy the bound on
  $[0, 1[^k$ or $[0, 1]^k$ (`not_thm_main_const_one_boundary`). Likewise, for $M \equiv 0$,
  $f = \mathbf{1}_{\{\mathbf{1}\}}$, and $\varepsilon = 0$, an interior witness $q^*$ with
  $M(q^*) + M(\mathbf{1} - q^*) = 0 \neq 1$ exists and $f$ solves equation `(5)` on $D_k$, yet the
  bound fails at $\mathbf{1} \in [0, 1]^k$ (`not_thm_main_const_zero_boundary`). For Corollary 3.3
  on $[0, 1]^2$, literal closed-box superstability fails for every $\varepsilon > 0$ via
  $M = \mathbf{1}_{\{\mathbf{1}\}}$ (`not_superstable_unitBoxVec_dim_two`). Restricting the
  conclusions to the open box $]0, 1[^k$ (`openUnitBoxVec k`) yields the valid bounds and
  superstability results (`exists_abs_sub_multInfoModel_le_of_openWitness`,
  `exists_abs_le_on_openUnitBoxVec_or_isMultInfoSolution_of_bddAbove`).
- **Higher-dimensional interior witness $q^* \in ]0, 1[^k$ (`main.tex`, lines 190, 203–204,
  242–245)**: For $k = 2$, $M(x_0, x_1) = x_0 \cdot \mathbf{1}_{x_1 \neq 0}$ is multiplicative on
  $[0, 1]^2$ and not additive on $D_2$, while the first-coordinate Shannon binary entropy
  $f(x_0, x_1) = -(x_0 \log x_0 + (1 - x_0) \log(1 - x_0))$ (vanishing at $x_0 \in \{0, 1\}$)
  satisfies equation `(5)` ($\varepsilon = 0$) on $D_2$, yet $f$ does not agree with
  `multInfoModel a b M` for any $a, b \in \mathbb{R}$ even on $]0, 1[^2$
  (`not_thm_main_dim_two_open`). Making the interior witness $q^* \in ]0, 1[^k$ with
  $M(q^*) + M(\mathbf{1} - q^*) \neq 1$ explicit in general dimension $k$, and deriving it from
  `¬ IsAddOnSubsimplex 1 M` in dimension $k = 1$, yields
  `exists_abs_sub_multInfoModel_le_of_openWitness` and `exists_abs_sub_multInfoModel_le_one`.
- **Algebraic typos in the proof (`main.tex`, lines 221–229 and 271)**: In equation `(10)`
  (lines 221–229), absolute value bars appear on the left-hand side of a signed identity,
  `+ F(p, q)` appears in place of `- F(p, q)`, and `+ F((\mathbf{1} - p) / (\mathbf{1} - p q),
  \mathbf{1})` is duplicated in place of `- F((\mathbf{1} - q) / (\mathbf{1} - p q), \mathbf{1})`
  (`stabAuxF_seven_term_eq`). In line 271, the parameter formula prints $a = f(\mathbf{1}) M(p) + b$
  in place of the $p$-independent constant $a = f(\mathbf{1}) + b$.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1307_0666

open PaperLib.InformationTheory

/-! ### Auxiliary Function $F(p, q)$ and Seven-Term Cross-Difference Identity -/

/-- Auxiliary two-variable function
$F(p, q) = f(\mathbf{1} - p) + M(p) f(q) - f(p q) -
M(\mathbf{1} - p q) f((\mathbf{1} - p) / (\mathbf{1} - p q))$
used in the stability analysis of the fundamental equation of information. -/
@[nolint defsWithUnderscore]
def stabAuxF (k : ℕ) (M f : (Fin k → ℝ) → ℝ) (p q : Fin k → ℝ) : ℝ :=
  f (1 - p) + M p * f q - f (p * q) -
    M (1 - p * q) * f (fun j ↦ (1 - p j) / (1 - p j * q j))

lemma stabAuxF_def (k : ℕ) (M f : (Fin k → ℝ) → ℝ) :
    stabAuxF k M f = fun p q ↦
      f (1 - p) + M p * f q - f (p * q) -
        M (1 - p * q) * f (fun j ↦ (1 - p j) / (1 - p j * q j)) := by
  rfl

@[simp, grind =]
lemma stabAuxF_apply (k : ℕ) (M f : (Fin k → ℝ) → ℝ) (p q : Fin k → ℝ) :
    stabAuxF k M f p q =
      f (1 - p) + M p * f q - f (p * q) -
        M (1 - p * q) * f (fun j ↦ (1 - p j) / (1 - p j * q j)) := by
  rfl

/-- Any error tolerance $\varepsilon$ admitting an $\varepsilon$-approximate solution of the
fundamental equation of information on $D_k$ is nonnegative. -/
theorem IsApproxMultInfoSolution.nonneg {k : ℕ} {M f : (Fin k → ℝ) → ℝ} {ε : ℝ}
    (hf : IsApproxMultInfoSolution k M ε f) :
    0 ≤ ε := by
  obtain ⟨⟨x, y⟩, hxy⟩ := nonempty_subsimplexVec k
  exact (abs_nonneg _).trans (hf hxy)

private lemma stabAuxF_eq_multInfoLHS_sub {k : ℕ} (M f : (Fin k → ℝ) → ℝ) {p : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (q : Fin k → ℝ) :
    stabAuxF k M f p q =
      multInfoLHS k M f (1 - p) (p * q) - multInfoLHS k M f (p * q) (1 - p) := by
  have h1p : 1 - (1 - p) = p := sub_sub_cancel 1 p
  have hdiv : (fun j ↦ (p * q) j / (1 - (1 - p) j)) = q := by
    funext j
    have hpj : p j ≠ 0 := (mem_openUnitBoxVec_iff.mp hp j).1.ne'
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, sub_sub_cancel]
    exact mul_div_cancel_left₀ (q j) hpj
  have hdiv2 : (fun j ↦ (1 - p) j / (1 - (p * q) j)) =
      fun j ↦ (1 - p j) / (1 - p j * q j) :=
    rfl
  rw [multInfoLHS_apply, multInfoLHS_apply, h1p, hdiv, hdiv2, stabAuxF_apply]
  ring

/-- For $p \in ]0, 1[^k$ and $q \in [0, 1]^k$, any $\varepsilon$-approximate solution $f$ of the
fundamental equation of information on $D_k$ satisfies $|F(p, q)| \le \varepsilon$. -/
theorem abs_stabAuxF_le_of_isApproxMultInfoSolution {k : ℕ} {M f : (Fin k → ℝ) → ℝ} {ε : ℝ}
    (hf : IsApproxMultInfoSolution k M ε f) {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ unitBoxVec k) :
    |stabAuxF k M f p q| ≤ ε := by
  rw [stabAuxF_eq_multInfoLHS_sub M f hp q]
  exact hf (one_sub_mul_mem_subsimplexVec hp hq)

private lemma stabAuxF_apply_one {k : ℕ} (M f : (Fin k → ℝ) → ℝ) {u : Fin k → ℝ}
    (hu : u ∈ openUnitBoxVec k) :
    stabAuxF k M f u 1 = f (1 - u) + M u * f 1 - f u - M (1 - u) * f 1 := by
  have hdiv : (fun j ↦ (1 - u j) / (1 - u j * (1 : Fin k → ℝ) j)) = 1 := by
    funext j
    have hpos : 0 < 1 - u j := by linarith [(mem_openUnitBoxVec_iff.mp hu j).2]
    simp only [Pi.one_apply, mul_one, div_self hpos.ne']
  rw [stabAuxF_apply, mul_one, hdiv]

/-- Seven-term algebraic identity expressing the cross-difference
$(M(q) + M(\mathbf{1} - q) - 1)(f(p) - f(\mathbf{1}) M(p)) -
(M(p) + M(\mathbf{1} - p) - 1)(f(q) - f(\mathbf{1}) M(q))$
in terms of `stabAuxF` for $p, q \in ]0, 1[^k$ and $M$ multiplicative on $[0, 1]^k$. -/
theorem stabAuxF_seven_term_eq {k : ℕ} {M : (Fin k → ℝ) → ℝ} (hM : IsMultOnBox k M)
    (f : (Fin k → ℝ) → ℝ) {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ openUnitBoxVec k) :
    (M q + M (1 - q) - 1) * (f p - f 1 * M p) -
        (M p + M (1 - p) - 1) * (f q - f 1 * M q) =
      stabAuxF k M f q p - stabAuxF k M f p q -
        stabAuxF k M f q 1 + stabAuxF k M f p 1 +
        M (1 - p * q) * (stabAuxF k M f ((1 - p) / (1 - p * q)) 1 -
          stabAuxF k M f ((1 - q) / (1 - p * q)) 1 -
          stabAuxF k M f ((1 - p) / (1 - p * q)) q) := by
  let r : Fin k → ℝ := (1 - p) / (1 - p * q)
  let s : Fin k → ℝ := (1 - q) / (1 - p * q)
  have hqp : q * p = p * q := mul_comm q p
  have hp_box : p ∈ unitBoxVec k := openUnitBoxVec_subset_unitBoxVec k hp
  have hq_box : q ∈ unitBoxVec k := openUnitBoxVec_subset_unitBoxVec k hq
  have h1p_box : 1 - p ∈ unitBoxVec k := one_sub_mem_unitBoxVec_iff.mpr hp_box
  have h1q_box : 1 - q ∈ unitBoxVec k := one_sub_mem_unitBoxVec_iff.mpr hq_box
  have hr : r ∈ openUnitBoxVec k := one_sub_div_one_sub_mul_mem_openUnitBoxVec hp hq
  have hs : s ∈ openUnitBoxVec k := by
    have hs' : (fun j ↦ (1 - q j) / (1 - q j * p j)) ∈ openUnitBoxVec k :=
      one_sub_div_one_sub_mul_mem_openUnitBoxVec hq hp
    have heq : (fun j ↦ (1 - q j) / (1 - q j * p j)) = s := by
      funext j
      simp only [s, Pi.div_apply, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, mul_comm (q j) (p j)]
    rwa [heq] at hs'
  have hr_box : r ∈ unitBoxVec k := openUnitBoxVec_subset_unitBoxVec k hr
  have hs_box : s ∈ unitBoxVec k := openUnitBoxVec_subset_unitBoxVec k hs
  have h1r_box : 1 - r ∈ unitBoxVec k := one_sub_mem_unitBoxVec_iff.mpr hr_box
  have h1s_box : 1 - s ∈ unitBoxVec k := one_sub_mem_unitBoxVec_iff.mpr hs_box
  have h1pq_box : 1 - p * q ∈ unitBoxVec k :=
    one_sub_mem_unitBoxVec_iff.mpr (mul_mem_unitBoxVec hp_box hq_box)
  have h1s_eq : 1 - s = r * q := by
    have h := one_sub_one_sub_div_one_sub_mul hq hp_box
    rw [hqp] at h
    simpa only [r, s, mul_comm q] using h
  have hrinv : (fun j ↦ (1 - r j) / (1 - r j * q j)) = p :=
    one_sub_div_one_sub_mul_involutive hp hq
  have hqp_div : (fun j ↦ (1 - q j) / (1 - q j * p j)) = s := by
    funext j
    simp only [s, Pi.div_apply, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, mul_comm (q j) (p j)]
  have hMr : M (1 - p * q) * M r = M (1 - p) := by
    rw [← hM h1pq_box hr_box]
    exact congr_arg M (one_sub_mul_mul_one_sub_div_one_sub_mul hp hq_box)
  have hMs : M (1 - p * q) * M s = M (1 - q) := by
    rw [← hM h1pq_box hs_box]
    exact congr_arg M (one_sub_mul_mul_one_sub_snd_div_one_sub_mul hp hq_box)
  have hM1r : M (1 - p * q) * M (1 - r) = M p * M (1 - q) := by
    have hmul : (1 - p * q) * (1 - r) = p * (1 - q) := by
      have h1r : 1 - r = p * s := one_sub_one_sub_div_one_sub_mul hp hq_box
      rw [h1r, mul_left_comm, one_sub_mul_mul_one_sub_snd_div_one_sub_mul hp hq_box]
    rw [← hM h1pq_box h1r_box, hmul, hM hp_box h1q_box]
  have hM1s : M (1 - p * q) * M (1 - s) = M (1 - p) * M q := by
    have hmul : (1 - p * q) * (1 - s) = (1 - p) * q := by
      rw [h1s_eq, ← mul_assoc, one_sub_mul_mul_one_sub_div_one_sub_mul hp hq_box]
    rw [← hM h1pq_box h1s_box, hmul, hM h1p_box hq_box]
  have e_qp : stabAuxF k M f q p = f (1 - q) + M q * f p - f (p * q) - M (1 - p * q) * f s := by
    rw [stabAuxF_apply, hqp, hqp_div]
  have e_pq : stabAuxF k M f p q = f (1 - p) + M p * f q - f (p * q) - M (1 - p * q) * f r :=
    rfl
  have e_rq : stabAuxF k M f r q = f (1 - r) + M r * f q - f (1 - s) - M s * f p := by
    rw [stabAuxF_apply, hrinv, ← h1s_eq, sub_sub_cancel]
  change (M q + M (1 - q) - 1) * (f p - f 1 * M p) -
      (M p + M (1 - p) - 1) * (f q - f 1 * M q) =
    stabAuxF k M f q p - stabAuxF k M f p q -
      stabAuxF k M f q 1 + stabAuxF k M f p 1 +
      M (1 - p * q) *
        (stabAuxF k M f r 1 - stabAuxF k M f s 1 - stabAuxF k M f r q)
  rw [e_qp, e_pq, stabAuxF_apply_one M f hq, stabAuxF_apply_one M f hp,
    stabAuxF_apply_one M f hr, stabAuxF_apply_one M f hs, e_rq]
  calc
    (M q + M (1 - q) - 1) * (f p - f 1 * M p) -
        (M p + M (1 - p) - 1) * (f q - f 1 * M q)
      = (f (1 - q) + M q * f p - f (p * q) - M (1 - p * q) * f s) -
          (f (1 - p) + M p * f q - f (p * q) - M (1 - p * q) * f r) -
          (f (1 - q) + M q * f 1 - f q - M (1 - q) * f 1) +
          (f (1 - p) + M p * f 1 - f p - M (1 - p) * f 1) +
          ((M (1 - p * q) * M r) * f 1 - M (1 - p * q) * f r -
            (M (1 - p * q) * M (1 - r)) * f 1 -
            (M (1 - p * q) * M s) * f 1 + M (1 - p * q) * f s +
            (M (1 - p * q) * M (1 - s)) * f 1 -
            (M (1 - p * q) * M r) * f q + (M (1 - p * q) * M s) * f p) := by
        rw [hMr, hMs, hM1r, hM1s]
        ring
    _ = _ := by ring

private lemma abs_seven_term_le {a₁ a₂ a₃ a₄ a₅ a₆ a₇ m ε : ℝ}
    (h₁ : |a₁| ≤ ε) (h₂ : |a₂| ≤ ε) (h₃ : |a₃| ≤ ε) (h₄ : |a₄| ≤ ε)
    (h₅ : |a₅| ≤ ε) (h₆ : |a₆| ≤ ε) (h₇ : |a₇| ≤ ε) (hm : 0 ≤ m) :
    |a₁ - a₂ - a₃ + a₄ + m * (a₅ - a₆ - a₇)| ≤ 4 * ε + 3 * ε * m := by
  have h14 : |a₁ - a₂ - a₃ + a₄| ≤ 4 * ε := by
    have t1 := abs_add_le (a₁ - a₂ - a₃) a₄
    have t2 := abs_sub (a₁ - a₂) a₃
    have t3 := abs_sub a₁ a₂
    linarith
  have h57 : |a₅ - a₆ - a₇| ≤ 3 * ε := by
    have t1 := abs_sub (a₅ - a₆) a₇
    have t2 := abs_sub a₅ a₆
    linarith
  have hm57 : |m * (a₅ - a₆ - a₇)| ≤ m * (3 * ε) := by
    rw [abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left h57 hm
  have htot := abs_add_le (a₁ - a₂ - a₃ + a₄) (m * (a₅ - a₆ - a₇))
  linarith

/-- Cross-difference inequality on $]0, 1[^k$: for $M$ multiplicative on $[0, 1]^k$, $f$ an
$\varepsilon$-approximate solution on $D_k$, and $p, q \in ]0, 1[^k$, the cross-difference is
bounded in absolute value by $4\varepsilon + 3\varepsilon M(\mathbf{1} - p q)$. -/
theorem abs_stab_cross_le {k : ℕ} {M f : (Fin k → ℝ) → ℝ} {ε : ℝ}
    (hM : IsMultOnBox k M) (hf : IsApproxMultInfoSolution k M ε f)
    {p q : Fin k → ℝ} (hp : p ∈ openUnitBoxVec k) (hq : q ∈ openUnitBoxVec k) :
    |(M q + M (1 - q) - 1) * (f p - f 1 * M p) -
        (M p + M (1 - p) - 1) * (f q - f 1 * M q)| ≤
      4 * ε + 3 * ε * M (1 - p * q) := by
  have hp_box : p ∈ unitBoxVec k := openUnitBoxVec_subset_unitBoxVec k hp
  have hq_box : q ∈ unitBoxVec k := openUnitBoxVec_subset_unitBoxVec k hq
  have hr : (1 - p) / (1 - p * q) ∈ openUnitBoxVec k :=
    one_sub_div_one_sub_mul_mem_openUnitBoxVec hp hq
  have hs : (1 - q) / (1 - p * q) ∈ openUnitBoxVec k := by
    have hs' := one_sub_div_one_sub_mul_mem_openUnitBoxVec hq hp
    have heq : (fun j ↦ (1 - q j) / (1 - q j * p j)) = (1 - q) / (1 - p * q) := by
      funext j
      simp only [Pi.div_apply, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, mul_comm (q j) (p j)]
    rwa [heq] at hs'
  have h1pq_box : 1 - p * q ∈ unitBoxVec k :=
    one_sub_mem_unitBoxVec_iff.mpr (mul_mem_unitBoxVec hp_box hq_box)
  rw [stabAuxF_seven_term_eq hM f hp hq]
  exact abs_seven_term_le
    (abs_stabAuxF_le_of_isApproxMultInfoSolution hf hq hp_box)
    (abs_stabAuxF_le_of_isApproxMultInfoSolution hf hp hq_box)
    (abs_stabAuxF_le_of_isApproxMultInfoSolution hf hq one_mem_unitBoxVec)
    (abs_stabAuxF_le_of_isApproxMultInfoSolution hf hp one_mem_unitBoxVec)
    (abs_stabAuxF_le_of_isApproxMultInfoSolution hf hr one_mem_unitBoxVec)
    (abs_stabAuxF_le_of_isApproxMultInfoSolution hf hs one_mem_unitBoxVec)
    (abs_stabAuxF_le_of_isApproxMultInfoSolution hf hr hq_box)
    (hM.nonneg h1pq_box)

/-! ### Stability Bound Function $K(x)$ and Repaired Main Theorem -/

/-- **Equation (16)** (`main.tex:294-301`): stability error bound function
$K(x) = (4\varepsilon + 3\varepsilon M(\mathbf{1} - x q^*)) /
|M(q^*) + M(\mathbf{1} - q^*) - 1|$
associated with a witness $q^* \in \mathbb{R}^k$ and tolerance $\varepsilon \in \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def stabilityBoundK (k : ℕ) (M : (Fin k → ℝ) → ℝ) (ε : ℝ) (qstar x : Fin k → ℝ) : ℝ :=
  (4 * ε + 3 * ε * M (1 - x * qstar)) / |M qstar + M (1 - qstar) - 1|

lemma stabilityBoundK_def (k : ℕ) (M : (Fin k → ℝ) → ℝ) (ε : ℝ) (qstar : Fin k → ℝ) :
    stabilityBoundK k M ε qstar =
      fun x ↦ (4 * ε + 3 * ε * M (1 - x * qstar)) / |M qstar + M (1 - qstar) - 1| := by
  rfl

@[simp, grind =]
lemma stabilityBoundK_apply (k : ℕ) (M : (Fin k → ℝ) → ℝ) (ε : ℝ) (qstar x : Fin k → ℝ) :
    stabilityBoundK k M ε qstar x =
      (4 * ε + 3 * ε * M (1 - x * qstar)) / |M qstar + M (1 - qstar) - 1| := by
  rfl

/-- For $\varepsilon \ge 0$, $M$ multiplicative on $[0, 1]^k$, and $q^*, x \in [0, 1]^k$, the
stability bound `stabilityBoundK` is nonnegative. -/
lemma stabilityBoundK_nonneg {k : ℕ} {M : (Fin k → ℝ) → ℝ} {ε : ℝ} {qstar x : Fin k → ℝ}
    (hε : 0 ≤ ε) (hM : IsMultOnBox k M) (hq : qstar ∈ unitBoxVec k) (hx : x ∈ unitBoxVec k) :
    0 ≤ stabilityBoundK k M ε qstar x := by
  rw [stabilityBoundK_apply]
  have h1xq : 1 - x * qstar ∈ unitBoxVec k :=
    one_sub_mem_unitBoxVec_iff.mpr (mul_mem_unitBoxVec hx hq)
  have hM_nn : 0 ≤ M (1 - x * qstar) := hM.nonneg h1xq
  exact div_nonneg (by nlinarith) (abs_nonneg _)

/-- When $\varepsilon = 0$, the stability bound `stabilityBoundK` vanishes identically. -/
lemma stabilityBoundK_zero (k : ℕ) (M : (Fin k → ℝ) → ℝ) (qstar x : Fin k → ℝ) :
    stabilityBoundK k M 0 qstar x = 0 := by
  simp

/-- **Theorem 3.1** (`main.tex:189-205`, Eqs. (6)–(7)):
repaired Hyers–Ulam stability theorem on $]0, 1[^k$. If $M$ is multiplicative on $[0, 1]^k$,
$q^* \in ]0, 1[^k$ satisfies $M(q^*) + M(\mathbf{1} - q^*) \neq 1$, and $f$ is an
$\varepsilon$-approximate solution of the fundamental equation of information of multiplicative
type $M$ on $D_k$, then there exist $a, b \in \mathbb{R}$ such that
$|f(x) - (a M(x) + b (M(\mathbf{1} - x) - 1))| \le K(x)$ for all $x \in ]0, 1[^k$. -/
theorem exists_abs_sub_multInfoModel_le_of_openWitness {k : ℕ} {M f : (Fin k → ℝ) → ℝ} {ε : ℝ}
    (hM : IsMultOnBox k M) {qstar : Fin k → ℝ} (hq : qstar ∈ openUnitBoxVec k)
    (hq_ne : M qstar + M (1 - qstar) ≠ 1) (hf : IsApproxMultInfoSolution k M ε f) :
    ∃ a b : ℝ, ∀ ⦃x : Fin k → ℝ⦄, x ∈ openUnitBoxVec k →
      |f x - multInfoModel a b M x| ≤ stabilityBoundK k M ε qstar x := by
  let d : ℝ := M qstar + M (1 - qstar) - 1
  have hd : d ≠ 0 := sub_ne_zero.mpr hq_ne
  let b : ℝ := (f qstar - f 1 * M qstar) / d
  let a : ℝ := f 1 + b
  refine ⟨a, b, fun x hx ↦ ?_⟩
  have hident :
      f x - multInfoModel a b M x =
        (d * (f x - f 1 * M x) - (M x + M (1 - x) - 1) * (f qstar - f 1 * M qstar)) / d := by
    rw [multInfoModel_apply]
    dsimp only [a, b]
    field_simp [hd]
    ring
  rw [hident, abs_div, stabilityBoundK_apply]
  exact div_le_div_of_nonneg_right (abs_stab_cross_le hM hf hx hq) (abs_nonneg d)

/-- **Theorem 3.1** (1D specialization, `main.tex:189-205`, Eqs. (6)–(7)): for $k = 1$, if $M$ is
multiplicative on $[0, 1]^1$ and not additive on $D_1$, and $f$ is an $\varepsilon$-approximate
solution on $D_1$, then there exist an interior witness $q^* \in ]0, 1[^1$ with
$M(q^*) + M(\mathbf{1} - q^*) \neq 1$ and scalars $a, b \in \mathbb{R}$ satisfying the stability
bound on $]0, 1[^1$. -/
theorem exists_abs_sub_multInfoModel_le_one {M f : (Fin 1 → ℝ) → ℝ} {ε : ℝ}
    (hM : IsMultOnBox 1 M) (hnot : ¬ IsAddOnSubsimplex 1 M)
    (hf : IsApproxMultInfoSolution 1 M ε f) :
    ∃ qstar ∈ openUnitBoxVec 1, M qstar + M (1 - qstar) ≠ 1 ∧
      ∃ a b : ℝ, ∀ ⦃x : Fin 1 → ℝ⦄, x ∈ openUnitBoxVec 1 →
        |f x - multInfoModel a b M x| ≤ stabilityBoundK 1 M ε qstar x := by
  obtain ⟨qstar, hq, hq_ne⟩ := exists_open_add_one_sub_ne_one_of_not_isAddOnSubsimplex_one hM hnot
  exact ⟨qstar, hq, hq_ne, exists_abs_sub_multInfoModel_le_of_openWitness hM hq hq_ne hf⟩

/-! ### Exact Solutions ($\varepsilon = 0$), Uniform Bounds, and Superstability -/

/-- **Corollary 3.1** (`main.tex:305-308`): general solution on $]0, 1[^k$ given an interior
witness $q^*$: every exact solution $f$ of the fundamental equation of information of
multiplicative type $M$ on $D_k$ agrees on $]0, 1[^k$ with `multInfoModel a b M` for some
$a, b \in \mathbb{R}$. -/
theorem exists_eq_multInfoModel_on_openUnitBoxVec_of_isMultInfoSolution {k : ℕ}
    {M f : (Fin k → ℝ) → ℝ} (hM : IsMultOnBox k M) {qstar : Fin k → ℝ}
    (hq : qstar ∈ openUnitBoxVec k) (hq_ne : M qstar + M (1 - qstar) ≠ 1)
    (hf : IsMultInfoSolution k M f) :
    ∃ a b : ℝ, ∀ ⦃x : Fin k → ℝ⦄, x ∈ openUnitBoxVec k → f x = multInfoModel a b M x := by
  have hf0 : IsApproxMultInfoSolution k M 0 f :=
    isMultInfoSolution_iff_isApproxMultInfoSolution_zero.mp hf
  obtain ⟨a, b, hab⟩ := exists_abs_sub_multInfoModel_le_of_openWitness hM hq hq_ne hf0
  refine ⟨a, b, fun x hx ↦ ?_⟩
  have hle := hab hx
  rw [stabilityBoundK_zero, abs_nonpos_iff, sub_eq_zero] at hle
  exact hle

/-- **Corollary 3.1** (1D specialization, `main.tex:305-308`): in dimension $k = 1$, if $M$ is
multiplicative on $[0, 1]^1$ and not additive on $D_1$, every exact solution $f$ on $D_1$ agrees on
$]0, 1[^1$ with `multInfoModel a b M` for some $a, b \in \mathbb{R}$. -/
theorem exists_eq_multInfoModel_on_openUnitBoxVec_one_of_isMultInfoSolution
    {M f : (Fin 1 → ℝ) → ℝ} (hM : IsMultOnBox 1 M) (hnot : ¬ IsAddOnSubsimplex 1 M)
    (hf : IsMultInfoSolution 1 M f) :
    ∃ a b : ℝ, ∀ ⦃x : Fin 1 → ℝ⦄, x ∈ openUnitBoxVec 1 → f x = multInfoModel a b M x := by
  obtain ⟨qstar, hq, hq_ne⟩ := exists_open_add_one_sub_ne_one_of_not_isAddOnSubsimplex_one hM hnot
  exact exists_eq_multInfoModel_on_openUnitBoxVec_of_isMultInfoSolution hM hq hq_ne hf

/-- Any function agreeing with `multInfoModel a b M` on $[0, 1]^k$ for a multiplicative function
$M$ solves the fundamental equation of information on $D_k$. -/
theorem isMultInfoSolution_of_eq_multInfoModel_on_unitBoxVec {k : ℕ}
    {M f : (Fin k → ℝ) → ℝ} {a b : ℝ} (hM : IsMultOnBox k M)
    (hf : ∀ ⦃x : Fin k → ℝ⦄, x ∈ unitBoxVec k → f x = multInfoModel a b M x) :
    IsMultInfoSolution k M f := by
  intro x y hxy
  have hsol := isMultInfoSolution_multInfoModel a b hM hxy
  have hx : x ∈ unitBoxVec k := fst_mem_unitBoxVec_of_mem_subsimplexVec hxy
  have hy : y ∈ unitBoxVec k := snd_mem_unitBoxVec_of_mem_subsimplexVec hxy
  have hyx : (fun j ↦ y j / (1 - x j)) ∈ unitBoxVec k :=
    div_one_sub_fst_mem_unitBoxVec_of_mem_subsimplexVec hxy
  have hxy' : (fun j ↦ x j / (1 - y j)) ∈ unitBoxVec k :=
    div_one_sub_fst_mem_unitBoxVec_of_mem_subsimplexVec (swap_mem_subsimplexVec hxy)
  rw [multInfoLHS_apply, multInfoLHS_apply, hf hx, hf hy, hf hyx, hf hxy']
  simpa only [multInfoLHS_apply] using hsol

/-- Characterization of restrictions of exact solutions on $D_k$ to the open box $]0, 1[^k$: under
an interior witness $q^*$ with $M(q^*) + M(\mathbf{1} - q^*) \neq 1$, a function $f$ coincides on
$]0, 1[^k$ with an exact solution $g$ on $D_k$ if and only if $f$ coincides on $]0, 1[^k$ with
`multInfoModel a b M` for some $a, b \in \mathbb{R}$. -/
theorem exists_isMultInfoSolution_eq_on_openUnitBoxVec_iff {k : ℕ}
    {M f : (Fin k → ℝ) → ℝ} (hM : IsMultOnBox k M) {qstar : Fin k → ℝ}
    (hq : qstar ∈ openUnitBoxVec k) (hq_ne : M qstar + M (1 - qstar) ≠ 1) :
    (∃ g : (Fin k → ℝ) → ℝ, IsMultInfoSolution k M g ∧
        ∀ ⦃x : Fin k → ℝ⦄, x ∈ openUnitBoxVec k → f x = g x) ↔
      ∃ a b : ℝ, ∀ ⦃x : Fin k → ℝ⦄, x ∈ openUnitBoxVec k → f x = multInfoModel a b M x := by
  constructor
  · rintro ⟨g, hg, hfg⟩
    obtain ⟨a, b, hab⟩ :=
      exists_eq_multInfoModel_on_openUnitBoxVec_of_isMultInfoSolution hM hq hq_ne hg
    exact ⟨a, b, fun x hx ↦ (hfg hx).trans (hab hx)⟩
  · rintro ⟨a, b, hab⟩
    exact ⟨multInfoModel a b M, isMultInfoSolution_multInfoModel a b hM, hab⟩

/-- Sharpness witness showing that agreement with `multInfoModel a b M` on the open box $]0, 1[^1$
alone does not imply `IsMultInfoSolution 1 M f` on $D_1$ without boundary compatibility at
$\mathbf{1}$. -/
theorem not_isMultInfoSolution_of_eq_multInfoModel_on_openUnitBoxVec :
    ∃ M f : (Fin 1 → ℝ) → ℝ,
      IsMultOnBox 1 M ∧ ¬ IsAddOnSubsimplex 1 M ∧
      (∃ qstar ∈ openUnitBoxVec 1, M qstar + M (1 - qstar) ≠ 1) ∧
      (∃ a b : ℝ, ∀ ⦃x : Fin 1 → ℝ⦄, x ∈ openUnitBoxVec 1 → f x = multInfoModel a b M x) ∧
      ¬ IsMultInfoSolution 1 M f := by
  classical
  let M : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 * x 0
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ if x = 1 then 1 else 0
  refine ⟨M, f, (isMultOnBox_proj 0).mul (isMultOnBox_proj 0), ?_, ?_, ?_, ?_⟩
  · intro hA
    have hsub : ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)), (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) ∈
        subsimplexVec 1 := by
      rw [mem_subsimplexVec_iff]
      refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun _ ↦ by norm_num⟩
    have h := hA hsub
    simp only [M, Pi.add_apply] at h
    norm_num at h
  · refine ⟨fun _ ↦ (1 / 2 : ℝ), mem_openUnitBoxVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
      ?_⟩
    simp only [M, Pi.sub_apply, Pi.one_apply]
    norm_num
  · refine ⟨0, 0, fun x hx ↦ ?_⟩
    have hx1 : x ≠ 1 := by
      intro h1
      have hlt := (mem_openUnitBoxVec_iff.mp hx 0).2
      rw [h1] at hlt
      norm_num at hlt
    simp [f, hx1, multInfoModel_apply]
  · intro hsol
    let x : Fin 1 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let y : Fin 1 → ℝ := fun _ ↦ (2 / 3 : ℝ)
    have hxy : (x, y) ∈ subsimplexVec 1 := by
      rw [mem_subsimplexVec_iff]
      refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun _ ↦ by norm_num⟩
    have heq := hsol hxy
    have hx_ne : x ≠ 1 := by
      intro h1
      have h := congr_fun h1 0
      norm_num [x] at h
    have hy_ne : y ≠ 1 := by
      intro h1
      have h := congr_fun h1 0
      norm_num [y] at h
    have hdiv1 : (fun j : Fin 1 ↦ y j / (1 - x j)) = 1 := by
      funext j
      norm_num [x, y]
    have hdiv2 : (fun j : Fin 1 ↦ x j / (1 - y j)) = 1 := by
      funext j
      norm_num [x, y]
    simp only [multInfoLHS_apply, hdiv1, hdiv2, f, hx_ne, hy_ne, ↓reduceIte, M, x, y,
      Pi.sub_apply, Pi.one_apply] at heq
    norm_num at heq

/-- **Corollary 3.2** (`main.tex:310-321`): uniform stability bound for bounded
multiplicative functions. If $M$ is multiplicative on $[0, 1]^k$ with $M(x) \le B$ for all
$x \in [0, 1]^k$, $q^* \in ]0, 1[^k$ satisfies $M(q^*) + M(\mathbf{1} - q^*) \neq 1$, and $f$ is
an $\varepsilon$-approximate solution on $D_k$, then there exist $a, b \in \mathbb{R}$ such that
$|f(x) - \mathrm{multInfoModel}\; a\; b\; M\; x| \le
|M(q^*) + M(\mathbf{1} - q^*) - 1|^{-1} (4\varepsilon + 3 B \varepsilon)$
for all $x \in ]0, 1[^k$. -/
theorem exists_abs_sub_multInfoModel_le_const_of_bddAbove {k : ℕ} {M f : (Fin k → ℝ) → ℝ}
    {ε B : ℝ} (hM : IsMultOnBox k M) (hB : ∀ x ∈ unitBoxVec k, M x ≤ B)
    {qstar : Fin k → ℝ} (hq : qstar ∈ openUnitBoxVec k)
    (hq_ne : M qstar + M (1 - qstar) ≠ 1) (hf : IsApproxMultInfoSolution k M ε f) :
    ∃ a b : ℝ, ∀ ⦃x : Fin k → ℝ⦄, x ∈ openUnitBoxVec k →
      |f x - multInfoModel a b M x| ≤
        |M qstar + M (1 - qstar) - 1|⁻¹ * (4 * ε + 3 * B * ε) := by
  have hε : 0 ≤ ε := hf.nonneg
  obtain ⟨a, b, hab⟩ := exists_abs_sub_multInfoModel_le_of_openWitness hM hq hq_ne hf
  refine ⟨a, b, fun x hx ↦ (hab hx).trans ?_⟩
  have h1xq : 1 - x * qstar ∈ unitBoxVec k :=
    one_sub_mem_unitBoxVec_iff.mpr
      (mul_mem_unitBoxVec (openUnitBoxVec_subset_unitBoxVec k hx)
        (openUnitBoxVec_subset_unitBoxVec k hq))
  have hMB : M (1 - x * qstar) ≤ B := hB (1 - x * qstar) h1xq
  rw [stabilityBoundK_apply, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr (abs_nonneg _))

/-- **Hyers–Ulam stability for bounded multiplicative functions**: under the hypotheses of
`exists_abs_sub_multInfoModel_le_const_of_bddAbove`, there exists an exact solution $g$ of the
fundamental equation of information of multiplicative type $M$ on $D_k$ uniformly within
$|M(q^*) + M(\mathbf{1} - q^*) - 1|^{-1} (4\varepsilon + 3 B \varepsilon)$ of $f$ on $]0, 1[^k$. -/
theorem exists_isMultInfoSolution_abs_sub_le_const_of_bddAbove {k : ℕ} {M f : (Fin k → ℝ) → ℝ}
    {ε B : ℝ} (hM : IsMultOnBox k M) (hB : ∀ x ∈ unitBoxVec k, M x ≤ B)
    {qstar : Fin k → ℝ} (hq : qstar ∈ openUnitBoxVec k)
    (hq_ne : M qstar + M (1 - qstar) ≠ 1) (hf : IsApproxMultInfoSolution k M ε f) :
    ∃ g : (Fin k → ℝ) → ℝ, IsMultInfoSolution k M g ∧
      ∀ ⦃x : Fin k → ℝ⦄, x ∈ openUnitBoxVec k →
        |f x - g x| ≤ |M qstar + M (1 - qstar) - 1|⁻¹ * (4 * ε + 3 * B * ε) := by
  obtain ⟨a, b, hab⟩ := exists_abs_sub_multInfoModel_le_const_of_bddAbove hM hB hq hq_ne hf
  exact ⟨multInfoModel a b M, isMultInfoSolution_multInfoModel a b hM, hab⟩

/-- **Uniform boundedness of approximate solutions on $]0, 1[^k$**: if $M$ is multiplicative on
$[0, 1]^k$ with $M(x) \le B$ for all $x \in [0, 1]^k$, $q^* \in ]0, 1[^k$ satisfies
$M(q^*) + M(\mathbf{1} - q^*) \neq 1$, and $f$ is an $\varepsilon$-approximate solution on $D_k$,
then $f$ is uniformly bounded on the open box $]0, 1[^k$. -/
theorem exists_abs_le_const_on_openUnitBoxVec_of_bddAbove {k : ℕ} {M f : (Fin k → ℝ) → ℝ}
    {ε B : ℝ} (hM : IsMultOnBox k M) (hB : ∀ x ∈ unitBoxVec k, M x ≤ B)
    {qstar : Fin k → ℝ} (hq : qstar ∈ openUnitBoxVec k)
    (hq_ne : M qstar + M (1 - qstar) ≠ 1) (hf : IsApproxMultInfoSolution k M ε f) :
    ∃ C : ℝ, ∀ ⦃x : Fin k → ℝ⦄, x ∈ openUnitBoxVec k → |f x| ≤ C := by
  obtain ⟨a, b, hab⟩ := exists_abs_sub_multInfoModel_le_const_of_bddAbove hM hB hq hq_ne hf
  let D : ℝ := |M qstar + M (1 - qstar) - 1|⁻¹ * (4 * ε + 3 * B * ε)
  refine ⟨|a| * B + |b| * (B + 1) + D, fun x hx ↦ ?_⟩
  have hx_box : x ∈ unitBoxVec k := openUnitBoxVec_subset_unitBoxVec k hx
  have h1x_box : 1 - x ∈ unitBoxVec k := one_sub_mem_unitBoxVec_iff.mpr hx_box
  have h1 : |a * M x| ≤ |a| * B := by
    rw [abs_mul, abs_of_nonneg (hM.nonneg hx_box)]
    exact mul_le_mul_of_nonneg_left (hB x hx_box) (abs_nonneg a)
  have h2 : |b * (M (1 - x) - 1)| ≤ |b| * (B + 1) := by
    rw [abs_mul]
    have hsub : |M (1 - x) - 1| ≤ B + 1 :=
      abs_le.mpr ⟨by linarith [hM.nonneg h1x_box, hB (1 - x) h1x_box],
        by linarith [hM.nonneg h1x_box, hB (1 - x) h1x_box]⟩
    exact mul_le_mul_of_nonneg_left hsub (abs_nonneg b)
  have hmod : |multInfoModel a b M x| ≤ |a| * B + |b| * (B + 1) := by
    rw [multInfoModel_apply]
    linarith [abs_add_le (a * M x) (b * (M (1 - x) - 1))]
  have htri : |f x| ≤ |f x - multInfoModel a b M x| + |multInfoModel a b M x| := by
    simpa [sub_add_cancel] using abs_add_le (f x - multInfoModel a b M x) (multInfoModel a b M x)
  linarith [hab hx]

/-- **Corollary 3.3** (`main.tex:323-330`): superstability on $]0, 1[^k$ for bounded
multiplicative functions. If $M$ is multiplicative on $[0, 1]^k$ with $M(x) \le B$ on $[0, 1]^k$,
$q^* \in ]0, 1[^k$ satisfies $M(q^*) + M(\mathbf{1} - q^*) \neq 1$, and $f$ is an
$\varepsilon$-approximate solution on $D_k$, then $f$ is either uniformly bounded on $]0, 1[^k$ or
an exact solution on $D_k$. On $]0, 1[^k$, the boundedness alternative always holds via
`exists_abs_le_const_on_openUnitBoxVec_of_bddAbove`. -/
theorem exists_abs_le_on_openUnitBoxVec_or_isMultInfoSolution_of_bddAbove
    {k : ℕ} {M f : (Fin k → ℝ) → ℝ} {ε B : ℝ} (hM : IsMultOnBox k M)
    (hB : ∀ x ∈ unitBoxVec k, M x ≤ B) {qstar : Fin k → ℝ} (hq : qstar ∈ openUnitBoxVec k)
    (hq_ne : M qstar + M (1 - qstar) ≠ 1) (hf : IsApproxMultInfoSolution k M ε f) :
    (∃ C : ℝ, ∀ ⦃x : Fin k → ℝ⦄, x ∈ openUnitBoxVec k → |f x| ≤ C) ∨
      IsMultInfoSolution k M f :=
  Or.inl (exists_abs_le_const_on_openUnitBoxVec_of_bddAbove hM hB hq hq_ne hf)

/-- **Corollary 3.3** (1D specialization, `main.tex:323-330`): superstability on $]0, 1[^1$. If
$M$ is multiplicative on $[0, 1]^1$, not additive on $D_1$, and bounded above by $B$ on
$[0, 1]^1$, then every $\varepsilon$-approximate solution $f$ on $D_1$ is either uniformly bounded
on $]0, 1[^1$ or an exact solution on $D_1$. -/
theorem exists_abs_le_on_openUnitBoxVec_or_isMultInfoSolution_one_of_bddAbove
    {M f : (Fin 1 → ℝ) → ℝ} {ε B : ℝ} (hM : IsMultOnBox 1 M)
    (hnot : ¬ IsAddOnSubsimplex 1 M) (hB : ∀ x ∈ unitBoxVec 1, M x ≤ B)
    (hf : IsApproxMultInfoSolution 1 M ε f) :
    (∃ C : ℝ, ∀ ⦃x : Fin 1 → ℝ⦄, x ∈ openUnitBoxVec 1 → |f x| ≤ C) ∨
      IsMultInfoSolution 1 M f := by
  obtain ⟨qstar, hq, hq_ne⟩ := exists_open_add_one_sub_ne_one_of_not_isAddOnSubsimplex_one hM hnot
  exact exists_abs_le_on_openUnitBoxVec_or_isMultInfoSolution_of_bddAbove hM hB hq hq_ne hf

/-! ### Bridge to Maksa's Power-Function Stability ($M(x) = x^\alpha$, $0 < \alpha \neq 1$) -/

/-- For every exponent $\alpha \in \mathbb{R}$, the one-dimensional power function
$x \mapsto (x_0)^\alpha$ is multiplicative on $[0, 1]^1$. -/
theorem isMultOnBox_rpow_one (α : ℝ) :
    IsMultOnBox 1 (fun x ↦ (x 0) ^ α) := by
  intro x y hx hy
  exact Real.mul_rpow (mem_unitBoxVec_iff.mp hx 0).1 (mem_unitBoxVec_iff.mp hy 0).1

/-- For every $\alpha \neq 1$, the one-dimensional power function $x \mapsto (x_0)^\alpha$ is not
additive on $D_1$. -/
theorem not_isAddOnSubsimplex_rpow_one {α : ℝ} (hα1 : α ≠ 1) :
    ¬ IsAddOnSubsimplex 1 (fun x ↦ (x 0) ^ α) := by
  intro hA
  have hsub : ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)), (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) ∈
      subsimplexVec 1 := by
    rw [mem_subsimplexVec_iff]
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ by norm_num⟩
  have heq := hA hsub
  simp only [Pi.add_apply] at heq
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, Real.one_rpow] at heq
  have hpow : (1 / 2 : ℝ) ^ α = (1 / 2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    linarith
  exact hα1 ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow)

/-- **Remark 3.1** (`main.tex:333-336`): Maksa's degree-$\alpha$ stability theorem via
multiplicative stability. For $0 < \alpha$ with $\alpha \neq 1$, if $f : \mathbb{R} \to \mathbb{R}$
satisfies $|\mathrm{parametricInfoLHS}\; \alpha\; f\; x\; y -
\mathrm{parametricInfoLHS}\; \alpha\; f\; y\; x| \le \varepsilon$
for all $(x, y) \in \overline{D}_2$ (`closedTriangle`), then there exist $c, d \in \mathbb{R}$ such
that $|f(x) - \mathrm{parametricInfoModel}\; \alpha\; c\; d\; x| \le
|2 \cdot (1 / 2)^\alpha - 1|^{-1} (7\varepsilon)$ for all $x \in (0, 1)$. -/
theorem exists_abs_sub_parametricInfoModel_le_of_rpow {α ε : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hα1 : α ≠ 1)
    (hf : ∀ ⦃x y : ℝ⦄, (x, y) ∈ closedTriangle →
      |parametricInfoLHS α f x y - parametricInfoLHS α f y x| ≤ ε) :
    ∃ c d : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |f x - parametricInfoModel α c d x| ≤ |2 * (1 / 2 : ℝ) ^ α - 1|⁻¹ * (7 * ε) := by
  let M : (Fin 1 → ℝ) → ℝ := fun u ↦ (u 0) ^ α
  let fVec : (Fin 1 → ℝ) → ℝ := fun u ↦ f (u 0)
  let qstar : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hM : IsMultOnBox 1 M := isMultOnBox_rpow_one α
  have hB : ∀ u ∈ unitBoxVec 1, M u ≤ 1 := fun u hu ↦
    Real.rpow_le_one (mem_unitBoxVec_iff.mp hu 0).1 (mem_unitBoxVec_iff.mp hu 0).2 hα.le
  have hq : qstar ∈ openUnitBoxVec 1 :=
    mem_openUnitBoxVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hq_val : M qstar + M (1 - qstar) = 2 * (1 / 2 : ℝ) ^ α := by
    simp only [M, qstar, Pi.sub_apply, Pi.one_apply]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    ring
  have hq_ne : M qstar + M (1 - qstar) ≠ 1 := by
    rw [hq_val]
    intro heq
    have hpow : (1 / 2 : ℝ) ^ α = (1 / 2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      linarith
    exact hα1 ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow)
  have hfVec : IsApproxMultInfoSolution 1 M ε fVec := by
    intro u v huv
    have huv' := mem_subsimplexVec_iff.mp huv
    have htri : (u 0, v 0) ∈ closedTriangle :=
      mem_closedTriangle_iff.mpr
        ⟨(huv'.1 0).1, (huv'.1 0).2, (huv'.2.1 0).1, (huv'.2.1 0).2, huv'.2.2 0⟩
    simpa only [multInfoLHS_apply, parametricInfoLHS_apply, M, fVec, Pi.sub_apply, Pi.one_apply]
      using hf htri
  obtain ⟨c, d, hcd⟩ :=
    exists_abs_sub_multInfoModel_le_const_of_bddAbove hM hB hq hq_ne hfVec
  refine ⟨c, d, fun x hx ↦ ?_⟩
  have hx_open : (fun _ : Fin 1 ↦ x) ∈ openUnitBoxVec 1 :=
    mem_openUnitBoxVec_iff.mpr fun _ ↦ hx
  have hbound := hcd hx_open
  have hmodel : multInfoModel c d M (fun _ ↦ x) = parametricInfoModel α c d x := by
    simp only [multInfoModel_apply, parametricInfoModel_apply, M, Pi.sub_apply, Pi.one_apply]
    ring
  rw [hmodel, hq_val, show 4 * ε + 3 * 1 * ε = 7 * ε by ring] at hbound
  exact hbound

/-! ### Counterexamples to Unguarded Source Statements -/

/-- **Boundary counterexample at $\mathbf{0}$ ($M \equiv 1$)**: for every dimension $k > 0$,
$M \equiv 1$ and $f = \mathbf{1}_{\{\mathbf{0}\}}$ with $\varepsilon = 0$ satisfy all hypotheses of
the main stability theorem in the source (`IsMultOnBox k 1`, `¬ IsAddOnSubsimplex k 1`, existence
of $q^* \in ]0, 1[^k$ with $M(q^*) + M(\mathbf{1} - q^*) \neq 1$, and
`IsApproxMultInfoSolution k 1 0 f`), yet no scalars $a, b \in \mathbb{R}$ satisfy the claimed
stability bound on $[0, 1[^k$ or $[0, 1]^k$. -/
theorem not_thm_main_const_one_boundary {k : ℕ} (hk : 0 < k) :
    ∃ f : (Fin k → ℝ) → ℝ,
      IsMultOnBox k 1 ∧ ¬ IsAddOnSubsimplex k 1 ∧
      (∃ qstar ∈ openUnitBoxVec k,
        (1 : (Fin k → ℝ) → ℝ) qstar + (1 : (Fin k → ℝ) → ℝ) (1 - qstar) ≠ 1) ∧
      IsApproxMultInfoSolution k 1 0 f ∧
      (∀ qstar : Fin k → ℝ, ¬ ∃ a b : ℝ, ∀ x ∈ halfOpenUnitBoxVec k,
        |f x - multInfoModel a b 1 x| ≤ stabilityBoundK k 1 0 qstar x) ∧
      ∀ qstar : Fin k → ℝ, ¬ ∃ a b : ℝ, ∀ x ∈ unitBoxVec k,
        |f x - multInfoModel a b 1 x| ≤ stabilityBoundK k 1 0 qstar x := by
  classical
  let f : (Fin k → ℝ) → ℝ := fun x ↦ if x = 0 then 1 else 0
  have hnot_ho : ∀ qstar : Fin k → ℝ, ¬ ∃ a b : ℝ, ∀ x ∈ halfOpenUnitBoxVec k,
      |f x - multInfoModel a b 1 x| ≤ stabilityBoundK k 1 0 qstar x := by
    rintro qstar ⟨a, b, hab⟩
    have h0_mem : (0 : Fin k → ℝ) ∈ halfOpenUnitBoxVec k :=
      mem_halfOpenUnitBoxVec_iff.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩
    have hhalf_mem : (fun _ : Fin k ↦ (1 / 2 : ℝ)) ∈ halfOpenUnitBoxVec k :=
      mem_halfOpenUnitBoxVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
    have hhalf_ne : (fun _ : Fin k ↦ (1 / 2 : ℝ)) ≠ 0 := by
      intro heq
      have h := congr_fun heq ⟨0, hk⟩
      norm_num at h
    have h0 := hab 0 h0_mem
    have hhalf := hab (fun _ ↦ 1 / 2) hhalf_mem
    simp only [stabilityBoundK_zero, multInfoModel_apply, Pi.one_apply, sub_self, mul_zero,
      add_zero, mul_one, abs_nonpos_iff, sub_eq_zero, f, ↓reduceIte, hhalf_ne] at h0 hhalf
    linarith
  refine ⟨f, isMultOnBox_one k, ?_, ?_, ?_, hnot_ho, fun qstar ⟨a, b, hab⟩ ↦
    hnot_ho qstar ⟨a, b, fun x hx ↦ hab x (halfOpenUnitBoxVec_subset_unitBoxVec k hx)⟩⟩
  · intro hA
    have h0 := hA.apply_zero
    norm_num at h0
  · refine ⟨fun _ ↦ (1 / 2 : ℝ), mem_openUnitBoxVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
      ?_⟩
    norm_num
  · rw [← isMultInfoSolution_iff_isApproxMultInfoSolution_zero]
    intro x y hxy
    have hdiv_y : ((fun j ↦ y j / (1 - x j)) = 0) ↔ y = 0 := by
      constructor
      · intro hz
        funext j
        have hpos : 0 < 1 - x j := one_sub_fst_pos_of_mem_subsimplexVec hxy j
        have hzj := congr_fun hz j
        exact (div_eq_zero_iff.mp hzj).resolve_right hpos.ne'
      · rintro rfl
        funext j
        simp
    have hdiv_x : ((fun j ↦ x j / (1 - y j)) = 0) ↔ x = 0 := by
      constructor
      · intro hz
        funext j
        have hpos : 0 < 1 - y j :=
          one_sub_fst_pos_of_mem_subsimplexVec (swap_mem_subsimplexVec hxy) j
        have hzj := congr_fun hz j
        exact (div_eq_zero_iff.mp hzj).resolve_right hpos.ne'
      · rintro rfl
        funext j
        simp
    simp only [multInfoLHS_apply, Pi.one_apply, one_mul, f, hdiv_y, hdiv_x]
    exact add_comm _ _

/-- **Boundary counterexample at $\mathbf{1}$ ($M \equiv 0$)**: for every dimension $k > 0$,
$M \equiv 0$ and $f = \mathbf{1}_{\{\mathbf{1}\}}$ with $\varepsilon = 0$ satisfy
`IsMultOnBox k 0`, existence of $q^* \in ]0, 1[^k$ with $M(q^*) + M(\mathbf{1} - q^*) \neq 1$, and
`IsApproxMultInfoSolution k 0 0 f`, yet no scalars $a, b \in \mathbb{R}$ satisfy the stability
bound on the closed box $[0, 1]^k$. -/
theorem not_thm_main_const_zero_boundary {k : ℕ} (hk : 0 < k) :
    ∃ f : (Fin k → ℝ) → ℝ,
      IsMultOnBox k 0 ∧
      (∃ qstar ∈ openUnitBoxVec k,
        (0 : (Fin k → ℝ) → ℝ) qstar + (0 : (Fin k → ℝ) → ℝ) (1 - qstar) ≠ 1) ∧
      IsApproxMultInfoSolution k 0 0 f ∧
      ∀ qstar : Fin k → ℝ, ¬ ∃ a b : ℝ, ∀ x ∈ unitBoxVec k,
        |f x - multInfoModel a b 0 x| ≤ stabilityBoundK k 0 0 qstar x := by
  classical
  let f : (Fin k → ℝ) → ℝ := fun x ↦ if x = 1 then 1 else 0
  refine ⟨f, isMultOnBox_zero k, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ (1 / 2 : ℝ), mem_openUnitBoxVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
      ?_⟩
    norm_num
  · rw [← isMultInfoSolution_iff_isApproxMultInfoSolution_zero]
    intro x y hxy
    have hxy' := mem_subsimplexVec_iff.mp hxy
    have hx_ne : x ≠ 1 := by
      intro h1
      have hlt := (hxy'.1 ⟨0, hk⟩).2
      rw [h1] at hlt
      norm_num at hlt
    have hy_ne : y ≠ 1 := by
      intro h1
      have hlt := (hxy'.2.1 ⟨0, hk⟩).2
      rw [h1] at hlt
      norm_num at hlt
    simp [multInfoLHS_apply, f, hx_ne, hy_ne]
  · rintro qstar ⟨a, b, hab⟩
    have h0 := hab 0 zero_mem_unitBoxVec
    have h1 := hab 1 one_mem_unitBoxVec
    have h0_ne : (0 : Fin k → ℝ) ≠ 1 := by
      intro heq
      have h := congr_fun heq ⟨0, hk⟩
      norm_num at h
    simp only [stabilityBoundK_zero, multInfoModel_apply, Pi.zero_apply, mul_zero, zero_sub,
      mul_neg, mul_one, zero_add, abs_nonpos_iff, sub_eq_zero, f, h0_ne, ↓reduceIte] at h0 h1
    linarith

private lemma binEntropyExt_closedTriangle_eq {h : ℝ → ℝ} (hh0 : h 0 = 0) (hh1 : h 1 = 0)
    (hh : ∀ t ∈ Set.Ioo (0 : ℝ) 1, h t = -(t * Real.log t + (1 - t) * Real.log (1 - t)))
    {u v : ℝ} (huv : (u, v) ∈ closedTriangle) :
    h u + (1 - u) * h (v / (1 - u)) = h v + (1 - v) * h (u / (1 - v)) := by
  obtain ⟨hu0, hu1, hv0, hv1, hsum⟩ := mem_closedTriangle_iff.mp huv
  dsimp only at hu0 hu1 hv0 hv1 hsum
  rcases hu0.eq_or_lt with rfl | hu_pos
  · rw [hh0, zero_div, hh0, sub_zero, div_one]
    ring
  rcases hv0.eq_or_lt with rfl | hv_pos
  · rw [hh0, zero_div, hh0, sub_zero, div_one]
    ring
  rcases hsum.eq_or_lt with hdiag | hstrict
  · have h1u : 1 - u = v := by linarith
    have h1v : 1 - v = u := by linarith
    have hd1 : v / (1 - u) = 1 := by rw [h1u, div_self hv_pos.ne']
    have hd2 : u / (1 - v) = 1 := by rw [h1v, div_self hu_pos.ne']
    rw [hd1, hd2, hh1, mul_zero, mul_zero, add_zero, add_zero, hh u ⟨hu_pos, hu1⟩,
      hh v ⟨hv_pos, hv1⟩, h1u, h1v]
    ring
  · have hopen : (u, v) ∈ openTriangle := mem_openTriangle_iff.mpr ⟨hu_pos, hv_pos, hstrict⟩
    have hd1_mem := div_one_sub_fst_mem_Ioo_of_mem_openTriangle hopen
    have hd2_mem := div_one_sub_snd_mem_Ioo_of_mem_openTriangle hopen
    have hsol := isParametricInfoSolution_one_binEntropy.eq_of_mem_openTriangle hopen
    rw [Real.rpow_one, Real.rpow_one] at hsol
    rw [hh u ⟨hu_pos, hu1⟩, hh v ⟨hv_pos, hv1⟩, hh _ hd1_mem, hh _ hd2_mem]
    ring_nf at hsol ⊢
    exact hsol

/-- **Two-dimensional interior counterexample**: for $k = 2$, the function
$M(x_0, x_1) = x_0 \cdot \mathbf{1}_{x_1 \neq 0}$ and the first-coordinate Shannon binary entropy
$f(x_0, x_1) = -(x_0 \log x_0 + (1 - x_0) \log(1 - x_0))$ (extended by $0$ at $x_0 \in \{0, 1\}$)
satisfy `IsMultOnBox 2 M`, `¬ IsAddOnSubsimplex 2 M`, and `IsApproxMultInfoSolution 2 M 0 f`, yet
no scalars $a, b \in \mathbb{R}$ approximate (or match) $f$ by `multInfoModel a b M` even on the
open box $]0, 1[^2$. -/
theorem not_thm_main_dim_two_open :
    ∃ M f : (Fin 2 → ℝ) → ℝ,
      IsMultOnBox 2 M ∧ ¬ IsAddOnSubsimplex 2 M ∧ IsApproxMultInfoSolution 2 M 0 f ∧
      (¬ ∃ a b : ℝ, ∀ x ∈ openUnitBoxVec 2, f x = multInfoModel a b M x) ∧
      ∀ qstar : Fin 2 → ℝ, ¬ ∃ a b : ℝ, ∀ x ∈ openUnitBoxVec 2,
        |f x - multInfoModel a b M x| ≤ stabilityBoundK 2 M 0 qstar x := by
  classical
  let M : (Fin 2 → ℝ) → ℝ := fun x ↦ if x 1 = 0 then 0 else x 0
  let h : ℝ → ℝ := fun t ↦
    if t = 0 ∨ t = 1 then 0 else -(t * Real.log t + (1 - t) * Real.log (1 - t))
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ h (x 0)
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : h 1 = 0 := by simp [h]
  have hh : ∀ t ∈ Set.Ioo (0 : ℝ) 1, h t = -(t * Real.log t + (1 - t) * Real.log (1 - t)) := by
    intro t ht
    have ht_cond : ¬ (t = 0 ∨ t = 1) := by push Not; exact ⟨ht.1.ne', ht.2.ne⟩
    simp [h, ht_cond]
  have hnot_eq : ¬ ∃ a b : ℝ, ∀ x ∈ openUnitBoxVec 2, f x = multInfoModel a b M x := by
    rintro ⟨a, b, hab⟩
    apply not_exists_eq_parametricInfoModel_one_binEntropy
    refine ⟨a, b, fun t ht ↦ ?_⟩
    let x : Fin 2 → ℝ := ![t, 1 / 2]
    have hx : x ∈ openUnitBoxVec 2 := by
      rw [mem_openUnitBoxVec_iff]
      intro j
      fin_cases j
      · simpa [x] using ht
      · norm_num [x]
    have hfx := hab x hx
    have hx0 : x 0 = t := rfl
    have hx1 : x 1 ≠ 0 := by norm_num [x]
    have h1x1 : 1 - x 1 ≠ 0 := by norm_num [x]
    simp only [f, M, multInfoModel_apply, Pi.sub_apply, Pi.one_apply, hx0, hx1, h1x1,
      ↓reduceIte] at hfx
    rw [hh t ht] at hfx
    rw [parametricInfoModel_apply, Real.rpow_one, Real.rpow_one]
    linarith
  refine ⟨M, f, ?_, ?_, ?_, hnot_eq, fun qstar ⟨a, b, hab⟩ ↦ hnot_eq ⟨a, b, fun x hx ↦ ?_⟩⟩
  · intro x y _ _
    by_cases hx1 : x 1 = 0 <;> by_cases hy1 : y 1 = 0 <;>
      simp [M, hx1, hy1, mul_eq_zero]
  · intro hA
    let x : Fin 2 → ℝ := ![1 / 2, 0]
    let y : Fin 2 → ℝ := ![0, 1 / 2]
    have hxy : (x, y) ∈ subsimplexVec 2 := by
      rw [mem_subsimplexVec_iff]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> norm_num [x, y]
    have heq := hA hxy
    have hx_val : M x = 0 := by simp [M, x]
    have hy_val : M y = 0 := by simp [M, y]
    have hxy_val : M (x + y) = 1 / 2 := by
      have h1 : (x + y) 1 = 1 / 2 := by norm_num [x, y]
      have h0 : (x + y) 0 = 1 / 2 := by norm_num [x, y]
      simp [M, h1, h0]
    linarith
  · rw [← isMultInfoSolution_iff_isApproxMultInfoSolution_zero]
    intro x y hxy
    have hxy' := mem_subsimplexVec_iff.mp hxy
    have h1x1 : 1 - x 1 ≠ 0 := by linarith [(hxy'.1 1).2]
    have h1y1 : 1 - y 1 ≠ 0 := by linarith [(hxy'.2.1 1).2]
    have htri : (x 0, y 0) ∈ closedTriangle :=
      mem_closedTriangle_iff.mpr
        ⟨(hxy'.1 0).1, (hxy'.1 0).2, (hxy'.2.1 0).1, (hxy'.2.1 0).2, hxy'.2.2 0⟩
    simp only [multInfoLHS_apply, M, Pi.sub_apply, Pi.one_apply, h1x1, h1y1, ↓reduceIte, f]
    exact binEntropyExt_closedTriangle_eq hh0 hh1 hh htri
  · have hle := hab x hx
    rwa [stabilityBoundK_zero, abs_nonpos_iff, sub_eq_zero] at hle

/-- **Closed-box superstability counterexample in dimension $k = 2$ (Corollary 3.3)**: for every
$\varepsilon > 0$, taking $M = \mathbf{1}_{\{\mathbf{1}\}}$ on $[0, 1]^2$ (so $0 \le M \le 1$,
$M(\mathbf{0}) = 0$, $M(\mathbf{1}) = 1$, and $q^* = (1/2, 1/2)$ is an interior witness) and
$f(x_0, x_1) = x_0^{-1} \mathbf{1}_{x_1 = 1 \wedge x_0 > 0} +
(\varepsilon / 2) \mathbf{1}_{x = (1/2, 1/2)}$ gives an $\varepsilon$-approximate solution on $D_2$
that is neither bounded on $[0, 1]^2$ nor an exact solution on $D_2$. -/
theorem not_superstable_unitBoxVec_dim_two {ε : ℝ} (hε : 0 < ε) :
    ∃ M f : (Fin 2 → ℝ) → ℝ,
      IsMultOnBox 2 M ∧ ¬ IsAddOnSubsimplex 2 M ∧
      M 0 = 0 ∧ M 1 = 1 ∧ (∀ x ∈ unitBoxVec 2, M x ≤ 1) ∧
      (∃ qstar ∈ openUnitBoxVec 2, M qstar + M (1 - qstar) ≠ 1) ∧
      IsApproxMultInfoSolution 2 M ε f ∧
      (¬ ∃ C : ℝ, ∀ x ∈ unitBoxVec 2, |f x| ≤ C) ∧
      ¬ IsMultInfoSolution 2 M f := by
  classical
  let M : (Fin 2 → ℝ) → ℝ := fun x ↦ if x = 1 then 1 else 0
  let qhalf : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ if x = qhalf then ε / 2 else 0
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (if x 1 = 1 ∧ 0 < x 0 then (x 0)⁻¹ else 0) + g x
  have hqhalf_ne_one : qhalf ≠ 1 := fun h ↦ by
    have := congr_fun h 0
    norm_num [qhalf] at this
  have h1_sub_qhalf_ne_one : 1 - qhalf ≠ 1 := fun h ↦ by
    have := congr_fun h 0
    norm_num [qhalf] at this
  have h0_ne_qhalf : (0 : Fin 2 → ℝ) ≠ qhalf := fun h ↦ by
    have := congr_fun h 0
    norm_num [qhalf] at this
  have hf_eq_g : ∀ ⦃x : Fin 2 → ℝ⦄, x 1 < 1 → f x = g x := fun x hx1 ↦ by
    have hnot : ¬ (x 1 = 1 ∧ 0 < x 0) := fun h ↦ by linarith [h.1]
    simp only [f, hnot, ↓reduceIte, zero_add]
  have hM_mul_eq : ∀ ⦃x y : Fin 2 → ℝ⦄, (x, y) ∈ subsimplexVec 2 →
      M (1 - x) * f (fun j ↦ y j / (1 - x j)) = if x = 0 then g y else 0 := by
    intro x y hxy
    by_cases hx0 : x = 0
    · subst hx0
      have hdiv : (fun j : Fin 2 ↦ y j / (1 - (0 : Fin 2 → ℝ) j)) = y := by
        funext j
        simp
      rw [hdiv, sub_zero, hf_eq_g (hxy.2.1 1).2]
      simp [M]
    · have h1x_ne : 1 - x ≠ 1 := fun h ↦ hx0 <| by
        funext j
        have := congr_fun h j
        simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at this ⊢
        linarith
      simp [M, hx0, h1x_ne]
  have hlhs_eq : ∀ ⦃x y : Fin 2 → ℝ⦄, (x, y) ∈ subsimplexVec 2 →
      multInfoLHS 2 M f x y = g x + if x = 0 then g y else 0 := fun x y hxy ↦ by
    rw [multInfoLHS_apply, hf_eq_g (hxy.1 1).2, hM_mul_eq hxy]
  refine ⟨M, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    by_cases hxy : x * y = 1
    · have hx1 : x = 1 := by
        funext j
        have hmul := congr_fun hxy j
        simp only [Pi.mul_apply, Pi.one_apply] at hmul ⊢
        nlinarith [(hx j).1, (hx j).2, (hy j).1, (hy j).2]
      have hy1 : y = 1 := by simpa [hx1] using hxy
      simp [M, hx1, hy1]
    · by_cases hx1 : x = 1
      · have hy1 : y ≠ 1 := fun h ↦ hxy (by simp [hx1, h])
        simp [M, hx1, hy1]
      · simp [M, hxy, hx1]
  · intro hA
    have hsub : (qhalf, qhalf) ∈ subsimplexVec 2 :=
      ⟨fun _ ↦ by norm_num [qhalf], fun _ ↦ by norm_num [qhalf], fun _ ↦ by norm_num [qhalf]⟩
    have hsum : qhalf + qhalf = 1 := by
      funext j
      norm_num [qhalf]
    have heq := hA hsub
    rw [hsum] at heq
    simp only [M, ↓reduceIte, hqhalf_ne_one] at heq
    norm_num at heq
  · have h01 : (0 : Fin 2 → ℝ) ≠ 1 := fun h ↦ by
      have := congr_fun h 0
      norm_num at this
    simp [M, h01]
  · simp [M]
  · intro x _
    dsimp only [M]
    split_ifs <;> norm_num
  · refine ⟨qhalf, fun _ ↦ by norm_num [qhalf], ?_⟩
    simp only [M, hqhalf_ne_one, h1_sub_qhalf_ne_one, ↓reduceIte]
    norm_num
  · intro x y hxy
    rw [hlhs_eq hxy, hlhs_eq (swap_mem_subsimplexVec hxy)]
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy0 : y = 0
      · subst hy0
        simp [g, h0_ne_qhalf, hε.le]
      · simp [g, h0_ne_qhalf, hy0, hε.le]
    · by_cases hy0 : y = 0
      · subst hy0
        simp [g, h0_ne_qhalf, hx0, hε.le]
      · simp only [hx0, hy0, ↓reduceIte, add_zero]
        dsimp only [g]
        have hε2 : 0 < ε / 2 := half_pos hε
        split_ifs
        · simp [hε.le]
        · rw [sub_zero, abs_of_pos hε2]
          linarith
        · rw [zero_sub, abs_neg, abs_of_pos hε2]
          linarith
        · simp [hε.le]
  · rintro ⟨C, hC⟩
    let t : ℝ := (max C 1 + 1)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by positivity)
    have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right C 1])
    let x : Fin 2 → ℝ := ![t, 1]
    have hx_box : x ∈ unitBoxVec 2 := fun j ↦ by
      fin_cases j
      · exact ⟨ht_pos.le, ht_le⟩
      · norm_num [x]
    have hx_ne_qhalf : x ≠ qhalf := fun h ↦ by
      have := congr_fun h 1
      norm_num [x, qhalf] at this
    have hfx : f x = max C 1 + 1 := by
      simp [f, g, x, hx_ne_qhalf, ht_pos, t]
    have hle := hC x hx_box
    rw [hfx, abs_of_pos (by positivity)] at hle
    linarith [le_max_left C 1]
  · intro hsol
    let y : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
    have hxy : (qhalf, y) ∈ subsimplexVec 2 :=
      ⟨fun _ ↦ by norm_num [qhalf], fun _ ↦ by norm_num [y], fun _ ↦ by norm_num [qhalf, y]⟩
    have heq := hsol hxy
    rw [hlhs_eq hxy, hlhs_eq (swap_mem_subsimplexVec hxy)] at heq
    have hq_ne0 : qhalf ≠ 0 := fun h ↦ by
      have := congr_fun h 0
      norm_num [qhalf] at this
    have hy_ne0 : y ≠ 0 := fun h ↦ by
      have := congr_fun h 0
      norm_num [y] at this
    have hy_ne_q : y ≠ qhalf := fun h ↦ by
      have := congr_fun h 0
      norm_num [y, qhalf] at this
    simp only [hq_ne0, hy_ne0, ↓reduceIte, add_zero, g, hy_ne_q] at heq
    linarith

end Papers.arxiv_1307_0666
end
end
