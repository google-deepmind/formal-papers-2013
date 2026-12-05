module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dae San Kim and Taekyun Kim, "A Note on Symmetric properties of the multiple q-Euler zeta
functions and higher-order q-Euler polynomials", arXiv:1312.6977v1,
https://arxiv.org/abs/1312.6977v1.
Original paper copyright (c) 2013 Dae San Kim and Taekyun Kim, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1312_6977.QEulerPoly

/-!
# Multiple $q$-Euler Zeta Functions and Symmetry (Theorem 1)

Formalization of the multiple $q$-Euler zeta function $\zeta_{q,r}(s, x)$ from Section 1
(Eqs. (4)–(5)) and its symmetric functional identities Eqs. (6)–(8) and Theorem 1 from Section 2
of `arXiv:1312.6977v1` (`2013-12-25`):

1. **Definition, absolute convergence, and binomial collapsing Eq. (4)**:
   `qEulerZeta` ($\zeta_{q,r}(s, x)$), uniform positive lower bounds on
   $\lVert [m + x]_q \rVert$ for $\lVert q \rVert < 1$ and $x \in \mathbb{R} \setminus
   \mathbb{Z}_{\le 0}$ (`exists_pos_le_norm_qNumber_add_nat`), absolute summability
   (`summable_norm_qEulerZeta_term`), and the collapsed 1D series with ordinary binomial weights
   $\binom{m + r - 1}{m}$ (`qEulerZeta_eq_tsum_choose`, correcting the $q$-binomial misprint in
   Eq. (4) line 84).
2. **Interpolation at negative integers Eq. (5)**:
   `qEulerZeta_neg_nat` proving $\zeta_{q,r}(-n, x) = E_{n,q}^{(r)}(x)$ for all $n, r \in
   \mathbb{N}$, $\lVert q \rVert < 1$, and $x \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$.
3. **Symmetry identities Eqs. (6)–(8) and Theorem 1**:
   Using the quotient-remainder decomposition `finModEquiv` and principal-branch power-splitting
   lemmas (`cpow_neg_qNumber_mul`), we prove Eq. (6) (`qEulerZeta_div_qNumber_two_eq`), Eq. (7)
   (`qEulerZeta_symm_aux_left`), Eq. (8) (`qEulerZeta_symm_aux_right`), and Theorem 1
   (`qEulerZeta_symm`) on the complex sector $-\pi / \max(a, b) < \arg(q) \le \pi / \max(a, b)$
   with $\lVert q \rVert < 1$ and $x > 0$, together with the real specialization
   `qEulerZeta_symm_ofReal` for $q \in (0, 1)$ and $a b x \notin \mathbb{Z}_{\le 0}$.

## Main declarations

* `Papers.arxiv_1312_6977.qEulerZeta`, `Papers.arxiv_1312_6977.qEulerZeta_def`,
  `Papers.arxiv_1312_6977.qEulerZeta_zero_order`.
* `Papers.arxiv_1312_6977.exists_pos_le_norm_qNumber_add_nat`,
  `Papers.arxiv_1312_6977.summable_norm_qEulerZeta_term`,
  `Papers.arxiv_1312_6977.summable_qEulerZeta_term`,
  `Papers.arxiv_1312_6977.hasSum_qEulerZeta`,
  `Papers.arxiv_1312_6977.qEulerZeta_eq_tsum_choose`.
* `Papers.arxiv_1312_6977.qEulerZeta_neg_nat` (Eq. (5)).
* `Papers.arxiv_1312_6977.finModEquiv`,
  `Papers.arxiv_1312_6977.qEulerZeta_div_qNumber_two_eq` (Eq. (6)),
  `Papers.arxiv_1312_6977.qEulerZeta_symm_aux_left` (Eq. (7)),
  `Papers.arxiv_1312_6977.qEulerZeta_symm_aux_right` (Eq. (8)),
  `Papers.arxiv_1312_6977.qEulerZeta_symm` (Theorem 1, complex sector),
  `Papers.arxiv_1312_6977.qEulerZeta_symm_ofReal` (Theorem 1, positive real $q$).

## Source correspondence

* `main.tex` (`arXiv:1312.6977v1`, `2013-12-25`):
  - Section 1, Eq. (4) (lines 82–86): `Papers.arxiv_1312_6977.qEulerZeta`,
    `Papers.arxiv_1312_6977.summable_qEulerZeta_term`,
    `Papers.arxiv_1312_6977.qEulerZeta_eq_tsum_choose`.
  - Section 1, Eq. (5) (lines 89–91): `Papers.arxiv_1312_6977.qEulerZeta_neg_nat`.
  - Section 2, Eqs. (6)–(8) and Theorem 1 (lines 112–149):
    `Papers.arxiv_1312_6977.qEulerZeta_div_qNumber_two_eq`,
    `Papers.arxiv_1312_6977.qEulerZeta_symm_aux_left`,
    `Papers.arxiv_1312_6977.qEulerZeta_symm_aux_right`,
    `Papers.arxiv_1312_6977.qEulerZeta_symm`,
    `Papers.arxiv_1312_6977.qEulerZeta_symm_ofReal`.

## Formalization notes

See `Papers/arxiv_1312_6977/README.md` (`## Formalization Notes`) and
`Papers/arxiv_1312_6977/Errata.lean` for compiling counterexamples to the $q$-binomial weight in
Eq. (4) (line 84), the extra factor $r$ in $\sum_{l=1}^r (x + n_l)$ in Eqs. (6)–(8) (lines
118, 126, 135), and the principal-branch sector failure of Eqs. (6)–(8) and the first symmetry
theorem for negative/non-sector complex $q$ under unrestricted $\lVert q \rVert < 1$.
-/

@[expose] public section

namespace Papers.arxiv_1312_6977

open Finset Filter Complex
open scoped Topology BigOperators

/-! ### Multiple $q$-Euler zeta function, convergence, and Eqs. (4)–(5) -/

section ZetaDefinitions

/-- Multiple $q$-Euler zeta function
$\zeta_{q,r}(s, x) = [2]_q^r \sum_{m_1, \dots, m_r = 0}^\infty
\frac{(-q)^{m_1 + \dots + m_r}}{[m_1 + \dots + m_r + x]_q^s}$. -/
noncomputable def qEulerZeta (r : ℕ) (q s : ℂ) (x : ℝ) : ℂ :=
  (QCalculus.qNumber q 2) ^ r *
    ∑' m : Fin r → ℕ,
      (-q) ^ (∑ i, m i) / (QCalculus.qNumber q ((∑ i, m i : ℕ) + (x : ℂ))) ^ s

/-- Unfolding of `qEulerZeta`. -/
theorem qEulerZeta_def (r : ℕ) (q s : ℂ) (x : ℝ) :
    qEulerZeta r q s x = (QCalculus.qNumber q 2) ^ r *
      ∑' m : Fin r → ℕ,
        (-q) ^ (∑ i, m i) / (QCalculus.qNumber q ((∑ i, m i : ℕ) + (x : ℂ))) ^ s :=
  rfl

/-- At order $r = 0$, $\zeta_{q,0}(s, x) = [x]_q^{-s}$. -/
@[simp, grind =]
theorem qEulerZeta_zero_order (q s : ℂ) (x : ℝ) :
    qEulerZeta 0 q s x = 1 / (QCalculus.qNumber q (x : ℂ)) ^ s := by
  simp [qEulerZeta_def]

/-- Uniform positive lower bound on $\lVert [m + x]_q \rVert$ across $m \in \mathbb{N}$ when
$\lVert q \rVert < 1$ and $x \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$. -/
theorem exists_pos_le_norm_qNumber_add_nat {q : ℂ} (hq : ‖q‖ < 1) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ ‖QCalculus.qNumber q ((m : ℂ) + (x : ℂ))‖ := by
  have hmx_ne : ∀ m : ℕ, (m : ℝ) + x ≠ 0 := fun m hm ↦ hx m (by linarith)
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨1, one_pos, fun m ↦ ?_⟩
    have hmc : ((m : ℂ) + (x : ℂ)) ≠ 0 := by
      have : ((m : ℂ) + (x : ℂ)) = (((m : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
      rw [this]
      exact Complex.ofReal_ne_zero.mpr (hmx_ne m)
    rw [QCalculus.qNumber_def, Complex.zero_cpow hmc]
    norm_num
  · have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
    have htend : Tendsto (fun m : ℕ ↦ ‖q‖ ^ m * ‖q ^ (x : ℂ)‖) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const
        ‖q ^ (x : ℂ)‖
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hfin : ∀ N : ℕ, ∃ c : ℝ, 0 < c ∧
        ∀ m < N, c ≤ ‖QCalculus.qNumber q ((m : ℂ) + (x : ℂ))‖ := by
      intro N
      induction N with
      | zero => exact ⟨1, one_pos, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
      | succ N ih =>
        obtain ⟨c, hc_pos, hc⟩ := ih
        have hN_ne : QCalculus.qNumber q ((N : ℂ) + (x : ℂ)) ≠ 0 := by
          have : ((N : ℂ) + (x : ℂ)) = (((N : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
          rw [this]
          exact qNumber_ne_zero_of_norm_lt_one hq (hmx_ne N)
        refine ⟨min c ‖QCalculus.qNumber q ((N : ℂ) + (x : ℂ))‖,
          lt_min hc_pos (norm_pos_iff.mpr hN_ne), fun m hm ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact (min_le_left _ _).trans (hc m hlt)
        · exact min_le_right _ _
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := hfin M
    let c₁ : ℝ := (1 / 2) / ‖1 - q‖
    have hc₁_pos : 0 < c₁ := div_pos (by norm_num) (norm_pos_iff.mpr hq1)
    refine ⟨min c₀ c₁, lt_min hc₀_pos hc₁_pos, fun m ↦ ?_⟩
    rcases lt_or_ge m M with hm | hm
    · exact (min_le_left _ _).trans (hc₀ m hm)
    · refine (min_le_right _ _).trans ?_
      rw [QCalculus.qNumber_def, norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have hsub := norm_sub_norm_le (1 : ℂ) (q ^ ((m : ℂ) + (x : ℂ)))
      have hqm : ‖q ^ ((m : ℂ) + (x : ℂ))‖ ≤ 1 / 2 := by
        rw [Complex.cpow_add _ _ hq0, Complex.cpow_natCast, norm_mul, norm_pow]
        exact (hM m hm).le
      rw [norm_one] at hsub
      linarith

private lemma norm_cpow_neg_le_of_bounds {z s : ℂ} {c C : ℝ} (hc_pos : 0 < c)
    (hc : c ≤ ‖z‖) (hC : ‖z‖ ≤ C) :
    ‖z ^ (-s)‖ ≤ Real.exp (|s.re| * max |Real.log c| |Real.log C| + |s.im| * Real.pi) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc_pos hc)
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp, mul_comm (Complex.log z) (-s)]
  refine Real.exp_le_exp.mpr ?_
  have hre : (-s * Complex.log z).re =
      -s.re * Real.log ‖z‖ + s.im * z.arg := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.log_re, Complex.log_im]
    ring
  rw [hre]
  have hlog_abs : |Real.log ‖z‖| ≤ max |Real.log c| |Real.log C| := by
    have hlo : Real.log c ≤ Real.log ‖z‖ := Real.log_le_log hc_pos hc
    have hhi : Real.log ‖z‖ ≤ Real.log C := Real.log_le_log (lt_of_lt_of_le hc_pos hc) hC
    rw [abs_le]
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (Real.log c)).trans hlo)
    · exact hhi.trans ((le_abs_self (Real.log C)).trans (le_max_right _ _))
  have harg_abs : |z.arg| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have h1 : -s.re * Real.log ‖z‖ ≤ |s.re| * max |Real.log c| |Real.log C| := by
    calc
      -s.re * Real.log ‖z‖ ≤ |-s.re * Real.log ‖z‖| := le_abs_self _
      _ = |s.re| * |Real.log ‖z‖| := by rw [abs_mul, abs_neg]
      _ ≤ |s.re| * max |Real.log c| |Real.log C| := by gcongr
  have h2 : s.im * z.arg ≤ |s.im| * Real.pi := by
    calc
      s.im * z.arg ≤ |s.im * z.arg| := le_abs_self _
      _ = |s.im| * |z.arg| := abs_mul _ _
      _ ≤ |s.im| * Real.pi := by gcongr
  exact add_le_add h1 h2

/-- Absolute summability of the multi-index series defining `qEulerZeta` for $\lVert q \rVert < 1$
and $x \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$. -/
theorem summable_norm_qEulerZeta_term (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (s : ℂ) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    Summable fun m : Fin r → ℕ ↦
      ‖(-q) ^ (∑ i, m i) / (QCalculus.qNumber q ((∑ i, m i : ℕ) + (x : ℂ))) ^ s‖ := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_le_norm_qNumber_add_nat hq hx
  let C : ℝ := (1 + ‖q ^ (x : ℂ)‖) / ‖1 - q‖
  let K : ℝ := Real.exp (|s.re| * max |Real.log c| |Real.log C| + |s.im| * Real.pi)
  have hnorm : ‖-q‖ < 1 := by simpa using hq
  refine ((summable_norm_pow_sum_fin hnorm r).mul_right K).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [div_eq_mul_inv, ← Complex.cpow_neg, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact norm_cpow_neg_le_of_bounds hc_pos (hc (∑ i, m i)) (norm_qNumber_add_nat_le hq (x : ℂ) _)

/-- Summability of the multi-index series defining `qEulerZeta` for $\lVert q \rVert < 1$ and
$x \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$. -/
theorem summable_qEulerZeta_term (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (s : ℂ) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    Summable fun m : Fin r → ℕ ↦
      (-q) ^ (∑ i, m i) / (QCalculus.qNumber q ((∑ i, m i : ℕ) + (x : ℂ))) ^ s :=
  (summable_norm_qEulerZeta_term r hq s hx).of_norm

/-- `HasSum` form of `qEulerZeta` for $\lVert q \rVert < 1$ and
$x \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$. -/
theorem hasSum_qEulerZeta (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (s : ℂ) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    HasSum (fun m : Fin r → ℕ ↦ (QCalculus.qNumber q 2) ^ r *
        ((-q) ^ (∑ i, m i) / (QCalculus.qNumber q ((∑ i, m i : ℕ) + (x : ℂ))) ^ s))
      (qEulerZeta r q s x) :=
  (summable_qEulerZeta_term r hq s hx).hasSum.mul_left ((QCalculus.qNumber q 2) ^ r)

/-- Collapsing the multi-index series for `qEulerZeta` into a 1D series with ordinary binomial
weights $\binom{m + r - 1}{m}$. -/
theorem qEulerZeta_eq_tsum_choose (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (s : ℂ) {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) :
    qEulerZeta r q s x = (QCalculus.qNumber q 2) ^ r *
      ∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * (-q) ^ m /
        (QCalculus.qNumber q ((m : ℂ) + (x : ℂ))) ^ s := by
  rw [qEulerZeta_def]
  let f : ℕ → ℂ := fun k ↦ (-q) ^ k / (QCalculus.qNumber q ((k : ℂ) + (x : ℂ))) ^ s
  have hs : Summable fun m : Fin r → ℕ ↦ f (∑ i, m i) := by
    refine (summable_qEulerZeta_term r hq s hx).congr fun m ↦ ?_
    simp [f]
  have hts := tsum_fin_eq_tsum_choose r hs
  have hleft : (∑' m : Fin r → ℕ,
      (-q) ^ (∑ i, m i) / (QCalculus.qNumber q ((∑ i, m i : ℕ) + (x : ℂ))) ^ s) =
      ∑' m : Fin r → ℕ, f (∑ i, m i) := tsum_congr fun m ↦ by simp [f]
  rw [hleft, hts]
  congr 1
  exact tsum_congr fun m ↦ by dsimp only [f]; ring

/-- Negative-integer interpolation identity $\zeta_{q,r}(-n, x) = E_{n,q}^{(r)}(x)$ for all
$n, r \in \mathbb{N}$, $q \in \mathbb{C}$, and $x \in \mathbb{R}$. -/
theorem qEulerZeta_neg_nat (n r : ℕ) (q : ℂ) (x : ℝ) :
    qEulerZeta r q (-(n : ℂ)) x = qEulerPoly n r q (x : ℂ) := by
  rw [qEulerZeta_def, qEulerPoly_def]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [Complex.cpow_neg, div_inv_eq_mul, Complex.cpow_natCast]

end ZetaDefinitions

/-! ### Quotient-remainder decomposition and symmetric zeta identities Eqs. (6)–(8) -/

section ZetaSymmetry

/-- Quotient-remainder equivalence `(Fin r → ℕ) ≃ (Fin r → Fin b) × (Fin r → ℕ)` modulo
$b > 0$. -/
def finModEquiv (r b : ℕ) (hb : 0 < b) : (Fin r → ℕ) ≃ (Fin r → Fin b) × (Fin r → ℕ) where
  toFun m := (fun l ↦ ⟨m l % b, Nat.mod_lt _ hb⟩, fun l ↦ m l / b)
  invFun p l := (p.1 l : ℕ) + b * p.2 l
  left_inv m := funext fun l ↦ Nat.mod_add_div (m l) b
  right_inv p := by
    ext l
    · exact Nat.add_mul_mod_self_left (p.1 l : ℕ) b (p.2 l) |>.trans
        (Nat.mod_eq_of_lt (p.1 l).isLt)
    · exact Nat.add_mul_div_left (p.1 l : ℕ) (p.2 l) hb |>.trans
        (by rw [Nat.div_eq_of_lt (p.1 l).isLt, zero_add])

@[simp]
theorem finModEquiv_apply (r b : ℕ) (hb : 0 < b) (m : Fin r → ℕ) :
    finModEquiv r b hb m = (fun l ↦ ⟨m l % b, Nat.mod_lt _ hb⟩, fun l ↦ m l / b) := rfl

@[simp]
theorem finModEquiv_symm_apply (r b : ℕ) (hb : 0 < b)
    (p : (Fin r → Fin b) × (Fin r → ℕ)) :
    (finModEquiv r b hb).symm p = fun l ↦ (p.1 l : ℕ) + b * p.2 l := rfl

private lemma neg_one_pow_add_odd_mul (b : ℕ) (hb : b % 2 = 1) (u v : ℕ) :
    (-1 : ℂ) ^ (u + b * v) = (-1 : ℂ) ^ (u + v) := by
  have hodd : Odd b := Nat.odd_iff.mpr hb
  rw [pow_add, pow_add, pow_mul, hodd.neg_one_pow]

private lemma log_div_of_re_pos {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    Complex.log (α / β) = Complex.log α - Complex.log β := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hα_arg : |α.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hα)
  have hβ_arg : |β.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hβ)
  have him_lo : -Real.pi < (Complex.log α - Complex.log β).im := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    linarith [(abs_lt.mp hα_arg).1, (abs_lt.mp hβ_arg).2]
  have him_hi : (Complex.log α - Complex.log β).im ≤ Real.pi := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
    linarith [(abs_lt.mp hα_arg).2, (abs_lt.mp hβ_arg).1]
  have hexp : Complex.exp (Complex.log α - Complex.log β) = α / β := by
    rw [Complex.exp_sub, Complex.exp_log hα0, Complex.exp_log hβ0]
  rw [← hexp, Complex.log_exp him_lo him_hi]

private lemma cpow_neg_qNumber_mul_sector {q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : 0 < a)
    (harg_lo : -(Real.pi / a) < q.arg) (harg_hi : q.arg ≤ Real.pi / a) {w : ℝ} (hw : 0 < w)
    (s : ℂ) :
    (QCalculus.qNumber q (a : ℂ)) ^ s / (QCalculus.qNumber q ((a : ℂ) * (w : ℂ))) ^ s =
      1 / (QCalculus.qNumber (q ^ a) (w : ℂ)) ^ s := by
  by_cases hq0 : q = 0
  · subst hq0
    have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
    have haw0 : (a : ℂ) * (w : ℂ) ≠ 0 := mul_ne_zero ha0 hw0
    rw [QCalculus.qNumber_def, QCalculus.qNumber_def, QCalculus.qNumber_def,
      Complex.zero_cpow ha0, Complex.zero_cpow haw0, zero_pow ha.ne', Complex.zero_cpow hw0]
    simp
  · have hqa0 : q ^ a ≠ 0 := pow_ne_zero a hq0
    have hqa_norm : ‖q ^ a‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq ha.ne'
    have hmul : QCalculus.qNumber q ((a : ℂ) * (w : ℂ)) =
        QCalculus.qNumber q (a : ℂ) * QCalculus.qNumber (q ^ a) (w : ℂ) :=
      qNumber_mul_nat hq ha harg_lo harg_hi (w : ℂ)
    let u : ℂ := 1 - q
    let v : ℂ := 1 - q ^ a
    let z : ℂ := 1 - (q ^ a) ^ (w : ℂ)
    have hu_re : 0 < u.re := by
      dsimp only [u]
      rw [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm q]
    have hv_re : 0 < v.re := by
      dsimp only [v]
      rw [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm (q ^ a)]
    have hz_re : 0 < z.re := by
      dsimp only [z]
      rw [Complex.sub_re, Complex.one_re]
      have hnorm_z : ‖(q ^ a) ^ (w : ℂ)‖ < 1 := by
        rw [Complex.norm_cpow_real]
        exact Real.rpow_lt_one (norm_nonneg _) hqa_norm hw
      linarith [Complex.re_le_norm ((q ^ a) ^ (w : ℂ))]
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_re
    have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv_re
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_re
    have hqa_def : QCalculus.qNumber q (a : ℂ) = v / u := by
      rw [QCalculus.qNumber_def, Complex.cpow_natCast]
    have hqw_def : QCalculus.qNumber (q ^ a) (w : ℂ) = z / v := by
      rw [QCalculus.qNumber_def]
    have hqaw_def : QCalculus.qNumber q ((a : ℂ) * (w : ℂ)) = z / u := by
      rw [hmul, hqa_def, hqw_def, div_mul_div_cancel₀' hv0]
    have hvu0 : v / u ≠ 0 := div_ne_zero hv0 hu0
    have hzv0 : z / v ≠ 0 := div_ne_zero hz0 hv0
    have hzu0 : z / u ≠ 0 := div_ne_zero hz0 hu0
    have hzu_s : (z / u) ^ s ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hzu0]; exact Complex.exp_ne_zero _
    rw [hqaw_def, hqa_def, hqw_def, div_eq_iff hzu_s]
    have hpow_eq : (v / u) ^ s = (z / u) ^ s * (1 / (z / v) ^ s) := by
      rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hvu0,
        Complex.cpow_def_of_ne_zero hzu0, Complex.cpow_def_of_ne_zero hzv0, ← Complex.exp_add,
        log_div_of_re_pos hv_re hu_re, log_div_of_re_pos hz_re hu_re,
        log_div_of_re_pos hz_re hv_re]
      congr 1; ring
    rw [hpow_eq, mul_comm]

private lemma cpow_neg_qNumber_mul_ofReal {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) {a : ℕ}
    (ha : 0 < a) {w : ℝ} (hw : w ≠ 0) (s : ℂ) :
    (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s /
        (QCalculus.qNumber (q : ℂ) ((a : ℂ) * (w : ℂ))) ^ s =
      1 / (QCalculus.qNumber ((q : ℂ) ^ a) (w : ℂ)) ^ s := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq_pos] using hq_lt
  have hqa_norm : ‖(q : ℂ) ^ a‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq_norm ha.ne'
  set A : ℝ := (1 - q ^ (a : ℝ)) / (1 - q)
  have hua_pos : 0 < A := qNumber_pos_of_pos hq_pos hq_lt (Nat.cast_pos.mpr ha)
  have hua_eq : QCalculus.qNumber (q : ℂ) (a : ℂ) = (A : ℂ) := by
    simpa [A] using qNumber_ofReal hq_pos (a : ℝ)
  have hmul : QCalculus.qNumber (q : ℂ) ((a : ℂ) * (w : ℂ)) =
      QCalculus.qNumber (q : ℂ) (a : ℂ) * QCalculus.qNumber ((q : ℂ) ^ a) (w : ℂ) :=
    qNumber_mul_ofReal hq_pos hq_lt ha (w : ℂ)
  have hzw0 : QCalculus.qNumber ((q : ℂ) ^ a) (w : ℂ) ≠ 0 :=
    qNumber_ne_zero_of_norm_lt_one hqa_norm hw
  have hza0 : QCalculus.qNumber (q : ℂ) (a : ℂ) ≠ 0 :=
    qNumber_ne_zero_of_norm_lt_one hq_norm (Nat.cast_ne_zero.mpr ha.ne')
  have hmul_cpow : (QCalculus.qNumber (q : ℂ) (a : ℂ) *
      QCalculus.qNumber ((q : ℂ) ^ a) (w : ℂ)) ^ s =
      (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s *
        (QCalculus.qNumber ((q : ℂ) ^ a) (w : ℂ)) ^ s := by
    set B : ℂ := QCalculus.qNumber ((q : ℂ) ^ a) (w : ℂ)
    have hA0 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hua_pos.ne'
    have hAB0 : (A : ℂ) * B ≠ 0 := mul_ne_zero hA0 hzw0
    have hlog : Complex.log ((A : ℂ) * B) = Complex.log (A : ℂ) + Complex.log B := by
      have him : -Real.pi < (Complex.log (A : ℂ) + Complex.log B).im ∧
          (Complex.log (A : ℂ) + Complex.log B).im ≤ Real.pi := by
        simp only [Complex.add_im, Complex.log_im, Complex.arg_ofReal_of_nonneg hua_pos.le,
          zero_add]
        exact ⟨Complex.neg_pi_lt_arg B, Complex.arg_le_pi B⟩
      have hexp : Complex.exp (Complex.log (A : ℂ) + Complex.log B) = (A : ℂ) * B := by
        rw [Complex.exp_add, Complex.exp_log hA0, Complex.exp_log hzw0]
      rw [← hexp, Complex.log_exp him.1 him.2]
    rw [hua_eq, Complex.cpow_def_of_ne_zero hAB0, Complex.cpow_def_of_ne_zero hA0,
      Complex.cpow_def_of_ne_zero hzw0, hlog, add_mul, Complex.exp_add]
  rw [hmul, hmul_cpow]
  have hza_s : (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hza0]; exact Complex.exp_ne_zero _
  have hzw_s : (QCalculus.qNumber ((q : ℂ) ^ a) (w : ℂ)) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hzw0]; exact Complex.exp_ne_zero _
  field_simp [hza_s, hzw_s]

private lemma arg_q_div_lt_of_max_lt {q : ℂ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (harg_lo : -(Real.pi / max a b) < q.arg) (harg_hi : q.arg ≤ Real.pi / max a b) :
    (-(Real.pi / a) < q.arg ∧ q.arg ≤ Real.pi / a) ∧
      (-(Real.pi / b) < q.arg ∧ q.arg ≤ Real.pi / b) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have harg_lo' : -(Real.pi / max (a : ℝ) (b : ℝ)) < q.arg := by
    simpa [Nat.cast_max] using harg_lo
  have harg_hi' : q.arg ≤ Real.pi / max (a : ℝ) (b : ℝ) := by
    simpa [Nat.cast_max] using harg_hi
  have hdiv_a : Real.pi / max (a : ℝ) (b : ℝ) ≤ Real.pi / a :=
    div_le_div_of_nonneg_left Real.pi_pos.le ha_pos (le_max_left _ _)
  have hdiv_b : Real.pi / max (a : ℝ) (b : ℝ) ≤ Real.pi / b :=
    div_le_div_of_nonneg_left Real.pi_pos.le hb_pos (le_max_right _ _)
  exact ⟨⟨lt_of_le_of_lt (neg_le_neg hdiv_a) harg_lo', harg_hi'.trans hdiv_a⟩,
    ⟨lt_of_le_of_lt (neg_le_neg hdiv_b) harg_lo', harg_hi'.trans hdiv_b⟩⟩

private lemma fin_sum_mod_eq {r b : ℕ} (n : Fin r → ℕ) (i : Fin r → Fin b) :
    (∑ l, ((i l : ℕ) + b * n l) : ℕ) = ∑ l, (i l : ℕ) + b * ∑ l, n l := by
  simp [Finset.sum_add_distrib, Finset.mul_sum]

private lemma mul_mul_pos_ne_neg_nat {x : ℝ} (hx : 0 < x) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ k : ℕ, (a : ℝ) * b * x ≠ -(k : ℝ) := by
  intro k hk
  have hpos : 0 < (a : ℝ) * b * x :=
    mul_pos (mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)) hx
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma summable_finMod_zeta_left {a b : ℕ} (ha : 0 < a) (hb : b % 2 = 1) (r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (s : ℂ) {x : ℝ} (hx_nz : ∀ k : ℕ, (a : ℝ) * b * x ≠ -(k : ℝ))
    (j : Fin r → Fin a)
    (hmul_split : ∀ m : Fin r → ℕ,
      (QCalculus.qNumber q (a : ℂ)) ^ s /
          (QCalculus.qNumber q ((a : ℂ) *
            (((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ))) ^ s =
        1 / (QCalculus.qNumber (q ^ a)
          ((((∑ l, m l : ℕ) : ℝ) +
            (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ))) ^ s) :
    Summable fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦
      (-1 : ℂ) ^ (∑ l, ((p.1 l : ℕ) + b * p.2 l)) *
        q ^ (a * ∑ l, ((p.1 l : ℕ) + b * p.2 l)) /
        (QCalculus.qNumber q
          ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, p.2 l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (p.1 l : ℕ) : ℕ))) ^ s := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  have hqa_norm : ‖q ^ a‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq ha.ne'
  have hx_shift : ∀ k : ℕ, (b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ) ≠ -(k : ℝ) := by
    intro k hk
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hmul : (a : ℝ) * b * x = -(((k * a + b * ∑ l, (j l : ℕ) : ℕ) : ℝ)) := by
      have h1 : (a : ℝ) * ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
          (a : ℝ) * -(k : ℝ) := congrArg ((a : ℝ) * ·) hk
      have h2 : (a : ℝ) * ((b : ℝ) / a * ∑ l, (j l : ℝ)) =
          (b : ℝ) * ∑ l, (j l : ℝ) := by field_simp [ha_ne]
      push_cast
      linarith
    exact hx_nz (k * a + b * ∑ l, (j l : ℕ)) hmul
  have hs_n : Summable fun m : Fin r → ℕ ↦
      (-(q ^ a)) ^ (∑ l, m l) /
        (QCalculus.qNumber (q ^ a)
          ((∑ l, m l : ℕ) + ((b * x + (b : ℝ) / a * ∑ l, (j l : ℝ) : ℝ) : ℂ))) ^ s :=
    summable_qEulerZeta_term r hqa_norm s hx_shift
  have heqv : Summable fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦
      (-(q ^ a)) ^ (∑ l, ((p.1 l : ℕ) + b * p.2 l)) /
        (QCalculus.qNumber (q ^ a)
          (((∑ l, ((p.1 l : ℕ) + b * p.2 l) : ℕ) : ℂ) +
            ((b * x + (b : ℝ) / a * ∑ l, (j l : ℝ) : ℝ) : ℂ))) ^ s :=
    ((finModEquiv r b hb_pos).symm.summable_iff).mpr hs_n
  have hterm : ∀ p : (Fin r → Fin b) × (Fin r → ℕ),
      (-(q ^ a)) ^ (∑ l, ((p.1 l : ℕ) + b * p.2 l)) /
        (QCalculus.qNumber (q ^ a)
          (((∑ l, ((p.1 l : ℕ) + b * p.2 l) : ℕ) : ℂ) +
            ((b * x + (b : ℝ) / a * ∑ l, (j l : ℝ) : ℝ) : ℂ))) ^ s =
      (QCalculus.qNumber q (a : ℂ)) ^ s *
        ((-1 : ℂ) ^ (∑ l, ((p.1 l : ℕ) + b * p.2 l)) *
          q ^ (a * ∑ l, ((p.1 l : ℕ) + b * p.2 l)) /
          (QCalculus.qNumber q
            ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, p.2 l : ℕ)) +
              (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (p.1 l : ℕ) : ℕ))) ^ s) := by
    rintro ⟨i, n⟩
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hw_eq : (((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℝ) +
        (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ) * (a : ℝ) =
        (a : ℝ) * b * (x + (∑ l, n l : ℕ)) + b * (∑ l, (j l : ℕ) : ℕ) +
          a * (∑ l, (i l : ℕ) : ℕ) := by
      rw [fin_sum_mod_eq n i]
      push_cast
      field_simp [ha_ne]
      ring
    have hsplit := hmul_split (fun l ↦ (i l : ℕ) + b * n l)
    have hargC :
        (a : ℂ) * (((((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℝ) +
          (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ) : ℂ)) =
          (a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ) := by
      have h' : ((a : ℝ) * (((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℝ) +
          (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ) : ℝ) =
          (a : ℝ) * b * (x + (∑ l, n l : ℕ)) + b * (∑ l, (j l : ℕ) : ℕ) +
            a * (∑ l, (i l : ℕ) : ℕ) := by
        rw [mul_comm (a : ℝ), hw_eq]
      exact_mod_cast h'
    have hargC2 :
        (((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℂ) +
          ((b * x + (b : ℝ) / a * ∑ l, (j l : ℝ) : ℝ) : ℂ)) =
          ((((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℝ) +
            (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hargC2, div_eq_mul_inv ((-(q ^ a)) ^ _), ← one_div]
    rw [← hsplit, hargC]
    have hpow : (-(q ^ a)) ^ (∑ l, ((i l : ℕ) + b * n l)) =
        (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) * q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hpow]
    ring
  have heqv' : Summable fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦
      (QCalculus.qNumber q (a : ℂ)) ^ s *
        ((-1 : ℂ) ^ (∑ l, ((p.1 l : ℕ) + b * p.2 l)) *
          q ^ (a * ∑ l, ((p.1 l : ℕ) + b * p.2 l)) /
          (QCalculus.qNumber q
            ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, p.2 l : ℕ)) +
              (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (p.1 l : ℕ) : ℕ))) ^ s) :=
    heqv.congr hterm
  have hqa0 : (QCalculus.qNumber q (a : ℂ)) ^ s ≠ 0 := by
    have h1 : QCalculus.qNumber q (a : ℂ) ≠ 0 :=
      qNumber_ne_zero_of_norm_lt_one hq (Nat.cast_ne_zero.mpr ha.ne')
    rw [Complex.cpow_def_of_ne_zero h1]
    exact Complex.exp_ne_zero _
  refine (heqv'.mul_left ((QCalculus.qNumber q (a : ℂ)) ^ s)⁻¹).congr fun p ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hqa0, one_mul]

private lemma qEulerZeta_div_qNumber_two_eq_core {a b : ℕ} (ha : 0 < a) (hb : b % 2 = 1)
    (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (s : ℂ) {x : ℝ}
    (hx_nz : ∀ k : ℕ, (a : ℝ) * b * x ≠ -(k : ℝ)) (j : Fin r → Fin a)
    (hmul_split : ∀ m : Fin r → ℕ,
      (QCalculus.qNumber q (a : ℂ)) ^ s /
          (QCalculus.qNumber q ((a : ℂ) *
            (((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ))) ^ s =
        1 / (QCalculus.qNumber (q ^ a)
          ((((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ))) ^ s) :
    (1 / (QCalculus.qNumber (q ^ a) 2) ^ r) *
        qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber q (a : ℂ)) ^ s *
        ∑' n : Fin r → ℕ, ∑ i : Fin r → Fin b,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
            q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
            (QCalculus.qNumber q
              ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  have hqa_norm : ‖q ^ a‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq ha.ne'
  have h2qa : (QCalculus.qNumber (q ^ a) 2) ^ r ≠ 0 :=
    pow_ne_zero r (qNumber_two_ne_zero hqa_norm)
  rw [qEulerZeta_def, ← mul_assoc, one_div_mul_cancel h2qa, one_mul]
  let f : (Fin r → Fin b) → (Fin r → ℕ) → ℂ := fun i n ↦
    (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
      q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
      (QCalculus.qNumber q
        ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
          (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s
  have hsum_p : Summable fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦ f p.1 p.2 :=
    summable_finMod_zeta_left ha hb r hq s hx_nz j hmul_split
  have hsum_swap : Summable fun p : (Fin r → ℕ) × (Fin r → Fin b) ↦ f p.2 p.1 :=
    ((Equiv.prodComm (Fin r → ℕ) (Fin r → Fin b)).summable_iff).mpr hsum_p
  have heqv_tsum :
      (∑' m : Fin r → ℕ, (-(q ^ a)) ^ (∑ l, m l) /
        (QCalculus.qNumber (q ^ a)
          ((∑ l, m l : ℕ) + ((b * x + (b : ℝ) / a * ∑ l, (j l : ℝ) : ℝ) : ℂ))) ^ s) =
      ∑' p : (Fin r → Fin b) × (Fin r → ℕ), (QCalculus.qNumber q (a : ℂ)) ^ s * f p.1 p.2 := by
    rw [← (finModEquiv r b hb_pos).symm.tsum_eq]
    refine tsum_congr fun ⟨i, n⟩ ↦ ?_
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hw_eq : (((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℝ) +
        (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ) * (a : ℝ) =
        (a : ℝ) * b * (x + (∑ l, n l : ℕ)) + b * (∑ l, (j l : ℕ) : ℕ) +
          a * (∑ l, (i l : ℕ) : ℕ) := by
      rw [fin_sum_mod_eq n i]
      push_cast
      field_simp [ha_ne]
      ring
    have hsplit := hmul_split (fun l ↦ (i l : ℕ) + b * n l)
    have hargC :
        (a : ℂ) * (((((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℝ) +
          (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ) : ℂ)) =
          (a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ) := by
      have h' : ((a : ℝ) * (((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℝ) +
          (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ) : ℝ) =
          (a : ℝ) * b * (x + (∑ l, n l : ℕ)) + b * (∑ l, (j l : ℕ) : ℕ) +
            a * (∑ l, (i l : ℕ) : ℕ) := by
        rw [mul_comm (a : ℝ), hw_eq]
      exact_mod_cast h'
    have hargC2 :
        (((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℂ) +
          ((b * x + (b : ℝ) / a * ∑ l, (j l : ℝ) : ℝ) : ℂ)) =
          ((((∑ l, ((i l : ℕ) + b * n l) : ℕ) : ℝ) +
            (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    dsimp only [finModEquiv_symm_apply, f]
    rw [hargC2, div_eq_mul_inv ((-(q ^ a)) ^ _), ← one_div, ← hsplit, hargC]
    have hpow : (-(q ^ a)) ^ (∑ l, ((i l : ℕ) + b * n l)) =
        (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) * q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hpow]
    ring
  rw [heqv_tsum, tsum_mul_left]
  congr 1
  have heqv_swap : (∑' n : Fin r → ℕ, ∑ i : Fin r → Fin b, f i n) =
      ∑' p : (Fin r → Fin b) × (Fin r → ℕ), f p.1 p.2 := by
    calc
      (∑' n : Fin r → ℕ, ∑ i : Fin r → Fin b, f i n)
          = ∑' n : Fin r → ℕ, ∑' i : Fin r → Fin b, f i n :=
            tsum_congr fun n ↦ (tsum_fintype fun i ↦ f i n).symm
      _ = ∑' p : (Fin r → ℕ) × (Fin r → Fin b), f p.2 p.1 := hsum_swap.tsum_prod.symm
      _ = ∑' p : (Fin r → Fin b) × (Fin r → ℕ), f p.1 p.2 :=
            (Equiv.prodComm (Fin r → ℕ) (Fin r → Fin b)).tsum_eq
              (fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦ f p.1 p.2)
  rw [← heqv_swap]

/-- Symmetric zeta decomposition (with the corrected `ab x` factor) on the complex
sector $-\pi/a < \arg(q) \le \pi/a$ with $\lVert q \rVert < 1$ and $x > 0$. -/
theorem qEulerZeta_div_qNumber_two_eq {a b : ℕ} (ha : 0 < a) (hb : b % 2 = 1) (r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (harg_lo : -(Real.pi / a) < q.arg) (harg_hi : q.arg ≤ Real.pi / a)
    (s : ℂ) {x : ℝ} (hx : 0 < x) (j : Fin r → Fin a) :
    (1 / (QCalculus.qNumber (q ^ a) 2) ^ r) *
        qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber q (a : ℂ)) ^ s *
        ∑' n : Fin r → ℕ, ∑ i : Fin r → Fin b,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
            q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
            (QCalculus.qNumber q
              ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  refine qEulerZeta_div_qNumber_two_eq_core ha hb r hq s (mul_mul_pos_ne_neg_nat hx ha hb_pos) j ?_
  intro m
  have hw_pos : 0 < ((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) := by
    positivity
  exact cpow_neg_qNumber_mul_sector hq ha harg_lo harg_hi hw_pos s

/-- Real specialization of `qEulerZeta_div_qNumber_two_eq` for $q \in (0, 1)$ and
$a b x \notin \mathbb{Z}_{\le 0}$. -/
theorem qEulerZeta_div_qNumber_two_eq_ofReal {a b : ℕ} (ha : 0 < a) (hb : b % 2 = 1) (r : ℕ)
    {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) (s : ℂ) {x : ℝ}
    (hx_nz : ∀ k : ℕ, (a : ℝ) * b * x ≠ -(k : ℝ)) (j : Fin r → Fin a) :
    (1 / (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r) *
        qEulerZeta r ((q : ℂ) ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s *
        ∑' n : Fin r → ℕ, ∑ i : Fin r → Fin b,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
            (q : ℂ) ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
            (QCalculus.qNumber (q : ℂ)
              ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq_pos] using hq_lt
  refine qEulerZeta_div_qNumber_two_eq_core ha hb r hq_norm s hx_nz j ?_
  intro m
  have hw_ne : ((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) ≠ 0 := by
    intro hw0
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have h1 : (a : ℝ) * (((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ))) = 0 := by
      rw [hw0, mul_zero]
    have h2 : (a : ℝ) * ((b : ℝ) / a * ∑ l, (j l : ℝ)) = (b : ℝ) * ∑ l, (j l : ℝ) := by
      field_simp [ha_ne]
    have hmul : (a : ℝ) * b * x =
        -(((a * ∑ l, m l + b * ∑ l, (j l : ℕ) : ℕ) : ℝ)) := by
      have h3 : (a : ℝ) * ((∑ l, m l : ℕ) : ℝ) + (a : ℝ) * b * x +
          (b : ℝ) * ∑ l, ((j l : ℕ) : ℝ) = 0 := by
        linear_combination h1 - h2
      have h4 : (∑ l, ((j l : ℕ) : ℝ)) = ((∑ l, (j l : ℕ) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
      rw [h4] at h3
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linarith [h3]
    exact hx_nz (a * ∑ l, m l + b * ∑ l, (j l : ℕ)) hmul
  exact cpow_neg_qNumber_mul_ofReal hq_pos hq_lt ha hw_ne s

private lemma qEulerZeta_symm_aux_left_core {a b : ℕ} (ha : 0 < a) (hb : b % 2 = 1) (r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (s : ℂ) {x : ℝ} (hx_nz : ∀ k : ℕ, (a : ℝ) * b * x ≠ -(k : ℝ))
    (hmul_split : ∀ (j : Fin r → Fin a) (m : Fin r → ℕ),
      (QCalculus.qNumber q (a : ℂ)) ^ s /
          (QCalculus.qNumber q ((a : ℂ) *
            (((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ))) ^ s =
        1 / (QCalculus.qNumber (q ^ a)
          ((((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) : ℝ))) ^ s) :
    (QCalculus.qNumber q (b : ℂ)) ^ s / (QCalculus.qNumber (q ^ a) 2) ^ r *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
          qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber q (a : ℂ)) ^ s * (QCalculus.qNumber q (b : ℂ)) ^ s *
        ∑ j : Fin r → Fin a, ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + n l)) *
            q ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * n l)) /
            (QCalculus.qNumber q
              ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  have hinner : ∀ j : Fin r → Fin a,
      (1 / (QCalculus.qNumber (q ^ a) 2) ^ r) *
          qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
        (QCalculus.qNumber q (a : ℂ)) ^ s *
          ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ,
            (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
              q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
              (QCalculus.qNumber q
                ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                  (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
    intro j
    let f : (Fin r → Fin b) → (Fin r → ℕ) → ℂ := fun i n ↦
      (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
        q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
        (QCalculus.qNumber q
          ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s
    have hcore := qEulerZeta_div_qNumber_two_eq_core ha hb r hq s hx_nz j (hmul_split j)
    have hsum_p : Summable fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦ f p.1 p.2 :=
      summable_finMod_zeta_left ha hb r hq s hx_nz j (hmul_split j)
    have hsum_swap : Summable fun p : (Fin r → ℕ) × (Fin r → Fin b) ↦ f p.2 p.1 :=
      ((Equiv.prodComm (Fin r → ℕ) (Fin r → Fin b)).summable_iff).mpr hsum_p
    have hts_swap : (∑' n : Fin r → ℕ, ∑ i : Fin r → Fin b, f i n) =
        ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ, f i n := by
      have h1 : (∑' n : Fin r → ℕ, ∑ i : Fin r → Fin b, f i n) =
          ∑' p : (Fin r → ℕ) × (Fin r → Fin b), f p.2 p.1 := by
        calc
          (∑' n : Fin r → ℕ, ∑ i : Fin r → Fin b, f i n)
              = ∑' n : Fin r → ℕ, ∑' i : Fin r → Fin b, f i n :=
                tsum_congr fun n ↦ (tsum_fintype fun i ↦ f i n).symm
          _ = ∑' p : (Fin r → ℕ) × (Fin r → Fin b), f p.2 p.1 := hsum_swap.tsum_prod.symm
      have h2 : (∑' p : (Fin r → Fin b) × (Fin r → ℕ), f p.1 p.2) =
          ∑' p : (Fin r → ℕ) × (Fin r → Fin b), f p.2 p.1 :=
        ((Equiv.prodComm (Fin r → ℕ) (Fin r → Fin b)).tsum_eq
          (fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦ f p.1 p.2)).symm
      calc
        (∑' n : Fin r → ℕ, ∑ i : Fin r → Fin b, f i n)
            = ∑' p : (Fin r → ℕ) × (Fin r → Fin b), f p.2 p.1 := h1
        _ = ∑' p : (Fin r → Fin b) × (Fin r → ℕ), f p.1 p.2 := h2.symm
        _ = ∑' i : Fin r → Fin b, ∑' n : Fin r → ℕ, f i n := hsum_p.tsum_prod
        _ = ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ, f i n := tsum_fintype _
    rw [hcore]
    exact congrArg ((QCalculus.qNumber q (a : ℂ)) ^ s * ·) hts_swap
  have hsum_step :
      (QCalculus.qNumber q (b : ℂ)) ^ s / (QCalculus.qNumber (q ^ a) 2) ^ r *
          ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
            qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
        (QCalculus.qNumber q (a : ℂ)) ^ s * (QCalculus.qNumber q (b : ℂ)) ^ s *
          ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
            ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ,
              (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
                q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
                (QCalculus.qNumber q
                  ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                    (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hinner j
    calc
      (QCalculus.qNumber q (b : ℂ)) ^ s / (QCalculus.qNumber (q ^ a) 2) ^ r *
          ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
            qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)))
          = (QCalculus.qNumber q (b : ℂ)) ^ s *
              ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ))) *
              ((1 / (QCalculus.qNumber (q ^ a) 2) ^ r) *
                qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ))) := by ring
      _ = (QCalculus.qNumber q (b : ℂ)) ^ s *
            ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ))) *
            ((QCalculus.qNumber q (a : ℂ)) ^ s *
              ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ,
                (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
                  q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
                  (QCalculus.qNumber q
                    ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                      (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s) := by
            rw [hj]
      _ = (QCalculus.qNumber q (a : ℂ)) ^ s * (QCalculus.qNumber q (b : ℂ)) ^ s *
            ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
              ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ,
                (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
                  q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
                  (QCalculus.qNumber q
                    ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                      (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s) := by
            ring
  rw [hsum_step]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hneg : (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) =
      (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + n l)) := by
    rw [fin_sum_mod_eq n i, ← pow_add,
      show (∑ l, (j l : ℕ)) + (∑ l, (i l : ℕ) + b * ∑ l, n l) =
        (∑ l, ((i l : ℕ) + (j l : ℕ))) + b * ∑ l, n l by
        simp [Finset.sum_add_distrib]; ring,
      neg_one_pow_add_odd_mul b hb, ← Finset.sum_add_distrib]
  have hqpow : q ^ (b * ∑ l, (j l : ℕ)) * q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) =
      q ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * n l)) := by
    rw [← pow_add]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  calc
    (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
        ((-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l)) *
          q ^ (a * ∑ l, ((i l : ℕ) + b * n l)) /
          (QCalculus.qNumber q
            ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
              (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s)
        = ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * n l))) *
            (q ^ (b * ∑ l, (j l : ℕ)) * q ^ (a * ∑ l, ((i l : ℕ) + b * n l))) /
            (QCalculus.qNumber q
              ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by ring
    _ = (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + n l)) *
          q ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * n l)) /
          (QCalculus.qNumber q
            ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
              (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
          rw [hneg, hqpow]

/-- Left symmetric zeta identity (with the corrected `ab x` factor) on the
complex sector $-\pi/a < \arg(q) \le \pi/a$ with $\lVert q \rVert < 1$ and $x > 0$. -/
theorem qEulerZeta_symm_aux_left {a b : ℕ} (ha : 0 < a) (hb : b % 2 = 1) (r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (harg_lo : -(Real.pi / a) < q.arg) (harg_hi : q.arg ≤ Real.pi / a)
    (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (QCalculus.qNumber q (b : ℂ)) ^ s / (QCalculus.qNumber (q ^ a) 2) ^ r *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
          qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber q (a : ℂ)) ^ s * (QCalculus.qNumber q (b : ℂ)) ^ s *
        ∑ j : Fin r → Fin a, ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + n l)) *
            q ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * n l)) /
            (QCalculus.qNumber q
              ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  refine qEulerZeta_symm_aux_left_core ha hb r hq s (mul_mul_pos_ne_neg_nat hx ha hb_pos) ?_
  intro j m
  have hw_pos : 0 < ((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) := by
    positivity
  exact cpow_neg_qNumber_mul_sector hq ha harg_lo harg_hi hw_pos s

/-- Real specialization of `qEulerZeta_symm_aux_left` for $q \in (0, 1)$ and
$a b x \notin \mathbb{Z}_{\le 0}$. -/
theorem qEulerZeta_symm_aux_left_ofReal {a b : ℕ} (ha : 0 < a) (hb : b % 2 = 1) (r : ℕ)
    {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) (s : ℂ) {x : ℝ}
    (hx_nz : ∀ k : ℕ, (a : ℝ) * b * x ≠ -(k : ℝ)) :
    (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ s / (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (b * ∑ l, (j l : ℕ)) *
          qEulerZeta r ((q : ℂ) ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s * (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ s *
        ∑ j : Fin r → Fin a, ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + n l)) *
            (q : ℂ) ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * n l)) /
            (QCalculus.qNumber (q : ℂ)
              ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq_pos] using hq_lt
  refine qEulerZeta_symm_aux_left_core ha hb r hq_norm s hx_nz ?_
  intro j m
  have hw_ne : ((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) ≠ 0 := by
    intro hw0
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have h1 : (a : ℝ) * (((∑ l, m l : ℕ) : ℝ) + (b * x + (b : ℝ) / a * ∑ l, (j l : ℝ))) = 0 := by
      rw [hw0, mul_zero]
    have h2 : (a : ℝ) * ((b : ℝ) / a * ∑ l, (j l : ℝ)) = (b : ℝ) * ∑ l, (j l : ℝ) := by
      field_simp [ha_ne]
    have hmul : (a : ℝ) * b * x =
        -(((a * ∑ l, m l + b * ∑ l, (j l : ℕ) : ℕ) : ℝ)) := by
      have h3 : (a : ℝ) * ((∑ l, m l : ℕ) : ℝ) + (a : ℝ) * b * x +
          (b : ℝ) * ∑ l, ((j l : ℕ) : ℝ) = 0 := by
        linear_combination h1 - h2
      have h4 : (∑ l, ((j l : ℕ) : ℝ)) = ((∑ l, (j l : ℕ) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
      rw [h4] at h3
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linarith [h3]
    exact hx_nz (a * ∑ l, m l + b * ∑ l, (j l : ℕ)) hmul
  exact cpow_neg_qNumber_mul_ofReal hq_pos hq_lt ha hw_ne s

/-- Right symmetric zeta identity (with the restored `q^b, r` base and corrected `ab x`
factor) on the complex sector $-\pi/b < \arg(q) \le \pi/b$ with $\lVert q \rVert < 1$ and
$x > 0$. -/
theorem qEulerZeta_symm_aux_right {a b : ℕ} (ha : a % 2 = 1) (hb : 0 < b) (r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (harg_lo : -(Real.pi / b) < q.arg) (harg_hi : q.arg ≤ Real.pi / b)
    (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (QCalculus.qNumber q (a : ℂ)) ^ s / (QCalculus.qNumber (q ^ b) 2) ^ r *
        ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (a * ∑ l, (j l : ℕ)) *
          qEulerZeta r (q ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber q (a : ℂ)) ^ s * (QCalculus.qNumber q (b : ℂ)) ^ s *
        ∑ j : Fin r → Fin b, ∑ i : Fin r → Fin a, ∑' n : Fin r → ℕ,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + n l)) *
            q ^ (∑ l, (b * (i l : ℕ) + a * (j l : ℕ) + a * b * n l)) /
            (QCalculus.qNumber q
              ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
  have h := qEulerZeta_symm_aux_left hb ha r hq harg_lo harg_hi s hx
  rw [h, mul_comm ((QCalculus.qNumber q (b : ℂ)) ^ s)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ tsum_congr fun n ↦ ?_
  have hpow : (∑ l, (a * (j l : ℕ) + b * (i l : ℕ) + b * a * n l)) =
      ∑ l, (b * (i l : ℕ) + a * (j l : ℕ) + a * b * n l) :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  have hden : (b : ℂ) * (a : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
      (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ) =
      (a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
        (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ) := by ring
  rw [hpow, hden]

/-- Real specialization of `qEulerZeta_symm_aux_right` for $q \in (0, 1)$ and
$a b x \notin \mathbb{Z}_{\le 0}$. -/
theorem qEulerZeta_symm_aux_right_ofReal {a b : ℕ} (ha : a % 2 = 1) (hb : 0 < b) (r : ℕ)
    {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) (s : ℂ) {x : ℝ}
    (hx_nz : ∀ k : ℕ, (a : ℝ) * b * x ≠ -(k : ℝ)) :
    (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s / (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r *
        ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (a * ∑ l, (j l : ℕ)) *
          qEulerZeta r ((q : ℂ) ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s * (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ s *
        ∑ j : Fin r → Fin b, ∑ i : Fin r → Fin a, ∑' n : Fin r → ℕ,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + n l)) *
            (q : ℂ) ^ (∑ l, (b * (i l : ℕ) + a * (j l : ℕ) + a * b * n l)) /
            (QCalculus.qNumber (q : ℂ)
              ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
                (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
  have hx_swap : ∀ k : ℕ, (b : ℝ) * a * x ≠ -(k : ℝ) := fun k hk ↦
    hx_nz k (by linarith)
  have h := qEulerZeta_symm_aux_left_ofReal hb ha r hq_pos hq_lt s hx_swap
  rw [h, mul_comm ((QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ s)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ tsum_congr fun n ↦ ?_
  have hpow : (∑ l, (a * (j l : ℕ) + b * (i l : ℕ) + b * a * n l)) =
      ∑ l, (b * (i l : ℕ) + a * (j l : ℕ) + a * b * n l) :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  have hden : (b : ℂ) * (a : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
      (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ) =
      (a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
        (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ) := by ring
  rw [hpow, hden]

private lemma zeta_symm_double_sum_comm {a b r : ℕ} (q s : ℂ) (x : ℝ) :
    (∑ j : Fin r → Fin a, ∑ i : Fin r → Fin b, ∑' n : Fin r → ℕ,
      (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + n l)) *
        q ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * n l)) /
        (QCalculus.qNumber q
          ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s) =
      ∑ j : Fin r → Fin b, ∑ i : Fin r → Fin a, ∑' n : Fin r → ℕ,
        (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + n l)) *
          q ^ (∑ l, (b * (i l : ℕ) + a * (j l : ℕ) + a * b * n l)) /
          (QCalculus.qNumber q
            ((a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
              (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ tsum_congr fun n ↦ ?_
  have hneg : (∑ l, ((j l : ℕ) + (i l : ℕ) + n l)) = ∑ l, ((i l : ℕ) + (j l : ℕ) + n l) :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  have hden : (a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
      (b : ℂ) * (∑ l, (i l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) =
      (a : ℂ) * (b : ℂ) * ((x : ℂ) + (∑ l, n l : ℕ)) +
        (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ) := by ring
  rw [hneg, hden]

/-- Symmetric identity for the multiple $q$-Euler zeta function for odd $a, b \in \mathbb{N}$ on
the principal-branch sector $-\pi / \max(a, b) < \arg(q) \le \pi / \max(a, b)$ with
$\lVert q \rVert < 1$ and $x > 0$ (and all $r \in \mathbb{N}$, $s \in \mathbb{C}$). -/
theorem qEulerZeta_symm {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (harg_lo : -(Real.pi / max a b) < q.arg)
    (harg_hi : q.arg ≤ Real.pi / max a b) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    (QCalculus.qNumber (q ^ b) 2) ^ r * (QCalculus.qNumber q (b : ℂ)) ^ s *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
          qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber q (a : ℂ)) ^ s *
        ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (a * ∑ l, (j l : ℕ)) *
          qEulerZeta r (q ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ)) := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  obtain ⟨⟨harg_a_lo, harg_a_hi⟩, ⟨harg_b_lo, harg_b_hi⟩⟩ :=
    arg_q_div_lt_of_max_lt ha_pos hb_pos harg_lo harg_hi
  have hL := qEulerZeta_symm_aux_left ha_pos hb r hq harg_a_lo harg_a_hi s hx
  have hR := qEulerZeta_symm_aux_right ha hb_pos r hq harg_b_lo harg_b_hi s hx
  have hmid : (QCalculus.qNumber q (b : ℂ)) ^ s / (QCalculus.qNumber (q ^ a) 2) ^ r *
      ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
        qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber q (a : ℂ)) ^ s / (QCalculus.qNumber (q ^ b) 2) ^ r *
        ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (a * ∑ l, (j l : ℕ)) *
          qEulerZeta r (q ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ)) := by
    rw [hL, hR, zeta_symm_double_sum_comm]
  have hqa_norm : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq ha_pos.ne'
  have hqb_norm : ‖q ^ b‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hb_pos.ne'
  have h2a : (QCalculus.qNumber (q ^ a) 2) ^ r ≠ 0 := pow_ne_zero r (qNumber_two_ne_zero hqa_norm)
  have h2b : (QCalculus.qNumber (q ^ b) 2) ^ r ≠ 0 := pow_ne_zero r (qNumber_two_ne_zero hqb_norm)
  have hmul := congrArg ((QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber (q ^ b) 2) ^ r * ·)
    hmid
  calc
    (QCalculus.qNumber (q ^ b) 2) ^ r * (QCalculus.qNumber q (b : ℂ)) ^ s *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
          qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ))
        = (QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber (q ^ b) 2) ^ r *
            ((QCalculus.qNumber q (b : ℂ)) ^ s / (QCalculus.qNumber (q ^ a) 2) ^ r *
              ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
                qEulerZeta r (q ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ))) := by
          field_simp [h2a]
    _ = (QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber (q ^ b) 2) ^ r *
          ((QCalculus.qNumber q (a : ℂ)) ^ s / (QCalculus.qNumber (q ^ b) 2) ^ r *
            ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (a * ∑ l, (j l : ℕ)) *
              qEulerZeta r (q ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ))) := hmul
    _ = (QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber q (a : ℂ)) ^ s *
          ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (a * ∑ l, (j l : ℕ)) *
            qEulerZeta r (q ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ)) := by
          field_simp [h2b]

/-- Real specialization of the multiple $q$-Euler zeta symmetry identity for odd
$a, b \in \mathbb{N}$, $q \in (0, 1)$, $s \in \mathbb{C}$, and $a b x \notin \mathbb{Z}_{\le 0}$. -/
theorem qEulerZeta_symm_ofReal {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (r : ℕ)
    {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) (s : ℂ) {x : ℝ}
    (hx_nz : ∀ k : ℕ, (a : ℝ) * b * x ≠ -(k : ℝ)) :
    (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r * (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ s *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (b * ∑ l, (j l : ℕ)) *
          qEulerZeta r ((q : ℂ) ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
      (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r * (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s *
        ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (a * ∑ l, (j l : ℕ)) *
          qEulerZeta r ((q : ℂ) ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ)) := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  have hL := qEulerZeta_symm_aux_left_ofReal ha_pos hb r hq_pos hq_lt s hx_nz
  have hR := qEulerZeta_symm_aux_right_ofReal ha hb_pos r hq_pos hq_lt s hx_nz
  have hmid :
      (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ s / (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r *
          ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (b * ∑ l, (j l : ℕ)) *
            qEulerZeta r ((q : ℂ) ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ)) =
        (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s / (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r *
          ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (a * ∑ l, (j l : ℕ)) *
            qEulerZeta r ((q : ℂ) ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ)) := by
    rw [hL, hR, zeta_symm_double_sum_comm]
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq_pos] using hq_lt
  have hqa_norm : ‖(q : ℂ) ^ a‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq_norm ha_pos.ne'
  have hqb_norm : ‖(q : ℂ) ^ b‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq_norm hb_pos.ne'
  have h2a : (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r ≠ 0 :=
    pow_ne_zero r (qNumber_two_ne_zero hqa_norm)
  have h2b : (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r ≠ 0 :=
    pow_ne_zero r (qNumber_two_ne_zero hqb_norm)
  have hmul := congrArg
    ((QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r * (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r * ·) hmid
  calc
    (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r * (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ s *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (b * ∑ l, (j l : ℕ)) *
          qEulerZeta r ((q : ℂ) ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ))
        = (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r * (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r *
            ((QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ s / (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r *
              ∑ j : Fin r → Fin a,
                (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (b * ∑ l, (j l : ℕ)) *
                  qEulerZeta r ((q : ℂ) ^ a) s ((b : ℝ) * x + (b : ℝ) / a * ∑ l, (j l : ℝ))) := by
          field_simp [h2a]
    _ = (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r * (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r *
          ((QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s / (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r *
            ∑ j : Fin r → Fin b,
              (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (a * ∑ l, (j l : ℕ)) *
                qEulerZeta r ((q : ℂ) ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ))) := hmul
    _ = (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r * (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ s *
          ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (a * ∑ l, (j l : ℕ)) *
            qEulerZeta r ((q : ℂ) ^ b) s ((a : ℝ) * x + (a : ℝ) / b * ∑ l, (j l : ℝ)) := by
          field_simp [h2b]

end ZetaSymmetry

end Papers.arxiv_1312_6977
