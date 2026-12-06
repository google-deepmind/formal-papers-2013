module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann,
"On the stability of the modified entropy equation", arXiv:1307.0664 (v1),
https://arxiv.org/abs/1307.0664 (DOI: 10.1007/s00025-010-0053-1). Original paper copyright (c)
2013 Eszter Gselmann, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author or copyright
holders is implied. See README.md. -/

public import Papers.arxiv_1307_0664.ParametricStability

/-!
# Stability of the One-Dimensional Modified Entropy Equation

This module formalizes Section 3 of Eszter Gselmann, *On the stability of the modified entropy
equation* (`arXiv:1307.0664v1`, lines 438–822):

1. **Boundary-symmetry counterexample (Theorem 3.1, lines 450–454)**: constructs a function
   $f : \mathbb{R}^3 \to \mathbb{R}$ satisfying the exact modified entropy equation of degree $0$
   on $\mathbb{R}_{++}^3$ (Eq. (3.1) with $\varepsilon_1 = 0$) and exact permutation symmetry
   on $\mathbb{R}_{++}^3$ (Eq. (3.2) restricted to $\mathbb{R}_{++}^3$ with $\varepsilon_2 = 0$),
   yet taking distinct values $\log 6 \neq \log 8$ on the constant-sum slice $x + y + z = 6$
   (`not_modifiedEntropy_zero_stability_without_boundary_symm`), demonstrating why approximate
   permutation symmetry in Eq. (3.2) must hold on $\mathbb{R}_+^3$ (matching
   $f : \mathbb{R}_+^3 \to \mathbb{R}$, proof lines 502, 514, and 531, and Corollary 4.1).
2. **Main stability theorem (Theorem 3.1, lines 442–822)**: establishes all three regimes
   ($\alpha < 0$, $\alpha = 0$, and $0 < \alpha \neq 1$) with the exact published bounds
   $2\varepsilon_1 + 3\varepsilon_2$, $191\varepsilon_1 + 1263\varepsilon_2$, and
   $c_n(\alpha)\varepsilon_1 + d_n(\alpha)\varepsilon_2$ on $(0, n]^3$ (including a uniform
   constant $a \in \mathbb{R}$ across all positive integers $n \ge 1$ in the case
   $0 < \alpha \neq 1$), combining negative-parameter hyperstability (Theorem 2.3) with direct
   symmetric cross-cancellation and simplex-slice midpoints so that the published constants hold
   sharply without the intermediate arithmetic slip at line 522.

## Main declarations

- `Papers.arxiv_1307_0664.modifiedEntropyCoeffC`,
  `Papers.arxiv_1307_0664.modifiedEntropyCoeffD`.
- `Papers.arxiv_1307_0664.not_modifiedEntropy_zero_stability_without_boundary_symm`.
- `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_neg_apply_one`,
  `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_neg`,
  `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_zero`,
  `Papers.arxiv_1307_0664.exists_modifiedEntropy_approx_of_pos`,
  `Papers.arxiv_1307_0664.stability_modifiedEntropyOneDim`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1307.0664v1`):
- Section 3, Theorem 3.1 (Eqs. (3.1)–(3.2), (3.5)–(3.9), lines 442–822):
  `modifiedEntropyCoeffC`, `modifiedEntropyCoeffD`,
  `not_modifiedEntropy_zero_stability_without_boundary_symm`,
  `exists_modifiedEntropy_approx_of_neg`, `exists_modifiedEntropy_approx_of_zero`,
  `exists_modifiedEntropy_approx_of_pos`, `stability_modifiedEntropyOneDim`.

## Formalization notes

In `arXiv:1307.0664v1` (Section 3, Theorem 3.1, lines 443–485):
1. Line 453 quantifies Eq. (3.2) over $x, y, z \in \mathbb{R}_{++}$, whereas proof lines 502,
   514, and 531 evaluate Eq. (3.2) at boundary triples $(0, u, v)$ and $(x, y + z, 0) \in
   \mathbb{R}_+^3$ (and Corollary 4.1 explicitly assumes symmetry on $\mathbb{R}_+^3$); without
   boundary triples, the $\alpha = 0$ conclusion fails even at $\varepsilon_1 = \varepsilon_2 = 0$
   (`not_modifiedEntropy_zero_stability_without_boundary_symm`).
2. Typographical slips in the statement of Theorem 3.1 (writing $\varepsilon \ge 0$ for
   $\varepsilon_1, \varepsilon_2 \ge 0$ at line 443, omitting the existential quantifier
   $\exists a \in \mathbb{R}$ at line 471, and writing $\varepsilon_n$ for $\varepsilon_1$ at line
   475; cf. lines 802–803) are resolved in `exists_modifiedEntropy_approx_of_pos` and
   `stability_modifiedEntropyOneDim`. See `README.md ## Formalization Notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_1307_0664

section PositiveParameterCoefficients

/-- The coefficient $c_n(\alpha) = 2 + 7 \cdot 2^\alpha n^\alpha K(\alpha)$ in the positive-degree
branch of the modified entropy stability theorem. -/
@[expose] def modifiedEntropyCoeffC (n : ℕ) (α : ℝ) : ℝ :=
  2 + 7 * (2 : ℝ) ^ α * (n : ℝ) ^ α * posParamStabilityFactor α

/-- Definitional unfolding of `modifiedEntropyCoeffC`. -/
lemma modifiedEntropyCoeffC_def (n : ℕ) (α : ℝ) :
    modifiedEntropyCoeffC n α = 2 + 7 * (2 : ℝ) ^ α * (n : ℝ) ^ α * posParamStabilityFactor α :=
  rfl

@[simp, grind =]
lemma modifiedEntropyCoeffC_one (α : ℝ) :
    modifiedEntropyCoeffC 1 α = 2 + 7 * (2 : ℝ) ^ α * posParamStabilityFactor α := by
  simp [modifiedEntropyCoeffC_def]

/-- The coefficient $d_n(\alpha) = 4 + 7 \cdot 2^{\alpha + 2} n^\alpha K(\alpha)$ in the
positive-degree branch of the modified entropy stability theorem. -/
@[expose] def modifiedEntropyCoeffD (n : ℕ) (α : ℝ) : ℝ :=
  4 + 7 * (2 : ℝ) ^ (α + 2) * (n : ℝ) ^ α * posParamStabilityFactor α

/-- Definitional unfolding of `modifiedEntropyCoeffD`. -/
lemma modifiedEntropyCoeffD_def (n : ℕ) (α : ℝ) :
    modifiedEntropyCoeffD n α =
      4 + 7 * (2 : ℝ) ^ (α + 2) * (n : ℝ) ^ α * posParamStabilityFactor α :=
  rfl

@[simp, grind =]
lemma modifiedEntropyCoeffD_one (α : ℝ) :
    modifiedEntropyCoeffD 1 α = 4 + 7 * (2 : ℝ) ^ (α + 2) * posParamStabilityFactor α := by
  simp [modifiedEntropyCoeffD_def]

end PositiveParameterCoefficients

section BoundarySymmetryCounterexample

/-- Counterexample showing that restricting approximate ternary permutation symmetry to strictly
positive triples $\mathbb{R}_{++}^3$ (instead of $\mathbb{R}_+^3$) falsifies degree-zero additive
representability even for exact solutions ($\varepsilon_1 = \varepsilon_2 = 0$): the function
$$f(x, y, z) = \begin{cases}
  \log x + \log y + \log z & \text{if } x, y, z > 0, \\
  \log x + 2 \log y & \text{if } x, y > 0 \text{ and } z = 0, \\
  \log y + \log z & \text{if } x = 0 \text{ and } y, z > 0, \\
  0 & \text{otherwise}
\end{cases}$$
satisfies `IsApproxModifiedEntropyOneDim 0 0 f` on $\mathbb{R}_{++}^3$ and is strictly invariant
under all permutations of $(x, y, z) \in \mathbb{R}_{++}^3$, yet no $\varphi_2 : \mathbb{R} \to
\mathbb{R}$ satisfies $|f(x, y, z) - \varphi_2(x + y + z)| \le 191 \cdot 0 + 1263 \cdot 0$ on
$\mathbb{R}_{++}^3$. -/
theorem not_modifiedEntropy_zero_stability_without_boundary_symm :
    ∃ f : ℝ → ℝ → ℝ → ℝ,
      IsApproxModifiedEntropyOneDim 0 0 f ∧
      (∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → ∀ σ : Equiv.Perm (Fin 3),
        |f x y z - f (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2))| ≤ 0) ∧
      ¬ ∃ φ₂ : ℝ → ℝ, ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        |f x y z - φ₂ (x + y + z)| ≤ 191 * (0 : ℝ) + 1263 * (0 : ℝ) := by
  let f : ℝ → ℝ → ℝ → ℝ := fun x y z ↦
    if 0 < x ∧ 0 < y ∧ 0 < z then Real.log x + Real.log y + Real.log z
    else if 0 < x ∧ 0 < y ∧ z = 0 then Real.log x + 2 * Real.log y
    else if x = 0 ∧ 0 < y ∧ 0 < z then Real.log y + Real.log z
    else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [isApproxModifiedEntropyOneDim_iff]
    intro x y z hx hy hz
    have hyz : 0 < y + z := add_pos hy hz
    have hdiv_y : 0 < y / (y + z) := div_pos hy hyz
    have hdiv_z : 0 < z / (y + z) := div_pos hz hyz
    have hf1 : f x y z = Real.log x + Real.log y + Real.log z := by
      simp [f, hx, hy, hz]
    have hf2 : f x (y + z) 0 = Real.log x + 2 * Real.log (y + z) := by
      simp [f, hx, hyz]
    have hf3 : f 0 (y / (y + z)) (z / (y + z)) =
        Real.log (y / (y + z)) + Real.log (z / (y + z)) := by
      simp [f, hdiv_y, hdiv_z]
    rw [hf1, hf2, hf3, Real.rpow_zero, one_mul,
      Real.log_div hy.ne' hyz.ne', Real.log_div hz.ne' hyz.ne']
    have hzero :
        Real.log x + Real.log y + Real.log z - (Real.log x + 2 * Real.log (y + z)) -
          (Real.log y - Real.log (y + z) + (Real.log z - Real.log (y + z))) = 0 := by ring
    rw [hzero, abs_zero]
  · intro x y z hx hy hz σ
    let v : Fin 3 → ℝ := ![x, y, z]
    have hv_pos : ∀ i : Fin 3, 0 < v i := by
      intro i; fin_cases i <;> assumption
    have h1 : f x y z = Real.log x + Real.log y + Real.log z := by
      simp [f, hx, hy, hz]
    have h2 : f (v (σ 0)) (v (σ 1)) (v (σ 2)) =
        Real.log (v (σ 0)) + Real.log (v (σ 1)) + Real.log (v (σ 2)) := by
      simp [f, hv_pos (σ 0), hv_pos (σ 1), hv_pos (σ 2)]
    have hsum :
        Real.log (v (σ 0)) + Real.log (v (σ 1)) + Real.log (v (σ 2)) =
          Real.log x + Real.log y + Real.log z := by
      have hbij := Equiv.sum_comp σ (fun i : Fin 3 ↦ Real.log (v i))
      simpa [Fin.sum_univ_three, v, add_assoc] using hbij
    rw [show (![x, y, z] : Fin 3 → ℝ) = v from rfl, h1, h2, hsum, sub_self, abs_zero]
  · rintro ⟨φ₂, hφ₂⟩
    have h123 := hφ₂ (x := 1) (y := 2) (z := 3) (by norm_num) (by norm_num) (by norm_num)
    have h222 := hφ₂ (x := 2) (y := 2) (z := 2) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) + 2 + 3 = 6 by norm_num] at h123
    rw [show (2 : ℝ) + 2 + 2 = 6 by norm_num] at h222
    have h123_eq : f 1 2 3 = φ₂ 6 := by
      have h0 : |f 1 2 3 - φ₂ 6| ≤ 0 := by linarith
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    have h222_eq : f 2 2 2 = φ₂ 6 := by
      have h0 : |f 2 2 2 - φ₂ 6| ≤ 0 := by linarith
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    have hf123 : f 1 2 3 = Real.log 6 := by
      have h : f 1 2 3 = Real.log 1 + Real.log 2 + Real.log 3 := by
        simp [f]
      rw [h, Real.log_one, zero_add, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hf222 : f 2 2 2 = Real.log 8 := by
      have h : f 2 2 2 = Real.log 2 + Real.log 2 + Real.log 2 := by
        simp [f]
      rw [h, ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hlog_eq : Real.log 6 = Real.log 8 := by linarith
    have h68 : (6 : ℝ) = 8 :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) hlog_eq
    norm_num at h68

end BoundarySymmetryCounterexample

section MainStabilityProof

/-- Key reduction from an approximate modified entropy solution $f$ on $\mathbb{R}_+^3$ to the
unit-sum boundary slice $h(t) = f(0, t, 1 - t)$:
1. $|h(t) - h(1 - t)| \le \varepsilon_2$ for all $t \in (0, 1)$;
2. $h$ satisfies `IsApproxParametricInfoOnOpenTriangle α (2 * ε₁ + 3 * ε₂) h` on $D^\circ$. -/
private lemma boundarySlice_approx_parametric {α ε₁ ε₂ : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf_eq : IsApproxModifiedEntropyOneDim α ε₁ f)
    (hf_sym : IsApproxSymmetricTernaryOnNonneg ε₂ f) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, |f 0 t (1 - t) - f 0 (1 - t) t| ≤ ε₂) ∧
      IsApproxParametricInfoOnOpenTriangle α (2 * ε₁ + 3 * ε₂) (fun t ↦ f 0 t (1 - t)) := by
  refine ⟨fun t ht ↦ hf_sym.swap_second_third le_rfl ht.1.le (sub_pos.mpr ht.2).le, ?_⟩
  intro x y hxy
  obtain ⟨hx, hy, hsum⟩ : 0 < x ∧ 0 < y ∧ x + y < 1 := mem_openTriangle_iff.mp hxy
  set z : ℝ := 1 - x - y
  have hz : 0 < z := by dsimp [z]; linarith
  have hyz_eq : y + z = 1 - x := by dsimp [z]; ring
  have hxz_eq : x + z = 1 - y := by dsimp [z]; ring
  have h1x_pos : 0 < 1 - x := by linarith
  have h1y_pos : 0 < 1 - y := by linarith
  have hzy_div : z / (1 - x) = 1 - y / (1 - x) := by
    dsimp [z]; field_simp [h1x_pos.ne']
  have hzx_div : z / (1 - y) = 1 - x / (1 - y) := by
    dsimp [z]; field_simp [h1y_pos.ne']; ring
  have heq1 := hf_eq hx hy hz
  have heq2 := hf_eq hy hx hz
  rw [hyz_eq, hzy_div] at heq1
  rw [hxz_eq, hzx_div] at heq2
  have hsym_xy : |f x y z - f y x z| ≤ ε₂ :=
    hf_sym.swap_first_second hx.le hy.le hz.le
  have hsym_x : |f x (1 - x) 0 - f 0 x (1 - x)| ≤ ε₂ :=
    hf_sym.rotate_right hx.le h1x_pos.le le_rfl
  have hsym_y : |f y (1 - y) 0 - f 0 y (1 - y)| ≤ ε₂ :=
    hf_sym.rotate_right hy.le h1y_pos.le le_rfl
  set E₁ := f x y z - f x (1 - x) 0 - (1 - x) ^ α * f 0 (y / (1 - x)) (1 - y / (1 - x))
  set E₂ := f y x z - f y (1 - y) 0 - (1 - y) ^ α * f 0 (x / (1 - y)) (1 - x / (1 - y))
  have hE₁ : |E₁| ≤ ε₁ := heq1
  have hE₂ : |E₂| ≤ ε₁ := heq2
  set S₀ := f x y z - f y x z
  set S₁ := f 0 x (1 - x) - f x (1 - x) 0
  set S₂ := f y (1 - y) 0 - f 0 y (1 - y)
  have hS₁ : |S₁| ≤ ε₂ := by dsimp [S₁]; rw [abs_sub_comm]; exact hsym_x
  have hS₂ : |S₂| ≤ ε₂ := hsym_y
  have hident :
      f 0 x (1 - x) + (1 - x) ^ α * f 0 (y / (1 - x)) (1 - y / (1 - x)) -
        f 0 y (1 - y) - (1 - y) ^ α * f 0 (x / (1 - y)) (1 - x / (1 - y)) =
        -E₁ + E₂ + S₀ + S₁ + S₂ := by
    dsimp [E₁, E₂, S₀, S₁, S₂]; ring
  rw [hident]
  have ht1 := abs_add_le (-E₁ + E₂ + S₀ + S₁) S₂
  have ht2 := abs_add_le (-E₁ + E₂ + S₀) S₁
  have ht3 := abs_add_le (-E₁ + E₂) S₀
  have ht4 := abs_add_le (-E₁) E₂
  rw [abs_neg] at ht4
  linarith

/-- Constant-sum simplex midpoint lemma: if $\tilde f : \mathbb{R}^3 \to \mathbb{R}$ and
$g : \mathbb{R}^2 \to \mathbb{R}$ satisfy:
- $|\tilde f(x, y, z) - g(x, y + z)| \le \eta_1$ whenever $x, y, z > 0$ and $x + y + z = s$,
- $|\tilde f(x, y, z) - \tilde f(y, x, z)| \le \varepsilon_2$ whenever $x, y, z > 0$ and
  $x + y + z = s$,
- $|g(u, s - u) - g(s - u, u)| \le \varepsilon_2$ for all $u \in (0, s)$,
then the midpoint $\mu = (\sup_{u \in (0, s)} g(u, s - u) + \inf_{u \in (0, s)} g(u, s - u)) / 2$
satisfies $|\tilde f(x, y, z) - \mu| \le 2\eta_1 + \frac{3}{2}\varepsilon_2$ whenever $x, y, z > 0$
and $x + y + z = s$. -/
private lemma exists_slice_const_approx {s η₁ ε₂ : ℝ} (hs : 0 < s) (hε₂ : 0 ≤ ε₂)
    {ftilde : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hfg : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → x + y + z = s →
      |ftilde x y z - g x (y + z)| ≤ η₁)
    (hfsym : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → x + y + z = s →
      |ftilde x y z - ftilde y x z| ≤ ε₂)
    (hgsym : ∀ u ∈ Set.Ioo (0 : ℝ) s, |g u (s - u) - g (s - u) u| ≤ ε₂) :
    ∃ μ : ℝ, ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → x + y + z = s →
      |ftilde x y z - μ| ≤ 2 * η₁ + (3 / 2 : ℝ) * ε₂ := by
  have hη₁ : 0 ≤ η₁ := by
    have h := hfg (x := s / 3) (y := s / 3) (z := s / 3)
      (by linarith) (by linarith) (by linarith) (by ring)
    exact (abs_nonneg _).trans h
  have hpair_lt : ∀ {u v : ℝ}, 0 < u → 0 < v → u + v < s →
      |g u (s - u) - g v (s - v)| ≤ 2 * η₁ + ε₂ := by
    intro u v hu hv huv
    let z : ℝ := s - u - v
    have hz : 0 < z := by dsimp [z]; linarith
    have h1 := hfg hu hv hz (by dsimp [z]; ring)
    have h2 := hfg hv hu hz (by dsimp [z]; ring)
    have h3 := hfsym hu hv hz (by dsimp [z]; ring)
    rw [show v + z = s - u by dsimp [z]; ring] at h1
    rw [show u + z = s - v by dsimp [z]; ring] at h2
    set A := g u (s - u) - ftilde u v z
    set B := ftilde u v z - ftilde v u z
    set C := ftilde v u z - g v (s - v)
    have hA : |A| ≤ η₁ := by dsimp [A]; rw [abs_sub_comm]; exact h1
    rw [show g u (s - u) - g v (s - v) = A + B + C by dsimp [A, B, C]; ring]
    have ht1 := abs_add_le (A + B) C
    have ht2 := abs_add_le A B
    linarith
  have hdiam : ∀ u ∈ Set.Ioo (0 : ℝ) s, ∀ v ∈ Set.Ioo (0 : ℝ) s,
      |g u (s - u) - g v (s - v)| ≤ 2 * η₁ + 3 * ε₂ := by
    intro u hu v hv
    let u₁ : ℝ := min u (s - u)
    let v₁ : ℝ := min v (s - v)
    have hu₁_pos : 0 < u₁ := lt_min hu.1 (sub_pos.mpr hu.2)
    have hv₁_pos : 0 < v₁ := lt_min hv.1 (sub_pos.mpr hv.2)
    have hu₁_le : u₁ ≤ s / 2 := by
      have h1 : u₁ ≤ u := min_le_left _ _
      have h2 : u₁ ≤ s - u := min_le_right _ _
      linarith
    have hv₁_le : v₁ ≤ s / 2 := by
      have h1 : v₁ ≤ v := min_le_left _ _
      have h2 : v₁ ≤ s - v := min_le_right _ _
      linarith
    have hu_step : |g u (s - u) - g u₁ (s - u₁)| ≤ ε₂ := by
      rcases min_cases u (s - u) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · dsimp [u₁]; rw [hmin, sub_self, abs_zero]; exact hε₂
      · dsimp [u₁]; rw [hmin, sub_sub_cancel]; exact hgsym u hu
    have hv_step : |g v₁ (s - v₁) - g v (s - v)| ≤ ε₂ := by
      rcases min_cases v (s - v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · dsimp [v₁]; rw [hmin, sub_self, abs_zero]; exact hε₂
      · dsimp [v₁]; rw [hmin, sub_sub_cancel, abs_sub_comm]; exact hgsym v hv
    have hmid : |g u₁ (s - u₁) - g v₁ (s - v₁)| ≤ 2 * η₁ + ε₂ := by
      rcases eq_or_lt_of_le (add_le_add hu₁_le hv₁_le) with heq | hlt
      · have hu_eq : u₁ = s / 2 := by linarith
        have hv_eq : v₁ = s / 2 := by linarith
        rw [hu_eq, hv_eq, sub_self, abs_zero]; positivity
      · rw [add_halves] at hlt
        exact hpair_lt hu₁_pos hv₁_pos hlt
    set A := g u (s - u) - g u₁ (s - u₁)
    set B := g u₁ (s - u₁) - g v₁ (s - v₁)
    set C := g v₁ (s - v₁) - g v (s - v)
    rw [show g u (s - u) - g v (s - v) = A + B + C by dsimp [A, B, C]; ring]
    have ht1 := abs_add_le (A + B) C
    have ht2 := abs_add_le A B
    linarith
  let S : Set ℝ := (fun u ↦ g u (s - u)) '' Set.Ioo 0 s
  have hs2 : s / 2 ∈ Set.Ioo (0 : ℝ) s := ⟨by linarith, by linarith⟩
  have hS_ne : S.Nonempty := ⟨g (s / 2) (s - s / 2), s / 2, hs2, rfl⟩
  have hS_up : BddAbove S := by
    refine ⟨g (s / 2) (s - s / 2) + (2 * η₁ + 3 * ε₂), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h := (abs_le.mp (hdiam u hu (s / 2) hs2)).2
    linarith
  have hS_lo : BddBelow S := by
    refine ⟨g (s / 2) (s - s / 2) - (2 * η₁ + 3 * ε₂), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h := (abs_le.mp (hdiam u hu (s / 2) hs2)).1
    linarith
  have hsup_sub_inf : sSup S - sInf S ≤ 2 * η₁ + 3 * ε₂ := by
    rw [sub_le_iff_le_add]
    refine csSup_le hS_ne ?_
    rintro _ ⟨u, hu, rfl⟩
    have h_inf : g u (s - u) - (2 * η₁ + 3 * ε₂) ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨v, hv, rfl⟩
      have h := (abs_le.mp (hdiam u hu v hv)).2
      linarith
    linarith
  let μ : ℝ := (sSup S + sInf S) / 2
  refine ⟨μ, fun x y z hx hy hz hxyz ↦ ?_⟩
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) s := ⟨hx, by linarith⟩
  have hgx_mem : g x (s - x) ∈ S := ⟨x, hx_mem, rfl⟩
  have h_le_sup : g x (s - x) ≤ sSup S := le_csSup hS_up hgx_mem
  have h_inf_le : sInf S ≤ g x (s - x) := csInf_le hS_lo hgx_mem
  have hgx_μ : |g x (s - x) - μ| ≤ η₁ + (3 / 2 : ℝ) * ε₂ := by
    rw [abs_le]
    dsimp [μ]
    constructor <;> linarith
  have hfx := hfg hx hy hz hxyz
  rw [show y + z = s - x by linarith] at hfx
  have htri := abs_add_le (ftilde x y z - g x (s - x)) (g x (s - x) - μ)
  rw [show ftilde x y z - g x (s - x) + (g x (s - x) - μ) = ftilde x y z - μ by ring] at htri
  linarith

/-- Direct cross-cancellation approximation for an approximately symmetric, approximately
$\alpha$-parametric function $h$ on $(0, 1)$ across all $\alpha \ge 0$ with $\alpha \neq 1$:
if `IsApproxParametricInfoOnOpenTriangle α ε h` and $|h(x) - h(1 - x)| \le \delta$ on $(0, 1)$,
then setting $a = h(1 / 2) / (2^{1 - \alpha} - 1)$ yields
$$|h(x) - (a x^\alpha + a (1 - x)^\alpha - a)| \le
  \frac{3 \varepsilon + 4 \delta}{|2^{1 - \alpha} - 1|}$$
for all $x \in (0, 1)$. -/
private lemma approx_symm_parametric_nonneg {α ε δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≠ 1)
    (hε : 0 ≤ ε) (hδ_nn : 0 ≤ δ) {h : ℝ → ℝ}
    (hh : IsApproxParametricInfoOnOpenTriangle α ε h)
    (hsym : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |h x - h (1 - x)| ≤ δ) :
    let a : ℝ := h (1 / 2) / ((2 : ℝ) ^ (1 - α) - 1)
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |h x - (a * x ^ α + a * (1 - x) ^ α - a)| ≤
        (3 * ε + 4 * δ) / |(2 : ℝ) ^ (1 - α) - 1| := by
  intro a x hx
  have hp1 : 0 < 1 - x := by linarith [hx.2]
  have hden_ne : (2 : ℝ) ^ (1 - α) - 1 ≠ 0 := by
    intro heq
    have hpow : (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; linarith
    have hinj := (Real.rpow_right_inj zero_lt_two one_lt_two.ne').mp hpow
    exact hα1 (by linarith)
  have hden_abs_pos : 0 < |(2 : ℝ) ^ (1 - α) - 1| := abs_pos.mpr hden_ne
  -- Apply the 4-point cross-cancellation identity at `p = x`, `q = 1/2`:
  let F₀ : ℝ → ℝ → ℝ := fun p q ↦
    h p + p ^ α * h q - h (p * q) - (1 - p * q) ^ α * h ((1 - p) / (1 - p * q))
  have hF₀_le : ∀ {p q : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 → q ∈ Set.Ioo (0 : ℝ) 1 →
      |F₀ p q| ≤ ε + δ := by
    intro p q hp hq
    have hineq := hh (one_sub_smul_mem_openTriangle hp hq)
    rw [show 1 - (1 - p) = p by ring, mul_div_cancel_left₀ q hp.1.ne'] at hineq
    have hs := hsym p hp
    set A := h (1 - p) + p ^ α * h q - h (p * q) - (1 - p * q) ^ α * h ((1 - p) / (1 - p * q))
    rw [show F₀ p q = (h p - h (1 - p)) + A by dsimp [F₀, A]; ring]
    have htri := abs_add_le (h p - h (1 - p)) A
    linarith
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hpq : 0 < 1 - x * (1 / 2) := by linarith [hx.2]
  have hr_p : (1 - x) / (1 - x * (1 / 2)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hp1 hpq, (div_lt_one hpq).mpr (by linarith [hx.1])⟩
  have hr_q : (1 - (1 / 2 : ℝ)) / (1 - x * (1 / 2)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by norm_num) hpq, (div_lt_one hpq).mpr (by linarith [hx.2])⟩
  have hrp_mul : (1 - (1 / 2 : ℝ)) / (1 - x * (1 / 2)) * x = 1 - (1 - x) / (1 - x * (1 / 2)) := by
    rw [div_mul_eq_mul_div, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpq.ne']; ring
  have h1rp : 1 - (1 - (1 / 2 : ℝ)) / (1 - x * (1 / 2)) * x = (1 - x) / (1 - x * (1 / 2)) := by
    rw [hrp_mul]; ring
  have hquot :
      (1 - (1 - (1 / 2 : ℝ)) / (1 - x * (1 / 2))) /
        (1 - (1 - (1 / 2 : ℝ)) / (1 - x * (1 / 2)) * x) = 1 / 2 := by
    have hnum :
        1 - (1 - (1 / 2 : ℝ)) / (1 - x * (1 / 2)) =
          (1 / 2 : ℝ) * ((1 - x) / (1 - x * (1 / 2))) := by
      rw [sub_eq_iff_eq_add, eq_comm, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hpq.ne']
      ring
    rw [h1rp, hnum, mul_div_cancel_right₀ (1 / 2 : ℝ) (div_pos hp1 hpq).ne']
  have hpow_q :
      (1 - x * (1 / 2)) ^ α * ((1 - (1 / 2 : ℝ)) / (1 - x * (1 / 2))) ^ α =
        (1 - (1 / 2 : ℝ)) ^ α := by
    rw [Real.div_rpow (by norm_num) hpq.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpq α).ne']
  have hpow_p :
      (1 - x * (1 / 2)) ^ α * ((1 - x) / (1 - x * (1 / 2))) ^ α = (1 - x) ^ α := by
    rw [Real.div_rpow hp1.le hpq.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpq α).ne']
  have hcross_eq :
      h x * ((1 / 2 : ℝ) ^ α + (1 - (1 / 2 : ℝ)) ^ α - 1) -
          h (1 / 2) * (x ^ α + (1 - x) ^ α - 1) =
        (F₀ (1 / 2) x - F₀ x (1 / 2)) +
          (1 - x * (1 / 2)) ^ α *
            (F₀ ((1 - (1 / 2 : ℝ)) / (1 - x * (1 / 2))) x +
              (h (1 - (1 - x) / (1 - x * (1 / 2))) - h ((1 - x) / (1 - x * (1 / 2))))) := by
    dsimp [F₀]
    simp only [mul_comm (1 / 2 : ℝ) x]
    rw [hquot, h1rp, hrp_mul]
    linear_combination -(h x * hpow_q) + h (1 / 2) * hpow_p
  have hhalf_pow : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  have hq_den : (1 / 2 : ℝ) ^ α + (1 - (1 / 2 : ℝ)) ^ α - 1 = (2 : ℝ) ^ (1 - α) - 1 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hhalf_pow, ← two_mul,
      sub_eq_add_neg (1 : ℝ) α, Real.rpow_add zero_lt_two 1 (-α), Real.rpow_one]
  have h1 := hF₀_le hq hx
  have h2 := hF₀_le hx hq
  have h3 := hF₀_le hr_q hx
  have h4 : |h (1 - (1 - x) / (1 - x * (1 / 2))) - h ((1 - x) / (1 - x * (1 / 2)))| ≤ δ := by
    rw [abs_sub_comm]; exact hsym _ hr_p
  have hpq_pow_nn : 0 ≤ (1 - x * (1 / 2)) ^ α := Real.rpow_nonneg hpq.le α
  have hpq_pow_le : (1 - x * (1 / 2)) ^ α ≤ 1 :=
    Real.rpow_le_one hpq.le (by linarith [hx.1]) hα
  set A := F₀ (1 / 2) x
  set B := F₀ x (1 / 2)
  set C := F₀ ((1 - (1 / 2 : ℝ)) / (1 - x * (1 / 2))) x
  set D := h (1 - (1 - x) / (1 - x * (1 / 2))) - h ((1 - x) / (1 - x * (1 / 2)))
  have hCD : |C + D| ≤ ε + 2 * δ := by have := abs_add_le C D; linarith
  have hmul : |(1 - x * (1 / 2)) ^ α * (C + D)| ≤ ε + 2 * δ := by
    rw [abs_mul, abs_of_nonneg hpq_pow_nn]
    exact (mul_le_mul_of_nonneg_left hCD hpq_pow_nn).trans
      ((mul_le_mul_of_nonneg_right hpq_pow_le (by linarith)).trans (by linarith))
  have hnum_le :
      |h x * ((2 : ℝ) ^ (1 - α) - 1) - h (1 / 2) * (x ^ α + (1 - x) ^ α - 1)| ≤
        3 * ε + 4 * δ := by
    rw [← hq_den, hcross_eq]
    have ht1 := abs_add_le (A - B) ((1 - x * (1 / 2)) ^ α * (C + D))
    have ht2 := abs_sub A B
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum_le hden_abs_pos.le
  have habs :
      |h x * ((2 : ℝ) ^ (1 - α) - 1) - h (1 / 2) * (x ^ α + (1 - x) ^ α - 1)| /
          |(2 : ℝ) ^ (1 - α) - 1| =
        |h x - (a * x ^ α + a * (1 - x) ^ α - a)| := by
    rw [← abs_div]
    congr 1
    dsimp [a]
    field_simp [hden_ne]
  rwa [habs] at hdiv

/-- Scaling reduction for the approximate modified entropy equation: if `f` satisfies
`IsApproxModifiedEntropyOneDim α ε₁ f` and its unit-sum boundary slice `t ↦ f 0 t (1 - t)` is
approximated on `(0, 1)` within `B ≥ 0` by `t ↦ a * t ^ α + a * (1 - t) ^ α - a`, then the
power-subtracted remainder `f x y z - (a * x ^ α + a * y ^ α + a * z ^ α)` is approximated by
`f x (y + z) 0 - a * x ^ α - a * (y + z) ^ α` within `ε₁ + (y + z) ^ α * B` on `ℝ_{++}^3`. -/
private lemma abs_modifiedEntropy_reduced_sub_le {α ε₁ B a : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf_eq : IsApproxModifiedEntropyOneDim α ε₁ f)
    (hh : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |f 0 t (1 - t) - (a * t ^ α + a * (1 - t) ^ α - a)| ≤ B)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    |(f x y z - (a * x ^ α + a * y ^ α + a * z ^ α)) -
        (f x (y + z) 0 - a * x ^ α - a * (y + z) ^ α)| ≤
      ε₁ + (y + z) ^ α * B := by
  have hyz : 0 < y + z := add_pos hy hz
  have hy_mem : y / (y + z) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hy hyz, (div_lt_one hyz).mpr (by linarith)⟩
  have h1my : 1 - y / (y + z) = z / (y + z) := by field_simp [hyz.ne']; ring
  have hest := hh (y / (y + z)) hy_mem
  rw [h1my] at hest
  have hyz_pow_nn : 0 ≤ (y + z) ^ α := Real.rpow_nonneg hyz.le α
  have hmul := mul_le_mul_of_nonneg_left hest hyz_pow_nn
  have hpy : (y + z) ^ α * (y / (y + z)) ^ α = y ^ α := by
    rw [Real.div_rpow hy.le hyz.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyz α).ne']
  have hpz : (y + z) ^ α * (z / (y + z)) ^ α = z ^ α := by
    rw [Real.div_rpow hz.le hyz.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyz α).ne']
  have habs_scale :
      (y + z) ^ α *
          |f 0 (y / (y + z)) (z / (y + z)) -
            (a * (y / (y + z)) ^ α + a * (z / (y + z)) ^ α - a)| =
        |(y + z) ^ α * f 0 (y / (y + z)) (z / (y + z)) -
          (a * y ^ α + a * z ^ α - a * (y + z) ^ α)| := by
    symm
    calc
      |(y + z) ^ α * f 0 (y / (y + z)) (z / (y + z)) -
          (a * y ^ α + a * z ^ α - a * (y + z) ^ α)|
        = |(y + z) ^ α *
            (f 0 (y / (y + z)) (z / (y + z)) -
              (a * (y / (y + z)) ^ α + a * (z / (y + z)) ^ α - a))| := by
            congr 1
            linear_combination a * hpy + a * hpz
      _ = (y + z) ^ α *
            |f 0 (y / (y + z)) (z / (y + z)) -
              (a * (y / (y + z)) ^ α + a * (z / (y + z)) ^ α - a)| := by
            rw [abs_mul, abs_of_nonneg hyz_pow_nn]
  rw [habs_scale] at hmul
  have heq := hf_eq hx hy hz
  set P := f x y z - f x (y + z) 0 - (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z))
  set Q := (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z)) -
    (a * y ^ α + a * z ^ α - a * (y + z) ^ α)
  rw [show (f x y z - (a * x ^ α + a * y ^ α + a * z ^ α)) -
      (f x (y + z) 0 - a * x ^ α - a * (y + z) ^ α) = P + Q by dsimp [P, Q]; ring]
  have htri := abs_add_le P Q
  linarith

/-- Normalized negative-degree ($\alpha < 0$) stability of the one-dimensional modified entropy
equation: produces $a \in \mathbb{R}$ and $\varphi_1 : \mathbb{R} \to \mathbb{R}$ with
$\varphi_1(1) = -a$ (matching the boundary condition for a symmetric exact solution) such that
$$|f(x, y, z) - (a x^\alpha + a y^\alpha + a z^\alpha + \varphi_1(x + y + z))|
  \le 2 \varepsilon_1 + 3 \varepsilon_2$$
for all $x, y, z > 0$. -/
theorem exists_modifiedEntropy_approx_of_neg_apply_one {α ε₁ ε₂ : ℝ} (hα : α < 0)
    (hε₂ : 0 ≤ ε₂) {f : ℝ → ℝ → ℝ → ℝ}
    (hf_eq : IsApproxModifiedEntropyOneDim α ε₁ f)
    (hf_sym : IsApproxSymmetricTernaryOnNonneg ε₂ f) :
    ∃ (a : ℝ) (φ₁ : ℝ → ℝ), φ₁ 1 = -a ∧
      ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        |f x y z - (a * x ^ α + a * y ^ α + a * z ^ α + φ₁ (x + y + z))| ≤
          2 * ε₁ + 3 * ε₂ := by
  classical
  have hε₁ : 0 ≤ ε₁ := (abs_nonneg _).trans (hf_eq zero_lt_one zero_lt_one zero_lt_one)
  obtain ⟨hh_sym, hh_param⟩ := boundarySlice_approx_parametric hf_eq hf_sym
  obtain ⟨a, b, hab⟩ := exists_eq_of_approx_parametricInfo_neg hα hh_param
  have hab_eq : a = b := by
    by_contra hne
    have hdiff_pos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have h2_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos zero_lt_two (-α)
    let M : ℝ := max ((2 : ℝ) ^ (-α) + 1) ((2 : ℝ) ^ (-α) + (ε₂ + 1) / |a - b|)
    have hM_gt : (2 : ℝ) ^ (-α) < M := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
    have hM_pos : 0 < M := lt_trans h2_pos hM_gt
    let t : ℝ := M ^ α⁻¹
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hM_pos α⁻¹
    have ht_lt_half : t < 1 / 2 := by
      have h1 : M ^ α⁻¹ < ((2 : ℝ) ^ (-α)) ^ α⁻¹ :=
        Real.rpow_lt_rpow_of_neg h2_pos hM_gt (inv_lt_zero.mpr hα)
      rw [← Real.rpow_mul zero_le_two, neg_mul, mul_inv_cancel₀ hα.ne, Real.rpow_neg_one] at h1
      norm_num at h1
      exact h1
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, by linarith⟩
    have h1t_mem : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ht_pow : t ^ α = M := by
      dsimp [t]
      rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hα.ne, Real.rpow_one]
    have h1t_pow : (1 - t) ^ α < (2 : ℝ) ^ (-α) := by
      have hhalf_pow : (1 / 2 : ℝ) ^ α = (2 : ℝ) ^ (-α) := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
      rw [← hhalf_pow]
      exact Real.rpow_lt_rpow_of_neg (by norm_num) (by linarith) hα
    have hsym_t := hh_sym t ht_mem
    have hval1 : f 0 t (1 - t) = a * t ^ α + b * (1 - t) ^ α - b := hab t ht_mem
    have hval2 : f 0 (1 - t) t = a * (1 - t) ^ α + b * t ^ α - b := by
      have h := hab (1 - t) h1t_mem
      rwa [sub_sub_cancel] at h
    rw [hval1, hval2,
      show a * t ^ α + b * (1 - t) ^ α - b - (a * (1 - t) ^ α + b * t ^ α - b) =
        (a - b) * (t ^ α - (1 - t) ^ α) by ring, abs_mul] at hsym_t
    have hgap_ge : (ε₂ + 1) / |a - b| ≤ M - (2 : ℝ) ^ (-α) := by
      have hle : (2 : ℝ) ^ (-α) + (ε₂ + 1) / |a - b| ≤ M := le_max_right _ _
      linarith
    have hpow_gt : (ε₂ + 1) / |a - b| < t ^ α - (1 - t) ^ α := by
      rw [ht_pow]; linarith
    have habs_pos : 0 < t ^ α - (1 - t) ^ α :=
      lt_of_le_of_lt (div_nonneg (by linarith) hdiff_pos.le) hpow_gt
    rw [abs_of_pos habs_pos] at hsym_t
    have hmul_gt := (div_lt_iff₀ hdiff_pos).mp hpow_gt
    linarith
  subst hab_eq
  let ftilde : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ f x y z - (a * x ^ α + a * y ^ α + a * z ^ α)
  let g : ℝ → ℝ → ℝ := fun x u ↦ f x u 0 - a * x ^ α - a * u ^ α
  have hfg : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      |ftilde x y z - g x (y + z)| ≤ ε₁ := by
    intro x y z hx hy hz
    have h := abs_modifiedEntropy_reduced_sub_le (B := 0) (a := a) hf_eq
      (fun t ht ↦ by rw [hab t ht, sub_self, abs_zero]) hx hy hz
    simpa [ftilde, g] using h
  have hslice : ∀ s : ℝ, 0 < s → ∃ μ : ℝ, ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      x + y + z = s → |ftilde x y z - μ| ≤ 2 * ε₁ + (3 / 2 : ℝ) * ε₂ := by
    intro s hs
    refine exists_slice_const_approx hs hε₂ (ftilde := ftilde) (g := g)
      (fun x y z hx hy hz _ ↦ hfg hx hy hz)
      (fun x y z hx hy hz _ ↦ ?_)
      (fun u hu ↦ ?_)
    · rw [show ftilde x y z - ftilde y x z = f x y z - f y x z by dsimp [ftilde]; ring]
      exact hf_sym.swap_first_second hx.le hy.le hz.le
    · rw [show g u (s - u) - g (s - u) u = f u (s - u) 0 - f (s - u) u 0 by dsimp [g]; ring]
      exact hf_sym.swap_first_second hu.1.le (sub_pos.mpr hu.2).le le_rfl
  let φ₁ : ℝ → ℝ := fun s ↦ if s = 1 then -a else if hs : 0 < s then (hslice s hs).choose else 0
  refine ⟨a, φ₁, ite_eq_left rfl, fun x y z hx hy hz ↦ ?_⟩
  by_cases hsum1 : x + y + z = 1
  · have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx, by linarith⟩
    have hyz_eq : y + z = 1 - x := by linarith
    have hfg1 := hfg hx hy hz
    rw [hyz_eq] at hfg1
    have hrot : |f x (1 - x) 0 - f 0 x (1 - x)| ≤ ε₂ :=
      hf_sym.rotate_right hx.le (by linarith) le_rfl
    have hg_sub : g x (1 - x) - (-a) = f x (1 - x) 0 - f 0 x (1 - x) := by
      dsimp [g]; rw [hab x hx_mem]; ring
    have htri := abs_add_le (ftilde x y z - g x (1 - x)) (g x (1 - x) - (-a))
    rw [show ftilde x y z - g x (1 - x) + (g x (1 - x) - (-a)) = ftilde x y z - (-a) by ring,
      hg_sub] at htri
    have hφ1 : φ₁ (x + y + z) = -a := by simp [φ₁, hsum1]
    rw [hφ1, show f x y z - (a * x ^ α + a * y ^ α + a * z ^ α + -a) =
        ftilde x y z - (-a) by dsimp [ftilde]; ring]
    linarith
  · have hs : 0 < x + y + z := by linarith
    have hφ : φ₁ (x + y + z) = (hslice (x + y + z) hs).choose := by simp [φ₁, hsum1, hs]
    have hbound := (hslice (x + y + z) hs).choose_spec hx hy hz rfl
    rw [← hφ] at hbound
    rw [show f x y z - (a * x ^ α + a * y ^ α + a * z ^ α + φ₁ (x + y + z)) =
        ftilde x y z - φ₁ (x + y + z) by dsimp [ftilde]; ring]
    linarith [hbound, hε₂]

/-- Negative-degree ($\alpha < 0$) branch of Theorem 3.1 (`main.tex:442-462`, `arXiv:1307.0664v1`,
Eqs. (3.1)–(3.2)): if $f : \mathbb{R}^3 \to \mathbb{R}$ satisfies
`IsApproxModifiedEntropyOneDim α ε₁ f` on $\mathbb{R}_{++}^3$ and
`IsApproxSymmetricTernaryOnNonneg ε₂ f` on $\mathbb{R}_+^3$, then there exist $a \in \mathbb{R}$
and $\varphi_1 : \mathbb{R} \to \mathbb{R}$ such that
$$|f(x, y, z) - (a x^\alpha + a y^\alpha + a z^\alpha + \varphi_1(x + y + z))|
  \le 2 \varepsilon_1 + 3 \varepsilon_2$$
for all $x, y, z > 0$. -/
theorem exists_modifiedEntropy_approx_of_neg {α ε₁ ε₂ : ℝ} (hα : α < 0)
    (hε₂ : 0 ≤ ε₂) {f : ℝ → ℝ → ℝ → ℝ}
    (hf_eq : IsApproxModifiedEntropyOneDim α ε₁ f)
    (hf_sym : IsApproxSymmetricTernaryOnNonneg ε₂ f) :
    ∃ (a : ℝ) (φ₁ : ℝ → ℝ), ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      |f x y z - (a * x ^ α + a * y ^ α + a * z ^ α + φ₁ (x + y + z))| ≤
        2 * ε₁ + 3 * ε₂ := by
  obtain ⟨a, φ₁, -, hbound⟩ := exists_modifiedEntropy_approx_of_neg_apply_one hα hε₂ hf_eq hf_sym
  exact ⟨a, φ₁, hbound⟩

/-- Zero-degree ($\alpha = 0$) branch of Theorem 3.1 (`main.tex:442-454`, `main.tex:464-469`,
`arXiv:1307.0664v1`, Eqs. (3.1)–(3.2)): if $f : \mathbb{R}^3 \to \mathbb{R}$ satisfies
`IsApproxModifiedEntropyOneDim 0 ε₁ f` on $\mathbb{R}_{++}^3$ and
`IsApproxSymmetricTernaryOnNonneg ε₂ f` on $\mathbb{R}_+^3$, then there exists
$\varphi_2 : \mathbb{R} \to \mathbb{R}$ such that
$$|f(x, y, z) - \varphi_2(x + y + z)| \le 191 \varepsilon_1 + 1263 \varepsilon_2$$
for all $x, y, z > 0$. -/
theorem exists_modifiedEntropy_approx_of_zero {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {f : ℝ → ℝ → ℝ → ℝ}
    (hf_eq : IsApproxModifiedEntropyOneDim 0 ε₁ f)
    (hf_sym : IsApproxSymmetricTernaryOnNonneg ε₂ f) :
    ∃ φ₂ : ℝ → ℝ, ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      |f x y z - φ₂ (x + y + z)| ≤ 191 * ε₁ + 1263 * ε₂ := by
  classical
  obtain ⟨hh_sym, hh_param⟩ := boundarySlice_approx_parametric hf_eq hf_sym
  have hh_sym' : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |f 0 x (1 - x) - f 0 (1 - x) (1 - (1 - x))| ≤ ε₂ := by
    intro x hx
    simpa only [sub_sub_cancel] using hh_sym x hx
  have hh_bound := approx_symm_parametric_nonneg le_rfl zero_ne_one
    (by positivity) hε₂ hh_param hh_sym'
  let c : ℝ := f 0 (1 / 2) (1 - 1 / 2)
  have hh_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |f 0 t (1 - t) - (c * t ^ (0 : ℝ) + c * (1 - t) ^ (0 : ℝ) - c)| ≤
        6 * ε₁ + 13 * ε₂ := by
    intro t ht
    have h :
        |f 0 t (1 - t) -
            (c / ((2 : ℝ) ^ (1 - (0 : ℝ)) - 1) * t ^ (0 : ℝ) +
              c / ((2 : ℝ) ^ (1 - (0 : ℝ)) - 1) * (1 - t) ^ (0 : ℝ) -
              c / ((2 : ℝ) ^ (1 - (0 : ℝ)) - 1))| ≤
          (3 * (2 * ε₁ + 3 * ε₂) + 4 * ε₂) / |(2 : ℝ) ^ (1 - (0 : ℝ)) - 1| :=
      hh_bound t ht
    have hpow2 : (2 : ℝ) ^ (1 - (0 : ℝ)) - 1 = 1 := by norm_num
    rw [hpow2, abs_one, div_one, div_one] at h
    linarith
  let g : ℝ → ℝ → ℝ := fun x u ↦ f x u 0 + c
  have hfg : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      |f x y z - g x (y + z)| ≤ 7 * ε₁ + 13 * ε₂ := by
    intro x y z hx hy hz
    have h := abs_modifiedEntropy_reduced_sub_le hf_eq hh_const hx hy hz
    simp only [Real.rpow_zero, mul_one, one_mul] at h
    rw [show f x y z - (c + c + c) - (f x (y + z) 0 - c - c) =
        f x y z - g x (y + z) by dsimp [g]; ring] at h
    linarith
  have hslice : ∀ s : ℝ, 0 < s → ∃ μ : ℝ, ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      x + y + z = s → |f x y z - μ| ≤ 14 * ε₁ + (55 / 2 : ℝ) * ε₂ := by
    intro s hs
    have h := exists_slice_const_approx hs hε₂ (ftilde := f) (g := g)
      (fun x y z hx hy hz _ ↦ hfg hx hy hz)
      (fun x y z hx hy hz _ ↦ hf_sym.swap_first_second hx.le hy.le hz.le)
      (fun u hu ↦ by
        rw [show g u (s - u) - g (s - u) u = f u (s - u) 0 - f (s - u) u 0 by dsimp [g]; ring]
        exact hf_sym.swap_first_second hu.1.le (sub_pos.mpr hu.2).le le_rfl)
    obtain ⟨μ, hμ⟩ := h
    exact ⟨μ, fun x y z hx hy hz hxyz ↦ (hμ hx hy hz hxyz).trans (by linarith)⟩
  let φ₂ : ℝ → ℝ := fun s ↦ if hs : 0 < s then (hslice s hs).choose else 0
  refine ⟨φ₂, fun x y z hx hy hz ↦ ?_⟩
  have hs : 0 < x + y + z := by linarith
  have hφ : φ₂ (x + y + z) = (hslice (x + y + z) hs).choose := dite_eq_left hs
  have hbound := (hslice (x + y + z) hs).choose_spec hx hy hz rfl
  rw [← hφ] at hbound
  linarith

private lemma inv_abs_rpow_le_posParamStabilityFactor {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    111 * |(2 : ℝ) ^ (1 - α) - 1|⁻¹ ≤ posParamStabilityFactor α := by
  have hden_ne : (2 : ℝ) ^ (1 - α) - 1 ≠ 0 := by
    intro heq
    have hpow : (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; linarith
    exact hα1 (by linarith [(Real.rpow_right_inj zero_lt_two one_lt_two.ne').mp hpow])
  have hM_pos : 0 < |(2 : ℝ) ^ (1 - α) - 1|⁻¹ := inv_pos.mpr (abs_pos.mpr hden_ne)
  rw [posParamStabilityFactor_def]
  have h2α_gt : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
  have h3α1_gt : 3 < (3 : ℝ) ^ (α + 1) := by
    have h1 : (3 : ℝ) ^ (1 : ℝ) < (3 : ℝ) ^ (α + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rwa [Real.rpow_one] at h1
  have h2neg_lt : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have habs_le : |(2 : ℝ) ^ (-α) - 1| ≤ 1 := by
    have h2neg_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos zero_lt_two (-α)
    rw [abs_of_neg (by linarith)]; linarith
  have habs_pos : 0 < |(2 : ℝ) ^ (-α) - 1| := abs_pos.mpr (by linarith)
  have hdiv_ge : 96 ≤ 32 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1| := by
    rw [le_div_iff₀ habs_pos]; nlinarith
  have hsum_ge : (111 : ℝ) ≤ 3 + 12 * (2 : ℝ) ^ α +
      32 * (3 : ℝ) ^ (α + 1) / |(2 : ℝ) ^ (-α) - 1| := by linarith
  linarith [mul_le_mul_of_nonneg_left hsum_ge hM_pos.le]

private lemma exists_cube_slice_approx {n : ℕ} {η₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    {ftilde : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hfg_le : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → y + z ≤ 2 * (n : ℝ) →
      |ftilde x y z - g x (y + z)| ≤ η₁)
    (hswap12 : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → |ftilde x y z - ftilde y x z| ≤ ε₂)
    (hswap13 : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → |ftilde x y z - ftilde z y x| ≤ ε₂) :
    ∃ ψ : ℝ → ℝ, ∀ x ∈ Set.Ioc (0 : ℝ) n, ∀ y ∈ Set.Ioc (0 : ℝ) n, ∀ z ∈ Set.Ioc (0 : ℝ) n,
      |ftilde x y z - ψ (x + y + z)| ≤ 2 * η₁ + (3 / 2 : ℝ) * ε₂ := by
  classical
  have hmin_perm : ∀ {x y z : ℝ}, x ∈ Set.Ioc (0 : ℝ) n → y ∈ Set.Ioc (0 : ℝ) n →
      z ∈ Set.Ioc (0 : ℝ) n →
      ∃ u ∈ Set.Ioc (0 : ℝ) n, ∃ v ∈ Set.Ioc (0 : ℝ) n, ∃ w ∈ Set.Ioc (0 : ℝ) n,
        u + v + w = x + y + z ∧ 3 * u ≤ x + y + z ∧ |ftilde x y z - ftilde u v w| ≤ ε₂ := by
    intro x y z hx hy hz
    rcases le_total x y with hxy | hyx
    · rcases le_total x z with hxz | hzx
      · exact ⟨x, hx, y, hy, z, hz, rfl, by linarith, by rw [sub_self, abs_zero]; exact hε₂⟩
      · exact ⟨z, hz, y, hy, x, hx, by ring, by linarith, hswap13 hx.1 hy.1 hz.1⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨y, hy, x, hx, z, hz, by ring, by linarith, hswap12 hx.1 hy.1 hz.1⟩
      · exact ⟨z, hz, y, hy, x, hx, by ring, by linarith, hswap13 hx.1 hy.1 hz.1⟩
  have hdiam_cube : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ},
      x₁ ∈ Set.Ioc (0 : ℝ) n → y₁ ∈ Set.Ioc (0 : ℝ) n → z₁ ∈ Set.Ioc (0 : ℝ) n →
      x₂ ∈ Set.Ioc (0 : ℝ) n → y₂ ∈ Set.Ioc (0 : ℝ) n → z₂ ∈ Set.Ioc (0 : ℝ) n →
      x₁ + y₁ + z₁ = x₂ + y₂ + z₂ →
      |ftilde x₁ y₁ z₁ - ftilde x₂ y₂ z₂| ≤ 4 * η₁ + 3 * ε₂ := by
    intro x₁ y₁ z₁ x₂ y₂ z₂ hx₁ hy₁ hz₁ hx₂ hy₂ hz₂ hsum_eq
    obtain ⟨u₁, hu₁, v₁, hv₁, w₁, hw₁, hsum₁, h3u₁, hp₁⟩ := hmin_perm hx₁ hy₁ hz₁
    obtain ⟨u₂, hu₂, v₂, hv₂, w₂, hw₂, hsum₂, h3u₂, hp₂⟩ := hmin_perm hx₂ hy₂ hz₂
    rw [← hsum_eq] at hsum₂ h3u₂
    have hs_pos : 0 < x₁ + y₁ + z₁ := by linarith [hx₁.1, hy₁.1, hz₁.1]
    set s : ℝ := x₁ + y₁ + z₁
    let z₀ : ℝ := s - u₁ - u₂
    have hz₀_pos : 0 < z₀ := by dsimp [z₀]; linarith
    have hb1 := hfg_le hu₁.1 hv₁.1 hw₁.1 (by linarith [hv₁.2, hw₁.2])
    have hb2 := hfg_le hu₁.1 hu₂.1 hz₀_pos (by dsimp [z₀]; linarith [hv₁.2, hw₁.2])
    have hb3 := hswap12 hu₁.1 hu₂.1 hz₀_pos
    have hb4 := hfg_le hu₂.1 hu₁.1 hz₀_pos (by dsimp [z₀]; linarith [hv₂.2, hw₂.2])
    have hb5 := hfg_le hu₂.1 hv₂.1 hw₂.1 (by linarith [hv₂.2, hw₂.2])
    rw [show u₂ + z₀ = v₁ + w₁ by dsimp [z₀]; linarith] at hb2
    rw [show u₁ + z₀ = v₂ + w₂ by dsimp [z₀]; linarith] at hb4
    have hb2' : |g u₁ (v₁ + w₁) - ftilde u₁ u₂ z₀| ≤ η₁ := by rw [abs_sub_comm]; exact hb2
    have hb5' : |g u₂ (v₂ + w₂) - ftilde u₂ v₂ w₂| ≤ η₁ := by rw [abs_sub_comm]; exact hb5
    have hp₂' : |ftilde u₂ v₂ w₂ - ftilde x₂ y₂ z₂| ≤ ε₂ := by rw [abs_sub_comm]; exact hp₂
    set D₁ := ftilde x₁ y₁ z₁ - ftilde u₁ v₁ w₁
    set D₂ := ftilde u₁ v₁ w₁ - g u₁ (v₁ + w₁)
    set D₃ := g u₁ (v₁ + w₁) - ftilde u₁ u₂ z₀
    set D₄ := ftilde u₁ u₂ z₀ - ftilde u₂ u₁ z₀
    set D₅ := ftilde u₂ u₁ z₀ - g u₂ (v₂ + w₂)
    set D₆ := g u₂ (v₂ + w₂) - ftilde u₂ v₂ w₂
    set D₇ := ftilde u₂ v₂ w₂ - ftilde x₂ y₂ z₂
    rw [show ftilde x₁ y₁ z₁ - ftilde x₂ y₂ z₂ = D₁ + D₂ + D₃ + D₄ + D₅ + D₆ + D₇ by
      dsimp [D₁, D₂, D₃, D₄, D₅, D₆, D₇]; ring]
    linarith [abs_add_le (D₁ + D₂ + D₃ + D₄ + D₅ + D₆) D₇,
      abs_add_le (D₁ + D₂ + D₃ + D₄ + D₅) D₆,
      abs_add_le (D₁ + D₂ + D₃ + D₄) D₅,
      abs_add_le (D₁ + D₂ + D₃) D₄,
      abs_add_le (D₁ + D₂) D₃,
      abs_add_le D₁ D₂]
  let V : ℝ → Set ℝ := fun s ↦
    {r : ℝ | ∃ x ∈ Set.Ioc (0 : ℝ) n, ∃ y ∈ Set.Ioc (0 : ℝ) n,
      ∃ z ∈ Set.Ioc (0 : ℝ) n, x + y + z = s ∧ r = ftilde x y z}
  let ψ : ℝ → ℝ := fun s ↦ if (V s).Nonempty then (sSup (V s) + sInf (V s)) / 2 else 0
  refine ⟨ψ, fun x hx y hy z hz ↦ ?_⟩
  let s : ℝ := x + y + z
  have hr_mem : ftilde x y z ∈ V s := ⟨x, hx, y, hy, z, hz, rfl, rfl⟩
  have hV_ne : (V s).Nonempty := ⟨ftilde x y z, hr_mem⟩
  have hV_up : BddAbove (V s) := by
    refine ⟨ftilde x y z + (4 * η₁ + 3 * ε₂), ?_⟩
    rintro _ ⟨x', hx', y', hy', z', hz', hsum', rfl⟩
    linarith [(abs_le.mp (hdiam_cube hx' hy' hz' hx hy hz hsum')).2]
  have hV_lo : BddBelow (V s) := by
    refine ⟨ftilde x y z - (4 * η₁ + 3 * ε₂), ?_⟩
    rintro _ ⟨x', hx', y', hy', z', hz', hsum', rfl⟩
    linarith [(abs_le.mp (hdiam_cube hx' hy' hz' hx hy hz hsum')).1]
  have hsup_sub_inf : sSup (V s) - sInf (V s) ≤ 4 * η₁ + 3 * ε₂ := by
    rw [sub_le_iff_le_add]
    refine csSup_le hV_ne ?_
    rintro _ ⟨x₁, hx₁, y₁, hy₁, z₁, hz₁, hsum₁, rfl⟩
    have h_inf : ftilde x₁ y₁ z₁ - (4 * η₁ + 3 * ε₂) ≤ sInf (V s) := by
      refine le_csInf hV_ne ?_
      rintro _ ⟨x₂, hx₂, y₂, hy₂, z₂, hz₂, hsum₂, rfl⟩
      linarith [(abs_le.mp (hdiam_cube hx₁ hy₁ hz₁ hx₂ hy₂ hz₂ (hsum₁.trans hsum₂.symm))).2]
    linarith
  have h_le_sup : ftilde x y z ≤ sSup (V s) := le_csSup hV_up hr_mem
  have h_inf_le : sInf (V s) ≤ ftilde x y z := csInf_le hV_lo hr_mem
  have hψs : ψ s = (sSup (V s) + sInf (V s)) / 2 := ite_eq_left hV_ne
  rw [show ψ (x + y + z) = ψ s from rfl, hψs, abs_le]
  constructor <;> linarith

/-- Positive-degree ($0 < \alpha \neq 1$) branch of Theorem 3.1 (`main.tex:442-454`,
`main.tex:471-484`, `arXiv:1307.0664v1`, Eqs. (3.1)–(3.2)) on bounded cubes $(0, n]^3$
($n \ge 1$): if $f : \mathbb{R}^3 \to \mathbb{R}$ satisfies `IsApproxModifiedEntropyOneDim α ε₁ f`
on $\mathbb{R}_{++}^3$ and `IsApproxSymmetricTernaryOnNonneg ε₂ f` on $\mathbb{R}_+^3$, then
there exist a uniform constant $a \in \mathbb{R}$ and, for every positive integer $n \ge 1$, a
function $\psi_n : \mathbb{R} \to \mathbb{R}$ such that
$$|f(x, y, z) - (a x^\alpha + a y^\alpha + a z^\alpha + \psi_n(x + y + z))|
  \le c_n(\alpha) \varepsilon_1 + d_n(\alpha) \varepsilon_2$$
for all $x, y, z \in (0, n]$. -/
theorem exists_modifiedEntropy_approx_of_pos {α ε₁ ε₂ : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {f : ℝ → ℝ → ℝ → ℝ}
    (hf_eq : IsApproxModifiedEntropyOneDim α ε₁ f)
    (hf_sym : IsApproxSymmetricTernaryOnNonneg ε₂ f) :
    ∃ a : ℝ, ∀ (n : ℕ), 0 < n → ∃ ψ : ℝ → ℝ,
      ∀ x ∈ Set.Ioc (0 : ℝ) n, ∀ y ∈ Set.Ioc (0 : ℝ) n, ∀ z ∈ Set.Ioc (0 : ℝ) n,
        |f x y z - (a * x ^ α + a * y ^ α + a * z ^ α + ψ (x + y + z))| ≤
          modifiedEntropyCoeffC n α * ε₁ + modifiedEntropyCoeffD n α * ε₂ := by
  obtain ⟨hh_sym, hh_param⟩ := boundarySlice_approx_parametric hf_eq hf_sym
  have hh_sym' : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |f 0 x (1 - x) - f 0 (1 - x) (1 - (1 - x))| ≤ ε₂ :=
    fun x hx ↦ by simpa only [sub_sub_cancel] using hh_sym x hx
  let M : ℝ := |(2 : ℝ) ^ (1 - α) - 1|⁻¹
  have hden_ne : (2 : ℝ) ^ (1 - α) - 1 ≠ 0 := by
    intro heq
    have hpow : (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; linarith
    exact hα1 (by linarith [(Real.rpow_right_inj zero_lt_two one_lt_two.ne').mp hpow])
  have hM_pos : 0 < M := inv_pos.mpr (abs_pos.mpr hden_ne)
  have hM_le_K : 111 * M ≤ posParamStabilityFactor α :=
    inv_abs_rpow_le_posParamStabilityFactor hα hα1
  let a : ℝ := f 0 (1 / 2) (1 - 1 / 2) / ((2 : ℝ) ^ (1 - α) - 1)
  have hh_bound := approx_symm_parametric_nonneg hα.le hα1 (by positivity) hε₂ hh_param hh_sym'
  have hh_est : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |f 0 t (1 - t) - (a * t ^ α + a * (1 - t) ^ α - a)| ≤
        (6 * ε₁ + 13 * ε₂) * M := by
    intro t ht
    have h := hh_bound t ht
    dsimp [a, M] at h ⊢
    rwa [show (3 * (2 * ε₁ + 3 * ε₂) + 4 * ε₂) / |(2 : ℝ) ^ (1 - α) - 1| =
      (6 * ε₁ + 13 * ε₂) * |(2 : ℝ) ^ (1 - α) - 1|⁻¹ by ring] at h
  let ftilde : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ f x y z - (a * x ^ α + a * y ^ α + a * z ^ α)
  let g : ℝ → ℝ → ℝ := fun x u ↦ f x u 0 - a * x ^ α - a * u ^ α
  have hfg_pos : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      |ftilde x y z - g x (y + z)| ≤ ε₁ + (y + z) ^ α * ((6 * ε₁ + 13 * ε₂) * M) :=
    fun _ _ _ hx hy hz ↦ abs_modifiedEntropy_reduced_sub_le hf_eq hh_est hx hy hz
  have hswap12 : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      |ftilde x y z - ftilde y x z| ≤ ε₂ := by
    intro x y z hx hy hz
    rw [show ftilde x y z - ftilde y x z = f x y z - f y x z by dsimp [ftilde]; ring]
    exact hf_sym.swap_first_second hx.le hy.le hz.le
  have hswap13 : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      |ftilde x y z - ftilde z y x| ≤ ε₂ := by
    intro x y z hx hy hz
    rw [show ftilde x y z - ftilde z y x = f x y z - f z y x by dsimp [ftilde]; ring]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have h := hf_sym hx.le hy.le hz.le σ
    have h0 : σ 0 = 2 := by decide
    have h1 : σ 1 = 1 := by decide
    have h2 : σ 2 = 0 := by decide
    simpa [h0, h1, h2] using h
  refine ⟨a, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let η₁ : ℝ := ε₁ + (2 * (n : ℝ)) ^ α * ((6 * ε₁ + 13 * ε₂) * M)
  have hfg_le : ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → y + z ≤ 2 * (n : ℝ) →
      |ftilde x y z - g x (y + z)| ≤ η₁ := by
    intro x y z hx hy hz hyz_le
    have hpow_le : (y + z) ^ α ≤ (2 * (n : ℝ)) ^ α :=
      Real.rpow_le_rpow (add_pos hy hz).le hyz_le hα.le
    have hmul := mul_le_mul_of_nonneg_right hpow_le (by positivity : 0 ≤ (6 * ε₁ + 13 * ε₂) * M)
    exact (hfg_pos hx hy hz).trans (by dsimp [η₁]; linarith)
  obtain ⟨ψ, hψ⟩ := exists_cube_slice_approx hε₂ hfg_le hswap12 hswap13
  have hcoef_bound :
      2 * η₁ + (3 / 2 : ℝ) * ε₂ ≤
        modifiedEntropyCoeffC n α * ε₁ + modifiedEntropyCoeffD n α * ε₂ := by
    have h2n_pow : (2 * (n : ℝ)) ^ α = (2 : ℝ) ^ α * (n : ℝ) ^ α :=
      Real.mul_rpow zero_le_two hn_pos.le
    have h2α2 : (2 : ℝ) ^ (α + 2) = (2 : ℝ) ^ α * 4 := by
      rw [Real.rpow_add zero_lt_two α 2]; norm_num
    have hpn_pos : 0 < (2 : ℝ) ^ α * (n : ℝ) ^ α :=
      mul_pos (Real.rpow_pos_of_pos zero_lt_two α) (Real.rpow_pos_of_pos hn_pos α)
    have hc_le : 2 + 12 * ((2 : ℝ) ^ α * (n : ℝ) ^ α) * M ≤ modifiedEntropyCoeffC n α := by
      rw [modifiedEntropyCoeffC_def]
      linarith [mul_le_mul_of_nonneg_left (show 12 * M ≤ 7 * posParamStabilityFactor α by linarith)
        hpn_pos.le]
    have hd_le : (3 / 2 : ℝ) + 26 * ((2 : ℝ) ^ α * (n : ℝ) ^ α) * M ≤
        modifiedEntropyCoeffD n α := by
      rw [modifiedEntropyCoeffD_def, h2α2]
      linarith [mul_le_mul_of_nonneg_left (show 26 * M ≤ 28 * posParamStabilityFactor α by linarith)
        hpn_pos.le]
    have hmul1 := mul_le_mul_of_nonneg_right hc_le hε₁
    have hmul2 := mul_le_mul_of_nonneg_right hd_le hε₂
    have hexpand :
        2 * η₁ + (3 / 2 : ℝ) * ε₂ =
          (2 + 12 * ((2 : ℝ) ^ α * (n : ℝ) ^ α) * M) * ε₁ +
            ((3 / 2 : ℝ) + 26 * ((2 : ℝ) ^ α * (n : ℝ) ^ α) * M) * ε₂ := by
      dsimp [η₁]; rw [h2n_pow]; ring
    linarith
  refine ⟨ψ, fun x hx y hy z hz ↦ ?_⟩
  rw [show f x y z - (a * x ^ α + a * y ^ α + a * z ^ α + ψ (x + y + z)) =
      ftilde x y z - ψ (x + y + z) by dsimp [ftilde]; ring]
  exact (hψ x hx y hy z hz).trans hcoef_bound

/-- Main stability theorem for the one-dimensional modified entropy equation (Theorem 3.1,
`main.tex:442-485`, `arXiv:1307.0664v1`, Eqs. (3.1)–(3.2)) across all
$\alpha \in \mathbb{R} \setminus \{1\}$:
- if $\alpha < 0$, $f$ is globally approximated on $\mathbb{R}_{++}^3$ within
  $2\varepsilon_1 + 3\varepsilon_2$ by $(x, y, z) \mapsto a x^\alpha + a y^\alpha + a z^\alpha +
  \varphi_1(x + y + z)$;
- if $\alpha = 0$, $f$ is globally approximated on $\mathbb{R}_{++}^3$ within
  $191\varepsilon_1 + 1263\varepsilon_2$ by $(x, y, z) \mapsto \varphi_2(x + y + z)$;
- if $0 < \alpha \neq 1$, there exists a uniform constant $a \in \mathbb{R}$ such that on every
  bounded cube $(0, n]^3$ ($n \ge 1$), $f$ is approximated within
  $c_n(\alpha)\varepsilon_1 + d_n(\alpha)\varepsilon_2$ by
  $(x, y, z) \mapsto a x^\alpha + a y^\alpha + a z^\alpha + \psi_n(x + y + z)$. -/
theorem stability_modifiedEntropyOneDim {α ε₁ ε₂ : ℝ} (hα1 : α ≠ 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {f : ℝ → ℝ → ℝ → ℝ}
    (hf_eq : IsApproxModifiedEntropyOneDim α ε₁ f)
    (hf_sym : IsApproxSymmetricTernaryOnNonneg ε₂ f) :
    (α < 0 → ∃ (a : ℝ) (φ₁ : ℝ → ℝ), ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      |f x y z - (a * x ^ α + a * y ^ α + a * z ^ α + φ₁ (x + y + z))| ≤
        2 * ε₁ + 3 * ε₂) ∧
    (α = 0 → ∃ φ₂ : ℝ → ℝ, ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      |f x y z - φ₂ (x + y + z)| ≤ 191 * ε₁ + 1263 * ε₂) ∧
    (0 < α → ∃ a : ℝ, ∀ (n : ℕ), 0 < n → ∃ ψ : ℝ → ℝ,
      ∀ x ∈ Set.Ioc (0 : ℝ) n, ∀ y ∈ Set.Ioc (0 : ℝ) n, ∀ z ∈ Set.Ioc (0 : ℝ) n,
        |f x y z - (a * x ^ α + a * y ^ α + a * z ^ α + ψ (x + y + z))| ≤
          modifiedEntropyCoeffC n α * ε₁ + modifiedEntropyCoeffD n α * ε₂) := by
  refine ⟨fun hα ↦ exists_modifiedEntropy_approx_of_neg hα hε₂ hf_eq hf_sym, ?_,
    fun hα ↦ exists_modifiedEntropy_approx_of_pos hα hα1 hε₁ hε₂ hf_eq hf_sym⟩
  rintro rfl
  exact exists_modifiedEntropy_approx_of_zero hε₁ hε₂ hf_eq hf_sym

end MainStabilityProof

end Papers.arxiv_1307_0664

end
