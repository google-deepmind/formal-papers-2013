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

public import Papers.arxiv_1307_0664.Basic

/-!
# Stability and Exact Solutions of the Pexiderized Associativity Equation

This module formalizes Section 2 (Theorem 2.1 and Corollary 2.2) of Eszter Gselmann, *On the
stability of the modified entropy equation* (`arXiv:1307.0664v1`, lines 171–371), concerning the
approximate and exact functional equation $A(u + v, w) = B(u, v + w)$ on positive-length real
intervals $U, V, W \subseteq \mathbb{R}$.

## Main declarations

- `Papers.arxiv_1307_0664.not_associativity_stability_Icc_zero_five`: explicit counterexample on
  $U = W = [0, 5]$, $V = [0, 1]$, $\varepsilon = 1$, $A(p, q) = q$, $B(t, s) = s$ showing that
  without an interval-length compatibility hypothesis, neither the $2\varepsilon$-bound for $A$ nor
  the $\varepsilon$-bound for $B$ holds in general.
- `Papers.arxiv_1307_0664.exists_counterexample_associativity_stability`: existential formulation
  of the counterexample on positive-length real intervals.
- `Papers.arxiv_1307_0664.exists_add_approx_of_sub_subset`: sharp repaired stability theorem
  under the interval-length condition $U - U \subseteq V - V$ (proved via an elementary
  one-dimensional Helly-median argument and `sSup`/`sInf` midpoint selection).
- `Papers.arxiv_1307_0664.exists_add_approx_of_eq_left`: specialization to $U = V$.
- `Papers.arxiv_1307_0664.exists_add_approx_on_Ioi`: specialization to $(0, +\infty)$ for
  $|H(x, y + z) - H(y, x + z)| \le \delta$.
- `Papers.arxiv_1307_0664.exists_add_approx_on_Ioc`: specialization to $(0, b]$ ($b > 0$) for
  $|H(x, y + z) - H(y, x + z)| \le \delta$, yielding approximation on both $(0, b] \times
  ((0, b] + (0, b])$ and $(0, b] \times (0, b]$.
- `Papers.arxiv_1307_0664.exists_add_eq_of_associativity`: unconditional exact solution theorem
  ($\varepsilon = 0$) on arbitrary positive-length real intervals $U, V, W$ without any length
  condition.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1307.0664v1`):
- Section 2, Theorem 2.1 (lines 171–350):
  `not_associativity_stability_Icc_zero_five`, `exists_counterexample_associativity_stability`,
  `exists_add_approx_of_sub_subset`, `exists_add_approx_of_eq_left`.
- Section 3 applications of Theorem 2.1 (lines 595–605, 674–678, 777–790):
  `exists_add_approx_on_Ioi`, `exists_add_approx_on_Ioc`.
- Section 2, Corollary 2.2 (lines 353–371, citing Maksa `[Mak00]`):
  `exists_add_eq_of_associativity`.

## Formalization notes

In `arXiv:1307.0664v1` (Section 2, Theorem 2.1, lines 171–350), Theorem 2.1 is stated for
arbitrary positive-length real intervals $U, V, W$ without a length comparison between $U$ and $V$;
the proof claims $\varphi$ on $U + V + W^{(k)}$ has error $\le \varepsilon$ relative to $B$, but
when $U$ is wider than $V$, distinct points $t_1, t_2 \in U$ with $t_1 + s_1 = t_2 + s_2$ may not
admit a common $w \in W^{(k)}$ (`not_associativity_stability_Icc_zero_five`). Adding the condition
$U - U \subseteq V - V$ (in particular $U = V$, which covers all applications in Section 3) repairs
the theorem (`exists_add_approx_of_sub_subset`), while the exact case $\varepsilon = 0$ holds
unconditionally (`exists_add_eq_of_associativity`). See `README.md ## Formalization Notes`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_1307_0664

section Counterexample

/-- Explicit counterexample to the literal unrestricted statement of Theorem 2.1
(`main.tex:171-189`, `arXiv:1307.0664v1`) on compact positive-length real intervals $U = [0, 5]$,
$V = [0, 1]$, $W = [0, 5]$ with $\varepsilon = 1$, $A(p, q) = q$, and $B(t, s) = s$: the
associativity defect $|A(u + v, w) - B(u, v + w)| \le 1$ holds for all $u \in U$, $v \in V$,
$w \in W$, yet no single function $\varphi : \mathbb{R} \to \mathbb{R}$ satisfies either
$|A(p, q) - \varphi(p + q)| \le 2$ on $(U + V) \times W$ or $|B(t, s) - \varphi(t + s)| \le 1$ on
$U \times (V + W)$. -/
theorem not_associativity_stability_Icc_zero_five :
    IsRealInterval (Set.Icc (0 : ℝ) 5) ∧
    IsRealInterval (Set.Icc (0 : ℝ) 1) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 5, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 5,
      |w - (v + w)| ≤ (1 : ℝ)) ∧
    (¬ ∃ φ : ℝ → ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 5 + Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 5,
      |q - φ (p + q)| ≤ 2 * (1 : ℝ)) ∧
    (¬ ∃ φ : ℝ → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 5, ∀ s ∈ Set.Icc (0 : ℝ) 1 + Set.Icc (0 : ℝ) 5,
      |s - φ (t + s)| ≤ (1 : ℝ)) := by
  refine ⟨isRealInterval_Icc (by norm_num), isRealInterval_Icc (by norm_num), ?_, ?_, ?_⟩
  · intro u _ v hv w _
    rw [show w - (v + w) = -v by ring, abs_neg]
    exact abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
  · rintro ⟨φ, hφ⟩
    have h0U : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := ⟨le_rfl, by norm_num⟩
    have h5U : (5 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := ⟨by norm_num, le_rfl⟩
    have h0V : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 5 + Set.Icc (0 : ℝ) 1 :=
      ⟨0, h0U, 0, h0V, zero_add 0⟩
    have h5_mem : (5 : ℝ) ∈ Set.Icc (0 : ℝ) 5 + Set.Icc (0 : ℝ) 1 :=
      ⟨5, h5U, 0, h0V, add_zero 5⟩
    have h05 : |5 - φ (0 + 5)| ≤ 2 * (1 : ℝ) := hφ 0 h0_mem 5 h5U
    have h50 : |0 - φ (5 + 0)| ≤ 2 * (1 : ℝ) := hφ 5 h5_mem 0 h0U
    rw [zero_add] at h05
    rw [add_zero, zero_sub, abs_neg] at h50
    have h05' := abs_le.mp h05
    have h50' := abs_le.mp h50
    linarith [h05'.1, h50'.2]
  · rintro ⟨φ, hφ⟩
    have h0U : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := ⟨le_rfl, by norm_num⟩
    have h5U : (5 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := ⟨by norm_num, le_rfl⟩
    have h0V : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h5_mem : (5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 + Set.Icc (0 : ℝ) 5 :=
      ⟨0, h0V, 5, h5U, zero_add 5⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 + Set.Icc (0 : ℝ) 5 :=
      ⟨0, h0V, 0, h0U, zero_add 0⟩
    have h05 : |5 - φ (0 + 5)| ≤ (1 : ℝ) := hφ 0 h0U 5 h5_mem
    have h50 : |0 - φ (5 + 0)| ≤ (1 : ℝ) := hφ 5 h5U 0 h0_mem
    rw [zero_add] at h05
    rw [add_zero, zero_sub, abs_neg] at h50
    have h05' := abs_le.mp h05
    have h50' := abs_le.mp h50
    linarith [h05'.1, h50'.2]

/-- Existential counterexample showing that approximate associativity on positive-length real
intervals $U, V, W$ with $\varepsilon > 0$ does not guarantee an approximating additive function
$\varphi$ without an interval-length compatibility hypothesis between $U$ and $V$. -/
theorem exists_counterexample_associativity_stability :
    ∃ (U V W : Set ℝ) (ε : ℝ) (A B : ℝ → ℝ → ℝ),
      IsRealInterval U ∧ IsRealInterval V ∧ IsRealInterval W ∧ 0 < ε ∧
      (∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W, |A (u + v) w - B u (v + w)| ≤ ε) ∧
      (¬ ∃ φ : ℝ → ℝ, ∀ p ∈ U + V, ∀ q ∈ W, |A p q - φ (p + q)| ≤ 2 * ε) ∧
      (¬ ∃ φ : ℝ → ℝ, ∀ t ∈ U, ∀ s ∈ V + W, |B t s - φ (t + s)| ≤ ε) := by
  obtain ⟨hU, hV, hAB, hnoA, hnoB⟩ := not_associativity_stability_Icc_zero_five
  exact ⟨Set.Icc 0 5, Set.Icc 0 1, Set.Icc 0 5, 1, (fun _ q ↦ q), (fun _ s ↦ s),
    hU, hV, hU, zero_lt_one, hAB, hnoA, hnoB⟩

end Counterexample

section Stability

private lemma median_bounds (a b c : ℝ) :
    let m := max (min a b) (min (max a b) c)
    (min a b ≤ m ∧ m ≤ max a b) ∧
    (min a c ≤ m ∧ m ≤ max a c) ∧
    (min b c ≤ m ∧ m ≤ max b c) := by
  simp only [min_def, max_def]
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private lemma ordConnected_mem_of_min_le_le_max {S : Set ℝ} (hS : S.OrdConnected)
    {a b x : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hmin : min a b ≤ x) (hmax : x ≤ max a b) :
    x ∈ S := by
  rcases le_total a b with hab | hba
  · exact hS.out ha hb ⟨by simpa [hab] using hmin, by simpa [hab] using hmax⟩
  · exact hS.out hb ha ⟨by simpa [hba] using hmin, by simpa [hba] using hmax⟩

private lemma min_sub_le_sub_of_min_le {a b m t : ℝ} (h : min (t + a) (t + b) ≤ m) :
    min a b ≤ m - t := by
  rcases min_le_iff.mp h with h1 | h2
  · exact le_trans (min_le_left a b) (by linarith)
  · exact le_trans (min_le_right a b) (by linarith)

private lemma sub_le_max_of_le_max {a b m t : ℝ} (h : m ≤ max (t + a) (t + b)) :
    m - t ≤ max a b := by
  rcases le_max_iff.mp h with h1 | h2
  · exact le_trans (by linarith) (le_max_left a b)
  · exact le_trans (by linarith) (le_max_right a b)

private lemma min_le_sub_of_le_max_sub {a b m ξ : ℝ} (h : m ≤ max (ξ - a) (ξ - b)) :
    min a b ≤ ξ - m := by
  rcases le_max_iff.mp h with h1 | h2
  · exact le_trans (min_le_left a b) (by linarith)
  · exact le_trans (min_le_right a b) (by linarith)

private lemma sub_le_max_of_min_sub_le {a b m ξ : ℝ} (h : min (ξ - a) (ξ - b) ≤ m) :
    ξ - m ≤ max a b := by
  rcases min_le_iff.mp h with h1 | h2
  · exact le_trans (by linarith) (le_max_left a b)
  · exact le_trans (by linarith) (le_max_right a b)

private lemma abs_sub_le_two_mul_of_mem_sub {U V W : Set ℝ}
    (hV : IsRealInterval V) (hW : IsRealInterval W) {ε : ℝ} {A B : ℝ → ℝ → ℝ}
    (hAB : ∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W, |A (u + v) w - B u (v + w)| ≤ ε)
    {ξ t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U)
    (hs₁ : ξ - t₁ ∈ V + W) (hs₂ : ξ - t₂ ∈ V + W) (hdiff : t₂ - t₁ ∈ V - V) :
    |B t₁ (ξ - t₁) - B t₂ (ξ - t₂)| ≤ 2 * ε := by
  rw [Set.mem_add] at hs₁ hs₂
  rcases hs₁ with ⟨v₁, hv₁, w₁, hw₁, hvw₁⟩
  rcases hs₂ with ⟨v₂, hv₂, w₂, hw₂, hvw₂⟩
  rw [Set.mem_sub] at hdiff
  rcases hdiff with ⟨v'₁, hv'₁, v'₂, hv'₂, hv'⟩
  let x₁₂ := t₁ + v'₁
  let x₁₃ := t₁ + v₁
  let x₂₃ := t₂ + v₂
  let m := max (min x₁₂ x₁₃) (min (max x₁₂ x₁₃) x₂₃)
  have hm := median_bounds x₁₂ x₁₃ x₂₃
  have hx₁₂' : x₁₂ = t₂ + v'₂ := by dsimp [x₁₂]; linarith
  have hx₁₃' : x₁₃ = ξ - w₁ := by dsimp [x₁₃]; linarith
  have hx₂₃' : x₂₃ = ξ - w₂ := by dsimp [x₂₃]; linarith
  have hmv₁ : m - t₁ ∈ V := by
    refine ordConnected_mem_of_min_le_le_max hV.ordConnected hv'₁ hv₁ ?_ ?_
    · exact min_sub_le_sub_of_min_le hm.1.1
    · exact sub_le_max_of_le_max hm.1.2
  have hmv₂ : m - t₂ ∈ V := by
    refine ordConnected_mem_of_min_le_le_max hV.ordConnected hv'₂ hv₂ ?_ ?_
    · apply min_sub_le_sub_of_min_le
      simpa only [← hx₁₂'] using hm.2.1.1
    · apply sub_le_max_of_le_max
      simpa only [← hx₁₂'] using hm.2.1.2
  have hmw : ξ - m ∈ W := by
    refine ordConnected_mem_of_min_le_le_max hW.ordConnected hw₁ hw₂ ?_ ?_
    · apply min_le_sub_of_le_max_sub
      simpa only [← hx₁₃', ← hx₂₃'] using hm.2.2.2
    · apply sub_le_max_of_min_sub_le
      simpa only [← hx₁₃', ← hx₂₃'] using hm.2.2.1
  have h1 := hAB t₁ ht₁ (m - t₁) hmv₁ (ξ - m) hmw
  have h2 := hAB t₂ ht₂ (m - t₂) hmv₂ (ξ - m) hmw
  have h1' : |A m (ξ - m) - B t₁ (ξ - t₁)| ≤ ε := by
    simpa [show t₁ + (m - t₁) = m by ring, show m - t₁ + (ξ - m) = ξ - t₁ by ring] using h1
  have h2' : |A m (ξ - m) - B t₂ (ξ - t₂)| ≤ ε := by
    simpa [show t₂ + (m - t₂) = m by ring, show m - t₂ + (ξ - m) = ξ - t₂ by ring] using h2
  have htri : |B t₁ (ξ - t₁) - B t₂ (ξ - t₂)| ≤
      |B t₁ (ξ - t₁) - A m (ξ - m)| + |A m (ξ - m) - B t₂ (ξ - t₂)| :=
    abs_sub_le (B t₁ (ξ - t₁)) (A m (ξ - m)) (B t₂ (ξ - t₂))
  rw [abs_sub_comm (B t₁ (ξ - t₁)) (A m (ξ - m))] at htri
  linarith

/-- Repaired stability theorem for the pexiderized associativity equation (Theorem 2.1,
`main.tex:171-189`, Eqs. (2.1)–(2.3), `arXiv:1307.0664v1`) on positive-length real intervals
$U, V, W \subseteq \mathbb{R}$ satisfying the interval-length condition $U - U \subseteq V - V$:
any pair $(A, B)$ with $|A(u + v, w) - B(u, v + w)| \le \varepsilon$ on $U \times V \times W$ is
approximated by a single function $\varphi : \mathbb{R} \to \mathbb{R}$ within $2\varepsilon$ for
$A$ on $(U + V) \times W$ and within $\varepsilon$ for $B$ on $U \times (V + W)$. -/
theorem exists_add_approx_of_sub_subset {U V W : Set ℝ}
    (hU : IsRealInterval U) (hV : IsRealInterval V) (hW : IsRealInterval W)
    (hUV : U - U ⊆ V - V) {ε : ℝ} {A B : ℝ → ℝ → ℝ}
    (hAB : ∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W, |A (u + v) w - B u (v + w)| ≤ ε) :
    ∃ φ : ℝ → ℝ,
      (∀ p ∈ U + V, ∀ q ∈ W, |A p q - φ (p + q)| ≤ 2 * ε) ∧
      (∀ t ∈ U, ∀ s ∈ V + W, |B t s - φ (t + s)| ≤ ε) := by
  classical
  have hε_nonneg : 0 ≤ ε := by
    obtain ⟨u₀, hu₀⟩ := hU.nonempty
    obtain ⟨v₀, hv₀⟩ := hV.nonempty
    obtain ⟨w₀, hw₀⟩ := hW.nonempty
    exact le_trans (abs_nonneg _) (hAB u₀ hu₀ v₀ hv₀ w₀ hw₀)
  let Y : ℝ → Set ℝ := fun ξ ↦ {t ∈ U | ξ - t ∈ V + W}
  let S : ℝ → Set ℝ := fun ξ ↦ (fun t ↦ B t (ξ - t)) '' Y ξ
  let φ : ℝ → ℝ := fun ξ ↦ if (Y ξ).Nonempty then (sSup (S ξ) + sInf (S ξ)) / 2 else 0
  have hB : ∀ t ∈ U, ∀ s ∈ V + W, |B t s - φ (t + s)| ≤ ε := by
    intro t ht s hs
    let ξ := t + s
    have htY : t ∈ Y ξ := ⟨ht, by simpa [ξ] using hs⟩
    have hYne : (Y ξ).Nonempty := ⟨t, htY⟩
    have hSne : (S ξ).Nonempty := ⟨B t (ξ - t), t, htY, rfl⟩
    have hpair : ∀ t' ∈ Y ξ, |B t' (ξ - t') - B t (ξ - t)| ≤ 2 * ε := by
      intro t' ht'
      exact abs_sub_le_two_mul_of_mem_sub hV hW hAB ht'.1 ht ht'.2 htY.2
        (hUV (Set.sub_mem_sub ht ht'.1))
    have hbddAbove : BddAbove (S ξ) := by
      refine ⟨B t (ξ - t) + 2 * ε, ?_⟩
      rintro y ⟨t', ht', rfl⟩
      linarith [(abs_le.mp (hpair t' ht')).2]
    have hbddBelow : BddBelow (S ξ) := by
      refine ⟨B t (ξ - t) - 2 * ε, ?_⟩
      rintro y ⟨t', ht', rfl⟩
      linarith [(abs_le.mp (hpair t' ht')).1]
    have hsup_le : sSup (S ξ) ≤ B t (ξ - t) + 2 * ε := by
      refine csSup_le hSne ?_
      rintro y ⟨t', ht', rfl⟩
      linarith [(abs_le.mp (hpair t' ht')).2]
    have hle_sup : B t (ξ - t) ≤ sSup (S ξ) :=
      le_csSup hbddAbove ⟨t, htY, rfl⟩
    have hle_inf : B t (ξ - t) - 2 * ε ≤ sInf (S ξ) := by
      refine le_csInf hSne ?_
      rintro y ⟨t', ht', rfl⟩
      linarith [(abs_le.mp (hpair t' ht')).1]
    have hinf_le : sInf (S ξ) ≤ B t (ξ - t) :=
      csInf_le hbddBelow ⟨t, htY, rfl⟩
    have hφξ : φ ξ = (sSup (S ξ) + sInf (S ξ)) / 2 := ite_eq_left hYne
    have hBξ : B t (ξ - t) = B t s := by simp [ξ]
    rw [show t + s = ξ from rfl, hφξ]
    rw [hBξ] at hsup_le hle_sup hle_inf hinf_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨φ, ?_, hB⟩
  intro p hp q hq
  rw [Set.mem_add] at hp
  rcases hp with ⟨u, hu, v, hv, rfl⟩
  have h1 := hAB u hu v hv q hq
  have h2 := hB u hu (v + q) (Set.add_mem_add hv hq)
  have htri : |A (u + v) q - φ (u + v + q)| ≤
      |A (u + v) q - B u (v + q)| + |B u (v + q) - φ (u + (v + q))| := by
    simpa [add_assoc] using abs_sub_le (A (u + v) q) (B u (v + q)) (φ (u + v + q))
  linarith

/-- Specialization of the repaired associativity stability theorem to equal left intervals
$U = V$. -/
theorem exists_add_approx_of_eq_left {U W : Set ℝ}
    (hU : IsRealInterval U) (hW : IsRealInterval W)
    {ε : ℝ} {A B : ℝ → ℝ → ℝ}
    (hAB : ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ W, |A (u + v) w - B u (v + w)| ≤ ε) :
    ∃ φ : ℝ → ℝ,
      (∀ p ∈ U + U, ∀ q ∈ W, |A p q - φ (p + q)| ≤ 2 * ε) ∧
      (∀ t ∈ U, ∀ s ∈ U + W, |B t s - φ (t + s)| ≤ ε) :=
  exists_add_approx_of_sub_subset hU hU hW Set.Subset.rfl hAB

/-- Specialization of associativity stability to $(0, +\infty)$: if
$|H(x, y + z) - H(y, x + z)| \le \delta$ for all $x, y, z > 0$, then there exists
$\varphi : \mathbb{R} \to \mathbb{R}$ such that $|H(x, y) - \varphi(x + y)| \le \delta$ for all
$x, y > 0$. -/
theorem exists_add_approx_on_Ioi {δ : ℝ} {H : ℝ → ℝ → ℝ}
    (hH : ∀ x > 0, ∀ y > 0, ∀ z > 0, |H x (y + z) - H y (x + z)| ≤ δ) :
    ∃ φ : ℝ → ℝ, ∀ x > 0, ∀ y > 0, |H x y - φ (x + y)| ≤ δ := by
  have hAB : ∀ u ∈ Set.Ioi (0 : ℝ), ∀ v ∈ Set.Ioi (0 : ℝ), ∀ w ∈ Set.Ioi (0 : ℝ),
      |H w (u + v) - H u (v + w)| ≤ δ := by
    intro u hu v hv w hw
    rw [add_comm v w]
    exact hH w hw u hu v hv
  obtain ⟨φ, -, hB⟩ := exists_add_approx_of_eq_left (isRealInterval_Ioi 0) (isRealInterval_Ioi 0)
    (A := fun p q ↦ H q p) (B := H) hAB
  refine ⟨φ, fun x hx y hy ↦ ?_⟩
  have hy2 : y / 2 ∈ Set.Ioi (0 : ℝ) := by simp [half_pos hy]
  have hy_add : y ∈ Set.Ioi (0 : ℝ) + Set.Ioi (0 : ℝ) :=
    ⟨y / 2, hy2, y / 2, hy2, add_halves y⟩
  exact hB x hx y hy_add

/-- Specialization of associativity stability to $(0, b]$ for $b > 0$: if
$|H(x, y + z) - H(y, x + z)| \le \delta$ for all $x, y, z \in (0, b]$, then there exists
$\psi : \mathbb{R} \to \mathbb{R}$ satisfying $|H(x, s) - \psi(x + s)| \le \delta$ for all
$x \in (0, b]$ and $s \in (0, b] + (0, b]$, and hence also $|H(x, y) - \psi(x + y)| \le \delta$ for
all $x, y \in (0, b]$. -/
theorem exists_add_approx_on_Ioc {b δ : ℝ} (hb : 0 < b) {H : ℝ → ℝ → ℝ}
    (hH : ∀ x ∈ Set.Ioc (0 : ℝ) b, ∀ y ∈ Set.Ioc (0 : ℝ) b, ∀ z ∈ Set.Ioc (0 : ℝ) b,
      |H x (y + z) - H y (x + z)| ≤ δ) :
    ∃ ψ : ℝ → ℝ,
      (∀ x ∈ Set.Ioc (0 : ℝ) b, ∀ s ∈ Set.Ioc (0 : ℝ) b + Set.Ioc (0 : ℝ) b,
        |H x s - ψ (x + s)| ≤ δ) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) b, ∀ y ∈ Set.Ioc (0 : ℝ) b,
        |H x y - ψ (x + y)| ≤ δ) := by
  have hAB : ∀ u ∈ Set.Ioc (0 : ℝ) b, ∀ v ∈ Set.Ioc (0 : ℝ) b, ∀ w ∈ Set.Ioc (0 : ℝ) b,
      |H w (u + v) - H u (v + w)| ≤ δ := by
    intro u hu v hv w hw
    rw [add_comm v w]
    exact hH w hw u hu v hv
  obtain ⟨ψ, -, hB⟩ :=
    exists_add_approx_of_eq_left (isRealInterval_Ioc hb) (isRealInterval_Ioc hb)
      (A := fun p q ↦ H q p) (B := H) hAB
  refine ⟨ψ, hB, fun x hx y hy ↦ ?_⟩
  have hy2 : y / 2 ∈ Set.Ioc (0 : ℝ) b := ⟨half_pos hy.1, by linarith [hy.2]⟩
  have hy_add : y ∈ Set.Ioc (0 : ℝ) b + Set.Ioc (0 : ℝ) b :=
    ⟨y / 2, hy2, y / 2, hy2, add_halves y⟩
  exact hB x hx y hy_add

end Stability

section ExactAssociativity

/-- Unconditional exact solution theorem for the pexiderized associativity equation (Corollary 2.2,
`main.tex:353-371`, `arXiv:1307.0664v1`, citing Maksa `[Mak00]`) on arbitrary positive-length
real intervals $U, V, W \subseteq \mathbb{R}$: if $A(u + v, w) = B(u, v + w)$ for all $u \in U$,
$v \in V$, $w \in W$, then there exists $\varphi : \mathbb{R} \to \mathbb{R}$ such that
$A(p, q) = \varphi(p + q)$ on $(U + V) \times W$ and $B(t, s) = \varphi(t + s)$ on
$U \times (V + W)$. -/
theorem exists_add_eq_of_associativity {U V W : Set ℝ}
    (hU : IsRealInterval U) (hV : IsRealInterval V) (hW : IsRealInterval W)
    {A B : ℝ → ℝ → ℝ}
    (hAB : ∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W, A (u + v) w = B u (v + w)) :
    ∃ φ : ℝ → ℝ,
      (∀ p ∈ U + V, ∀ q ∈ W, A p q = φ (p + q)) ∧
      (∀ t ∈ U, ∀ s ∈ V + W, B t s = φ (t + s)) := by
  classical
  have hAB_abs : ∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W, |A (u + v) w - B u (v + w)| ≤ (0 : ℝ) := by
    intro u hu v hv w hw
    simp [hAB u hu v hv w hw]
  obtain ⟨va, hva, vb, hvb, hvab⟩ := hV.exists_lt
  let δ := vb - va
  have hδ : 0 < δ := sub_pos.mpr hvab
  have hIcc_sub : ∀ d : ℝ, |d| ≤ δ → d ∈ V - V := by
    intro d hd
    have hd' := abs_le.mp hd
    rcases le_total 0 d with hd0 | hd0
    · refine ⟨va + d, hV.ordConnected.out hva hvb ⟨by linarith, by linarith⟩, va, hva, by ring⟩
    · refine ⟨vb + d, hV.ordConnected.out hva hvb ⟨by linarith, by linarith⟩, vb, hvb, by ring⟩
  let Y : ℝ → Set ℝ := fun ξ ↦ {t ∈ U | ξ - t ∈ V + W}
  have hY_ord : ∀ ξ : ℝ, (Y ξ).OrdConnected := by
    intro ξ
    refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ?_⟩
    refine ⟨hU.ordConnected.out ht₁.1 ht₂.1 ht, ?_⟩
    exact (hV.add hW).ordConnected.out ht₂.2 ht₁.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hstep_eq : ∀ ξ t₁ t₂ : ℝ, t₁ ∈ Y ξ → t₂ ∈ Y ξ → |t₂ - t₁| ≤ δ →
      B t₁ (ξ - t₁) = B t₂ (ξ - t₂) := by
    intro ξ t₁ t₂ ht₁ ht₂ hdist
    have h0 := abs_sub_le_two_mul_of_mem_sub hV hW hAB_abs ht₁.1 ht₂.1 ht₁.2 ht₂.2
      (hIcc_sub (t₂ - t₁) hdist)
    rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
    exact h0
  have hconst_le : ∀ ξ t₁ t₂ : ℝ, t₁ ∈ Y ξ → t₂ ∈ Y ξ → t₁ ≤ t₂ →
      B t₁ (ξ - t₁) = B t₂ (ξ - t₂) := by
    intro ξ t₁ t₂ ht₁ ht₂ hle
    obtain ⟨N, hN⟩ := exists_nat_gt ((t₂ - t₁) / δ)
    have hNpos : 0 < N := by
      have h0N : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hle) hδ.le) hN
      exact Nat.cast_pos.mp h0N
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
    let h := (t₂ - t₁) / (N : ℝ)
    have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg N)
    have hhδ : h ≤ δ := by
      have h1 : t₂ - t₁ < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      exact le_of_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr (by linarith))
    let pt : ℕ → ℝ := fun k ↦ t₁ + (k : ℝ) * h
    have hpt_mem : ∀ k : ℕ, k ≤ N → pt k ∈ Y ξ := by
      intro k hk
      refine (hY_ord ξ).out ht₁ ht₂ ⟨?_, ?_⟩
      · dsimp [pt]
        nlinarith [Nat.cast_nonneg (α := ℝ) k, hh0]
      · have hk' : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
        have hmul : (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk' hh0
        have hNh : (N : ℝ) * h = t₂ - t₁ := by dsimp [h]; field_simp
        dsimp [pt]
        linarith
    have hind : ∀ k : ℕ, k ≤ N → B (pt k) (ξ - pt k) = B t₁ (ξ - t₁) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [pt]
      | succ k ih =>
        intro hk
        have hkN : k ≤ N := Nat.le_of_succ_le hk
        have hprev := ih hkN
        have hdiff_k : pt (k + 1) - pt k = h := by
          dsimp [pt]
          push_cast
          ring
        have habs_k : |pt (k + 1) - pt k| ≤ δ := by
          rw [hdiff_k, abs_of_nonneg hh0]
          exact hhδ
        have hstep := hstep_eq ξ (pt k) (pt (k + 1)) (hpt_mem k hkN) (hpt_mem (k + 1) hk) habs_k
        exact hstep.symm.trans hprev
    have hptN : pt N = t₂ := by
      dsimp [pt, h]
      field_simp
      ring
    simpa [hptN] using (hind N le_rfl).symm
  have hconst : ∀ ξ t₁ t₂ : ℝ, t₁ ∈ Y ξ → t₂ ∈ Y ξ → B t₁ (ξ - t₁) = B t₂ (ξ - t₂) := by
    intro ξ t₁ t₂ ht₁ ht₂
    rcases le_total t₁ t₂ with h12 | h21
    · exact hconst_le ξ t₁ t₂ ht₁ ht₂ h12
    · exact (hconst_le ξ t₂ t₁ ht₂ ht₁ h21).symm
  let φ : ℝ → ℝ := fun ξ ↦ if h : (Y ξ).Nonempty then B h.some (ξ - h.some) else 0
  have hB : ∀ t ∈ U, ∀ s ∈ V + W, B t s = φ (t + s) := by
    intro t ht s hs
    let ξ := t + s
    have htY : t ∈ Y ξ := ⟨ht, by simpa [ξ] using hs⟩
    have hYne : (Y ξ).Nonempty := ⟨t, htY⟩
    have hφξ : φ ξ = B hYne.some (ξ - hYne.some) := dite_eq_left hYne
    simpa [ξ, hφξ] using hconst ξ t hYne.some htY hYne.some_mem
  refine ⟨φ, ?_, hB⟩
  intro p hp q hq
  rw [Set.mem_add] at hp
  rcases hp with ⟨u, hu, v, hv, rfl⟩
  rw [hAB u hu v hv q hq, hB u hu (v + q) (Set.add_mem_add hv hq), add_assoc]

end ExactAssociativity

end Papers.arxiv_1307_0664
