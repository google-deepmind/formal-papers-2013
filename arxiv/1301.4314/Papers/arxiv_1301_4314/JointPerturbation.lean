module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jianbing Cao and Yifeng Xue,
"Perturbation analysis for the generalized inverses with prescribed idempotents in Banach
algebras", arXiv:1301.4314 (v1), https://arxiv.org/abs/1301.4314.
Original paper copyright (c) 2013 Jianbing Cao and Yifeng Xue, licensed under Creative Commons
Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_1301_4314.Preliminaries

import Papers.arxiv_1301_4314.IdempotentPerturbation
import Papers.arxiv_1301_4314.StablePerturbation

/-!
# Joint Perturbations of Prescribed-Idempotent Generalized Inverses

This module formalizes the second half of Section 4 of `arXiv:1301.4314v1` (`main.tex`,
lines 648–800) together with infinite-dimensional noncommutative intended-domain witnesses on
$\mathcal{B}(\ell^2(\mathbb{N}; \mathbb{C}))$:

1. **Joint idempotent perturbation of $a^{(2, l)}_{p, q}$**: existence, relative error, and norm
   bounds for $a^{(2, l)}_{p', q'}$ under simultaneous small perturbations of $p$ and $q$.
2. **Full joint perturbation of $(a + \delta a)^{(2, l)}_{p', q'}$**: Neumann-series existence,
   norm, and absolute error bounds when $a$, $p$, and $q$ are simultaneously perturbed.
3. **Perturbation and group-inverse formulas for $a^{(1, 2)}_{p, q}$**: left, right, and joint
   perturbation corollaries under range/kernel compatibility, $(w a)^\# w = w (a w)^\#$, and the
   perturbed rank-update identity for $a^{(1, 2)}_{p, q'}$.
4. **Infinite-dimensional $\mathcal{B}(\ell^2(\mathbb{N}; \mathbb{C}))$ non-vacuity witnesses**:
   explicit noncommutative operators inhabiting the joint perturbation hypotheses.

## Main declarations

- `Ring.HasPQLOuterInverse.perturbation_both`, `Ring.HasPQLOuterInverse.perturbation_all`.
- `Ring.HasPQGenInverse.perturbation_left`, `Ring.HasPQGenInverse.perturbation_right`,
  `Ring.HasPQGenInverse.perturbation_both`.
- `Ring.HasPQGenInverse.pqGenInverse_eq_drazinInverse_mul_and_mul_drazinInverse`,
  `Ring.HasPQGenInverse.pqGenInverse_right_eq_add_drazinInverse`.
- `Ring.exists_nontrivial_joint_perturbation_lp_two`,
  `Ring.exists_nontrivial_pqGenInverse_perturbation_lp_two`.

## Source correspondence

- `main.tex` (`arXiv:1301.4314v1`):
  - Theorem 4.7 (`\label{mthm3.8}`, lines 650–680): `Ring.HasPQLOuterInverse.perturbation_both`
    (`hasPQLOuterInverse_of_norm_sub_both_lt`, `norm_pqlOuterInverse_sub_both_le`,
    `norm_pqlOuterInverse_sub_both_div_le`, `norm_pqlOuterInverse_both_le`).
  - Theorem 4.8 (`\label{bmthm3.9}`, lines 684–724): `Ring.HasPQLOuterInverse.perturbation_all`
    (`hasPQLOuterInverse_add_of_norm_sub_all_lt`, `norm_pqlOuterInverse_add_all_le`,
    `norm_pqlOuterInverse_add_sub_all_le`).
  - Corollary 4.9 (`\label{ncor3.11}`, lines 729–751): `Ring.HasPQGenInverse.perturbation_left`
    (`hasPQGenInverse_of_norm_sub_left_lt`, `norm_pqGenInverse_sub_left_le`,
    `norm_pqGenInverse_sub_left_div_pqlOuterInverse_le`, `norm_pqGenInverse_sub_left_div_le`,
    `norm_pqGenInverse_left_le`).
  - Lemma 4.10 (`\label{flem3.11}`, lines 755–762):
    `Ring.HasPQGenInverse.pqGenInverse_eq_drazinInverse_mul_and_mul_drazinInverse`
    (`isGroupInvertible_mul_left`, `isGroupInvertible_mul_right`,
    `pqGenInverse_eq_drazinInverse_mul`, `pqGenInverse_eq_mul_drazinInverse`).
  - Corollary 4.11 (`\label{ncor3.12}`, lines 766–786): `Ring.HasPQGenInverse.perturbation_right`
    (`hasPQGenInverse_of_norm_sub_right_lt`, `norm_pqGenInverse_sub_right_le`,
    `norm_pqGenInverse_sub_right_div_le`, `norm_pqGenInverse_right_le`),
    `Ring.HasPQGenInverse.pqGenInverse_right_eq_add_drazinInverse_of_hasPQGenInverse`,
    `Ring.HasPQGenInverse.pqGenInverse_right_eq_add_drazinInverse`.
  - Corollary 4.12 (`\label{ncor3.13}`, lines 790–799): `Ring.HasPQGenInverse.perturbation_both`
    (`hasPQGenInverse_of_norm_sub_both_lt`, `norm_pqGenInverse_sub_both_le`,
    `norm_pqGenInverse_sub_both_div_le`, `norm_pqGenInverse_both_le`).
-/

@[expose] public section

namespace Papers.arxiv_1301_4314

namespace Ring

/-! ### 1. Joint perturbation of the prescribed idempotents $p$ and $q$ -/

private lemma one_sub_both_norm_sub_pos {A : Type*} [NormedRing A] {a p q p' q' : A}
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q)) :
    0 < 1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖ := by
  set κ : ℝ := pqlConditionNumber a p q
  have hκ_nonneg : 0 ≤ κ := pqlConditionNumber_nonneg a p q
  have h1κ_pos : 0 < 1 + κ := by linarith
  have hp_mul : (1 + κ) ^ 2 * ‖p - p'‖ < 1 := (lt_div_iff₀' (sq_pos_of_pos h1κ_pos)).mp hp_norm
  have hq_mul : (3 + κ) * ‖q - q'‖ < 1 := (lt_div_iff₀' (by linarith)).mp hq_norm
  have hq_le : (1 + κ) * ‖q - q'‖ ≤ (3 + κ) * ‖q - q'‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (q - q'))
  have hid : (1 + κ) * (1 - (1 + κ) * ‖p - p'‖ - κ * ‖q - q'‖) =
      (1 - (1 + κ) ^ 2 * ‖p - p'‖) + κ * (1 - (1 + κ) * ‖q - q'‖) := by ring
  have hprod_pos : 0 < (1 + κ) * (1 - (1 + κ) * ‖p - p'‖ - κ * ‖q - q'‖) := by
    rw [hid]; exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hκ_nonneg (by linarith))
  exact pos_of_mul_pos_right hprod_pos h1κ_pos.le

private lemma pqlConditionNumber_left_mul_le_and_norm_sub_right_lt {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q)) :
    pqlConditionNumber a p' q * (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖) ≤
        pqlConditionNumber a p q ∧
      ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p' q) := by
  set κ : ℝ := pqlConditionNumber a p q; set κ₁ : ℝ := pqlConditionNumber a p' q
  have hκ_nonneg : 0 ≤ κ := pqlConditionNumber_nonneg a p q
  have hκ₁_nonneg : 0 ≤ κ₁ := pqlConditionNumber_nonneg a p' q
  have hp_mul : (1 + κ) ^ 2 * ‖p - p'‖ < 1 := (lt_div_iff₀' (by positivity)).mp hp_norm
  have hd₁_pos : 0 < 1 - (1 + κ) * ‖p - p'‖ := by nlinarith [norm_nonneg (p - p')]
  have hb₁_le := ha.norm_pqlOuterInverse_left_le (𝕜 := 𝕜) hp hq hp' hp_norm
  rw [norm_sub_rev p' p] at hb₁_le
  have hκ₁_mul : κ₁ * (1 - (1 + κ) * ‖p - p'‖) ≤ κ := by
    have hmul := mul_le_mul_of_nonneg_left hb₁_le (norm_nonneg a)
    rw [← pqlConditionNumber_def a p' q, mul_div_assoc', ← pqlConditionNumber_def a p q] at hmul
    exact (le_div_iff₀ hd₁_pos).mp hmul
  have hκ_lt : κ < (1 + κ) * (1 - (1 + κ) * ‖p - p'‖) := by
    linarith [show (1 + κ) * (1 - (1 + κ) * ‖p - p'‖) - κ = 1 - (1 + κ) ^ 2 * ‖p - p'‖ by ring]
  have hκ₁_lt : κ₁ < 1 + κ := lt_of_mul_lt_mul_right (hκ₁_mul.trans_lt hκ_lt) hd₁_pos.le
  exact ⟨hκ₁_mul, hq_norm.trans_le (one_div_le_one_div_of_le (by linarith) (by linarith))⟩

/-- Existence of $a^{(2, l)}_{p', q'}$ in complete unital $A$ when $\|p - p'\| < (1 + \kappa)^{-2}$
and $\|q - q'\| < (3 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.hasPQLOuterInverse_of_norm_sub_both_lt {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q)) : HasPQLOuterInverse a p' q' := by
  have ha₁ := ha.hasPQLOuterInverse_of_norm_sub_left_lt (𝕜 := 𝕜) hp hq hp' hp_norm
  exact ha₁.hasPQLOuterInverse_of_norm_sub_right_lt (𝕜 := 𝕜) hp' hq hq'
    (pqlConditionNumber_left_mul_le_and_norm_sub_right_lt (𝕜 := 𝕜) hp hq hp' ha hp_norm hq_norm).2

/-- Absolute perturbation bound for $a^{(2, l)}_{p', q'} - a^{(2, l)}_{p, q}$ under joint idempotent
perturbations. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_sub_both_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q)) :
    ‖pqlOuterInverse a p' q' - pqlOuterInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * (‖p - p'‖ + ‖q - q'‖) /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) *
        ‖pqlOuterInverse a p q‖ := by
  set b : A := pqlOuterInverse a p q; set b₁ : A := pqlOuterInverse a p' q
  set b₂ : A := pqlOuterInverse a p' q'
  set κ : ℝ := pqlConditionNumber a p q; set κ₁ : ℝ := pqlConditionNumber a p' q
  set δp : ℝ := ‖p - p'‖; set δq : ℝ := ‖q - q'‖
  set d₁ : ℝ := 1 - (1 + κ) * δp; set D : ℝ := 1 - (1 + κ) * δp - κ * δq
  have hκ_nonneg : 0 ≤ κ := pqlConditionNumber_nonneg a p q
  have hD_pos : 0 < D := one_sub_both_norm_sub_pos hp_norm hq_norm
  have hd₁_pos : 0 < d₁ := by linarith [mul_nonneg hκ_nonneg (norm_nonneg (q - q'))]
  have ha₁ := ha.hasPQLOuterInverse_of_norm_sub_left_lt (𝕜 := 𝕜) hp hq hp' hp_norm
  rcases pqlConditionNumber_left_mul_le_and_norm_sub_right_lt (𝕜 := 𝕜) hp hq hp' ha hp_norm
    hq_norm with ⟨hκ₁_mul, hq_lt⟩
  have h1_κ₁_pos : 0 < 1 - κ₁ * δq := by
    have hκ₁_nonneg : 0 ≤ κ₁ := pqlConditionNumber_nonneg a p' q
    nlinarith [(lt_div_iff₀' (by linarith)).mp hq_lt, norm_nonneg (q - q')]
  have hsub_left := ha.norm_pqlOuterInverse_sub_left_le (𝕜 := 𝕜) hp hq hp' hp_norm
  have hb₁_le := ha.norm_pqlOuterInverse_left_le (𝕜 := 𝕜) hp hq hp' hp_norm
  rw [norm_sub_rev p' p] at hsub_left hb₁_le
  have hsub_right := ha₁.norm_pqlOuterInverse_sub_right_le (𝕜 := 𝕜) hp' hq hq' hq_lt
  have hnum_le : (1 + κ₁) * d₁ ≤ (1 + κ) * (1 - δp) := by
    linarith [show (1 + κ₁) * d₁ = d₁ + κ₁ * d₁ by ring,
      show (1 - (1 + κ) * δp) + κ = (1 + κ) * (1 - δp) by ring]
  have hden_ge : D ≤ (1 - κ₁ * δq) * d₁ := by
    linarith [mul_le_mul_of_nonneg_right hκ₁_mul (norm_nonneg (q - q')),
      show (1 - κ₁ * δq) * d₁ = d₁ - (κ₁ * d₁) * δq by ring]
  have hfrac_le : (1 + κ₁) / (1 - κ₁ * δq) ≤ (1 + κ) * (1 - δp) / D := by
    rw [div_le_div_iff₀ h1_κ₁_pos hD_pos]
    have h1_sub_δp_nonneg : 0 ≤ 1 - δp := by
      nlinarith [(lt_div_iff₀' (by positivity : 0 < (1 + κ) ^ 2)).mp hp_norm, norm_nonneg (p - p')]
    have hm1 := mul_le_mul_of_nonneg_right hnum_le hD_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hden_ge
      (mul_nonneg (by linarith : 0 ≤ 1 + κ) h1_sub_δp_nonneg)
    have hmul_d₁ : ((1 + κ₁) * D) * d₁ ≤ ((1 + κ) * (1 - δp) * (1 - κ₁ * δq)) * d₁ :=
      calc ((1 + κ₁) * D) * d₁ = ((1 + κ₁) * d₁) * D := by ring
        _ ≤ ((1 + κ) * (1 - δp)) * ((1 - κ₁ * δq) * d₁) := hm1.trans hm2
        _ = ((1 + κ) * (1 - δp) * (1 - κ₁ * δq)) * d₁ := by ring
    exact le_of_mul_le_mul_right hmul_d₁ hd₁_pos
  have hright_bound : ‖b₂ - b₁‖ ≤ (1 + κ) * (1 - δp) * δq / (D * d₁) * ‖b‖ :=
    calc ‖b₂ - b₁‖ ≤ (1 + κ₁) * δq / (1 - κ₁ * δq) * ‖b₁‖ := hsub_right
      _ = ((1 + κ₁) / (1 - κ₁ * δq)) * δq * ‖b₁‖ := by ring
      _ ≤ ((1 + κ₁) / (1 - κ₁ * δq)) * δq * (‖b‖ / d₁) :=
          mul_le_mul_of_nonneg_left hb₁_le (mul_nonneg
            (div_nonneg (by linarith [pqlConditionNumber_nonneg a p' q]) h1_κ₁_pos.le)
            (norm_nonneg _))
      _ ≤ ((1 + κ) * (1 - δp) / D) * δq * (‖b‖ / d₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac_le (norm_nonneg _))
            (div_nonneg (norm_nonneg b) hd₁_pos.le)
      _ = (1 + κ) * (1 - δp) * δq / (D * d₁) * ‖b‖ := by field_simp [hD_pos.ne', hd₁_pos.ne']
  have htri : ‖b₂ - b‖ ≤ ‖b₂ - b₁‖ + ‖b₁ - b‖ := norm_sub_le_norm_sub_add_norm_sub b₂ b₁ b
  refine (htri.trans (add_le_add hright_bound hsub_left)).trans_eq ?_
  have hpoly : (1 + κ) * (1 - δp) * δq + (1 + κ) * δp * (1 - (1 + κ) * δp - κ * δq) =
      (1 + κ) * (δp + δq) * (1 - (1 + κ) * δp) := by ring
  change (1 + κ) * (1 - δp) * δq / (D * d₁) * ‖b‖ + (1 + κ) * δp / d₁ * ‖b‖ =
    (1 + κ) * (δp + δq) / D * ‖b‖
  field_simp [hD_pos.ne', hd₁_pos.ne']; dsimp only [D, d₁]; linear_combination ‖b‖ * hpoly

/-- Relative perturbation bound for $a^{(2, l)}_{p', q'}$ under joint idempotent perturbations. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_sub_both_div_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q)) :
    ‖pqlOuterInverse a p' q' - pqlOuterInverse a p q‖ / ‖pqlOuterInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * (‖p - p'‖ + ‖q - q'‖) /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) := by
  have hκ_nonneg := pqlConditionNumber_nonneg a p q
  have hD_pos := one_sub_both_norm_sub_pos hp_norm hq_norm
  exact div_le_of_le_mul₀ (norm_nonneg _)
    (div_nonneg (mul_nonneg (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))) hD_pos.le)
    (ha.norm_pqlOuterInverse_sub_both_le (𝕜 := 𝕜) hp hq hp' hq' hp_norm hq_norm)

/-- Upper norm bound for $a^{(2, l)}_{p', q'}$ under joint idempotent perturbations. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_both_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q)) :
    ‖pqlOuterInverse a p' q'‖ ≤ (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ /
      (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) := by
  have hD_pos := one_sub_both_norm_sub_pos hp_norm hq_norm
  have hsub := ha.norm_pqlOuterInverse_sub_both_le (𝕜 := 𝕜) hp hq hp' hq' hp_norm hq_norm
  set b : A := pqlOuterInverse a p q
  exact ((by simpa only [add_sub_cancel] using norm_add_le b (pqlOuterInverse a p' q' - b) :
      ‖pqlOuterInverse a p' q'‖ ≤ _).trans (add_le_add_right hsub ‖b‖)).trans_eq
    (by field_simp [hD_pos.ne']; ring)

/-- Combined joint idempotent perturbation theorem for $a^{(2, l)}_{p', q'}$. -/
theorem HasPQLOuterInverse.perturbation_both {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q)) :
    HasPQLOuterInverse a p' q' ∧
      ‖pqlOuterInverse a p' q' - pqlOuterInverse a p q‖ / ‖pqlOuterInverse a p q‖ ≤
        (1 + pqlConditionNumber a p q) * (‖p - p'‖ + ‖q - q'‖) /
          (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) ∧
      ‖pqlOuterInverse a p' q'‖ ≤ (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) :=
  ⟨ha.hasPQLOuterInverse_of_norm_sub_both_lt (𝕜 := 𝕜) hp hq hp' hq' hp_norm hq_norm,
    ha.norm_pqlOuterInverse_sub_both_div_le (𝕜 := 𝕜) hp hq hp' hq' hp_norm hq_norm,
    ha.norm_pqlOuterInverse_both_le (𝕜 := 𝕜) hp hq hp' hq' hp_norm hq_norm⟩

/-! ### 2. Full joint perturbation of $a$, $p$, and $q$ -/

private lemma one_sub_all_norm_sub_pos {A : Type*} [NormedRing A] {a δa p q p' q' : A}
    (hp_norm : ‖p - p'‖ < 1 / (pqlConditionNumber a p q + 1) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (pqlConditionNumber a p q + 3))
    (hδa : ‖pqlOuterInverse a p q‖ * ‖δa‖ < 2 * pqlConditionNumber a p q /
      ((pqlConditionNumber a p q + 1) * (pqlConditionNumber a p q + 4))) :
    0 < 1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖ -
      (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ * ‖δa‖ := by
  set κ : ℝ := pqlConditionNumber a p q
  have hκ_nonneg : 0 ≤ κ := pqlConditionNumber_nonneg a p q
  have hp_mul : (1 + κ) ^ 2 * ‖p - p'‖ < 1 := by
    rw [add_comm 1 κ]; exact (lt_div_iff₀' (by positivity)).mp hp_norm
  have hq_mul : (3 + κ) * ‖q - q'‖ < 1 := by
    rw [add_comm 3 κ]; exact (lt_div_iff₀' (by linarith)).mp hq_norm
  have hδa_mul : ((κ + 1) * (κ + 4)) * (‖pqlOuterInverse a p q‖ * ‖δa‖) < 2 * κ :=
    (lt_div_iff₀' (by positivity)).mp hδa
  have hid : (1 + κ) * (4 + κ) * (1 - (1 + κ) * ‖p - p'‖ - κ * ‖q - q'‖) -
      2 * κ * (1 + ‖q - q'‖) =
      (4 + κ) * (1 - (1 + κ) ^ 2 * ‖p - p'‖) + κ * (2 + κ) * (1 - (3 + κ) * ‖q - q'‖) := by ring
  have hgap_pos : 2 * κ * (1 + ‖q - q'‖) <
      (1 + κ) * (4 + κ) * (1 - (1 + κ) * ‖p - p'‖ - κ * ‖q - q'‖) := by
    have hrhs_pos : 0 < (4 + κ) * (1 - (1 + κ) ^ 2 * ‖p - p'‖) +
        κ * (2 + κ) * (1 - (3 + κ) * ‖q - q'‖) :=
      add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
        (mul_nonneg (mul_nonneg hκ_nonneg (by linarith)) (by linarith))
    linarith
  have h1q_pos : 0 < 1 + ‖q - q'‖ := by linarith [norm_nonneg (q - q')]
  have hprod_lt : (1 + κ) * (4 + κ) * ((1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ * ‖δa‖) <
      (1 + κ) * (4 + κ) * (1 - (1 + κ) * ‖p - p'‖ - κ * ‖q - q'‖) := by
    have hstep := mul_lt_mul_of_pos_right hδa_mul h1q_pos
    linarith [show ((κ + 1) * (κ + 4)) * (‖pqlOuterInverse a p q‖ * ‖δa‖) * (1 + ‖q - q'‖) =
      (1 + κ) * (4 + κ) * ((1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ * ‖δa‖) by ring]
  linarith [lt_of_mul_lt_mul_left hprod_lt (by positivity : 0 ≤ (1 + κ) * (4 + κ))]

private lemma isUnit_and_norm_inverse_one_add_mul_le {A : Type*} [NormedRing A] [NormOneClass A]
    [CompleteSpace A] {b δa : A} (h : ‖b‖ * ‖δa‖ < 1) :
    IsUnit (1 + b * δa) ∧ ‖Ring.inverse (1 + b * δa)‖ ≤ 1 / (1 - ‖b‖ * ‖δa‖) := by
  have ht : ‖-(b * δa)‖ < 1 := by rw [norm_neg]; exact (norm_mul_le b δa).trans_lt h
  have hu : IsUnit (1 + b * δa) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one ht
  have hinv_eq : Ring.inverse (1 + b * δa) = ∑' n : ℕ, (-(b * δa)) ^ n := by
    simpa only [sub_neg_eq_add] using (geom_series_eq_inverse (-(b * δa)) ht).symm
  have htsum := tsum_geometric_le_of_norm_lt_one (-(b * δa)) ht
  rw [norm_one, sub_self, zero_add, norm_neg, inv_eq_one_div] at htsum
  exact ⟨hu, (hinv_eq ▸ htsum).trans
    (one_div_le_one_div_of_le (by linarith) (sub_le_sub_left (norm_mul_le b δa) 1))⟩

private lemma full_joint_resolvent_bounds {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormOneClass A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {a δa p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (pqlConditionNumber a p q + 1) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (pqlConditionNumber a p q + 3))
    (hδa : ‖pqlOuterInverse a p q‖ * ‖δa‖ < 2 * pqlConditionNumber a p q /
      ((pqlConditionNumber a p q + 1) * (pqlConditionNumber a p q + 4))) :
    HasPQLOuterInverse a p' q' ∧
      0 < 1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖ ∧
      ‖pqlOuterInverse a p' q'‖ ≤ (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) ∧
      ‖pqlOuterInverse a p' q' - pqlOuterInverse a p q‖ ≤
        (1 + pqlConditionNumber a p q) * (‖p - p'‖ + ‖q - q'‖) /
          (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) *
          ‖pqlOuterInverse a p q‖ ∧
      (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) *
        ‖δa‖ < 1 ∧
      IsUnit (1 + pqlOuterInverse a p' q' * δa) ∧
      ‖Ring.inverse (1 + pqlOuterInverse a p' q' * δa)‖ ≤
        1 / (1 - ‖pqlOuterInverse a p' q'‖ * ‖δa‖) := by
  have hp_norm' : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2 := by
    rwa [add_comm 1 (pqlConditionNumber a p q)]
  have hq_norm' : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q) := by
    rwa [add_comm 3 (pqlConditionNumber a p q)]
  have hD_pos := one_sub_both_norm_sub_pos hp_norm' hq_norm'
  have hD₂_pos := one_sub_all_norm_sub_pos hp_norm hq_norm hδa
  have ha₂ := ha.hasPQLOuterInverse_of_norm_sub_both_lt (𝕜 := 𝕜) hp hq hp' hq' hp_norm' hq_norm'
  have hb₂_le := ha.norm_pqlOuterInverse_both_le (𝕜 := 𝕜) hp hq hp' hq' hp_norm' hq_norm'
  have hsub_both := ha.norm_pqlOuterInverse_sub_both_le (𝕜 := 𝕜) hp hq hp' hq' hp_norm' hq_norm'
  have hB_lt : (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ /
      (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) *
      ‖δa‖ < 1 := by rw [div_mul_eq_mul_div, div_lt_one hD_pos]; linarith
  have hb₂_mul_lt : ‖pqlOuterInverse a p' q'‖ * ‖δa‖ < 1 :=
    (mul_le_mul_of_nonneg_right hb₂_le (norm_nonneg δa)).trans_lt hB_lt
  rcases isUnit_and_norm_inverse_one_add_mul_le hb₂_mul_lt with ⟨hu, hinv_le⟩
  exact ⟨ha₂, hD_pos, hb₂_le, hsub_both, hB_lt, hu, hinv_le⟩

/-- Existence of $(a + \delta a)^{(2, l)}_{p', q'}$ under simultaneous perturbations of $a$, $p$,
and $q$. -/
theorem HasPQLOuterInverse.hasPQLOuterInverse_add_of_norm_sub_all_lt {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a δa p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (pqlConditionNumber a p q + 1) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (pqlConditionNumber a p q + 3))
    (hδa : ‖pqlOuterInverse a p q‖ * ‖δa‖ < 2 * pqlConditionNumber a p q /
      ((pqlConditionNumber a p q + 1) * (pqlConditionNumber a p q + 4))) :
    HasPQLOuterInverse (a + δa) p' q' := by
  rcases full_joint_resolvent_bounds (𝕜 := 𝕜) hp hq hp' hq' ha hp_norm hq_norm hδa with
    ⟨ha₂, _, _, _, _, hu, _⟩
  exact ha₂.hasPQLOuterInverse_add_of_isUnit_left hu

/-- Upper norm bound for $(a + \delta a)^{(2, l)}_{p', q'}$ under simultaneous perturbations of
$a$, $p$, and $q$. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_add_all_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a δa p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (pqlConditionNumber a p q + 1) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (pqlConditionNumber a p q + 3))
    (hδa : ‖pqlOuterInverse a p q‖ * ‖δa‖ < 2 * pqlConditionNumber a p q /
      ((pqlConditionNumber a p q + 1) * (pqlConditionNumber a p q + 4))) :
    ‖pqlOuterInverse (a + δa) p' q'‖ ≤ (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ /
      (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖ -
        (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ * ‖δa‖) := by
  rcases full_joint_resolvent_bounds (𝕜 := 𝕜) hp hq hp' hq' ha hp_norm hq_norm hδa with
    ⟨ha₂, hD_pos, hb₂_le, _, hlt, hu, hinv_le⟩
  set b : A := pqlOuterInverse a p q; set b₂ : A := pqlOuterInverse a p' q'
  set D : ℝ := 1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖
  set D₂ : ℝ := D - (1 + ‖q - q'‖) * ‖b‖ * ‖δa‖; set B : ℝ := (1 + ‖q - q'‖) * ‖b‖ / D
  have hD₂_pos : 0 < D₂ := one_sub_all_norm_sub_pos hp_norm hq_norm hδa
  have h1B_pos : 0 < 1 - B * ‖δa‖ := sub_pos.mpr hlt
  have h1b₂_pos : 0 < 1 - ‖b₂‖ * ‖δa‖ :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_right hb₂_le (norm_nonneg δa)).trans_lt hlt)
  have hbar_le : ‖pqlOuterInverse (a + δa) p' q'‖ ≤ ‖b₂‖ / (1 - ‖b₂‖ * ‖δa‖) := by
    rw [ha₂.pqlOuterInverse_add_eq_of_isUnit_left hu]
    exact ((norm_mul_le _ b₂).trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg b₂))).trans_eq
      (one_div_mul_eq_div _ _)
  have hmono : ‖b₂‖ / (1 - ‖b₂‖ * ‖δa‖) ≤ B / (1 - B * ‖δa‖) := by
    rw [div_le_div_iff₀ h1b₂_pos h1B_pos]
    linarith [show ‖b₂‖ * (1 - B * ‖δa‖) = ‖b₂‖ - ‖b₂‖ * B * ‖δa‖ by ring,
      show B * (1 - ‖b₂‖ * ‖δa‖) = B - ‖b₂‖ * B * ‖δa‖ by ring]
  have h1B_eq : 1 - B * ‖δa‖ = D₂ / D := by dsimp only [B, D₂]; field_simp [hD_pos.ne']
  refine (hbar_le.trans hmono).trans_eq ?_
  rw [h1B_eq]; dsimp only [B]; field_simp [hD_pos.ne', hD₂_pos.ne']

/-- Absolute perturbation bound for $(a + \delta a)^{(2, l)}_{p', q'} - a^{(2, l)}_{p, q}$ under
simultaneous perturbations of $a$, $p$, and $q$. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_add_sub_all_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a δa p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (pqlConditionNumber a p q + 1) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (pqlConditionNumber a p q + 3))
    (hδa : ‖pqlOuterInverse a p q‖ * ‖δa‖ < 2 * pqlConditionNumber a p q /
      ((pqlConditionNumber a p q + 1) * (pqlConditionNumber a p q + 4))) :
    ‖pqlOuterInverse (a + δa) p' q' - pqlOuterInverse a p q‖ ≤ ‖pqlOuterInverse a p q‖ /
      (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) *
      ((1 + pqlConditionNumber a p q) * (‖p - p'‖ + ‖q - q'‖) +
        (1 + ‖q - q'‖) ^ 2 * ‖δa‖ * ‖pqlOuterInverse a p q‖ /
          (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖ -
            (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ * ‖δa‖)) := by
  rcases full_joint_resolvent_bounds (𝕜 := 𝕜) hp hq hp' hq' ha hp_norm hq_norm hδa with
    ⟨ha₂, hD_pos, hb₂_le, hsub_both, hlt, hu, hinv_le⟩
  set b : A := pqlOuterInverse a p q; set b₂ : A := pqlOuterInverse a p' q'
  set D : ℝ := 1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖
  set D₂ : ℝ := D - (1 + ‖q - q'‖) * ‖b‖ * ‖δa‖; set B : ℝ := (1 + ‖q - q'‖) * ‖b‖ / D
  have hD₂_pos : 0 < D₂ := one_sub_all_norm_sub_pos hp_norm hq_norm hδa
  have h1B_pos : 0 < 1 - B * ‖δa‖ := sub_pos.mpr hlt
  have hle_mul : ‖b₂‖ * ‖δa‖ ≤ B * ‖δa‖ := mul_le_mul_of_nonneg_right hb₂_le (norm_nonneg δa)
  have h1b₂_pos : 0 < 1 - ‖b₂‖ * ‖δa‖ := sub_pos.mpr (hle_mul.trans_lt hlt)
  have hdiff_id : Ring.inverse (1 + b₂ * δa) * b₂ - b₂ =
      -(Ring.inverse (1 + b₂ * δa) * b₂ * δa * b₂) :=
    calc Ring.inverse (1 + b₂ * δa) * b₂ - b₂
        = Ring.inverse (1 + b₂ * δa) * b₂ - (Ring.inverse (1 + b₂ * δa) * (1 + b₂ * δa)) * b₂ := by
            rw [Ring.inverse_mul_cancel _ hu, one_mul]
      _ = Ring.inverse (1 + b₂ * δa) * b₂ -
            (Ring.inverse (1 + b₂ * δa) * b₂ + Ring.inverse (1 + b₂ * δa) * b₂ * δa * b₂) := by
            rw [mul_add, mul_one, add_mul, mul_assoc (Ring.inverse (1 + b₂ * δa)) b₂ δa]
      _ = -(Ring.inverse (1 + b₂ * δa) * b₂ * δa * b₂) := by abel
  have hstep1 : ‖pqlOuterInverse (a + δa) p' q' - b₂‖ ≤ ‖δa‖ * ‖b₂‖ ^ 2 / (1 - ‖b₂‖ * ‖δa‖) := by
    rw [ha₂.pqlOuterInverse_add_eq_of_isUnit_left hu, hdiff_id, norm_neg]
    calc ‖Ring.inverse (1 + b₂ * δa) * b₂ * δa * b₂‖
        ≤ ‖Ring.inverse (1 + b₂ * δa)‖ * ‖b₂‖ * ‖δa‖ * ‖b₂‖ :=
          ((norm_mul_le _ b₂).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ δa)
            (norm_nonneg b₂))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (norm_mul_le _ b₂) (norm_nonneg δa)) (norm_nonneg b₂))
      _ ≤ (1 / (1 - ‖b₂‖ * ‖δa‖)) * ‖b₂‖ * ‖δa‖ * ‖b₂‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg b₂)) (norm_nonneg δa)) (norm_nonneg b₂)
      _ = ‖δa‖ * ‖b₂‖ ^ 2 / (1 - ‖b₂‖ * ‖δa‖) := by ring
  have hstep2 : ‖δa‖ * ‖b₂‖ ^ 2 / (1 - ‖b₂‖ * ‖δa‖) ≤ ‖δa‖ * B ^ 2 / (1 - B * ‖δa‖) := by
    rw [div_le_div_iff₀ h1b₂_pos h1B_pos]
    have hnum := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b₂) hb₂_le 2)
      (norm_nonneg δa)
    exact (mul_le_mul_of_nonneg_right hnum h1B_pos.le).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hle_mul 1) (mul_nonneg (norm_nonneg δa) (sq_nonneg B)))
  have htri := norm_sub_le_norm_sub_add_norm_sub (pqlOuterInverse (a + δa) p' q') b₂ b
  have h1B_eq : 1 - B * ‖δa‖ = D₂ / D := by dsimp only [B, D₂]; field_simp [hD_pos.ne']
  refine (htri.trans (add_le_add (hstep1.trans hstep2) hsub_both)).trans_eq ?_
  rw [h1B_eq]; dsimp only [B]; field_simp [hD_pos.ne', hD₂_pos.ne']; ring

/-- Combined full joint perturbation theorem for $(a + \delta a)^{(2, l)}_{p', q'}$. -/
theorem HasPQLOuterInverse.perturbation_all {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a δa p q p' q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hp' : IsIdempotentElem p')
    (hq' : IsIdempotentElem q') (ha : HasPQLOuterInverse a p q)
    (hp_norm : ‖p - p'‖ < 1 / (pqlConditionNumber a p q + 1) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (pqlConditionNumber a p q + 3))
    (hδa : ‖pqlOuterInverse a p q‖ * ‖δa‖ < 2 * pqlConditionNumber a p q /
      ((pqlConditionNumber a p q + 1) * (pqlConditionNumber a p q + 4))) :
    HasPQLOuterInverse (a + δa) p' q' ∧
      ‖pqlOuterInverse (a + δa) p' q'‖ ≤ (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖ -
          (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ * ‖δa‖) ∧
      ‖pqlOuterInverse (a + δa) p' q' - pqlOuterInverse a p q‖ ≤ ‖pqlOuterInverse a p q‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) *
        ((1 + pqlConditionNumber a p q) * (‖p - p'‖ + ‖q - q'‖) +
          (1 + ‖q - q'‖) ^ 2 * ‖δa‖ * ‖pqlOuterInverse a p q‖ /
            (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖ -
              (1 + ‖q - q'‖) * ‖pqlOuterInverse a p q‖ * ‖δa‖)) :=
  ⟨ha.hasPQLOuterInverse_add_of_norm_sub_all_lt (𝕜 := 𝕜) hp hq hp' hq' hp_norm hq_norm hδa,
    ha.norm_pqlOuterInverse_add_all_le (𝕜 := 𝕜) hp hq hp' hq' hp_norm hq_norm hδa,
    ha.norm_pqlOuterInverse_add_sub_all_le (𝕜 := 𝕜) hp hq hp' hq' hp_norm hq_norm hδa⟩

/-! ### 3. Left-idempotent perturbation of $a^{(1, 2)}_{p, q}$ -/

/-- Existence of $a^{(1, 2)}_{p', q}$ when $a^{(1, 2)}_{p, q}$ exists,
$\|p - p'\| < (1 + \kappa)^{-2}$, and $a p' = a$. -/
theorem HasPQGenInverse.hasPQGenInverse_of_norm_sub_left_lt {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A}
    (ha : HasPQGenInverse a p q) (hp' : IsIdempotentElem p')
    (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2) (hap' : a * p' = a) :
    HasPQGenInverse a p' q := by
  have hb := ha.isPQGenInverse_pqGenInverse; have hq := hb.isPQOuterInverse.isIdempotentElem_right
  have ha'_out := ha.hasPQOuterInverse.hasPQLOuterInverse.hasPQLOuterInverse_of_norm_sub_left_lt
    (𝕜 := 𝕜) hb.isPQOuterInverse.isIdempotentElem_left hq hp' hnorm
  exact (ha'_out.isPQLOuterInverse_pqlOuterInverse.isPQGenInverse_of_mul_eq
    hp' hq hap' hb.one_sub_idempotent_mul_eq_self).hasPQGenInverse

/-- Absolute perturbation bound for $a^{(1, 2)}_{p', q} - a^{(1, 2)}_{p, q}$ when $a p' = a$. -/
theorem HasPQGenInverse.norm_pqGenInverse_sub_left_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A} (ha : HasPQGenInverse a p q)
    (hp' : IsIdempotentElem p') (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hap' : a * p' = a) :
    ‖pqGenInverse a p' q - pqGenInverse a p q‖ ≤ (1 + pqlConditionNumber a p q) * ‖p' - p‖ /
      (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) * ‖pqGenInverse a p q‖ := by
  have ha' := ha.hasPQGenInverse_of_norm_sub_left_lt (𝕜 := 𝕜) hp' hnorm hap'
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [ha.pqGenInverse_eq_pqlOuterInverse, ha'.pqGenInverse_eq_pqlOuterInverse]
  exact ha.hasPQOuterInverse.hasPQLOuterInverse.norm_pqlOuterInverse_sub_left_le (𝕜 := 𝕜)
    hb.isIdempotentElem_left hb.isIdempotentElem_right hp' hnorm

/-- Relative perturbation bound for $a^{(1, 2)}_{p', q} - a^{(1, 2)}_{p, q}$ normalized by
$\|a^{(2, l)}_{p, q}\|$. -/
theorem HasPQGenInverse.norm_pqGenInverse_sub_left_div_pqlOuterInverse_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A}
    (ha : HasPQGenInverse a p q) (hp' : IsIdempotentElem p')
    (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2) (hap' : a * p' = a) :
    ‖pqGenInverse a p' q - pqGenInverse a p q‖ / ‖pqlOuterInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * ‖p' - p‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) := by
  have ha' := ha.hasPQGenInverse_of_norm_sub_left_lt (𝕜 := 𝕜) hp' hnorm hap'
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [ha.pqGenInverse_eq_pqlOuterInverse, ha'.pqGenInverse_eq_pqlOuterInverse]
  exact ha.hasPQOuterInverse.hasPQLOuterInverse.norm_pqlOuterInverse_sub_left_div_le (𝕜 := 𝕜)
    hb.isIdempotentElem_left hb.isIdempotentElem_right hp' hnorm

/-- Relative perturbation bound for $a^{(1, 2)}_{p', q} - a^{(1, 2)}_{p, q}$ normalized by
$\|a^{(1, 2)}_{p, q}\|$. -/
theorem HasPQGenInverse.norm_pqGenInverse_sub_left_div_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A} (ha : HasPQGenInverse a p q)
    (hp' : IsIdempotentElem p') (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hap' : a * p' = a) :
    ‖pqGenInverse a p' q - pqGenInverse a p q‖ / ‖pqGenInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * ‖p' - p‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) := by
  simpa only [← ha.pqGenInverse_eq_pqlOuterInverse] using
    ha.norm_pqGenInverse_sub_left_div_pqlOuterInverse_le (𝕜 := 𝕜) hp' hnorm hap'

/-- Upper norm bound for $a^{(1, 2)}_{p', q}$ when $\|p - p'\| < (1 + \kappa)^{-2}$ and
$a p' = a$. -/
theorem HasPQGenInverse.norm_pqGenInverse_left_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A} (ha : HasPQGenInverse a p q)
    (hp' : IsIdempotentElem p') (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hap' : a * p' = a) :
    ‖pqGenInverse a p' q‖ ≤
      ‖pqGenInverse a p q‖ / (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) := by
  have ha' := ha.hasPQGenInverse_of_norm_sub_left_lt (𝕜 := 𝕜) hp' hnorm hap'
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [ha.pqGenInverse_eq_pqlOuterInverse, ha'.pqGenInverse_eq_pqlOuterInverse]
  exact ha.hasPQOuterInverse.hasPQLOuterInverse.norm_pqlOuterInverse_left_le (𝕜 := 𝕜)
    hb.isIdempotentElem_left hb.isIdempotentElem_right hp' hnorm

/-- Combined left-idempotent perturbation corollary for $a^{(1, 2)}_{p', q}$. -/
theorem HasPQGenInverse.perturbation_left {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A} (ha : HasPQGenInverse a p q)
    (hp' : IsIdempotentElem p') (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hap' : a * p' = a) :
    HasPQGenInverse a p' q ∧
      ‖pqGenInverse a p' q - pqGenInverse a p q‖ / ‖pqlOuterInverse a p q‖ ≤
        (1 + pqlConditionNumber a p q) * ‖p' - p‖ /
          (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) ∧
      ‖pqGenInverse a p' q‖ ≤
        ‖pqGenInverse a p q‖ / (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) :=
  ⟨ha.hasPQGenInverse_of_norm_sub_left_lt (𝕜 := 𝕜) hp' hnorm hap',
    ha.norm_pqGenInverse_sub_left_div_pqlOuterInverse_le (𝕜 := 𝕜) hp' hnorm hap',
    ha.norm_pqGenInverse_left_le (𝕜 := 𝕜) hp' hnorm hap'⟩

/-! ### 4. Group-inverse representations of $a^{(1, 2)}_{p, q}$ -/

section PQGenGroupInverseRepresentation

variable {A : Type*} [Ring A]

/-- When $a^{(1, 2)}_{p, q}$ exists and $w a = p$, the product $w a$ is group invertible. -/
theorem HasPQGenInverse.isGroupInvertible_mul_left {a p q w : A}
    (ha : HasPQGenInverse a p q) (hwa : w * a = p) : IsGroupInvertible (w * a) :=
  hwa ▸ ha.isPQGenInverse_pqGenInverse.isPQOuterInverse.isIdempotentElem_left.isGroupInvertible

/-- When $a^{(1, 2)}_{p, q}$ exists and $a w = 1 - q$, the product $a w$ is group invertible. -/
theorem HasPQGenInverse.isGroupInvertible_mul_right {a p q w : A}
    (ha : HasPQGenInverse a p q) (haw : a * w = 1 - q) : IsGroupInvertible (a * w) :=
  haw ▸
    ha.isPQGenInverse_pqGenInverse.isPQOuterInverse.isIdempotentElem_right.one_sub.isGroupInvertible

/-- Left group-inverse formula $a^{(1, 2)}_{p, q} = (w a)^\# w$ when $w a = p$, $a w = 1 - q$. -/
theorem HasPQGenInverse.pqGenInverse_eq_drazinInverse_mul {a p q w : A}
    (ha : HasPQGenInverse a p q) (hwa : w * a = p) (haw : a * w = 1 - q) :
    pqGenInverse a p q = drazinInverse (w * a) * w := by
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  calc pqGenInverse a p q = pqGenInverse a p q * (1 - q) := hb.mul_idempotent_right.symm
    _ = (pqGenInverse a p q * a) * w := by rw [← haw, mul_assoc]
    _ = drazinInverse (w * a) * w := by
          rw [hb.mul_left, hwa, hb.isIdempotentElem_left.drazinInverse_eq_self]

/-- Right group-inverse formula $a^{(1, 2)}_{p, q} = w (a w)^\#$ when $w a = p$, $a w = 1 - q$. -/
theorem HasPQGenInverse.pqGenInverse_eq_mul_drazinInverse {a p q w : A}
    (ha : HasPQGenInverse a p q) (hwa : w * a = p) (haw : a * w = 1 - q) :
    pqGenInverse a p q = w * drazinInverse (a * w) := by
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [haw, hb.isIdempotentElem_right.one_sub.drazinInverse_eq_self, ← hb.mul_right_eq_one_sub,
    ← mul_assoc, hwa, hb.mul_idempotent_left]

/-- Combined formulas $a^{(1, 2)}_{p, q} = (w a)^\# w = w (a w)^\#$ for $w a = p$, $a w = 1 - q$. -/
theorem HasPQGenInverse.pqGenInverse_eq_drazinInverse_mul_and_mul_drazinInverse {a p q w : A}
    (ha : HasPQGenInverse a p q) (hwa : w * a = p) (haw : a * w = 1 - q) :
    pqGenInverse a p q = drazinInverse (w * a) * w ∧
      pqGenInverse a p q = w * drazinInverse (a * w) :=
  ⟨ha.pqGenInverse_eq_drazinInverse_mul hwa haw, ha.pqGenInverse_eq_mul_drazinInverse hwa haw⟩

/-- Algebraic update identity $a^{(1, 2)}_{p, q'} = a^{(1, 2)}_{p, q} + a^{(1, 2)}_{p, q} (a v)^\#
a (v - w) q$ for $w a = p = v a$, $a w = 1 - q$, and $a v = 1 - q'$. -/
theorem HasPQGenInverse.pqGenInverse_right_eq_add_drazinInverse_of_hasPQGenInverse
    {a p q q' w v : A} (ha : HasPQGenInverse a p q) (ha' : HasPQGenInverse a p q')
    (hwa : w * a = p) (hva : p = v * a) (haw : a * w = 1 - q) (hav : a * v = 1 - q') :
    pqGenInverse a p q' = pqGenInverse a p q +
      pqGenInverse a p q * drazinInverse (a * v) * a * (v - w) * q := by
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  have hb' := ha'.isPQGenInverse_pqGenInverse.isPQOuterInverse
  have hb_w := ha.pqGenInverse_eq_mul_drazinInverse hwa haw
  have hb'_v := ha'.pqGenInverse_eq_mul_drazinInverse hva.symm hav
  set b : A := pqGenInverse a p q; set b' : A := pqGenInverse a p q'
  have haw_grp : IsDrazinInverseOf (a * w) (drazinInverse (a * w)) 1 := by
    rcases ha.isGroupInvertible_mul_right haw with ⟨g, hg⟩; exact hg.eq_drazinInverse ▸ hg
  have haw_q : (a * w) * q = 0 := by
    rw [← hb.one_sub_mul_right, mul_sub, mul_one, hb_w, show (a * w) *
      (a * (w * drazinInverse (a * w))) = (a * w) * (a * w) * drazinInverse (a * w) by
        simp only [mul_assoc],
      (IsDrazinInverseOf.isOneFiveInverse_of_one haw_grp).sq_mul_eq_self, sub_self]
  have hav_id : drazinInverse (a * v) * (a * v) = a * b' := by
    rw [(commute_drazinInverse (a * v)).symm.eq, mul_assoc, ← hb'_v]
  have hb'q : b' * q = b' - b := by
    rw [← hb.one_sub_mul_right, mul_sub, mul_one, ← mul_assoc, hb'.mul_left, hb.mul_idempotent_left]
  rw [show b * drazinInverse (a * v) * a * (v - w) * q =
    b * (drazinInverse (a * v) * (a * v)) * q - b * drazinInverse (a * v) * ((a * w) * q) by
      rw [mul_sub (b * drazinInverse (a * v) * a) v w, sub_mul]; simp only [mul_assoc],
    hav_id, haw_q, mul_zero, sub_zero, ← mul_assoc b a b', hb.mul_left, hb'.mul_idempotent_left,
    hb'q, add_sub_cancel]

end PQGenGroupInverseRepresentation

/-! ### 5. Right-idempotent and joint-idempotent perturbations of $a^{(1, 2)}_{p, q}$ -/

/-- Existence of $a^{(1, 2)}_{p, q'}$ when $a^{(1, 2)}_{p, q}$ exists,
$\|q - q'\| < (2 + \kappa)^{-1}$, and $a = (1 - q') a$. -/
theorem HasPQGenInverse.hasPQGenInverse_of_norm_sub_right_lt {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (ha : HasPQGenInverse a p q) (hq' : IsIdempotentElem q')
    (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) (haq' : a = (1 - q') * a) :
    HasPQGenInverse a p q' := by
  have hb := ha.isPQGenInverse_pqGenInverse; have hp := hb.isPQOuterInverse.isIdempotentElem_left
  have ha'_out := ha.hasPQOuterInverse.hasPQLOuterInverse.hasPQLOuterInverse_of_norm_sub_right_lt
    (𝕜 := 𝕜) hp hb.isPQOuterInverse.isIdempotentElem_right hq' hnorm
  exact (ha'_out.isPQLOuterInverse_pqlOuterInverse.isPQGenInverse_of_mul_eq
    hp hq' hb.mul_idempotent_eq_self haq'.symm).hasPQGenInverse

/-- Absolute perturbation bound for $a^{(1, 2)}_{p, q'} - a^{(1, 2)}_{p, q}$ when
$a = (1 - q') a$. -/
theorem HasPQGenInverse.norm_pqGenInverse_sub_right_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (ha : HasPQGenInverse a p q) (hq' : IsIdempotentElem q')
    (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) (haq' : a = (1 - q') * a) :
    ‖pqGenInverse a p q' - pqGenInverse a p q‖ ≤ (1 + pqlConditionNumber a p q) * ‖q - q'‖ /
      (1 - pqlConditionNumber a p q * ‖q - q'‖) * ‖pqGenInverse a p q‖ := by
  have ha' := ha.hasPQGenInverse_of_norm_sub_right_lt (𝕜 := 𝕜) hq' hnorm haq'
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [ha.pqGenInverse_eq_pqlOuterInverse, ha'.pqGenInverse_eq_pqlOuterInverse]
  exact ha.hasPQOuterInverse.hasPQLOuterInverse.norm_pqlOuterInverse_sub_right_le (𝕜 := 𝕜)
    hb.isIdempotentElem_left hb.isIdempotentElem_right hq' hnorm

/-- Relative perturbation bound for $a^{(1, 2)}_{p, q'} - a^{(1, 2)}_{p, q}$ when
$a = (1 - q') a$. -/
theorem HasPQGenInverse.norm_pqGenInverse_sub_right_div_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (ha : HasPQGenInverse a p q) (hq' : IsIdempotentElem q')
    (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) (haq' : a = (1 - q') * a) :
    ‖pqGenInverse a p q' - pqGenInverse a p q‖ / ‖pqGenInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * ‖q - q'‖ / (1 - pqlConditionNumber a p q * ‖q - q'‖) := by
  have ha' := ha.hasPQGenInverse_of_norm_sub_right_lt (𝕜 := 𝕜) hq' hnorm haq'
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [ha.pqGenInverse_eq_pqlOuterInverse, ha'.pqGenInverse_eq_pqlOuterInverse]
  exact ha.hasPQOuterInverse.hasPQLOuterInverse.norm_pqlOuterInverse_sub_right_div_le (𝕜 := 𝕜)
    hb.isIdempotentElem_left hb.isIdempotentElem_right hq' hnorm

/-- Upper norm bound for $a^{(1, 2)}_{p, q'}$ when $\|q - q'\| < (2 + \kappa)^{-1}$ and
$a = (1 - q') a$. -/
theorem HasPQGenInverse.norm_pqGenInverse_right_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (ha : HasPQGenInverse a p q) (hq' : IsIdempotentElem q')
    (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) (haq' : a = (1 - q') * a) :
    ‖pqGenInverse a p q'‖ ≤ (1 + ‖q' - q‖) / (1 - pqlConditionNumber a p q * ‖q' - q‖) *
      ‖pqGenInverse a p q‖ := by
  have ha' := ha.hasPQGenInverse_of_norm_sub_right_lt (𝕜 := 𝕜) hq' hnorm haq'
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [ha.pqGenInverse_eq_pqlOuterInverse, ha'.pqGenInverse_eq_pqlOuterInverse]
  exact ha.hasPQOuterInverse.hasPQLOuterInverse.norm_pqlOuterInverse_right_le (𝕜 := 𝕜)
    hb.isIdempotentElem_left hb.isIdempotentElem_right hq' hnorm

/-- Combined right-idempotent perturbation bounds for $a^{(1, 2)}_{p, q'}$. -/
theorem HasPQGenInverse.perturbation_right {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (ha : HasPQGenInverse a p q) (hq' : IsIdempotentElem q')
    (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) (haq' : a = (1 - q') * a) :
    HasPQGenInverse a p q' ∧
      ‖pqGenInverse a p q' - pqGenInverse a p q‖ / ‖pqGenInverse a p q‖ ≤
        (1 + pqlConditionNumber a p q) * ‖q - q'‖ / (1 - pqlConditionNumber a p q * ‖q - q'‖) ∧
      ‖pqGenInverse a p q'‖ ≤
        (1 + ‖q' - q‖) / (1 - pqlConditionNumber a p q * ‖q' - q‖) * ‖pqGenInverse a p q‖ :=
  ⟨ha.hasPQGenInverse_of_norm_sub_right_lt (𝕜 := 𝕜) hq' hnorm haq',
    ha.norm_pqGenInverse_sub_right_div_le (𝕜 := 𝕜) hq' hnorm haq',
    ha.norm_pqGenInverse_right_le (𝕜 := 𝕜) hq' hnorm haq'⟩

/-- Perturbed formula $a^{(1, 2)}_{p, q'} = a^{(1, 2)}_{p, q} + a^{(1, 2)}_{p, q} (a v)^\# a (v - w)
q$ under $\|q - q'\| < (2 + \kappa)^{-1}$ and $a = (1 - q') a$. -/
theorem HasPQGenInverse.pqGenInverse_right_eq_add_drazinInverse {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' w v : A}
    (ha : HasPQGenInverse a p q) (hq' : IsIdempotentElem q')
    (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) (haq' : a = (1 - q') * a)
    (hwa : w * a = p) (hva : p = v * a) (haw : a * w = 1 - q) (hav : a * v = 1 - q') :
    pqGenInverse a p q' = pqGenInverse a p q +
      pqGenInverse a p q * drazinInverse (a * v) * a * (v - w) * q :=
  ha.pqGenInverse_right_eq_add_drazinInverse_of_hasPQGenInverse
    (ha.hasPQGenInverse_of_norm_sub_right_lt (𝕜 := 𝕜) hq' hnorm haq') hwa hva haw hav

/-- Existence of $a^{(1, 2)}_{p', q'}$ under joint perturbations $\|p - p'\| < (1 + \kappa)^{-2}$,
$\|q - q'\| < (3 + \kappa)^{-1}$, and compatibility $a p' = a = (1 - q') a$. -/
theorem HasPQGenInverse.hasPQGenInverse_of_norm_sub_both_lt {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (ha : HasPQGenInverse a p q) (hp' : IsIdempotentElem p') (hq' : IsIdempotentElem q')
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q))
    (hap' : a * p' = a) (haq' : a = (1 - q') * a) : HasPQGenInverse a p' q' := by
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  have ha'_out := ha.hasPQOuterInverse.hasPQLOuterInverse.hasPQLOuterInverse_of_norm_sub_both_lt
    (𝕜 := 𝕜) hb.isIdempotentElem_left hb.isIdempotentElem_right hp' hq' hp_norm hq_norm
  exact (ha'_out.isPQLOuterInverse_pqlOuterInverse.isPQGenInverse_of_mul_eq
    hp' hq' hap' haq'.symm).hasPQGenInverse

/-- Absolute error bound for $a^{(1, 2)}_{p', q'} - a^{(1, 2)}_{p, q}$ under joint perturbations. -/
theorem HasPQGenInverse.norm_pqGenInverse_sub_both_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (ha : HasPQGenInverse a p q) (hp' : IsIdempotentElem p') (hq' : IsIdempotentElem q')
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q))
    (hap' : a * p' = a) (haq' : a = (1 - q') * a) :
    ‖pqGenInverse a p' q' - pqGenInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * (‖p - p'‖ + ‖q - q'‖) /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) *
        ‖pqGenInverse a p q‖ := by
  have ha' := ha.hasPQGenInverse_of_norm_sub_both_lt (𝕜 := 𝕜) hp' hq' hp_norm hq_norm hap' haq'
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [ha.pqGenInverse_eq_pqlOuterInverse, ha'.pqGenInverse_eq_pqlOuterInverse]
  exact ha.hasPQOuterInverse.hasPQLOuterInverse.norm_pqlOuterInverse_sub_both_le (𝕜 := 𝕜)
    hb.isIdempotentElem_left hb.isIdempotentElem_right hp' hq' hp_norm hq_norm

/-- Relative error bound for $a^{(1, 2)}_{p', q'} - a^{(1, 2)}_{p, q}$ under joint perturbations. -/
theorem HasPQGenInverse.norm_pqGenInverse_sub_both_div_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (ha : HasPQGenInverse a p q) (hp' : IsIdempotentElem p') (hq' : IsIdempotentElem q')
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q))
    (hap' : a * p' = a) (haq' : a = (1 - q') * a) :
    ‖pqGenInverse a p' q' - pqGenInverse a p q‖ / ‖pqGenInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * (‖p - p'‖ + ‖q - q'‖) /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) := by
  have ha' := ha.hasPQGenInverse_of_norm_sub_both_lt (𝕜 := 𝕜) hp' hq' hp_norm hq_norm hap' haq'
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [ha.pqGenInverse_eq_pqlOuterInverse, ha'.pqGenInverse_eq_pqlOuterInverse]
  exact ha.hasPQOuterInverse.hasPQLOuterInverse.norm_pqlOuterInverse_sub_both_div_le (𝕜 := 𝕜)
    hb.isIdempotentElem_left hb.isIdempotentElem_right hp' hq' hp_norm hq_norm

/-- Upper norm bound for $a^{(1, 2)}_{p', q'}$ under joint perturbations. -/
theorem HasPQGenInverse.norm_pqGenInverse_both_le {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (ha : HasPQGenInverse a p q) (hp' : IsIdempotentElem p') (hq' : IsIdempotentElem q')
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q))
    (hap' : a * p' = a) (haq' : a = (1 - q') * a) :
    ‖pqGenInverse a p' q'‖ ≤ (1 + ‖q - q'‖) * ‖pqGenInverse a p q‖ /
      (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) := by
  have ha' := ha.hasPQGenInverse_of_norm_sub_both_lt (𝕜 := 𝕜) hp' hq' hp_norm hq_norm hap' haq'
  have hb := ha.isPQGenInverse_pqGenInverse.isPQOuterInverse
  rw [ha.pqGenInverse_eq_pqlOuterInverse, ha'.pqGenInverse_eq_pqlOuterInverse]
  exact ha.hasPQOuterInverse.hasPQLOuterInverse.norm_pqlOuterInverse_both_le (𝕜 := 𝕜)
    hb.isIdempotentElem_left hb.isIdempotentElem_right hp' hq' hp_norm hq_norm

/-- Combined joint-idempotent perturbation corollary for $a^{(1, 2)}_{p', q'}$. -/
theorem HasPQGenInverse.perturbation_both {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A]
    [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' q' : A}
    (ha : HasPQGenInverse a p q) (hp' : IsIdempotentElem p') (hq' : IsIdempotentElem q')
    (hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2)
    (hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q))
    (hap' : a * p' = a) (haq' : a = (1 - q') * a) :
    HasPQGenInverse a p' q' ∧
      ‖pqGenInverse a p' q' - pqGenInverse a p q‖ / ‖pqGenInverse a p q‖ ≤
        (1 + pqlConditionNumber a p q) * (‖p - p'‖ + ‖q - q'‖) /
          (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) ∧
      ‖pqGenInverse a p' q'‖ ≤ (1 + ‖q - q'‖) * ‖pqGenInverse a p q‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖ - pqlConditionNumber a p q * ‖q - q'‖) :=
  ⟨ha.hasPQGenInverse_of_norm_sub_both_lt (𝕜 := 𝕜) hp' hq' hp_norm hq_norm hap' haq',
    ha.norm_pqGenInverse_sub_both_div_le (𝕜 := 𝕜) hp' hq' hp_norm hq_norm hap' haq',
    ha.norm_pqGenInverse_both_le (𝕜 := 𝕜) hp' hq' hp_norm hq_norm hap' haq'⟩

/-! ### 6. Infinite-dimensional $\mathcal{B}(\ell^2(\mathbb{N}; \mathbb{C}))$ witnesses -/

section LpTwoWitnesses

private abbrev LpTwo : Type := lp (fun _ : ℕ ↦ ℂ) 2
private noncomputable def lpBasis (i : ℕ) : LpTwo := lp.single 2 i (1 : ℂ)
private noncomputable def lpUnit (i j : ℕ) : LpTwo →L[ℂ] LpTwo :=
  (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 j).smulRight (lpBasis i)

private lemma lpUnit_apply (i j : ℕ) (x : LpTwo) : lpUnit i j x = (x j) • lpBasis i := rfl
private lemma lpBasis_apply (i k : ℕ) : lpBasis i k = if k = i then 1 else 0 := by
  simp [lpBasis, Pi.single_apply]

private lemma nontrivial_lpTwo : Nontrivial LpTwo :=
  ⟨⟨0, lpBasis 0, fun h ↦ by simpa [lpBasis_apply] using congrArg (fun x : LpTwo ↦ x 0) h.symm⟩⟩

private lemma lpUnit_lpBasis (i j k : ℕ) :
    lpUnit i j (lpBasis k) = if j = k then lpBasis i else 0 := by
  rw [lpUnit_apply, lpBasis_apply]; split_ifs <;> simp

private lemma lpUnit_mul (i j k l : ℕ) :
    lpUnit i j * lpUnit k l = if j = k then lpUnit i l else 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change lpUnit i j (lpUnit k l x) = (if j = k then lpUnit i l else 0) x
  rw [lpUnit_apply k l x, map_smul, lpUnit_lpBasis]; split_ifs <;> simp [lpUnit_apply]

private lemma norm_lpBasis (i : ℕ) : ‖lpBasis i‖ = 1 := by simp [lpBasis]

private lemma norm_lpUnit (i j : ℕ) : ‖lpUnit i j‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [lpUnit_apply, norm_smul, norm_lpBasis, mul_one, one_mul]
    exact lp.norm_apply_le_norm (by norm_num) x j
  · have happ := (lpUnit i j).le_opNorm (lpBasis j)
    simp only [lpUnit_lpBasis, ↓reduceIte, norm_lpBasis, mul_one] at happ; exact happ

private lemma isIdempotentElem_lpUnit_add_smul {i j : ℕ} (hij : i ≠ j) (c : ℂ) :
    IsIdempotentElem (lpUnit i i + c • lpUnit j i) := by
  simp [IsIdempotentElem, mul_add, add_mul, lpUnit_mul, hij]

private lemma isIdempotentElem_lpUnit_add_smul_right {i j : ℕ} (hij : i ≠ j) (c : ℂ) :
    IsIdempotentElem (lpUnit i i + c • lpUnit i j) := by
  simp [IsIdempotentElem, mul_add, add_mul, lpUnit_mul, hij.symm]

private lemma lpUnit_ne_zero (i j : ℕ) : lpUnit i j ≠ 0 := fun h ↦ by
  have happ := congrArg (fun T : LpTwo →L[ℂ] LpTwo ↦ T (lpBasis j) i) h
  simp [lpUnit_lpBasis, lpBasis_apply] at happ

private lemma smul_lpUnit_ne_zero (c : ℂ) (hc : c ≠ 0) (i j : ℕ) : c • lpUnit i j ≠ 0 :=
  smul_ne_zero hc (lpUnit_ne_zero i j)

private lemma self_ne_add_smul_lpUnit (x : LpTwo →L[ℂ] LpTwo) (c : ℂ) (hc : c ≠ 0) (i j : ℕ) :
    x ≠ x + c • lpUnit i j := fun h ↦
  smul_lpUnit_ne_zero c hc i j (add_sub_cancel_left x (c • lpUnit i j) ▸ sub_eq_zero.mpr h.symm)

private lemma self_ne_sub_smul_lpUnit (x : LpTwo →L[ℂ] LpTwo) (c : ℂ) (hc : c ≠ 0) (i j : ℕ) :
    x ≠ x - c • lpUnit i j := fun h ↦
  smul_lpUnit_ne_zero c hc i j (sub_eq_self.mp h.symm)

/-- Non-vacuity witness on the infinite-dimensional noncommutative Banach algebra
$\mathcal{B}(\ell^2(\mathbb{N}; \mathbb{C}))$ jointly satisfying all hypotheses of the full
$(p, q, l)$-outer perturbation theorem with nontrivial $p, q$, distinct $p', q'$, nonzero
$\delta a$, and $a^{(l)}_{p, q}$ nonexistent. -/
theorem exists_nontrivial_joint_perturbation_lp_two :
    ∃ a δa p q p' q' : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ p ≠ p' ∧ q ≠ q' ∧ δa ≠ 0 ∧
        IsIdempotentElem p ∧ IsIdempotentElem q ∧ IsIdempotentElem p' ∧ IsIdempotentElem q' ∧
        HasPQLOuterInverse a p q ∧ ¬ HasPQLGenInverse a p q ∧
        ‖p - p'‖ < 1 / (pqlConditionNumber a p q + 1) ^ 2 ∧
        ‖q - q'‖ < 1 / (pqlConditionNumber a p q + 3) ∧
        ‖pqlOuterInverse a p q‖ * ‖δa‖ < 2 * pqlConditionNumber a p q /
          ((pqlConditionNumber a p q + 1) * (pqlConditionNumber a p q + 4)) ∧
        HasPQLOuterInverse (a + δa) p' q' := by
  have : Nontrivial LpTwo := nontrivial_lpTwo
  let a : LpTwo →L[ℂ] LpTwo := 1; let c : ℂ := 1 / 10; let d : ℂ := 1 / 20
  let p : LpTwo →L[ℂ] LpTwo := lpUnit 0 0; let q : LpTwo →L[ℂ] LpTwo := 1 - lpUnit 0 0
  let p' : LpTwo →L[ℂ] LpTwo := p + c • lpUnit 1 0; let q' : LpTwo →L[ℂ] LpTwo := q - c • lpUnit 0 1
  let δa : LpTwo →L[ℂ] LpTwo := d • lpUnit 0 0
  have hp : IsIdempotentElem p := by simp [IsIdempotentElem, p, lpUnit_mul]
  have hq : IsIdempotentElem q := hp.one_sub
  have hp' : IsIdempotentElem p' := isIdempotentElem_lpUnit_add_smul (by decide) c
  have hq' : IsIdempotentElem q' := by
    have h1q' : 1 - q' = lpUnit 0 0 + c • lpUnit 0 1 := by simp [q', q]; abel
    have hidem : IsIdempotentElem (1 - q') :=
      h1q' ▸ isIdempotentElem_lpUnit_add_smul_right (by decide) c
    simpa only [sub_sub_cancel] using hidem.one_sub
  have hp1 : p ≠ 1 := fun h ↦ by
    simpa [p, lpUnit_lpBasis, lpBasis_apply] using
      congrArg (fun T : LpTwo →L[ℂ] LpTwo ↦ T (lpBasis 1) 1) h
  have hq1 : q ≠ 1 := fun h ↦ lpUnit_ne_zero 0 0 (sub_eq_self.mp h)
  have hpq_b : IsPQOuterInverse a p q (lpUnit 0 0) :=
    isPQOuterInverse_iff.mpr ⟨by simp [a, lpUnit_mul], by simp [a, p], by simp [a, q]⟩
  have ha : HasPQLOuterInverse a p q := hpq_b.isPQLOuterInverse.hasPQLOuterInverse
  have hb_eq : pqlOuterInverse a p q = lpUnit 0 0 :=
    hpq_b.isPQLOuterInverse.eq_pqlOuterInverse.symm
  have hnot_gen : ¬ HasPQLGenInverse a p q := fun hgen ↦ by
    have hg_eq := hgen.pqlGenInverse_eq_pqlOuterInverse.trans hb_eq
    have hinner := hgen.isPQLGenInverse_pqlGenInverse.inner_eq
    rw [hg_eq, one_mul, mul_one] at hinner; exact hp1 hinner
  have hκ_eq : pqlConditionNumber a p q = 1 := by
    rw [pqlConditionNumber_def, hb_eq, norm_lpUnit]; simp [a]
  have hp_norm : ‖p - p'‖ < 1 / (pqlConditionNumber a p q + 1) ^ 2 := by
    rw [show p - p' = -(c • lpUnit 1 0) by simp [p'], norm_neg, norm_smul, norm_lpUnit, hκ_eq]
    norm_num [c]
  have hq_norm : ‖q - q'‖ < 1 / (pqlConditionNumber a p q + 3) := by
    rw [show q - q' = c • lpUnit 0 1 by simp [q'], norm_smul, norm_lpUnit, hκ_eq]; norm_num [c]
  have hδa_norm : ‖pqlOuterInverse a p q‖ * ‖δa‖ < 2 * pqlConditionNumber a p q /
      ((pqlConditionNumber a p q + 1) * (pqlConditionNumber a p q + 4)) := by
    rw [hb_eq, norm_lpUnit, show ‖δa‖ = ‖d‖ by simp [δa, norm_smul, norm_lpUnit], hκ_eq]
    norm_num [d]
  exact ⟨a, δa, p, q, p', q', lpUnit_ne_zero 0 0, hp1, sub_ne_zero.mpr hp1.symm, hq1,
    self_ne_add_smul_lpUnit p c (by norm_num [c]) 1 0,
    self_ne_sub_smul_lpUnit q c (by norm_num [c]) 0 1,
    smul_lpUnit_ne_zero d (by norm_num [d]) 0 0, hp, hq, hp', hq', ha, hnot_gen,
    hp_norm, hq_norm, hδa_norm,
    ha.hasPQLOuterInverse_add_of_norm_sub_all_lt (𝕜 := ℂ) hp hq hp' hq' hp_norm hq_norm hδa_norm⟩

/-- Non-vacuity witness on the infinite-dimensional noncommutative Banach algebra
$\mathcal{B}(\ell^2(\mathbb{N}; \mathbb{C}))$ jointly satisfying all hypotheses of the joint
$(p, q)$-generalized perturbation corollary for a nonzero non-unit operator $a$. -/
theorem exists_nontrivial_pqGenInverse_perturbation_lp_two :
    ∃ a p q p' q' : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      a ≠ 0 ∧ ¬ IsUnit a ∧ p ≠ p' ∧ q ≠ q' ∧
        IsIdempotentElem p' ∧ IsIdempotentElem q' ∧ HasPQGenInverse a p q ∧
        ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2 ∧
        ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q) ∧
        a * p' = a ∧ a = (1 - q') * a ∧ HasPQGenInverse a p' q' := by
  have : Nontrivial LpTwo := nontrivial_lpTwo
  let a : LpTwo →L[ℂ] LpTwo := lpUnit 0 0; let c : ℂ := 1 / 10
  let p : LpTwo →L[ℂ] LpTwo := lpUnit 0 0; let q : LpTwo →L[ℂ] LpTwo := 1 - lpUnit 0 0
  let p' : LpTwo →L[ℂ] LpTwo := p + c • lpUnit 1 0; let q' : LpTwo →L[ℂ] LpTwo := q - c • lpUnit 0 2
  have hp' : IsIdempotentElem p' := isIdempotentElem_lpUnit_add_smul (by decide) c
  have h1q' : 1 - q' = lpUnit 0 0 + c • lpUnit 0 2 := by simp [q', q]; abel
  have hq' : IsIdempotentElem q' := by
    have hidem : IsIdempotentElem (1 - q') :=
      h1q' ▸ isIdempotentElem_lpUnit_add_smul_right (by decide) c
    simpa only [sub_sub_cancel] using hidem.one_sub
  have hnot_unit : ¬ IsUnit a := by
    rintro ⟨u, hu⟩
    have hzero : (u : LpTwo →L[ℂ] LpTwo) * lpUnit 1 1 = 0 := by simp [hu, a, lpUnit_mul]
    exact lpUnit_ne_zero 1 1 (by calc
      lpUnit 1 1 = ↑u⁻¹ * ((u : LpTwo →L[ℂ] LpTwo) * lpUnit 1 1) := by simp
      _ = 0 := by rw [hzero, mul_zero])
  have hgen_b : IsPQGenInverse a p q (lpUnit 0 0) := isPQGenInverse_iff.mpr
    ⟨isPQOuterInverse_iff.mpr ⟨by simp [a, lpUnit_mul], by simp [a, p, lpUnit_mul],
      by simp [a, q, lpUnit_mul]⟩, by simp [a, lpUnit_mul]⟩
  have ha : HasPQGenInverse a p q := hgen_b.hasPQGenInverse
  have hb_eq : pqlOuterInverse a p q = lpUnit 0 0 :=
    hgen_b.isPQOuterInverse.isPQLOuterInverse.eq_pqlOuterInverse.symm
  have hκ_eq : pqlConditionNumber a p q = 1 := by
    rw [pqlConditionNumber_def, hb_eq, norm_lpUnit, one_mul]
  have hp_norm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2 := by
    rw [show p - p' = -(c • lpUnit 1 0) by simp [p'], norm_neg, norm_smul, norm_lpUnit, hκ_eq]
    norm_num [c]
  have hq_norm : ‖q - q'‖ < 1 / (3 + pqlConditionNumber a p q) := by
    rw [show q - q' = c • lpUnit 0 2 by simp [q'], norm_smul, norm_lpUnit, hκ_eq]; norm_num [c]
  have hap' : a * p' = a := by simp [a, p', p, mul_add, lpUnit_mul]
  have haq' : a = (1 - q') * a := by rw [h1q']; simp [a, add_mul, lpUnit_mul]
  exact ⟨a, p, q, p', q', lpUnit_ne_zero 0 0, hnot_unit,
    self_ne_add_smul_lpUnit p c (by norm_num [c]) 1 0,
    self_ne_sub_smul_lpUnit q c (by norm_num [c]) 0 2, hp', hq', ha, hp_norm, hq_norm, hap', haq',
    ha.hasPQGenInverse_of_norm_sub_both_lt (𝕜 := ℂ) hp' hq' hp_norm hq_norm hap' haq'⟩

end LpTwoWitnesses

end Ring

end Papers.arxiv_1301_4314
