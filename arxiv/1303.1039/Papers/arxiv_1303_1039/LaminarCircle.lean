module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.PlanarExtremal.OuterplanarMap

import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.Path.Arc

/-!
# Laminar Circle-Chord Outerplanarity Criterion

Constructs a topological planar drawing in `ℂ` (`isOuterplanar_of_laminarCircle`) for any graph
whose vertices inject into a cycle `0, ..., N - 1` (`3 ≤ N`) such that every non-cycle edge
forms a pairwise laminar chord family (any two non-cycle edges either span disjoint open index
intervals or one interval is contained in the other). Used to establish outerplanarity of both
the triangle graphs $T_{k,l,m}$ (`triangleGraph k l m`) and the triangular fans $TF_n$
(`triangularFan n`).

## Main declarations

- `IsCycleStep`, `isCycleStep_def`: consecutive steps along the `N`-vertex outer cycle.
- `isOuterplanar_of_laminarCircle`: outerplanarity criterion from a laminar circle-chord index.

## Source correspondence

Supports the outerplanarity claims in Sections 2 and 3 of
`article.tex` (`arXiv:1303.1039`, 2013-03-05).
-/

@[expose] public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Laminar Circle-Chord Outerplanarity Criterion -/

section LaminarCircle

open Complex Function Set

/-- Two vertex indices `i, j` on an `N`-vertex circle are consecutive cycle steps. -/
def IsCycleStep (N i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = N - 1 ∧ j = 0) ∨ (j = N - 1 ∧ i = 0)

/-- Definitional expansion of `IsCycleStep`. -/
lemma isCycleStep_def (N i j : ℕ) :
    IsCycleStep N i j ↔ i + 1 = j ∨ j + 1 = i ∨ (i = N - 1 ∧ j = 0) ∨ (j = N - 1 ∧ i = 0) :=
  Iff.rfl

private instance instDecidableIsCycleStep (N i j : ℕ) : Decidable (IsCycleStep N i j) := by
  dsimp [IsCycleStep]; infer_instance

private lemma isCycleStep_symm {N i j : ℕ} (h : IsCycleStep N i j) : IsCycleStep N j i := by
  rcases h with h | h | h | h <;> simp only [IsCycleStep] <;> tauto

private noncomputable def circleVert (N : ℕ) (r : ℝ) : ℂ :=
  (Circle.exp (2 * Real.pi * r / (N : ℝ)) : ℂ)

private lemma norm_circleVert (N : ℕ) (r : ℝ) : ‖circleVert N r‖ = 1 :=
  Circle.norm_coe _

private lemma circleVert_eq_zero_of_eq_N {N : ℕ} (hN : 0 < N) :
    circleVert N (N : ℝ) = circleVert N 0 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [circleVert, mul_zero, zero_div, mul_div_cancel_right₀ _ hN', Circle.exp_two_pi,
    Circle.exp_zero]

private lemma eq_of_circleVert_eq {N : ℕ} (hN : 0 < N) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁ ∧ r₁ < N) (hr₂ : 0 ≤ r₂ ∧ r₂ < N)
    (h : circleVert N r₁ = circleVert N r₂) : r₁ = r₂ := by
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have hr₁0 : 0 ≤ r₁ := hr₁.1
  have hr₂0 : 0 ≤ r₂ := hr₂.1
  have h1 : 2 * Real.pi * r₁ / (N : ℝ) ∈ Ico 0 (2 * Real.pi) :=
    ⟨by positivity, (div_lt_iff₀ hNr).mpr (by nlinarith [Real.pi_pos, hr₁.2])⟩
  have h2 : 2 * Real.pi * r₂ / (N : ℝ) ∈ Ico 0 (2 * Real.pi) :=
    ⟨by positivity, (div_lt_iff₀ hNr).mpr (by nlinarith [Real.pi_pos, hr₂.2])⟩
  have heq := Circle.exp_injOn_Ico (by linarith [Real.pi_pos]) h1 h2 (Subtype.ext h)
  exact mul_left_cancel₀ (by positivity) ((div_left_inj₀ hNr.ne').mp heq)

private noncomputable def circleStepArc (N s : ℕ) (hN : 0 < N) :
    _root_.Path (circleVert N s) (if s + 1 = N then circleVert N 0 else circleVert N (s + 1)) where
  toFun t := circleVert N ((s : ℝ) + (t : ℝ))
  continuous_toFun := by unfold circleVert; fun_prop
  source' := by simp [circleVert]
  target' := by
    dsimp; split_ifs with hsN
    · have hsR : (s : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsN
      rw [hsR]; exact circleVert_eq_zero_of_eq_N hN
    · rfl

private lemma norm_circleStepArc (N s : ℕ) (hN : 0 < N) (t : unitInterval) :
    ‖circleStepArc N s hN t‖ = 1 :=
  norm_circleVert _ _

private lemma injective_circleParam {N p q : ℕ} (hpq : p < q) (hspan : q - p < N) :
    Injective (fun t : unitInterval ↦ circleVert N ((1 - (t : ℝ)) * p + (t : ℝ) * q)) := by
  intro s t hst
  have hNpos : 0 < N := by omega
  have hN : (0 : ℝ) < (N : ℝ) := by positivity
  set a := 2 * Real.pi * (p : ℝ) / (N : ℝ)
  set b := 2 * Real.pi * (q : ℝ) / (N : ℝ)
  have hba : b - a < 2 * Real.pi := by
    have hqp : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hpq.le
    have hdiff : b - a = 2 * Real.pi * ((q - p : ℕ) : ℝ) / (N : ℝ) := by
      dsimp [a, b]; rw [hqp]; ring
    rw [hdiff, div_lt_iff₀ hN]
    have hlt : ((q - p : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hspan
    nlinarith [Real.pi_pos]
  have hmem : ∀ u : unitInterval,
      2 * Real.pi * ((1 - (u : ℝ)) * p + (u : ℝ) * q) / (N : ℝ) ∈ Icc a b := fun u ↦ by
    have hpqR : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq.le
    refine ⟨div_le_div_of_nonneg_right ?_ hN.le, div_le_div_of_nonneg_right ?_ hN.le⟩
    · have : (p : ℝ) ≤ (1 - (u : ℝ)) * p + (u : ℝ) * q := by nlinarith [u.2.1]
      nlinarith [Real.pi_pos]
    · have : (1 - (u : ℝ)) * p + (u : ℝ) * q ≤ (q : ℝ) := by nlinarith [u.2.2]
      nlinarith [Real.pi_pos]
  have heq := Circle.exp_injOn_Icc hba (hmem s) (hmem t) (Subtype.ext hst)
  have hlin : (1 - (s : ℝ)) * p + (s : ℝ) * q = (1 - (t : ℝ)) * p + (t : ℝ) * q :=
    mul_left_cancel₀ (by positivity) ((div_left_inj₀ hN.ne').mp heq)
  have hpq_lt : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  exact Subtype.ext (by nlinarith)

private lemma injective_circleStepArc {N s : ℕ} (hN : 3 ≤ N) :
    Injective (circleStepArc N s (by omega)) := by
  have h := injective_circleParam (N := N) (p := s) (q := s + 1) (by omega) (by omega)
  intro u v huv
  apply h
  dsimp [circleStepArc] at huv
  convert huv using 2 <;> (push_cast; ring)

private noncomputable def laminarOuterChord (N p q : ℕ) :
    _root_.Path (circleVert N p) (circleVert N q) where
  toFun t := ((1 + ((q - p : ℕ) : ℝ) ^ 2 * (t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) *
    circleVert N ((1 - (t : ℝ)) * p + (t : ℝ) * q)
  continuous_toFun := by unfold circleVert; fun_prop
  source' := by simp [circleVert]
  target' := by simp [circleVert]

private lemma norm_laminarOuterChord {N p q : ℕ} (t : unitInterval) :
    ‖laminarOuterChord N p q t‖ = 1 + ((q - p : ℕ) : ℝ) ^ 2 * (t : ℝ) * (1 - (t : ℝ)) := by
  have hsq : (0 : ℝ) ≤ ((q - p : ℕ) : ℝ) ^ 2 * (t : ℝ) * (1 - (t : ℝ)) := by
    rw [mul_assoc]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))
  have hpos : 0 < 1 + ((q - p : ℕ) : ℝ) ^ 2 * (t : ℝ) * (1 - (t : ℝ)) := by linarith
  dsimp [laminarOuterChord]
  rw [norm_mul, Complex.norm_real, norm_circleVert, mul_one, Real.norm_of_nonneg hpos.le]

private lemma one_lt_norm_laminarOuterChord {N p q : ℕ} (hpq : p < q)
    {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    1 < ‖laminarOuterChord N p q t‖ := by
  rw [norm_laminarOuterChord]
  have hba : (0 : ℝ) < ((q - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - p)
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (0 : ℝ) < 1 - (t : ℝ) := sub_pos.mpr ht.2
  have hpos : (0 : ℝ) < ((q - p : ℕ) : ℝ) ^ 2 * (t : ℝ) * (1 - (t : ℝ)) := by positivity
  linarith

private lemma injective_laminarOuterChord {N p q : ℕ} (hpq : p < q) (hspan : q - p < N) :
    Injective (laminarOuterChord N p q) := by
  intro s t hst
  have hsq : (0 : ℝ) ≤ ((q - p : ℕ) : ℝ) ^ 2 * (s : ℝ) * (1 - (s : ℝ)) := by
    rw [mul_assoc]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2))
  have hpos_s : 0 < 1 + ((q - p : ℕ) : ℝ) ^ 2 * (s : ℝ) * (1 - (s : ℝ)) := by linarith
  have hnorm : ‖laminarOuterChord N p q s‖ = ‖laminarOuterChord N p q t‖ := congrArg norm hst
  rw [norm_laminarOuterChord, norm_laminarOuterChord] at hnorm
  dsimp [laminarOuterChord] at hst
  have hcoeff : ((1 + ((q - p : ℕ) : ℝ) ^ 2 * (s : ℝ) * (1 - (s : ℝ)) : ℝ) : ℂ) =
      ((1 + ((q - p : ℕ) : ℝ) ^ 2 * (t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) :=
    congrArg Complex.ofReal hnorm
  have hne : ((1 + ((q - p : ℕ) : ℝ) ^ 2 * (s : ℝ) * (1 - (s : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos_s.ne'
  exact injective_circleParam hpq hspan (mul_left_cancel₀ hne (hst.trans (by rw [← hcoeff])))

private lemma mem_spoke_Ioo_iff {N r : ℕ} {z : ℂ} :
    z ∈ _root_.Path.segment (0 : ℂ) (circleVert N r) '' Ioo (0 : unitInterval) 1 →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ z = ρ • circleVert N r ∧ ‖z‖ = ρ := by
  rintro ⟨t, ht, rfl⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  refine ⟨(t : ℝ), ht0, ht1, ?_, ?_⟩
  · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add]
  · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add,
      norm_smul, Real.norm_of_nonneg (le_of_lt ht0), norm_circleVert, mul_one]

private lemma image_Ioo_symm_of_inj {x y : ℂ} {α : _root_.Path x y} (hα : Injective α) :
    α.symm '' Ioo (0 : unitInterval) 1 = α '' Ioo (0 : unitInterval) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo ((_root_.Path.injective_symm_iff α).mpr hα),
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα, _root_.Path.symm_range, pair_comm]

private lemma prod_strict_mono_contra {a₁ b₁ a₂ b₂ α : ℝ} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁)
    (hne : a₁ < a₂ ∨ b₂ < b₁) (hα2 : a₂ < α ∧ α < b₂)
    (heq : (α - a₁) * (b₁ - α) = (α - a₂) * (b₂ - α)) : False := by
  have hdiff : (α - a₁) * (b₁ - α) - (α - a₂) * (b₂ - α) =
      (a₂ - a₁) * (b₁ - α) + (α - a₂) * (b₁ - b₂) := by ring
  have hzero : (a₂ - a₁) * (b₁ - α) + (α - a₂) * (b₁ - b₂) = 0 := by linarith
  have hαa₂ : 0 < α - a₂ := by linarith
  have hb₁α : 0 < b₁ - α := by linarith
  have ha₂a₁ : 0 ≤ a₂ - a₁ := by linarith
  have hb₁b₂ : 0 ≤ b₁ - b₂ := by linarith
  rcases hne with ha' | hb'
  · have ht1 : 0 < (a₂ - a₁) * (b₁ - α) := mul_pos (by linarith) hb₁α
    have ht2 : 0 ≤ (α - a₂) * (b₁ - b₂) := mul_nonneg hαa₂.le hb₁b₂
    linarith
  · have ht1 : 0 ≤ (a₂ - a₁) * (b₁ - α) := mul_nonneg ha₂a₁ hb₁α.le
    have ht2 : 0 < (α - a₂) * (b₁ - b₂) := mul_pos hαa₂ (by linarith)
    linarith

private noncomputable def circleEdgePath (N p q : ℕ) (hN : 3 ≤ N)
    (hp : p < N) (hq : q < N) : _root_.Path (circleVert N p) (circleVert N q) :=
  if hcs : IsCycleStep N p q then
    if hfwd : p + 1 = q ∨ (p = N - 1 ∧ q = 0) then
      (circleStepArc N p (by omega)).cast rfl (by
        split_ifs with hN'
        · rcases hfwd with h1 | ⟨_, h2⟩
          · omega
          · rw [h2]; push_cast; rfl
        · rcases hfwd with h1 | ⟨h1, _⟩
          · rw [← h1]; push_cast; rfl
          · omega)
    else
      ((circleStepArc N q (by omega)).cast rfl (by
        have hrev : q + 1 = p ∨ (q = N - 1 ∧ p = 0) := by
          rcases hcs with h1 | h1 | h1 | h1
          · exact (hfwd (Or.inl h1)).elim
          · exact Or.inl h1
          · exact (hfwd (Or.inr h1)).elim
          · exact Or.inr h1
        split_ifs with hN'
        · rcases hrev with h1 | ⟨_, h2⟩
          · omega
          · rw [h2]; push_cast; rfl
        · rcases hrev with h1 | ⟨h1, _⟩
          · rw [← h1]; push_cast; rfl
          · omega)).symm
  else
    if hlt : p < q then
      laminarOuterChord N p q
    else
      (laminarOuterChord N q p).symm

private lemma circleEdgePath_class {N p q : ℕ} (hN : 3 ≤ N) (hp : p < N) (hq : q < N)
    (hne : p ≠ q) :
    Injective (circleEdgePath N p q hN hp hq) ∧
      ((∃ s : ℕ, s < N ∧ s(p, q) = s(s, (s + 1) % N) ∧
          circleEdgePath N p q hN hp hq '' Ioo (0 : unitInterval) 1 =
            circleStepArc N s (by omega) '' Ioo (0 : unitInterval) 1) ∨
        (¬ IsCycleStep N p q ∧
          ((p < q ∧ circleEdgePath N p q hN hp hq '' Ioo (0 : unitInterval) 1 =
              laminarOuterChord N p q '' Ioo (0 : unitInterval) 1) ∨
            (q < p ∧ circleEdgePath N p q hN hp hq '' Ioo (0 : unitInterval) 1 =
              laminarOuterChord N q p '' Ioo (0 : unitInterval) 1)))) := by
  dsimp only [circleEdgePath]
  by_cases hcs : IsCycleStep N p q
  · simp only [hcs, ↓reduceDIte]
    by_cases hfwd : p + 1 = q ∨ (p = N - 1 ∧ q = 0)
    · simp only [hfwd, ↓reduceDIte]
      refine ⟨injective_circleStepArc hN, Or.inl ⟨p, hp, ?_, rfl⟩⟩
      rcases hfwd with h1 | ⟨h1, h2⟩
      · have hlt : p + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt, h1]
      · rw [h1, h2, show N - 1 + 1 = N by omega, Nat.mod_self]
    · simp only [hfwd, ↓reduceDIte]
      have hrev : q + 1 = p ∨ (q = N - 1 ∧ p = 0) := by
        rcases hcs with h1 | h1 | h1 | h1
        · exact (hfwd (Or.inl h1)).elim
        · exact Or.inl h1
        · exact (hfwd (Or.inr h1)).elim
        · exact Or.inr h1
      refine ⟨(_root_.Path.injective_symm_iff _).mpr (injective_circleStepArc hN),
        Or.inl ⟨q, hq, ?_, image_Ioo_symm_of_inj (injective_circleStepArc hN)⟩⟩
      rcases hrev with h1 | ⟨h1, h2⟩
      · have hlt : q + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt, h1, Sym2.eq_swap]
      · rw [h1, h2, show N - 1 + 1 = N by omega, Nat.mod_self, Sym2.eq_swap]
  · simp only [hcs, ↓reduceDIte]
    by_cases hlt : p < q
    · simp only [hlt]
      exact ⟨injective_laminarOuterChord (N := N) hlt (by omega),
        Or.inr ⟨not_false, Or.inl ⟨trivial, rfl⟩⟩⟩
    · simp only [hlt]
      have hlt' : q < p := by omega
      exact ⟨(_root_.Path.injective_symm_iff _).mpr
          (injective_laminarOuterChord (N := N) hlt' (by omega)),
        Or.inr ⟨not_false, Or.inr
          ⟨hlt', image_Ioo_symm_of_inj (injective_laminarOuterChord (N := N) hlt' (by omega))⟩⟩⟩

/-- A finite or countable graph whose vertices inject into `Fin N` (`3 ≤ N`) such that every
non-cycle edge forms a laminar chord family (any two non-cycle edges either have disjoint open
index intervals or one contains the other) is outerplanar. -/
theorem isOuterplanar_of_laminarCircle {V : Type*} {G : SimpleGraph V} {N : ℕ} (hN : 3 ≤ N)
    (idx : V → ℕ) (hidx_lt : ∀ v : V, idx v < N) (hidx_inj : Injective idx)
    (hlaminar : ∀ ⦃a₁ b₁ a₂ b₂ : V⦄, G.Adj a₁ b₁ → G.Adj a₂ b₂ →
      s(a₁, b₁) ≠ s(a₂, b₂) → ¬ IsCycleStep N (idx a₁) (idx b₁) →
      ¬ IsCycleStep N (idx a₂) (idx b₂) →
      max (idx a₁) (idx b₁) ≤ min (idx a₂) (idx b₂) ∨
      max (idx a₂) (idx b₂) ≤ min (idx a₁) (idx b₁) ∨
      (min (idx a₁) (idx b₁) ≤ min (idx a₂) (idx b₂) ∧
        max (idx a₂) (idx b₂) ≤ max (idx a₁) (idx b₁)) ∨
      (min (idx a₂) (idx b₂) ≤ min (idx a₁) (idx b₁) ∧
        max (idx a₁) (idx b₁) ≤ max (idx a₂) (idx b₂))) :
    G.IsOuterplanar := by
  rw [isOuterplanar_iff]
  let ν : Unit ⊕ V → ℂ := Sum.elim (fun _ ↦ 0) (fun v ↦ circleVert N (idx v))
  have hν : Injective ν := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exfalso; have hn := congrArg norm h
      simp only [ν, Sum.elim_inl, Sum.elim_inr, norm_zero, norm_circleVert] at hn; norm_num at hn
    · exfalso; have hn := congrArg norm h
      simp only [ν, Sum.elim_inl, Sum.elim_inr, norm_zero, norm_circleVert] at hn; norm_num at hn
    · exact congrArg Sum.inr (hidx_inj (Nat.cast_injective
        (eq_of_circleVert_eq (by omega) ⟨Nat.cast_nonneg _, by exact_mod_cast hidx_lt a⟩
          ⟨Nat.cast_nonneg _, by exact_mod_cast hidx_lt b⟩ h)))
  let γ : ∀ ⦃x y : Unit ⊕ V⦄, ((⊤ : SimpleGraph Unit).join G).Adj x y →
      _root_.Path (ν x) (ν y) := fun x y hadj ↦
    match x, y with
    | .inl _, .inl _ => ((join_adj_inl.mp hadj).ne (Subsingleton.elim _ _)).elim
    | .inl _, .inr v => _root_.Path.segment 0 (circleVert N (idx v))
    | .inr v, .inl _ => _root_.Path.segment (circleVert N (idx v)) 0
    | .inr a, .inr b => circleEdgePath N (idx a) (idx b) hN (hidx_lt a) (hidx_lt b)
  have hγ_class : ∀ ⦃x y : Unit ⊕ V⦄ (hadj : ((⊤ : SimpleGraph Unit).join G).Adj x y),
      Injective (γ hadj) ∧
        ((∃ v : V, s(x, y) = s(.inl (), .inr v) ∧
            γ hadj '' Ioo (0 : unitInterval) 1 =
              _root_.Path.segment (0 : ℂ) (circleVert N (idx v)) '' Ioo (0 : unitInterval) 1) ∨
          (∃ (a b : V) (s : ℕ), s < N ∧ s(x, y) = s(.inr a, .inr b) ∧
            s(idx a, idx b) = s(s, (s + 1) % N) ∧
            γ hadj '' Ioo (0 : unitInterval) 1 =
              circleStepArc N s (by omega) '' Ioo (0 : unitInterval) 1) ∨
          (∃ (a b : V) (hab : G.Adj a b), ¬ IsCycleStep N (idx a) (idx b) ∧
            s(x, y) = s(.inr a, .inr b) ∧ idx a < idx b ∧
            γ hadj '' Ioo (0 : unitInterval) 1 =
              laminarOuterChord N (idx a) (idx b) '' Ioo (0 : unitInterval) 1)) := by
    intro x y hadj
    rcases x with u | a <;> rcases y with w | b
    · exact ((join_adj_inl.mp hadj).ne (Subsingleton.elim u w)).elim
    · cases u
      have hne : (0 : ℂ) ≠ circleVert N (idx b) := fun h ↦ by
        have hn := congrArg norm h
        simp only [norm_zero, norm_circleVert] at hn; norm_num at hn
      exact ⟨_root_.Path.segment_injective_of_ne hne, Or.inl ⟨b, rfl, rfl⟩⟩
    · cases w
      have hne : circleVert N (idx a) ≠ 0 := fun h ↦ by
        have hn := congrArg norm h
        simp only [norm_zero, norm_circleVert] at hn; norm_num at hn
      refine ⟨_root_.Path.segment_injective_of_ne hne, Or.inl ⟨a, Sym2.eq_swap, ?_⟩⟩
      dsimp [γ]; rw [← _root_.Path.segment_symm (0 : ℂ)]
      exact image_Ioo_symm_of_inj (_root_.Path.segment_injective_of_ne hne.symm)
    · have hadjG : G.Adj a b := (join_adj_inr.mp hadj)
      have hne_idx : idx a ≠ idx b := fun h ↦ hadjG.ne (hidx_inj h)
      obtain ⟨hinj, hcls⟩ := circleEdgePath_class hN (hidx_lt a) (hidx_lt b) hne_idx
      refine ⟨hinj, ?_⟩
      rcases hcls with ⟨s, hs, hstep, himg⟩ | ⟨hncs, ⟨hlt, himg⟩ | ⟨hlt, himg⟩⟩
      · exact Or.inr (Or.inl ⟨a, b, s, hs, rfl, hstep, himg⟩)
      · exact Or.inr (Or.inr ⟨a, b, hadjG, hncs, rfl, hlt, himg⟩)
      · exact Or.inr (Or.inr ⟨b, a, hadjG.symm, fun h ↦ hncs (isCycleStep_symm h),
          Sym2.eq_swap, hlt, himg⟩)
  refine SimpleGraph.IsPlanarDrawing.of_unsymmetrized hν γ (fun _ _ h ↦ (hγ_class h).1) ?_ ?_
  · intro x y h w hz
    rcases (hγ_class h).2 with ⟨v, _, hioo⟩ | ⟨a, b, s, hsN, _, _, hioo⟩ |
        ⟨a, b, _, _, _, hab_lt, hioo⟩
    · rw [hioo] at hz
      obtain ⟨_, hr0, hr1, _, hnorm⟩ := mem_spoke_Ioo_iff hz
      rcases w with _ | u
      · simp only [ν, Sum.elim_inl, norm_zero] at hnorm; linarith
      · simp only [ν, Sum.elim_inr, norm_circleVert] at hnorm; linarith
    · rw [hioo] at hz
      obtain ⟨t, ht, htz⟩ := hz
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      have hnorm : ‖circleStepArc N s (by omega) t‖ = 1 := norm_circleStepArc N s (by omega) t
      rw [htz] at hnorm
      rcases w with _ | u
      · simp only [ν, Sum.elim_inl, norm_zero] at hnorm; norm_num at hnorm
      · have hsN' : (s : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hsN
        have heq := eq_of_circleVert_eq (by omega)
          ⟨by nlinarith, by nlinarith⟩
          ⟨Nat.cast_nonneg _, by exact_mod_cast hidx_lt u⟩ htz
        have hlt_s : (s : ℝ) < (idx u : ℝ) := by linarith
        have hlt_s1 : (idx u : ℝ) < (s : ℝ) + 1 := by linarith
        have : s < idx u := by exact_mod_cast hlt_s
        have : idx u < s + 1 := by exact_mod_cast hlt_s1
        omega
    · rw [hioo] at hz
      obtain ⟨t, ht, htz⟩ := hz
      have hgt1 := one_lt_norm_laminarOuterChord (N := N) hab_lt ht
      have hnorm := congrArg norm htz
      rcases w with _ | u
      · simp only [ν, Sum.elim_inl, norm_zero] at hnorm; linarith
      · simp only [ν, Sum.elim_inr, norm_circleVert] at hnorm; linarith
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases (hγ_class h₁).2 with ⟨v₁, he₁, hioo₁⟩ | ⟨a₁, b₁, s₁, hs₁, he₁, hstep₁, hioo₁⟩ |
        ⟨a₁, b₁, hadj₁, hncs₁, he₁, hlt₁, hioo₁⟩ <;>
      rcases (hγ_class h₂).2 with ⟨v₂, he₂, hioo₂⟩ | ⟨a₂, b₂, s₂, hs₂, he₂, hstep₂, hioo₂⟩ |
        ⟨a₂, b₂, hadj₂, hncs₂, he₂, hlt₂, hioo₂⟩
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨r₁, hr₁, _, hz_eq₁, hn₁⟩ := mem_spoke_Ioo_iff hz₁
      obtain ⟨r₂, _, _, hz_eq₂, hn₂⟩ := mem_spoke_Ioo_iff hz₂
      have hr_eq : r₁ = r₂ := hn₁.symm.trans hn₂
      have hv_eq : circleVert N (idx v₁) = circleVert N (idx v₂) :=
        smul_right_injective ℂ hr₁.ne' (hz_eq₁.symm.trans (hr_eq ▸ hz_eq₂))
      have hv : v₁ = v₂ := hidx_inj (Nat.cast_injective
        (eq_of_circleVert_eq (by omega) ⟨Nat.cast_nonneg _, by exact_mod_cast hidx_lt v₁⟩
          ⟨Nat.cast_nonneg _, by exact_mod_cast hidx_lt v₂⟩ hv_eq))
      exact hne (he₁.trans (hv ▸ he₂.symm))
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨_, _, hr₁, _, hn₁⟩ := mem_spoke_Ioo_iff hz₁
      obtain ⟨t₂, _, rfl⟩ := hz₂
      rw [norm_circleStepArc] at hn₁; linarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨_, _, hr₁, _, hn₁⟩ := mem_spoke_Ioo_iff hz₁
      obtain ⟨t₂, ht₂, rfl⟩ := hz₂
      have hgt1 := one_lt_norm_laminarOuterChord (N := N) hlt₂ ht₂
      linarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨t₁, _, rfl⟩ := hz₁
      obtain ⟨_, _, hr₂, _, hn₂⟩ := mem_spoke_Ioo_iff hz₂
      rw [norm_circleStepArc] at hn₂; linarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨t₁, ht₁, htz₁⟩ := hz₁
      obtain ⟨t₂, ht₂, htz₂⟩ := hz₂
      have ht₁0 : (0 : ℝ) < (t₁ : ℝ) := ht₁.1
      have ht₁1 : (t₁ : ℝ) < 1 := ht₁.2
      have ht₂0 : (0 : ℝ) < (t₂ : ℝ) := ht₂.1
      have ht₂1 : (t₂ : ℝ) < 1 := ht₂.2
      have hsN₁ : (s₁ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hs₁
      have hsN₂ : (s₂ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hs₂
      have heq := eq_of_circleVert_eq (by omega)
        ⟨by nlinarith, by nlinarith⟩
        ⟨by nlinarith, by nlinarith⟩
        (htz₁.trans htz₂.symm)
      have hs_eq : s₁ = s₂ := by
        have hlt1 : (s₁ : ℝ) < (s₂ : ℝ) + 1 := by linarith
        have hlt2 : (s₂ : ℝ) < (s₁ : ℝ) + 1 := by linarith
        have hs12 : s₁ < s₂ + 1 := by exact_mod_cast hlt1
        have hs21 : s₂ < s₁ + 1 := by exact_mod_cast hlt2
        omega
      have hsym : s(idx a₁, idx b₁) = s(idx a₂, idx b₂) :=
        hstep₁.trans (hs_eq ▸ hstep₂.symm)
      rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hne (he₁.trans (by rw [hidx_inj ha, hidx_inj hb, he₂]))
      · exact hne (he₁.trans (by rw [hidx_inj ha, hidx_inj hb, Sym2.eq_swap, he₂]))
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨t₁, _, rfl⟩ := hz₁
      obtain ⟨t₂, ht₂, htz₂⟩ := hz₂
      have hgt1 := one_lt_norm_laminarOuterChord (N := N) hlt₂ ht₂
      have hnorm := congrArg norm htz₂
      rw [norm_circleStepArc] at hnorm
      linarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨t₁, ht₁, rfl⟩ := hz₁
      obtain ⟨_, _, hr₂, _, hn₂⟩ := mem_spoke_Ioo_iff hz₂
      have hgt1 := one_lt_norm_laminarOuterChord (N := N) hlt₁ ht₁
      linarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨t₁, ht₁, htz₁⟩ := hz₁
      obtain ⟨t₂, _, rfl⟩ := hz₂
      have hgt1 := one_lt_norm_laminarOuterChord (N := N) hlt₁ ht₁
      have hnorm := congrArg norm htz₁
      rw [norm_circleStepArc] at hnorm
      linarith
    · rw [hioo₁] at hz₁; rw [hioo₂] at hz₂
      obtain ⟨t₁, ht₁, htz₁⟩ := hz₁
      obtain ⟨t₂, ht₂, htz₂⟩ := hz₂
      have hne_ab : s(a₁, b₁) ≠ s(a₂, b₂) := fun h ↦
        hne (he₁.trans ((congrArg (Sym2.map Sum.inr) h).trans he₂.symm))
      have hnorm_raw : ‖laminarOuterChord N (idx a₁) (idx b₁) t₁‖ =
          ‖laminarOuterChord N (idx a₂) (idx b₂) t₂‖ := congrArg norm (htz₁.trans htz₂.symm)
      have hnorm := hnorm_raw
      rw [norm_laminarOuterChord, norm_laminarOuterChord] at hnorm
      set α₁ : ℝ := (1 - (t₁ : ℝ)) * idx a₁ + (t₁ : ℝ) * idx b₁
      set α₂ : ℝ := (1 - (t₂ : ℝ)) * idx a₂ + (t₂ : ℝ) * idx b₂
      have ha₁_lt : (idx a₁ : ℝ) < (idx b₁ : ℝ) := by exact_mod_cast hlt₁
      have ha₂_lt : (idx a₂ : ℝ) < (idx b₂ : ℝ) := by exact_mod_cast hlt₂
      have ht₁0 : (0 : ℝ) < (t₁ : ℝ) := ht₁.1
      have ht₁1 : (t₁ : ℝ) < 1 := ht₁.2
      have ht₂0 : (0 : ℝ) < (t₂ : ℝ) := ht₂.1
      have ht₂1 : (t₂ : ℝ) < 1 := ht₂.2
      have hα₁_mem : (idx a₁ : ℝ) < α₁ ∧ α₁ < (idx b₁ : ℝ) := ⟨by nlinarith, by nlinarith⟩
      have hα₂_mem : (idx a₂ : ℝ) < α₂ ∧ α₂ < (idx b₂ : ℝ) := ⟨by nlinarith, by nlinarith⟩
      have hcv : circleVert N α₁ = circleVert N α₂ := by
        have hpos1 : (0 : ℝ) < ‖laminarOuterChord N (idx a₁) (idx b₁) t₁‖ :=
          lt_trans zero_lt_one (one_lt_norm_laminarOuterChord (N := N) hlt₁ ht₁)
        have hcoe : ((‖laminarOuterChord N (idx a₁) (idx b₁) t₁‖ : ℝ) : ℂ) =
            ((‖laminarOuterChord N (idx a₂) (idx b₂) t₂‖ : ℝ) : ℂ) :=
          congrArg Complex.ofReal hnorm_raw
        have hneC : ((‖laminarOuterChord N (idx a₁) (idx b₁) t₁‖ : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast hpos1.ne'
        have hz_eq : ((‖laminarOuterChord N (idx a₁) (idx b₁) t₁‖ : ℝ) : ℂ) * circleVert N α₁ =
            ((‖laminarOuterChord N (idx a₂) (idx b₂) t₂‖ : ℝ) : ℂ) * circleVert N α₂ := by
          rw [norm_laminarOuterChord, norm_laminarOuterChord]; exact htz₁.trans htz₂.symm
        exact mul_left_cancel₀ hneC (hz_eq.trans (by rw [← hcoe]))
      have hα_eq : α₁ = α₂ := eq_of_circleVert_eq (by omega)
        ⟨le_trans (Nat.cast_nonneg _) hα₁_mem.1.le,
          lt_of_lt_of_le hα₁_mem.2 (by exact_mod_cast (hidx_lt b₁).le)⟩
        ⟨le_trans (Nat.cast_nonneg _) hα₂_mem.1.le,
          lt_of_lt_of_le hα₂_mem.2 (by exact_mod_cast (hidx_lt b₂).le)⟩ hcv
      have hid₁ : ((idx b₁ - idx a₁ : ℕ) : ℝ) ^ 2 * (t₁ : ℝ) * (1 - (t₁ : ℝ)) =
          (α₁ - idx a₁) * (idx b₁ - α₁) := by
        rw [Nat.cast_sub hlt₁.le]; dsimp [α₁]; ring
      have hid₂ : ((idx b₂ - idx a₂ : ℕ) : ℝ) ^ 2 * (t₂ : ℝ) * (1 - (t₂ : ℝ)) =
          (α₂ - idx a₂) * (idx b₂ - α₂) := by
        rw [Nat.cast_sub hlt₂.le]; dsimp [α₂]; ring
      rw [hid₁, hid₂, ← hα_eq] at hnorm
      have hprod : (α₁ - idx a₁) * (idx b₁ - α₁) = (α₁ - idx a₂) * (idx b₂ - α₁) := by
        linarith
      have hlam := hlaminar hadj₁ hadj₂ hne_ab hncs₁ hncs₂
      rw [min_eq_left hlt₁.le, max_eq_right hlt₁.le,
        min_eq_left hlt₂.le, max_eq_right hlt₂.le] at hlam
      rcases hlam with hdis | hdis | ⟨hp, hq⟩ | ⟨hp, hq⟩
      · have : (idx b₁ : ℝ) ≤ (idx a₂ : ℝ) := by exact_mod_cast hdis
        linarith [hα₁_mem.2, hα₂_mem.1]
      · have : (idx b₂ : ℝ) ≤ (idx a₁ : ℝ) := by exact_mod_cast hdis
        linarith [hα₂_mem.2, hα₁_mem.1]
      · have hne_pair : idx a₁ < idx a₂ ∨ idx b₂ < idx b₁ := by
          by_contra hnot; push Not at hnot
          have ha : a₁ = a₂ := hidx_inj (by omega)
          have hb : b₁ = b₂ := hidx_inj (by omega)
          exact hne_ab (by rw [ha, hb])
        exact prod_strict_mono_contra (by exact_mod_cast hp) (by exact_mod_cast hq)
          (hne_pair.imp (fun h ↦ by exact_mod_cast h) (fun h ↦ by exact_mod_cast h))
          ⟨hα_eq ▸ hα₂_mem.1, hα_eq ▸ hα₂_mem.2⟩ hprod
      · have hne_pair : idx a₂ < idx a₁ ∨ idx b₁ < idx b₂ := by
          by_contra hnot; push Not at hnot
          have ha : a₁ = a₂ := hidx_inj (by omega)
          have hb : b₁ = b₂ := hidx_inj (by omega)
          exact hne_ab (by rw [ha, hb])
        exact prod_strict_mono_contra (by exact_mod_cast hp) (by exact_mod_cast hq)
          (hne_pair.imp (fun h ↦ by exact_mod_cast h) (fun h ↦ by exact_mod_cast h))
          hα₁_mem hprod.symm

end LaminarCircle

end Papers.arxiv_1303_1039
