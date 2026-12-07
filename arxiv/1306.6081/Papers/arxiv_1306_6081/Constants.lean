module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh,
   "An improvement of the Beck-Fiala theorem", arXiv:1306.6081v3 (2013-06-25),
   https://arxiv.org/abs/1306.6081. Original paper copyright (c) 2013 Boris Bukh,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   legalcode: https://creativecommons.org/licenses/by/3.0/legalcode), provided without
   warranties (Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.SetSystem
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Constants, Iterated Logarithm, and Set-System Degree Foundations (`arXiv:1306.6081v3`)

This module formalizes the Section 1 set-system discrepancy and degree predicates, the base-2
iterated logarithm $\log^*$, the tower parameters $\Delta$, $\alpha$, $\mathrm{Tw}_r$, $\beta_r$,
$W$, and $R_D$ from Section 3 of Boris Bukh's paper *An improvement of the Beck-Fiala theorem*
(`arXiv:1306.6081v3`), and the constant inequalities `(4a)`–`(4j)` required by the algorithm.

## Main declarations

- `Papers.«arxiv-1306.6081».colorSum`, `Papers.«arxiv-1306.6081».vertexDegree`,
  `Papers.«arxiv-1306.6081».HasMaxDegreeLe`, `Papers.«arxiv-1306.6081».maxDiscAtDegree`:
  Section 1 coloring sum, vertex degree, maximum degree bound, and extremal discrepancy $f(d)$
  bridged to `Discrepancy.setDiscrepancy`.
- `Papers.«arxiv-1306.6081».towerExp`, `Papers.«arxiv-1306.6081».iterLog`,
  `Papers.«arxiv-1306.6081».logStar`: binary tetration tower $T(k)$, iterated base-2 logarithm
  $\log^{(t)} x$, and $\log^* x$.
- `Papers.«arxiv-1306.6081».alphaConst`, `Papers.«arxiv-1306.6081».tw`,
  `Papers.«arxiv-1306.6081».betaConst`, `Papers.«arxiv-1306.6081».cohortSize`,
  `Papers.«arxiv-1306.6081».rConst`: algorithm constants $\alpha = 1/4$, $\mathrm{Tw}_r$,
  $\beta_r = 4\mathrm{Tw}_r$, $W = \lfloor d / (64 \Delta^2 \mathrm{Tw}_{\Delta - 1}) \rfloor$,
  and $R_D = (D - 2) 2^D - (2^D - 1)\Delta + 2$.
- `Papers.«arxiv-1306.6081».const_ineq_a` .. `Papers.«arxiv-1306.6081».const_ineq_j`: verified
  constant inequalities `(4a)`–`(4j)` for $12 \le \log^* d$.

## Source correspondence

From `bf2.tex`:
- Section 1 (lines 155–191): `colorSum`, `vertexDegree`, `HasMaxDegreeLe`, `maxDiscAtDegree`,
  `iterLog`, `logStar`.
- Section 3, Constants (lines 347–394, `\label{eq:Rddef}`, `\label{eq:const_inequalities}`):
  `alphaConst`, `tw`, `betaConst`, `cohortSize`, `rConst`, `two_mul_rConst_sub_succ`,
  `const_ineq_a` .. `const_ineq_j`.

## Formalization notes

Inequality `(4e)` (`\mathrm{Tw}_{\Delta - 1} \le \log_2 \log_2 d`) in
`\eqref{eq:const_inequalities}` is stated in `bf2.tex` (line 364) under the threshold $\Delta > 10$,
which fails at $\Delta = 11$ for $d = T(10) + 1$ (see `README.md#formalization-notes`). In this
module `(4e)`–`(4j)` are proved under the repaired threshold $12 \le \log^* d$ (equivalently
$T(11) < d$).
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

/-! ### Section 1: Coloring Sums, Vertex Degrees, and Extremal Discrepancy -/

section SetSystemDegree

variable {X : Type*}

/-- The sum $\chi(S) = \sum_{x \in S} \chi(x)$ of a coloring $\chi : X \to \mathbb{R}$ over a
finite subset $S \subseteq X$. -/
def colorSum (χ : X → ℝ) (S : Finset X) : ℝ := ∑ x ∈ S, χ x

/-- Definitional formula for `Papers.«arxiv-1306.6081».colorSum`. -/
lemma colorSum_def (χ : X → ℝ) (S : Finset X) : colorSum χ S = ∑ x ∈ S, χ x := rfl

/-- Evaluation of `colorSum` on the empty set. -/
@[simp, grind =] lemma colorSum_empty (χ : X → ℝ) : colorSum χ ∅ = 0 := by simp [colorSum_def]

/-- Evaluation of `colorSum` on a singleton set. -/
@[simp, grind =] lemma colorSum_singleton (χ : X → ℝ) (x : X) : colorSum χ {x} = χ x := by
  simp [colorSum_def]

/-- Additivity of `colorSum` in the coloring. -/
@[simp, grind =] lemma colorSum_add (χ₁ χ₂ : X → ℝ) (S : Finset X) :
    colorSum (χ₁ + χ₂) S = colorSum χ₁ S + colorSum χ₂ S := by
  simp [colorSum_def, Finset.sum_add_distrib]

/-- Scalar-multiplication equivariance of `colorSum`. -/
@[simp, grind =] lemma colorSum_smul (c : ℝ) (χ : X → ℝ) (S : Finset X) :
    colorSum (c • χ) S = c * colorSum χ S := by
  simp [colorSum_def, Finset.mul_sum]

/-- Negation of `colorSum`. -/
@[simp, grind =] lemma colorSum_neg (χ : X → ℝ) (S : Finset X) :
    colorSum (-χ) S = -colorSum χ S := by
  simp [colorSum_def]

/-- Pointwise bound on `|colorSum χ S|` when `|χ x| ≤ 1` for all `x ∈ S`. -/
lemma abs_colorSum_le_card {χ : X → ℝ} {S : Finset X} (hχ : ∀ x ∈ S, |χ x| ≤ 1) :
    |colorSum χ S| ≤ S.card := by
  calc
    |colorSum χ S| ≤ ∑ x ∈ S, |χ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum hχ
    _ = S.card := by simp

/-- The degree of an element $x \in X$ in a finite set family $\mathcal{F}$, i.e. the number of
sets $S \in \mathcal{F}$ containing $x$. -/
noncomputable def vertexDegree (F : Finset (Finset X)) (x : X) : ℕ :=
  have := Classical.decPred fun S : Finset X ↦ x ∈ S
  (F.filter fun S ↦ x ∈ S).card

/-- Definitional characterization of `Papers.«arxiv-1306.6081».vertexDegree`. -/
lemma vertexDegree_def (F : Finset (Finset X)) (x : X) [DecidablePred fun S : Finset X ↦ x ∈ S] :
    vertexDegree F x = (F.filter fun S ↦ x ∈ S).card := by
  dsimp [vertexDegree]
  congr!

/-- Characterization of `vertexDegree F x` for `x : X`. -/
@[simp, grind =] lemma vertexDegree_eq_card_filter (F : Finset (Finset X)) (x : X)
    [DecidablePred fun S : Finset X ↦ x ∈ S] :
    vertexDegree F x = (F.filter fun S ↦ x ∈ S).card :=
  vertexDegree_def F x

/-- A finite set family $\mathcal{F}$ has maximum degree at most $d$ if every element $x \in X$
belongs to at most $d$ sets of $\mathcal{F}$. -/
def HasMaxDegreeLe (F : Finset (Finset X)) (d : ℕ) : Prop :=
  ∀ x : X, vertexDegree F x ≤ d

/-- Definitional formula for `Papers.«arxiv-1306.6081».HasMaxDegreeLe`. -/
lemma hasMaxDegreeLe_def (F : Finset (Finset X)) (d : ℕ) :
    HasMaxDegreeLe F d = (∀ x : X, vertexDegree F x ≤ d) := rfl

/-- Characterization of `Papers.«arxiv-1306.6081».HasMaxDegreeLe`. -/
@[simp, grind =] lemma hasMaxDegreeLe_iff {F : Finset (Finset X)} {d : ℕ} :
    HasMaxDegreeLe F d ↔ ∀ x : X, vertexDegree F x ≤ d := Iff.rfl

/-- Alternative filter-cardinality form of `HasMaxDegreeLe`. -/
lemma hasMaxDegreeLe_iff_filter_card {F : Finset (Finset X)} {d : ℕ}
    [∀ x : X, DecidablePred fun S : Finset X ↦ x ∈ S] :
    HasMaxDegreeLe F d ↔ ∀ x : X, (F.filter fun S ↦ x ∈ S).card ≤ d := by
  simp only [hasMaxDegreeLe_iff, vertexDegree_eq_card_filter]

/-- Monotonicity of `HasMaxDegreeLe` in the degree bound $d$. -/
lemma HasMaxDegreeLe.mono {F : Finset (Finset X)} {d₁ d₂ : ℕ}
    (h : HasMaxDegreeLe F d₁) (hd : d₁ ≤ d₂) : HasMaxDegreeLe F d₂ :=
  fun x ↦ (h x).trans hd

/-- Transfer of `HasMaxDegreeLe` along a subfamily inclusion. -/
lemma HasMaxDegreeLe.subset {F₁ F₂ : Finset (Finset X)} {d : ℕ}
    (hF : F₁ ⊆ F₂) (hd : HasMaxDegreeLe F₂ d) : HasMaxDegreeLe F₁ d := by
  classical
  intro x
  rw [vertexDegree_def]
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hF)).trans (by
    simpa [vertexDegree_def] using hd x)

/-- Double-counting bound: for any weight function $w : X \to \mathbb{R}$ with $w(x) \ge 0$, the
sum over $S \in \mathcal{F}$ of $\sum_{x \in S} w(x)$ on any $A \subseteq X$ is at most
$d \sum_{x \in A} w(x)$ when $\mathcal{F}$ has maximum degree at most $d$. -/
lemma sum_sum_le_mul_sum_of_hasMaxDegreeLe [DecidableEq X] {F : Finset (Finset X)} {d : ℕ}
    (hd : HasMaxDegreeLe F d) {A : Finset X} {w : X → ℝ} (hw : ∀ x ∈ A, 0 ≤ w x) :
    ∑ S ∈ F, ∑ x ∈ S ∩ A, w x ≤ (d : ℝ) * ∑ x ∈ A, w x := by
  classical
  have hswap : ∑ S ∈ F, ∑ x ∈ S ∩ A, w x = ∑ x ∈ A, (vertexDegree F x : ℝ) * w x := by
    calc
      ∑ S ∈ F, ∑ x ∈ S ∩ A, w x
        = ∑ S ∈ F, ∑ x ∈ A, (if x ∈ S then w x else 0) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext x; simp [Finset.mem_inter, and_comm]
      _ = ∑ x ∈ A, ∑ S ∈ F, (if x ∈ S then w x else 0) := Finset.sum_comm
      _ = ∑ x ∈ A, (vertexDegree F x : ℝ) * w x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, vertexDegree_def]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd x) (hw x hx)

/-- Specialized double-counting bound for indicator weights: summing $|S \cap A|$ over
$S \in \mathcal{F}$ gives at most $d |A|$ whenever $\mathcal{F}$ has maximum degree at most
$d$. -/
lemma sum_card_inter_le_of_hasMaxDegreeLe [DecidableEq X] {F : Finset (Finset X)} {d : ℕ}
    (hd : HasMaxDegreeLe F d) (A : Finset X) :
    ∑ S ∈ F, (S ∩ A).card ≤ d * A.card := by
  have h := sum_sum_le_mul_sum_of_hasMaxDegreeLe hd (A := A) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- Embedding of `Finset X` into `Finset Y` induced by an equivalence `e : X ≃ Y`. -/
def finsetMapEmb {Y : Type*} (e : X ≃ Y) : Finset X ↪ Finset Y where
  toFun S := S.map e.toEmbedding
  inj' _ _ h := by
    ext x
    have := congrArg (e x ∈ ·) h
    simpa using this

@[simp] lemma finsetMapEmb_apply {Y : Type*} (e : X ≃ Y) (S : Finset X) :
    finsetMapEmb e S = S.map e.toEmbedding := rfl

lemma mem_finsetMapEmb {Y : Type*} (e : X ≃ Y) {F : Finset (Finset X)} {T : Finset Y} :
    T ∈ F.map (finsetMapEmb e) ↔ ∃ S ∈ F, S.map e.toEmbedding = T :=
  Finset.mem_map

/-- Transfer of `HasMaxDegreeLe` along an equivalence $e : X \simeq Y$. -/
lemma hasMaxDegreeLe_map_equiv {Y : Type*} (e : X ≃ Y) (F : Finset (Finset X)) (d : ℕ)
    (hd : HasMaxDegreeLe F d) : HasMaxDegreeLe (F.map (finsetMapEmb e)) d := by
  classical
  intro y
  rw [vertexDegree_def]
  have hle : ((F.map (finsetMapEmb e)).filter fun T ↦ y ∈ T).card ≤
      (F.filter fun S ↦ e.symm y ∈ S).card := by
    refine Finset.card_le_card_of_injOn (fun T ↦ T.map e.symm.toEmbedding) ?_ ?_
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, mem_finsetMapEmb] at hT ⊢
      rcases hT with ⟨⟨S, hS, rfl⟩, hy⟩
      have heq : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
        ext x; simp
      rw [heq]
      refine ⟨hS, ?_⟩
      simpa using hy
    · intro T₁ _ T₂ _ hEq
      ext z
      have hz := congrArg (e.symm z ∈ ·) hEq
      simpa using hz
  exact hle.trans (by simpa [vertexDegree_def] using hd (e.symm y))

/-- Transfer of `Discrepancy.HasSetDiscrepancyAtMost` back along an equivalence $e : X \simeq Y$. -/
lemma hasSetDiscrepancyAtMost_of_map_equiv {Y : Type*} (e : X ≃ Y) (F : Finset (Finset X))
    {C : ℝ} (h : HasSetDiscrepancyAtMost
      ((F.map (finsetMapEmb e) : Finset (Finset Y)) : Set (Finset Y)) C) :
    HasSetDiscrepancyAtMost (F : Set (Finset X)) C := by
  obtain ⟨χ, hχ, hbound⟩ := h
  refine ⟨χ ∘ e, hχ.comp e, fun S hS ↦ ?_⟩
  have hmem : S.map e.toEmbedding ∈
      ((F.map (finsetMapEmb e) : Finset (Finset Y)) : Set (Finset Y)) := by
    simp only [Finset.mem_coe, mem_finsetMapEmb]
    exact ⟨S, hS, rfl⟩
  simpa [Finset.sum_map] using hbound (S.map e.toEmbedding) hmem

/-- Transfer of `Discrepancy.setDiscrepancy` along an equivalence $e : X \simeq Y$. -/
lemma setDiscrepancy_le_of_map_equiv {Y : Type*} [Finite Y] (e : X ≃ Y)
    (F : Finset (Finset X)) :
    setDiscrepancy (F : Set (Finset X)) ≤ setDiscrepancy
      ((F.map (finsetMapEmb e) : Finset (Finset Y)) : Set (Finset Y)) := by
  refine setDiscrepancy_le_of_hasSetDiscrepancyAtMost (setDiscrepancy_nonneg _) ?_
  exact hasSetDiscrepancyAtMost_of_map_equiv e F (hasSetDiscrepancyAtMost_setDiscrepancy _)

private noncomputable def bfStep (u δ : ℝ) : ℝ :=
  have := Classical.propDecidable (0 < δ)
  have := Classical.propDecidable (δ < 0)
  if 0 < δ then (1 - u) / δ else if δ < 0 then (-1 - u) / δ else 0

private lemma bfStep_pos {u δ : ℝ} (hu : |u| < 1) (hδ : δ ≠ 0) : 0 < bfStep u δ := by
  classical
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
  dsimp [bfStep]
  split_ifs with hp hn
  · exact div_pos (by linarith) hp
  · exact div_pos_of_neg_of_neg (by linarith) hn
  · exact absurd (lt_trichotomy δ 0 |>.resolve_left hn |>.resolve_right hp) hδ

private lemma abs_add_mul_le_one_of_le_bfStep {u δ t : ℝ} (hu : |u| ≤ 1)
    (ht0 : 0 ≤ t) (ht : t ≤ bfStep u δ) : |u + t * δ| ≤ 1 := by
  classical
  dsimp [bfStep] at ht
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  rw [abs_le]
  split_ifs at ht with hp hn
  · have hmul : t * δ ≤ 1 - u := (le_div_iff₀ hp).mp ht
    have hnonneg : 0 ≤ t * δ := mul_nonneg ht0 hp.le
    exact ⟨by linarith, by linarith⟩
  · have hpos : 0 < -δ := neg_pos.mpr hn
    have ht' : t ≤ (1 + u) / (-δ) := by convert ht using 1; ring
    have hmul : t * (-δ) ≤ 1 + u := (le_div_iff₀ hpos).mp ht'
    have hnonpos : t * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hn.le
    exact ⟨by linarith, by linarith⟩
  · have h0 : δ = 0 := by linarith
    subst h0; simp only [mul_zero, add_zero]; exact ⟨hu1, hu2⟩

private lemma abs_eq_one_add_bfStep {u δ : ℝ} (hδ : δ ≠ 0) :
    |u + bfStep u δ * δ| = 1 := by
  classical
  dsimp [bfStep]
  split_ifs with hp hn
  · rw [div_mul_cancel₀ _ hp.ne']; norm_num
  · rw [div_mul_cancel₀ _ hn.ne]
    have : u + (-1 - u) = -1 := by ring
    rw [this]; norm_num
  · exact absurd (lt_trichotomy δ 0 |>.resolve_left hn |>.resolve_right hp) hδ

private lemma exists_bf_perturb [Fintype X] [DecidableEq X] {F : Finset (Finset X)} {d : ℕ}
    (hd : HasMaxDegreeLe F d) {χ : X → ℝ} (hχ : ∀ x, |χ x| ≤ 1)
    (hfl_ne : (Finset.univ.filter fun x ↦ |χ x| ≠ 1).Nonempty) :
    ∃ χ' : X → ℝ, (∀ x, |χ' x| ≤ 1) ∧ (∀ x, |χ x| = 1 → χ' x = χ x) ∧
      (∀ S ∈ F, d < (S ∩ Finset.univ.filter fun x ↦ |χ x| ≠ 1).card →
        colorSum χ' S = colorSum χ S) ∧
      (Finset.univ.filter fun x ↦ |χ' x| ≠ 1).card <
        (Finset.univ.filter fun x ↦ |χ x| ≠ 1).card := by
  classical
  set fl : Finset X := Finset.univ.filter fun x ↦ |χ x| ≠ 1
  let act : Finset (Finset X) := F.filter fun S ↦ d < (S ∩ fl).card
  have hact_lt : act.card < fl.card := by
    have h1 : (d + 1) * act.card ≤ ∑ S ∈ act, (S ∩ fl).card := by
      calc (d + 1) * act.card = ∑ _S ∈ act, (d + 1) := by simp [mul_comm]
        _ ≤ ∑ S ∈ act, (S ∩ fl).card := Finset.sum_le_sum fun S hS ↦ (Finset.mem_filter.mp hS).2
    have h2 : ∑ S ∈ act, (S ∩ fl).card ≤ d * fl.card :=
      sum_card_inter_le_of_hasMaxDegreeLe (hd.subset (Finset.filter_subset _ _)) fl
    have hpos : 0 < fl.card := Finset.card_pos.mpr hfl_ne
    nlinarith
  let extVec (v : fl → ℝ) (x : X) : ℝ := if hx : x ∈ fl then v ⟨x, hx⟩ else 0
  let L : (fl → ℝ) →ₗ[ℝ] (act → ℝ) :=
    { toFun := fun v S ↦ colorSum (extVec v) S.1
      map_add' := fun v₁ v₂ ↦ by
        ext S
        have hext : extVec (v₁ + v₂) = extVec v₁ + extVec v₂ := by
          ext x; by_cases hx : x ∈ fl <;> simp [extVec, hx]
        simp [hext, colorSum_add]
      map_smul' := fun c v ↦ by
        ext S
        have hext : extVec (c • v) = c • extVec v := by
          ext x; by_cases hx : x ∈ fl <;> simp [extVec, hx]
        simp [hext, colorSum_smul] }
  have hfinrank : Module.finrank ℝ (act → ℝ) < Module.finrank ℝ (fl → ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hact_lt
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    (Submodule.ne_bot_iff (LinearMap.ker L)).mp (LinearMap.ker_ne_bot_of_finrank_lt hfinrank)
  rw [LinearMap.mem_ker] at hv_ker
  let vExt : X → ℝ := extVec v
  have hex_supp : ∃ x ∈ fl, vExt x ≠ 0 := by
    by_contra! hall
    apply hv_ne; ext ⟨x, hx⟩; simpa [vExt, extVec, hx] using hall x hx
  let supp : Finset X := fl.filter fun x ↦ vExt x ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨x, hx, hvx⟩ := hex_supp; exact ⟨x, Finset.mem_filter.mpr ⟨hx, hvx⟩⟩
  let tStar : ℝ := supp.inf' hsupp_ne fun x ↦ bfStep (χ x) (vExt x)
  have htStar_pos : 0 < tStar := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    obtain ⟨hxfl, hvx⟩ := Finset.mem_filter.mp hx
    have hlt1 : |χ x| < 1 := lt_of_le_of_ne (hχ x) (Finset.mem_filter.mp hxfl).2
    exact bfStep_pos hlt1 hvx
  let χ' : X → ℝ := χ + fun x ↦ tStar * vExt x
  have hχ'_bd : ∀ x, |χ' x| ≤ 1 := by
    intro x
    by_cases hxs : x ∈ supp
    · exact abs_add_mul_le_one_of_le_bfStep (hχ x) htStar_pos.le
        (Finset.inf'_le (fun y ↦ bfStep (χ y) (vExt y)) hxs)
    · have hv0 : vExt x = 0 := by
        by_cases hxfl : x ∈ fl
        · exact not_not.mp fun hne ↦ hxs (Finset.mem_filter.mpr ⟨hxfl, hne⟩)
        · exact dite_eq_right fun h ↦ absurd h hxfl
      simpa [χ', hv0] using hχ x
  have hχ'_fr : ∀ x, |χ x| = 1 → χ' x = χ x := by
    intro x hfr
    have hxfl : x ∉ fl := fun hm ↦ (Finset.mem_filter.mp hm).2 hfr
    have hv0 : vExt x = 0 := dite_eq_right fun h ↦ absurd h hxfl
    simp [χ', hv0]
  obtain ⟨xStar, hxStarS, hxStar_eq⟩ :=
    Finset.exists_mem_eq_inf' hsupp_ne fun x ↦ bfStep (χ x) (vExt x)
  have hxStar_fr : |χ' xStar| = 1 := by
    have hne : vExt xStar ≠ 0 := (Finset.mem_filter.mp hxStarS).2
    have hχ'x : χ' xStar = χ xStar + bfStep (χ xStar) (vExt xStar) * vExt xStar := by
      dsimp [χ', tStar]; rw [hxStar_eq]
    rw [hχ'x]; exact abs_eq_one_add_bfStep hne
  have hcard_lt : (Finset.univ.filter fun x ↦ |χ' x| ≠ 1).card < fl.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
      ⟨xStar, (Finset.mem_filter.mp hxStarS).1, fun hm ↦ (Finset.mem_filter.mp hm).2 hxStar_fr⟩)
    intro x hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun hfr ↦ (Finset.mem_filter.mp hx).2 ((hχ'_fr x hfr) ▸ hfr)⟩
  refine ⟨χ', hχ'_bd, hχ'_fr, ?_, hcard_lt⟩
  intro S hSF hgt
  have hkerS : colorSum vExt S = 0 := congr_fun hv_ker ⟨S, Finset.mem_filter.mpr ⟨hSF, hgt⟩⟩
  have hlin : colorSum χ' S = colorSum χ S + tStar * colorSum vExt S := by
    simp only [χ', colorSum_def, Pi.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin, hkerS, mul_zero, add_zero]

/-- Classic Beck–Fiala floating-coloring upper bound: every finite set family of maximum degree at
most $d$ admits a $\pm 1$ coloring of discrepancy at most $2d$. -/
theorem hasSetDiscrepancyAtMost_two_mul_degree [Finite X] {F : Finset (Finset X)} {d : ℕ}
    (hd : HasMaxDegreeLe F d) : HasSetDiscrepancyAtMost (F : Set (Finset X)) (2 * (d : ℝ)) := by
  classical
  cases nonempty_fintype X
  have hrec : ∀ (k : ℕ) (χ : X → ℝ), (∀ x, |χ x| ≤ 1) →
      (Finset.univ.filter fun x ↦ |χ x| ≠ 1).card = k →
      (∀ S ∈ F,
        (d < (S.filter fun x ↦ |χ x| ≠ 1).card → colorSum χ S = 0) ∧
        ((S.filter fun x ↦ |χ x| ≠ 1).card ≤ d →
          |∑ x ∈ S.filter fun x ↦ |χ x| = 1, χ x| +
            ((S.filter fun x ↦ |χ x| ≠ 1).card : ℝ) ≤ 2 * (d : ℝ))) →
      ∃ ε : X → ℝ, IsSignVector ε ∧ ∀ S ∈ F, |colorSum ε S| ≤ 2 * (d : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro χ hχ hk hinv
      set fl : Finset X := Finset.univ.filter fun x ↦ |χ x| ≠ 1
      by_cases hfl_ne : fl.Nonempty
      · obtain ⟨χ', hχ', hfr, hlin, hlt⟩ := exists_bf_perturb hd hχ hfl_ne
        refine ih _ (hk ▸ hlt) χ' hχ' rfl fun S hSF ↦ ?_
        have hflS_eq : S ∩ fl = S.filter fun x ↦ |χ x| ≠ 1 := by
          ext x; simp [fl, Finset.mem_inter]
        have hsub : (S.filter fun x ↦ |χ' x| ≠ 1) ⊆ S.filter fun x ↦ |χ x| ≠ 1 := by
          intro x hx
          obtain ⟨hxS, hne'⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hxS, fun h1 ↦ hne' ((hfr x h1) ▸ h1)⟩
        refine ⟨fun hgt' ↦ ?_, fun hle' ↦ ?_⟩
        · have hgt : d < (S.filter fun x ↦ |χ x| ≠ 1).card :=
            lt_of_lt_of_le hgt' (Finset.card_le_card hsub)
          have hgt_inter : d < (S ∩ fl).card := by rwa [hflS_eq]
          exact (hlin S hSF hgt_inter).trans ((hinv S hSF).1 hgt)
        · by_cases hgt : d < (S.filter fun x ↦ |χ x| ≠ 1).card
          · have hgt_inter : d < (S ∩ fl).card := by rwa [hflS_eq]
            have h0 : colorSum χ' S = 0 := (hlin S hSF hgt_inter).trans ((hinv S hSF).1 hgt)
            have hsplit : (∑ x ∈ S.filter fun x ↦ |χ' x| = 1, χ' x) =
                -(∑ x ∈ S.filter fun x ↦ |χ' x| ≠ 1, χ' x) := by
              have htot : (∑ x ∈ S.filter fun x ↦ |χ' x| = 1, χ' x) +
                  (∑ x ∈ S.filter fun x ↦ |χ' x| ≠ 1, χ' x) = 0 := by
                rw [Finset.sum_filter_add_sum_filter_not, ← colorSum_def, h0]
              linarith
            have habs_fr : |∑ x ∈ S.filter fun x ↦ |χ' x| = 1, χ' x| ≤
                ((S.filter fun x ↦ |χ' x| ≠ 1).card : ℝ) := by
              rw [hsplit, abs_neg]
              calc |∑ x ∈ S.filter fun x ↦ |χ' x| ≠ 1, χ' x|
                  ≤ ∑ x ∈ S.filter fun x ↦ |χ' x| ≠ 1, |χ' x| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _x ∈ S.filter fun x ↦ |χ' x| ≠ 1, (1 : ℝ) :=
                    Finset.sum_le_sum fun x _ ↦ hχ' x
                _ = ((S.filter fun x ↦ |χ' x| ≠ 1).card : ℝ) := by simp
            have hle_cast : ((S.filter fun x ↦ |χ' x| ≠ 1).card : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast hle'
            linarith
          · have hle : (S.filter fun x ↦ |χ x| ≠ 1).card ≤ d := Nat.le_of_not_lt hgt
            have hinv_le := (hinv S hSF).2 hle
            let Fr := S.filter fun x ↦ |χ x| = 1
            let Fl := S.filter fun x ↦ |χ x| ≠ 1
            let NFr := Fl.filter fun x ↦ |χ' x| = 1
            let Fl' := S.filter fun x ↦ |χ' x| ≠ 1
            have hFr'_eq : (S.filter fun x ↦ |χ' x| = 1) = Fr ∪ NFr := by
              ext x
              simp only [Fr, NFr, Fl, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro ⟨hxS, h1'⟩
                by_cases h1 : |χ x| = 1
                · exact Or.inl ⟨hxS, h1⟩
                · exact Or.inr ⟨⟨hxS, h1⟩, h1'⟩
              · rintro (⟨hxS, h1⟩ | ⟨⟨hxS, _⟩, h1'⟩)
                · exact ⟨hxS, (hfr x h1) ▸ h1⟩
                · exact ⟨hxS, h1'⟩
            have hdisj : Disjoint Fr NFr := by
              rw [Finset.disjoint_left]
              intro x hxFr hxNFr
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxNFr).1).2
                (Finset.mem_filter.mp hxFr).2
            have hFl'_eq : Fl.filter (fun x ↦ |χ' x| ≠ 1) = Fl' := by
              ext x
              simp only [Fl, Fl', Finset.mem_filter]
              exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
                fun h ↦ ⟨⟨h.1, fun h1 ↦ h.2 ((hfr x h1) ▸ h1)⟩, h.2⟩⟩
            have hcard_Fl : NFr.card + Fl'.card = Fl.card := by
              rw [← hFl'_eq]
              exact Finset.card_filter_add_card_filter_not _
            have hsum_Fr' : (∑ x ∈ S.filter fun x ↦ |χ' x| = 1, χ' x) =
                (∑ x ∈ Fr, χ x) + ∑ x ∈ NFr, χ' x := by
              rw [hFr'_eq, Finset.sum_union hdisj]
              congr 1
              exact Finset.sum_congr rfl fun x hx ↦ hfr x (Finset.mem_filter.mp hx).2
            have habs_NFr : |∑ x ∈ NFr, χ' x| ≤ (NFr.card : ℝ) := by
              calc |∑ x ∈ NFr, χ' x| ≤ ∑ x ∈ NFr, |χ' x| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _x ∈ NFr, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ hχ' x
                _ = (NFr.card : ℝ) := by simp
            have htri : |∑ x ∈ S.filter fun x ↦ |χ' x| = 1, χ' x| ≤
                |∑ x ∈ Fr, χ x| + (NFr.card : ℝ) := by
              rw [hsum_Fr']
              exact (abs_add_le _ _).trans (add_le_add le_rfl habs_NFr)
            have hcard_cast : (NFr.card : ℝ) + (Fl'.card : ℝ) = (Fl.card : ℝ) := by
              exact_mod_cast hcard_Fl
            change |∑ x ∈ Fr, χ x| + (Fl.card : ℝ) ≤ 2 * (d : ℝ) at hinv_le
            change |∑ x ∈ S.filter fun x ↦ |χ' x| = 1, χ' x| + (Fl'.card : ℝ) ≤ 2 * (d : ℝ)
            linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hfl_ne
        refine ⟨χ, isSignVector_iff_abs_eq_one.mpr fun x ↦ ?_, fun S hSF ↦ ?_⟩
        · by_contra hne
          have hx : x ∈ fl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hfl_ne] at hx; exact Finset.notMem_empty x hx
        · have hsemp : (S.filter fun x ↦ |χ x| ≠ 1) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hxfl : x ∈ fl :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
            rw [hfl_ne] at hxfl; exact Finset.notMem_empty x hxfl
          have hS_fr : (S.filter fun x ↦ |χ x| = 1) = S := by
            ext x
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hxS
            by_contra hne
            have hx : x ∈ S.filter fun y ↦ |χ y| ≠ 1 := Finset.mem_filter.mpr ⟨hxS, hne⟩
            rw [hsemp] at hx; exact Finset.notMem_empty x hx
          have hle := (hinv S hSF).2 (by simp [hsemp])
          rw [hsemp, hS_fr, Finset.card_empty, Nat.cast_zero, add_zero, ← colorSum_def] at hle
          exact hle
  obtain ⟨ε, hε, hbd⟩ := hrec (Finset.univ.filter fun x ↦ |(0 : X → ℝ) x| ≠ 1).card 0
    (fun _ ↦ by norm_num) rfl (fun S _ ↦ by
      refine ⟨fun _ ↦ by simp [colorSum_def], fun hle ↦ ?_⟩
      simp only [Pi.zero_apply, Finset.sum_const_zero, abs_zero, zero_add] at hle ⊢
      have hd_le := Nat.cast_le (α := ℝ).mpr hle
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith)
  exact ⟨ε, hε, fun S hS ↦ hbd S hS⟩

/-- Every finite set family of maximum degree at most $d$ on a finite ground set has discrepancy at
most $2d$. -/
theorem setDiscrepancy_le_two_mul_degree [Finite X] {F : Finset (Finset X)} {d : ℕ}
    (hd : HasMaxDegreeLe F d) : setDiscrepancy (F : Set (Finset X)) ≤ 2 * (d : ℝ) :=
  setDiscrepancy_le_of_hasSetDiscrepancyAtMost (by positivity)
    (hasSetDiscrepancyAtMost_two_mul_degree hd)

/-- Extremal discrepancy $f(d) = \sup_{\mathrm{deg}(\mathcal{F}) \le d} \mathrm{disc}(\mathcal{F})$
over all finite set families of maximum degree at most $d$ (realized on finite canonical ground sets
`Fin n`). -/
noncomputable def maxDiscAtDegree (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (F : Finset (Finset (Fin n))),
    HasMaxDegreeLe F d ∧ r = setDiscrepancy (F : Set (Finset (Fin n)))}

/-- Definitional formula for `Papers.«arxiv-1306.6081».maxDiscAtDegree`. -/
lemma maxDiscAtDegree_def (d : ℕ) :
    maxDiscAtDegree d = sSup {r : ℝ | ∃ (n : ℕ) (F : Finset (Finset (Fin n))),
      HasMaxDegreeLe F d ∧ r = setDiscrepancy (F : Set (Finset (Fin n)))} := rfl

/-- Nonemptiness of the set of discrepancies defining `maxDiscAtDegree d`. -/
lemma nonempty_maxDiscAtDegree_set (d : ℕ) :
    {r : ℝ | ∃ (n : ℕ) (F : Finset (Finset (Fin n))),
      HasMaxDegreeLe F d ∧ r = setDiscrepancy (F : Set (Finset (Fin n)))}.Nonempty := by
  refine ⟨0, 0, ∅, fun x ↦ Fin.elim0 x, ?_⟩
  symm
  refine le_antisymm (setDiscrepancy_le_of_hasSetDiscrepancyAtMost le_rfl ?_)
    (setDiscrepancy_nonneg _)
  exact ⟨fun _ ↦ 1, isSignVector_const_one (α := Fin 0), fun S hS ↦ by simp at hS⟩

/-- Unconditional upper-boundedness (`BddAbove`) of the set defining `maxDiscAtDegree d` (bounded by
$2d$ for every $d \in \mathbb{N}$), ensuring `sSup` never hits a totalized fallback. -/
lemma bddAbove_maxDiscAtDegree_set (d : ℕ) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (F : Finset (Finset (Fin n))),
      HasMaxDegreeLe F d ∧ r = setDiscrepancy (F : Set (Finset (Fin n)))} := by
  refine ⟨2 * (d : ℝ), ?_⟩
  rintro r ⟨n, F, hd, rfl⟩
  exact setDiscrepancy_le_two_mul_degree hd

/-- Every finite set family `F : Finset (Finset X)` on any finite ground type `[Finite X]` with
maximum degree at most $d$ satisfies `setDiscrepancy F ≤ maxDiscAtDegree d`. -/
theorem setDiscrepancy_le_maxDiscAtDegree [Finite X] {F : Finset (Finset X)} {d : ℕ}
    (hd : HasMaxDegreeLe F d) :
    setDiscrepancy (F : Set (Finset X)) ≤ maxDiscAtDegree d := by
  cases nonempty_fintype X
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  calc
    setDiscrepancy (F : Set (Finset X))
      ≤ setDiscrepancy ((F.map (finsetMapEmb e) : Finset (Finset (Fin (Fintype.card X)))) :
          Set (Finset (Fin (Fintype.card X)))) :=
        setDiscrepancy_le_of_map_equiv e F
    _ ≤ maxDiscAtDegree d := by
        rw [maxDiscAtDegree_def]
        exact le_csSup (bddAbove_maxDiscAtDegree_set d)
          ⟨Fintype.card X, F.map (finsetMapEmb e), hasMaxDegreeLe_map_equiv e F d hd, rfl⟩

/-- If every finite set family on `Fin n` with maximum degree at most $d$ has discrepancy at most
$B$, then $f(d) \le B$. -/
lemma maxDiscAtDegree_le_of_forall {d : ℕ} {B : ℝ}
    (h : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), HasMaxDegreeLe F d →
      setDiscrepancy (F : Set (Finset (Fin n))) ≤ B) :
    maxDiscAtDegree d ≤ B := by
  rw [maxDiscAtDegree_def]
  refine csSup_le (nonempty_maxDiscAtDegree_set d) ?_
  rintro r ⟨n, F, hd, rfl⟩
  exact h n F hd

/-- Characterization of upper bounds on `maxDiscAtDegree d`. -/
lemma maxDiscAtDegree_le_iff {d : ℕ} {B : ℝ} :
    maxDiscAtDegree d ≤ B ↔ ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      HasMaxDegreeLe F d → setDiscrepancy (F : Set (Finset (Fin n))) ≤ B :=
  ⟨fun h _ _F hd ↦ (setDiscrepancy_le_maxDiscAtDegree hd).trans h, maxDiscAtDegree_le_of_forall⟩

/-- Nonnegativity of `maxDiscAtDegree d`. -/
lemma maxDiscAtDegree_nonneg (d : ℕ) : 0 ≤ maxDiscAtDegree d := by
  have hd0 : HasMaxDegreeLe (∅ : Finset (Finset (Fin 0))) d := fun x ↦ Fin.elim0 x
  exact (setDiscrepancy_nonneg _).trans (setDiscrepancy_le_maxDiscAtDegree hd0)

/-- Classic Beck–Fiala upper bound $f(d) \le 2d$ for all $d \in \mathbb{N}$. -/
theorem maxDiscAtDegree_le_two_mul (d : ℕ) : maxDiscAtDegree d ≤ 2 * (d : ℝ) :=
  maxDiscAtDegree_le_of_forall fun _ _ hd ↦ setDiscrepancy_le_two_mul_degree hd

end SetSystemDegree

/-! ### Section 2: Tetration Tower $T(k)$ and Iterated Base-2 Logarithm $\log^*$ -/

section IteratedLog

/-- Binary tetration tower $T(k)$ defined by $T(0) = 1$ and $T(k + 1) = 2^{T(k)}$.
Thus $T(0) = 1$, $T(1) = 2$, $T(2) = 4$, $T(3) = 16$, $T(4) = 65536$, and
$T(k)$ is the sharp threshold separating $\log^* x \le k$ from $\log^* x > k$. -/
def towerExp : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ towerExp k

/-- Base evaluation `towerExp 0 = 1`. -/
@[simp, grind =] lemma towerExp_zero : towerExp 0 = 1 := rfl

/-- Recursive evaluation `towerExp (k + 1) = 2 ^ towerExp k`. -/
@[simp, grind =] lemma towerExp_succ (k : ℕ) : towerExp (k + 1) = 2 ^ towerExp k := rfl

/-- Concrete values `towerExp 1 = 2`, `towerExp 2 = 4`, `towerExp 3 = 16`. -/
lemma towerExp_one : towerExp 1 = 2 := by norm_num
lemma towerExp_two : towerExp 2 = 4 := by norm_num
lemma towerExp_three : towerExp 3 = 16 := by norm_num
lemma towerExp_four : towerExp 4 = 65536 := by norm_num

/-- Strict positivity of `towerExp k`. -/
lemma towerExp_pos (k : ℕ) : 0 < towerExp k := by
  cases k <;> simp

/-- Strict monotonicity of `towerExp`: `k < towerExp k` for all `k`. -/
lemma lt_towerExp (k : ℕ) : k < towerExp k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_pow_self (by norm_num)
    have hpow : 2 ^ (k + 1) ≤ 2 ^ towerExp k :=
      Nat.pow_le_pow_right (by norm_num) ih
    exact hlt.trans_le (by simpa using hpow)

/-- Strict step growth `towerExp k < towerExp (k + 1)`. -/
lemma towerExp_lt_succ (k : ℕ) : towerExp k < towerExp (k + 1) :=
  Nat.lt_pow_self (by norm_num)

/-- Monotonicity of `towerExp`. -/
lemma towerExp_mono {a b : ℕ} (h : a ≤ b) : towerExp a ≤ towerExp b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (towerExp_lt_succ m).le

/-- Strict monotonicity of `towerExp`. -/
lemma towerExp_strictMono : StrictMono towerExp :=
  strictMono_nat_of_lt_succ towerExp_lt_succ

/-- The $t$-fold iterated base-2 logarithm $\log^{(t)} x$, defined by $\log^{(0)} x = x$ and
$\log^{(t+1)} x = \log_2(\log^{(t)} x)$ (matching `log^(1) x = log_2 x` and
`log^(t+1) x = log^(t) (log_2 x)`). -/
noncomputable def iterLog (x : ℝ) : ℕ → ℝ
  | 0 => x
  | t + 1 => Real.logb 2 (iterLog x t)

/-- Base case `iterLog x 0 = x`. -/
@[simp, grind =] lemma iterLog_zero (x : ℝ) : iterLog x 0 = x := rfl

/-- Recursive step `iterLog x (t + 1) = Real.logb 2 (iterLog x t)`. -/
@[simp, grind =] lemma iterLog_succ (x : ℝ) (t : ℕ) :
    iterLog x (t + 1) = Real.logb 2 (iterLog x t) := rfl

/-- Shift identity matching the paper's recurrence $\log^{(t+1)} x = \log^{(t)}(\log_2 x)$. -/
lemma iterLog_succ_eq_iterLog_logb (x : ℝ) (t : ℕ) :
    iterLog x (t + 1) = iterLog (Real.logb 2 x) t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [iterLog_succ, ih, ← iterLog_succ]

private lemma logb_two_gt_one_iff {y : ℝ} (hy : 0 < y) :
    1 < Real.logb 2 y ↔ 2 < y := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hy, Real.rpow_one]

private lemma logb_two_le_one_iff {y : ℝ} (hy : 0 < y) :
    Real.logb 2 y ≤ 1 ↔ y ≤ 2 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hy, Real.rpow_one]

private lemma logb_two_pos_of_one_lt {y : ℝ} (hy : 1 < y) :
    0 < Real.logb 2 y :=
  Real.logb_pos (by norm_num) hy

/-- Lower bound characterization for `iterLog`: for $0 < x$ and any $k \in \mathbb{N}$,
if $T(k) < x$ then $1 < \log^{(k)} x$. -/
lemma one_lt_iterLog_of_towerExp_lt {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : (towerExp k : ℝ) < x) : 1 < iterLog x k := by
  induction k generalizing x with
  | zero => simpa using hk
  | succ k ih =>
    rw [iterLog_succ_eq_iterLog_logb]
    rw [towerExp_succ, Nat.cast_pow, Nat.cast_ofNat] at hk
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ towerExp k := by
      exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
    have hx1 : 1 < x := h1pow.trans_lt hk
    have hlogpos : 0 < Real.logb 2 x := logb_two_pos_of_one_lt hx1
    have hlog_gt : (towerExp k : ℝ) < Real.logb 2 x := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hx]
      simpa [Real.rpow_natCast] using hk
    exact ih hlogpos hlog_gt

/-- Upper bound for `iterLog`: if $0 < x$ and $x \le T(k)$, then there exists $t \le k$ with
$\log^{(t)} x \le 1$. -/
lemma exists_iterLog_le_one_of_le_towerExp {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : x ≤ (towerExp k : ℝ)) : ∃ t ≤ k, iterLog x t ≤ 1 := by
  induction k generalizing x with
  | zero => exact ⟨0, le_rfl, by simpa using hk⟩
  | succ k ih =>
    by_cases hx1 : x ≤ 1
    · exact ⟨0, Nat.zero_le _, by simpa using hx1⟩
    · push Not at hx1
      have hlogpos : 0 < Real.logb 2 x := logb_two_pos_of_one_lt hx1
      have hlog_le : Real.logb 2 x ≤ (towerExp k : ℝ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx]
        simpa [towerExp_succ, Real.rpow_natCast] using hk
      obtain ⟨t, htk, ht⟩ := ih hlogpos hlog_le
      refine ⟨t + 1, Nat.succ_le_succ htk, ?_⟩
      rw [iterLog_succ_eq_iterLog_logb]
      exact ht

/-- Unconditional existence of $t \in \mathbb{N}$ with $\log^{(t)} x \le 1$ whenever $0 < x$. -/
lemma exists_iterLog_le_one {x : ℝ} (hx : 0 < x) : ∃ t : ℕ, iterLog x t ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  have hk' : x ≤ (towerExp k : ℝ) := hk.le.trans (by exact_mod_cast (lt_towerExp k).le)
  obtain ⟨t, _, ht⟩ := exists_iterLog_le_one_of_le_towerExp hx hk'
  exact ⟨t, ht⟩

/-- Iterated base-2 logarithm $\log^* x = \min \{t \in \mathbb{N} \mid \log^{(t)} x \le 1\}$
(returning $0$ when $x \le 1$ or if unguarded outside $(0, \infty)$). -/
noncomputable def logStar (x : ℝ) : ℕ :=
  have := Classical.propDecidable (∃ t : ℕ, iterLog x t ≤ 1)
  if h : ∃ t : ℕ, iterLog x t ≤ 1 then Nat.find h else 0

/-- Exact threshold characterization of `logStar`: for $0 < x$ and any $k \in \mathbb{N}$,
$\log^* x \le k$ if and only if $x \le T(k)$. -/
lemma logStar_le_iff {x : ℝ} (hx : 0 < x) (k : ℕ) :
    logStar x ≤ k ↔ x ≤ (towerExp k : ℝ) := by
  classical
  have hex : ∃ t : ℕ, iterLog x t ≤ 1 := exists_iterLog_le_one hx
  have hspec : logStar x = Nat.find hex := by simp [logStar, hex]
  rw [hspec]
  constructor
  · intro hfind
    by_contra hlt
    push Not at hlt
    have hall : ∀ j ≤ k, 1 < iterLog x j := by
      intro j hj
      exact one_lt_iterLog_of_towerExp_lt hx
        ((by exact_mod_cast towerExp_mono hj : (towerExp j : ℝ) ≤ towerExp k).trans_lt hlt)
    have hlt1 : 1 < iterLog x (Nat.find hex) := hall _ hfind
    have hle1 : iterLog x (Nat.find hex) ≤ 1 := Nat.find_spec hex
    linarith
  · intro hk_le
    obtain ⟨t, htk, ht⟩ := exists_iterLog_le_one_of_le_towerExp hx hk_le
    exact (Nat.find_min' hex ht).trans htk

/-- Strict lower-threshold characterization of `logStar`: for $0 < x$ and $k \in \mathbb{N}$,
$k < \log^* x$ if and only if $T(k) < x$. -/
lemma lt_logStar_iff {x : ℝ} (hx : 0 < x) (k : ℕ) :
    k < logStar x ↔ (towerExp k : ℝ) < x := by
  rw [← not_le, logStar_le_iff hx k, not_le]

/-- Exact equality characterization of `logStar` for $k \ge 1$ and $0 < x$:
$\log^* x = k \iff T(k - 1) < x \le T(k)$. -/
lemma logStar_eq_iff {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    logStar x = k ↔ (towerExp (k - 1) : ℝ) < x ∧ x ≤ (towerExp k : ℝ) := by
  have h1 : logStar x = k ↔ k - 1 < logStar x ∧ logStar x ≤ k := by omega
  rw [h1, lt_logStar_iff hx (k - 1), logStar_le_iff hx k]

/-- Zero value characterization: for $0 < x$, $\log^* x = 0 \iff x \le 1$. -/
lemma logStar_eq_zero_iff {x : ℝ} (hx : 0 < x) : logStar x = 0 ↔ x ≤ 1 := by
  simpa [Nat.le_zero] using logStar_le_iff hx 0

/-- Monotonicity of `logStar` on $(0, \infty)$. -/
lemma logStar_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logStar x ≤ logStar y := by
  rw [logStar_le_iff hx]
  exact hxy.trans ((logStar_le_iff (hx.trans_le hxy) (logStar y)).mp le_rfl)

/-- For $0 < x$, `logStar x` is bounded above by `d` whenever `x ≤ d` (for `d : ℕ`). -/
lemma logStar_natCast_le_self (d : ℕ) : logStar (d : ℝ) ≤ d := by
  cases d with
  | zero =>
    classical
    have hex : ∃ t : ℕ, iterLog (0 : ℝ) t ≤ 1 := ⟨0, by norm_num⟩
    have h0 : logStar (0 : ℝ) = 0 := by simp [logStar, hex]
    simp [h0]
  | succ n =>
    rw [logStar_le_iff (Nat.cast_pos.mpr (Nat.succ_pos n))]
    exact_mod_cast (lt_towerExp (n + 1)).le

/-- Exact value `logStar (towerExp k) = k`. -/
@[simp] lemma logStar_towerExp (k : ℕ) : logStar (towerExp k : ℝ) = k := by
  have hk_pos : (0 : ℝ) < towerExp k := by exact_mod_cast towerExp_pos k
  cases k with
  | zero => rw [logStar_eq_zero_iff hk_pos]; simp
  | succ k =>
    rw [logStar_eq_iff hk_pos (Nat.succ_pos k), Nat.succ_sub_one]
    exact ⟨by exact_mod_cast towerExp_lt_succ k, le_rfl⟩

/-- Exact value `logStar (towerExp k + 1) = k + 1`. -/
lemma logStar_towerExp_add_one (k : ℕ) : logStar ((towerExp k : ℝ) + 1) = k + 1 := by
  have hpos : (0 : ℝ) < (towerExp k : ℝ) + 1 := by positivity
  rw [logStar_eq_iff hpos (Nat.succ_pos k), Nat.succ_sub_one]
  refine ⟨by linarith, ?_⟩
  have h1 : towerExp k + 1 ≤ 2 ^ towerExp k := by
    induction towerExp k with
    | zero => norm_num
    | succ m _ => exact Nat.succ_le_of_lt (Nat.lt_pow_self (by norm_num))
  exact_mod_cast h1

/-- Step identity on `(1, ∞)`: `logStar (Real.logb 2 x) + 1 = logStar x`. -/
lemma logStar_logb_two_add_one {x : ℝ} (hx : 1 < x) :
    logStar (Real.logb 2 x) + 1 = logStar x := by
  have h0x : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < Real.logb 2 x := logb_two_pos_of_one_lt hx
  have hpos_ls : 1 ≤ logStar x := by
    by_contra hlt
    have h0 : logStar x = 0 := by omega
    rw [logStar_eq_zero_iff h0x] at h0
    linarith
  refine le_antisymm ?_ ?_
  · have hk : logStar x - 1 + 1 = logStar x := Nat.sub_add_cancel hpos_ls
    have hle : Real.logb 2 x ≤ (towerExp (logStar x - 1) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) h0x]
      have hxle : x ≤ (towerExp (logStar x) : ℝ) := (logStar_le_iff h0x (logStar x)).mp le_rfl
      rw [← hk, towerExp_succ, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hxle
      exact hxle
    have hls : logStar (Real.logb 2 x) ≤ logStar x - 1 := (logStar_le_iff hlog_pos _).mpr hle
    omega
  · have hle : (towerExp (logStar (Real.logb 2 x) + 1) : ℝ) ≥ x := by
      have h1 : Real.logb 2 x ≤ (towerExp (logStar (Real.logb 2 x)) : ℝ) :=
        (logStar_le_iff hlog_pos _).mp le_rfl
      rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) h0x] at h1
      simpa [towerExp_succ, Real.rpow_natCast] using h1
    exact (logStar_le_iff h0x _).mpr hle

/-- Exponential shift for `logStar`: if $1 < x$, then `logStar (2 ^ x) = logStar x + 1`. -/
lemma logStar_two_pow {x : ℝ} (hx : 1 < x) :
    logStar ((2 : ℝ) ^ x) = logStar x + 1 := by
  have h2x : 1 < (2 : ℝ) ^ x :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (zero_lt_one.trans hx)
  have hlog : Real.logb 2 ((2 : ℝ) ^ x) = x := Real.logb_rpow (by norm_num) (by norm_num)
  simpa [hlog] using (logStar_logb_two_add_one h2x).symm

/-- Natural-number version: if $2 \le n$, then `logStar ((2 ^ n : ℕ) : ℝ) = logStar n + 1`. -/
lemma logStar_two_pow_nat {n : ℕ} (hn : 2 ≤ n) :
    logStar ((2 ^ n : ℕ) : ℝ) = logStar n + 1 := by
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  simpa [Real.rpow_natCast] using logStar_two_pow h1

private lemma nat_pos_of_one_le_logStar {d : ℕ} (hd : 1 ≤ logStar d) : 0 < d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  have := logStar_natCast_le_self 0
  omega

/-- Doubly-logarithmic lower bound from `logStar`: if `logStar m ≤ logStar (d : ℝ) - 3`
(with `3 ≤ logStar d`) and `0 < m`, then `m ≤ Real.logb 2 (Real.logb 2 d)`. -/
lemma le_logb_logb_of_logStar_le {d : ℕ} {m : ℕ} (hm : 0 < m) (hd : 3 ≤ logStar d)
    (hle : logStar m ≤ logStar d - 3) : (m : ℝ) ≤ Real.logb 2 (Real.logb 2 d) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (nat_pos_of_one_le_logStar (by omega))
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_le : (m : ℝ) ≤ (towerExp (logStar d - 3) : ℝ) := (logStar_le_iff hm_pos _).mp hle
  have hlt_d : (towerExp (logStar d - 1) : ℝ) < d :=
    (lt_logStar_iff hd_pos (logStar d - 1)).mp (by omega)
  have h31 : logStar d - 1 = (logStar d - 3) + 2 := by omega
  rw [h31, towerExp_succ, towerExp_succ] at hlt_d
  have h1_nat : 2 ^ (2 ^ towerExp (logStar d - 3)) < d := by exact_mod_cast hlt_d
  have hd1 : (1 : ℝ) < d := by
    have : (1 : ℕ) ≤ 2 ^ (2 ^ towerExp (logStar d - 3)) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this.trans_lt h1_nat
  have hlog1 : (2 ^ towerExp (logStar d - 3) : ℝ) < Real.logb 2 d := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hd_pos]
    have hexp : ((2 : ℝ) ^ towerExp (logStar d - 3)) =
        ((2 ^ towerExp (logStar d - 3) : ℕ) : ℝ) := by push_cast; rfl
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast h1_nat
  have hlogd_pos : 0 < Real.logb 2 d := logb_two_pos_of_one_lt hd1
  have hlog2 : (towerExp (logStar d - 3) : ℝ) < Real.logb 2 (Real.logb 2 d) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hlogd_pos, Real.rpow_natCast]
    exact hlog1
  exact hm_le.trans hlog2.le

/-- Doubly-exponential lower bound: if `0 < m` and `logStar m ≤ logStar d - 3`, then
`2 ^ (2 ^ m) < d`. -/
lemma pow_pow_lt_of_logStar_le {d : ℕ} {m : ℕ} (hm : 0 < m) (hd : 3 ≤ logStar d)
    (hle : logStar m ≤ logStar d - 3) : 2 ^ (2 ^ m) < d := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_le : m ≤ towerExp (logStar d - 3) := by
    exact_mod_cast (logStar_le_iff hm_pos _).mp hle
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (nat_pos_of_one_le_logStar (by omega))
  have hlt_d : towerExp (logStar d - 1) < d := by
    exact_mod_cast (lt_logStar_iff hd_pos (logStar d - 1)).mp (by omega)
  have h31 : logStar d - 1 = (logStar d - 3) + 2 := by omega
  rw [h31, towerExp_succ, towerExp_succ] at hlt_d
  have hpow1 : 2 ^ m ≤ 2 ^ towerExp (logStar d - 3) := Nat.pow_le_pow_right (by norm_num) hm_le
  have hpow2 : 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ towerExp (logStar d - 3)) :=
    Nat.pow_le_pow_right (by norm_num) hpow1
  exact hpow2.trans_lt hlt_d

end IteratedLog

/-! ### Section 3: Bukh's Algorithm Constants and Inequalities `(4a)`–`(4j)` -/

section AlgorithmConstants

/-- Rounding threshold constant $\alpha = 1 / 4$. -/
noncomputable def alphaConst : ℝ := 1 / 4

/-- Definitional formula for `Papers.«arxiv-1306.6081».alphaConst`. -/
lemma alphaConst_def : alphaConst = 1 / 4 := rfl

/-- Tower function $\mathrm{Tw}_r(\Delta)$ controlling discrepancy blowup in cohorts:
$\mathrm{Tw}_0 = \mathrm{Tw}_1 = \Delta$, and $\mathrm{Tw}_{r+2} = 2^{8 \mathrm{Tw}_r}$. -/
def tw (delta : ℕ) : ℕ → ℕ
  | 0 => delta
  | 1 => delta
  | r + 2 => 2 ^ (8 * tw delta r)

@[simp, grind =] lemma tw_zero (delta : ℕ) : tw delta 0 = delta := rfl
@[simp, grind =] lemma tw_one (delta : ℕ) : tw delta 1 = delta := rfl
@[simp, grind =] lemma tw_add_two (delta r : ℕ) : tw delta (r + 2) = 2 ^ (8 * tw delta r) := rfl

/-- Even-odd parity equality $\mathrm{Tw}_{2k+1} = \mathrm{Tw}_{2k}$. -/
lemma tw_two_mul_add_one (delta k : ℕ) : tw delta (2 * k + 1) = tw delta (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
    have h0 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, h0, tw_add_two, tw_add_two, ih]

/-- Inequality `(4a)`: $\Delta \le \mathrm{Tw}_r$ for all $r$. -/
lemma const_ineq_a (delta r : ℕ) : delta ≤ tw delta r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp
    | 1 => simp
    | r + 2 =>
      rw [tw_add_two]
      have h1 : delta ≤ tw delta r := ih r (by omega)
      have h2 : tw delta r < 2 ^ (8 * tw delta r) :=
        lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by norm_num))
      exact h1.trans h2.le

/-- Positivity of `tw delta r` when `1 ≤ delta`. -/
lemma tw_pos {delta : ℕ} (hdelta : 1 ≤ delta) (r : ℕ) : 1 ≤ tw delta r :=
  hdelta.trans (const_ineq_a delta r)

/-- Monotonicity of `tw delta r` in `r`. -/
lemma tw_mono (delta : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : tw delta r₁ ≤ tw delta r₂ := by
  have hstep : ∀ r : ℕ, tw delta r ≤ tw delta (r + 1) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      match r with
      | 0 => simp
      | 1 =>
        rw [tw_one, tw_add_two, tw_zero]
        exact (Nat.lt_pow_self (by norm_num)).le.trans' (by omega)
      | r + 2 =>
        rw [show r + 2 + 1 = r + 1 + 2 by omega, tw_add_two, tw_add_two]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 8 (ih r (by omega)))
  induction hr with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (hstep m)

/-- Clamping factor $\beta_r = 4 \mathrm{Tw}_r$. -/
def betaConst (delta r : ℕ) : ℕ := 4 * tw delta r

@[simp, grind =] lemma betaConst_def (delta r : ℕ) : betaConst delta r = 4 * tw delta r := rfl

/-- Target cohort size $W = \lfloor d / (64 \Delta^2 \mathrm{Tw}_{\Delta - 1}) \rfloor$ where
$\Delta = \log^* d$. -/
noncomputable def cohortSize (d : ℕ) : ℕ :=
  let delta := logStar d
  d / (64 * delta ^ 2 * tw delta (delta - 1))

lemma cohortSize_def (d : ℕ) :
    cohortSize d = d / (64 * (logStar d) ^ 2 * tw (logStar d) (logStar d - 1)) := rfl

/-- Cohort discrepancy error bound $R_D = (D - 2) 2^D - (2^D - 1)\Delta + 2$
(`\eqref{eq:Rddef}`). -/
def rConst (delta D : ℕ) : ℤ :=
  ((D : ℤ) - 2) * (2 : ℤ) ^ D - ((2 : ℤ) ^ D - 1) * (delta : ℤ) + 2

lemma rConst_def (delta D : ℕ) :
    rConst delta D = ((D : ℤ) - 2) * (2 : ℤ) ^ D - ((2 : ℤ) ^ D - 1) * (delta : ℤ) + 2 := rfl

@[simp] lemma rConst_zero (delta : ℕ) : rConst delta 0 = 0 := by simp [rConst_def]

/-- Recurrence $2 R_D - R_{D + 1} = \Delta + 2 - 2^{D + 1}$ used in the cohort tournament
analysis. -/
lemma two_mul_rConst_sub_succ (delta D : ℕ) :
    2 * rConst delta D - rConst delta (D + 1) = (delta : ℤ) + 2 - (2 : ℤ) ^ (D + 1) := by
  simp only [rConst_def, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- Helper bound for `rConst` used in Invariant 2 (`verif{i:benign}`) and Step 5
(`verif{i:Gchip}`): for `1 ≤ delta` and `D ≤ 4 * tw delta r`,
`-2 * rConst delta D + delta ≤ 2 ^ (4 * tw delta r) * delta`. -/
lemma neg_two_mul_rConst_add_le {delta r D : ℕ} (hdelta : 1 ≤ delta) (hD : D ≤ 4 * tw delta r) :
    -2 * rConst delta D + (delta : ℤ) ≤ (2 : ℤ) ^ (4 * tw delta r) * (delta : ℤ) := by
  have hexpand :
      -2 * rConst delta D + (delta : ℤ) =
        (2 : ℤ) ^ D * ((2 : ℤ) * (delta : ℤ) + 4 - 2 * (D : ℤ)) - ((delta : ℤ) + 4) := by
    simp only [rConst_def]
    ring
  rw [hexpand]
  by_cases hDle : D ≤ delta + 2
  · by_cases h4 : 4 ≤ delta
    · have hpos_pow : (0 : ℤ) ≤ (2 : ℤ) ^ D := by positivity
      have hpow_le : (2 : ℤ) ^ D ≤ (2 : ℤ) ^ (delta + 2) :=
        pow_le_pow_right₀ (by norm_num) hDle
      have hcoeff : (2 : ℤ) * (delta : ℤ) + 4 - 2 * (D : ℤ) ≤ 2 * (delta : ℤ) + 4 := by omega
      have h1 : (2 : ℤ) ^ D * ((2 : ℤ) * (delta : ℤ) + 4 - 2 * (D : ℤ)) ≤
          (2 : ℤ) ^ (delta + 2) * (2 * (delta : ℤ) + 4) := by
        by_cases hneg : 0 ≤ (2 : ℤ) * (delta : ℤ) + 4 - 2 * (D : ℤ)
        · exact mul_le_mul hpow_le hcoeff hneg (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos hpos_pow (by omega)).trans (by positivity)
      have h2d4 : (2 : ℤ) * (delta : ℤ) + 4 ≤ 4 * (delta : ℤ) := by omega
      have hmul1 : (2 : ℤ) ^ (delta + 2) * ((2 : ℤ) * (delta : ℤ) + 4) ≤
          (2 : ℤ) ^ (delta + 2) * (4 * (delta : ℤ)) :=
        mul_le_mul_of_nonneg_left h2d4 (by positivity)
      have hpow_eq :
          (2 : ℤ) ^ (delta + 2) * (4 * (delta : ℤ)) = (2 : ℤ) ^ (delta + 4) * (delta : ℤ) := by
        rw [show delta + 4 = (delta + 2) + 2 by omega, pow_add]; ring
      have htw : delta ≤ tw delta r := const_ineq_a delta r
      have hpow_le2 : (2 : ℤ) ^ (delta + 4) ≤ (2 : ℤ) ^ (4 * tw delta r) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul2 : (2 : ℤ) ^ (delta + 4) * (delta : ℤ) ≤ (2 : ℤ) ^ (4 * tw delta r) * (delta : ℤ) :=
        mul_le_mul_of_nonneg_right hpow_le2 (by positivity)
      linarith
    · have hdelta_cases : delta = 1 ∨ delta = 2 ∨ delta = 3 := by omega
      rcases hdelta_cases with rfl | rfl | rfl
      · have hD3 : D ≤ 3 := by omega
        have hpow_rhs : (2 : ℤ) ^ 4 * (1 : ℤ) ≤ (2 : ℤ) ^ (4 * tw 1 r) * (1 : ℤ) := by
          have : 4 ≤ 4 * tw 1 r := by have := const_ineq_a 1 r; omega
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) this) (by norm_num)
        interval_cases D <;> norm_num at * <;> omega
      · have hD4 : D ≤ 4 := by omega
        have hpow_rhs : (2 : ℤ) ^ 8 * (2 : ℤ) ≤ (2 : ℤ) ^ (4 * tw 2 r) * (2 : ℤ) := by
          have : 8 ≤ 4 * tw 2 r := by have := const_ineq_a 2 r; omega
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) this) (by norm_num)
        interval_cases D <;> norm_num at * <;> omega
      · have hD5 : D ≤ 5 := by omega
        have hpow_rhs : (2 : ℤ) ^ 12 * (3 : ℤ) ≤ (2 : ℤ) ^ (4 * tw 3 r) * (3 : ℤ) := by
          have : 12 ≤ 4 * tw 3 r := by have := const_ineq_a 3 r; omega
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) this) (by norm_num)
        interval_cases D <;> norm_num at * <;> omega
  · have hle0 : (2 : ℤ) * (delta : ℤ) + 4 - 2 * (D : ℤ) ≤ 0 := by omega
    have hmul : (2 : ℤ) ^ D * ((2 : ℤ) * (delta : ℤ) + 4 - 2 * (D : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
    have hrhs : (0 : ℤ) ≤ (2 : ℤ) ^ (4 * tw delta r) * (delta : ℤ) := by positivity
    linarith

/-- Inequality `(4b)`: $\mathrm{Tw}_r + \Delta < \beta_r (1 - \alpha)$ whenever $\Delta \ge 1$. -/
lemma const_ineq_b {delta : ℕ} (hdelta : 1 ≤ delta) (r : ℕ) :
    (tw delta r : ℝ) + (delta : ℝ) < (betaConst delta r : ℝ) * (1 - alphaConst) := by
  have h1 : (delta : ℝ) ≤ tw delta r := by exact_mod_cast const_ineq_a delta r
  have hpos : (0 : ℝ) < tw delta r := by exact_mod_cast tw_pos hdelta r
  simp only [betaConst_def, alphaConst_def, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Inequality `(4c)`: $(\beta_r + 1)\alpha + \mathrm{Tw}_r + \Delta \le 4\mathrm{Tw}_r$ whenever
$\Delta \ge 1$. -/
lemma const_ineq_c {delta : ℕ} (hdelta : 1 ≤ delta) (r : ℕ) :
    ((betaConst delta r : ℝ) + 1) * alphaConst + (tw delta r : ℝ) + (delta : ℝ) ≤
      4 * (tw delta r : ℝ) := by
  have h1 : (delta : ℝ) ≤ tw delta r := by exact_mod_cast const_ineq_a delta r
  have hpos : (1 : ℝ) ≤ tw delta r := by exact_mod_cast tw_pos hdelta r
  simp only [betaConst_def, alphaConst_def, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Inequality `(4d)`: $16\mathrm{Tw}_r \le 2^{16\mathrm{Tw}_{r-2}}$ for $2 \le r$ when
$1 \le \Delta$. -/
lemma const_ineq_d {delta : ℕ} (hdelta : 1 ≤ delta) {r : ℕ} (hr : 2 ≤ r) :
    16 * tw delta r ≤ 2 ^ (16 * tw delta (r - 2)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, tw_add_two]
  have htw : 1 ≤ tw delta r' := tw_pos hdelta r'
  calc
    16 * 2 ^ (8 * tw delta r')
      = 2 ^ 4 * 2 ^ (8 * tw delta r') := by norm_num
    _ = 2 ^ (8 * tw delta r' + 4) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ (16 * tw delta r') := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Inductive `log*` bound for `16 * Tw_r`:
`logStar (16 * tw delta r) ≤ r / 2 + logStar (16 * delta)`. -/
lemma logStar_sixteen_mul_tw_le {delta : ℕ} (hdelta : 1 ≤ delta) (r : ℕ) :
    logStar ((16 * tw delta r : ℕ) : ℝ) ≤ r / 2 + logStar ((16 * delta : ℕ) : ℝ) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => simp [tw_zero]
    | 1 => simp [tw_one]
    | r + 2 =>
      rw [tw_add_two]
      have htw_pos : 1 ≤ tw delta r := tw_pos hdelta r
      have hpow_eq : 16 * 2 ^ (8 * tw delta r) = 2 ^ (8 * tw delta r + 4) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, add_comm]
      have hgt1 : 2 ≤ 8 * tw delta r + 4 := by omega
      have hlog : logStar ((16 * 2 ^ (8 * tw delta r) : ℕ) : ℝ) =
          logStar ((8 * tw delta r + 4 : ℕ) : ℝ) + 1 := by
        rw [hpow_eq, logStar_two_pow_nat hgt1]
      have hmono : logStar ((8 * tw delta r + 4 : ℕ) : ℝ) ≤
          logStar ((16 * tw delta r : ℕ) : ℝ) :=
        logStar_mono (by positivity)
          (by exact_mod_cast (by omega : 8 * tw delta r + 4 ≤ 16 * tw delta r))
      have ih_r := ih r (by omega)
      rw [hlog]
      omega

/-- Key numerical bound: for $\Delta \ge 12$, `logStar (16 * delta) ≤ (delta - 4) / 2`. -/
lemma logStar_sixteen_mul_le_of_twelve_le {delta : ℕ} (hdelta : 12 ≤ delta) :
    logStar ((16 * delta : ℕ) : ℝ) ≤ (delta - 4) / 2 := by
  have h16_pos : (0 : ℝ) < ((16 * delta : ℕ) : ℝ) := by positivity
  by_cases h4 : delta ≤ 4096
  · have hle : ((16 * delta : ℕ) : ℝ) ≤ (towerExp 4 : ℝ) := by
      rw [towerExp_four]
      exact_mod_cast (by omega : 16 * delta ≤ 65536)
    have hls : logStar ((16 * delta : ℕ) : ℝ) ≤ 4 := (logStar_le_iff h16_pos 4).mpr hle
    omega
  · push Not at h4
    set k := logStar ((16 * delta : ℕ) : ℝ)
    have hk_ge5 : 5 ≤ k := by
      by_contra hlt
      have hle4 : logStar ((16 * delta : ℕ) : ℝ) ≤ 4 := by omega
      have := (logStar_le_iff h16_pos 4).mp hle4
      rw [towerExp_four] at this
      have hnat : 16 * delta ≤ 65536 := by exact_mod_cast this
      omega
    have hk_gt : towerExp (k - 1) < 16 * delta := by
      exact_mod_cast (lt_logStar_iff h16_pos (k - 1)).mp (by omega)
    have htower_lb : ∀ m : ℕ, 4 ≤ m → 16 * (2 * m + 6) ≤ towerExp m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rw [towerExp_four]; norm_num
      | succ m hm ih =>
        rw [towerExp_succ]
        have hlin : 16 * (2 * (m + 1) + 6) ≤ 2 ^ (2 * m + 5) := by
          clear ih hk_gt
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ n hn ihn =>
            have hstep : 16 * (2 * (n + 2) + 6) ≤ 2 * (16 * (2 * (n + 1) + 6)) := by omega
            have hpow : 2 ^ (2 * (n + 1) + 5) = 2 * 2 * 2 ^ (2 * n + 5) := by
              rw [show 2 * (n + 1) + 5 = (2 * n + 5) + 2 by omega, pow_add]; ring
            omega
        have hexp : 2 * m + 5 ≤ 16 * (2 * m + 6) := by omega
        exact hlin.trans ((Nat.pow_le_pow_right (by norm_num) hexp).trans
          (Nat.pow_le_pow_right (by norm_num) ih))
    have hlb := htower_lb (k - 1) (by omega)
    have : 2 * (k - 1) + 6 < delta := by omega
    omega

/-- Stronger `log*` bound `logStar (16 * tw delta (delta - 1)) ≤ delta - 3` for `12 ≤ logStar d`. -/
lemma logStar_sixteen_mul_tw_pred_le {d : ℕ} (hd : 12 ≤ logStar d) :
    logStar ((16 * tw (logStar d) (logStar d - 1) : ℕ) : ℝ) ≤ logStar d - 3 := by
  have h1 : 1 ≤ logStar d := by omega
  have hle1 := logStar_sixteen_mul_tw_le h1 (logStar d - 1)
  have hle2 := logStar_sixteen_mul_le_of_twelve_le hd
  omega

/-- Repaired inequality `(4e)`: $\mathrm{Tw}_{\Delta - 1} \le \log_2 \log_2 d$ whenever
$12 \le \Delta = \log^* d$. -/
lemma const_ineq_e {d : ℕ} (hd : 12 ≤ logStar d) :
    (tw (logStar d) (logStar d - 1) : ℝ) ≤ Real.logb 2 (Real.logb 2 d) := by
  have hpos : 0 < tw (logStar d) (logStar d - 1) := tw_pos (by omega) _
  have hmono : logStar ((tw (logStar d) (logStar d - 1) : ℕ) : ℝ) ≤
      logStar ((16 * tw (logStar d) (logStar d - 1) : ℕ) : ℝ) :=
    logStar_mono (by positivity)
      (by exact_mod_cast (by omega : tw (logStar d) (logStar d - 1) ≤
        16 * tw (logStar d) (logStar d - 1)))
  exact le_logb_logb_of_logStar_le hpos (by omega)
    (hmono.trans (logStar_sixteen_mul_tw_pred_le hd))

/-- Doubly-exponential form of `(4e)`: `2 ^ (2 ^ (16 * tw delta (delta - 1))) < d` for
`12 ≤ logStar d`. -/
lemma pow_pow_sixteen_tw_lt {d : ℕ} (hd : 12 ≤ logStar d) :
    2 ^ (2 ^ (16 * tw (logStar d) (logStar d - 1))) < d :=
  pow_pow_lt_of_logStar_le (by have := tw_pos (by omega : 1 ≤ logStar d) (logStar d - 1); omega)
    (by omega) (logStar_sixteen_mul_tw_pred_le hd)

/-- Linear slackness `16 * tw delta (delta - 1) < d` from `12 ≤ logStar d`. -/
lemma sixteen_tw_lt_d {d : ℕ} (hd : 12 ≤ logStar d) :
    16 * tw (logStar d) (logStar d - 1) < d := by
  have h1 := pow_pow_sixteen_tw_lt hd
  set m := 16 * tw (logStar d) (logStar d - 1)
  have hm_lt1 : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
  have hm_lt2 : 2 ^ m < 2 ^ (2 ^ m) := Nat.lt_pow_self (by norm_num)
  omega

/-- Inequality `(4f)`: $2\mathrm{Tw}_{\Delta - 1} + (2 - \alpha)\Delta \le \alpha d$ whenever
$12 \le \Delta = \log^* d$. -/
lemma const_ineq_f {d : ℕ} (hd : 12 ≤ logStar d) :
    2 * (tw (logStar d) (logStar d - 1) : ℝ) + (2 - alphaConst) * (logStar d : ℝ) ≤
      alphaConst * (d : ℝ) := by
  set delta := logStar d
  set T := tw delta (delta - 1)
  have hT_delta : delta ≤ T := const_ineq_a delta (delta - 1)
  have h16T : 16 * T < d := sixteen_tw_lt_d hd
  have hreal : (16 : ℝ) * T ≤ d := by exact_mod_cast h16T.le
  have hdelta_real : (delta : ℝ) ≤ T := by exact_mod_cast hT_delta
  rw [alphaConst_def]
  linarith

/-- Inequality `(4g)`: $d \ge W \Delta (\Delta + 2\mathrm{Tw}_{\Delta - 1} + 2)(8 + 4\Delta)$
whenever $12 \le \Delta = \log^* d$. -/
lemma const_ineq_g {d : ℕ} (hd : 12 ≤ logStar d) :
    cohortSize d * logStar d * (logStar d + 2 * tw (logStar d) (logStar d - 1) + 2) *
      (8 + 4 * logStar d) ≤ d := by
  set delta := logStar d
  set T := tw delta (delta - 1)
  have hdelta_le_T : delta ≤ T := const_ineq_a delta (delta - 1)
  have h12 : 12 ≤ T := hd.trans hdelta_le_T
  have hterm1 : delta + 2 * T + 2 ≤ 4 * T := by omega
  have hterm2 : 8 + 4 * delta ≤ 5 * delta := by omega
  have hprod : (delta + 2 * T + 2) * (8 + 4 * delta) ≤ 4 * T * (5 * delta) :=
    Nat.mul_le_mul hterm1 hterm2
  have hprod2 : delta * ((delta + 2 * T + 2) * (8 + 4 * delta)) ≤ 64 * delta ^ 2 * T := by
    calc
      delta * ((delta + 2 * T + 2) * (8 + 4 * delta))
        ≤ delta * (4 * T * (5 * delta)) := Nat.mul_le_mul_left delta hprod
      _ = 20 * delta ^ 2 * T := by ring
      _ ≤ 64 * delta ^ 2 * T := by nlinarith
  have hW : cohortSize d * (64 * delta ^ 2 * T) ≤ d := by
    rw [cohortSize_def]
    exact Nat.div_mul_le_self d (64 * delta ^ 2 * T)
  calc
    cohortSize d * delta * (delta + 2 * T + 2) * (8 + 4 * delta)
      = cohortSize d * (delta * ((delta + 2 * T + 2) * (8 + 4 * delta))) := by ring
    _ ≤ cohortSize d * (64 * delta ^ 2 * T) := Nat.mul_le_mul_left _ hprod2
    _ ≤ d := hW

/-- Inequality `(4h)`: $2^{8 \mathrm{Tw}_r + 6} \mathrm{Tw}_r < W$ for all $r < \Delta$ whenever
$12 \le \Delta = \log^* d$. -/
lemma const_ineq_h {d r : ℕ} (hd : 12 ≤ logStar d) (hr : r < logStar d) :
    2 ^ (8 * tw (logStar d) r + 6) * tw (logStar d) r < cohortSize d := by
  set delta := logStar d
  set T := tw delta (delta - 1)
  have hTw_le : tw delta r ≤ T := tw_mono delta (by omega)
  have h12 : 12 ≤ T := hd.trans (const_ineq_a delta (delta - 1))
  have hdelta_le_T : delta ≤ T := const_ineq_a delta (delta - 1)
  have hden_pos : 0 < 64 * delta ^ 2 * T := by positivity
  rw [cohortSize_def, Nat.lt_div_iff_mul_lt hden_pos]
  have hpow_le : 2 ^ (8 * tw delta r + 6) ≤ 2 ^ (8 * T + 6) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlhs : (2 ^ (8 * tw delta r + 6) * tw delta r + 1) * (64 * delta ^ 2 * T) ≤
      (2 ^ (8 * T + 6) * T + 1) * (64 * T ^ 3) := by
    have h1 : 2 ^ (8 * tw delta r + 6) * tw delta r + 1 ≤ 2 ^ (8 * T + 6) * T + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hpow_le hTw_le) 1
    have h2 : 64 * delta ^ 2 * T ≤ 64 * T ^ 3 := by
      have : delta ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hdelta_le_T 2
      nlinarith
    exact Nat.mul_le_mul h1 h2
  have hpow_T : T ≤ 2 ^ T := (Nat.lt_pow_self (by norm_num)).le
  have hbound_pow : (2 ^ (8 * T + 6) * T + 1) * (64 * T ^ 3) ≤ 2 ^ (14 * T) := by
    have h1_le : 1 ≤ 2 ^ (8 * T + 6) * T := Nat.mul_pos (pow_pos (by norm_num) _) (by omega)
    have hfirst : 2 ^ (8 * T + 6) * T + 1 ≤ 2 * (2 ^ (8 * T + 6) * T) := by omega
    have hprod1 : (2 ^ (8 * T + 6) * T + 1) * (64 * T ^ 3) ≤
        2 ^ (8 * T + 6) * (128 * T ^ 4) := by
      calc
        (2 ^ (8 * T + 6) * T + 1) * (64 * T ^ 3)
          ≤ (2 * (2 ^ (8 * T + 6) * T)) * (64 * T ^ 3) := Nat.mul_le_mul_right _ hfirst
        _ = 2 ^ (8 * T + 6) * (128 * T ^ 4) := by ring
    have hT4 : 128 * T ^ 4 ≤ 2 ^ (4 * T + 7) := by
      have h128 : 128 = 2 ^ 7 := by norm_num
      have hTpow : T ^ 4 ≤ (2 ^ T) ^ 4 := Nat.pow_le_pow_left hpow_T 4
      have hpow_sq : (2 ^ T) ^ 4 = 2 ^ (4 * T) := by rw [← pow_mul, mul_comm]
      calc
        128 * T ^ 4 ≤ 2 ^ 7 * 2 ^ (4 * T) := by
          rw [h128, ← hpow_sq]; exact Nat.mul_le_mul_left _ hTpow
        _ = 2 ^ (4 * T + 7) := by rw [← pow_add, add_comm]
    have hpow_exp : 2 ^ (8 * T + 6) * 2 ^ (4 * T + 7) ≤ 2 ^ (14 * T) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hprod1.trans ((Nat.mul_le_mul_left _ hT4).trans hpow_exp)
  have hpow_big : 2 ^ (14 * T) < 2 ^ (2 ^ (16 * T)) := by
    refine Nat.pow_lt_pow_right (by norm_num) ?_
    have h16 : 14 * T < 2 ^ (T + 4) := by
      calc
        14 * T < 16 * T := by omega
        _ ≤ 2 ^ 4 * 2 ^ T := Nat.mul_le_mul_left 16 hpow_T
        _ = 2 ^ (T + 4) := by rw [← pow_add, add_comm]
    exact h16.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hstrict : (2 ^ (8 * tw delta r + 6) * tw delta r + 1) * (64 * delta ^ 2 * T) < d :=
    (hlhs.trans hbound_pow).trans_lt (hpow_big.trans (pow_pow_sixteen_tw_lt hd))
  rw [add_mul, one_mul] at hstrict
  exact Nat.lt_sub_of_add_lt (lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) _) hstrict)

/-- Positivity of `cohortSize d` whenever `12 ≤ logStar d`. -/
lemma cohortSize_pos {d : ℕ} (hd : 12 ≤ logStar d) : 0 < cohortSize d :=
  lt_of_le_of_lt (Nat.zero_le _) (const_ineq_h hd (by omega : 0 < logStar d))

/-- Inequality `(4j)`: $\mathrm{Tw}_{r + 2} \ge 2^{4\mathrm{Tw}_r + 1} \beta_r \alpha +
2^{4\mathrm{Tw}_r + 1}\mathrm{Tw}_r + 2^{4\mathrm{Tw}_r}\Delta$ whenever $\Delta \ge 1$. -/
lemma const_ineq_j {delta : ℕ} (hdelta : 1 ≤ delta) (r : ℕ) :
    (2 : ℝ) ^ (4 * tw delta r + 1) * (betaConst delta r : ℝ) * alphaConst +
      (2 : ℝ) ^ (4 * tw delta r + 1) * (tw delta r : ℝ) +
      (2 : ℝ) ^ (4 * tw delta r) * (delta : ℝ) ≤ (tw delta (r + 2) : ℝ) := by
  have h1 : delta ≤ tw delta r := const_ineq_a delta r
  have hpos : 1 ≤ tw delta r := hdelta.trans h1
  have hpow : 5 * tw delta r ≤ 2 ^ (4 * tw delta r) := by
    have hT : tw delta r ≤ 2 ^ tw delta r := (Nat.lt_pow_self (by norm_num)).le
    by_cases htw1 : tw delta r = 1
    · rw [htw1]; norm_num
    · have h5 : 5 * tw delta r ≤ 2 ^ (tw delta r + 3) := by
        calc
          5 * tw delta r ≤ 8 * tw delta r := by omega
          _ ≤ 2 ^ 3 * 2 ^ tw delta r := Nat.mul_le_mul_left 8 hT
          _ = 2 ^ (tw delta r + 3) := by rw [← pow_add, add_comm]
      exact h5.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hnat : 2 ^ (4 * tw delta r) * (5 * tw delta r) ≤ 2 ^ (8 * tw delta r) := by
    have hmul : 2 ^ (4 * tw delta r) * (5 * tw delta r) ≤
        2 ^ (4 * tw delta r) * 2 ^ (4 * tw delta r) :=
      Nat.mul_le_mul_left _ hpow
    rwa [← pow_add, show 4 * tw delta r + 4 * tw delta r = 8 * tw delta r by omega] at hmul
  have hnat_real : ((2 ^ (4 * tw delta r) * (5 * tw delta r) : ℕ) : ℝ) ≤
      (tw delta (r + 2) : ℝ) := by
    rw [tw_add_two]
    exact_mod_cast hnat
  simp only [betaConst_def, alphaConst_def, Nat.cast_mul, Nat.cast_ofNat]
  push_cast at hnat_real
  have hdelta_real : (delta : ℝ) ≤ tw delta r := by exact_mod_cast h1
  have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * tw delta r) := by positivity
  rw [pow_succ']
  nlinarith

/-- Inequality `(4i)`: $(1 - \tfrac{1}{2}\alpha)(2d - \Delta) \ge (1 - \tfrac{1}{2}\alpha)d +
2^{4\mathrm{Tw}_r + 1} \beta_r \alpha + 2^{4\mathrm{Tw}_r + 1}\mathrm{Tw}_r +
2^{4\mathrm{Tw}_r}\Delta$ for all $r < \Delta$ whenever $12 \le \Delta = \log^* d$. -/
lemma const_ineq_i {d r : ℕ} (hd : 12 ≤ logStar d) (hr : r < logStar d) :
    (1 - alphaConst / 2) * (d : ℝ) +
      (2 : ℝ) ^ (4 * tw (logStar d) r + 1) * (betaConst (logStar d) r : ℝ) * alphaConst +
      (2 : ℝ) ^ (4 * tw (logStar d) r + 1) * (tw (logStar d) r : ℝ) +
      (2 : ℝ) ^ (4 * tw (logStar d) r) * (logStar d : ℝ) ≤
      (1 - alphaConst / 2) * (2 * (d : ℝ) - (logStar d : ℝ)) := by
  set delta := logStar d
  have hj := const_ineq_j (by omega : 1 ≤ delta) r
  have hh := const_ineq_h hd hr
  have htw_lt_W : tw delta (r + 2) < cohortSize d := by
    rw [tw_add_two]
    have hpos : 1 ≤ tw delta r := tw_pos (by omega) r
    have hpow : 2 ^ (8 * tw delta r) ≤ 2 ^ (8 * tw delta r + 6) * tw delta r := by
      calc
        2 ^ (8 * tw delta r) ≤ 2 ^ (8 * tw delta r + 6) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ (8 * tw delta r + 6) * tw delta r := Nat.le_mul_of_pos_right _ hpos
    exact hpow.trans_lt hh
  have hdelta_le_d : (delta : ℝ) ≤ (1 / 2 : ℝ) * (d : ℝ) := by
    have h16 := sixteen_tw_lt_d hd
    have ha : delta ≤ tw delta (delta - 1) := const_ineq_a delta (delta - 1)
    have h2 : 2 * delta ≤ d := by nlinarith
    have h2r : 2 * (delta : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
    linarith
  have h64 : 64 * tw delta (r + 2) ≤ d := by
    have hlt_cs : tw delta (r + 2) ≤ cohortSize d := htw_lt_W.le
    have h1 : 64 ≤ 64 * delta ^ 2 * tw delta (delta - 1) := by
      have htw1 : 1 ≤ tw delta (delta - 1) := tw_pos (by omega) (delta - 1)
      have hsq : 1 ≤ delta ^ 2 := by change 1 ≤ (logStar d) ^ 2; nlinarith
      nlinarith
    calc
      64 * tw delta (r + 2) ≤ (64 * delta ^ 2 * tw delta (delta - 1)) * cohortSize d :=
        Nat.mul_le_mul h1 hlt_cs
      _ ≤ d := by rw [mul_comm, cohortSize_def]; exact Nat.div_mul_le_self d _
  have h64r : (64 : ℝ) * tw delta (r + 2) ≤ d := by exact_mod_cast h64
  have htw_real : (tw delta (r + 2) : ℝ) ≤ (1 / 64 : ℝ) * (d : ℝ) := by linarith
  have h78 : (tw delta (r + 2) : ℝ) ≤ (7 / 8 : ℝ) * ((d : ℝ) - (delta : ℝ)) := by linarith
  have hj' : (2 : ℝ) ^ (4 * tw delta r + 1) * (betaConst delta r : ℝ) * (1 / 4) +
      (2 : ℝ) ^ (4 * tw delta r + 1) * (tw delta r : ℝ) +
      (2 : ℝ) ^ (4 * tw delta r) * (delta : ℝ) ≤ (tw delta (r + 2) : ℝ) := by
    simpa [alphaConst_def] using hj
  rw [alphaConst_def]
  linarith

end AlgorithmConstants

end Papers.arxiv_1306_6081

