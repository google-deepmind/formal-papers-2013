module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Boros and Eszter Gselmann, "Hyers--Ulam stability of derivations and linear functions",
arXiv:1307.0638v1 (2013-07-02; DOI: 10.1007/s00010-010-0026-1),
https://arxiv.org/abs/1307.0638v1.
Original paper copyright (c) 2013 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.FunctionalEquation.CauchyDifference
public import PaperLib.Analysis.FunctionalEquation.DAlembert
public import PaperLib.Analysis.FunctionalEquation.DyadicMidpoint
public import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy
public import PaperLib.Analysis.FunctionalEquation.HyersUlam
public import PaperLib.Analysis.FunctionalEquation.KannappanKurepa
public import PaperLib.Analysis.FunctionalEquation.Multiadditive

/-!
# Section 1 Preliminaries (`arxiv-1307.0638`)

This module exposes the Section 1 preliminary results for Boros and Gselmann,
*Hyers--Ulam stability of derivations and linear functions* (`arXiv:1307.0638`), re-exporting
`PaperLib.Analysis.FunctionalEquation` (`Real.IsAdditiveDerivation`,
`Real.exists_derivation_ne_zero`, `Real.exists_eq_mul_prod_of_isMultiadditive_of_continuous`,
`Real.continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos`,
`Real.continuous_of_isMultiadditive_of_bddBelow_nullMeasurableSet_volume_pos`,
`GroupPolynomial.IsMultiadditive.fwdDiffList_ofFn_diag`,
`GroupPolynomial.IsMultiadditive.fwdDiffList_ofFn_diag_eq_zero_of_lt`, and
`Real.kannappan_kurepa`) together with the exact Section 1 paper interfaces.

## Main declarations

- `Papers.arxiv_1307_0638.exists_eq_mul_prod_of_isMultiadditive_of_continuous`: representation of
  continuous `p`-additive functions on `Fin p → ℝ` (Theorem 1.2).
- `Papers.arxiv_1307_0638.continuous_of_isMultiadditive_of_bddAbove_or_bddBelow`: combined upper-
  or lower-bounded automatic continuity for `p`-additive functions on `Fin p → ℝ` (Theorem 1.3).
- `Papers.arxiv_1307_0638.IsMultiadditive.fwdDiffList_ofFn_diag_of_le`: unified piecewise forward
  difference formula for the diagonal of a symmetric `p`-additive map (Lemma 1.4).
- `Papers.arxiv_1307_0638.kannappan_kurepa_isAdditiveDerivation`: constructive
  `Real.IsAdditiveDerivation` form of the Kannappan–Kurepa characterization (Theorem 1.5).

## Source correspondence

- `main.tex` (Section 1):
  - Definition 1.1: `Real.IsAdditiveDerivation`, `Real.exists_derivation_ne_zero`,
    `Real.derivation_of_pow_eq`, `Real.jurkat_kurepa_linear_of_inv`,
    `Real.maksa_inset_derivation_of_inv_neg`.
  - Theorem 1.2: `Papers.arxiv_1307_0638.exists_eq_mul_prod_of_isMultiadditive_of_continuous`.
  - Theorem 1.3: `Papers.arxiv_1307_0638.continuous_of_isMultiadditive_of_bddAbove_or_bddBelow`.
  - Lemma 1.4: `Papers.arxiv_1307_0638.IsMultiadditive.fwdDiffList_ofFn_diag_of_le`.
  - Theorem 1.5: `Real.kannappan_kurepa`,
    `Papers.arxiv_1307_0638.kannappan_kurepa_isAdditiveDerivation`.
-/

@[expose] public section

namespace Papers.arxiv_1307_0638

open MeasureTheory Real

/-- **Representation of Continuous Multiadditive Maps.** Any continuous `p`-additive function
`f : (Fin p → ℝ) → ℝ` is of the form `f x = c * ∏ i, x i` for some constant `c : ℝ`. -/
theorem exists_eq_mul_prod_of_isMultiadditive_of_continuous {p : ℕ} {f : (Fin p → ℝ) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive f) (hcont : Continuous f) :
    ∃ c : ℝ, ∀ x : Fin p → ℝ, f x = c * ∏ i : Fin p, x i :=
  ⟨f (fun _ ↦ 1), Real.isMultiadditive_eq_mul_prod_of_continuous hf hcont⟩

/-- **Automatic Continuity of One-Sided Bounded Multiadditive Maps.** If a `p`-additive function
`f : (Fin p → ℝ) → ℝ` is bounded above or bounded below on a Lebesgue null-measurable set `T` of
strictly positive Lebesgue measure, then `f` is continuous on `Fin p → ℝ`. -/
theorem continuous_of_isMultiadditive_of_bddAbove_or_bddBelow {p : ℕ} {f : (Fin p → ℝ) → ℝ}
    (hf : GroupPolynomial.IsMultiadditive f) {T : Set (Fin p → ℝ)}
    (hTm : NullMeasurableSet T volume) (hTpos : 0 < volume T)
    (hbdd : (∃ M : ℝ, ∀ x ∈ T, f x ≤ M) ∨ (∃ m : ℝ, ∀ x ∈ T, m ≤ f x)) :
    Continuous f := by
  rcases hbdd with ⟨M, hM⟩ | ⟨m, hm⟩
  · exact continuous_of_isMultiadditive_of_bddAbove_nullMeasurableSet_volume_pos hf hTm hTpos hM
  · exact continuous_of_isMultiadditive_of_bddBelow_nullMeasurableSet_volume_pos hf hTm hTpos hm

/-- **Kannappan–Kurepa Theorem (Constructive Derivation Form).** Let `f, g : ℝ →+ ℝ` be additive
functions and `n, m : ℤ` be distinct nonzero integers satisfying
`f (x ^ n) = x ^ (n - m) * g (x ^ m)` for all `x ≠ 0`. Then `x ↦ f x - f 1 * x` and
`x ↦ g x - g 1 * x` are additive real derivations satisfying
`(n : ℝ) * (f x - f 1 * x) = (m : ℝ) * (g x - g 1 * x)` for all `x : ℝ`. -/
theorem kannappan_kurepa_isAdditiveDerivation {f g : ℝ →+ ℝ} {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hnm : n ≠ m) (h : ∀ x : ℝ, x ≠ 0 → f (x ^ n) = x ^ (n - m) * g (x ^ m)) :
    IsAdditiveDerivation (fun x ↦ f x - f 1 * x) ∧
      IsAdditiveDerivation (fun x ↦ g x - g 1 * x) ∧
      ∀ x : ℝ, (n : ℝ) * (f x - f 1 * x) = (m : ℝ) * (g x - g 1 * x) := by
  obtain ⟨F, G, hrel, hfF, hgG⟩ := kannappan_kurepa hn hm hnm h
  have hF_eq : (fun x ↦ f x - f 1 * x) = (F : ℝ → ℝ) := funext fun x ↦ by linarith [hfF x]
  have hG_eq : (fun x ↦ g x - g 1 * x) = (G : ℝ → ℝ) := funext fun x ↦ by linarith [hgG x]
  refine ⟨(isAdditiveDerivation_iff_exists_derivation _).mpr ⟨F, fun x ↦ congrFun hF_eq x⟩,
    (isAdditiveDerivation_iff_exists_derivation _).mpr ⟨G, fun x ↦ congrFun hG_eq x⟩,
    fun x ↦ by rw [congrFun hF_eq x, congrFun hG_eq x]; exact hrel x⟩

/-- **Mixed Forward-Difference Formula for Symmetric Multiadditive Diagonals.** For a symmetric
`p`-additive map `f : (Fin p → V) → B`, every `n ≥ p`, `x : V`, and `h : Fin n → V`, the
`n`-th mixed forward difference of the diagonal `t ↦ f (fun _ ↦ t)` equals
`p! • f (h ∘ Fin.cast hnp.symm)` when `n = p` (`hnp : n = p`) and `0` when `n > p`. -/
theorem IsMultiadditive.fwdDiffList_ofFn_diag_of_le {p n : ℕ} {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] {f : (Fin p → V) → B}
    (hf : GroupPolynomial.IsMultiadditive f)
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → V), f (v ∘ σ) = f v)
    (hpn : p ≤ n) (h : Fin n → V) (x : V) :
    TauCeti.fwdDiffList (List.ofFn h) (fun t ↦ f (fun _ ↦ t)) x =
      if hnp : n = p then p.factorial • f (h ∘ Fin.cast hnp.symm) else 0 := by
  split_ifs with hnp
  · subst hnp
    simpa [Function.comp_def] using hf.fwdDiffList_ofFn_diag hsym h x
  · exact hf.fwdDiffList_ofFn_diag_eq_zero_of_lt (lt_of_le_of_ne hpn (Ne.symm hnp)) h x

end Papers.arxiv_1307_0638
