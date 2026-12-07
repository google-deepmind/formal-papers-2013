module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, "On the modified entropy
   equation", arXiv:1307.0655, https://arxiv.org/abs/1307.0655. Original paper copyright (c)
   2013 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.ConeHom
public import PaperLib.Analysis.FunctionalEquation.InfoEquation

import PaperLib.Analysis.FunctionalEquation.Associativity

/-!
# Section 1 Preliminaries for the Modified Entropy Equation (`arXiv:1307.0655v1`)

This module formalizes the preliminary functional-equation results collected in Section 1 of
Eszter Gselmann, *"On the modified entropy equation"* (`arXiv:1307.0655v1`, lines 111–323), on
`Fin k → ℝ` and `ℝ` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1307_0655.cone_predicates_iff`:
  characterization of additive, multiplicative, logarithmic, and projection functions on
  `I ⊆ Real.posOrthant (Fin k)`.
- `Papers.arxiv_1307_0655.existsUnique_multiplicative_extension`:
  unique multiplicative extension from `Real.unitOpenBox (Fin k)` to `Real.openPosOrthant (Fin k)`.
- `Papers.arxiv_1307_0655.existsUnique_logarithmic_extension`:
  unique logarithmic extension from `Real.unitOpenBox (Fin k)` to `Real.openPosOrthant (Fin k)`.
- `Papers.arxiv_1307_0655.multiplicative_eq_zero_or_one_of_symm`:
  reflection-symmetry cancellation (`μ x = μ (1 - x)`) for multiplicative maps on
  `Real.unitOpenBox (Fin k)`.
- `Papers.arxiv_1307_0655.logarithmic_eq_zero_of_symm`:
  reflection-symmetry cancellation (`l x = l (1 - x)`) for logarithmic maps on
  `Real.unitOpenBox (Fin k)`.
- `Papers.arxiv_1307_0655.multiplicative_posOrthant_eq_prod`:
  coordinate product factorization of multiplicative maps on `Real.posOrthant (Fin k)` for
  `[NeZero k]`.
- `Papers.arxiv_1307_0655.logarithmic_openPosOrthant_eq_sum`:
  coordinate sum factorization of logarithmic maps on `Real.openPosOrthant (Fin k)`.
- `Papers.arxiv_1307_0655.continuous_multiplicative_1d`:
  classification of continuous multiplicative maps on `Set.Ici (0 : ℝ)`.
- `Papers.arxiv_1307_0655.continuous_logarithmic_1d`:
  classification of continuous logarithmic maps on `Set.Ioi (0 : ℝ)`.
- `Papers.arxiv_1307_0655.feim_general_solution`:
  general algebraic solution of the fundamental equation of information of multiplicative type
  on `Real.unitOpenBox (Fin k)`.
- `Papers.arxiv_1307_0655.maksa_associativity`:
  Maksa's special associativity theorem on `Real.openPosOrthant (Fin k)` and its continuous
  refinement.

## Source correspondence

- `main.tex`:
  - Definition 1.1 (Equations (1.4)–(1.6), lines 111–147):
    `Real.IsAdditiveOn`, `Real.IsMultiplicativeOn`, `Real.IsLogarithmicOn`, `Real.IsProjectionOn`,
    `cone_predicates_iff`.
  - Theorem 1.2 (lines 152–156): `existsUnique_multiplicative_extension`.
  - Theorem 1.3 (lines 158–162): `existsUnique_logarithmic_extension`.
  - Lemma 1.4 (lines 168–208): `multiplicative_eq_zero_or_one_of_symm`.
  - Lemma 1.5 (lines 210–242): `logarithmic_eq_zero_of_symm`.
  - Theorem 1.6 and Theorem 1.7 (lines 244–259): `multiplicative_posOrthant_eq_prod`,
    `logarithmic_openPosOrthant_eq_sum`.
  - Theorem 1.8 and Theorem 1.9 (lines 261–277): `continuous_multiplicative_1d`,
    `continuous_logarithmic_1d`.
  - Theorem 1.10 (lines 282–303): `feim_general_solution`.
  - Lemma 1.11 (lines 306–319): `maksa_associativity`.

## Formalization Notes

- In Theorem 1.2 (`main.tex:152-156`), the target domain is written as `\R^k_+`
  (`Real.posOrthant (Fin k)`). For `k ≥ 1`, uniqueness fails on the boundary of
  `Real.posOrthant (Fin k)` (`Real.exists_two_isMultiplicativeOn_posOrthant_eqOn_unitOpenBox`),
  while unique extension holds onto `Real.openPosOrthant (Fin k)`.
- In Theorem 1.8 (`main.tex:261-268`), continuity at `0` requires `0 ≤ α` rather than arbitrary
  `α : ℝ`.
- In Theorem 1.10 (`main.tex:282-303`), the `μ ≡ 0` case satisfies the projection
  predicate `Real.IsProjectionOn (Real.unitOpenBox (Fin k)) μ`, yet the projection formula
  `μ (1 - x) * l (1 - x) + μ x * (l x + c)` evaluates to `0` whereas every constant function
  `h ≡ c₀` solves FEIM; separating nonzero projections from `μ ≡ 0` places `μ ≡ 0` in the
  third branch with `b = -c₀` and `c = 0`.
- In Lemma 1.11 (`main.tex:309`), `A(u + v, v) = A(u, v + w)` is a typographical
  slip for `A(u + v, w) = A(u, v + w)`.
-/

public section

namespace Papers.arxiv_1307_0655

private lemma isLogarithmicOn_unitOpenBox_of_openPosOrthant {ι : Type*} {l : (ι → ℝ) → ℝ}
    (hl : Real.IsLogarithmicOn (Real.openPosOrthant ι) l) :
    Real.IsLogarithmicOn (Real.unitOpenBox ι) l := by
  rw [Real.isLogarithmicOn_unitOpenBox_iff]
  intro x y hx hy
  exact (Real.isLogarithmicOn_openPosOrthant_iff.mp hl)
    (Real.unitOpenBox_subset_openPosOrthant ι hx)
    (Real.unitOpenBox_subset_openPosOrthant ι hy)

/-- **Additive, multiplicative, logarithmic, and projection functions** (Definition 1.1,
Equations (1.4)–(1.6), Radó–Baker 1987, `main.tex:111-147`): for `I ⊆ Real.posOrthant (Fin k)`,
characterization of `Real.IsAdditiveOn I a`, `Real.IsMultiplicativeOn I μ`,
`Real.IsLogarithmicOn I l`, and `Real.IsProjectionOn I p`. -/
theorem cone_predicates_iff {k : ℕ} {I : Set (Fin k → ℝ)}
    (hI : I ⊆ Real.posOrthant (Fin k)) (a μ l p : (Fin k → ℝ) → ℝ) :
    (Real.IsAdditiveOn I a ↔
      ∀ ⦃x y : Fin k → ℝ⦄, x ∈ I → y ∈ I → x + y ∈ I → a (x + y) = a x + a y) ∧
    (Real.IsMultiplicativeOn I μ ↔
      ∀ ⦃x y : Fin k → ℝ⦄, x ∈ I → y ∈ I → x * y ∈ I → μ (x * y) = μ x * μ y) ∧
    (Real.IsLogarithmicOn I l ↔
      ∀ ⦃x y : Fin k → ℝ⦄, x ∈ Real.openPosOrthant (Fin k) →
        y ∈ Real.openPosOrthant (Fin k) →
        x ∈ I → y ∈ I → x * y ∈ I → l (x * y) = l x + l y) ∧
    (Real.IsProjectionOn I p ↔
      ∀ ⦃x y : Fin k → ℝ⦄, x ∈ I → y ∈ I → x + y ∈ I → x * y ∈ I →
        p (x + y) = p x + p y ∧ p (x * y) = p x * p y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Real.isAdditiveOn_iff]
    exact ⟨fun h x y hx hy hxy ↦ h (hI hx) (hI hy) hx hy hxy,
      fun h x y _ _ hx hy hxy ↦ h hx hy hxy⟩
  · simp only [Real.isMultiplicativeOn_iff]
    exact ⟨fun h x y hx hy hxy ↦ h (hI hx) (hI hy) hx hy hxy,
      fun h x y _ _ hx hy hxy ↦ h hx hy hxy⟩
  · simp only [Real.isLogarithmicOn_iff, Real.mem_openPosOrthant_iff]
  · simp only [Real.isProjectionOn_iff]
    exact ⟨fun h x y hx hy hadd hmul ↦ h (hI hx) (hI hy) hx hy hadd hmul,
      fun h x y _ _ hx hy hadd hmul ↦ h hx hy hadd hmul⟩

/-- **Unique multiplicative extension** (Theorem 1.2, Kuczma 1985, `main.tex:152-156`): every
multiplicative function `μ` on `Real.unitOpenBox (Fin k)` extends uniquely to a multiplicative
function `tildeμ` on `Real.openPosOrthant (Fin k)`. -/
theorem existsUnique_multiplicative_extension {k : ℕ} {μ : (Fin k → ℝ) → ℝ}
    (hμ : Real.IsMultiplicativeOn (Real.unitOpenBox (Fin k)) μ) :
    (∃ tildeμ : (Fin k → ℝ) → ℝ,
      Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) tildeμ ∧
        ∀ x ∈ Real.unitOpenBox (Fin k), tildeμ x = μ x) ∧
    ∀ μ₁ μ₂ : (Fin k → ℝ) → ℝ,
      Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) μ₁ →
      Real.IsMultiplicativeOn (Real.openPosOrthant (Fin k)) μ₂ →
      (∀ x ∈ Real.unitOpenBox (Fin k), μ₁ x = μ₂ x) →
      ∀ x ∈ Real.openPosOrthant (Fin k), μ₁ x = μ₂ x :=
  Real.existsUnique_isMultiplicativeOn_openPosOrthant hμ

/-- **Unique logarithmic extension** (Theorem 1.3, Kuczma 1985, `main.tex:158-162`): every
logarithmic function `l` on `Real.unitOpenBox (Fin k)` extends uniquely to a logarithmic function
`tildel` on `Real.openPosOrthant (Fin k)`. -/
theorem existsUnique_logarithmic_extension {k : ℕ} {l : (Fin k → ℝ) → ℝ}
    (hl : Real.IsLogarithmicOn (Real.unitOpenBox (Fin k)) l) :
    (∃ tildel : (Fin k → ℝ) → ℝ,
      Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) tildel ∧
        ∀ x ∈ Real.unitOpenBox (Fin k), tildel x = l x) ∧
    ∀ l₁ l₂ : (Fin k → ℝ) → ℝ,
      Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l₁ →
      Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l₂ →
      (∀ x ∈ Real.unitOpenBox (Fin k), l₁ x = l₂ x) →
      ∀ x ∈ Real.openPosOrthant (Fin k), l₁ x = l₂ x :=
  Real.existsUnique_isLogarithmicOn_openPosOrthant hl

/-- **Symmetry cancellation for multiplicative functions** (Lemma 1.4, `main.tex:168-208`): if `μ`
is multiplicative on `Real.unitOpenBox (Fin k)` and `μ x = μ (1 - x)` on
`Real.unitOpenBox (Fin k)`, then `μ ≡ 0` or `μ ≡ 1` on `Real.unitOpenBox (Fin k)`. -/
theorem multiplicative_eq_zero_or_one_of_symm {k : ℕ} {μ : (Fin k → ℝ) → ℝ}
    (hμ : Real.IsMultiplicativeOn (Real.unitOpenBox (Fin k)) μ)
    (hsym : ∀ x ∈ Real.unitOpenBox (Fin k), μ x = μ (1 - x)) :
    (∀ x ∈ Real.unitOpenBox (Fin k), μ x = 0) ∨
      (∀ x ∈ Real.unitOpenBox (Fin k), μ x = 1) :=
  Real.eq_zero_or_one_of_isMultiplicativeOn_sym hμ fun x hx ↦ (hsym x hx).symm

/-- **Symmetry cancellation for logarithmic functions** (Lemma 1.5, `main.tex:210-242`): if `l` is
logarithmic on `Real.unitOpenBox (Fin k)` and `l x = l (1 - x)` on `Real.unitOpenBox (Fin k)`,
then `l ≡ 0` on `Real.unitOpenBox (Fin k)`. -/
theorem logarithmic_eq_zero_of_symm {k : ℕ} {l : (Fin k → ℝ) → ℝ}
    (hl : Real.IsLogarithmicOn (Real.unitOpenBox (Fin k)) l)
    (hsym : ∀ x ∈ Real.unitOpenBox (Fin k), l x = l (1 - x)) :
    ∀ x ∈ Real.unitOpenBox (Fin k), l x = 0 :=
  Real.eq_zero_of_isLogarithmicOn_sym hl fun x hx ↦ (hsym x hx).symm

/-- **Coordinate product factorization** (Theorem 1.6, Kuczma 1985, `main.tex:244-251`): for
`[NeZero k]`, every multiplicative map `μ` on `Real.posOrthant (Fin k)` factors as a product of
coordinate multiplicative maps on `[0, ∞)`. -/
theorem multiplicative_posOrthant_eq_prod {k : ℕ} [NeZero k] {μ : (Fin k → ℝ) → ℝ}
    (hμ : Real.IsMultiplicativeOn (Real.posOrthant (Fin k)) μ) :
    ∃ μ_coord : Fin k → ℝ → ℝ,
      (∀ i ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → μ_coord i (a * b) = μ_coord i a * μ_coord i b) ∧
      ∀ x ∈ Real.posOrthant (Fin k), μ x = ∏ i, μ_coord i (x i) :=
  Real.isMultiplicativeOn_posOrthant_iff_prod.mp hμ

/-- **Coordinate sum factorization** (Theorem 1.7, Kuczma 1985, `main.tex:253-259`): every
logarithmic map `l` on `Real.openPosOrthant (Fin k)` decomposes as a sum of coordinate
logarithmic maps on `(0, ∞)`. -/
theorem logarithmic_openPosOrthant_eq_sum {k : ℕ} {l : (Fin k → ℝ) → ℝ}
    (hl : Real.IsLogarithmicOn (Real.openPosOrthant (Fin k)) l) :
    ∃ l_coord : Fin k → ℝ → ℝ,
      (∀ i ⦃a b : ℝ⦄, 0 < a → 0 < b → l_coord i (a * b) = l_coord i a + l_coord i b) ∧
      ∀ x ∈ Real.openPosOrthant (Fin k), l x = ∑ i, l_coord i (x i) :=
  Real.isLogarithmicOn_openPosOrthant_iff_sum.mp hl

/-- **Continuous 1D multiplicative classification** (Theorem 1.8, Kuczma 1985, `main.tex:261-268`):
a continuous multiplicative function `μ` on `Set.Ici (0 : ℝ)` is either `x ↦ x ^ α` for some
`0 ≤ α` or identically `0` on `[0, ∞)`. -/
theorem continuous_multiplicative_1d {μ : ℝ → ℝ}
    (hcont : ContinuousOn μ (Set.Ici (0 : ℝ)))
    (hmul : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → μ (a * b) = μ a * μ b) :
    (∃ α : ℝ, 0 ≤ α ∧ ∀ x ≥ 0, μ x = x ^ α) ∨ (∀ x ≥ 0, μ x = 0) :=
  (Real.continuousOn_Ici_zero_multiplicative_iff.mp ⟨hcont, hmul⟩).symm

/-- **Continuous 1D logarithmic classification** (Theorem 1.9, Kuczma 1985, `main.tex:270-277`): a
continuous logarithmic function `l` on `Set.Ioi (0 : ℝ)` has the form `x ↦ c * Real.log x` for
some `c : ℝ`. -/
theorem continuous_logarithmic_1d {l : ℝ → ℝ}
    (hcont : ContinuousOn l (Set.Ioi (0 : ℝ)))
    (hlog : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a * b) = l a + l b) :
    ∃ c : ℝ, ∀ x > 0, l x = c * Real.log x :=
  Real.continuousOn_Ioi_logarithmic_iff.mp ⟨hcont, hlog⟩

/-- **General algebraic solution of the fundamental equation of information of multiplicative
type** (Theorem 1.10, Ebanks–Sahoo–Sander 1998, `main.tex:282-303`): for multiplicative `μ` on
`Real.unitOpenBox (Fin k)` and `(μ, h)` satisfying `Real.IsFEIMOn μ h`, `h` takes one of three
forms on `Real.unitOpenBox (Fin k)` depending on whether `μ` is a nonzero projection, identically
`1`, or otherwise (including `μ ≡ 0` with `b = -c₀` and `c = 0`). -/
theorem feim_general_solution {k : ℕ} {μ h : (Fin k → ℝ) → ℝ}
    (hμ : Real.IsMultiplicativeOn (Real.unitOpenBox (Fin k)) μ)
    (hH : Real.IsFEIMOn μ h) :
    ((Real.IsProjectionOn (Real.unitOpenBox (Fin k)) μ ∧
        ¬ ∀ x ∈ Real.unitOpenBox (Fin k), μ x = 0) ∧
      ∃ (l : (Fin k → ℝ) → ℝ) (c : ℝ),
        Real.IsLogarithmicOn (Real.unitOpenBox (Fin k)) l ∧
        ∀ x ∈ Real.unitOpenBox (Fin k), h x = μ (1 - x) * l (1 - x) + μ x * (l x + c)) ∨
    ((∀ x ∈ Real.unitOpenBox (Fin k), μ x = 1) ∧
      ∃ (l : (Fin k → ℝ) → ℝ) (c : ℝ),
        Real.IsLogarithmicOn (Real.unitOpenBox (Fin k)) l ∧
        ∀ x ∈ Real.unitOpenBox (Fin k), h x = l (1 - x) + c) ∨
    (¬ (Real.IsProjectionOn (Real.unitOpenBox (Fin k)) μ ∧
          ¬ ∀ x ∈ Real.unitOpenBox (Fin k), μ x = 0) ∧
      ¬ (∀ x ∈ Real.unitOpenBox (Fin k), μ x = 1) ∧
      ∃ b c : ℝ, ∀ x ∈ Real.unitOpenBox (Fin k), h x = b * μ (1 - x) + c * μ x - b) := by
  rcases (Real.isFEIMOn_iff_of_isMultiplicativeOn hμ).mp hH with
    ⟨hμ0, c₀, hh⟩ | ⟨hproj, ⟨x₀, hx₀, hx₀0⟩, l, c, hl, hh⟩ | ⟨hμ1, l, c, hl, hh⟩ |
      ⟨_, hnproj, hμ1, b, c, hh⟩
  · refine Or.inr (Or.inr ⟨fun h' ↦ h'.2 hμ0, fun h1 ↦ ?_, -c₀, 0, fun x hx ↦ ?_⟩)
    · have hhalf := Real.half_mem_unitOpenBox (Fin k)
      have h0 := hμ0 _ hhalf
      have h1' := h1 _ hhalf
      linarith
    · rw [hh x hx, hμ0 (1 - x) (Real.one_sub_mem_unitOpenBox hx), hμ0 x hx]
      ring
  · exact Or.inl ⟨⟨hproj, fun h0 ↦ hx₀0 (h0 x₀ hx₀)⟩, l, c,
      isLogarithmicOn_unitOpenBox_of_openPosOrthant hl, hh⟩
  · refine Or.inr (Or.inl ⟨hμ1, l, c, isLogarithmicOn_unitOpenBox_of_openPosOrthant hl, hh⟩)
  · exact Or.inr (Or.inr ⟨fun ⟨hproj, _⟩ ↦ hnproj hproj, hμ1, b, c, hh⟩)

/-- **Maksa's special associativity theorem** (Lemma 1.11, Maksa 2000, `main.tex:306-319`): every
solution `A` of `A (u + v) w = A u (v + w)` on `Real.openPosOrthant (Fin k)` has the form
`A u v = φ (u + v)`, and if `Function.uncurry A` is continuous on
`Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k)`, then `φ` can be chosen continuous on
`Real.openPosOrthant (Fin k)`. -/
theorem maksa_associativity {k : ℕ} {A : (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hA : ∀ u ∈ Real.openPosOrthant (Fin k), ∀ v ∈ Real.openPosOrthant (Fin k),
      ∀ w ∈ Real.openPosOrthant (Fin k), A (u + v) w = A u (v + w)) :
    (∃ φ : (Fin k → ℝ) → ℝ,
      ∀ u ∈ Real.openPosOrthant (Fin k), ∀ v ∈ Real.openPosOrthant (Fin k),
        A u v = φ (u + v)) ∧
    (ContinuousOn (Function.uncurry A)
        (Real.openPosOrthant (Fin k) ×ˢ Real.openPosOrthant (Fin k)) →
      ∃ φ : (Fin k → ℝ) → ℝ, ContinuousOn φ (Real.openPosOrthant (Fin k)) ∧
        ∀ u ∈ Real.openPosOrthant (Fin k), ∀ v ∈ Real.openPosOrthant (Fin k),
          A u v = φ (u + v)) :=
  ⟨Real.exists_eq_add_of_isLeftRightAssocOn_openPosOrthant fun _ _ _ hu hv hw ↦ hA _ hu _ hv _ hw,
   fun hcont ↦ Real.exists_continuousOn_eq_add_of_isLeftRightAssocOn_openPosOrthant
     (fun _ _ _ hu hv hw ↦ hA _ hu _ hv _ hw) hcont⟩

end Papers.arxiv_1307_0655
