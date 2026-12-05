module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Drissi, Ahmed Asimi, "A New Approach
   to Decoding of Rational Irreducible Goppa code", arXiv:1305.1022,
   https://arxiv.org/abs/1305.1022. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1305_1022.VandermondeSolver
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Refutation of Sections VI and VIII, Direct Mattson–Solomon Decoding, and GF(8) Witnesses

This module analyzes Sections VI and VIII of Ahmed Drissi and Ahmed Asimi,
*A New Approach to Decoding of Rational Irreducible Goppa code* (`arXiv:1305.1022`), proving
that both the `𝔽_{2^m} → 𝔽₂^m` linear-system splitting of Section VI and the resulting decoding
algorithm of Section VIII are mathematically false under all standing hypotheses of the paper:

* **Section VI (`basisCoordSplit`, `mulVec_eq_sum_basisCoordSplit`,
  `sectionVI_splitting_iff_entries_in_primeSubfield`, `sectionVI_vandermonde_splitting_refuted`)**:
  While `sᵢ = ∑_λ (∑_j a_{ij} v_j^λ) ω_λ` holds as an algebraic identity over `𝔽_{2^m}`, the
  coefficients `∑_j a_{ij} v_j^λ` lie in `𝔽_{2^m}` rather than `𝔽₂`, so equating basis
  coordinates to obtain `A v^λ = s^λ` holds for all `v ∈ 𝔽_{2^m}^n` **if and only if** every
  entry of `A` lies in the prime subfield `𝔽₂`. In particular, it fails for every Vandermonde
  matrix with `r ≥ 2` and at least one support point outside `𝔽₂` (forced whenever `n ≥ 3`).
* **Section VIII (`paperDecodingAlgorithm`, `paperDecodingAlgorithm_frobenius_invariant`,
  `paperDecodingAlgorithm_fails_of_sq_mem`)**:
  Because Algorithm VIII forms polynomials `Q^λ(X)` with coefficients in `𝔽₂`, every `Q^λ`
  commutes with the Frobenius squaring map `x ↦ x²`. Consequently, the output error vector
  satisfies `êᵢ = êⱼ` whenever `L j = (L i)²`, so Algorithm VIII fails on every error vector
  with `eᵢ ≠ eⱼ` (in particular, every weight-`1` error at `L i` when `L i ∉ 𝔽₂` and
  `(L i)² ∈ L`).
* **Direct unsplit Mattson–Solomon decoding (`directSyndromeDecoder`,
  `directSyndromeDecoder_extendedSyndrome_eq`)**:
  Evaluating the unsplit `𝔽_{2^m}`-syndrome polynomial `Q(X) = ∑ S_{2^m - 2 - t} X^t` directly
  at `L i` recovers every binary error vector `e` on distinct nonzero support `L ⊆ 𝔽_{2^m}ˣ`.
* **Concrete irreducible binary Goppa code witnesses over `GF(8)`**:
  - `gf8_goppa_standing_hypotheses_nonvacuous`: joint non-vacuity of all standing hypotheses on
    a nontrivial `[7, ≥ 1, ≥ 5]_2` irreducible binary Goppa code `Γ(GF(8)ˣ, X² + X + 1)` with
    natural power basis `(1, α, α²)`.
  - `gf8_sectionVI_splitting_refuted`: concrete disproof of Section VI on this Goppa code.
  - `gf8_sectionVIII_decoding_algorithm_refuted`: concrete disproof of Algorithm VIII on a
    weight-`1` error (within both `⌊r/2⌋ = 1` and `r = 2`) for this Goppa code.
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_1305_1022

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

/-! ### Section VI: Analysis and refutation of the `𝔽_{2^m} → 𝔽₂^m` system splitting -/

section SectionVIRefutation

/-- Coordinate decomposition `v_j = ∑_λ v_j^λ ω_λ` of a vector `v : Fin n → E` with respect to an
`𝔽₂`-basis `b : Module.Basis (Fin m) (ZMod 2) E`, from Section VI of `arXiv:1305.1022`. -/
def basisCoordSplit {E : Type*} [Field E] [Algebra (ZMod 2) E] {m n : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) E) (v : Fin n → E) (lam : Fin m) : Fin n → ZMod 2 :=
  fun j ↦ b.repr (v j) lam

/-- The valid algebraic step in Section VI (line 435) of `arXiv:1305.1022`:
`(A *ᵥ v) i = ∑_λ (A *ᵥ embed (basisCoordSplit b v λ)) i * b λ`. -/
theorem mulVec_eq_sum_basisCoordSplit {E : Type*} [Field E] [Algebra (ZMod 2) E] {m r n : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) E) (A : Matrix (Fin r) (Fin n) E) (v : Fin n → E)
    (i : Fin r) :
    (A *ᵥ v) i =
      ∑ lam : Fin m,
        (A *ᵥ (fun j ↦ algebraMap (ZMod 2) E (basisCoordSplit b v lam j))) i * b lam := by
  simp only [Matrix.mulVec, dotProduct, basisCoordSplit]
  have hv : ∀ j : Fin n,
      v j = ∑ lam : Fin m, algebraMap (ZMod 2) E (b.repr (v j) lam) * b lam := by
    intro j
    have hsum := (b.sum_repr (v j)).symm
    simpa [Algebra.smul_def] using hsum
  calc ∑ j : Fin n, A i j * v j
      = ∑ j : Fin n,
          A i j * ∑ lam : Fin m, algebraMap (ZMod 2) E (b.repr (v j) lam) * b lam := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rw [hv j]
    _ = ∑ j : Fin n, ∑ lam : Fin m,
          A i j * (algebraMap (ZMod 2) E (b.repr (v j) lam) * b lam) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum ..
    _ = ∑ lam : Fin m, ∑ j : Fin n,
          A i j * (algebraMap (ZMod 2) E (b.repr (v j) lam) * b lam) :=
          Finset.sum_comm
    _ = ∑ lam : Fin m,
          (∑ j : Fin n, A i j * algebraMap (ZMod 2) E (b.repr (v j) lam)) * b lam := by
          refine Finset.sum_congr rfl fun lam _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Refutation & exact characterization of Section VI** of `arXiv:1305.1022`:
for `1 ≤ m` and any `𝔽₂`-basis `b` of `E`, the claimed coordinate-splitting identity
`A v^λ = s^λ` (with `s = A v`) holds for all `v : Fin n → E` and all `λ : Fin m`
**if and only if** every entry of `A` lies in the prime subfield `𝔽₂ = range (algebraMap)`. -/
theorem sectionVI_splitting_iff_entries_in_primeSubfield {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {m r n : ℕ} (hm : 1 ≤ m)
    (b : Module.Basis (Fin m) (ZMod 2) E) (A : Matrix (Fin r) (Fin n) E) :
    (∀ (v : Fin n → E) (lam : Fin m),
        A *ᵥ (fun j ↦ algebraMap (ZMod 2) E (basisCoordSplit b v lam j)) =
          fun i ↦ algebraMap (ZMod 2) E (basisCoordSplit b (A *ᵥ v) lam i)) ↔
      ∀ (i : Fin r) (j : Fin n), A i j ∈ Set.range (algebraMap (ZMod 2) E) := by
  classical
  constructor
  · intro hsplit i j
    let lam0 : Fin m := ⟨0, by omega⟩
    let v : Fin n → E := Pi.single j (b lam0)
    have hAt := congrFun (hsplit v lam0) i
    have hlhs :
        (A *ᵥ (fun l ↦ algebraMap (ZMod 2) E (basisCoordSplit b v lam0 l))) i = A i j := by
      simp only [Matrix.mulVec, dotProduct, basisCoordSplit]
      rw [Finset.sum_eq_single j]
      · simp [v]
      · intro l _ hlj
        simp [v, Pi.single_eq_of_ne hlj]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    rw [hlhs] at hAt
    exact ⟨basisCoordSplit b (A *ᵥ v) lam0 i, hAt.symm⟩
  · intro hmem v lam
    choose a ha using hmem
    ext i
    have hAv : (A *ᵥ v) i =
        ∑ mu : Fin m, (∑ j : Fin n, a i j * basisCoordSplit b v mu j) • b mu := by
      rw [mulVec_eq_sum_basisCoordSplit b A v i]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [Algebra.smul_def, map_sum]
      congr 1
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, ha i j]
    have hrepr : b.repr ((A *ᵥ v) i) lam = ∑ j : Fin n, a i j * basisCoordSplit b v lam j := by
      rw [hAv, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
      simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
      rw [Finset.sum_eq_single lam]
      · simp
      · intro mu _ hmu
        simp [hmu]
      · intro hmem
        exact absurd (Finset.mem_univ lam) hmem
    rw [basisCoordSplit, hrepr]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ha i j]

/-- **Refutation of Section VI for Vandermonde matrices**:
whenever `1 ≤ m`, `2 ≤ r`, `3 ≤ n`, and `L : Fin n → E` is injective, the Section VI splitting
claim `A v^λ = s^λ` is false for the `r × n` Vandermonde matrix `A i j = (L j)ⁱ`. -/
theorem sectionVI_vandermonde_splitting_refuted {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {m r n : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (hn : 3 ≤ n)
    (b : Module.Basis (Fin m) (ZMod 2) E) {L : Fin n → E} (hLinj : Function.Injective L) :
    ¬ ∀ (v : Fin n → E) (lam : Fin m),
        (Matrix.of fun (i : Fin r) (j : Fin n) ↦ L j ^ (i : ℕ)) *ᵥ
            (fun j ↦ algebraMap (ZMod 2) E (basisCoordSplit b v lam j)) =
          fun i ↦ algebraMap (ZMod 2) E
            (basisCoordSplit b ((Matrix.of fun (i : Fin r) (j : Fin n) ↦ L j ^ (i : ℕ)) *ᵥ v)
              lam i) := by
  intro hsplit
  have hentries := (sectionVI_splitting_iff_entries_in_primeSubfield hm b
    (Matrix.of fun (i : Fin r) (j : Fin n) ↦ L j ^ (i : ℕ))).mp hsplit
  have hmem : ∀ j : Fin n, ∃ c : ZMod 2, algebraMap (ZMod 2) E c = L j := fun j ↦ by
    simpa using hentries ⟨1, by omega⟩ j
  choose f hf using hmem
  have hfinj : Function.Injective f := by
    intro j₁ j₂ h
    apply hLinj
    rw [← hf j₁, ← hf j₂, h]
  have hle := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin, ZMod.card] at hle
  omega

end SectionVIRefutation

/-! ### Section VIII: Literal decoding algorithm, Frobenius obstruction, and direct decoder -/

section SectionVIIIRefutation

/-- Literal Lean 4 formalization of **Algorithm VIII ("Our decoding algorithm")** from Section VIII
(line 787) of `arXiv:1305.1022`:
given an `𝔽₂`-basis `b` of `E`, support `L : Fin n → E`, and extended syndromes
`S : Fin (2 ^ m - 1) → E`:
1. Convert each `Sⱼ ∈ E` to its `m` binary coordinates `Sⱼ^λ ∈ 𝔽₂` in the basis `b`.
2. For each `λ`, form `Q^λ(X) = ∑_{t=0}^{2^m - 2} S_{2^m - 2 - t}^λ X^t` and set
   `eᵢ^λ = 1` if `Q^λ(L i) ≠ 0` else `0`.
3. Map `(eᵢ^1, ..., eᵢ^m) ↦ Eᵢ = ∑_λ eᵢ^λ b_λ ∈ E`, and output `eᵢ = 0` if `Eᵢ = 0` else `1`. -/
def paperDecodingAlgorithm {E : Type*} [Field E] [Algebra (ZMod 2) E] {m n : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) E) (L : Fin n → E) (S : Fin (2 ^ m - 1) → E) :
    Fin n → ZMod 2 :=
  let _ := Classical.decEq E
  fun i ↦
    let eCoord : Fin m → ZMod 2 := fun lam ↦
      let Qlam : E[X] := syndromePoly (fun j : Fin (2 ^ m - 1) ↦
        algebraMap (ZMod 2) E (b.repr (S j) lam))
      if Qlam.eval (L i) ≠ 0 then 1 else 0
    let Ei : E := ∑ lam : Fin m, eCoord lam • b lam
    if Ei = 0 then 0 else 1

private lemma eval_syndromePoly_zmod2_sq {E : Type*} [Field E] [CharP E 2] [Algebra (ZMod 2) E]
    {m : ℕ} (s : Fin (2 ^ m - 1) → ZMod 2) (x : E) :
    (syndromePoly (fun j ↦ algebraMap (ZMod 2) E (s j))).eval (x ^ 2) =
      ((syndromePoly (fun j ↦ algebraMap (ZMod 2) E (s j))).eval x) ^ 2 := by
  have hsum :
      ((syndromePoly (fun j ↦ algebraMap (ZMod 2) E (s j))).eval x) ^ 2 =
        ∑ t : Fin (2 ^ m - 1),
          (algebraMap (ZMod 2) E (s ⟨(2 ^ m - 1) - 1 - t.1, by omega⟩) * x ^ (t : ℕ)) ^ 2 := by
    rw [eval_syndromePoly]
    have hfro := map_sum (frobenius E 2)
      (fun t : Fin (2 ^ m - 1) ↦
        algebraMap (ZMod 2) E (s ⟨(2 ^ m - 1) - 1 - t.1, by omega⟩) * x ^ (t : ℕ))
      Finset.univ
    simpa only [frobenius_def] using hfro
  rw [hsum, eval_syndromePoly]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_pow, ← map_pow, zmod2_sq, ← pow_mul, mul_comm 2 (t : ℕ), pow_mul]

/-- **Structural obstruction against Algorithm VIII (Frobenius invariance)**:
in characteristic `2`, for any basis `b`, support `L`, and extended syndromes `S`, whenever
`L j = (L i) ^ 2`, Algorithm VIII necessarily produces the same output bit at `i` and `j`. -/
theorem paperDecodingAlgorithm_frobenius_invariant {E : Type*} [Field E]
    [CharP E 2] [Algebra (ZMod 2) E] {m n : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) E) (L : Fin n → E) (S : Fin (2 ^ m - 1) → E)
    {i j : Fin n} (hsq : L j = L i ^ 2) :
    paperDecodingAlgorithm b L S i = paperDecodingAlgorithm b L S j := by
  unfold paperDecodingAlgorithm
  have hcoord : ∀ lam : Fin m,
      ((syndromePoly (fun t : Fin (2 ^ m - 1) ↦
          algebraMap (ZMod 2) E (b.repr (S t) lam))).eval (L i) ≠ 0) ↔
      ((syndromePoly (fun t : Fin (2 ^ m - 1) ↦
          algebraMap (ZMod 2) E (b.repr (S t) lam))).eval (L j) ≠ 0) := by
    intro lam
    rw [hsq, eval_syndromePoly_zmod2_sq]
    simp only [ne_eq, sq_eq_zero_iff]
  classical
  dsimp only
  refine ite_congr (congrArg (· = 0) ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  exact congrArg (· • b lam) (ite_congr (propext (hcoord lam)) (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- **General refutation of Algorithm VIII**:
whenever the support `L` contains a Frobenius pair `L j = (L i) ^ 2` with `i ≠ j`,
Algorithm VIII fails to recover every error vector `e` with `e i ≠ e j` (for any input `S`). -/
theorem paperDecodingAlgorithm_fails_of_sq_mem {E : Type*} [Field E] [CharP E 2]
    [Algebra (ZMod 2) E] {m n : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) E) (L : Fin n → E) (S : Fin (2 ^ m - 1) → E)
    {i j : Fin n} (hsq : L j = L i ^ 2) {e : Fin n → ZMod 2} (hne : e i ≠ e j) :
    paperDecodingAlgorithm b L S ≠ e := by
  intro heq
  apply hne
  have hi := congrFun heq i
  have hj := congrFun heq j
  rw [← hi, ← hj]
  exact paperDecodingAlgorithm_frobenius_invariant b L S hsq

/-- **Direct unsplit Mattson–Solomon decoder** (non-split remark):
evaluating the unsplit `𝔽_{2^m}`-valued polynomial `Q(X) = syndromePoly S` directly at each
support point `L i` (without the invalid `𝔽_{2^m} → 𝔽₂^m` basis decomposition of Section VI). -/
def directSyndromeDecoder {E : Type*} [Field E] {m n : ℕ}
    (L : Fin n → E) (S : Fin (2 ^ m - 1) → E) : Fin n → ZMod 2 :=
  let _ := Classical.decEq E
  fun i ↦ if (syndromePoly S).eval (L i) ≠ 0 then 1 else 0

/-- Correctness of the direct unsplit Mattson–Solomon decoder:
given exact extended syndromes `S_j = extendedSyndrome L g e j` on distinct nonzero support
`L : Fin n → Eˣ`, `directSyndromeDecoder L S = e` for every binary error vector `e`. -/
theorem directSyndromeDecoder_extendedSyndrome_eq {E : Type*} [Field E]
    [Fintype E] [CharP E 2] [Algebra (ZMod 2) E] {m n : ℕ}
    (hcard : Fintype.card E = 2 ^ m) (hm : 1 ≤ m)
    {L : Fin n → E} (hLinj : Function.Injective L) (hL0 : ∀ i, L i ≠ 0)
    {g : E[X]} (hg : ∀ i, g.eval (L i) ≠ 0) (e : Fin n → ZMod 2) :
    directSyndromeDecoder L (fun j : Fin (2 ^ m - 1) ↦ extendedSyndrome L g e j.1) = e := by
  ext i
  unfold directSyndromeDecoder
  have hev := eval_syndromePoly_at_support hcard hm hLinj hL0
    (fun l ↦ algebraMap (ZMod 2) E (e l) * (g.eval (L l))⁻¹) i
  have hext : (fun j : Fin (2 ^ m - 1) ↦ extendedSyndrome L g e j.1) =
      (fun j : Fin (2 ^ m - 1) ↦
        ∑ l : Fin n, algebraMap (ZMod 2) E (e l) * (g.eval (L l))⁻¹ * L l ^ j.1) :=
    funext fun j ↦ extendedSyndrome_eq_sum L g e j.1
  rw [hext, hev]
  rcases zmod2_eq_zero_or_one (e i) with he0 | he1
  · simp [he0]
  · simp [he1, hg i, hL0 i]

end SectionVIIIRefutation

/-! ### Concrete GF(8) irreducible binary Goppa code: non-vacuity and end-to-end refutations -/

section GF8RefutationWitness

private lemma gf8_card :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    Fintype.card (GaloisField 2 3) = 8 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 3 (by norm_num))

private lemma gf8_goppaPoly_natDegree :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]).natDegree = 2 := by
  have h1 : (Polynomial.X ^ 2 + Polynomial.X : (GaloisField 2 3)[X]).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  rw [show (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]) =
      (Polynomial.X ^ 2 + Polynomial.X) + 1 from rfl,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · rw [h1]; simp

private lemma gf8_goppaPoly_irreducible :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]) := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]).natDegree = 2 :=
    gf8_goppaPoly_natDegree
  have hg0 : (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]) ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by decide)
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := fun h ↦ hg0 (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h ↦ hg0 (by rw [hpq, h, mul_zero])
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_cases hp : p.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp0, hp]
      rfl
    · by_cases hq : q.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq0, hq]
        rfl
      · exfalso
        have hp1 : p.natDegree = 1 := by omega
        obtain ⟨a, ha⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hp0, hp1]; rfl)
        have hga : (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]).eval a = 0 := by
          rw [hpq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp ha, zero_mul]
        exact InformationTheory.gf8_goppaPoly_ne_zero a hga

private lemma gf8_exists_primitive_and_basis :
    ∃ (α : GaloisField 2 3) (b : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3)),
      IsPrimitiveRoot α 7 ∧ ∀ j : Fin 3, b j = α ^ (j : ℕ) := by
  classical
  let E := GaloisField 2 3
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 8 := gf8_card
  obtain ⟨gU, hgU⟩ := IsCyclic.exists_generator (α := Eˣ)
  let α : E := (gU : E)
  have hcardU : Fintype.card Eˣ = 7 := by rw [Fintype.card_units, hcard]
  have hord : orderOf gU = 7 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hgU]
  have hα : IsPrimitiveRoot α 7 :=
    IsPrimitiveRoot.coe_units_iff.mpr (hord ▸ IsPrimitiveRoot.orderOf gU)
  have hα0 : α ≠ 0 := hα.ne_zero (by decide)
  have hα1 : α ≠ 1 := hα.ne_one (by decide)
  have hli : LinearIndependent (ZMod 2) (fun j : Fin 3 ↦ α ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Algebra.smul_def,
      mul_one] at hc
    have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
    have h11 : (1 : E) + 1 = 0 := by
      calc (1 : E) + 1 = (2 : E) := one_add_one_eq_two
        _ = 0 := h2
    have hzero : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
      rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (c 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (c 2) with h2c | h2c
      · exact ⟨h0, h1, h2c⟩
      · exfalso
        simp only [h0, h1, h2c, map_zero, map_one, zero_mul, one_mul, zero_add] at hc
        exact pow_ne_zero 2 hα0 hc
      · exfalso
        simp only [h0, h1, h2c, map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hc
        exact hα0 hc
      · exfalso
        simp only [h0, h1, h2c, map_zero, map_one, one_mul, zero_add] at hc
        have hfac : α * (1 + α) = 0 := by
          calc α * (1 + α) = α + α ^ 2 := by ring
            _ = 0 := hc
        have h1a : 1 + α = 0 := (mul_eq_zero.mp hfac).resolve_left hα0
        apply hα1
        calc α = (1 + α) + 1 := by
              calc α = (1 + 1 : E) + α := by rw [h11, zero_add]
                _ = (1 + α) + 1 := by ring
          _ = 1 := by rw [h1a, zero_add]
      · exfalso
        simp only [h0, h1, h2c, map_zero, map_one, zero_mul, add_zero] at hc
        exact one_ne_zero hc
      · exfalso
        simp only [h0, h1, h2c, map_zero, map_one, zero_mul, one_mul, add_zero] at hc
        have hsq : (α + 1) ^ 2 = 0 := by
          calc (α + 1) ^ 2 = (1 + α ^ 2) + 2 * α := by ring
            _ = 0 := by rw [hc, h2, zero_mul, add_zero]
        have ha1 : α + 1 = 0 := sq_eq_zero_iff.mp hsq
        apply hα1
        calc α = (α + 1) + 1 := by
              calc α = α + (1 + 1 : E) := by rw [h11, add_zero]
                _ = (α + 1) + 1 := by ring
          _ = 1 := by rw [ha1, zero_add]
      · exfalso
        simp only [h0, h1, h2c, map_zero, map_one, zero_mul, one_mul, add_zero] at hc
        apply hα1
        calc α = (1 + α) + 1 := by
              calc α = (1 + 1 : E) + α := by rw [h11, zero_add]
                _ = (1 + α) + 1 := by ring
          _ = 1 := by rw [hc, zero_add]
      · exfalso
        simp only [h0, h1, h2c, map_one, one_mul] at hc
        have hev : (Polynomial.X ^ 2 + Polynomial.X + 1 : E[X]).eval α = 0 := by
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_one]
          calc α ^ 2 + α + 1 = 1 + α + α ^ 2 := by ring
            _ = 0 := hc
        exact InformationTheory.gf8_goppaPoly_ne_zero α hev
    intro i
    fin_cases i
    · exact hzero.1
    · exact hzero.2.1
    · exact hzero.2.2
  have hfinrank : Module.finrank (ZMod 2) E = 3 := GaloisField.finrank 2 (by norm_num)
  let b : Module.Basis (Fin 3) (ZMod 2) E :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfinrank])
  refine ⟨α, b, hα, fun j ↦ ?_⟩
  simp [b]

private lemma gf8_goppaCode_ne_bot (L : Fin 7 → GaloisField 2 3) :
    rationalGoppaCode L (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]) ≠ ⊥ := by
  let g : (GaloisField 2 3)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : g.natDegree = 2 := gf8_goppaPoly_natDegree
  let f : (Fin 7 → ZMod 2) →ₗ[ZMod 2] (Fin g.natDegree → GaloisField 2 3) :=
    { toFun := fun a ↦
        goppaControlMatrix L g *ᵥ (fun i ↦ algebraMap (ZMod 2) (GaloisField 2 3) (a i))
      map_add' := fun a₁ a₂ ↦ by
        have h : (fun i ↦ algebraMap (ZMod 2) (GaloisField 2 3) ((a₁ + a₂) i)) =
            (fun i ↦ algebraMap (ZMod 2) (GaloisField 2 3) (a₁ i)) +
            (fun i ↦ algebraMap (ZMod 2) (GaloisField 2 3) (a₂ i)) := by ext i; simp
        rw [h, Matrix.mulVec_add]
      map_smul' := fun r a ↦ by
        have h : (fun i ↦ algebraMap (ZMod 2) (GaloisField 2 3) ((r • a) i)) =
            algebraMap (ZMod 2) (GaloisField 2 3) r •
              (fun i ↦ algebraMap (ZMod 2) (GaloisField 2 3) (a i)) := by
          ext i
          simp
        rw [h, Matrix.mulVec_smul]
        ext j
        simp [Algebra.smul_def] }
  have hker : LinearMap.ker f = rationalGoppaCode L g := by
    ext a
    rw [LinearMap.mem_ker, mem_rationalGoppaCode_iff_controlMatrix_mulVec]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hdom : Module.finrank (ZMod 2) (Fin 7 → ZMod 2) = 7 := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hcod : Module.finrank (ZMod 2) (Fin g.natDegree → GaloisField 2 3) = 6 := by
    have hE : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by norm_num)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdeg,
      hE]
    rfl
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 6 :=
    hcod ▸ Submodule.finrank_le (LinearMap.range f)
  have hker_pos : 1 ≤ Module.finrank (ZMod 2) (rationalGoppaCode L g) := by
    rw [← hker]
    omega
  intro hbot
  rw [hbot, finrank_bot] at hker_pos
  omega

/-- **Standing-hypothesis joint non-vacuity witness on `GF(8)`**:
all standing hypotheses of `arXiv:1305.1022` are jointly inhabited by a nontrivial irreducible
binary Goppa code `Γ(L, g)` over `GF(8) = GaloisField 2 3` (`m = 3`, `n = 7`, `r = 2`,
`1 ≤ r ≤ n - 1`), with primitive element `α`, natural power basis `b j = α^j`, injective nonzero
support `L i = α^i`, irreducible Goppa polynomial `g = X² + X + 1`, nonzero codewords, and
minimum distance at least `2 r + 1 = 5` (error-correcting capacity `r = 2`). -/
theorem gf8_goppa_standing_hypotheses_nonvacuous :
    ∃ (α : GaloisField 2 3) (b : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3))
      (L : Fin 7 → GaloisField 2 3) (g : (GaloisField 2 3)[X]),
      IsPrimitiveRoot α 7 ∧
      (∀ j : Fin 3, b j = α ^ (j : ℕ)) ∧
      (∀ i : Fin 7, L i = α ^ (i : ℕ)) ∧
      Function.Injective L ∧
      (∀ i : Fin 7, L i ≠ 0) ∧
      g.natDegree = 2 ∧
      (1 ≤ g.natDegree ∧ g.natDegree ≤ 7 - 1) ∧
      Irreducible g ∧
      (∀ i : Fin 7, g.eval (L i) ≠ 0) ∧
      rationalGoppaCode L g ≠ ⊥ ∧
      5 ≤ Set.hammingMinDist (rationalGoppaCode L g : Set (Fin 7 → ZMod 2)) := by
  obtain ⟨α, b, hα, hb⟩ := gf8_exists_primitive_and_basis
  let L : Fin 7 → GaloisField 2 3 := fun i ↦ α ^ (i : ℕ)
  let g : (GaloisField 2 3)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hLinj : Function.Injective L := fun i j hij ↦ Fin.ext (hα.pow_inj i.2 j.2 hij)
  have hL0 : ∀ i : Fin 7, L i ≠ 0 := fun i ↦ pow_ne_zero _ (hα.ne_zero (by decide))
  have hdeg : g.natDegree = 2 := gf8_goppaPoly_natDegree
  have hirr : Irreducible g := gf8_goppaPoly_irreducible
  have hgL : ∀ i : Fin 7, g.eval (L i) ≠ 0 := fun i ↦ InformationTheory.gf8_goppaPoly_ne_zero (L i)
  have hnt : rationalGoppaCode L g ≠ ⊥ := gf8_goppaCode_ne_bot L
  have hd : 5 ≤ Set.hammingMinDist (rationalGoppaCode L g : Set (Fin 7 → ZMod 2)) := by
    have h2r := two_mul_natDegree_add_one_le_hammingMinDist_of_squarefree hLinj hirr.squarefree
      hgL hnt
    simpa [hdeg] using h2r
  exact ⟨α, b, L, g, hα, hb, fun _ ↦ rfl, hLinj, hL0, hdeg, by omega, hirr, hgL, hnt, hd⟩

/-- **Concrete refutation of Section VI on the `GF(8)` irreducible binary Goppa code**:
on `Γ(GF(8)ˣ, X² + X + 1)` with its natural power basis `(1, α, α²)` and the single-bit error
`e = Pi.single 1 1` (weight `1 ≤ ⌊r/2⌋ = 1` and `1 ≤ r = 2`), the error-weighted vector
`v j = e j / g(L j)` and syndrome vector `s = A v` violate the claimed Section VI matrix
splitting `A v^λ = s^λ` (for the `2 × 7` syndrome Vandermonde matrix `A i j = (L j)ⁱ`). -/
theorem gf8_sectionVI_splitting_refuted :
    ∃ (α : GaloisField 2 3) (b : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3))
      (L : Fin 7 → GaloisField 2 3) (g : (GaloisField 2 3)[X]) (e : Fin 7 → ZMod 2),
      IsPrimitiveRoot α 7 ∧
      (∀ j : Fin 3, b j = α ^ (j : ℕ)) ∧
      Function.Injective L ∧
      (∀ i : Fin 7, L i ≠ 0) ∧
      g.natDegree = 2 ∧
      Irreducible g ∧
      (∀ i : Fin 7, g.eval (L i) ≠ 0) ∧
      hammingNorm e = 1 ∧
      ¬ ∀ lam : Fin 3,
          (Matrix.of fun (i : Fin 2) (j : Fin 7) ↦ L j ^ (i : ℕ)) *ᵥ
              (fun j ↦ algebraMap (ZMod 2) (GaloisField 2 3)
                (basisCoordSplit b
                  (fun l ↦ algebraMap (ZMod 2) (GaloisField 2 3) (e l) * (g.eval (L l))⁻¹)
                  lam j)) =
            fun i ↦ algebraMap (ZMod 2) (GaloisField 2 3)
              (basisCoordSplit b
                ((Matrix.of fun (i : Fin 2) (j : Fin 7) ↦ L j ^ (i : ℕ)) *ᵥ
                  (fun l ↦ algebraMap (ZMod 2) (GaloisField 2 3) (e l) * (g.eval (L l))⁻¹))
                lam i) := by
  classical
  obtain ⟨α, b, hα, hb⟩ := gf8_exists_primitive_and_basis
  let E := GaloisField 2 3
  let L : Fin 7 → E := fun i ↦ α ^ (i : ℕ)
  let g : E[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  let idx : Fin 7 := ⟨1, by decide⟩
  let e : Fin 7 → ZMod 2 := Pi.single idx 1
  have hLinj : Function.Injective L := fun i j hij ↦ Fin.ext (hα.pow_inj i.2 j.2 hij)
  have hL0 : ∀ i : Fin 7, L i ≠ 0 := fun i ↦ pow_ne_zero _ (hα.ne_zero (by decide))
  have hgL : ∀ i : Fin 7, g.eval (L i) ≠ 0 := fun i ↦ InformationTheory.gf8_goppaPoly_ne_zero (L i)
  have hwt : hammingNorm e = 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin 7 ↦ e i ≠ 0) = {idx} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e]
      by_cases h : i = idx
      · subst h; simp
      · simp [h]
    simp [hammingNorm, hfilt]
  refine ⟨α, b, L, g, e, hα, hb, hLinj, hL0, gf8_goppaPoly_natDegree, gf8_goppaPoly_irreducible,
    hgL, hwt, ?_⟩
  intro hsplit
  let v : Fin 7 → E := fun j ↦ algebraMap (ZMod 2) E (e j) * (g.eval (L j))⁻¹
  let A : Matrix (Fin 2) (Fin 7) E := Matrix.of fun i j ↦ L j ^ (i : ℕ)
  have hv_ne0 : v idx ≠ 0 := by
    simp only [v, e, Pi.single_eq_same, map_one, one_mul]
    exact inv_ne_zero (hgL idx)
  have hex_lam : ∃ lam : Fin 3, b.repr (v idx) lam = 1 := by
    by_contra hall
    push Not at hall
    apply hv_ne0
    have hrepr0 : b.repr (v idx) = 0 := by
      ext lam
      exact (zmod2_eq_zero_or_one (b.repr (v idx) lam)).resolve_right (hall lam)
    have hsum := (b.sum_repr (v idx)).symm
    simpa [hrepr0] using hsum
  obtain ⟨lam, hlam⟩ := hex_lam
  have hrow1 := congrFun (hsplit lam) ⟨1, by decide⟩
  have hlhs : (A *ᵥ (fun j ↦ algebraMap (ZMod 2) E (basisCoordSplit b v lam j))) ⟨1, by decide⟩ =
      α := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, basisCoordSplit]
    rw [Finset.sum_eq_single idx]
    · rw [hlam]
      simp [L, idx]
    · intro j _ hj
      have hvj : v j = 0 := by simp [v, e, Pi.single_eq_of_ne hj]
      simp [hvj]
    · intro hmem
      exact absurd (Finset.mem_univ idx) hmem
  change (A *ᵥ (fun j ↦ algebraMap (ZMod 2) E (basisCoordSplit b v lam j))) ⟨1, by decide⟩ =
      algebraMap (ZMod 2) E (basisCoordSplit b (A *ᵥ v) lam ⟨1, by decide⟩) at hrow1
  rw [hlhs] at hrow1
  rcases zmod2_eq_zero_or_one (basisCoordSplit b (A *ᵥ v) lam ⟨1, by decide⟩) with h0 | h1
  · rw [h0, map_zero] at hrow1
    exact hα.ne_zero (by decide) hrow1
  · rw [h1, map_one] at hrow1
    exact hα.ne_one (by decide) hrow1

/-- **Concrete refutation of Algorithm VIII on the `GF(8)` irreducible binary Goppa code**:
on `Γ(GF(8)ˣ, X² + X + 1)` (satisfying all standing hypotheses, with `r = 2`, `1 ≤ r ≤ n - 1`,
irreducible `g`, natural power basis `(1, α, α²)`, codeword `c = 0`, and weight-`1` error
`e = Pi.single 1 1` with `hammingNorm e = 1 ≤ g.natDegree / 2` and `1 ≤ g.natDegree`),
Algorithm VIII fails to recover `e`. -/
theorem gf8_sectionVIII_decoding_algorithm_refuted :
    ∃ (α : GaloisField 2 3) (b : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3))
      (L : Fin 7 → GaloisField 2 3) (g : (GaloisField 2 3)[X]) (e : Fin 7 → ZMod 2),
      IsPrimitiveRoot α 7 ∧
      (∀ j : Fin 3, b j = α ^ (j : ℕ)) ∧
      Function.Injective L ∧
      (∀ i : Fin 7, L i ≠ 0) ∧
      g.natDegree = 2 ∧
      (1 ≤ g.natDegree ∧ g.natDegree ≤ 7 - 1) ∧
      Irreducible g ∧
      (∀ i : Fin 7, g.eval (L i) ≠ 0) ∧
      hammingNorm e = 1 ∧
      hammingNorm e ≤ g.natDegree / 2 ∧
      paperDecodingAlgorithm b L
        (fun j : Fin (2 ^ 3 - 1) ↦ extendedSyndrome L g e j.1) ≠ e := by
  classical
  obtain ⟨α, b, hα, hb⟩ := gf8_exists_primitive_and_basis
  let E := GaloisField 2 3
  let L : Fin 7 → E := fun i ↦ α ^ (i : ℕ)
  let g : E[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  let i1 : Fin 7 := ⟨1, by decide⟩
  let i2 : Fin 7 := ⟨2, by decide⟩
  let e : Fin 7 → ZMod 2 := Pi.single i1 1
  have hLinj : Function.Injective L := fun i j hij ↦ Fin.ext (hα.pow_inj i.2 j.2 hij)
  have hL0 : ∀ i : Fin 7, L i ≠ 0 := fun i ↦ pow_ne_zero _ (hα.ne_zero (by decide))
  have hdeg : g.natDegree = 2 := gf8_goppaPoly_natDegree
  have hirr : Irreducible g := gf8_goppaPoly_irreducible
  have hgL : ∀ i : Fin 7, g.eval (L i) ≠ 0 := fun i ↦ InformationTheory.gf8_goppaPoly_ne_zero (L i)
  have hwt : hammingNorm e = 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin 7 ↦ e i ≠ 0) = {i1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e]
      by_cases h : i = i1
      · subst h; simp
      · simp [h]
    simp [hammingNorm, hfilt]
  have hsq : L i2 = L i1 ^ 2 := by
    simp [L, i1, i2]
  have hne : e i1 ≠ e i2 := by
    have h1 : e i1 = 1 := by simp [e]
    have h2 : e i2 = 0 := by simp [e, i1, i2]
    rw [h1, h2]
    exact one_ne_zero
  refine ⟨α, b, L, g, e, hα, hb, hLinj, hL0, hdeg, by omega, hirr, hgL, hwt, by omega, ?_⟩
  exact paperDecodingAlgorithm_fails_of_sq_mem b L
    (fun j : Fin (2 ^ 3 - 1) ↦ extendedSyndrome L g e j.1) hsq hne

end GF8RefutationWitness

end Papers.arxiv_1305_1022
