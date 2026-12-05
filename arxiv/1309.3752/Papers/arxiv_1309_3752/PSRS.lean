module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sian-Jheng Lin, Wei-Ho Chung, "Novel
   Repair-by-Transfer Codes and Systematic Exact-MBR Codes with Lower Complexities and Smaller
   Field Sizes", arXiv:1309.3752 (v1), https://arxiv.org/abs/1309.3752v1. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partially Systematic Reed-Solomon (PSRS) Codes

Formalizes both the polynomial-evaluation construction (Section 4.1) and the generator-polynomial
construction (Appendix A) of `(n, k, d)` Partially Systematic Reed-Solomon (PSRS) codes over any
field `F`, including partial systematicity, full erasure decoding from `d` codeword symbols or
coefficients, and partial erasure decoding of the systematic part from `k` symbols or coefficients
given the non-systematic part.

## Main declarations

- `Papers.arxiv_1309_3752.xSys`: first `k` evaluation points `x_0, ..., x_{k-1}`.
- `Papers.arxiv_1309_3752.psrsSystematicPoly`: systematic Lagrange interpolant `Φ(x)`.
- `Papers.arxiv_1309_3752.psrsVanishingPoly`: vanishing polynomial `Γ(x) = ∏_{i < k} (x - x_i)`.
- `Papers.arxiv_1309_3752.psrsNonSysMessagePoly`: non-systematic message polynomial `B(x)`.
- `Papers.arxiv_1309_3752.psrsNonSysPoly`: non-systematic coding polynomial `Δ(x) = Γ(x) B(x)`.
- `Papers.arxiv_1309_3752.psrsCodingPoly`: total coding polynomial `C(x) = Φ(x) + Δ(x)`.
- `Papers.arxiv_1309_3752.psrsEvalEncode`: polynomial-evaluation `(n, k, d)` PSRS encoder.
- `Papers.arxiv_1309_3752.psrsFullDecodeSys`: full erasure decoder for the systematic message `a`
  from any `d` codeword symbols.
- `Papers.arxiv_1309_3752.psrsFullDecodeNonSys`: full erasure decoder for the non-systematic
  message `b` from any `d` codeword symbols.
- `Papers.arxiv_1309_3752.psrsPartialDecodeSys`: partial erasure decoder for `a` from any `k`
  codeword symbols given `b`.
- `Papers.arxiv_1309_3752.psrsGenPoly0`: generator polynomial `g_0(x)` of degree `n - k`.
- `Papers.arxiv_1309_3752.psrsGenPoly1`: generator polynomial `g_1(x)` of degree `n - d`.
- `Papers.arxiv_1309_3752.psrsGenCodeword`: generator-polynomial `(n, k, d)` PSRS codeword
  `c(x) = c_0(x) + c_1(x)`.

## Source correspondence

- `arXiv:1309.3752v1`, Section 4.1 (Eqs. (35)–(44)).
- `arXiv:1309.3752v1`, Appendix A (Eqs. (52)–(53)).
-/

namespace Papers.arxiv_1309_3752

open Finset Polynomial

public section

noncomputable section

/-! ### Polynomial-Evaluation `(n, k, d)` PSRS Codes (Section 4.1) -/

section PolyEvalPSRS

variable {F : Type*} {n k d : ℕ}

/-- The first `k` evaluation points `x_0, ..., x_{k-1}` corresponding to the systematic
message coordinates (Section 4.1). -/
def xSys (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) : Fin k → F :=
  fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_trans hkd hdn)⟩

theorem xSys_def (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) :
    xSys x hkd hdn = fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_trans hkd hdn)⟩ := by
  unfold xSys
  rfl

@[simp]
theorem xSys_apply (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) (i : Fin k) :
    xSys x hkd hdn i = x ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_trans hkd hdn)⟩ := by
  unfold xSys
  rfl

/-- Injectivity of `xSys x hkd hdn` when `x` is injective. -/
theorem xSys_injective {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) :
    Function.Injective (xSys x hkd hdn) := by
  intro i j hij
  have hval : (⟨i.1, Nat.lt_of_lt_of_le i.2 (le_trans hkd hdn)⟩ : Fin n) =
      ⟨j.1, Nat.lt_of_lt_of_le j.2 (le_trans hkd hdn)⟩ := hx hij
  exact Fin.ext (congr_arg (Fin.val : Fin n → ℕ) hval)

variable [Field F]

/-- Systematic Lagrange interpolation polynomial `Φ(x)` of degree `< k` (Eq. (38)). -/
def psrsSystematicPoly (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) : F[X] :=
  Lagrange.interpolate univ (xSys x hkd hdn) a

theorem psrsSystematicPoly_def (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) :
    psrsSystematicPoly x hkd hdn a = Lagrange.interpolate univ (xSys x hkd hdn) a := by
  unfold psrsSystematicPoly
  rfl

/-- Vanishing polynomial `Γ(x) = ∏_{i < k} (x - x_i)` at the systematic evaluation points
(Eq. (40)). -/
def psrsVanishingPoly (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) : F[X] :=
  ∏ i : Fin k, (X - C (xSys x hkd hdn i))

theorem psrsVanishingPoly_def (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) :
    psrsVanishingPoly x hkd hdn = ∏ i : Fin k, (X - C (xSys x hkd hdn i)) := by
  unfold psrsVanishingPoly
  rfl

/-- Non-systematic message polynomial `B(x) = ∑_{i < d - k} b_i x^i` (Eq. (41)). -/
def psrsNonSysMessagePoly (b : Fin (d - k) → F) : F[X] :=
  ∑ i : Fin (d - k), C (b i) * X ^ i.1

theorem psrsNonSysMessagePoly_def (b : Fin (d - k) → F) :
    psrsNonSysMessagePoly b = ∑ i : Fin (d - k), C (b i) * X ^ i.1 := by
  unfold psrsNonSysMessagePoly
  rfl

/-- Non-systematic coding polynomial `Δ(x) = Γ(x) * B(x)` (Eq. (39)). -/
def psrsNonSysPoly (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (b : Fin (d - k) → F) : F[X] :=
  psrsVanishingPoly x hkd hdn * psrsNonSysMessagePoly b

theorem psrsNonSysPoly_def (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (b : Fin (d - k) → F) :
    psrsNonSysPoly x hkd hdn b = psrsVanishingPoly x hkd hdn * psrsNonSysMessagePoly b := by
  unfold psrsNonSysPoly
  rfl

/-- Total coding polynomial `C(x) = Φ(x) + Δ(x)` (Eq. (37)). -/
def psrsCodingPoly (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) (b : Fin (d - k) → F) : F[X] :=
  psrsSystematicPoly x hkd hdn a + psrsNonSysPoly x hkd hdn b

theorem psrsCodingPoly_def (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) (b : Fin (d - k) → F) :
    psrsCodingPoly x hkd hdn a b =
      psrsSystematicPoly x hkd hdn a + psrsNonSysPoly x hkd hdn b := by
  unfold psrsCodingPoly
  rfl

/-- Polynomial-evaluation `(n, k, d)` PSRS encoding `l ↦ C(x_l)` (Eq. (35)). -/
def psrsEvalEncode (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) (b : Fin (d - k) → F) : Fin n → F :=
  fun l ↦ (psrsCodingPoly x hkd hdn a b).eval (x l)

theorem psrsEvalEncode_def (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) (b : Fin (d - k) → F) :
    psrsEvalEncode x hkd hdn a b = fun l ↦ (psrsCodingPoly x hkd hdn a b).eval (x l) := by
  unfold psrsEvalEncode
  rfl

@[simp]
theorem psrsEvalEncode_apply (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) (b : Fin (d - k) → F) (l : Fin n) :
    psrsEvalEncode x hkd hdn a b l = (psrsCodingPoly x hkd hdn a b).eval (x l) := by
  unfold psrsEvalEncode
  rfl

/-- Degree bound `deg(Φ) < k` for the systematic Lagrange polynomial (Eq. (38)). -/
theorem degree_psrsSystematicPoly_lt {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) :
    (psrsSystematicPoly x hkd hdn a).degree < k := by
  have h : (psrsSystematicPoly x hkd hdn a).degree < ↑(#(univ : Finset (Fin k))) :=
    Lagrange.degree_interpolate_lt a (xSys_injective hx hkd hdn).injOn
  rwa [card_fin] at h

/-- Natural degree bound `natDegree(Φ) < k` when `0 < k`. -/
theorem natDegree_psrsSystematicPoly_lt {x : Fin n → F} (hx : Function.Injective x)
    (hk : 0 < k) (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) :
    (psrsSystematicPoly x hkd hdn a).natDegree < k := by
  by_cases h0 : psrsSystematicPoly x hkd hdn a = 0
  · simpa [h0] using hk
  · exact (natDegree_lt_iff_degree_lt h0).mpr (degree_psrsSystematicPoly_lt hx hkd hdn a)

/-- The vanishing polynomial `Γ(x)` is monic. -/
theorem monic_psrsVanishingPoly (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) :
    (psrsVanishingPoly x hkd hdn).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (xSys x hkd hdn i)

/-- The vanishing polynomial `Γ(x)` has natural degree `k`. -/
theorem natDegree_psrsVanishingPoly (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) :
    (psrsVanishingPoly x hkd hdn).natDegree = k := by
  simp [psrsVanishingPoly]

/-- The vanishing polynomial `Γ(x)` has degree `k`. -/
theorem degree_psrsVanishingPoly (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) :
    (psrsVanishingPoly x hkd hdn).degree = k := by
  rw [degree_eq_natDegree (monic_psrsVanishingPoly x hkd hdn).ne_zero,
    natDegree_psrsVanishingPoly]

/-- Coefficient extraction `(B(x)).coeff j = b_j` for `j < d - k`. -/
theorem coeff_psrsNonSysMessagePoly (b : Fin (d - k) → F) (j : Fin (d - k)) :
    (psrsNonSysMessagePoly b).coeff j.1 = b j := by
  change (lcoeff F j.1) (∑ i : Fin (d - k), C (b i) * X ^ i.1) = b j
  rw [map_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp only [lcoeff_apply, coeff_C_mul_X_pow]
    exact ite_eq_right fun h ↦ hij (Fin.ext h.symm)
  · intro hj
    exact absurd (mem_univ j) hj

/-- Degree bound `deg(B) < d - k` for the non-systematic message polynomial. -/
theorem degree_psrsNonSysMessagePoly_lt (b : Fin (d - k) → F) :
    (psrsNonSysMessagePoly b).degree < ((d - k : ℕ) : WithBot ℕ) := by
  rw [psrsNonSysMessagePoly]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe (d - k))).mpr fun i _ ↦
    lt_of_le_of_lt (degree_C_mul_X_pow_le i.1 (b i)) (WithBot.coe_lt_coe.mpr i.2)

/-- Degree bound `deg(Δ) < d` for `Δ(x) = Γ(x) * B(x)`. -/
theorem degree_psrsNonSysPoly_lt (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (b : Fin (d - k) → F) :
    (psrsNonSysPoly x hkd hdn b).degree < d := by
  by_cases hb : psrsNonSysMessagePoly b = 0
  · simp [psrsNonSysPoly, hb]
  · rw [psrsNonSysPoly, degree_mul, degree_psrsVanishingPoly]
    have hdegB := degree_psrsNonSysMessagePoly_lt b
    rw [degree_eq_natDegree hb] at hdegB ⊢
    have hnat : (psrsNonSysMessagePoly b).natDegree < d - k := WithBot.coe_lt_coe.mp hdegB
    rw [← Nat.cast_add]
    have hsum : k + (psrsNonSysMessagePoly b).natDegree < d := by omega
    exact WithBot.coe_lt_coe.mpr hsum

/-- Degree bound `deg(C) < d` for the total coding polynomial `C(x) = Φ(x) + Δ(x)`. -/
theorem degree_psrsCodingPoly_lt {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (b : Fin (d - k) → F) :
    (psrsCodingPoly x hkd hdn a b).degree < d := by
  rw [psrsCodingPoly]
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (degree_psrsNonSysPoly_lt x hkd hdn b))
  exact lt_of_lt_of_le (degree_psrsSystematicPoly_lt hx hkd hdn a) (WithBot.coe_le_coe.mpr hkd)

/-- Systematic evaluation property `Φ(x_i) = a_i` for `i < k`. -/
theorem eval_psrsSystematicPoly_xSys {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (i : Fin k) :
    (psrsSystematicPoly x hkd hdn a).eval (xSys x hkd hdn i) = a i :=
  Lagrange.eval_interpolate_at_node a (xSys_injective hx hkd hdn).injOn (mem_univ i)

/-- Vanishing property `Γ(x_i) = 0` for `i < k` (Eq. (40)). -/
theorem eval_psrsVanishingPoly_xSys (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) (i : Fin k) :
    (psrsVanishingPoly x hkd hdn).eval (xSys x hkd hdn i) = 0 := by
  rw [psrsVanishingPoly, eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

/-- Vanishing property `Δ(x_i) = 0` for `i < k`. -/
theorem eval_psrsNonSysPoly_xSys (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (b : Fin (d - k) → F) (i : Fin k) :
    (psrsNonSysPoly x hkd hdn b).eval (xSys x hkd hdn i) = 0 := by
  rw [psrsNonSysPoly, eval_mul, eval_psrsVanishingPoly_xSys, zero_mul]

/-- Partially systematic condition (Eqs. (36), (42)): the first `k` codeword symbols equal
the systematic message symbols `a_0, ..., a_{k-1}`. -/
theorem psrsEvalEncode_sys {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (b : Fin (d - k) → F) (i : Fin k) :
    psrsEvalEncode x hkd hdn a b ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_trans hkd hdn)⟩ = a i := by
  rw [psrsEvalEncode_apply, psrsCodingPoly, eval_add]
  have h1 : (psrsSystematicPoly x hkd hdn a).eval (xSys x hkd hdn i) = a i :=
    eval_psrsSystematicPoly_xSys hx hkd hdn a i
  have h2 : (psrsNonSysPoly x hkd hdn b).eval (xSys x hkd hdn i) = 0 :=
    eval_psrsNonSysPoly_xSys x hkd hdn b i
  simpa [xSys] using congr_arg₂ (· + ·) h1 h2

/-! #### Full Erasure Decoding from `d` Codeword Symbols (Section 4.1.1) -/

/-- Reconstructed coding polynomial `C_rec(x)` interpolated from `d` codeword symbols (Eq. (43)). -/
def psrsFullDecodePoly (x : Fin n → F) (z : Fin d ↪ Fin n) (y : Fin d → F) : F[X] :=
  Lagrange.interpolate univ (x ∘ z) y

/-- Full erasure decoder for the systematic message vector `a` from `d` codeword symbols. -/
def psrsFullDecodeSys (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (z : Fin d ↪ Fin n) (y : Fin d → F) : Fin k → F :=
  fun i ↦ ((psrsFullDecodePoly x z y) %ₘ (psrsVanishingPoly x hkd hdn)).eval (xSys x hkd hdn i)

/-- Full erasure decoder for the non-systematic message vector `b` from `d` codeword symbols. -/
def psrsFullDecodeNonSys (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (z : Fin d ↪ Fin n) (y : Fin d → F) : Fin (d - k) → F :=
  fun j ↦ ((psrsFullDecodePoly x z y) /ₘ (psrsVanishingPoly x hkd hdn)).coeff j.1

/-- Lagrange interpolation at any `d` distinct evaluation points recovers `C(x)` identically
(Eq. (43)). -/
theorem psrsFullDecodePoly_eq {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (b : Fin (d - k) → F)
    (z : Fin d ↪ Fin n) {y : Fin d → F}
    (hy : ∀ j, y j = psrsEvalEncode x hkd hdn a b (z j)) :
    psrsFullDecodePoly x z y = psrsCodingPoly x hkd hdn a b := by
  symm
  refine Lagrange.eq_interpolate_of_eval_eq y (hx.comp z.injective).injOn ?_ ?_
  · simpa using degree_psrsCodingPoly_lt hx hkd hdn a b
  · intro j _
    simpa [Function.comp_apply] using (hy j).symm

/-- Euclidean remainder `C(x) %ₘ Γ(x) = Φ(x)` (Section 4.1.1). -/
theorem psrsCodingPoly_modByMonic {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (b : Fin (d - k) → F) :
    psrsCodingPoly x hkd hdn a b %ₘ psrsVanishingPoly x hkd hdn =
      psrsSystematicPoly x hkd hdn a := by
  refine (div_modByMonic_unique (psrsNonSysMessagePoly b) (psrsSystematicPoly x hkd hdn a)
    (monic_psrsVanishingPoly x hkd hdn) ⟨rfl, ?_⟩).2
  rw [degree_psrsVanishingPoly]
  exact degree_psrsSystematicPoly_lt hx hkd hdn a

/-- Euclidean quotient `C(x) /ₘ Γ(x) = B(x)` (Section 4.1.1). -/
theorem psrsCodingPoly_divByMonic {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (b : Fin (d - k) → F) :
    psrsCodingPoly x hkd hdn a b /ₘ psrsVanishingPoly x hkd hdn =
      psrsNonSysMessagePoly b := by
  refine (div_modByMonic_unique (psrsNonSysMessagePoly b) (psrsSystematicPoly x hkd hdn a)
    (monic_psrsVanishingPoly x hkd hdn) ⟨rfl, ?_⟩).1
  rw [degree_psrsVanishingPoly]
  exact degree_psrsSystematicPoly_lt hx hkd hdn a

/-- Full erasure decoding recovers the systematic message `a` from any `d` codeword symbols. -/
theorem psrsFullDecodeSys_eq {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (b : Fin (d - k) → F)
    (z : Fin d ↪ Fin n) {y : Fin d → F}
    (hy : ∀ j, y j = psrsEvalEncode x hkd hdn a b (z j)) :
    psrsFullDecodeSys x hkd hdn z y = a := by
  ext i
  rw [psrsFullDecodeSys, psrsFullDecodePoly_eq hx hkd hdn a b z hy,
    psrsCodingPoly_modByMonic hx hkd hdn a b, eval_psrsSystematicPoly_xSys hx hkd hdn a i]

/-- Full erasure decoding recovers the non-systematic message `b` from any `d` codeword
symbols. -/
theorem psrsFullDecodeNonSys_eq {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (b : Fin (d - k) → F)
    (z : Fin d ↪ Fin n) {y : Fin d → F}
    (hy : ∀ j, y j = psrsEvalEncode x hkd hdn a b (z j)) :
    psrsFullDecodeNonSys x hkd hdn z y = b := by
  ext j
  rw [psrsFullDecodeNonSys, psrsFullDecodePoly_eq hx hkd hdn a b z hy,
    psrsCodingPoly_divByMonic hx hkd hdn a b, coeff_psrsNonSysMessagePoly]

/-! #### Partial Erasure Decoding from `k` Codeword Symbols (Section 4.1.2) -/

/-- Reconstructed systematic polynomial `Φ_rec(x)` interpolated from `k` adjusted codeword
symbols `y_j - Δ(z_j)` (Eq. (44)). -/
def psrsPartialDecodePoly (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (b : Fin (d - k) → F) (z : Fin k ↪ Fin n) (y : Fin k → F) : F[X] :=
  Lagrange.interpolate univ (x ∘ z) (fun j ↦ y j - (psrsNonSysPoly x hkd hdn b).eval (x (z j)))

/-- Partial erasure decoder recovering `a` from `k` codeword symbols when `b` is known. -/
def psrsPartialDecodeSys (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (b : Fin (d - k) → F) (z : Fin k ↪ Fin n) (y : Fin k → F) : Fin k → F :=
  fun i ↦ (psrsPartialDecodePoly x hkd hdn b z y).eval (xSys x hkd hdn i)

/-- Given `b`, subtracting `Δ(z_j)` from any `k` codeword symbols and interpolating recovers
`Φ(x)` identically (Eq. (44)). -/
theorem psrsPartialDecodePoly_eq {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (b : Fin (d - k) → F)
    (z : Fin k ↪ Fin n) {y : Fin k → F}
    (hy : ∀ j, y j = psrsEvalEncode x hkd hdn a b (z j)) :
    psrsPartialDecodePoly x hkd hdn b z y = psrsSystematicPoly x hkd hdn a := by
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ (hx.comp z.injective).injOn ?_ ?_
  · simpa using degree_psrsSystematicPoly_lt hx hkd hdn a
  · intro j _
    have hyj := hy j
    rw [psrsEvalEncode_apply, psrsCodingPoly, eval_add] at hyj
    simp [Function.comp_apply, hyj]

/-- Partial erasure decoding recovers the systematic message `a` from any `k` codeword symbols
given `b`. -/
theorem psrsPartialDecodeSys_eq {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) (b : Fin (d - k) → F)
    (z : Fin k ↪ Fin n) {y : Fin k → F}
    (hy : ∀ j, y j = psrsEvalEncode x hkd hdn a b (z j)) :
    psrsPartialDecodeSys x hkd hdn b z y = a := by
  ext i
  rw [psrsPartialDecodeSys, psrsPartialDecodePoly_eq hx hkd hdn a b z hy,
    eval_psrsSystematicPoly_xSys hx hkd hdn a i]

end PolyEvalPSRS

/-! ### Generator-Polynomial `(n, k, d)` PSRS Codes (Appendix A) -/

section GenPolyPSRS

variable {F : Type*} [Field F]

/-- Generator polynomial `g_0(x) = ∏_{j < n - k} (x - α^j)` of the `(n, k)` systematic RS
subcode (Appendix A). -/
def psrsGenPoly0 (α : F) (n k : ℕ) : F[X] :=
  ∏ j ∈ range (n - k), (X - C (α ^ j))

theorem psrsGenPoly0_def (α : F) (n k : ℕ) :
    psrsGenPoly0 α n k = ∏ j ∈ range (n - k), (X - C (α ^ j)) := by
  unfold psrsGenPoly0
  rfl

/-- Generator polynomial `g_1(x) = ∏_{j < n - d} (x - α^j)` of the `(n - k, d - k)` RS
subcode (Appendix A). -/
def psrsGenPoly1 (α : F) (n d : ℕ) : F[X] :=
  ∏ j ∈ range (n - d), (X - C (α ^ j))

theorem psrsGenPoly1_def (α : F) (n d : ℕ) :
    psrsGenPoly1 α n d = ∏ j ∈ range (n - d), (X - C (α ^ j)) := by
  unfold psrsGenPoly1
  rfl

/-- Systematic message polynomial `a(x) = ∑_{i < k} a_i x^i` (Appendix A). -/
def aPoly {k : ℕ} (a : Fin k → F) : F[X] :=
  ∑ i : Fin k, C (a i) * X ^ i.1

theorem aPoly_def {k : ℕ} (a : Fin k → F) :
    aPoly a = ∑ i : Fin k, C (a i) * X ^ i.1 := by
  unfold aPoly
  rfl

/-- Non-systematic message polynomial `b(x) = ∑_{i < d - k} b_i x^i` (Appendix A). -/
def bPoly {k d : ℕ} (b : Fin (d - k) → F) : F[X] :=
  ∑ i : Fin (d - k), C (b i) * X ^ i.1

theorem bPoly_def {k d : ℕ} (b : Fin (d - k) → F) :
    bPoly (k := k) (d := d) b = ∑ i : Fin (d - k), C (b i) * X ^ i.1 := by
  unfold bPoly
  rfl

/-- Systematic RS codeword polynomial `c_0(x) = x^{n-k} a(x) - (x^{n-k} a(x) mod g_0(x))`
(Eq. (52)). -/
def psrsGenCodeword0 (α : F) (n k : ℕ) (a : Fin k → F) : F[X] :=
  X ^ (n - k) * aPoly a - (X ^ (n - k) * aPoly a) %ₘ psrsGenPoly0 α n k

theorem psrsGenCodeword0_def (α : F) (n k : ℕ) (a : Fin k → F) :
    psrsGenCodeword0 α n k a =
      X ^ (n - k) * aPoly a - (X ^ (n - k) * aPoly a) %ₘ psrsGenPoly0 α n k := by
  unfold psrsGenCodeword0
  rfl

/-- Non-systematic-part codeword polynomial
`c_1(x) = x^{n-d} b(x) - (x^{n-d} b(x) mod g_1(x))` (Eq. (53)). -/
def psrsGenCodeword1 (α : F) (n k d : ℕ) (b : Fin (d - k) → F) : F[X] :=
  X ^ (n - d) * bPoly b - (X ^ (n - d) * bPoly b) %ₘ psrsGenPoly1 α n d

theorem psrsGenCodeword1_def (α : F) (n k d : ℕ) (b : Fin (d - k) → F) :
    psrsGenCodeword1 α n k d b =
      X ^ (n - d) * bPoly (k := k) (d := d) b -
        (X ^ (n - d) * bPoly (k := k) (d := d) b) %ₘ psrsGenPoly1 α n d := by
  unfold psrsGenCodeword1
  rfl

/-- Total generator-polynomial `(n, k, d)` PSRS codeword `c(x) = c_0(x) + c_1(x)`
(Appendix A). -/
def psrsGenCodeword (α : F) (n k d : ℕ) (a : Fin k → F) (b : Fin (d - k) → F) : F[X] :=
  psrsGenCodeword0 α n k a + psrsGenCodeword1 α n k d b

theorem psrsGenCodeword_def (α : F) (n k d : ℕ) (a : Fin k → F) (b : Fin (d - k) → F) :
    psrsGenCodeword α n k d a b = psrsGenCodeword0 α n k a + psrsGenCodeword1 α n k d b := by
  unfold psrsGenCodeword
  rfl

/-- Explicit extraction of the `k` systematic coefficients at positions `n - k + i`. -/
def psrsGenExtractSys (n k : ℕ) (c : F[X]) : Fin k → F :=
  fun i ↦ c.coeff (n - k + i.1)

/-- Explicit extraction of the `d - k` non-systematic coefficients from `c_1(x)` at positions
`n - d + j`. -/
def psrsGenExtractNonSys (n k d : ℕ) (c₁ : F[X]) : Fin (d - k) → F :=
  fun j ↦ c₁.coeff (n - d + j.1)

/-- `g_0(x)` is monic. -/
theorem monic_psrsGenPoly0 (α : F) (n k : ℕ) : (psrsGenPoly0 α n k).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (α ^ j)

/-- `g_1(x)` is monic. -/
theorem monic_psrsGenPoly1 (α : F) (n d : ℕ) : (psrsGenPoly1 α n d).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (α ^ j)

/-- `deg(g_0) = n - k`. -/
theorem degree_psrsGenPoly0 (α : F) (n k : ℕ) : (psrsGenPoly0 α n k).degree = (n - k : ℕ) := by
  rw [psrsGenPoly0, degree_prod]
  simp only [degree_X_sub_C, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_withBot]

/-- `deg(g_1) = n - d`. -/
theorem degree_psrsGenPoly1 (α : F) (n d : ℕ) : (psrsGenPoly1 α n d).degree = (n - d : ℕ) := by
  rw [psrsGenPoly1, degree_prod]
  simp only [degree_X_sub_C, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_withBot]

/-- `g_0(x)` divides `c_0(x)` (Eq. (52)). -/
theorem psrsGenPoly0_dvd_psrsGenCodeword0 {k : ℕ} (α : F) (n : ℕ) (a : Fin k → F) :
    psrsGenPoly0 α n k ∣ psrsGenCodeword0 α n k a := by
  rw [psrsGenCodeword0, modByMonic_eq_sub_mul_div, sub_sub_cancel]
  exact dvd_mul_right _ _

/-- `g_1(x)` divides `c_1(x)` (Eq. (53)). -/
theorem psrsGenPoly1_dvd_psrsGenCodeword1 {k d : ℕ} (α : F) (n : ℕ) (b : Fin (d - k) → F) :
    psrsGenPoly1 α n d ∣ psrsGenCodeword1 α n k d b := by
  rw [psrsGenCodeword1, modByMonic_eq_sub_mul_div, sub_sub_cancel]
  exact dvd_mul_right _ _

/-- Since `k ≤ d`, `n - d ≤ n - k`, so `g_1(x)` divides `g_0(x)`. -/
theorem psrsGenPoly1_dvd_psrsGenPoly0 {k d : ℕ} (α : F) (n : ℕ) (hkd : k ≤ d) :
    psrsGenPoly1 α n d ∣ psrsGenPoly0 α n k :=
  prod_dvd_prod_of_subset (range (n - d)) (range (n - k)) _
    (range_mono (Nat.sub_le_sub_left hkd n))

/-- `g_1(x)` divides `c(x) = c_0(x) + c_1(x)` whenever `k ≤ d`. -/
theorem psrsGenPoly1_dvd_psrsGenCodeword {k d : ℕ} (α : F) (n : ℕ) (hkd : k ≤ d)
    (a : Fin k → F) (b : Fin (d - k) → F) :
    psrsGenPoly1 α n d ∣ psrsGenCodeword α n k d a b :=
  dvd_add (dvd_trans (psrsGenPoly1_dvd_psrsGenPoly0 α n hkd)
    (psrsGenPoly0_dvd_psrsGenCodeword0 α n a))
    (psrsGenPoly1_dvd_psrsGenCodeword1 α n b)

/-- `gcd(g_0(x), g_1(x))` is associated to `g_1(x)` for `k ≤ d` (since `g_1` divides `g_0`). -/
theorem gcd_psrsGenPoly0_psrsGenPoly1 [DecidableEq F] {k d : ℕ} (α : F) (n : ℕ) (hkd : k ≤ d) :
    Associated (EuclideanDomain.gcd (psrsGenPoly0 α n k) (psrsGenPoly1 α n d))
      (psrsGenPoly1 α n d) :=
  associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_right _ _)
    (EuclideanDomain.dvd_gcd (psrsGenPoly1_dvd_psrsGenPoly0 α n hkd) dvd_rfl)

private theorem degree_finSum_C_mul_X_pow_lt {m : ℕ} (v : Fin m → F) :
    (∑ i : Fin m, C (v i) * X ^ i.1).degree < (m : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i _ ↦
    lt_of_le_of_lt (degree_C_mul_X_pow_le i.1 (v i)) (WithBot.coe_lt_coe.mpr i.2)

private theorem coeff_finSum_C_mul_X_pow {m : ℕ} (v : Fin m → F) (j : Fin m) :
    (∑ i : Fin m, C (v i) * X ^ i.1).coeff j.1 = v j := by
  change (lcoeff F j.1) (∑ i : Fin m, C (v i) * X ^ i.1) = v j
  rw [map_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp only [lcoeff_apply, coeff_C_mul_X_pow]
    exact ite_eq_right fun h ↦ hij (Fin.ext h.symm)
  · intro hj
    exact absurd (mem_univ j) hj

/-- Degree bound `deg(c_0) < n` for `k ≤ n`. -/
theorem degree_psrsGenCodeword0_lt {k : ℕ} (α : F) {n : ℕ} (hkn : k ≤ n) (a : Fin k → F) :
    (psrsGenCodeword0 α n k a).degree < n := by
  rw [psrsGenCodeword0]
  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    rw [degree_X_pow]
    have ha : (aPoly a).degree < (k : WithBot ℕ) := degree_finSum_C_mul_X_pow_lt a
    rcases eq_or_ne (aPoly a) 0 with h0 | hne
    · simp [h0]
    · rw [degree_eq_natDegree hne] at ha ⊢
      have hnat : (aPoly a).natDegree < k := WithBot.coe_lt_coe.mp ha
      rw [← Nat.cast_add]
      have hsum : n - k + (aPoly a).natDegree < n := by omega
      exact WithBot.coe_lt_coe.mpr hsum
  · refine lt_of_lt_of_le (degree_modByMonic_lt _ (monic_psrsGenPoly0 α n k)) ?_
    rw [degree_psrsGenPoly0]
    exact WithBot.coe_le_coe.mpr (Nat.sub_le n k)

/-- Degree bound `deg(c_1) < n - k` for `k ≤ d ≤ n`. -/
theorem degree_psrsGenCodeword1_lt {k d : ℕ} (α : F) {n : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (b : Fin (d - k) → F) :
    (psrsGenCodeword1 α n k d b).degree < (n - k : ℕ) := by
  rw [psrsGenCodeword1]
  refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    rw [degree_X_pow]
    have hb : (bPoly b).degree < ((d - k : ℕ) : WithBot ℕ) := degree_finSum_C_mul_X_pow_lt b
    rcases eq_or_ne (bPoly b) 0 with h0 | hne
    · simp [h0]
    · rw [degree_eq_natDegree hne] at hb ⊢
      have hnat : (bPoly b).natDegree < d - k := WithBot.coe_lt_coe.mp hb
      rw [← Nat.cast_add]
      have hsum : n - d + (bPoly b).natDegree < n - k := by omega
      exact WithBot.coe_lt_coe.mpr hsum
  · refine lt_of_lt_of_le (degree_modByMonic_lt _ (monic_psrsGenPoly1 α n d)) ?_
    rw [degree_psrsGenPoly1]
    exact WithBot.coe_le_coe.mpr (Nat.sub_le_sub_left hkd n)

/-- Degree bound `deg(c) < n` for `k ≤ d ≤ n`. -/
theorem degree_psrsGenCodeword_lt {k d : ℕ} (α : F) {n : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) (b : Fin (d - k) → F) :
    (psrsGenCodeword α n k d a b).degree < n := by
  rw [psrsGenCodeword]
  refine lt_of_le_of_lt (degree_add_le _ _)
    (max_lt (degree_psrsGenCodeword0_lt α (le_trans hkd hdn) a) ?_)
  exact lt_of_lt_of_le (degree_psrsGenCodeword1_lt α hkd hdn b)
    (WithBot.coe_le_coe.mpr (Nat.sub_le n k))

/-- Systematic coefficient property for `c_0(x)`: `c_0[n - k + i] = a_i`. -/
theorem coeff_psrsGenCodeword0_sys {k : ℕ} (α : F) (n : ℕ) (a : Fin k → F) (i : Fin k) :
    (psrsGenCodeword0 α n k a).coeff (n - k + i.1) = a i := by
  have hr : ((X ^ (n - k) * aPoly a) %ₘ psrsGenPoly0 α n k).coeff (n - k + i.1) = 0 := by
    refine coeff_eq_zero_of_degree_lt ?_
    refine lt_of_lt_of_le (degree_modByMonic_lt _ (monic_psrsGenPoly0 α n k)) ?_
    rw [degree_psrsGenPoly0]
    exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
  rw [psrsGenCodeword0, coeff_sub, hr, sub_zero, add_comm (n - k) i.1, coeff_X_pow_mul, aPoly,
    coeff_finSum_C_mul_X_pow]

/-- Vanishing of `c_1(x)` in the top `k` coefficients (`n - k` through `n - 1`). -/
theorem coeff_psrsGenCodeword1_sys {k d : ℕ} (α : F) {n : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (b : Fin (d - k) → F) (i : Fin k) :
    (psrsGenCodeword1 α n k d b).coeff (n - k + i.1) = 0 := by
  refine coeff_eq_zero_of_degree_lt ?_
  exact lt_of_lt_of_le (degree_psrsGenCodeword1_lt α hkd hdn b)
    (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))

/-- Partially systematic coefficient property (Appendix A): the systematic message `a`
appears verbatim in coefficients `x^{n-k}, ..., x^{n-1}` of `c(x)`. -/
theorem coeff_psrsGenCodeword_sys {k d : ℕ} (α : F) {n : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) (b : Fin (d - k) → F) (i : Fin k) :
    (psrsGenCodeword α n k d a b).coeff (n - k + i.1) = a i := by
  rw [psrsGenCodeword, coeff_add, coeff_psrsGenCodeword0_sys α n a i,
    coeff_psrsGenCodeword1_sys α hkd hdn b i, add_zero]

/-- `psrsGenExtractSys` recovers `a` from `psrsGenCodeword α n k d a b`. -/
theorem psrsGenExtractSys_psrsGenCodeword {k d : ℕ} (α : F) {n : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) (b : Fin (d - k) → F) :
    psrsGenExtractSys n k (psrsGenCodeword α n k d a b) = a :=
  funext fun i ↦ coeff_psrsGenCodeword_sys α hkd hdn a b i

/-- `psrsGenExtractNonSys` recovers `b` from `psrsGenCodeword1 α n k d b`. -/
theorem psrsGenExtractNonSys_psrsGenCodeword1 {k d : ℕ} (α : F) (n : ℕ)
    (b : Fin (d - k) → F) :
    psrsGenExtractNonSys n k d (psrsGenCodeword1 α n k d b) = b := by
  ext j
  have hr : ((X ^ (n - d) * bPoly b) %ₘ psrsGenPoly1 α n d).coeff (n - d + j.1) = 0 := by
    refine coeff_eq_zero_of_degree_lt ?_
    refine lt_of_lt_of_le (degree_modByMonic_lt _ (monic_psrsGenPoly1 α n d)) ?_
    rw [degree_psrsGenPoly1]
    exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
  rw [psrsGenExtractNonSys, psrsGenCodeword1, coeff_sub, hr, sub_zero, add_comm (n - d) j.1,
    coeff_X_pow_mul, bPoly, coeff_finSum_C_mul_X_pow]

/-- Core Vandermonde erasure uniqueness lemma for generator-polynomial RS codes: if `p` has
degree `< n`, is divisible by `∏_{j < n - m} (x - α^j)` where `1, α, ..., α^{n-1}` are distinct,
and has `m` vanishing coefficients, then `p = 0`. -/
theorem eq_zero_of_genPoly_dvd_of_coeff_eq_zero {n m : ℕ} {α : F}
    (hα : ∀ i j : Fin n, α ^ i.1 = α ^ j.1 → i = j)
    {p : F[X]} (hdvd : (∏ j ∈ range (n - m), (X - C (α ^ j))) ∣ p)
    (hdeg : p.degree < n) (z : Fin m ↪ Fin n)
    (hz : ∀ j : Fin m, p.coeff (z j).1 = 0) :
    p = 0 := by
  classical
  let known : Finset (Fin n) := univ.image z
  let rem : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i ∉ known)
  have hknown_card : known.card = m := by
    rw [card_image_of_injective _ z.injective, card_fin]
  have hrem_card : rem.card = n - m := by
    have hsplit := card_filter_add_card_filter_not (s := univ) (p := fun i : Fin n ↦ i ∈ known)
    have hinter : univ.filter (fun i : Fin n ↦ i ∈ known) = known := by
      ext i; simp
    rw [hinter, hknown_card, card_fin] at hsplit
    exact Nat.eq_sub_of_add_eq' hsplit
  let e : Fin (n - m) ≃ rem := (rem.equivFinOfCardEq hrem_card).symm
  let u : Fin (n - m) → Fin n := fun t ↦ (e t).1
  have hu_inj : Function.Injective u := Subtype.val_injective.comp e.injective
  have hv_inj : Function.Injective (fun t : Fin (n - m) ↦ α ^ (u t).1) := by
    intro t₁ t₂ ht
    exact hu_inj (hα (u t₁) (u t₂) ht)
  have hp_sum : p = ∑ i : Fin n, C (p.coeff i.1) * X ^ i.1 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (p.coeff i) * X ^ i)]
      simp_rw [C_mul_X_pow_eq_monomial]
      exact as_sum_range' p n ((natDegree_lt_iff_degree_lt hp0).mpr hdeg)
  have hcoeff_not_rem : ∀ i : Fin n, i ∉ rem → p.coeff i.1 = 0 := by
    intro i hi
    have hik : i ∈ known := by
      simpa [rem] using hi
    rcases mem_image.mp hik with ⟨j, _, rfl⟩
    exact hz j
  have hvanish : ∀ r : Fin (n - m),
      (∑ t : Fin (n - m), p.coeff (u t).1 * (α ^ (u t).1) ^ r.1) = 0 := by
    intro r
    have hroot : (∏ j ∈ range (n - m), (X - C (α ^ j))).eval (α ^ r.1) = 0 := by
      rw [eval_prod]
      exact prod_eq_zero (mem_range.mpr r.2) (by simp)
    have heval : p.eval (α ^ r.1) = 0 := by
      rcases hdvd with ⟨q, rfl⟩
      rw [eval_mul, hroot, zero_mul]
    rw [hp_sum, eval_finsetSum] at heval
    simp only [eval_mul, eval_C, eval_pow, eval_X] at heval
    have hrestrict : ∑ i : Fin n, p.coeff i.1 * (α ^ r.1) ^ i.1 =
        ∑ i ∈ rem, p.coeff i.1 * (α ^ r.1) ^ i.1 := by
      symm
      refine sum_subset (subset_univ rem) fun i _ hi ↦ ?_
      rw [hcoeff_not_rem i hi, zero_mul]
    rw [hrestrict] at heval
    have hreindex : ∑ t : Fin (n - m), p.coeff (u t).1 * (α ^ (u t).1) ^ r.1 =
        ∑ i ∈ rem, p.coeff i.1 * (α ^ r.1) ^ i.1 := by
      refine sum_bij (fun t _ ↦ u t) (fun t _ ↦ (e t).2) ?_ ?_ ?_
      · intro t₁ _ t₂ _ ht
        exact hu_inj ht
      · intro i hi
        refine ⟨e.symm ⟨i, hi⟩, mem_univ _, ?_⟩
        simp [u]
      · intro t _
        rw [← pow_mul, mul_comm, pow_mul]
        ring
    rwa [hreindex]
  have hzero_vec : (fun t : Fin (n - m) ↦ p.coeff (u t).1) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv_inj hvanish
  rw [hp_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ rem
  · have ht : u (e.symm ⟨i, hi⟩) = i := by simp [u]
    have hc : p.coeff i.1 = 0 := by
      rw [← ht]
      exact congr_fun hzero_vec (e.symm ⟨i, hi⟩)
    simp [hc]
  · simp [hcoeff_not_rem i hi]

/-- Full erasure uniqueness for generator-polynomial `(n, k, d)` PSRS codes (Appendix A.1):
if `c(x)` has `g_1(x) ∣ c(x)` and `deg(c) < n`, then `c(x)` is uniquely determined by any `d`
coefficients. -/
theorem psrsGenCodeword_eq_of_coeff_eq_on_d {n d : ℕ} {α : F}
    (hα : ∀ i j : Fin n, α ^ i.1 = α ^ j.1 → i = j)
    {c₁ c₂ : F[X]} (hdvd₁ : psrsGenPoly1 α n d ∣ c₁) (hdvd₂ : psrsGenPoly1 α n d ∣ c₂)
    (hdeg₁ : c₁.degree < n) (hdeg₂ : c₂.degree < n)
    (z : Fin d ↪ Fin n) (hz : ∀ j : Fin d, c₁.coeff (z j).1 = c₂.coeff (z j).1) :
    c₁ = c₂ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_genPoly_dvd_of_coeff_eq_zero hα (dvd_sub hdvd₁ hdvd₂) ?_ z ?_
  · refine lt_of_le_of_lt (degree_sub_le c₁ c₂) (max_lt hdeg₁ hdeg₂)
  · intro j
    rw [coeff_sub, sub_eq_zero]
    exact hz j

/-- Full erasure decoding uniqueness of `(a, b)` from any `d` coefficients of
`psrsGenCodeword α n k d a b` (Appendix A.1). -/
theorem psrsGenFullDecode_unique {n k d : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) {α : F}
    (hα : ∀ i j : Fin n, α ^ i.1 = α ^ j.1 → i = j)
    (a₁ a₂ : Fin k → F) (b₁ b₂ : Fin (d - k) → F) (z : Fin d ↪ Fin n)
    (hz : ∀ j : Fin d,
      (psrsGenCodeword α n k d a₁ b₁).coeff (z j).1 =
      (psrsGenCodeword α n k d a₂ b₂).coeff (z j).1) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hc : psrsGenCodeword α n k d a₁ b₁ = psrsGenCodeword α n k d a₂ b₂ :=
    psrsGenCodeword_eq_of_coeff_eq_on_d hα
      (psrsGenPoly1_dvd_psrsGenCodeword α n hkd a₁ b₁)
      (psrsGenPoly1_dvd_psrsGenCodeword α n hkd a₂ b₂)
      (degree_psrsGenCodeword_lt α hkd hdn a₁ b₁)
      (degree_psrsGenCodeword_lt α hkd hdn a₂ b₂) z hz
  have ha : a₁ = a₂ := by
    rw [← psrsGenExtractSys_psrsGenCodeword α hkd hdn a₁ b₁, hc,
      psrsGenExtractSys_psrsGenCodeword α hkd hdn a₂ b₂]
  refine ⟨ha, ?_⟩
  subst ha
  have hc1 : psrsGenCodeword1 α n k d b₁ = psrsGenCodeword1 α n k d b₂ := by
    have hadd := hc
    rw [psrsGenCodeword, psrsGenCodeword] at hadd
    exact add_left_cancel hadd
  rw [← psrsGenExtractNonSys_psrsGenCodeword1 α n b₁, hc1,
    psrsGenExtractNonSys_psrsGenCodeword1 α n b₂]

/-- Partial erasure decoding uniqueness of `a` from any `k` coefficients of
`psrsGenCodeword α n k d a b` given `b` (Appendix A.2). -/
theorem psrsGenPartialDecode_unique {n k d : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) {α : F}
    (hα : ∀ i j : Fin n, α ^ i.1 = α ^ j.1 → i = j)
    (a₁ a₂ : Fin k → F) (b : Fin (d - k) → F) (z : Fin k ↪ Fin n)
    (hz : ∀ j : Fin k,
      (psrsGenCodeword α n k d a₁ b).coeff (z j).1 =
      (psrsGenCodeword α n k d a₂ b).coeff (z j).1) :
    a₁ = a₂ := by
  have hkn : k ≤ n := le_trans hkd hdn
  have hc0 : psrsGenCodeword0 α n k a₁ = psrsGenCodeword0 α n k a₂ := by
    rw [← sub_eq_zero]
    refine eq_zero_of_genPoly_dvd_of_coeff_eq_zero hα
      (dvd_sub (psrsGenPoly0_dvd_psrsGenCodeword0 α n a₁)
        (psrsGenPoly0_dvd_psrsGenCodeword0 α n a₂))
      (lt_of_le_of_lt (degree_sub_le _ _)
        (max_lt (degree_psrsGenCodeword0_lt α hkn a₁) (degree_psrsGenCodeword0_lt α hkn a₂)))
      z ?_
    intro j
    have hzj := hz j
    rw [psrsGenCodeword, psrsGenCodeword, coeff_add, coeff_add] at hzj
    rw [coeff_sub, sub_eq_zero]
    exact add_right_cancel hzj
  ext i
  rw [← coeff_psrsGenCodeword0_sys α n a₁ i, hc0, coeff_psrsGenCodeword0_sys α n a₂ i]

end GenPolyPSRS

end

end

end Papers.arxiv_1309_3752
