module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Felix Krahmer, "Fast Subspace
   Approximation via Greedy Least-Squares", arXiv:1312.1413 (v1),
   https://arxiv.org/abs/1312.1413. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1312_1413.WidthOpt
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Dimensionality Reduction via Greedy Least-Squares: Order Statistics & Subset Selection

Formalization of the core greedy least-squares lemmas and remarks in Section 3 (`sec:dimReduct`)
of Mark Iwen and Felix Krahmer, *Fast Subspace Approximation via Greedy Least-Squares*
(`arXiv:1312.1413v1`):

* Top-`n` singular subspace `svdSubspace`, nondecreasing residual permutation `residualOrder`,
  and symmetrized greedy subset selection `greedySubset`.
* **Lemma 2 (Eqs. (17)–(27))**: `lemma_orderstat_lp` and `lemma_orderstat_infty`.
* **Lemma 3 (Eqs. (28)–(31))**: `lemma_froblem` (proving both the unconditional
  non-strict bound and the strict bound when `0 < d^{(∞)}_n(P, ℝ^N)`).
* **Remark 1 (Eq. (32))**: `remark_randSVD` for approximate low-rank factors.
* **Lemma 4 (Eqs. (33)–(40))**: `lemma_froblemlp` (proving both the explicit
  integral bound and the `4 √ξ` bound for the same greedy subset).
* **Remark 2 (Eqs. (41)–(44))**: `remark_estKolWidth_infty` and
  `remark_estKolWidth_lp`.

## Main declarations

* `Papers.«arxiv-1312.1413».svdSubspace`
* `Papers.«arxiv-1312.1413».residualOrder`
* `Papers.«arxiv-1312.1413».greedySubset`
* `Papers.«arxiv-1312.1413».lemma_orderstat_lp`
* `Papers.«arxiv-1312.1413».lemma_orderstat_infty`
* `Papers.«arxiv-1312.1413».lemma_froblem`
* `Papers.«arxiv-1312.1413».remark_randSVD`
* `Papers.«arxiv-1312.1413».lemma_froblemlp`
* `Papers.«arxiv-1312.1413».remark_estKolWidth_infty`
* `Papers.«arxiv-1312.1413».remark_estKolWidth_lp`

## Source correspondence

* `Kolm_Width_JVer_SUBMITTED.tex`, Section 3:
  - Lemma 2 -> `lemma_orderstat_lp`, `lemma_orderstat_infty`
  - Lemma 3 -> `lemma_froblem`
  - Remark 1 -> `remark_randSVD`
  - Lemma 4 -> `lemma_froblemlp`
  - Remark 2 -> `remark_estKolWidth_infty`, `remark_estKolWidth_lp`
-/

public section

open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_1312_1413

open scoped Papers.arxiv_1312_1413

/-! ### 1. Top-`n` Singular Subspace and Greedy Subset Construction -/

private theorem norm_sub_starProjection_le_of_mem {N : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (x : EuclideanSpace ℝ (Fin N)) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ S) :
    ‖x - S.starProjection x‖ ≤ ‖x - y‖ := by
  have horth : ⟪S.starProjection x - y, x - S.starProjection x⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (S.sub_mem (Submodule.starProjection_apply_mem S x) hy)
      (S.sub_starProjection_mem_orthogonal x)
  have hpyth : ‖x - y‖ ^ 2 =
      ‖x - S.starProjection x‖ ^ 2 + ‖S.starProjection x - y‖ ^ 2 := by
    have hsplit : x - y = (x - S.starProjection x) + (S.starProjection x - y) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm, horth]
    ring
  have hsq : ‖x - S.starProjection x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    linarith [sq_nonneg ‖S.starProjection x - y‖]
  nlinarith [norm_nonneg (x - S.starProjection x), norm_nonneg (x - y)]

private theorem exists_sup_submodule_finrank_eq {N n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hW : Module.finrank ℝ W ≤ n) (hnN : n ≤ N) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin N)), W ≤ S ∧ Module.finrank ℝ S = n := by
  have horth_sum := Submodule.finrank_add_finrank_orthogonal W
  simp only [finrank_euclideanSpace, Fintype.card_fin] at horth_sum
  set k := n - Module.finrank ℝ W
  have hk_le : k ≤ Module.finrank ℝ Wᗮ := by omega
  let b := Module.finBasis ℝ Wᗮ
  let v : Fin k → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ (b (Fin.castLE hk_le i) : EuclideanSpace ℝ (Fin N))
  have hv_lin : LinearIndependent ℝ v := by
    have hb_lin : LinearIndependent ℝ (fun i : Fin k ↦ b (Fin.castLE hk_le i)) :=
      b.linearIndependent.comp _ (Fin.castLE_injective hk_le)
    exact (Wᗮ.subtype.linearIndependent_iff (Submodule.ker_subtype Wᗮ)).mpr hb_lin
  set U := Submodule.span ℝ (Set.range v)
  have hU_le : U ≤ Wᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hk_le i)).2
  have hU_dim : Module.finrank ℝ U = k := by
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hdisj : Disjoint W U := by
    rw [Submodule.disjoint_def]
    intro x hxW hxU
    have h0 := Submodule.inner_right_of_mem_orthogonal hxW (hU_le hxU)
    exact inner_self_eq_zero.mp h0
  refine ⟨W ⊔ U, le_sup_left, ?_⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hdisj.eq_bot, finrank_bot, add_zero, hU_dim] at hsup
  omega

private theorem finrank_range_toEuclideanLin_eq_rank {N M : ℕ}
    (A : Matrix (Fin N) (Fin M) ℝ) :
    Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = A.rank :=
  (Matrix.rank_eq_finrank_range_toEuclideanLin A).symm

/-- An `n`-dimensional linear subspace `S ⊆ ℝ^N` containing the column space of the rank-`n`
truncated SVD `(pointMatrix P).truncatedSVD n`. -/
noncomputable def svdSubspace {N M : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N)) (n : ℕ) (hnN : n ≤ N) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Classical.choose <| exists_sup_submodule_finrank_eq
    (LinearMap.range ((pointMatrix P).truncatedSVD n).toEuclideanLin)
    ((finrank_range_toEuclideanLin_eq_rank _).trans_le
      (Matrix.rank_truncatedSVD_le (pointMatrix P) n)) hnN

theorem range_truncatedSVD_le_svdSubspace {N M : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N)) (n : ℕ) (hnN : n ≤ N) :
    LinearMap.range ((pointMatrix P).truncatedSVD n).toEuclideanLin ≤
      svdSubspace P n hnN :=
  (Classical.choose_spec <| exists_sup_submodule_finrank_eq
    (LinearMap.range ((pointMatrix P).truncatedSVD n).toEuclideanLin)
    ((finrank_range_toEuclideanLin_eq_rank _).trans_le
      (Matrix.rank_truncatedSVD_le (pointMatrix P) n)) hnN).1

theorem finrank_svdSubspace {N M : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N)) (n : ℕ) (hnN : n ≤ N) :
    Module.finrank ℝ (svdSubspace P n hnN) = n :=
  (Classical.choose_spec <| exists_sup_submodule_finrank_eq
    (LinearMap.range ((pointMatrix P).truncatedSVD n).toEuclideanLin)
    ((finrank_range_toEuclideanLin_eq_rank _).trans_le
      (Matrix.rank_truncatedSVD_le (pointMatrix P) n)) hnN).2

/-- Permutation ordering `P` by nondecreasing residual norm `‖P j - Π_S(P j)‖_2` (Eq. (18)). -/
noncomputable def residualOrder {N M : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N)) (n : ℕ) (hnN : n ≤ N) :
    Equiv.Perm (Fin M) :=
  Tuple.sort (fun j ↦ ‖P j - (svdSubspace P n hnN).starProjection (P j)‖)

theorem monotone_residualOrder {N M : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N)) (n : ℕ) (hnN : n ≤ N) :
    Monotone (fun m : Fin M ↦
      ‖P (residualOrder P n hnN m) -
        (svdSubspace P n hnN).starProjection (P (residualOrder P n hnN m))‖) :=
  Tuple.monotone_sort (fun j ↦ ‖P j - (svdSubspace P n hnN).starProjection (P j)‖)

/-- Symmetrized greedy subset `P' ⊆ Pset` formed from `0` and the first
`k₀ = min M ⌈(1 - 1/ξ) M⌉` points in `residualOrder`, closed under negation (Eq. (29)). -/
noncomputable def greedySubset {N M : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N)) (n : ℕ) (hnN : n ≤ N) (ξ : ℝ) :
    Finset (EuclideanSpace ℝ (Fin N)) :=
  let l := residualOrder P n hnN
  let k₀ := min M ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊
  let base := insert 0
    ((Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀)).image (fun j ↦ P (l j)))
  base ∪ base.image Neg.neg

private theorem rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem frobenius_norm_sq_eq_sum {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin M, ‖A i j‖ ^ (2 : ℝ) := by
  rw [Matrix.frobenius_norm_def]
  exact rpow_half_sq
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

private theorem frobenius_norm_pointMatrix_sub_sq {N M : ℕ}
    (P Q : Fin M → EuclideanSpace ℝ (Fin N)) :
    ‖pointMatrix P - pointMatrix Q‖ ^ 2 = ∑ j : Fin M, ‖P j - Q j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.sub_apply, pointMatrix_apply, PiLp.sub_apply, Real.rpow_two,
    Real.norm_eq_abs, sq_abs]

private theorem sum_sq_residual_submodule_le_frobenius {N M : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N))
    (L : Matrix (Fin N) (Fin M) ℝ)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hLS : LinearMap.range L.toEuclideanLin ≤ S) :
    ∑ j : Fin M, ‖P j - S.starProjection (P j)‖ ^ 2 ≤ ‖pointMatrix P - L‖ ^ 2 := by
  let c : Fin M → EuclideanSpace ℝ (Fin N) :=
    fun j ↦ L.toEuclideanLin (EuclideanSpace.single j 1)
  have hc_mat : pointMatrix c = L := by
    ext i j
    simp only [pointMatrix_apply, c, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← hc_mat, frobenius_norm_pointMatrix_sub_sq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hmem : c j ∈ S := hLS ⟨EuclideanSpace.single j 1, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_starProjection_le_of_mem (P j) hmem) 2

private theorem sum_sq_residual_svdSubspace_le {N M : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N)) (n : ℕ) (hnN : n ≤ N) :
    ∑ j : Fin M, ‖P j - (svdSubspace P n hnN).starProjection (P j)‖ ^ 2 ≤
      ‖pointMatrix P - (pointMatrix P).truncatedSVD n‖ ^ 2 :=
  sum_sq_residual_submodule_le_frobenius P ((pointMatrix P).truncatedSVD n)
    (range_truncatedSVD_le_svdSubspace P n hnN)

private theorem frobenius_norm_sub_truncatedSVD_le_of_submodule {N M n : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N))
    (S_opt : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hdim : Module.finrank ℝ S_opt = n) :
    ‖pointMatrix P - (pointMatrix P).truncatedSVD n‖ ^ 2 ≤
      ∑ j : Fin M, ‖P j - S_opt.starProjection (P j)‖ ^ 2 := by
  let X := pointMatrix P
  let Y := pointMatrix (fun j ↦ S_opt.starProjection (P j))
  let E := pointMatrix (fun j ↦ P j - S_opt.starProjection (P j))
  have hXYE : X = Y + E := by
    ext i j
    simp [X, Y, E, pointMatrix_apply]
  have hY_range : LinearMap.range Y.toEuclideanLin ≤ S_opt := by
    rintro _ ⟨v, rfl⟩
    have heq : Y.toEuclideanLin v =
        ∑ j : Fin M, v.ofLp j • S_opt.starProjection (P j) := by
      ext i
      simp [Y, pointMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_apply, mul_comm]
    rw [heq]
    exact S_opt.sum_mem fun j _ ↦ S_opt.smul_mem _ (Submodule.starProjection_apply_mem S_opt _)
  have hY_rank : Y.rank ≤ n := by
    rw [← finrank_range_toEuclideanLin_eq_rank, ← hdim]
    exact Submodule.finrank_mono hY_range
  have hEY := PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le X hY_rank
  have hXE : X - Y = E := sub_eq_of_eq_add' hXYE
  rw [hXE] at hEY
  have hsq : ‖X - X.truncatedSVD n‖ ^ 2 ≤ ‖E‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hEY 2
  have hE_eq : E = pointMatrix P - pointMatrix (fun j ↦ S_opt.starProjection (P j)) := by
    ext i j; simp [E, pointMatrix_apply]
  rw [hE_eq, frobenius_norm_pointMatrix_sub_sq] at hsq
  exact hsq

private theorem sum_rpow_eq_finset_sum {N M : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hPinj : Function.Injective P) (hPnz : ∀ j : Fin M, P j ≠ 0)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) {r : ℝ} (hr : 0 < r) :
    ∑ x ∈ Pset, ‖x - W.starProjection x‖ ^ r =
      ∑ j : Fin M, ‖P j - W.starProjection (P j)‖ ^ r := by
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin N)) ∉ Finset.univ.image P := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j hj ↦ hPnz j hj
  rw [hPset, Finset.sum_insert h0_not_mem, Finset.sum_image (fun a _ b _ hab ↦ hPinj hab)]
  simp [Real.zero_rpow hr.ne']

/-! ### 2. Order-Statistics Residual Bounds (Lemma 2) -/

theorem sum_sq_residual_svdSubspace_le_lp {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hPinj : Function.Injective P) (hPnz : ∀ j : Fin M, P j ≠ 0)
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) {p : ℝ} (hp : 2 < p) :
    ∑ j : Fin M, ‖P j - (svdSubspace P n hnN).starProjection (P j)‖ ^ 2 ≤
      (M : ℝ) ^ (1 - 2 / p) * (finsetDLpWidth n Pset ⊤ p) ^ 2 := by
  obtain ⟨h0, hneg⟩ := (isSymmetricPointSet_iff _).mp hsym
  obtain ⟨S_opt, hdim_opt, hopt⟩ :=
    exists_optimal_submodule_finsetDLp_of_symmetric hp.le h0 hneg hnN
  have h1 := (sum_sq_residual_svdSubspace_le P n hnN).trans
    (frobenius_norm_sub_truncatedSVD_le_of_submodule P S_opt hdim_opt)
  have hp0 : 0 < p := by linarith
  have hpq : (p / 2).HolderConjugate (p / (p - 2)) := by
    have hconj := Real.HolderConjugate.conjExponent (by linarith : 1 < p / 2)
    have hq_eq : (p / 2) / (p / 2 - 1) = p / (p - 2) := by field_simp
    dsimp [Real.conjExponent] at hconj
    rwa [hq_eq] at hconj
  have hhi := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun j : Fin M ↦ ‖P j - S_opt.starProjection (P j)‖ ^ 2) (fun _ : Fin M ↦ (1 : ℝ)) hpq
  simp only [mul_one, abs_sq, abs_one, Real.one_rpow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hhi
  have hexp1 : 1 / (p / 2) = 2 / p := by field_simp
  have hexp2 : 1 / (p / (p - 2)) = 1 - 2 / p := by field_simp
  have hterm : ∀ j : Fin M,
      (‖P j - S_opt.starProjection (P j)‖ ^ 2) ^ (p / 2) =
        ‖P j - S_opt.starProjection (P j)‖ ^ p := by
    intro j
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  simp only [hterm, hexp1, hexp2] at hhi
  rw [← sum_rpow_eq_finset_sum hPset hPinj hPnz S_opt hp0] at hhi
  have hw_eq : (∑ x ∈ Pset, ‖x - S_opt.starProjection x‖ ^ p) ^ (2 / p) =
      (finsetDLpWidth n Pset ⊤ p) ^ 2 := by
    rw [← hopt, finsetDLp_def]
    simp only [affineProj_toAffineSubspace]
    rw [← Real.rpow_natCast, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
    ring
  rw [hw_eq, mul_comm] at hhi
  exact h1.trans hhi

theorem sum_sq_residual_svdSubspace_le_infty {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) :
    ∑ j : Fin M, ‖P j - (svdSubspace P n hnN).starProjection (P j)‖ ^ 2 ≤
      (M : ℝ) * (dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤) ^ 2 := by
  obtain ⟨h0, hneg⟩ := (isSymmetricPointSet_iff _).mp hsym
  obtain ⟨S_opt, hdim_opt, hopt⟩ := exists_optimal_submodule_dInfty_of_symmetric h0 hneg hnN
  have h1 := (sum_sq_residual_svdSubspace_le P n hnN).trans
    (frobenius_norm_sub_truncatedSVD_le_of_submodule P S_opt hdim_opt)
  have hsup_bound : ∑ j : Fin M, ‖P j - S_opt.starProjection (P j)‖ ^ 2 ≤
      (M : ℝ) * (dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤) ^ 2 := by
    have hbdd : BddAbove
        ((fun x ↦ ‖x - affineProj S_opt.toAffineSubspace x‖) ''
          (Pset : Set (EuclideanSpace ℝ (Fin N)))) :=
      (Pset.finite_toSet.image _).bddAbove
    calc ∑ j : Fin M, ‖P j - S_opt.starProjection (P j)‖ ^ 2
        ≤ ∑ _ : Fin M, (dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmem : P j ∈ (Pset : Set (EuclideanSpace ℝ (Fin N))) := by
            rw [hPset]
            exact Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
          have hle : ‖P j - S_opt.starProjection (P j)‖ ≤
              dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
            rw [← hopt, dInfty_def]
            refine le_csSup hbdd ⟨P j, hmem, ?_⟩
            dsimp only
            rw [affineProj_toAffineSubspace]
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (M : ℝ) * (dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤) ^ 2 := by
          simp
  exact h1.trans hsup_bound

private theorem orderstat_from_sum_sq {M : ℕ} (f : Fin M → ℝ) (hf : ∀ j, 0 ≤ f j)
    {B : ℝ} (hsum : ∑ j : Fin M, (f j) ^ 2 ≤ B) (m : Fin M) :
    (f (Tuple.sort f m)) ^ 2 ≤ B / ((M - m.1 : ℕ) : ℝ) := by
  let l := Tuple.sort f
  have hsum_perm : ∑ j : Fin M, (f (l j)) ^ 2 = ∑ j : Fin M, (f j) ^ 2 :=
    Equiv.sum_comp l (fun j ↦ (f j) ^ 2)
  let tail := Finset.univ.filter (fun j : Fin M ↦ m ≤ j)
  have htail_card : tail.card = M - m.1 := by
    have hbij : tail = (Finset.Ico m.1 M).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩, fun a b h ↦ by
          ext; exact Fin.mk.inj h⟩ := by
      ext j
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hmj; exact ⟨j.1, ⟨hmj, j.2⟩, rfl⟩
      · rintro ⟨k, ⟨hmk, hkM⟩, rfl⟩; exact hmk
    rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]
  have hmono : Monotone (fun j : Fin M ↦ f (l j)) := Tuple.monotone_sort f
  have htail_le : ((M - m.1 : ℕ) : ℝ) * (f (l m)) ^ 2 ≤ ∑ j : Fin M, (f (l j)) ^ 2 := by
    calc ((M - m.1 : ℕ) : ℝ) * (f (l m)) ^ 2
        = ∑ _ ∈ tail, (f (l m)) ^ 2 := by
          rw [Finset.sum_const, htail_card, nsmul_eq_mul]
      _ ≤ ∑ j ∈ tail, (f (l j)) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hmj : m ≤ j := (Finset.mem_filter.mp hj).2
          exact pow_le_pow_left₀ (hf _) (hmono hmj) 2
      _ ≤ ∑ j : Fin M, (f (l j)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ sq_nonneg _)
  have hpos : (0 : ℝ) < ((M - m.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt m.2
  rw [le_div_iff₀ hpos, mul_comm]
  exact htail_le.trans (hsum_perm.symm ▸ hsum)

/-- **Lemma 2 (Eq. (17), finite `2 < p < ∞`)**: For a symmetric finite point set
`Pset = {0, p_1, …, p_M} ⊂ ℝ^N` and `n ≤ N`, `S = svdSubspace P n hnN` and
`l = residualOrder P n hnN` satisfy
`‖p_{l(m)} - Π_S p_{l(m)}‖_2^2 ≤ (M^{1 - 2/p} / (M - m)) · (d_n^{(p)}(Pset, ℝ^N))^2`
for every `m : Fin M`. -/
theorem lemma_orderstat_lp {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hPinj : Function.Injective P) (hPnz : ∀ j : Fin M, P j ≠ 0)
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) {p : ℝ} (hp : 2 < p) :
    ∃ (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (l : Equiv.Perm (Fin M)),
      Module.finrank ℝ S = n ∧
      Monotone (fun m : Fin M ↦ ‖P (l m) - S.starProjection (P (l m))‖) ∧
      ∀ m : Fin M,
        ‖P (l m) - S.starProjection (P (l m))‖ ^ 2 ≤
          ((M : ℝ) ^ (1 - 2 / p) / ((M - m.1 : ℕ) : ℝ)) *
            (finsetDLpWidth n Pset ⊤ p) ^ 2 := by
  refine ⟨svdSubspace P n hnN, residualOrder P n hnN, finrank_svdSubspace P n hnN,
    monotone_residualOrder P n hnN, fun m ↦ ?_⟩
  have h := orderstat_from_sum_sq
    (fun j ↦ ‖P j - (svdSubspace P n hnN).starProjection (P j)‖) (fun _ ↦ norm_nonneg _)
    (sum_sq_residual_svdSubspace_le_lp hPset hPinj hPnz hsym hnN hp) m
  rwa [div_mul_eq_mul_div]

/-- **Lemma 2 (Eq. (17), `p = ∞`)**: For a symmetric finite point set
`Pset = {0, p_1, …, p_M} ⊂ ℝ^N` and `n ≤ N`, `S = svdSubspace P n hnN` and
`l = residualOrder P n hnN` satisfy
`‖p_{l(m)} - Π_S p_{l(m)}‖_2^2 ≤ (M / (M - m)) · (d_n^{(∞)}(Pset, ℝ^N))^2`
for every `m : Fin M`. -/
theorem lemma_orderstat_infty {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) :
    ∃ (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (l : Equiv.Perm (Fin M)),
      Module.finrank ℝ S = n ∧
      Monotone (fun m : Fin M ↦ ‖P (l m) - S.starProjection (P (l m))‖) ∧
      ∀ m : Fin M,
        ‖P (l m) - S.starProjection (P (l m))‖ ^ 2 ≤
          ((M : ℝ) / ((M - m.1 : ℕ) : ℝ)) *
            (dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤) ^ 2 := by
  refine ⟨svdSubspace P n hnN, residualOrder P n hnN, finrank_svdSubspace P n hnN,
    monotone_residualOrder P n hnN, fun m ↦ ?_⟩
  have h := orderstat_from_sum_sq
    (fun j ↦ ‖P j - (svdSubspace P n hnN).starProjection (P j)‖) (fun _ ↦ norm_nonneg _)
    (sum_sq_residual_svdSubspace_le_infty hPset hsym hnN) m
  rwa [div_mul_eq_mul_div]

/-! ### 3. Properties of `greedySubset` and Lemma 3 -/

theorem greedySubset_subset {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) (ξ : ℝ) :
    greedySubset P n hnN ξ ⊆ Pset := by
  obtain ⟨h0, hneg⟩ := (isSymmetricPointSet_iff _).mp hsym
  have hbase_sub : ∀ x ∈ insert (0 : EuclideanSpace ℝ (Fin N))
      ((Finset.univ.filter (fun j : Fin M ↦
        j.1 < min M ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊)).image (fun j ↦ P (residualOrder P n hnN j))),
      x ∈ Pset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | ⟨j, _, rfl⟩
    · exact h0
    · rw [hPset]; simp
  intro x hx
  simp only [greedySubset, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact hbase_sub x hx
  · exact hneg y (hbase_sub y hy)

theorem greedySubset_isSymmetric {N M n : ℕ}
    (P : Fin M → EuclideanSpace ℝ (Fin N)) (hnN : n ≤ N) (ξ : ℝ) :
    IsSymmetricPointSet (greedySubset P n hnN ξ) := by
  rw [isSymmetricPointSet_iff]
  refine ⟨?_, ?_⟩
  · simp [greedySubset]
  · intro x hx
    simp only [greedySubset, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · right; exact ⟨x, hx, rfl⟩
    · left; simpa using hy

private lemma zero_notMem_image_perm {N M : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    (hPnz : ∀ j : Fin M, P j ≠ 0) (l : Equiv.Perm (Fin M)) (filt : Finset (Fin M)) :
    (0 : EuclideanSpace ℝ (Fin N)) ∉ filt.image (fun j ↦ P (l j)) := by
  simp only [Finset.mem_image, not_exists, not_and]
  exact fun j _ hj ↦ hPnz (l j) hj

theorem card_greedySubset_ge {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    (hPinj : Function.Injective P) (hPnz : ∀ j : Fin M, P j ≠ 0)
    (hnN : n ≤ N) {ξ : ℝ} (hξ : 1 < ξ) :
    ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ + 1 ≤ (greedySubset P n hnN ξ).card := by
  let l := residualOrder P n hnN
  let k₀ := min M ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊
  let filt := Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀)
  let base := insert 0 (filt.image (fun j ↦ P (l j)))
  have hceil_le : ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ ≤ M := by
    rw [Nat.ceil_le]
    have h1 : 1 - 1 / ξ ≤ 1 := by
      have : 0 < 1 / ξ := one_div_pos.mpr (by linarith)
      linarith
    exact mul_le_of_le_one_left (Nat.cast_nonneg M) h1
  have hk₀_eq : k₀ = ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ := Nat.min_eq_right hceil_le
  have hfilt_card : filt.card = k₀ := by
    have hbij : filt = (Finset.range k₀).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le (Nat.min_le_left _ _)⟩,
          fun a b h ↦ by ext; exact Fin.mk.inj h⟩ := by
      ext j
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j.1, hj, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact hk
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  have h0_not := zero_notMem_image_perm hPnz l filt
  have hinj_pl : Set.InjOn (fun j : Fin M ↦ P (l j)) filt :=
    fun a _ b _ hab ↦ l.injective (hPinj hab)
  have hbase_card : base.card = k₀ + 1 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injOn hinj_pl, hfilt_card]
  have hsub : base ⊆ greedySubset P n hnN ξ := Finset.subset_union_left
  calc
    ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ + 1 = k₀ + 1 := by rw [hk₀_eq]
    _ = base.card := hbase_card.symm
    _ ≤ (greedySubset P n hnN ξ).card := Finset.card_le_card hsub

/-- **Lemma 3 (Eqs. (28)–(31))**: For `ξ ∈ (1, ∞)`, a symmetric finite point set
`Pset = {0, p_1, …, p_M} ⊂ ℝ^N`, and `n ≤ N`, `S = svdSubspace P n hnN` and
`P' = greedySubset P n hnN ξ` satisfy `IsSymmetricPointSet P'`, `P' ⊆ Pset`,
`|P'| ≥ ⌈(1 - 1/ξ) M⌉ + 1`, and `d^{(∞)}(P', S) ≤ √ξ · d^{(∞)}_n(Pset, ℝ^N)`, with strict
inequality `<` whenever `0 < d^{(∞)}_n(Pset, ℝ^N)` and `1 ≤ M`. -/
theorem lemma_froblem {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hPinj : Function.Injective P) (hPnz : ∀ j : Fin M, P j ≠ 0)
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) {ξ : ℝ} (hξ : 1 < ξ) :
    let S := svdSubspace P n hnN
    let P' := greedySubset P n hnN ξ
    Module.finrank ℝ S = n ∧
    IsSymmetricPointSet P' ∧
    P' ⊆ Pset ∧
    ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ + 1 ≤ P'.card ∧
    dInfty (P' : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace ≤
      Real.sqrt ξ * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ ∧
    (0 < dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ → 1 ≤ M →
      dInfty (P' : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace <
        Real.sqrt ξ * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤) := by
  intro S P'
  let l := residualOrder P n hnN
  let k₀ := min M ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊
  let d := dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    rw [dInftyWidth_def]
    exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact dInfty_nonneg _ A.toAffineSubspace)
  have hξ_pos : 0 < ξ := by linarith
  have hord : ∀ j : Fin M,
      ‖P (l j) - S.starProjection (P (l j))‖ ^ 2 ≤
        ((M : ℝ) / ((M - j.1 : ℕ) : ℝ)) * d ^ 2 := by
    intro j
    have h := orderstat_from_sum_sq
      (fun i ↦ ‖P i - S.starProjection (P i)‖) (fun _ ↦ norm_nonneg _)
      (sum_sq_residual_svdSubspace_le_infty hPset hsym hnN) j
    dsimp only [S, l, d] at h ⊢
    rwa [div_mul_eq_mul_div]
  have hpt_le : ∀ j : Fin M, j.1 < k₀ →
      ‖P (l j) - S.starProjection (P (l j))‖ ≤ Real.sqrt ξ * d := by
    intro j hj
    have hjk : j.1 < ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ := lt_of_lt_of_le hj (Nat.min_le_right _ _)
    have hlt_ceil : (j.1 : ℝ) < (1 - 1 / ξ) * (M : ℝ) := (Nat.lt_ceil).mp hjk
    have hMj_pos : (0 : ℝ) < ((M - j.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt j.2
    have hMj_gt : (M : ℝ) / ξ < ((M - j.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub j.2.le]
      have h1 : (1 - 1 / ξ) * (M : ℝ) = (M : ℝ) - (M : ℝ) / ξ := by ring
      linarith
    have hratio_le : (M : ℝ) / ((M - j.1 : ℕ) : ℝ) ≤ ξ := by
      rw [div_le_iff₀ hMj_pos]
      have h2 : (M : ℝ) ≤ ξ * ((M - j.1 : ℕ) : ℝ) := by
        have h3 := mul_lt_mul_of_pos_left hMj_gt hξ_pos
        rw [mul_div_cancel₀ _ hξ_pos.ne'] at h3
        exact h3.le
      linarith
    have hsq : ‖P (l j) - S.starProjection (P (l j))‖ ^ 2 ≤ (Real.sqrt ξ * d) ^ 2 := by
      calc
        ‖P (l j) - S.starProjection (P (l j))‖ ^ 2
          ≤ ((M : ℝ) / ((M - j.1 : ℕ) : ℝ)) * d ^ 2 := hord j
        _ ≤ ξ * d ^ 2 := mul_le_mul_of_nonneg_right hratio_le (sq_nonneg d)
        _ = (Real.sqrt ξ * d) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hξ_pos.le]
    nlinarith [norm_nonneg (P (l j) - S.starProjection (P (l j))),
      mul_nonneg (Real.sqrt_nonneg ξ) hd_nonneg]
  have hall_le : ∀ x ∈ P', ‖x - S.starProjection x‖ ≤ Real.sqrt ξ * d := by
    intro x hx
    simp only [P', greedySubset, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with (rfl | ⟨j, hj, rfl⟩) | ⟨y, rfl | ⟨j, hj, rfl⟩, rfl⟩
    · simp only [map_zero, sub_self, norm_zero]; positivity
    · exact hpt_le j hj
    · simp only [neg_zero, map_zero, sub_self, norm_zero]; positivity
    · have hneg_eq : (-P (l j)) - S.starProjection (-P (l j)) =
          -(P (l j) - S.starProjection (P (l j))) := by
        rw [map_neg]; module
      rw [hneg_eq, norm_neg]
      exact hpt_le j hj
  refine ⟨finrank_svdSubspace P n hnN, greedySubset_isSymmetric P hnN ξ,
    greedySubset_subset hPset hsym hnN ξ, card_greedySubset_ge hPinj hPnz hnN hξ, ?_, ?_⟩
  · refine dInfty_le_of_forall (by positivity) fun x hx ↦ ?_
    rw [affineProj_toAffineSubspace]
    exact hall_le x hx
  · intro hd_pos _hM1
    rw [dInfty_def]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin N)) ∈ P' := by
      simp [P', greedySubset]
    have hbdd : BddAbove
        ((fun x ↦ ‖x - affineProj S.toAffineSubspace x‖) ''
          (P' : Set (EuclideanSpace ℝ (Fin N)))) :=
      (P'.finite_toSet.image _).bddAbove
    have hne : ((fun x ↦ ‖x - affineProj S.toAffineSubspace x‖) ''
        (P' : Set (EuclideanSpace ℝ (Fin N)))).Nonempty :=
      ⟨_, ⟨0, h0_mem, rfl⟩⟩
    have hstrict_j : ∀ j : Fin M, j.1 < k₀ →
        ‖P (l j) - S.starProjection (P (l j))‖ < Real.sqrt ξ * d := by
      intro j hj
      have hjk : j.1 < ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      have hlt_ceil : (j.1 : ℝ) < (1 - 1 / ξ) * (M : ℝ) := (Nat.lt_ceil).mp hjk
      have hMj_pos : (0 : ℝ) < ((M - j.1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt j.2
      have hMj_gt : (M : ℝ) / ξ < ((M - j.1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub j.2.le]
        have h1 : (1 - 1 / ξ) * (M : ℝ) = (M : ℝ) - (M : ℝ) / ξ := by ring
        linarith
      have hratio_lt : (M : ℝ) / ((M - j.1 : ℕ) : ℝ) < ξ := by
        rw [div_lt_iff₀ hMj_pos]
        have h2 := mul_lt_mul_of_pos_left hMj_gt hξ_pos
        rw [mul_div_cancel₀ _ hξ_pos.ne'] at h2
        linarith
      have hsq : ‖P (l j) - S.starProjection (P (l j))‖ ^ 2 < (Real.sqrt ξ * d) ^ 2 := by
        calc
          ‖P (l j) - S.starProjection (P (l j))‖ ^ 2
            ≤ ((M : ℝ) / ((M - j.1 : ℕ) : ℝ)) * d ^ 2 := hord j
          _ < ξ * d ^ 2 := mul_lt_mul_of_pos_right hratio_lt (sq_pos_of_pos hd_pos)
          _ = (Real.sqrt ξ * d) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hξ_pos.le]
      nlinarith [norm_nonneg (P (l j) - S.starProjection (P (l j))),
        mul_pos (Real.sqrt_pos.mpr hξ_pos) hd_pos]
    have hall_lt : ∀ x ∈ P', ‖x - affineProj S.toAffineSubspace x‖ < Real.sqrt ξ * d := by
      intro x hx
      rw [affineProj_toAffineSubspace]
      simp only [P', greedySubset, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with (rfl | ⟨j, hj, rfl⟩) | ⟨y, rfl | ⟨j, hj, rfl⟩, rfl⟩
      · simp only [map_zero, sub_self, norm_zero]
        exact mul_pos (Real.sqrt_pos.mpr hξ_pos) hd_pos
      · exact hstrict_j j hj
      · simp only [neg_zero, map_zero, sub_self, norm_zero]
        exact mul_pos (Real.sqrt_pos.mpr hξ_pos) hd_pos
      · have hneg_eq : (-P (l j)) - S.starProjection (-P (l j)) =
            -(P (l j) - S.starProjection (P (l j))) := by
          rw [map_neg]; module
        rw [hneg_eq, norm_neg]
        exact hstrict_j j hj
    let img := P'.image (fun x ↦ ‖x - affineProj S.toAffineSubspace x‖)
    have himg_ne : img.Nonempty := ⟨_, Finset.mem_image_of_mem _ h0_mem⟩
    have himg_nonneg : 0 ≤ img.max' himg_ne :=
      (norm_nonneg _).trans (Finset.le_max' img _ (Finset.mem_image_of_mem _ h0_mem))
    have hsup_le : sSup ((fun x ↦ ‖x - affineProj S.toAffineSubspace x‖) ''
        (P' : Set (EuclideanSpace ℝ (Fin N)))) ≤ img.max' himg_ne :=
      Real.sSup_le
        (by rintro _ ⟨x, hx, rfl⟩; exact Finset.le_max' img _ (Finset.mem_image_of_mem _ hx))
        himg_nonneg
    have hmax_lt : img.max' himg_ne < Real.sqrt ξ * d := by
      rw [Finset.max'_lt_iff]
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      exact hall_lt x hx
    exact hsup_le.trans_lt hmax_lt

/-! ### 4. Approximate Low-Rank Subspace Selection (Remark 1) -/

/-- **Remark 1 (Eq. (32))**: If `X̃_n ∈ ℝ^{N × M}` satisfies
`‖X - X̃_n‖_F ≤ C · ‖X - X_n‖_F` (with `C ≥ 0`) and `S̃` is its column span, then selecting the
first `⌈(1 - 1/ξ) M⌉` points sorted by residual distance to `S̃` and closing under negation
produces a symmetric subset `P' ⊆ Pset` with `|P'| ≥ ⌈(1 - 1/ξ) M⌉ + 1` and
`d^{(∞)}(P', S̃) ≤ C √ξ · d^{(∞)}_n(Pset, ℝ^N)`. -/
theorem remark_randSVD {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hPinj : Function.Injective P) (hPnz : ∀ j : Fin M, P j ≠ 0)
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) {ξ C : ℝ} (hξ : 1 < ξ) (hC : 0 ≤ C)
    (Xtilde : Matrix (Fin N) (Fin M) ℝ)
    (happrox : ‖pointMatrix P - Xtilde‖ ≤ C * ‖pointMatrix P - (pointMatrix P).truncatedSVD n‖) :
    let Stilde := LinearMap.range Xtilde.toEuclideanLin
    ∃ P' : Finset (EuclideanSpace ℝ (Fin N)),
      IsSymmetricPointSet P' ∧
      P' ⊆ Pset ∧
      ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ + 1 ≤ P'.card ∧
      dInfty (P' : Set (EuclideanSpace ℝ (Fin N))) Stilde.toAffineSubspace ≤
        C * Real.sqrt ξ * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  intro Stilde
  let PsetS : Set (EuclideanSpace ℝ (Fin N)) := (Pset : Set (EuclideanSpace ℝ (Fin N)))
  let l := Tuple.sort (fun j : Fin M ↦ ‖P j - Stilde.starProjection (P j)‖)
  let k₀ := min M ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊
  let base := insert 0
    ((Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀)).image (fun j ↦ P (l j)))
  let P' := base ∪ base.image Neg.neg
  obtain ⟨h0, hneg⟩ := (isSymmetricPointSet_iff _).mp hsym
  have hsum_sq : ∑ j : Fin M, ‖P j - Stilde.starProjection (P j)‖ ^ 2 ≤
      (M : ℝ) * (C * dInftyWidth n PsetS ⊤) ^ 2 := by
    have h1 := sum_sq_residual_submodule_le_frobenius P Xtilde (le_refl Stilde)
    have h2 : ‖pointMatrix P - Xtilde‖ ^ 2 ≤
        C ^ 2 * ‖pointMatrix P - (pointMatrix P).truncatedSVD n‖ ^ 2 := by
      calc
        ‖pointMatrix P - Xtilde‖ ^ 2
          ≤ (C * ‖pointMatrix P - (pointMatrix P).truncatedSVD n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) happrox 2
        _ = C ^ 2 * ‖pointMatrix P - (pointMatrix P).truncatedSVD n‖ ^ 2 := mul_pow _ _ 2
    obtain ⟨S_opt, hdim_opt, hopt⟩ := exists_optimal_submodule_dInfty_of_symmetric h0 hneg hnN
    have h3 := frobenius_norm_sub_truncatedSVD_le_of_submodule P S_opt hdim_opt
    have h4 : ∑ j : Fin M, ‖P j - S_opt.starProjection (P j)‖ ^ 2 ≤
        (M : ℝ) * (dInftyWidth n PsetS ⊤) ^ 2 := by
      have hbdd : BddAbove
          ((fun x ↦ ‖x - affineProj S_opt.toAffineSubspace x‖) '' PsetS) :=
        (Pset.finite_toSet.image _).bddAbove
      calc
        ∑ j : Fin M, ‖P j - S_opt.starProjection (P j)‖ ^ 2
          ≤ ∑ _ : Fin M, (dInftyWidth n PsetS ⊤) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hmem : P j ∈ PsetS := by
              dsimp [PsetS]
              rw [hPset]
              exact Finset.mem_coe.mpr
                (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
            have hle : ‖P j - S_opt.starProjection (P j)‖ ≤ dInftyWidth n PsetS ⊤ := by
              dsimp [PsetS]
              rw [← hopt, dInfty_def]
              refine le_csSup hbdd ⟨P j, hmem, ?_⟩
              dsimp only
              rw [affineProj_toAffineSubspace]
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (M : ℝ) * (dInftyWidth n PsetS ⊤) ^ 2 := by simp
    calc
      ∑ j : Fin M, ‖P j - Stilde.starProjection (P j)‖ ^ 2
        ≤ ‖pointMatrix P - Xtilde‖ ^ 2 := h1
      _ ≤ C ^ 2 * ‖pointMatrix P - (pointMatrix P).truncatedSVD n‖ ^ 2 := h2
      _ ≤ C ^ 2 * ((M : ℝ) * (dInftyWidth n PsetS ⊤) ^ 2) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg C)
      _ = (M : ℝ) * (C * dInftyWidth n PsetS ⊤) ^ 2 := by ring
  refine ⟨P', ?_, ?_, ?_, ?_⟩
  · rw [isSymmetricPointSet_iff]
    refine ⟨by simp [P', base], fun x hx ↦ ?_⟩
    simp only [P', Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · right; exact ⟨x, hx, rfl⟩
    · left; simpa using hy
  · intro x hx
    have hbase_sub : ∀ y ∈ base, y ∈ Pset := by
      intro y hy
      simp only [base, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy
      rcases hy with rfl | ⟨j, _, rfl⟩
      · exact h0
      · rw [hPset]; simp
    simp only [P', Finset.mem_union, Finset.mem_image] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact hbase_sub x hx
    · exact hneg y (hbase_sub y hy)
  · have hceil_le : ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ ≤ M := by
      rw [Nat.ceil_le]
      have h1 : 1 - 1 / ξ ≤ 1 := by
        have : 0 < 1 / ξ := one_div_pos.mpr (by linarith)
        linarith
      exact mul_le_of_le_one_left (Nat.cast_nonneg M) h1
    have hk₀_eq : k₀ = ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ := Nat.min_eq_right hceil_le
    let filt := Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀)
    have hfilt_card : filt.card = k₀ := by
      have hbij : filt = (Finset.range k₀).attach.map
          ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le (Nat.min_le_left _ _)⟩,
            fun a b h ↦ by ext; exact Fin.mk.inj h⟩ := by
        ext j
        simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj; exact ⟨j.1, hj, rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    have h0_not := zero_notMem_image_perm hPnz l filt
    have hinj_pl : Set.InjOn (fun j : Fin M ↦ P (l j)) filt :=
      fun a _ b _ hab ↦ l.injective (hPinj hab)
    have hbase_card : base.card = k₀ + 1 := by
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injOn hinj_pl, hfilt_card]
    calc
      ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ + 1 = k₀ + 1 := by rw [hk₀_eq]
      _ = base.card := hbase_card.symm
      _ ≤ P'.card := Finset.card_le_card Finset.subset_union_left
  · let d := dInftyWidth n PsetS ⊤
    have hd_nonneg : 0 ≤ d := by
      dsimp [d, PsetS]
      rw [dInftyWidth_def]
      exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact dInfty_nonneg _ A.toAffineSubspace)
    have hξ_pos : 0 < ξ := by linarith
    refine dInfty_le_of_forall (by positivity) fun x hx ↦ ?_
    rw [affineProj_toAffineSubspace]
    have hpt_le : ∀ j : Fin M, j.1 < k₀ →
        ‖P (l j) - Stilde.starProjection (P (l j))‖ ≤ C * Real.sqrt ξ * d := by
      intro j hj
      have hjk : j.1 < ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      have hlt_ceil : (j.1 : ℝ) < (1 - 1 / ξ) * (M : ℝ) := (Nat.lt_ceil).mp hjk
      have hMj_pos : (0 : ℝ) < ((M - j.1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt j.2
      have hMj_gt : (M : ℝ) / ξ < ((M - j.1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub j.2.le]
        have h1 : (1 - 1 / ξ) * (M : ℝ) = (M : ℝ) - (M : ℝ) / ξ := by ring
        linarith
      have hratio_le : (M : ℝ) / ((M - j.1 : ℕ) : ℝ) ≤ ξ := by
        rw [div_le_iff₀ hMj_pos]
        have h2 := mul_lt_mul_of_pos_left hMj_gt hξ_pos
        rw [mul_div_cancel₀ _ hξ_pos.ne'] at h2
        linarith
      have hord := orderstat_from_sum_sq
        (fun i ↦ ‖P i - Stilde.starProjection (P i)‖) (fun _ ↦ norm_nonneg _) hsum_sq j
      have hsq : ‖P (l j) - Stilde.starProjection (P (l j))‖ ^ 2 ≤ (C * Real.sqrt ξ * d) ^ 2 := by
        calc
          ‖P (l j) - Stilde.starProjection (P (l j))‖ ^ 2
            ≤ ((M : ℝ) * (C * d) ^ 2) / ((M - j.1 : ℕ) : ℝ) := hord
          _ = ((M : ℝ) / ((M - j.1 : ℕ) : ℝ)) * (C * d) ^ 2 := by ring
          _ ≤ ξ * (C * d) ^ 2 := mul_le_mul_of_nonneg_right hratio_le (sq_nonneg _)
          _ = C ^ 2 * (Real.sqrt ξ ^ 2) * d ^ 2 := by rw [Real.sq_sqrt hξ_pos.le]; ring
          _ = (C * Real.sqrt ξ * d) ^ 2 := by ring
      nlinarith [norm_nonneg (P (l j) - Stilde.starProjection (P (l j))),
        mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg ξ)) hd_nonneg]
    rw [Finset.mem_coe] at hx
    simp only [P', base, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with (rfl | ⟨j, hj, rfl⟩) | ⟨y, rfl | ⟨j, hj, rfl⟩, rfl⟩
    · simp only [map_zero, sub_self, norm_zero]; positivity
    · exact hpt_le j hj
    · simp only [neg_zero, map_zero, sub_self, norm_zero]; positivity
    · have hneg_eq : (-P (l j)) - Stilde.starProjection (-P (l j)) =
          -(P (l j) - Stilde.starProjection (P (l j))) := by
        rw [map_neg]; module
      rw [hneg_eq, norm_neg]
      exact hpt_le j hj

/-! ### 5. Greedy Subset Approximation for `2 < p < ∞` (Lemma 4) and Remark 2 -/

private theorem rpow_step_le_slope {p : ℝ} (hp : 2 < p) {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ)) ^ (-(p / 2)) ≤
      (((k - 1 : ℕ) : ℝ) ^ (1 - p / 2) - (k : ℝ) ^ (1 - p / 2)) / (p / 2 - 1) := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
  let f : ℝ → ℝ := fun t ↦ t ^ (1 - p / 2)
  have hderiv : ∀ t ∈ Set.Icc (((k - 1 : ℕ) : ℝ)) (k : ℝ),
      HasDerivAt f ((1 - p / 2) * t ^ (1 - p / 2 - 1)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hk1_pos ht.1
    exact Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f _ hlt
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hc_pos : 0 < c := lt_trans hk1_pos hc_mem.1
  have hexp_eq : 1 - p / 2 - 1 = -(p / 2) := by ring
  rw [hexp_eq] at hc_eq
  have hmono : (k : ℝ) ^ (-(p / 2)) ≤ c ^ (-(p / 2)) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by linarith)
  have hdiff : ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  rw [hdiff, div_one] at hc_eq
  have hrearr : c ^ (-(p / 2)) =
      (((k - 1 : ℕ) : ℝ) ^ (1 - p / 2) - (k : ℝ) ^ (1 - p / 2)) / (p / 2 - 1) := by
    have hp2 : 0 < p / 2 - 1 := by linarith
    rw [eq_div_iff hp2.ne']
    dsimp [f] at hc_eq
    linarith
  rwa [hrearr] at hmono

private theorem integral_const_le_sqrt_xi {p ξ : ℝ} (hp : 2 < p) (hξ : 1 < ξ) :
    (2 * (((2 * ξ) ^ (p / 2 - 1) - 1) / (p / 2 - 1))) ^ (1 / p) ≤ 4 * Real.sqrt ξ := by
  let α : ℝ := p / 2 - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hp_pos : 0 < p := by linarith
  let u : ℝ := 2 * ξ
  have hu_gt2 : 2 < u := by dsimp [u]; linarith
  have hu_gt1 : 1 < u := by linarith
  have hinner_nonneg : 0 ≤ 2 * ((u ^ α - 1) / α) := by
    have h1 : 1 ≤ u ^ α := Real.one_le_rpow hu_gt1.le hα_pos.le
    exact mul_nonneg (by norm_num) (div_nonneg (by linarith) hα_pos.le)
  by_cases hα_le : α ≤ 1
  · let f : ℝ → ℝ := fun t ↦ t ^ α
    have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) u, HasDerivAt f (α * t ^ (α - 1)) t := by
      intro t ht
      exact Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f _ hu_gt1
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩)
    have hc_pos : 0 < c := lt_trans zero_lt_one hc_mem.1
    have hc_pow : c ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hc_mem.1.le (by linarith)
    have hslope_le : (u ^ α - 1) / α ≤ u - 1 := by
      rw [div_le_iff₀ hα_pos]
      have h1 : u ^ α - 1 = α * c ^ (α - 1) * (u - 1) := by
        dsimp [f] at hc_eq
        rw [Real.one_rpow, eq_div_iff (by linarith)] at hc_eq
        exact hc_eq.symm
      rw [h1]
      nlinarith [mul_nonneg hα_pos.le (by linarith : 0 ≤ u - 1)]
    have hbase_le : 2 * ((u ^ α - 1) / α) ≤ 4 * ξ := by
      dsimp [u] at hslope_le
      linarith
    have hpow_le : (4 * ξ) ^ (1 / p) ≤ (4 * ξ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        rw [div_le_div_iff₀ hp_pos zero_lt_two]; linarith)
    have hsqrt_eq : (4 * ξ) ^ (1 / 2 : ℝ) = 2 * Real.sqrt ξ := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by linarith)]
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    calc
      (2 * ((u ^ α - 1) / α)) ^ (1 / p)
        ≤ (4 * ξ) ^ (1 / p) := Real.rpow_le_rpow hinner_nonneg hbase_le (by positivity)
      _ ≤ 2 * Real.sqrt ξ := by rwa [hsqrt_eq] at hpow_le
      _ ≤ 4 * Real.sqrt ξ := by nlinarith [Real.sqrt_nonneg ξ]
  · push Not at hα_le
    have hfrac_le : (u ^ α - 1) / α ≤ u ^ α := by
      rw [div_le_iff₀ hα_pos]
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ u) α]
    have hbase_le : 2 * ((u ^ α - 1) / α) ≤ u ^ (p / 2) := by
      have hp2_eq : p / 2 = α + 1 := by dsimp [α]; ring
      rw [hp2_eq, Real.rpow_add (by linarith), Real.rpow_one]
      have hmul : 2 * u ^ α ≤ u ^ α * u := by
        nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ u) α]
      linarith
    have hpow_eq : (u ^ (p / 2)) ^ (1 / p) = Real.sqrt (2 * ξ) := by
      rw [← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
      congr 1
      field_simp
    calc
      (2 * ((u ^ α - 1) / α)) ^ (1 / p)
        ≤ (u ^ (p / 2)) ^ (1 / p) := Real.rpow_le_rpow hinner_nonneg hbase_le (by positivity)
      _ = Real.sqrt 2 * Real.sqrt ξ := by
          rw [hpow_eq, Real.sqrt_mul (by norm_num)]
      _ ≤ 4 * Real.sqrt ξ := by
          have hsq2 : Real.sqrt 2 ≤ 4 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg ξ)

private theorem finset_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, (f i) ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  have hq_pos : 0 < q := by linarith
  let S := ∑ i ∈ s, f i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hzero : ∀ i ∈ s, f i = 0 := fun i hi ↦
      le_antisymm ((Finset.single_le_sum hf hi).trans hS0.symm.le) (hf i hi)
    have hsum0 : ∑ i ∈ s, (f i) ^ q = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hq_pos.ne']
    rw [hsum0]
    exact Real.rpow_nonneg hS_nn q
  · have hterm : ∀ i ∈ s, (f i / S) ^ q ≤ f i / S := fun i hi ↦
      Real.rpow_le_self_of_le_one (div_nonneg (hf i hi) hS_pos.le)
        ((div_le_one hS_pos).mpr (Finset.single_le_sum hf hi)) hq
    have hsum_le : ∑ i ∈ s, (f i / S) ^ q ≤ 1 := by
      calc
        ∑ i ∈ s, (f i / S) ^ q ≤ ∑ i ∈ s, f i / S := Finset.sum_le_sum hterm
        _ = (∑ i ∈ s, f i) / S := (Finset.sum_div s f S).symm
        _ = 1 := div_self hS_pos.ne'
    have hdiv_sum : (∑ i ∈ s, (f i) ^ q) / S ^ q ≤ 1 := by
      calc
        (∑ i ∈ s, (f i) ^ q) / S ^ q
          = ∑ i ∈ s, (f i) ^ q / S ^ q := Finset.sum_div s _ _
        _ = ∑ i ∈ s, (f i / S) ^ q := Finset.sum_congr rfl fun i hi ↦
            (Real.div_rpow (hf i hi) hS_pos.le q).symm
        _ ≤ 1 := hsum_le
    rwa [div_le_one (Real.rpow_pos_of_pos hS_pos q)] at hdiv_sum

private theorem sum_Icc_step_sub (g : ℕ → ℝ) {a b : ℕ} (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (g (k - 1) - g k) = g (a - 1) - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hle ih =>
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ n + 1), ih]
    simp only [Nat.add_sub_cancel]
    ring

theorem finsetDLp_greedySubset_le_of_step {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hPinj : Function.Injective P) (hPnz : ∀ j : Fin M, P j ≠ 0)
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) {p ξ : ℝ} (hp : 2 < p) (hξ : 1 < ξ) :
    finsetDLp (greedySubset P n hnN ξ) (svdSubspace P n hnN).toAffineSubspace p ≤
      4 * Real.sqrt ξ * finsetDLpWidth n Pset ⊤ p := by
  let S := svdSubspace P n hnN
  let l := residualOrder P n hnN
  let k₀ := min M ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊
  let W := finsetDLpWidth n Pset ⊤ p
  have hp_pos : 0 < p := by linarith
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    rw [finsetDLpWidth_def]
    exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact finsetDLp_nonneg _ A.toAffineSubspace p)
  have hsum_union : ∑ x ∈ greedySubset P n hnN ξ, ‖x - S.starProjection x‖ ^ p ≤
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
        ‖P (l j) - S.starProjection (P (l j))‖ ^ p := by
    let filt := Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀)
    let base := insert 0 (filt.image (fun j ↦ P (l j)))
    have h0_not := zero_notMem_image_perm hPnz l filt
    have hinj_pl : Set.InjOn (fun j : Fin M ↦ P (l j)) filt :=
      fun a _ b _ hab ↦ l.injective (hPinj hab)
    have hbase_sum : ∑ x ∈ base, ‖x - S.starProjection x‖ ^ p =
        ∑ j ∈ filt, ‖P (l j) - S.starProjection (P (l j))‖ ^ p := by
      rw [Finset.sum_insert h0_not, Finset.sum_image hinj_pl]
      simp [Real.zero_rpow hp_pos.ne']
    have hneg_sum : ∑ x ∈ base.image Neg.neg, ‖x - S.starProjection x‖ ^ p ≤
        ∑ x ∈ base, ‖x - S.starProjection x‖ ^ p := by
      refine (Finset.sum_image_le_of_nonneg
        (fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hneg_eq : (-x) - S.starProjection (-x) = -(x - S.starProjection x) := by
        rw [map_neg]; module
      rw [hneg_eq, norm_neg]
    have hunion := Finset.sum_union_inter (s₁ := base) (s₂ := base.image Neg.neg)
      (f := fun x ↦ ‖x - S.starProjection x‖ ^ p)
    have hinter_nn : 0 ≤ ∑ x ∈ base ∩ base.image Neg.neg, ‖x - S.starProjection x‖ ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    change ∑ x ∈ base ∪ base.image Neg.neg, ‖x - S.starProjection x‖ ^ p ≤ _
    linarith
  by_cases hM_small : (M : ℝ) < 2 * ξ
  · have hsum_sq := sum_sq_residual_svdSubspace_le_lp hPset hPinj hPnz hsym hnN hp
    have hsum_perm : ∑ j : Fin M, ‖P (l j) - S.starProjection (P (l j))‖ ^ 2 =
        ∑ j : Fin M, ‖P j - S.starProjection (P j)‖ ^ 2 :=
      Equiv.sum_comp l (fun j ↦ ‖P j - S.starProjection (P j)‖ ^ 2)
    have hlp_le_l2 : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
        ‖P (l j) - S.starProjection (P (l j))‖ ^ p ≤
        (∑ j : Fin M, ‖P j - S.starProjection (P j)‖ ^ 2) ^ (p / 2) := by
      have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
          ‖P (l j) - S.starProjection (P (l j))‖ ^ p ≤
          ∑ j : Fin M, (‖P (l j) - S.starProjection (P (l j))‖ ^ 2) ^ (p / 2) := by
        calc
          ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
              ‖P (l j) - S.starProjection (P (l j))‖ ^ p
            ≤ ∑ j : Fin M, ‖P (l j) - S.starProjection (P (l j))‖ ^ p :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          _ = ∑ j : Fin M, (‖P (l j) - S.starProjection (P (l j))‖ ^ 2) ^ (p / 2) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
              congr 1
              ring
      refine hsub.trans ?_
      rw [← hsum_perm]
      exact finset_sum_rpow_le_rpow_sum Finset.univ (fun _ _ ↦ sq_nonneg _) (by linarith)
    have htotal : ∑ x ∈ greedySubset P n hnN ξ, ‖x - S.starProjection x‖ ^ p ≤
        (4 * Real.sqrt ξ * W) ^ p := by
      have h1 : (∑ j : Fin M, ‖P j - S.starProjection (P j)‖ ^ 2) ^ (p / 2) ≤
          ((M : ℝ) ^ (1 - 2 / p) * W ^ 2) ^ (p / 2) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_sq (by linarith)
      have h2 : ((M : ℝ) ^ (1 - 2 / p) * W ^ 2) ^ (p / 2) =
          (M : ℝ) ^ (p / 2 - 1) * W ^ p := by
        rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg M) _) (sq_nonneg W),
          ← Real.rpow_mul (Nat.cast_nonneg M), ← Real.rpow_natCast, ← Real.rpow_mul hW_nonneg]
        congr 1
        · congr 1; field_simp
        · congr 1; ring
      have hM_pow : (M : ℝ) ^ (p / 2 - 1) ≤ (2 * ξ) ^ (p / 2 - 1) :=
        Real.rpow_le_rpow (Nat.cast_nonneg M) hM_small.le (by linarith)
      have h2ξ_pow : 2 * (2 * ξ) ^ (p / 2 - 1) ≤ (4 * Real.sqrt ξ) ^ p := by
        have hξ_pos : 0 < ξ := by linarith
        calc
          2 * (2 * ξ) ^ (p / 2 - 1)
            ≤ (2 * ξ) * (2 * ξ) ^ (p / 2 - 1) := by
              nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ 2 * ξ) (p / 2 - 1)]
          _ = (2 * ξ) ^ (p / 2) := by
              have : p / 2 = 1 + (p / 2 - 1) := by ring
              conv_rhs => rw [this, Real.rpow_add (by linarith), Real.rpow_one]
          _ = (Real.sqrt (2 * ξ)) ^ p := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
              congr 1; ring
          _ ≤ (4 * Real.sqrt ξ) ^ p := by
              refine Real.rpow_le_rpow (Real.sqrt_nonneg _) ?_ hp_pos.le
              rw [Real.sqrt_mul (by norm_num)]
              have hsq2 : Real.sqrt 2 ≤ 4 := by
                rw [Real.sqrt_le_left (by norm_num)]; norm_num
              exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg ξ)
      calc
        ∑ x ∈ greedySubset P n hnN ξ, ‖x - S.starProjection x‖ ^ p
          ≤ 2 * ((M : ℝ) ^ (p / 2 - 1) * W ^ p) := by linarith [hsum_union, hlp_le_l2, h1, h2]
        _ = (2 * (M : ℝ) ^ (p / 2 - 1)) * W ^ p := by ring
        _ ≤ (4 * Real.sqrt ξ) ^ p * W ^ p :=
            mul_le_mul_of_nonneg_right (by linarith [hM_pow, h2ξ_pow])
              (Real.rpow_nonneg hW_nonneg p)
        _ = (4 * Real.sqrt ξ * W) ^ p :=
            (Real.mul_rpow (by positivity) hW_nonneg).symm
    rw [finsetDLp_def]
    simp only [affineProj_toAffineSubspace]
    calc
      (∑ x ∈ greedySubset P n hnN ξ, ‖x - S.starProjection x‖ ^ p) ^ (1 / p)
        ≤ ((4 * Real.sqrt ξ * W) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            htotal (by positivity)
      _ = 4 * Real.sqrt ξ * W := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  · push Not at hM_small
    have hord := fun j : Fin M ↦
      orderstat_from_sum_sq (fun i ↦ ‖P i - S.starProjection (P i)‖) (fun _ ↦ norm_nonneg _)
        (sum_sq_residual_svdSubspace_le_lp hPset hPinj hPnz hsym hnN hp) j
    have h2M : 2 ≤ M := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (M : ℝ))
    have hceil_le : ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ ≤ M - 2 := by
      rw [Nat.ceil_le, Nat.cast_sub h2M]
      have h1 : (1 - 1 / ξ) * (M : ℝ) = (M : ℝ) - (M : ℝ) / ξ := by ring
      have h2 : (2 : ℝ) ≤ (M : ℝ) / ξ := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have hk₀_eq : k₀ = ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ :=
      Nat.min_eq_right (hceil_le.trans (Nat.sub_le M 2))
    have hsum_terms : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
        ‖P (l j) - S.starProjection (P (l j))‖ ^ p ≤
        (M : ℝ) ^ (p / 2 - 1) * W ^ p *
          ∑ k ∈ Finset.Icc (M - k₀ + 1) M, ((k : ℝ)) ^ (-(p / 2)) := by
      have hpt : ∀ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
          ‖P (l j) - S.starProjection (P (l j))‖ ^ p ≤
            (M : ℝ) ^ (p / 2 - 1) * W ^ p * (((M - j.1 : ℕ) : ℝ)) ^ (-(p / 2)) := by
        intro j _
        have hpos : (0 : ℝ) < ((M - j.1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_pos_of_lt j.2
        calc
          ‖P (l j) - S.starProjection (P (l j))‖ ^ p
            = (‖P (l j) - S.starProjection (P (l j))‖ ^ 2) ^ (p / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
          _ ≤ (((M : ℝ) ^ (1 - 2 / p) * W ^ 2) / ((M - j.1 : ℕ) : ℝ)) ^ (p / 2) :=
                Real.rpow_le_rpow (sq_nonneg _) (hord j) (by linarith)
          _ = (M : ℝ) ^ (p / 2 - 1) * W ^ p * (((M - j.1 : ℕ) : ℝ)) ^ (-(p / 2)) := by
                rw [Real.div_rpow
                    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _) (sq_nonneg W)) hpos.le,
                  Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg M) _) (sq_nonneg W),
                  ← Real.rpow_mul (Nat.cast_nonneg M), ← Real.rpow_natCast,
                  ← Real.rpow_mul hW_nonneg, Real.rpow_neg hpos.le, div_eq_mul_inv]
                congr 1
                · congr 1
                  · congr 1; field_simp
                  · congr 1; ring
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
          (((M - j.1 : ℕ) : ℝ)) ^ (-(p / 2)) =
          ∑ k ∈ Finset.Icc (M - k₀ + 1) M, ((k : ℝ)) ^ (-(p / 2)) := by
        refine Finset.sum_bij (fun j _ ↦ M - j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_Icc]
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          ext; omega
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          refine ⟨⟨M - k, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · change M - (M - k) = k; omega
      calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
            ‖P (l j) - S.starProjection (P (l j))‖ ^ p
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
              (M : ℝ) ^ (p / 2 - 1) * W ^ p * (((M - j.1 : ℕ) : ℝ)) ^ (-(p / 2)) :=
            Finset.sum_le_sum hpt
        _ = (M : ℝ) ^ (p / 2 - 1) * W ^ p *
              ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < k₀),
                (((M - j.1 : ℕ) : ℝ)) ^ (-(p / 2)) := by
            rw [← Finset.mul_sum]
        _ = (M : ℝ) ^ (p / 2 - 1) * W ^ p *
              ∑ k ∈ Finset.Icc (M - k₀ + 1) M, ((k : ℝ)) ^ (-(p / 2)) := by
            rw [hbij]
    have hk₀_pos : 1 ≤ k₀ := by
      rw [hk₀_eq, Nat.one_le_ceil_iff]
      exact mul_pos (by
        have : 1 / ξ < 1 := (div_lt_one (by linarith)).mpr hξ; linarith) (by linarith)
    have htele : ∑ k ∈ Finset.Icc (M - k₀ + 1) M, ((k : ℝ)) ^ (-(p / 2)) ≤
        (((M - k₀ : ℕ) : ℝ) ^ (1 - p / 2) - (M : ℝ) ^ (1 - p / 2)) / (p / 2 - 1) := by
      have hlo : 1 ≤ M - k₀ + 1 := by omega
      have hhi : M - k₀ + 1 ≤ M := by omega
      have hsum_step : ∑ k ∈ Finset.Icc (M - k₀ + 1) M, ((k : ℝ)) ^ (-(p / 2)) ≤
          ∑ k ∈ Finset.Icc (M - k₀ + 1) M,
            ((((k - 1 : ℕ) : ℝ) ^ (1 - p / 2) - (k : ℝ) ^ (1 - p / 2)) / (p / 2 - 1)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        simp only [Finset.mem_Icc] at hk
        exact rpow_step_le_slope hp (by omega)
      rw [← Finset.sum_div] at hsum_step
      have hsum_eq := sum_Icc_step_sub (fun k : ℕ ↦ ((k : ℝ)) ^ (1 - p / 2)) hlo hhi
      have hsub_idx : M - k₀ + 1 - 1 = M - k₀ := by omega
      rw [hsub_idx] at hsum_eq
      rwa [hsum_eq] at hsum_step
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    have hMk₀_ge : (M : ℝ) / (2 * ξ) ≤ ((M - k₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hk₀_eq ▸ hceil_le.trans (Nat.sub_le M 2)), hk₀_eq]
      have hceil_lt : (⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ : ℝ) < (1 - 1 / ξ) * (M : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by
          have : 1 / ξ ≤ 1 := (div_le_one (by linarith)).mpr hξ.le; linarith) hM_pos.le)
      have h1 : (1 - 1 / ξ) * (M : ℝ) = (M : ℝ) - (M : ℝ) / ξ := by ring
      have h2 : 1 ≤ (M : ℝ) / (2 * ξ) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have h3 : (M : ℝ) / ξ = 2 * ((M : ℝ) / (2 * ξ)) := by ring
      linarith
    have hMk₀_pos : (0 : ℝ) < ((M - k₀ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hMk₀_ge
    have hfactor_le : (M : ℝ) ^ (p / 2 - 1) *
        ((((M - k₀ : ℕ) : ℝ) ^ (1 - p / 2) - (M : ℝ) ^ (1 - p / 2)) / (p / 2 - 1)) ≤
        ((2 * ξ) ^ (p / 2 - 1) - 1) / (p / 2 - 1) := by
      have hp2 : 0 < p / 2 - 1 := by linarith
      have hpow_Mk₀ : ((M - k₀ : ℕ) : ℝ) ^ (1 - p / 2) ≤ ((M : ℝ) / (2 * ξ)) ^ (1 - p / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hMk₀_ge (by linarith)
      have hmul1 : (M : ℝ) ^ (p / 2 - 1) * ((M : ℝ) / (2 * ξ)) ^ (1 - p / 2) =
          (2 * ξ) ^ (p / 2 - 1) := by
        rw [Real.div_rpow hM_pos.le (by positivity), mul_div_assoc', ← Real.rpow_add hM_pos]
        have hexp : p / 2 - 1 + (1 - p / 2) = 0 := by ring
        rw [hexp, Real.rpow_zero, one_div, ← Real.rpow_neg (by positivity)]
        congr 1; ring
      have hmul2 : (M : ℝ) ^ (p / 2 - 1) * (M : ℝ) ^ (1 - p / 2) = 1 := by
        rw [← Real.rpow_add hM_pos]
        have hexp : p / 2 - 1 + (1 - p / 2) = 0 := by ring
        rw [hexp, Real.rpow_zero]
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hp2, mul_sub, hmul2]
      have h3 : (M : ℝ) ^ (p / 2 - 1) * ((M - k₀ : ℕ) : ℝ) ^ (1 - p / 2) ≤
          (2 * ξ) ^ (p / 2 - 1) := by
        calc
          (M : ℝ) ^ (p / 2 - 1) * ((M - k₀ : ℕ) : ℝ) ^ (1 - p / 2)
            ≤ (M : ℝ) ^ (p / 2 - 1) * ((M : ℝ) / (2 * ξ)) ^ (1 - p / 2) :=
              mul_le_mul_of_nonneg_left hpow_Mk₀ (Real.rpow_nonneg hM_pos.le _)
          _ = (2 * ξ) ^ (p / 2 - 1) := hmul1
      linarith
    have htotal : ∑ x ∈ greedySubset P n hnN ξ, ‖x - S.starProjection x‖ ^ p ≤
        (4 * Real.sqrt ξ * W) ^ p := by
      have hconst := integral_const_le_sqrt_xi hp hξ
      have hconst_pow : 2 * (((2 * ξ) ^ (p / 2 - 1) - 1) / (p / 2 - 1)) ≤
          (4 * Real.sqrt ξ) ^ p := by
        have hnn : 0 ≤ 2 * (((2 * ξ) ^ (p / 2 - 1) - 1) / (p / 2 - 1)) := by
          have hp2 : 0 < p / 2 - 1 := by linarith
          have h1 : 1 ≤ (2 * ξ) ^ (p / 2 - 1) := Real.one_le_rpow (by linarith) hp2.le
          exact mul_nonneg (by norm_num) (div_nonneg (by linarith) hp2.le)
        calc
          2 * (((2 * ξ) ^ (p / 2 - 1) - 1) / (p / 2 - 1))
            = ((2 * (((2 * ξ) ^ (p / 2 - 1) - 1) / (p / 2 - 1))) ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ (4 * Real.sqrt ξ) ^ p :=
              Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hconst hp_pos.le
      calc
        ∑ x ∈ greedySubset P n hnN ξ, ‖x - S.starProjection x‖ ^ p
          ≤ 2 * ((M : ℝ) ^ (p / 2 - 1) * W ^ p *
              ∑ k ∈ Finset.Icc (M - k₀ + 1) M, ((k : ℝ)) ^ (-(p / 2))) := by
            linarith [hsum_union, hsum_terms]
        _ ≤ 2 * ((M : ℝ) ^ (p / 2 - 1) * W ^ p *
              ((((M - k₀ : ℕ) : ℝ) ^ (1 - p / 2) - (M : ℝ) ^ (1 - p / 2)) / (p / 2 - 1))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htele ?_) (by norm_num)
            exact mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg hW_nonneg p)
        _ = (2 * ((M : ℝ) ^ (p / 2 - 1) *
              ((((M - k₀ : ℕ) : ℝ) ^ (1 - p / 2) - (M : ℝ) ^ (1 - p / 2)) / (p / 2 - 1)))) *
              W ^ p := by ring
        _ ≤ (4 * Real.sqrt ξ) ^ p * W ^ p :=
            mul_le_mul_of_nonneg_right (by linarith [hfactor_le, hconst_pow])
              (Real.rpow_nonneg hW_nonneg p)
        _ = (4 * Real.sqrt ξ * W) ^ p := (Real.mul_rpow (by positivity) hW_nonneg).symm
    rw [finsetDLp_def]
    simp only [affineProj_toAffineSubspace]
    calc
      (∑ x ∈ greedySubset P n hnN ξ, ‖x - S.starProjection x‖ ^ p) ^ (1 / p)
        ≤ ((4 * Real.sqrt ξ * W) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            htotal (by positivity)
      _ = 4 * Real.sqrt ξ * W := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **Lemma 4 (Eqs. (33)–(40))**: For `p ∈ (2, ∞)`, `ξ ∈ (1, M / 2]`, a
symmetric finite point set `Pset = {0, p_1, …, p_M} ⊂ ℝ^N`, and `n ≤ N`, the exact same
`n`-dimensional subspace `S = svdSubspace P n hnN` and symmetric subset
`P' = greedySubset P n hnN ξ` from Lemma 3 satisfy `|P'| ≥ ⌈(1 - 1/ξ) M⌉ + 1` and
`d^{(p)}(P', S) ≤ 4 √ξ · d^{(p)}_n(Pset, ℝ^N)`. -/
theorem lemma_froblemlp {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hPinj : Function.Injective P) (hPnz : ∀ j : Fin M, P j ≠ 0)
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) {p ξ : ℝ} (hp : 2 < p) (hξ : 1 < ξ) (_hξM : ξ ≤ (M : ℝ) / 2) :
    let S := svdSubspace P n hnN
    let P' := greedySubset P n hnN ξ
    Module.finrank ℝ S = n ∧
    IsSymmetricPointSet P' ∧
    P' ⊆ Pset ∧
    ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ + 1 ≤ P'.card ∧
    finsetDLp P' S.toAffineSubspace p ≤ 4 * Real.sqrt ξ * finsetDLpWidth n Pset ⊤ p := by
  refine ⟨finrank_svdSubspace P n hnN, greedySubset_isSymmetric P hnN ξ,
    greedySubset_subset hPset hsym hnN ξ, card_greedySubset_ge hPinj hPnz hnN hξ,
    finsetDLp_greedySubset_le_of_step hPset hPinj hPnz hsym hnN hp hξ⟩

/-- **Remark 2 (`p = ∞`, Eqs. (41)–(43))**: Using the ratio `α` between the
largest residual and the `m₀`-th ordered residual (`m₀ = ⌈(1 - 1/ξ) M⌉ - 1`), `d^{(∞)}(Pset, S)`
sandwiches `d^{(∞)}_n(Pset, ℝ^N)` via
`d^{(∞)}_n(Pset, ℝ^N) ≤ d^{(∞)}(Pset, S) ≤ α √ξ · d^{(∞)}_n(Pset, ℝ^N)`. -/
theorem remark_estKolWidth_infty {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) {ξ α : ℝ} (hξ : 1 < ξ) (hα : 0 ≤ α)
    (hM1 : 1 ≤ M)
    (h_ratio : ‖P (residualOrder P n hnN ⟨M - 1, Nat.sub_lt hM1 zero_lt_one⟩) -
        (svdSubspace P n hnN).starProjection
          (P (residualOrder P n hnN ⟨M - 1, Nat.sub_lt hM1 zero_lt_one⟩))‖ =
      α * ‖P (residualOrder P n hnN ⟨⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ - 1, by
        have hceil_le : ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ ≤ M := by
          rw [Nat.ceil_le]
          exact mul_le_of_le_one_left (Nat.cast_nonneg M) (by
            have : 0 < 1 / ξ := one_div_pos.mpr (by linarith); linarith)
        omega⟩) -
        (svdSubspace P n hnN).starProjection
          (P (residualOrder P n hnN ⟨⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ - 1, by
            have hceil_le : ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ ≤ M := by
              rw [Nat.ceil_le]
              exact mul_le_of_le_one_left (Nat.cast_nonneg M) (by
                have : 0 < 1 / ξ := one_div_pos.mpr (by linarith); linarith)
            omega⟩))‖) :
    let S := svdSubspace P n hnN
    dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ ≤
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace ∧
    dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace ≤
      α * Real.sqrt ξ * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  intro S
  let l := residualOrder P n hnN
  let S_gamma : Gamma N n ⊤ := Gamma.ofSubmodule S le_top (finrank_svdSubspace P n hnN)
  refine ⟨dInftyWidth_le_dInfty S_gamma, ?_⟩
  have hceil_pos : 1 ≤ ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ := by
    rw [Nat.one_le_ceil_iff]
    exact mul_pos (by
      have : 1 / ξ < 1 := (div_lt_one (by linarith)).mpr hξ; linarith) (Nat.cast_pos.mpr hM1)
  have hceil_le : ⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ ≤ M := by
    rw [Nat.ceil_le]
    exact mul_le_of_le_one_left (Nat.cast_nonneg M) (by
      have : 0 < 1 / ξ := one_div_pos.mpr (by linarith); linarith)
  let m₀ : Fin M := ⟨⌈(1 - 1 / ξ) * (M : ℝ)⌉₊ - 1, by omega⟩
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM1 zero_lt_one⟩
  let d := dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    rw [dInftyWidth_def]
    exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact dInfty_nonneg _ A.toAffineSubspace)
  have hord : ‖P (l m₀) - S.starProjection (P (l m₀))‖ ^ 2 ≤
      ((M : ℝ) / ((M - m₀.1 : ℕ) : ℝ)) * d ^ 2 := by
    have h := orderstat_from_sum_sq
      (fun i ↦ ‖P i - S.starProjection (P i)‖) (fun _ ↦ norm_nonneg _)
      (sum_sq_residual_svdSubspace_le_infty hPset hsym hnN) m₀
    dsimp only [S, l, d] at h ⊢
    rwa [div_mul_eq_mul_div]
  have hMj_pos : (0 : ℝ) < ((M - m₀.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt m₀.2
  have hMj_gt : (M : ℝ) / ξ < ((M - m₀.1 : ℕ) : ℝ) := by
    have hlt_ceil : (m₀.1 : ℝ) < (1 - 1 / ξ) * (M : ℝ) :=
      (Nat.lt_ceil).mp (by dsimp [m₀]; omega)
    rw [Nat.cast_sub m₀.2.le]
    have h1 : (1 - 1 / ξ) * (M : ℝ) = (M : ℝ) - (M : ℝ) / ξ := by ring
    linarith
  have hratio_le : (M : ℝ) / ((M - m₀.1 : ℕ) : ℝ) ≤ ξ := by
    rw [div_le_iff₀ hMj_pos]
    have h2 := mul_lt_mul_of_pos_left hMj_gt (by linarith : 0 < ξ)
    rw [mul_div_cancel₀ _ (by linarith : 0 < ξ).ne'] at h2
    linarith
  have hm₀_le : ‖P (l m₀) - S.starProjection (P (l m₀))‖ ≤ Real.sqrt ξ * d := by
    have hsq : ‖P (l m₀) - S.starProjection (P (l m₀))‖ ^ 2 ≤ (Real.sqrt ξ * d) ^ 2 := by
      calc
        ‖P (l m₀) - S.starProjection (P (l m₀))‖ ^ 2
          ≤ ((M : ℝ) / ((M - m₀.1 : ℕ) : ℝ)) * d ^ 2 := hord
        _ ≤ ξ * d ^ 2 := mul_le_mul_of_nonneg_right hratio_le (sq_nonneg d)
        _ = (Real.sqrt ξ * d) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [norm_nonneg (P (l m₀) - S.starProjection (P (l m₀))),
      mul_nonneg (Real.sqrt_nonneg ξ) hd_nonneg]
  have hmono := monotone_residualOrder P n hnN
  refine dInfty_le_of_forall (by positivity) fun x hx ↦ ?_
  rw [affineProj_toAffineSubspace]
  rw [hPset, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx
  rcases hx with rfl | ⟨j, _, rfl⟩
  · simp only [map_zero, sub_self, norm_zero]; positivity
  · have hidx_le : l.symm j ≤ mLast := Fin.le_def.mpr (by dsimp [mLast]; omega)
    have h1 : ‖P j - S.starProjection (P j)‖ ≤ ‖P (l mLast) - S.starProjection (P (l mLast))‖ := by
      have := hmono hidx_le
      simpa [l] using this
    calc
      ‖P j - S.starProjection (P j)‖
        ≤ ‖P (l mLast) - S.starProjection (P (l mLast))‖ := h1
      _ = α * ‖P (l m₀) - S.starProjection (P (l m₀))‖ := h_ratio
      _ ≤ α * (Real.sqrt ξ * d) := mul_le_mul_of_nonneg_left hm₀_le hα
      _ = α * Real.sqrt ξ * d := by ring

/-- **Remark 2 (`2 < p < ∞`, Eq. (44))**: If `P' = greedySubset P n hnN ξ`
and `S = svdSubspace P n hnN` satisfy `d^{(p)}(Pset, S) ≤ α · d^{(p)}(P', S)`, then
`d^{(p)}_n(Pset, ℝ^N) ≤ d^{(p)}(Pset, S) ≤ 4 α √ξ · d^{(p)}_n(Pset, ℝ^N)`. -/
theorem remark_estKolWidth_lp {N M n : ℕ}
    {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (hPset : Pset = insert 0 (Finset.univ.image P))
    (hPinj : Function.Injective P) (hPnz : ∀ j : Fin M, P j ≠ 0)
    (hsym : IsSymmetricPointSet Pset)
    (hnN : n ≤ N) {p ξ α : ℝ} (hp : 2 < p) (hξ : 1 < ξ) (hα : 0 ≤ α)
    (h_ratio : finsetDLp Pset (svdSubspace P n hnN).toAffineSubspace p ≤
      α * finsetDLp (greedySubset P n hnN ξ) (svdSubspace P n hnN).toAffineSubspace p) :
    let S := svdSubspace P n hnN
    finsetDLpWidth n Pset ⊤ p ≤ finsetDLp Pset S.toAffineSubspace p ∧
    finsetDLp Pset S.toAffineSubspace p ≤
      4 * α * Real.sqrt ξ * finsetDLpWidth n Pset ⊤ p := by
  intro S
  let S_gamma : Gamma N n ⊤ := Gamma.ofSubmodule S le_top (finrank_svdSubspace P n hnN)
  refine ⟨finsetDLpWidth_le_finsetDLp S_gamma, ?_⟩
  have hstep := finsetDLp_greedySubset_le_of_step hPset hPinj hPnz hsym hnN hp hξ
  calc
    finsetDLp Pset S.toAffineSubspace p
      ≤ α * finsetDLp (greedySubset P n hnN ξ) S.toAffineSubspace p := h_ratio
    _ ≤ α * (4 * Real.sqrt ξ * finsetDLpWidth n Pset ⊤ p) :=
        mul_le_mul_of_nonneg_left hstep hα
    _ = 4 * α * Real.sqrt ξ * finsetDLpWidth n Pset ⊤ p := by ring

end Papers.arxiv_1312_1413
