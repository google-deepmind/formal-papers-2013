module

public import PaperLib.RingTheory.StanleyDepth.MaximalIdeal
public import PaperLib.RingTheory.StanleyDepth.Uliczka
public import Papers.arxiv_1307_6084.RationalAlgorithm

import PaperLib.RingTheory.KrullDimension.ModuleSupport

/-!
# Herzog's Question on $R \oplus \mathfrak{m}$, Figure 1, and Direct-Sum Hilbert Depth

Formalization of Adrian Popescu's computational experiments and theoretical results around Herzog's
question on $\mathrm{sdepth}_n(R \oplus \mathfrak{m}) = \mathrm{sdepth}_n(\mathfrak{m})$ in
`arXiv:1307.6084v2`, for $R = K[x_1, \ldots, x_n]$ and $\mathfrak{m} = (x_1, \ldots, x_n)$:

- Direct-sum carrier `freeSumMaximalIdeal K n s` modeling $R^s \oplus \mathfrak{m}$ with standard
  $\mathbb{Z}$-grading `freeSumMaximalIdealZPiece K n s`, degree-preserving $s = 0, 1$
  equivalences, `zModuleDim = n`, Hilbert–Serre numerator $(s + 1) - (1 - X)^n$, and closed-form
  evaluator `freeSumMaximalIdealHDepth`.
- Exact verification over any field $K$ of all 128 cells of Figure 1 ($4 \le n \le 19$,
  $s \in \{0, 1, 2, 3, 4, 5, 6, 100\}$) for both `zHilbertDepth` and `hdepthAlg`, concrete gap
  witnesses at $n = 6, 18$ and $(n, s) = (19, 100)$, monotonicity in $s$ and $n$, unbounded gaps,
  parity non-monotonicity of the gap in $n$, and the abstract strict inequality
  $\max(\mathrm{hdepth}_1(M_1), \mathrm{hdepth}_1(M_2)) < \mathrm{hdepth}_1(M_1 \oplus M_2)$.
- Conditional equivalence $\mathrm{hdepth}_1(\mathfrak{m}) = \mathrm{hdepth}_1(R \oplus
  \mathfrak{m}) \Rightarrow \mathrm{sdepth}(\mathfrak{m}) = \mathrm{sdepth}(R \oplus
  \mathfrak{m})$, yielding a positive answer to Herzog's question for
  $n \in \{1, 2, 3, 4, 5, 7, 9, 11\}$.

## Main declarations

All declarations reside in `Papers.«arxiv-1307.6084»`:

- `freeSumMaximalIdeal`, `freeSumMaximalIdealZPiece`, `freeSumMaximalIdealZeroEquiv`,
  `freeSumMaximalIdealOneEquiv`, `zHilbertDepth_freeSumMaximalIdeal_zero`,
  `zHilbertDepth_freeSumMaximalIdeal_one`: $R^s \oplus \mathfrak{m}$, $\mathbb{Z}$-grading, and
  $s = 0, 1$ equivalences.
- `zModuleDim_freeSumMaximalIdeal`, `zHilbertPowerSeries_freeSumMaximalIdeal`,
  `hilbertSerreNumerator_freeSumMaximalIdeal`,
  `one_sub_X_pow_mul_zHilbertPowerSeries_freeSumMaximalIdeal`: Krull dimension and Hilbert series.
- `freeSumMaximalIdealCond`, `freeSumMaximalIdealHDepth`, `zHilbertDepth_freeSumMaximalIdeal_eq`,
  `hdepthAlg_freeSumMaximalIdeal_eq`, `freeSumMaximalIdealHDepth_zero`: closed-form evaluator and
  agreement with `zHilbertDepth` and `hdepthAlg`.
- `figure1Row`, `figure1Expected`, `freeSumMaximalIdealHDepth_figure1`,
  `zHilbertDepth_freeSumMaximalIdeal_figure1`, `hdepthAlg_freeSumMaximalIdeal_figure1`: exact
  Figure 1 evaluation over any field $K$ for both `zHilbertDepth` and `hdepthAlg`.
- `zHilbertDepth_prod_self_coordVarIdeal_fin_six`,
  `zHilbertDepth_prod_self_coordVarIdeal_fin_eighteen`,
  `zHilbertDepth_freeSumMaximalIdeal_fin_nineteen_hundred`,
  `zHilbertDepth_freeSumMaximalIdeal_mono_right`, `zHilbertDepth_freeSumMaximalIdeal_mono_left`,
  `freeSumMaximalIdealHDepth_gap_mono_right`, `not_mono_freeSumMaximalIdeal_gap_left`,
  `freeSumMaximalIdealHDepth_eq_sub_one_of_two_pow_le`, `exists_freeSumMaximalIdeal_gap_ge`,
  `exists_zHilbertDepth_prod_gt_max`: witnesses, monotonicity, unbounded gaps, parity behavior, and
  strict direct-sum inequality.
- `stanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq`,
  `multigradedRetractStanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq`,
  `stanleyDepth_coordVarIdeal_eq_prod_of_mem`: Herzog's question for small $n$.

## Source correspondence

- `main.tex` (`arXiv:1307.6084v2`):
  - Abstract / Introduction: `exists_zHilbertDepth_prod_gt_max`.
  - Section 2, Example 2.3 and Figure 1: `freeSumMaximalIdeal`,
    `freeSumMaximalIdealZPiece`, `freeSumMaximalIdealHDepth`, `figure1Expected`,
    `zHilbertDepth_freeSumMaximalIdeal_figure1`, `hdepthAlg_freeSumMaximalIdeal_figure1`.
  - Section 2, Remark 2.4:
    `zHilbertDepth_prod_self_coordVarIdeal_fin_six`,
    `zHilbertDepth_prod_self_coordVarIdeal_fin_eighteen`,
    `zHilbertDepth_freeSumMaximalIdeal_fin_nineteen_hundred`,
    `zHilbertDepth_freeSumMaximalIdeal_mono_right`,
    `zHilbertDepth_freeSumMaximalIdeal_mono_left`, `freeSumMaximalIdealHDepth_gap_mono_right`,
    `not_mono_freeSumMaximalIdeal_gap_left`, `exists_freeSumMaximalIdeal_gap_ge`.
  - Section 2, Lemma 2.5:
    `stanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq`,
    `multigradedRetractStanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq`.
  - Section 2, Proposition 2.6: `stanleyDepth_coordVarIdeal_eq_prod_of_mem`.
-/

@[expose] public section

open MvPolynomial

namespace Papers.arxiv_1307_6084

/-! ### 1. Direct-sum carrier $R^s \oplus \mathfrak{m}$, equivalences, and Hilbert series -/

/-- Direct-sum module $R^s \oplus \mathfrak{m}$ over $R = K[x_1, \ldots, x_n]$, where
$\mathfrak{m} = (x_1, \ldots, x_n)$ is the homogeneous maximal ideal. -/
abbrev freeSumMaximalIdeal (K : Type*) [CommRing K] (n s : ℕ) : Type _ :=
  (Fin s → MvPolynomial (Fin n) K) × ↥(coordVarIdeal K (Set.univ : Set (Fin n)))

/-- Standard $\mathbb{Z}$-grading on `freeSumMaximalIdeal K n s`, induced componentwise from
`zGradedPiece K (Fin n)` on each free summand and on `coordVarIdeal K Set.univ`. -/
noncomputable def freeSumMaximalIdealZPiece (K : Type*) [CommRing K] (n s : ℕ) :
    ℤ → Submodule K (freeSumMaximalIdeal K n s) :=
  prodZGradedPiece (piZGradedPiece fun _ : Fin s ↦ zGradedPiece K (Fin n))
    (submoduleZGradedPiece (zGradedPiece K (Fin n)) (coordVarIdeal K (Set.univ : Set (Fin n))))

/-- Definitional unfolding of `freeSumMaximalIdealZPiece`. -/
lemma freeSumMaximalIdealZPiece_def (K : Type*) [CommRing K] (n s : ℕ) :
    freeSumMaximalIdealZPiece K n s =
      prodZGradedPiece (piZGradedPiece fun _ : Fin s ↦ zGradedPiece K (Fin n))
        (submoduleZGradedPiece (zGradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n)))) := rfl

@[simp, grind =] theorem freeSumMaximalIdealZPiece_apply (K : Type*) [CommRing K] (n s : ℕ)
    (d : ℤ) :
    freeSumMaximalIdealZPiece K n s d =
      (Submodule.pi Set.univ fun _ : Fin s ↦ zGradedPiece K (Fin n) d).prod
        ((zGradedPiece K (Fin n) d).comap
          ((coordVarIdeal K (Set.univ : Set (Fin n))).subtype.restrictScalars K)) := rfl

@[grind =] theorem mem_freeSumMaximalIdealZPiece_iff {K : Type*} [CommRing K] {n s : ℕ} {d : ℤ}
    {x : freeSumMaximalIdeal K n s} :
    x ∈ freeSumMaximalIdealZPiece K n s d ↔
      (∀ i : Fin s, x.1 i ∈ zGradedPiece K (Fin n) d) ∧
        (x.2 : MvPolynomial (Fin n) K) ∈ zGradedPiece K (Fin n) d := by
  rw [freeSumMaximalIdealZPiece_def, mem_prodZGradedPiece_iff, mem_piZGradedPiece_iff,
    mem_submoduleZGradedPiece_iff]

/-- Induced graded scalar multiplication on `freeSumMaximalIdealZPiece K n s`. -/
instance instGradedSMulFreeSumMaximalIdealZPiece (K : Type*) [CommRing K] (n s : ℕ) :
    SetLike.GradedSMul (zGradedPiece K (Fin n)) (freeSumMaximalIdealZPiece K n s) where
  smul_mem _ _ _ _ hf hx := by
    rw [mem_freeSumMaximalIdealZPiece_iff] at hx ⊢
    exact ⟨fun i ↦ SetLike.mul_mem_graded hf (hx.1 i), SetLike.mul_mem_graded hf hx.2⟩

@[instance_reducible] private noncomputable def freeSumMaximalIdealZDecomposition
    (K : Type*) [CommRing K] (n s : ℕ) :
    DirectSum.Decomposition (freeSumMaximalIdealZPiece K n s) :=
  let _ : DirectSum.Decomposition (submoduleZGradedPiece (zGradedPiece K (Fin n))
      (coordVarIdeal K (Set.univ : Set (Fin n)))) :=
    submoduleZDecomposition
      (isMonomialIdeal_coordVarIdeal K (Set.univ : Set (Fin n))).isHomogeneous_zGradedPiece
  let _ : DirectSum.Decomposition (piZGradedPiece fun _ : Fin s ↦ zGradedPiece K (Fin n)) :=
    piZDecomposition _
  prodZDecomposition _ _

private lemma freeSumMaximalIdealZPiece_of_neg {K : Type*} [CommRing K] (n s : ℕ) {d : ℤ}
    (hd : d < 0) : freeSumMaximalIdealZPiece K n s d = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  rw [mem_freeSumMaximalIdealZPiece_iff, zGradedPiece_of_neg hd] at hx
  exact Prod.ext (funext fun i ↦ (Submodule.mem_bot K).mp (hx.1 i))
    (Subtype.ext ((Submodule.mem_bot K).mp hx.2))

private lemma nontrivial_freeSumMaximalIdeal {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (s : ℕ) : Nontrivial (freeSumMaximalIdeal K n s) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hmem : (X i₀ : MvPolynomial (Fin n) K) ∈ coordVarIdeal K (Set.univ : Set (Fin n)) := by
    rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨i₀, Set.mem_univ _, rfl⟩
  exact ⟨⟨(0, ⟨X i₀, hmem⟩), (0, 0), fun h ↦
    X_ne_zero i₀ (congrArg (Subtype.val ∘ Prod.snd) h)⟩⟩

/-- Canonical `MvPolynomial (Fin n) K`-linear equivalence identifying `freeSumMaximalIdeal K n 0`
with `coordVarIdeal K (Set.univ : Set (Fin n))`. -/
def freeSumMaximalIdealZeroEquiv (K : Type*) [CommRing K] (n : ℕ) :
    freeSumMaximalIdeal K n 0 ≃ₗ[MvPolynomial (Fin n) K]
      ↥(coordVarIdeal K (Set.univ : Set (Fin n))) where
  toFun x := x.2; invFun u := (Fin.elim0, u)
  left_inv _ := Prod.ext (funext fun i ↦ i.elim0) rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem freeSumMaximalIdealZeroEquiv_apply (K : Type*) [CommRing K] (n : ℕ)
    (x : freeSumMaximalIdeal K n 0) : freeSumMaximalIdealZeroEquiv K n x = x.2 := rfl

@[simp, grind =] theorem freeSumMaximalIdealZeroEquiv_symm_apply (K : Type*) [CommRing K] (n : ℕ)
    (u : ↥(coordVarIdeal K (Set.univ : Set (Fin n)))) :
    (freeSumMaximalIdealZeroEquiv K n).symm u = (Fin.elim0, u) := rfl

/-- `freeSumMaximalIdealZeroEquiv K n` preserves homogeneous degrees. -/
theorem mem_freeSumMaximalIdealZPiece_zero_iff {K : Type*} [CommRing K] {n : ℕ} {d : ℤ}
    {x : freeSumMaximalIdeal K n 0} :
    x ∈ freeSumMaximalIdealZPiece K n 0 d ↔
      freeSumMaximalIdealZeroEquiv K n x ∈
        submoduleZGradedPiece (zGradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n))) d := by
  rw [mem_freeSumMaximalIdealZPiece_iff, mem_submoduleZGradedPiece_iff,
    freeSumMaximalIdealZeroEquiv_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ i.elim0, h⟩⟩

/-- When `s = 0`, `zHilbertDepth` of `freeSumMaximalIdealZPiece K n 0` equals that of
`coordVarIdeal K Set.univ`. -/
theorem zHilbertDepth_freeSumMaximalIdeal_zero (K : Type*) [CommRing K] (n : ℕ) :
    zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n 0) =
      zHilbertDepth (Fin n) (submoduleZGradedPiece (zGradedPiece K (Fin n))
        (coordVarIdeal K (Set.univ : Set (Fin n)))) :=
  zHilbertDepth_congr (Fin n) (freeSumMaximalIdealZeroEquiv K n)
    fun _ _ ↦ mem_freeSumMaximalIdealZPiece_zero_iff

/-- Canonical `MvPolynomial (Fin n) K`-linear equivalence identifying `freeSumMaximalIdeal K n 1`
with `MvPolynomial (Fin n) K × ↥(coordVarIdeal K (Set.univ : Set (Fin n)))`. -/
def freeSumMaximalIdealOneEquiv (K : Type*) [CommRing K] (n : ℕ) :
    freeSumMaximalIdeal K n 1 ≃ₗ[MvPolynomial (Fin n) K]
      MvPolynomial (Fin n) K × ↥(coordVarIdeal K (Set.univ : Set (Fin n))) where
  toFun x := (x.1 0, x.2); invFun y := (fun _ ↦ y.1, y.2)
  left_inv _ := Prod.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]) rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem freeSumMaximalIdealOneEquiv_apply (K : Type*) [CommRing K] (n : ℕ)
    (x : freeSumMaximalIdeal K n 1) : freeSumMaximalIdealOneEquiv K n x = (x.1 0, x.2) := rfl

@[simp, grind =] theorem freeSumMaximalIdealOneEquiv_symm_apply (K : Type*) [CommRing K] (n : ℕ)
    (y : MvPolynomial (Fin n) K × ↥(coordVarIdeal K (Set.univ : Set (Fin n)))) :
    (freeSumMaximalIdealOneEquiv K n).symm y = (fun _ ↦ y.1, y.2) := rfl

/-- `freeSumMaximalIdealOneEquiv K n` preserves homogeneous degrees. -/
theorem mem_freeSumMaximalIdealZPiece_one_iff {K : Type*} [CommRing K] {n : ℕ} {d : ℤ}
    {x : freeSumMaximalIdeal K n 1} :
    x ∈ freeSumMaximalIdealZPiece K n 1 d ↔
      freeSumMaximalIdealOneEquiv K n x ∈
        prodZGradedPiece (zGradedPiece K (Fin n))
          (submoduleZGradedPiece (zGradedPiece K (Fin n))
            (coordVarIdeal K (Set.univ : Set (Fin n)))) d := by
  rw [mem_freeSumMaximalIdealZPiece_iff, mem_prodZGradedPiece_iff, mem_submoduleZGradedPiece_iff,
    freeSumMaximalIdealOneEquiv_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 0, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ Subsingleton.elim i 0 ▸ h1, h2⟩⟩

/-- When `s = 1`, `zHilbertDepth` of `freeSumMaximalIdealZPiece K n 1` equals that of
`MvPolynomial (Fin n) K × ↥(coordVarIdeal K Set.univ)`. -/
theorem zHilbertDepth_freeSumMaximalIdeal_one (K : Type*) [CommRing K] (n : ℕ) :
    zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n 1) =
      zHilbertDepth (Fin n)
        (prodZGradedPiece (zGradedPiece K (Fin n))
          (submoduleZGradedPiece (zGradedPiece K (Fin n))
            (coordVarIdeal K (Set.univ : Set (Fin n))))) :=
  zHilbertDepth_congr (Fin n) (freeSumMaximalIdealOneEquiv K n)
    fun _ _ ↦ mem_freeSumMaximalIdealZPiece_one_iff

section FieldSeries
variable (K : Type*) [Field K]

/-- Over a field `K` and `1 ≤ n`, `freeSumMaximalIdeal K n s` has module Krull dimension `n`. -/
theorem zModuleDim_freeSumMaximalIdeal {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    zModuleDim K (Fin n) (freeSumMaximalIdeal K n s) = n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S := MvPolynomial (Fin n) K
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin n))
  have hS : Module.supportDim S S = (n : WithBot ℕ∞) := by
    rw [← zModuleDim_spec K (Fin n) S, zModuleDim_self, Fintype.card_fin]
  have hXi0 : (X (⟨0, hn⟩ : Fin n) : S) ∈ 𝔪 := by
    dsimp only [𝔪]; rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨⟨0, hn⟩, Set.mem_univ _, rfl⟩
  have : Nontrivial ↥𝔪 :=
    ⟨⟨0, ⟨X ⟨0, hn⟩, hXi0⟩, fun h ↦ X_ne_zero (⟨0, hn⟩ : Fin n) (congrArg Subtype.val h).symm⟩⟩
  have h𝔪 : Module.supportDim S ↥𝔪 = (n : WithBot ℕ∞) := by
    rw [← zModuleDim_spec K (Fin n) ↥𝔪, zModuleDim_coordVarIdeal_univ, Fintype.card_fin]
  have hdim : Module.supportDim S (freeSumMaximalIdeal K n s) = (n : WithBot ℕ∞) := by
    change Module.supportDim S ((Fin s → S) × ↥𝔪) = (n : WithBot ℕ∞)
    rw [Module.supportDim_prod, Module.supportDim_pi, h𝔪, max_eq_right]
    exact iSup_le fun _ ↦ hS.le
  exact (eq_zModuleDim_of_supportDim_eq hdim).symm

/-- Closed-form Hilbert–Poincaré power series of `freeSumMaximalIdealZPiece K n s`:
`((s + 1 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk 1) ^ n - 1`. -/
theorem zHilbertPowerSeries_freeSumMaximalIdeal (n s : ℕ) :
    zHilbertPowerSeries K (freeSumMaximalIdealZPiece K n s) =
      ((s + 1 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk 1) ^ n - 1 := by
  have hprod := zHilbertPowerSeries_prodZGradedPiece
    (piZGradedPiece fun _ : Fin s ↦ zGradedPiece K (Fin n))
    (submoduleZGradedPiece (zGradedPiece K (Fin n)) (coordVarIdeal K (Set.univ : Set (Fin n))))
  have hpi := zHilbertPowerSeries_piZGradedPiece (fun _ : Fin s ↦ zGradedPiece K (Fin n))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  have hS : zHilbertPowerSeries K (zGradedPiece K (Fin n)) = (PowerSeries.mk 1) ^ n := by
    have hmul := zHilbertPowerSeries_zGradedPiece_mul K (Fin n); rw [Fintype.card_fin] at hmul
    rw [← mul_one (zHilbertPowerSeries K (zGradedPiece K (Fin n))),
      ← PowerSeries.one_sub_X_pow_mul_mk_one_pow n, ← mul_assoc, hmul, one_mul]
  have hm : zHilbertPowerSeries K (submoduleZGradedPiece (zGradedPiece K (Fin n))
      (coordVarIdeal K (Set.univ : Set (Fin n)))) = (PowerSeries.mk 1) ^ n - 1 := by
    rw [← hS]; exact eq_sub_of_add_eq (zHilbertPowerSeries_coordVarIdeal_univ_add_one K (Fin n))
  rw [freeSumMaximalIdealZPiece_def, hprod, hpi, hS, hm, Nat.cast_add, Nat.cast_one, add_mul,
    one_mul, add_sub_assoc]

/-- Over a field `K` and `1 ≤ n`, the Hilbert–Serre numerator of `freeSumMaximalIdealZPiece K n s`
equals `((s + 1 : ℕ) : Polynomial ℤ) - (1 - Polynomial.X) ^ n`. -/
theorem hilbertSerreNumerator_freeSumMaximalIdeal {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    hilbertSerreNumerator K (Fin n) (freeSumMaximalIdealZPiece K n s) =
      ((s + 1 : ℕ) : Polynomial ℤ) - (1 - Polynomial.X) ^ n := by
  refine eq_hilbertSerreNumerator_of_mul_eq ?_
  rw [zModuleDim_freeSumMaximalIdeal K hn s, zHilbertPowerSeries_freeSumMaximalIdeal K n s,
    mul_sub, mul_one, ← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℤ) ^ n), mul_assoc,
    PowerSeries.one_sub_X_pow_mul_mk_one_pow, mul_one, Polynomial.coe_sub,
    ← map_natCast (Polynomial.C : ℤ →+* Polynomial ℤ), Polynomial.coe_C, map_natCast,
    Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]

/-- For every `e ≤ n`, multiplying `zHilbertPowerSeries K (freeSumMaximalIdealZPiece K n s)` by
`(1 - PowerSeries.X) ^ e` yields `((s + 1 : ℕ) : PowerSeries ℤ) * (mk 1) ^ (n - e) - (1 - X)^e`.
-/
theorem one_sub_X_pow_mul_zHilbertPowerSeries_freeSumMaximalIdeal {n e : ℕ} (s : ℕ)
    (he : e ≤ n) :
    ((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
        zHilbertPowerSeries K (freeSumMaximalIdealZPiece K n s) =
      (((s + 1 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (n - e)) -
        (1 - PowerSeries.X) ^ e := by
  rw [zHilbertPowerSeries_freeSumMaximalIdeal K n s, mul_sub, mul_one]
  congr 1; conv_lhs => rw [(Nat.add_sub_cancel' he).symm, pow_add]
  rw [mul_left_comm _ ((s + 1 : ℕ) : PowerSeries ℤ),
    ← mul_assoc ((1 - PowerSeries.X : PowerSeries ℤ) ^ e),
    PowerSeries.one_sub_X_pow_mul_mk_one_pow, one_mul]

end FieldSeries

/-! ### 2. Exact combinatorial evaluator and agreement with `zHilbertDepth` and `hdepthAlg` -/

/-- Decidable coefficient-nonnegativity check for `(1 - X)^e * HP_{R^s ⊕ m}(X)` when `e < n`,
testing even degrees `m ≤ e`. -/
def freeSumMaximalIdealCond (n s e : ℕ) : Bool :=
  (List.range (e + 1)).all fun m ↦
    if m % 2 = 0 then
      Nat.choose e m ≤ (s + 1) * Nat.choose (m + (n - e - 1)) (n - e - 1)
    else true

/-- Definitional unfolding of `freeSumMaximalIdealCond`. -/
lemma freeSumMaximalIdealCond_def (n s e : ℕ) :
    freeSumMaximalIdealCond n s e =
      (List.range (e + 1)).all fun m ↦
        if m % 2 = 0 then
          Nat.choose e m ≤ (s + 1) * Nat.choose (m + (n - e - 1)) (n - e - 1)
        else true := rfl

@[simp, grind =] theorem freeSumMaximalIdealCond_eq_true_iff (n s e : ℕ) :
    freeSumMaximalIdealCond n s e = true ↔
      ∀ m ∈ Finset.range (e + 1),
        (-1 : ℤ) ^ m * (Nat.choose e m : ℤ) ≤
          ((s + 1 : ℕ) : ℤ) * (Nat.choose (m + (n - e - 1)) (n - e - 1) : ℤ) := by
  rw [freeSumMaximalIdealCond_def, List.all_eq_true]
  simp only [List.mem_range, Finset.mem_range]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_
  split_ifs with hm
  · have heven : (-1 : ℤ) ^ m = 1 := by
      rw [← Nat.mod_add_div m 2, hm, zero_add, pow_mul, neg_one_sq, one_pow]
    rw [heven, one_mul, decide_eq_true_eq]; exact_mod_cast Iff.rfl
  · have hmod : m % 2 = 1 := by omega
    have hodd : (-1 : ℤ) ^ m = -1 := by
      rw [← Nat.mod_add_div m 2, hmod, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hodd, eq_self, true_iff]
    exact (mul_nonpos_of_nonpos_of_nonneg (by decide) (Nat.cast_nonneg _)).trans
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Exact combinatorial evaluator for `zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s)`
for `1 ≤ n`, returning `1` when `n = 1` and the greatest `e ≤ n - 1` satisfying
`freeSumMaximalIdealCond n s e = true` when `2 ≤ n`. -/
def freeSumMaximalIdealHDepth (n s : ℕ) : ℕ :=
  if n ≤ 1 then n else Nat.findGreatest (fun e ↦ freeSumMaximalIdealCond n s e = true) (n - 1)

/-- Definitional unfolding of `freeSumMaximalIdealHDepth`. -/
lemma freeSumMaximalIdealHDepth_def (n s : ℕ) :
    freeSumMaximalIdealHDepth n s =
      if n ≤ 1 then n
      else Nat.findGreatest (fun e ↦ freeSumMaximalIdealCond n s e = true) (n - 1) := rfl

@[simp, grind =] theorem freeSumMaximalIdealHDepth_one (s : ℕ) :
    freeSumMaximalIdealHDepth 1 s = 1 := rfl

/-- When `2 ≤ n`, `freeSumMaximalIdealHDepth n s ≤ n - 1`. -/
theorem freeSumMaximalIdealHDepth_le_sub_one {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    freeSumMaximalIdealHDepth n s ≤ n - 1 := by
  rw [freeSumMaximalIdealHDepth_def, ite_eq_right (by omega)]; exact Nat.findGreatest_le (n - 1)

/-- For every `n s : ℕ`, `freeSumMaximalIdealHDepth n s ≤ n`. -/
theorem freeSumMaximalIdealHDepth_le (n s : ℕ) : freeSumMaximalIdealHDepth n s ≤ n := by
  by_cases hn1 : n ≤ 1
  · rw [freeSumMaximalIdealHDepth_def, ite_eq_left hn1]
  · exact (freeSumMaximalIdealHDepth_le_sub_one (by omega) s).trans (Nat.sub_le n 1)

private lemma freeSumMaximalIdealCond_zero (n s : ℕ) : freeSumMaximalIdealCond n s 0 = true := by
  rw [freeSumMaximalIdealCond_eq_true_iff]; intro m hm
  rw [Finset.mem_range, Nat.lt_one_iff] at hm; subst hm
  simp only [pow_zero, Nat.cast_one, zero_add, Nat.choose_self, mul_one]
  exact_mod_cast Nat.succ_pos s

/-- When `2 ≤ n`, `freeSumMaximalIdealHDepth n s` satisfies `freeSumMaximalIdealCond n s`. -/
theorem freeSumMaximalIdealCond_freeSumMaximalIdealHDepth {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    freeSumMaximalIdealCond n s (freeSumMaximalIdealHDepth n s) = true := by
  rw [freeSumMaximalIdealHDepth_def, ite_eq_right (by omega)]
  exact Nat.findGreatest_spec (P := fun e ↦ freeSumMaximalIdealCond n s e = true)
    (Nat.zero_le (n - 1)) (freeSumMaximalIdealCond_zero n s)

/-- Maximality of `freeSumMaximalIdealHDepth n s`: any `e ≤ n - 1` satisfying
`freeSumMaximalIdealCond n s e` is at most `freeSumMaximalIdealHDepth n s`. -/
theorem le_freeSumMaximalIdealHDepth_of_cond {n e : ℕ} (hn : 2 ≤ n) (s : ℕ) (he : e ≤ n - 1)
    (hcond : freeSumMaximalIdealCond n s e = true) : e ≤ freeSumMaximalIdealHDepth n s := by
  rw [freeSumMaximalIdealHDepth_def, ite_eq_right (by omega)]; exact Nat.le_findGreatest he hcond

private lemma coeff_one_sub_X_pow_powerSeries (e m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℤ) ^ e) =
      if m ≤ e then (-1 : ℤ) ^ m * (Nat.choose e m : ℤ) else 0 := by
  induction e generalizing m with
  | zero => rw [pow_zero, PowerSeries.coeff_one]; cases m <;> simp
  | succ e ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub]
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, mul_zero,
        sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, ih 0]; simp
    | succ m =>
      rw [mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul, ih (m + 1), ih m]
      by_cases hm1 : m + 1 ≤ e
      · rw [ite_eq_left hm1, ite_eq_left (by omega : m ≤ e),
          ite_eq_left (by omega : m + 1 ≤ e + 1), Nat.choose_succ_succ', Nat.cast_add,
          pow_succ, mul_add]; ring
      · by_cases hme : m = e
        · subst hme
          rw [ite_eq_right hm1, ite_eq_left le_rfl, ite_eq_left le_rfl, Nat.choose_self,
            Nat.choose_self, Nat.cast_one, pow_succ]; ring
        · rw [ite_eq_right hm1, ite_eq_right (by omega : ¬ m ≤ e),
            ite_eq_right (by omega : ¬ m + 1 ≤ e + 1), sub_zero]

private lemma coeff_freeSumMaximalIdeal_mul_lt {s n e m : ℕ} (he : e < n) :
    PowerSeries.coeff m ((((s + 1 : ℕ) : PowerSeries ℤ) * (PowerSeries.mk 1) ^ (n - e)) -
        (1 - PowerSeries.X) ^ e) =
      ((s + 1 : ℕ) : ℤ) * (Nat.choose (m + (n - e - 1)) (n - e - 1) : ℤ) -
        if m ≤ e then (-1 : ℤ) ^ m * (Nat.choose e m : ℤ) else 0 := by
  have hsub : n - e = (n - e - 1) + 1 := by omega
  rw [map_sub, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  conv_lhs => rw [hsub, PowerSeries.coeff_mk_one_pow]
  rw [coeff_one_sub_X_pow_powerSeries]

private lemma hasNonnegCoeffs_one_sub_X_pow_mul_freeSumMaximalIdeal_iff {K : Type*} [Field K]
    {n : ℕ} (hn : 2 ≤ n) (s e : ℕ) :
    (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
        zHilbertPowerSeries K (freeSumMaximalIdealZPiece K n s)).HasNonnegCoeffs ↔
      e ≤ n - 1 ∧ freeSumMaximalIdealCond n s e = true := by
  refine ⟨fun he ↦ ?_, fun ⟨he_lt, hcond⟩ ↦ PowerSeries.hasNonnegCoeffs_iff.mpr fun m ↦ ?_⟩
  · have he_sub : e ≤ n - 1 := by
      by_contra hbad
      have hn_nn := hasNonnegCoeffs_one_sub_X_pow_mul_of_le (show n ≤ e by omega) he
      rw [one_sub_X_pow_mul_zHilbertPowerSeries_freeSumMaximalIdeal K s le_rfl, Nat.sub_self,
        pow_zero, mul_one] at hn_nn
      have h2 := hn_nn.coeff_nonneg 2
      rw [map_sub, ← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C,
        ite_eq_right (by decide), zero_sub, coeff_one_sub_X_pow_powerSeries, ite_eq_left hn] at h2
      have hpos : (0 : ℤ) < (Nat.choose n 2 : ℤ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
      norm_num at h2; omega
    refine ⟨he_sub, (freeSumMaximalIdealCond_eq_true_iff n s e).mpr fun m hm ↦ ?_⟩
    have hm_le : m ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcoeff := he.coeff_nonneg m
    rw [one_sub_X_pow_mul_zHilbertPowerSeries_freeSumMaximalIdeal K s (by omega),
      coeff_freeSumMaximalIdeal_mul_lt (by omega), ite_eq_left hm_le] at hcoeff
    omega
  · rw [one_sub_X_pow_mul_zHilbertPowerSeries_freeSumMaximalIdeal K s (by omega),
      coeff_freeSumMaximalIdeal_mul_lt (by omega)]
    by_cases hm : m ≤ e
    · rw [ite_eq_left hm]
      have hle := (freeSumMaximalIdealCond_eq_true_iff n s e).mp hcond m
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      omega
    · rw [ite_eq_right hm, sub_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Over any field `K` and `1 ≤ n`, `zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s)`
equals `(freeSumMaximalIdealHDepth n s : ℕ∞)`. -/
theorem zHilbertDepth_freeSumMaximalIdeal_eq (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n)
    (s : ℕ) :
    zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s) =
      (freeSumMaximalIdealHDepth n s : ℕ∞) := by
  let _ := freeSumMaximalIdealZDecomposition K n s
  have _ := nontrivial_freeSumMaximalIdeal (K := K) hn s
  have hneg : ∀ d < 0, freeSumMaximalIdealZPiece K n s d = ⊥ := fun _ hd ↦
    freeSumMaximalIdealZPiece_of_neg n s hd
  rw [zHilbertDepth_eq_sSup_powerSeries (Fin n) hneg]
  by_cases hn1 : n = 1
  · subst hn1
    rw [freeSumMaximalIdealHDepth_one]
    refine le_antisymm (sSup_le ?_)
      (le_sSup ⟨1, rfl, PowerSeries.hasNonnegCoeffs_iff.mpr fun m ↦ ?_⟩)
    · rintro _ ⟨e, rfl, he⟩
      have hG_pos : 0 < (hilbertSerreNumerator K (Fin 1)
          (freeSumMaximalIdealZPiece K 1 s)).eval 1 :=
        eval_one_hilbertSerreNumerator_pos (Fin 1) hneg
      have hG_spec := hilbertSerreNumerator_spec (K := K) (Fin 1) hneg
      rw [zModuleDim_freeSumMaximalIdeal K le_rfl s] at hG_spec
      exact Nat.cast_le.mpr (PowerSeries.le_of_one_sub_X_pow_mul_hasNonnegCoeffs hG_pos hG_spec he)
    · rw [one_sub_X_pow_mul_zHilbertPowerSeries_freeSumMaximalIdeal K s le_rfl, Nat.sub_self,
        pow_zero, mul_one, map_sub, ← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C,
        coeff_one_sub_X_pow_powerSeries]
      cases m with | zero => simp | succ m => cases m <;> simp
  · have hn2 : 2 ≤ n := by omega
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨freeSumMaximalIdealHDepth n s, rfl, ?_⟩)
    · rintro _ ⟨e, rfl, he⟩
      obtain ⟨he_sub, hcond⟩ :=
        (hasNonnegCoeffs_one_sub_X_pow_mul_freeSumMaximalIdeal_iff hn2 s e).mp he
      exact Nat.cast_le.mpr (le_freeSumMaximalIdealHDepth_of_cond hn2 s he_sub hcond)
    · exact (hasNonnegCoeffs_one_sub_X_pow_mul_freeSumMaximalIdeal_iff hn2 s _).mpr
        ⟨freeSumMaximalIdealHDepth_le_sub_one hn2 s,
          freeSumMaximalIdealCond_freeSumMaximalIdealHDepth hn2 s⟩

/-- Agreement with Popescu's rational algorithm: for any field `K` and `1 ≤ n`, `hdepthAlg` on
`hilbertSerreNumerator K (Fin n) (freeSumMaximalIdealZPiece K n s)` and `n` returns
`freeSumMaximalIdealHDepth n s`. -/
theorem hdepthAlg_freeSumMaximalIdeal_eq (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    hdepthAlg (hilbertSerreNumerator K (Fin n) (freeSumMaximalIdealZPiece K n s)) n =
      freeSumMaximalIdealHDepth n s := by
  let _ := freeSumMaximalIdealZDecomposition K n s
  have _ := nontrivial_freeSumMaximalIdeal (K := K) hn s
  have hneg : ∀ d < 0, freeSumMaximalIdealZPiece K n s d = ⊥ := fun _ hd ↦
    freeSumMaximalIdealZPiece_of_neg n s hd
  have hpos : 0 < (hilbertSerreNumerator K (Fin n) (freeSumMaximalIdealZPiece K n s)).eval 1 :=
    eval_one_hilbertSerreNumerator_pos (Fin n) hneg
  have hspec := zHilbertPowerSeries_eq_hilbertSerreNumerator_mul_mk_one_pow (K := K) (Fin n) hneg
  rw [zModuleDim_freeSumMaximalIdeal K hn s] at hspec
  have hhp : (((hilbertSerreNumerator K (Fin n)
      (freeSumMaximalIdealZPiece K n s) : Polynomial ℤ) : PowerSeries ℤ) *
        (PowerSeries.mk 1) ^ n).HasNonnegCoeffs := by
    rw [← hspec]
    exact PowerSeries.hasNonnegCoeffs_iff.mpr fun m ↦ by
      rw [coeff_zHilbertPowerSeries]; exact Nat.cast_nonneg _
  apply Nat.cast_injective (R := ℕ∞)
  rw [hdepthAlg_eq_sSup hpos hhp]
  simp_rw [← hspec]
  rw [← zHilbertDepth_eq_sSup_powerSeries (Fin n) hneg,
    zHilbertDepth_freeSumMaximalIdeal_eq K hn s]

/-- For `s = 0` and `1 ≤ n`, `freeSumMaximalIdealHDepth n 0 = (n + 1) / 2 = ⌈n / 2⌉`. -/
theorem freeSumMaximalIdealHDepth_zero {n : ℕ} (hn : 1 ≤ n) :
    freeSumMaximalIdealHDepth n 0 = (n + 1) / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply Nat.cast_injective (R := ℕ∞)
  rw [← zHilbertDepth_freeSumMaximalIdeal_eq ℚ hn 0, zHilbertDepth_freeSumMaximalIdeal_zero,
    zHilbertDepth_coordVarIdeal_univ_eq, Fintype.card_fin]

/-! ### 3. Example 2.3 and Figure 1 verification -/

/-- Precomputed Hilbert-depth row for $R^s \oplus \mathfrak{m}$ across $n = 4, 5, \ldots, 19$
(`s ∈ {0, 1, 2, 3, 4, 5, 6, 100}`). -/
def figure1Row : ℕ → List ℕ
  | 0 => [2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10]
  | 1 => [2, 3, 4, 4, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10, 11, 11]
  | 2 => [3, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12]
  | 3 => [3, 3, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 10, 11, 12, 12]
  | 4 => [3, 3, 4, 5, 6, 6, 7, 8, 8, 9, 9, 10, 11, 11, 12, 12]
  | 5 => [3, 4, 4, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13]
  | 6 => [3, 4, 4, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13]
  | 100 => [3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 11, 12, 13, 13, 14, 15]
  | _ => []

/-- Definitional unfolding of `figure1Row`. -/
lemma figure1Row_def (s : ℕ) : figure1Row s = match s with
    | 0 => [2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10]
    | 1 => [2, 3, 4, 4, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10, 11, 11]
    | 2 => [3, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12]
    | 3 => [3, 3, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 10, 11, 12, 12]
    | 4 => [3, 3, 4, 5, 6, 6, 7, 8, 8, 9, 9, 10, 11, 11, 12, 12]
    | 5 => [3, 4, 4, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13]
    | 6 => [3, 4, 4, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12, 13]
    | 100 => [3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 11, 12, 13, 13, 14, 15]
    | _ => [] := by cases s <;> rfl

/-- Tabulated Hilbert-depth value at `(s, n)` for `4 ≤ n ≤ 19` and
`s ∈ {0, 1, 2, 3, 4, 5, 6, 100}`. -/
def figure1Expected (s n : ℕ) : ℕ :=
  if 4 ≤ n then (figure1Row s).getD (n - 4) 0 else 0

/-- Definitional unfolding of `figure1Expected`. -/
lemma figure1Expected_def (s n : ℕ) :
    figure1Expected s n = if 4 ≤ n then (figure1Row s).getD (n - 4) 0 else 0 := rfl

/-- Combinatorial verification of all 128 cells of `figure1Expected`. -/
theorem freeSumMaximalIdealHDepth_figure1 :
    ∀ s ∈ ({0, 1, 2, 3, 4, 5, 6, 100} : Finset ℕ), ∀ n ∈ Finset.Icc 4 19,
      freeSumMaximalIdealHDepth n s = figure1Expected s n := by
  intro s hs n hn; fin_cases hs <;> revert n hn <;> decide

/-- Over any field `K`, every entry `(s, n)` with `s ∈ {0, 1, 2, 3, 4, 5, 6, 100}` and
`4 ≤ n ≤ 19` agrees with `zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s)`. -/
theorem zHilbertDepth_freeSumMaximalIdeal_figure1 {K : Type*} [Field K] :
    ∀ s ∈ ({0, 1, 2, 3, 4, 5, 6, 100} : Finset ℕ), ∀ n ∈ Finset.Icc 4 19,
      zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s) = (figure1Expected s n : ℕ∞) := by
  intro s hs n hn
  rw [zHilbertDepth_freeSumMaximalIdeal_eq K (by have := (Finset.mem_Icc.mp hn).1; omega) s,
    freeSumMaximalIdealHDepth_figure1 s hs n hn]

/-- Over any field `K`, `hdepthAlg` evaluated on the Hilbert–Serre numerator of
`freeSumMaximalIdealZPiece K n s` and `n` reproduces all 128 entries of `figure1Expected`. -/
theorem hdepthAlg_freeSumMaximalIdeal_figure1 (K : Type*) [Field K] :
    ∀ s ∈ ({0, 1, 2, 3, 4, 5, 6, 100} : Finset ℕ), ∀ n ∈ Finset.Icc 4 19,
      hdepthAlg (hilbertSerreNumerator K (Fin n) (freeSumMaximalIdealZPiece K n s)) n =
        figure1Expected s n := by
  intro s hs n hn
  rw [hdepthAlg_freeSumMaximalIdeal_eq K (by have := (Finset.mem_Icc.mp hn).1; omega) s,
    freeSumMaximalIdealHDepth_figure1 s hs n hn]

/-! ### 4. Concrete gap witnesses, monotonicity, unbounded gaps, and direct-sum inequality -/

private lemma zHilbertDepth_prod_self_coordVarIdeal_of_figure1 (K : Type*) [Field K] {n : ℕ}
    (hn : n ∈ Finset.Icc 4 19) :
    zHilbertDepth (Fin n) (prodZGradedPiece (zGradedPiece K (Fin n))
        (submoduleZGradedPiece (zGradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n))))) = (figure1Expected 1 n : ℕ∞) ∧
      zHilbertDepth (Fin n) (submoduleZGradedPiece (zGradedPiece K (Fin n))
        (coordVarIdeal K (Set.univ : Set (Fin n)))) = (figure1Expected 0 n : ℕ∞) := by
  rw [← zHilbertDepth_freeSumMaximalIdeal_one, ← zHilbertDepth_freeSumMaximalIdeal_zero]
  exact ⟨zHilbertDepth_freeSumMaximalIdeal_figure1 1 (by decide) n hn,
    zHilbertDepth_freeSumMaximalIdeal_figure1 0 (by decide) n hn⟩

/-- At `n = 6` over any field `K`, $\mathrm{hdepth}_1(R \oplus \mathfrak{m}) = 4 > 3 =
\mathrm{hdepth}_1(\mathfrak{m})$. -/
theorem zHilbertDepth_prod_self_coordVarIdeal_fin_six (K : Type*) [Field K] :
    zHilbertDepth (Fin 6) (prodZGradedPiece (zGradedPiece K (Fin 6))
        (submoduleZGradedPiece (zGradedPiece K (Fin 6))
          (coordVarIdeal K (Set.univ : Set (Fin 6))))) = 4 ∧
      zHilbertDepth (Fin 6) (submoduleZGradedPiece (zGradedPiece K (Fin 6))
        (coordVarIdeal K (Set.univ : Set (Fin 6)))) = 3 ∧
      zHilbertDepth (Fin 6) (submoduleZGradedPiece (zGradedPiece K (Fin 6))
        (coordVarIdeal K (Set.univ : Set (Fin 6)))) <
      zHilbertDepth (Fin 6) (prodZGradedPiece (zGradedPiece K (Fin 6))
        (submoduleZGradedPiece (zGradedPiece K (Fin 6))
          (coordVarIdeal K (Set.univ : Set (Fin 6))))) := by
  obtain ⟨h1, h0⟩ := zHilbertDepth_prod_self_coordVarIdeal_of_figure1 K (n := 6) (by decide)
  rw [show figure1Expected 1 6 = 4 by decide] at h1
  rw [show figure1Expected 0 6 = 3 by decide] at h0
  exact ⟨h1, h0, h0 ▸ h1 ▸ by decide⟩

/-- At `n = 18` over any field `K`, $\mathrm{hdepth}_1(R \oplus \mathfrak{m}) = 11$ and
$\mathrm{hdepth}_1(\mathfrak{m}) = 9$, so the difference is `2 > 1`. -/
theorem zHilbertDepth_prod_self_coordVarIdeal_fin_eighteen (K : Type*) [Field K] :
    zHilbertDepth (Fin 18) (prodZGradedPiece (zGradedPiece K (Fin 18))
        (submoduleZGradedPiece (zGradedPiece K (Fin 18))
          (coordVarIdeal K (Set.univ : Set (Fin 18))))) = 11 ∧
      zHilbertDepth (Fin 18) (submoduleZGradedPiece (zGradedPiece K (Fin 18))
        (coordVarIdeal K (Set.univ : Set (Fin 18)))) = 9 ∧
      zHilbertDepth (Fin 18) (submoduleZGradedPiece (zGradedPiece K (Fin 18))
        (coordVarIdeal K (Set.univ : Set (Fin 18)))) + 1 <
      zHilbertDepth (Fin 18) (prodZGradedPiece (zGradedPiece K (Fin 18))
        (submoduleZGradedPiece (zGradedPiece K (Fin 18))
          (coordVarIdeal K (Set.univ : Set (Fin 18))))) := by
  obtain ⟨h1, h0⟩ := zHilbertDepth_prod_self_coordVarIdeal_of_figure1 K (n := 18) (by decide)
  rw [show figure1Expected 1 18 = 11 by decide] at h1
  rw [show figure1Expected 0 18 = 9 by decide] at h0
  exact ⟨h1, h0, h0 ▸ h1 ▸ by decide⟩

/-- At `n = 19` and `s = 100` over any field `K`,
$\mathrm{hdepth}_1(R^{100} \oplus \mathfrak{m}) = 15$ and $\mathrm{hdepth}_1(\mathfrak{m}) = 10$,
giving gap `5`. -/
theorem zHilbertDepth_freeSumMaximalIdeal_fin_nineteen_hundred (K : Type*) [Field K] :
    zHilbertDepth (Fin 19) (freeSumMaximalIdealZPiece K 19 100) = 15 ∧
      zHilbertDepth (Fin 19) (submoduleZGradedPiece (zGradedPiece K (Fin 19))
        (coordVarIdeal K (Set.univ : Set (Fin 19)))) = 10 ∧
      zHilbertDepth (Fin 19) (submoduleZGradedPiece (zGradedPiece K (Fin 19))
        (coordVarIdeal K (Set.univ : Set (Fin 19)))) + 5 =
      zHilbertDepth (Fin 19) (freeSumMaximalIdealZPiece K 19 100) := by
  have h100 := zHilbertDepth_freeSumMaximalIdeal_figure1 (K := K) 100 (by decide) 19 (by decide)
  have h0 := (zHilbertDepth_prod_self_coordVarIdeal_of_figure1 K (n := 19) (by decide)).2
  rw [show figure1Expected 100 19 = 15 by decide] at h100
  rw [show figure1Expected 0 19 = 10 by decide] at h0
  exact ⟨h100, h0, h0 ▸ h100 ▸ by norm_num⟩

/-- Monotonicity of `freeSumMaximalIdealHDepth` in `s`. -/
theorem freeSumMaximalIdealHDepth_mono_right {n s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    freeSumMaximalIdealHDepth n s₁ ≤ freeSumMaximalIdealHDepth n s₂ := by
  rw [freeSumMaximalIdealHDepth_def, freeSumMaximalIdealHDepth_def]
  split_ifs
  · exact le_rfl
  · refine Nat.findGreatest_mono (fun e he ↦ ?_) le_rfl
    rw [freeSumMaximalIdealCond_eq_true_iff] at he ⊢
    intro m hm
    exact (he m hm).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.add_le_add_right hs 1) (Nat.cast_nonneg _))

/-- Monotonicity of `zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s)` in `s`. -/
theorem zHilbertDepth_freeSumMaximalIdeal_mono_right {K : Type*} [Field K] {n s₁ s₂ : ℕ}
    (hn : 1 ≤ n) (hs : s₁ ≤ s₂) :
    zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s₁) ≤
      zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s₂) := by
  rw [zHilbertDepth_freeSumMaximalIdeal_eq K hn s₁, zHilbertDepth_freeSumMaximalIdeal_eq K hn s₂,
    Nat.cast_le]
  exact freeSumMaximalIdealHDepth_mono_right hs

/-- Monotonicity of `freeSumMaximalIdealHDepth` in `n` for `1 ≤ n₁ ≤ n₂`. -/
theorem freeSumMaximalIdealHDepth_mono_left {n₁ n₂ s : ℕ} (hn₁ : 1 ≤ n₁) (hn : n₁ ≤ n₂) :
    freeSumMaximalIdealHDepth n₁ s ≤ freeSumMaximalIdealHDepth n₂ s := by
  by_cases hn1 : n₁ = 1
  · subst hn1; rw [freeSumMaximalIdealHDepth_one]
    by_cases hn2 : n₂ = 1
    · subst hn2; simp
    · refine le_freeSumMaximalIdealHDepth_of_cond (by omega) s (by omega) ?_
      rw [freeSumMaximalIdealCond_eq_true_iff]; intro m hm
      have hm' : m = 0 ∨ m = 1 := by rw [Finset.mem_range] at hm; omega
      rcases hm' with rfl | rfl
      · simp only [pow_zero, Nat.cast_one, zero_add, Nat.choose_self, mul_one]
        exact_mod_cast Nat.succ_pos s
      · simp only [pow_one, Nat.choose_self, Nat.cast_one, mul_one]
        have hR : (0 : ℤ) ≤
            ((s + 1 : ℕ) : ℤ) * (Nat.choose (1 + (n₂ - 1 - 1)) (n₂ - 1 - 1) : ℤ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        omega
  · rw [freeSumMaximalIdealHDepth_def, freeSumMaximalIdealHDepth_def,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    refine Nat.findGreatest_mono (fun e he ↦ ?_) (Nat.sub_le_sub_right hn 1)
    rw [freeSumMaximalIdealCond_eq_true_iff] at he ⊢; intro m hm
    refine (he m hm).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [← Nat.choose_symm_add (a := m) (b := n₁ - e - 1),
      ← Nat.choose_symm_add (a := m) (b := n₂ - e - 1)]
    exact_mod_cast Nat.choose_le_choose m
      (Nat.add_le_add_left (by omega : n₁ - e - 1 ≤ n₂ - e - 1) m)

/-- Monotonicity of `zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s)` in `n`. -/
theorem zHilbertDepth_freeSumMaximalIdeal_mono_left {K : Type*} [Field K] {n₁ n₂ s : ℕ}
    (hn₁ : 1 ≤ n₁) (hn : n₁ ≤ n₂) :
    zHilbertDepth (Fin n₁) (freeSumMaximalIdealZPiece K n₁ s) ≤
      zHilbertDepth (Fin n₂) (freeSumMaximalIdealZPiece K n₂ s) := by
  rw [zHilbertDepth_freeSumMaximalIdeal_eq K hn₁ s,
    zHilbertDepth_freeSumMaximalIdeal_eq K (hn₁.trans hn) s, Nat.cast_le]
  exact freeSumMaximalIdealHDepth_mono_left hn₁ hn

/-- For fixed `n`, the difference `freeSumMaximalIdealHDepth n s - (n + 1) / 2` is monotonically
nondecreasing in `s`. -/
theorem freeSumMaximalIdealHDepth_gap_mono_right {n s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    freeSumMaximalIdealHDepth n s₁ - (n + 1) / 2 ≤
      freeSumMaximalIdealHDepth n s₂ - (n + 1) / 2 :=
  Nat.sub_le_sub_right (freeSumMaximalIdealHDepth_mono_right hs) _

/-- Parity step in `n`: while `freeSumMaximalIdealHDepth n s` is nondecreasing in `n`, the gap
`freeSumMaximalIdealHDepth n s - (n + 1) / 2` drops by `1` at odd-parity steps such as
`(s = 1, n = 6 → 7)` and `(s = 100, n = 16 → 17)`. -/
theorem not_mono_freeSumMaximalIdeal_gap_left :
    freeSumMaximalIdealHDepth 7 1 - (7 + 1) / 2 <
      freeSumMaximalIdealHDepth 6 1 - (6 + 1) / 2 ∧
    freeSumMaximalIdealHDepth 17 100 - (17 + 1) / 2 <
      freeSumMaximalIdealHDepth 16 100 - (16 + 1) / 2 := by
  decide

/-- For `2 ≤ n` and `2 ^ (n - 1) ≤ s + 1`, `freeSumMaximalIdealHDepth n s = n - 1`. -/
theorem freeSumMaximalIdealHDepth_eq_sub_one_of_two_pow_le {n s : ℕ} (hn : 2 ≤ n)
    (hs : 2 ^ (n - 1) ≤ s + 1) : freeSumMaximalIdealHDepth n s = n - 1 := by
  refine le_antisymm (freeSumMaximalIdealHDepth_le_sub_one hn s)
    (le_freeSumMaximalIdealHDepth_of_cond hn s le_rfl ?_)
  rw [freeSumMaximalIdealCond_eq_true_iff]; intro m hm
  have hm_lt : m < n := by rw [Finset.mem_range] at hm; omega
  rw [show n - (n - 1) - 1 = 0 by omega, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hch_le : Nat.choose (n - 1) m ≤ 2 ^ (n - 1) := by
    rw [← Nat.sum_range_choose (n - 1)]
    exact Finset.single_le_sum (f := fun k ↦ Nat.choose (n - 1) k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hpow : (-1 : ℤ) ^ m * (Nat.choose (n - 1) m : ℤ) ≤ (Nat.choose (n - 1) m : ℤ) := by
    have h1 : (-1 : ℤ) ^ m ≤ 1 := by
      rcases neg_one_pow_eq_or ℤ m with h | h <;> [rw [h]; (rw [h]; decide)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) h1
  exact hpow.trans (Nat.cast_le.mpr (hch_le.trans hs))

/-- The gap $\mathrm{hdepth}_1(R^s \oplus \mathfrak{m}) - \mathrm{hdepth}_1(\mathfrak{m})$ grows
unboundedly: for every `B : ℕ`, there exist `n ≥ 1` and `s : ℕ` achieving gap at least `B`. -/
theorem exists_freeSumMaximalIdeal_gap_ge (B : ℕ) :
    ∃ n s : ℕ, 1 ≤ n ∧ freeSumMaximalIdealHDepth n s - (n + 1) / 2 ≥ B ∧
      ∀ (K : Type*) [Field K], zHilbertDepth (Fin n) (submoduleZGradedPiece (zGradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n)))) + (B : ℕ∞) ≤
        zHilbertDepth (Fin n) (freeSumMaximalIdealZPiece K n s) := by
  have hn2 : 2 ≤ 2 * B + 2 := by omega
  have hpow : 2 ^ (2 * B + 2 - 1) ≤ 2 ^ (2 * B + 1) + 1 := by
    rw [show 2 * B + 2 - 1 = 2 * B + 1 by omega]; exact Nat.le_succ _
  refine ⟨2 * B + 2, 2 ^ (2 * B + 1), by omega, ?_, fun K _ ↦ ?_⟩
  · rw [freeSumMaximalIdealHDepth_eq_sub_one_of_two_pow_le hn2 hpow]; omega
  · have : Nonempty (Fin (2 * B + 2)) := ⟨⟨0, by omega⟩⟩
    rw [zHilbertDepth_coordVarIdeal_univ_eq, Fintype.card_fin,
      zHilbertDepth_freeSumMaximalIdeal_eq K (by omega),
      freeSumMaximalIdealHDepth_eq_sub_one_of_two_pow_le hn2 hpow, ← Nat.cast_add, Nat.cast_le]
    omega

private lemma finrank_quotient_coordVarIdeal_compl_singleton {K σ : Type*} [Field K]
    (i₀ : σ) (n : ℕ) :
    Module.finrank K (quotientZGradedPiece (zGradedPiece K σ)
      (coordVarIdeal K ({i₀}ᶜ : Set σ)) (n : ℤ)) = 1 := by
  classical
  let S := MvPolynomial σ K; let P : Ideal S := coordVarIdeal K ({i₀}ᶜ : Set σ)
  let π : S →ₐ[K] Polynomial K := MvPolynomial.aeval fun i ↦ if i = i₀ then Polynomial.X else 0
  have hP_le : P ≤ RingHom.ker π.toRingHom := by
    change coordVarIdeal K ({i₀}ᶜ : Set σ) ≤ RingHom.ker π.toRingHom
    rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩
    have hne : i ≠ i₀ := hi
    change π (X i) = 0; rw [MvPolynomial.aeval_X, ite_eq_right hne]
  let g : S ⧸ P := Submodule.Quotient.mk (X i₀ ^ n)
  have hg_ne : g ≠ 0 := fun h0 ↦ pow_ne_zero n Polynomial.X_ne_zero <| by
    have hker : π (X i₀ ^ n) = 0 := hP_le ((Submodule.Quotient.mk_eq_zero P).mp h0)
    rwa [map_pow, MvPolynomial.aeval_X, ite_eq_left rfl] at hker
  have hpow : (X i₀ : S) ^ n = monomial (Finsupp.single i₀ n) (1 : K) := by
    rw [X, monomial_pow, Finsupp.smul_single, smul_eq_mul, mul_one, one_pow]
  have hspan : quotientZGradedPiece (zGradedPiece K σ) P (n : ℤ) = Submodule.span K {g} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ?_)
    · rintro _ ⟨p, hp, rfl⟩
      let c : K := p.coeff (Finsupp.single i₀ n)
      have hdiff_mem : p - C c * X i₀ ^ n ∈ P := by
        change p - C c * X i₀ ^ n ∈ coordVarIdeal K ({i₀}ᶜ : Set σ)
        rw [mem_coordVarIdeal_iff]; intro β hβ
        have hmon : C c * X i₀ ^ n = monomial (Finsupp.single i₀ n) c := by
          rw [hpow, C_mul_monomial, mul_one]
        have hne_single : β ≠ Finsupp.single i₀ n := fun heq ↦ by
          subst heq
          rw [mem_support_iff, coeff_sub, hmon, coeff_monomial, ite_eq_left rfl, sub_self] at hβ
          exact hβ rfl
        have hp_coeff : p.coeff β ≠ 0 := by
          rwa [mem_support_iff, coeff_sub, hmon, coeff_monomial,
            ite_eq_right hne_single.symm, sub_zero] at hβ
        have hdeg := mem_zGradedPiece_iff.mp hp hp_coeff
        by_contra! hall
        have hβ_eq : β = Finsupp.single i₀ (β i₀) := Finsupp.ext fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; rw [Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne hj]; exact hall j hj
        have hsum : (β.sum fun _ k ↦ (k : ℤ)) = (β i₀ : ℤ) := by
          conv_lhs => rw [hβ_eq, Finsupp.sum_single_index rfl]
        rw [hsum] at hdeg; exact hne_single (show β i₀ = n by omega ▸ hβ_eq)
      have hmk_eq : (P.mkQ.restrictScalars K) p = c • g := by
        change (Submodule.Quotient.mk p : S ⧸ P) = c • Submodule.Quotient.mk (X i₀ ^ n)
        symm
        rw [← Submodule.Quotient.mk_smul, ← algebraMap_smul (MvPolynomial σ K) c, smul_eq_mul,
          algebraMap_eq, Submodule.Quotient.eq]
        simpa [sub_eq_add_neg] using P.neg_mem hdiff_mem
      rw [hmk_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton g))
    · refine mk_mem_quotientZGradedPiece P ?_
      have htot : totalIntDegree (natToIntMultigrade (Finsupp.single i₀ n)) = (n : ℤ) := by
        rw [natToIntMultigrade_single, totalIntDegree_single]
      exact hpow ▸ htot ▸ monomial_mem_zGradedPiece (σ := σ) (Finsupp.single i₀ n) (1 : K)
  rw [hspan]; exact finrank_span_singleton hg_ne

private lemma zHilbertPowerSeries_quotient_coordVarIdeal_compl_singleton {K σ : Type*}
    [Field K] (i₀ : σ) :
    zHilbertPowerSeries K (quotientZGradedPiece (zGradedPiece K σ)
      (coordVarIdeal K ({i₀}ᶜ : Set σ))) = PowerSeries.mk 1 := by
  ext n; rw [coeff_zHilbertPowerSeries, PowerSeries.coeff_mk, Pi.one_apply,
    finrank_quotient_coordVarIdeal_compl_singleton i₀ n, Nat.cast_one]

/-- Abstract direct-sum strict inequality: over any field `K` and finite nonempty variable set
`σ`, there exist finitely generated $\mathbb{Z}$-graded `MvPolynomial σ K`-modules `(M₁, ℳ₁)`
and `(M₂, ℳ₂)` such that
`max (zHilbertDepth σ ℳ₁) (zHilbertDepth σ ℳ₂) < zHilbertDepth σ (prodZGradedPiece ℳ₁ ℳ₂)`. -/
theorem exists_zHilbertDepth_prod_gt_max.{u, v} (K : Type u) (σ : Type v) [Field K] [Finite σ]
    [Nonempty σ] :
    ∃ (M₁ : Type (max u v)) (M₂ : Type (max u v))
      (_ : AddCommGroup M₁) (_ : Module K M₁) (_ : Module (MvPolynomial σ K) M₁)
      (_ : IsScalarTower K (MvPolynomial σ K) M₁) (_ : Module.Finite (MvPolynomial σ K) M₁)
      (_ : AddCommGroup M₂) (_ : Module K M₂) (_ : Module (MvPolynomial σ K) M₂)
      (_ : IsScalarTower K (MvPolynomial σ K) M₂) (_ : Module.Finite (MvPolynomial σ K) M₂)
      (ℳ₁ : ℤ → Submodule K M₁) (ℳ₂ : ℤ → Submodule K M₂)
      (_ : DirectSum.Decomposition ℳ₁) (_ : SetLike.GradedSMul (zGradedPiece K σ) ℳ₁)
      (_ : DirectSum.Decomposition ℳ₂) (_ : SetLike.GradedSMul (zGradedPiece K σ) ℳ₂),
      max (zHilbertDepth σ ℳ₁) (zHilbertDepth σ ℳ₂) <
        zHilbertDepth σ (prodZGradedPiece ℳ₁ ℳ₂) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  let S := MvPolynomial σ K; let P : Ideal S := coordVarIdeal K ({i₀}ᶜ : Set σ)
  let 𝔪 : Ideal S := coordVarIdeal K (Set.univ : Set σ)
  let M₁ := (S ⧸ P) × (S ⧸ 𝔪); let M₂ := S ⧸ 𝔪
  let 𝒬P := quotientZGradedPiece (zGradedPiece K σ) P
  let 𝒬𝔪 := quotientZGradedPiece (zGradedPiece K σ) 𝔪
  let ℳ₁ : ℤ → Submodule K M₁ := prodZGradedPiece (shiftZGradedPiece 𝒬P ((2 : ℕ) : ℤ)) 𝒬𝔪
  let ℳ₂ : ℤ → Submodule K M₂ := shiftZGradedPiece 𝒬𝔪 ((1 : ℕ) : ℤ)
  let _ : DirectSum.Decomposition 𝒬P :=
    quotientZDecomposition (isMonomialIdeal_coordVarIdeal K _).isHomogeneous_zGradedPiece
  let _ : DirectSum.Decomposition 𝒬𝔪 :=
    quotientZDecomposition (isMonomialIdeal_coordVarIdeal K _).isHomogeneous_zGradedPiece
  let _ : DirectSum.Decomposition (shiftZGradedPiece 𝒬P ((2 : ℕ) : ℤ)) :=
    shiftZDecomposition 𝒬P ((2 : ℕ) : ℤ)
  let _ : DirectSum.Decomposition ℳ₁ := prodZDecomposition _ 𝒬𝔪
  let _ : DirectSum.Decomposition ℳ₂ := shiftZDecomposition 𝒬𝔪 ((1 : ℕ) : ℤ)
  let _ : DirectSum.Decomposition (prodZGradedPiece ℳ₁ ℳ₂) := prodZDecomposition ℳ₁ ℳ₂
  have h𝒬P_neg : ∀ d < 0, 𝒬P d = ⊥ := fun d hd ↦ by
    dsimp only [𝒬P]; rw [quotientZGradedPiece_apply, zGradedPiece_of_neg hd, Submodule.map_bot]
  have h𝒬𝔪_neg : ∀ d < 0, 𝒬𝔪 d = ⊥ := fun d hd ↦ by
    dsimp only [𝒬𝔪]; rw [quotientZGradedPiece_apply, zGradedPiece_of_neg hd, Submodule.map_bot]
  have hℳ₁_neg : ∀ d < 0, ℳ₁ d = ⊥ := fun d hd ↦ by
    dsimp only [ℳ₁]; rw [prodZGradedPiece_apply, shiftZGradedPiece_apply,
      h𝒬P_neg (d - ((2 : ℕ) : ℤ)) (by omega), h𝒬𝔪_neg d hd, Submodule.prod_bot]
  have hℳ₂_neg : ∀ d < 0, ℳ₂ d = ⊥ := fun d hd ↦ by
    dsimp only [ℳ₂]; rw [shiftZGradedPiece_apply, h𝒬𝔪_neg (d - ((1 : ℕ) : ℤ)) (by omega)]
  have hprod_neg : ∀ d < 0, prodZGradedPiece ℳ₁ ℳ₂ d = ⊥ := fun d hd ↦ by
    rw [prodZGradedPiece_apply, hℳ₁_neg d hd, hℳ₂_neg d hd, Submodule.prod_bot]
  have hHP1 : zHilbertPowerSeries K ℳ₁ = PowerSeries.X ^ 2 * PowerSeries.mk 1 + 1 := by
    change zHilbertPowerSeries K (prodZGradedPiece (shiftZGradedPiece 𝒬P ((2 : ℕ) : ℤ)) 𝒬𝔪) = _
    rw [zHilbertPowerSeries_prodZGradedPiece,
      zHilbertPowerSeries_shiftZGradedPiece_natCast h𝒬P_neg (a := 2),
      zHilbertPowerSeries_quotient_coordVarIdeal_compl_singleton i₀,
      zHilbertPowerSeries_quotient_coordVarIdeal_univ]
  have hHP2 : zHilbertPowerSeries K ℳ₂ = PowerSeries.X := by
    change zHilbertPowerSeries K (shiftZGradedPiece 𝒬𝔪 ((1 : ℕ) : ℤ)) = _
    rw [zHilbertPowerSeries_shiftZGradedPiece_natCast h𝒬𝔪_neg (a := 1),
      zHilbertPowerSeries_quotient_coordVarIdeal_univ, pow_one, mul_one]
  let _ : ∀ n : ℕ, Module.Finite K (ℳ₁ n) := fun n ↦
    Module.Finite.equiv ((shiftZGradedPiece 𝒬P ((2 : ℕ) : ℤ) n).prodEquiv (𝒬𝔪 n)).symm
  have hhd1 : zHilbertDepth σ ℳ₁ = 0 := by
    rw [zHilbertDepth_eq_sSup_powerSeries σ hℳ₁_neg]; refine le_antisymm (sSup_le ?_) bot_le
    rintro _ ⟨e, rfl, he⟩; by_contra! hgt
    have h1_nn := hasNonnegCoeffs_one_sub_X_pow_mul_of_le (Nat.cast_lt.mp hgt) he
    rw [pow_one, hHP1, mul_add, mul_one, ← mul_assoc, mul_comm (1 - PowerSeries.X), mul_assoc,
      PowerSeries.one_sub_X_mul_mk_one, mul_one] at h1_nn
    have hc1 := h1_nn.coeff_nonneg 1
    rw [map_add, map_sub, PowerSeries.coeff_one, ite_eq_right (by decide), PowerSeries.coeff_X,
      ite_eq_left rfl, PowerSeries.coeff_X_pow, ite_eq_right (by decide)] at hc1
    omega
  have hhd2 : zHilbertDepth σ ℳ₂ = 0 := by
    dsimp only [ℳ₂]; rw [zHilbertDepth_shiftZGradedPiece, zHilbertDepth_quotient_coordVarIdeal_univ]
  have hhd_prod : (1 : ℕ∞) ≤ zHilbertDepth σ (prodZGradedPiece ℳ₁ ℳ₂) := by
    rw [zHilbertDepth_eq_sSup_powerSeries σ hprod_neg]; refine le_sSup ⟨1, rfl, ?_⟩
    have hid : ((1 - PowerSeries.X : PowerSeries ℤ) ^ 1) *
        zHilbertPowerSeries K (prodZGradedPiece ℳ₁ ℳ₂) = 1 := by
      rw [pow_one, zHilbertPowerSeries_prodZGradedPiece, hHP1, hHP2]
      calc (1 - PowerSeries.X : PowerSeries ℤ) *
            ((PowerSeries.X ^ 2 * PowerSeries.mk 1 + 1) + PowerSeries.X)
          = PowerSeries.X ^ 2 * ((1 - PowerSeries.X : PowerSeries ℤ) * PowerSeries.mk 1) +
              (1 - PowerSeries.X : PowerSeries ℤ) * (1 + PowerSeries.X) := by ring
        _ = 1 := by rw [PowerSeries.one_sub_X_mul_mk_one]; ring
    rw [hid]; exact PowerSeries.hasNonnegCoeffs_one
  refine ⟨M₁, M₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ℳ₁, ℳ₂,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [hhd1, hhd2, max_self]; exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hhd_prod

/-! ### 5. Herzog's question for small `n` -/

/-- **Lemma (conditional equivalence for Herzog's question).** Over any field `K` and any `n : ℕ`,
if $\mathrm{hdepth}_1(\mathfrak{m}) = \mathrm{hdepth}_1(R \oplus \mathfrak{m})$, then
$\mathrm{sdepth}(\mathfrak{m}) = \mathrm{sdepth}(R \oplus \mathfrak{m})$. -/
theorem stanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq {K : Type*} [Field K] (n : ℕ)
    (h : zHilbertDepth (Fin n) (submoduleZGradedPiece (zGradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n)))) =
      zHilbertDepth (Fin n) (prodZGradedPiece (zGradedPiece K (Fin n))
          (submoduleZGradedPiece (zGradedPiece K (Fin n))
            (coordVarIdeal K (Set.univ : Set (Fin n)))))) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin n))
        (coordVarIdeal K (Set.univ : Set (Fin n)))) =
      stanleyDepth (prodMultigradedPiece (multigradedPiece K (Fin n))
        (submoduleMultigradedPiece (multigradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n))))) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hbot : coordVarIdeal K (Set.univ : Set (Fin 0)) = ⊥ := by
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set (Fin 0)), coordVarIdeal_empty]
    have : Subsingleton ↥(coordVarIdeal K (Set.univ : Set (Fin 0))) := by rw [hbot]; infer_instance
    have : Nontrivial (MvPolynomial (Fin 0) K × ↥(coordVarIdeal K (Set.univ : Set (Fin 0)))) :=
      ⟨⟨(1, 0), (0, 0), fun heq ↦ one_ne_zero (congrArg Prod.fst heq)⟩⟩
    have hlhs : zHilbertDepth (Fin 0) (submoduleZGradedPiece (zGradedPiece K (Fin 0))
        (coordVarIdeal K (Set.univ : Set (Fin 0)))) = ⊤ := zHilbertDepth_of_subsingleton (Fin 0) _
    have hrhs := zHilbertDepth_le_card (Fin 0) (prodZGradedPiece (zGradedPiece K (Fin 0))
      (submoduleZGradedPiece (zGradedPiece K (Fin 0)) (coordVarIdeal K (Set.univ : Set (Fin 0)))))
    rw [hlhs] at h; rw [← h, Fintype.card_fin, Nat.cast_zero] at hrhs
    exact not_top_lt (lt_of_le_of_lt hrhs (by decide : (0 : ℕ∞) < ⊤))
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin n))
    let 𝔐 := submoduleMultigradedPiece (multigradedPiece K (Fin n)) 𝔪
    let ℳprod := prodMultigradedPiece (multigradedPiece K (Fin n)) 𝔐
    have h𝔪_hom : 𝔪.IsHomogeneous (multigradedPiece K (Fin n)) :=
      (isMonomialIdeal_coordVarIdeal K (Set.univ : Set (Fin n))).isHomogeneous_multigradedPiece
    let _ : DirectSum.Decomposition 𝔐 := submoduleDecomposition h𝔪_hom
    let _ : DirectSum.Decomposition ℳprod := prodDecomposition (multigradedPiece K (Fin n)) 𝔐
    refine le_antisymm stanleyDepth_coordVarIdeal_univ_le_prod_self ?_
    have hcoarse : coarsenMultigradedPiece ℳprod = prodZGradedPiece (zGradedPiece K (Fin n))
        (submoduleZGradedPiece (zGradedPiece K (Fin n)) 𝔪) := by
      change coarsenMultigradedPiece (prodMultigradedPiece (multigradedPiece K (Fin n)) 𝔐) = _
      rw [coarsenMultigradedPiece_prodMultigradedPiece, coarsenMultigradedPiece_multigradedPiece,
        coarsenMultigradedPiece_submoduleMultigradedPiece h𝔪_hom,
        coarsenMultigradedPiece_multigradedPiece]
    calc stanleyDepth ℳprod
        ≤ multigradedHilbertDepth ℳprod := stanleyDepth_le_multigradedHilbertDepth ℳprod
      _ ≤ zHilbertDepth (Fin n) (coarsenMultigradedPiece ℳprod) :=
            multigradedHilbertDepth_le_zHilbertDepth_coarsen ℳprod
      _ = zHilbertDepth (Fin n) (submoduleZGradedPiece (zGradedPiece K (Fin n)) 𝔪) := by
            rw [hcoarse, h]
      _ = stanleyDepth 𝔐 := by
            rw [zHilbertDepth_coordVarIdeal_univ_eq, stanleyDepth_coordVarIdeal_univ_eq (K := K)]

/-- Retract-based Stanley depth (`multigradedRetractStanleyDepth`) version of the conditional
equivalence for Herzog's question. -/
theorem multigradedRetractStanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq {K : Type*}
    [Field K] (n : ℕ)
    (h : zHilbertDepth (Fin n) (submoduleZGradedPiece (zGradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n)))) =
      zHilbertDepth (Fin n) (prodZGradedPiece (zGradedPiece K (Fin n))
          (submoduleZGradedPiece (zGradedPiece K (Fin n))
            (coordVarIdeal K (Set.univ : Set (Fin n)))))) :
    multigradedRetractStanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin n))
        (coordVarIdeal K (Set.univ : Set (Fin n)))) =
      multigradedRetractStanleyDepth (prodMultigradedPiece (multigradedPiece K (Fin n))
        (submoduleMultigradedPiece (multigradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n))))) := by
  rw [multigradedRetractStanleyDepth_eq_stanleyDepth,
    multigradedRetractStanleyDepth_eq_stanleyDepth]
  exact stanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq n h

private lemma freeSumMaximalIdealHDepth_one_eq_half_of_mem :
    ∀ n ∈ ({1, 2, 3, 4, 5, 7, 9, 11} : Finset ℕ),
      freeSumMaximalIdealHDepth n 1 = (n + 1) / 2 := by decide

/-- **Proposition (positive answer to Herzog's question for small `n`).** Over any field `K`, for
every `n ∈ {1, 2, 3, 4, 5, 7, 9, 11}`, both `stanleyDepth` and `multigradedRetractStanleyDepth` of
$\mathfrak{m}$ equal those of $R \oplus \mathfrak{m}$, and both equal $\lceil n / 2 \rceil$. -/
theorem stanleyDepth_coordVarIdeal_eq_prod_of_mem {K : Type*} [Field K] {n : ℕ}
    (hn : n ∈ ({1, 2, 3, 4, 5, 7, 9, 11} : Finset ℕ)) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin n))
        (coordVarIdeal K (Set.univ : Set (Fin n)))) =
      stanleyDepth (prodMultigradedPiece (multigradedPiece K (Fin n))
        (submoduleMultigradedPiece (multigradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n))))) ∧
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin n))
        (coordVarIdeal K (Set.univ : Set (Fin n)))) = (((n + 1) / 2 : ℕ) : ℕ∞) ∧
    multigradedRetractStanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin n))
        (coordVarIdeal K (Set.univ : Set (Fin n)))) =
      multigradedRetractStanleyDepth (prodMultigradedPiece (multigradedPiece K (Fin n))
        (submoduleMultigradedPiece (multigradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n))))) ∧
    multigradedRetractStanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin n))
        (coordVarIdeal K (Set.univ : Set (Fin n)))) = (((n + 1) / 2 : ℕ) : ℕ∞) := by
  have hn1 : 1 ≤ n := by fin_cases hn <;> decide
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hhd_eq : zHilbertDepth (Fin n) (submoduleZGradedPiece (zGradedPiece K (Fin n))
        (coordVarIdeal K (Set.univ : Set (Fin n)))) =
      zHilbertDepth (Fin n) (prodZGradedPiece (zGradedPiece K (Fin n))
        (submoduleZGradedPiece (zGradedPiece K (Fin n))
          (coordVarIdeal K (Set.univ : Set (Fin n))))) := by
    rw [← zHilbertDepth_freeSumMaximalIdeal_zero, ← zHilbertDepth_freeSumMaximalIdeal_one,
      zHilbertDepth_freeSumMaximalIdeal_eq K hn1 0, zHilbertDepth_freeSumMaximalIdeal_eq K hn1 1,
      freeSumMaximalIdealHDepth_zero hn1, freeSumMaximalIdealHDepth_one_eq_half_of_mem n hn]
  have hs_val : stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin n))
      (coordVarIdeal K (Set.univ : Set (Fin n)))) = (((n + 1) / 2 : ℕ) : ℕ∞) := by
    rw [stanleyDepth_coordVarIdeal_univ_eq, Fintype.card_fin]
  refine ⟨stanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq n hhd_eq, hs_val,
    multigradedRetractStanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq n hhd_eq, ?_⟩
  rwa [multigradedRetractStanleyDepth_eq_stanleyDepth]

end Papers.arxiv_1307_6084
