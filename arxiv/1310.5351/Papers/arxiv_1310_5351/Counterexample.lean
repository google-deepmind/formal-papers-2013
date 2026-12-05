module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Papers.arxiv_1310_5351.Defs
public import Papers.arxiv_1310_5351.LeviAndEntropy
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic

import PaperLib.Analysis.Matrix.TransientGrowth.Basic
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Concrete $2 \times 2$ Counterexample System for Proposition 1 (`prop:P1`)

Constructs the concrete $2$-mode Hurwitz-stable switched system `ceA` on $\mathbb{R}^2$ generating
all of $\mathfrak{gl}_2(\mathbb{R})$, proves its Levi–Malcev splitting
$\mathfrak{gl}_2(\mathbb{R}) = \mathbb{R} I_2 \oplus \mathfrak{sl}_2(\mathbb{R})$ with
$\bar{\lambda}_p^{\mathfrak{m}} = -1/10$, proves vanishing topological entropy on
$\overline{B(0, 1)}$ (under constant switching) and on $\{0\} \subseteq \overline{B(0, 1)}$
(under every admissible switching), and establishes that `ceA` is not globally uniformly
exponentially stable via an explicit period-$2$ switching trajectory.

## Main declarations

- `Papers.arxiv_1310_5351.ceAm`, `Papers.arxiv_1310_5351.ceAh`,
  `Papers.arxiv_1310_5351.ceA`, `Papers.arxiv_1310_5351.ceA_isHurwitzStable`,
  `Papers.arxiv_1310_5351.ceA_mode_ne`,
  `Papers.arxiv_1310_5351.generatedLieAlgebra_ceA_eq_top`,
  `Papers.arxiv_1310_5351.ceA_isLeviMalcevDecomp`,
  `Papers.arxiv_1310_5351.ceA_radical_nontrivial`,
  `Papers.arxiv_1310_5351.ceA_semisimple_nontrivial`,
  `Papers.arxiv_1310_5351.spectralAbscissa_ceAm`.
- `Papers.arxiv_1310_5351.ceUnitBall`,
  `Papers.arxiv_1310_5351.instChartedSpaceCeUnitBall`,
  `Papers.arxiv_1310_5351.ceUnitBall_isManifold`,
  `Papers.arxiv_1310_5351.ceUnitBall_isManifold_analytic`,
  `Papers.arxiv_1310_5351.ceUnitBall_contMDiff_subtypeVal`,
  `Papers.arxiv_1310_5351.ceUnitBall_isCompact`,
  `Papers.arxiv_1310_5351.zero_mem_ceUnitBall`, `Papers.arxiv_1310_5351.ceUnitBall_nonempty`,
  `Papers.arxiv_1310_5351.ceUnitBall_isConnected`,
  `Papers.arxiv_1310_5351.ceUnitBall_interior_nonempty`,
  `Papers.arxiv_1310_5351.topologicalEntropy_singleton_zero`,
  `Papers.arxiv_1310_5351.topologicalEntropy_ceA_const0_unitBall`.
- `Papers.arxiv_1310_5351.ceSwitch`,
  `Papers.arxiv_1310_5351.isAdmissibleSwitching_ceSwitch`,
  `Papers.arxiv_1310_5351.evolOp_ceA_ceSwitch_two_mul`,
  `Papers.arxiv_1310_5351.not_isGUES_ceA`.

## Source correspondence

Supports the refutation of Proposition 1 (`prop:P1`, `Eq3.1`–`Eq3.5`, `main.tex:242-274`) of
`main.tex` (`arXiv:1310.5351`).
-/

public section

namespace Papers.arxiv_1310_5351

open Filter MeasureTheory Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Matrix exponential helper for scalar + nilpotent matrices -/

section ExpHelpers

private lemma exp_smul_add_nilpotent (c t : ℝ) {N : Matrix (Fin 2) (Fin 2) ℝ} (hN : N ^ 2 = 0) :
    NormedSpace.exp (t • (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N)) =
      Real.exp (t * c) • (1 + t • N) := by
  have hsplit : t • (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N) =
      (t * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N := by
    rw [smul_add, smul_smul]
  have hcomm : Commute ((t * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (t • N) :=
    ((Commute.one_left N).smul_left (t * c)).smul_right t
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
  have hexp1 : NormedSpace.exp ((t * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp (t * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hdiag : (t * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal (fun _ ↦ t * c) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, Real.exp_eq_exp_ℝ]
  have hexpN : NormedSpace.exp (t • N) = 1 + t • N := by
    have hS2 : (t • N) ^ 2 = 0 := by simp [smul_pow, hN]
    have hSk : ∀ k : ℕ, 2 ≤ k → ((Nat.factorial k : ℝ)⁻¹) • (t • N) ^ k = 0 := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [pow_add, hS2, mul_zero, smul_zero]
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ hSk k (by
      simp only [Finset.mem_range, not_lt] at hk; exact hk)]
    simp [Finset.sum_range_succ]
  rw [hexp1, hexpN, smul_mul_assoc, one_mul]

end ExpHelpers

/-! ### 2. Concrete $2 \times 2$ Hurwitz-stable counterexample generating
$\mathfrak{gl}_2(\mathbb{R})$ -/

section CounterexampleSystem

/-- Radical summands $A_p^{\mathfrak{m}} = -\frac{1}{10} I_2$ for $p \in \{0, 1\}$. -/
noncomputable def ceAm : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ (-(1 / 10 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Semisimple summands $A_0^{\mathfrak{h}} = 3 E_{01}$, $A_1^{\mathfrak{h}} = -\frac{3}{2} E_{10}$
in $\mathfrak{sl}_2(\mathbb{R})$. -/
noncomputable def ceAh : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.single 0 1 3
  | 1 => Matrix.single 1 0 (-(3 / 2 : ℝ))

/-- Counterexample mode matrices $A_p = A_p^{\mathfrak{m}} + A_p^{\mathfrak{h}}$ for
$p \in \{0, 1\}$. -/
noncomputable def ceA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun p ↦ ceAm p + ceAh p

/-- Both modes of `ceA` are Hurwitz stable (`trace = -1/5 < 0`, `det = 1/100 > 0`). -/
theorem ceA_isHurwitzStable (p : Fin 2) : (ceA p).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  fin_cases p <;> simp [ceA, ceAm, ceAh, Matrix.det_fin_two]

/-- The Lie algebra generated by `{ceA 0, ceA 1}` is all of $\mathfrak{gl}_2(\mathbb{R})$. -/
theorem generatedLieAlgebra_ceA_eq_top : generatedLieAlgebra ceA = ⊤ := by
  rw [eq_top_iff]
  intro M _
  let 𝔤 := generatedLieAlgebra ceA
  have h0 : ceA 0 ∈ 𝔤 := mem_generatedLieAlgebra ceA 0
  have h1 : ceA 1 ∈ 𝔤 := mem_generatedLieAlgebra ceA 1
  let Hmat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.single 0 0 (1 : ℝ) - Matrix.single 1 1 (1 : ℝ)
  have hbracket01 : ⁅ceA 0, ceA 1⁆ = (-(9 / 2 : ℝ)) • Hmat := by
    ext i j
    rw [LieRing.of_associative_ring_bracket]
    fin_cases i <;> fin_cases j <;>
      simp [ceA, ceAm, ceAh, Hmat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH : Hmat ∈ 𝔤 := by
    have hmem := 𝔤.smul_mem (-(2 / 9 : ℝ)) (𝔤.lie_mem h0 h1)
    rw [hbracket01, smul_smul] at hmem
    simpa [show (-(2 / 9 : ℝ)) * (-(9 / 2 : ℝ)) = 1 by norm_num] using hmem
  have hE01_br : ⁅Hmat, ceA 0⁆ = Matrix.single (0 : Fin 2) 1 (6 : ℝ) := by
    ext i j
    rw [LieRing.of_associative_ring_bracket]
    fin_cases i <;> fin_cases j <;>
      simp [ceA, ceAm, ceAh, Hmat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hE01 : Matrix.single (0 : Fin 2) 1 (1 : ℝ) ∈ 𝔤 := by
    have hmem := 𝔤.smul_mem ((1 / 6 : ℝ)) (𝔤.lie_mem hH h0)
    rw [hE01_br, Matrix.smul_single, smul_eq_mul, show (1 / 6 : ℝ) * 6 = 1 by norm_num] at hmem
    exact hmem
  have hE10_br : ⁅Hmat, ceA 1⁆ = Matrix.single (1 : Fin 2) 0 (3 : ℝ) := by
    ext i j
    rw [LieRing.of_associative_ring_bracket]
    fin_cases i <;> fin_cases j <;>
      simp [ceA, ceAm, ceAh, Hmat, Matrix.mul_apply, Fin.sum_univ_two]
  have hE10 : Matrix.single (1 : Fin 2) 0 (1 : ℝ) ∈ 𝔤 := by
    have hmem := 𝔤.smul_mem ((1 / 3 : ℝ)) (𝔤.lie_mem hH h1)
    rw [hE10_br, Matrix.smul_single, smul_eq_mul, show (1 / 3 : ℝ) * 3 = 1 by norm_num] at hmem
    exact hmem
  have hOne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ 𝔤 := by
    have hsub : ceA 0 - (3 : ℝ) • Matrix.single (0 : Fin 2) 1 (1 : ℝ) =
        (-(1 / 10 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ceA, ceAm, ceAh]
    have hmem := 𝔤.smul_mem (-10 : ℝ) (hsub ▸ 𝔤.sub_mem h0 (𝔤.smul_mem 3 hE01))
    rw [smul_smul] at hmem
    simpa [show (-10 : ℝ) * (-(1 / 10 : ℝ)) = 1 by norm_num] using hmem
  have hE00 : Matrix.single (0 : Fin 2) 0 (1 : ℝ) ∈ 𝔤 := by
    have heq : (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + Hmat) =
        Matrix.single (0 : Fin 2) 0 (1 : ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Hmat]; norm_num
    exact heq ▸ 𝔤.smul_mem (1 / 2 : ℝ) (𝔤.add_mem hOne hH)
  have hE11 : Matrix.single (1 : Fin 2) 1 (1 : ℝ) ∈ 𝔤 := by
    have heq : (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Hmat) =
        Matrix.single (1 : Fin 2) 1 (1 : ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Hmat]; norm_num
    exact heq ▸ 𝔤.smul_mem (1 / 2 : ℝ) (𝔤.sub_mem hOne hH)
  have hM : M = M 0 0 • Matrix.single (0 : Fin 2) 0 (1 : ℝ) + M 0 1 • Matrix.single 0 1 1 +
      M 1 0 • Matrix.single 1 0 1 + M 1 1 • Matrix.single 1 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM]
  exact 𝔤.add_mem (𝔤.add_mem (𝔤.add_mem (𝔤.smul_mem _ hE00) (𝔤.smul_mem _ hE01))
    (𝔤.smul_mem _ hE10)) (𝔤.smul_mem _ hE11)

/-- Explicit Levi–Malcev decomposition of `ceA`: `ceAm p ∈ rad(gl₂(ℝ)) = ℝ·I₂` and
`ceAh p ∈ sl₂(ℝ)`. -/
theorem ceA_isLeviMalcevDecomp : IsLeviMalcevDecomp ceA ceAm ceAh := by
  let 𝔤 := generatedLieAlgebra ceA
  let e : 𝔤 ≃ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun x ↦ x.1
      invFun := fun M ↦ ⟨M, by
        change M ∈ generatedLieAlgebra ceA
        rw [generatedLieAlgebra_ceA_eq_top]
        exact LieSubalgebra.mem_top (R := ℝ) M⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  let h : LieSubalgebra ℝ 𝔤 := (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ).comap e.toLieHom
  let eh : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ h :=
    { toFun := fun z ↦ ⟨e.symm z.1, by
        change e (e.symm z.1) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ
        rw [e.apply_symm_apply]
        exact z.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  have _ : LieAlgebra.IsKilling ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := inferInstance
  have hkill : LieAlgebra.IsKilling ℝ h := LieAlgebra.isKilling_of_equiv eh
  have hss : LieAlgebra.IsSemisimple ℝ h := (LieAlgebra.isKilling_iff_isSemisimple ℝ h).mp hkill
  have hrad_iff : ∀ x : 𝔤, x ∈ LieAlgebra.radical ℝ 𝔤 ↔
      e x ∈ LieAlgebra.center ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    intro x
    constructor
    · intro hx
      let I : LieIdeal ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
        { carrier := e '' (LieAlgebra.radical ℝ 𝔤 : Set 𝔤)
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a + b, (LieAlgebra.radical ℝ 𝔤).add_mem ha hb, e.map_add a b⟩
          zero_mem' := ⟨0, (LieAlgebra.radical ℝ 𝔤).zero_mem, e.map_zero⟩
          smul_mem' := by
            rintro c _ ⟨a, ha, rfl⟩
            exact ⟨c • a, (LieAlgebra.radical ℝ 𝔤).smul_mem c ha, e.map_smul c a⟩
          lie_mem := by
            rintro M _ ⟨a, ha, rfl⟩
            refine ⟨⁅e.symm M, a⁆, (LieAlgebra.radical ℝ 𝔤).lie_mem ha, ?_⟩
            rw [e.map_lie, e.apply_symm_apply] }
      let eI : LieAlgebra.radical ℝ 𝔤 ≃ₗ⁅ℝ⁆ I :=
        { toFun := fun a ↦ ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩
          invFun := fun b ↦ ⟨e.symm b.1, by
            rcases b.2 with ⟨a, ha, hba⟩
            have : e.symm b.1 = a := by rw [← hba, e.symm_apply_apply]
            rwa [this]⟩
          left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (e.symm_apply_apply a)
          right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (e.apply_symm_apply b)
          map_add' := fun a b ↦ Subtype.ext (e.map_add a.1 b.1)
          map_smul' := fun c a ↦ Subtype.ext (e.map_smul c a.1)
          map_lie' := fun {a b} ↦ Subtype.ext (e.map_lie a.1 b.1) }
      have hsolv_I : LieAlgebra.IsSolvable I := by
        let _ : LieAlgebra.IsSolvable (LieAlgebra.radical ℝ 𝔤) := inferInstance
        exact (LieAlgebra.solvable_iff_equiv_solvable eI).mp inferInstance
      have hle :=
        (LieAlgebra.LieIdeal.solvable_iff_le_radical ℝ (Matrix (Fin 2) (Fin 2) ℝ) I).mp hsolv_I
      rw [TauCeti.radical_matrix_eq_center two_ne_zero] at hle
      exact hle ⟨x, hx, rfl⟩
    · intro hxc
      have hxc_g : x ∈ LieAlgebra.center ℝ 𝔤 := by
        rw [LieModule.mem_maxTrivSubmodule]
        rw [LieModule.mem_maxTrivSubmodule] at hxc
        intro y
        apply e.injective
        exact (e.map_lie y x).trans ((hxc (e y)).trans e.map_zero.symm)
      exact LieAlgebra.center_le_radical ℝ 𝔤 hxc_g
  have hcompl_gl : IsCompl (LieAlgebra.center ℝ (Matrix (Fin 2) (Fin 2) ℝ)).toSubmodule
      (LieAlgebra.derivedSeries ℝ (Matrix (Fin 2) (Fin 2) ℝ) 1).toSubmodule :=
    let _ : Invertible (Fintype.card (Fin 2) : ℝ) := invertibleOfNonzero (by norm_num)
    TauCeti.isCompl_center_derivedSeries_one_matrix ℝ (Fin 2)
  have hcompl : IsCompl (LieAlgebra.radical ℝ 𝔤).toSubmodule h.toSubmodule := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxR hxH
      have h1 : e x ∈ (LieAlgebra.center ℝ (Matrix (Fin 2) (Fin 2) ℝ)).toSubmodule :=
        (hrad_iff x).mp hxR
      have h2 : e x ∈ (LieAlgebra.derivedSeries ℝ (Matrix (Fin 2) (Fin 2) ℝ) 1).toSubmodule := by
        rw [LieSubmodule.mem_toSubmodule, ← LieIdeal.mem_toLieSubalgebra,
          TauCeti.derivedSeries_one_toLieSubalgebra_eq_sl ℝ (Fin 2)]
        exact hxH
      exact e.injective ((hcompl_gl.disjoint.le_bot ⟨h1, h2⟩).trans e.map_zero.symm)
    · rw [codisjoint_iff_le_sup]
      intro x _
      obtain ⟨z, w, hz, hw, hzw⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.mp hcompl_gl.codisjoint (e x)
      have hzR : e.symm z ∈ (LieAlgebra.radical ℝ 𝔤).toSubmodule := by
        rw [LieSubmodule.mem_toSubmodule, hrad_iff, e.apply_symm_apply]
        exact hz
      have hwH : e.symm w ∈ h.toSubmodule := by
        change e (e.symm w) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ
        rw [e.apply_symm_apply, ← TauCeti.derivedSeries_one_toLieSubalgebra_eq_sl ℝ (Fin 2),
          LieIdeal.mem_toLieSubalgebra]
        exact hw
      refine Submodule.mem_sup.mpr ⟨e.symm z, hzR, e.symm w, hwH, ?_⟩
      apply e.injective
      change e (e.symm z + e.symm w) = e x
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply, hzw]
  rw [isLeviMalcevDecomp_def]
  refine ⟨h, hss, hcompl, fun _ ↦ rfl, fun p ↦ ?_, fun p ↦ ?_⟩
  · refine ⟨⟨e.symm (ceAm p), (hrad_iff _).mpr ?_⟩, rfl⟩
    rw [e.apply_symm_apply]
    exact TauCeti.mem_center_matrix_iff.mpr ⟨-(1 / 10 : ℝ), rfl⟩
  · refine ⟨⟨e.symm (ceAh p), ?_⟩, rfl⟩
    change e (e.symm (ceAh p)) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ
    rw [e.apply_symm_apply, LieAlgebra.SpecialLinear.mem_sl_iff]
    fin_cases p <;> simp [ceAh]

/-- Spectral abscissa $\bar{\lambda}_p^{\mathfrak{m}} = -1/10$ for every mode `p` of `ceAm`. -/
theorem spectralAbscissa_ceAm (p : Fin 2) : (ceAm p).spectralAbscissa = -(1 / 10 : ℝ) := by
  have h := Matrix.spectralAbscissa_add_ofReal_smul_one
    (0 : Matrix (Fin 2) (Fin 2) ℝ) (-(1 / 10 : ℝ))
  simpa [ceAm, Matrix.spectralAbscissa_zero] using h

/-- The two modes of `ceA` are distinct (`ceA 0 ≠ ceA 1`). -/
theorem ceA_mode_ne : ceA 0 ≠ ceA 1 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
  simp [ceA, ceAm, ceAh] at h01

/-- The radical of `generatedLieAlgebra ceA` is nontrivial (contains $I_2 \neq 0$). -/
theorem ceA_radical_nontrivial :
    Nontrivial (LieAlgebra.radical ℝ (generatedLieAlgebra ceA)) := by
  let 𝔤 := generatedLieAlgebra ceA
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ 𝔤 := by
    dsimp only [𝔤]
    rw [generatedLieAlgebra_ceA_eq_top]
    exact LieSubalgebra.mem_top (R := ℝ) 1
  let z : 𝔤 := ⟨1, h1_mem⟩
  have hz_center : z ∈ LieAlgebra.center ℝ 𝔤 := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    apply Subtype.ext
    change ⁅(y : Matrix (Fin 2) (Fin 2) ℝ), (1 : Matrix (Fin 2) (Fin 2) ℝ)⁆ = 0
    rw [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self]
  have hz_ne : (⟨z, LieAlgebra.center_le_radical ℝ 𝔤 hz_center⟩ :
      LieAlgebra.radical ℝ 𝔤) ≠ 0 := by
    intro h0
    have hval := congrArg
      (fun w : LieAlgebra.radical ℝ 𝔤 ↦ ((w : 𝔤) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h0
    simp [z] at hval
  exact ⟨⟨⟨z, LieAlgebra.center_le_radical ℝ 𝔤 hz_center⟩, 0, hz_ne⟩⟩

/-- The Levi–Malcev decomposition of `ceA` has a nontrivial semisimple subalgebra `h`. -/
theorem ceA_semisimple_nontrivial :
    ∃ h : LieSubalgebra ℝ (generatedLieAlgebra ceA),
      LieAlgebra.IsSemisimple ℝ h ∧
      Nontrivial h ∧
      IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra ceA)).toSubmodule h.toSubmodule ∧
      (∀ p, ceA p = ceAm p + ceAh p) ∧
      (∀ p, ∃ x : LieAlgebra.radical ℝ (generatedLieAlgebra ceA),
        (x : Matrix (Fin 2) (Fin 2) ℝ) = ceAm p) ∧
      (∀ p, ∃ y : h, (y : Matrix (Fin 2) (Fin 2) ℝ) = ceAh p) := by
  rcases (isLeviMalcevDecomp_def ceA ceAm ceAh).mp ceA_isLeviMalcevDecomp with
    ⟨h, hss, hcomp, hadd, hm, hy⟩
  obtain ⟨y0, hy0⟩ := hy 0
  have hy0_ne : y0 ≠ 0 := by
    intro h0
    have hval := congrArg (fun y : h ↦ ((y : generatedLieAlgebra ceA) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1) h0
    rw [hy0] at hval
    simp [ceAh] at hval
  exact ⟨h, hss, ⟨⟨y0, 0, hy0_ne⟩⟩, hcomp, hadd, hm, hy⟩

end CounterexampleSystem

/-! ### 3. Compact $C^\infty$ manifold `ceUnitBall`, topological entropy, and growth -/

section RefutationMachinery

/-- Compact, connected $2$-dimensional $C^\infty$ (in fact analytic) manifold with boundary
$\mathscr{X} = \overline{B(0, 1)} \subset \mathbb{R}^2$, smoothly embedded in $\mathbb{R}^2$
and modelled on `EuclideanHalfSpace 2`. -/
@[expose] noncomputable def ceUnitBall : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

/-- Canonical half-space manifold chart structure on `ceUnitBall` from `TauCeti`. -/
noncomputable scoped instance instChartedSpaceCeUnitBall :
    ChartedSpace (EuclideanHalfSpace 2) ceUnitBall :=
  TauCeti.instChartedSpaceClosedBallEuclideanSpace

/-- `ceUnitBall` is even real-analytic (`C^ω`) as a manifold with boundary. -/
theorem ceUnitBall_isManifold_analytic : IsManifold (𝓡∂ 2) ω ceUnitBall :=
  TauCeti.instIsManifoldClosedBallEuclideanSpace

/-- `ceUnitBall` is a $C^\infty$ manifold with boundary modelled on `EuclideanHalfSpace 2`. -/
theorem ceUnitBall_isManifold : IsManifold (𝓡∂ 2) (∞ : ℕ∞ω) ceUnitBall :=
  let _ := ceUnitBall_isManifold_analytic
  inferInstance

/-- The canonical inclusion `ceUnitBall → EuclideanSpace ℝ (Fin 2)` is $C^\infty$. -/
theorem ceUnitBall_contMDiff_subtypeVal :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (∞ : ℕ∞ω)
      (Subtype.val : ceUnitBall → EuclideanSpace ℝ (Fin 2)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact TauCeti.contMDiff_subtypeVal_closedBall

/-- Compactness of `ceUnitBall`. -/
theorem ceUnitBall_isCompact : IsCompact ceUnitBall :=
  isCompact_closedBall 0 1

/-- `0` belongs to `ceUnitBall`. -/
theorem zero_mem_ceUnitBall : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ceUnitBall := by
  simp [ceUnitBall]

/-- `ceUnitBall` is nonempty. -/
theorem ceUnitBall_nonempty : ceUnitBall.Nonempty :=
  ⟨0, zero_mem_ceUnitBall⟩

/-- `ceUnitBall` is connected. -/
theorem ceUnitBall_isConnected : IsConnected ceUnitBall :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, zero_mem_ceUnitBall⟩

/-- The interior of `ceUnitBall` is nonempty. -/
theorem ceUnitBall_interior_nonempty : (interior ceUnitBall).Nonempty :=
  ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
    by simp⟩⟩

/-- For any matrix flow $\Phi$, the singleton $\mathscr{K} = \{0\} \subseteq \overline{B(0, 1)}$ has
vanishing topological entropy `0`. -/
theorem topologicalEntropy_singleton_zero (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    topologicalEntropy Φ ceUnitBall {(0 : EuclideanSpace ℝ (Fin 2))} = 0 := by
  refine le_antisymm ?_ (topologicalEntropy_nonneg _ _ (Set.singleton_nonempty 0))
  rw [topologicalEntropy_def]
  refine iSup₂_le fun ε hε ↦ ?_
  rw [entropyAtScale_def]
  have hev : ∀ᶠ T in atTop,
      enatLogDiv (spanningMincard Φ ceUnitBall {(0 : EuclideanSpace ℝ (Fin 2))} T ε) T ≤ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hspan : IsSpanningSet Φ ceUnitBall {(0 : EuclideanSpace ℝ (Fin 2))} T ε
        (({0} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
      rw [isSpanningSet_iff]
      refine ⟨by simpa using zero_mem_ceUnitBall, fun x hx ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨0, by simp, fun t _ ↦ by simpa using hε.le⟩
    have hcard := spanningMincard_le_card hspan
    simp only [Finset.card_singleton, Nat.cast_one] at hcard
    have hmono := enatLogDiv_mono hcard hT
    rw [← Nat.cast_one, enatLogDiv_natCast_of_pos one_pos, Nat.cast_one, Real.log_one, zero_div,
      EReal.coe_zero] at hmono
    exact hmono
  have hlim := Filter.limsup_le_limsup hev isCobounded_le_of_bot isBounded_le_of_top
  simpa [Filter.limsup_const] using hlim

private lemma ceAh_zero_sq : ceAh 0 ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ceAh, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ceAh_one_sq : ceAh 1 ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ceAh, Matrix.mul_apply, Fin.sum_univ_two]

private lemma evolOp_ceAh_const0 (t : ℝ) :
    evolOp ceAh (fun _ ↦ 0) t = 1 + t • ceAh 0 := by
  rw [evolOp_const]
  have h := exp_smul_add_nilpotent 0 t ceAh_zero_sq
  simpa using h

private lemma norm_toEuclideanCLM_ceAh0_le (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ceAh 0) v‖ ≤ 3 * ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ceAh 0) v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2 := by
    simp only [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (ceAh 0) v).ofLp 0 = 3 * v.ofLp 1 := by
      simp [ceAh, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.single_apply]
    have h1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (ceAh 0) v).ofLp 1 = 0 := by
      simp [ceAh, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp only [h0, h1, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    nlinarith [sq_nonneg (v.ofLp 0)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma grid_cover_Icc {M : ℕ} (hM : 0 < M) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∃ k : Fin M,
      u ∈ Icc (-1 + 2 * (k : ℝ) / M) (-1 + 2 * ((k : ℝ) + 1) / M) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · have hM1 : ((⟨M - 1, Nat.sub_lt hM one_pos⟩ : Fin M) : ℝ) = (M : ℝ) - 1 := by
      dsimp only
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    refine ⟨⟨M - 1, Nat.sub_lt hM one_pos⟩, ?_, ?_⟩
    · rw [hM1]
      have hdiv : 2 * ((M : ℝ) - 1) / M ≤ 2 := (div_le_iff₀ hMpos).mpr (by linarith)
      linarith
    · rw [hM1, sub_add_cancel, mul_div_cancel_right₀ _ hMpos.ne']
      norm_num
  · let r : ℝ := (u + 1) * (M : ℝ) / 2
    have hr_nonneg : 0 ≤ r := by
      dsimp [r]
      linarith [hu.1, mul_nonneg (by linarith [hu.1] : 0 ≤ u + 1) hMpos.le]
    have hr_lt : r < M := by
      dsimp [r]
      rw [div_lt_iff₀ zero_lt_two]
      nlinarith
    let n : ℕ := Nat.floor r
    have hn_lt : n < M := Nat.floor_lt hr_nonneg |>.mpr hr_lt
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · have hfn : (n : ℝ) ≤ r := Nat.floor_le hr_nonneg
      dsimp [r] at hfn
      dsimp only
      have h1 : 2 * (n : ℝ) / M ≤ u + 1 := by
        rw [div_le_iff₀ hMpos]
        linarith
      linarith
    · have hfn : r < (n : ℝ) + 1 := Nat.lt_floor_add_one r
      dsimp [r] at hfn
      dsimp only
      have h1 : u + 1 < 2 * ((n : ℝ) + 1) / M := by
        rw [lt_div_iff₀ hMpos]
        linarith
      linarith

/-- Under the constant mode `0`, the semisimple flow on the entire unit ball `ceUnitBall` grows
only linearly in `T`, so its topological entropy vanishes. -/
theorem topologicalEntropy_ceA_const0_unitBall :
    topologicalEntropy (evolOp ceAh (fun _ ↦ 0)) ceUnitBall ceUnitBall = 0 := by
  refine le_antisymm ?_ (topologicalEntropy_nonneg _ _ ceUnitBall_nonempty)
  rw [topologicalEntropy_def]
  refine iSup₂_le fun ε hε ↦ ?_
  rw [entropyAtScale_def]
  have hle_grid : ∀ T : ℝ, 1 ≤ T →
      spanningMincard (evolOp ceAh (fun _ ↦ 0)) ceUnitBall ceUnitBall T ε ≤
        (((Nat.ceil (3 * (1 + 3 * T) / ε) + 1) *
          (Nat.ceil (3 * (1 + 3 * T) / ε) + 1) : ℕ) : ℕ∞) := by
    classical
    intro T hT
    let M : ℕ := Nat.ceil (3 * (1 + 3 * T) / ε) + 1
    have hM : 0 < M := Nat.succ_pos _
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMge : 3 * (1 + 3 * T) / ε ≤ (M : ℝ) := by
      have hc := Nat.le_ceil (3 * (1 + 3 * T) / ε)
      dsimp [M]
      push_cast
      linarith
    let boxLo : Fin M → ℝ := fun k ↦ -1 + 2 * (k : ℝ) / M
    let boxHi : Fin M → ℝ := fun k ↦ -1 + 2 * ((k : ℝ) + 1) / M
    let P (p : Fin M × Fin M) : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y ∈ ceUnitBall | y.ofLp 0 ∈ Icc (boxLo p.1) (boxHi p.1) ∧
        y.ofLp 1 ∈ Icc (boxLo p.2) (boxHi p.2)}
    let pick : Fin M × Fin M → EuclideanSpace ℝ (Fin 2) := fun p ↦
      if h : (P p).Nonempty then h.some else 0
    have hpick_mem : ∀ p, pick p ∈ ceUnitBall := fun p ↦ by
      dsimp [pick]
      split_ifs with h
      · exact h.some_mem.1
      · exact zero_mem_ceUnitBall
    let F : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image pick
    have hFX : (F : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ceUnitBall := by
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨p, _, rfl⟩
      exact hpick_mem p
    have hspan : IsSpanningSet (evolOp ceAh (fun _ ↦ 0)) ceUnitBall ceUnitBall T ε (F : Set _) := by
      rw [isSpanningSet_iff]
      refine ⟨hFX, fun x hx ↦ ?_⟩
      have hxnorm : ‖x‖ ≤ 1 := by
        simpa [ceUnitBall, Metric.mem_closedBall, dist_zero_right] using hx
      have hx0 : x.ofLp 0 ∈ Icc (-1 : ℝ) 1 := by
        have hab := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
          ((PiLp.norm_apply_le x 0).trans hxnorm))
        exact hab
      have hx1 : x.ofLp 1 ∈ Icc (-1 : ℝ) 1 := by
        have hab := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le
          ((PiLp.norm_apply_le x 1).trans hxnorm))
        exact hab
      obtain ⟨i, hi⟩ := grid_cover_Icc hM hx0
      obtain ⟨j, hj⟩ := grid_cover_Icc hM hx1
      have hne : (P (i, j)).Nonempty := ⟨x, hx, hi, hj⟩
      let y : EuclideanSpace ℝ (Fin 2) := pick (i, j)
      have hyF : y ∈ (F : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hyP : y ∈ P (i, j) := by
        dsimp [y, pick]
        split_ifs
        exact hne.some_mem
      have hd0 : |x.ofLp 0 - y.ofLp 0| ≤ 2 / (M : ℝ) := by
        have hy0 := hyP.2.1
        rw [abs_le]
        dsimp [boxLo, boxHi] at hi hy0
        constructor <;> linarith [hi.1, hi.2, hy0.1, hy0.2,
          show boxHi i - boxLo i = 2 / (M : ℝ) by dsimp [boxLo, boxHi]; ring]
      have hd1 : |x.ofLp 1 - y.ofLp 1| ≤ 2 / (M : ℝ) := by
        have hy1 := hyP.2.2
        rw [abs_le]
        dsimp [boxLo, boxHi] at hj hy1
        constructor <;> linarith [hj.1, hj.2, hy1.1, hy1.2,
          show boxHi j - boxLo j = 2 / (M : ℝ) by dsimp [boxLo, boxHi]; ring]
      have hdist : ‖x - y‖ ≤ 3 / (M : ℝ) := by
        have hsq : ‖x - y‖ ^ 2 ≤ (3 / (M : ℝ)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0sq : ‖(x - y).ofLp 0‖ ^ 2 ≤ (2 / (M : ℝ)) ^ 2 := by
            simpa [Real.norm_eq_abs] using sq_le_sq' (neg_le_of_abs_le hd0) (abs_le.mp hd0).2
          have h1sq : ‖(x - y).ofLp 1‖ ^ 2 ≤ (2 / (M : ℝ)) ^ 2 := by
            simpa [Real.norm_eq_abs] using sq_le_sq' (neg_le_of_abs_le hd1) (abs_le.mp hd1).2
          have hnum : (2 / (M : ℝ)) ^ 2 + (2 / (M : ℝ)) ^ 2 ≤ (3 / (M : ℝ)) ^ 2 := by
            rw [div_pow, div_pow, ← add_div]
            exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
          exact (add_le_add h0sq h1sq).trans hnum
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      refine ⟨y, hyF, fun t ht ↦ ?_⟩
      have hev_t : evolOp ceAh (fun _ ↦ 0) t = 1 + t • ceAh 0 := evolOp_ceAh_const0 t
      have hsub_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) (evolOp ceAh (fun _ ↦ 0) t) x -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (evolOp ceAh (fun _ ↦ 0) t) y =
          (x - y) + t • Matrix.toEuclideanCLM (𝕜 := ℝ) (ceAh 0) (x - y) := by
        rw [← map_sub, hev_t, map_add, map_one, map_smul]
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
          one_apply_eq_self]
      rw [hsub_clm]
      calc ‖(x - y) + t • Matrix.toEuclideanCLM (𝕜 := ℝ) (ceAh 0) (x - y)‖
        _ ≤ ‖x - y‖ + ‖t • Matrix.toEuclideanCLM (𝕜 := ℝ) (ceAh 0) (x - y)‖ := norm_add_le _ _
        _ = ‖x - y‖ + |t| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ceAh 0) (x - y)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖x - y‖ + T * (3 * ‖x - y‖) := by
            gcongr
            · rw [abs_of_nonneg ht.1]; exact ht.2
            · exact norm_toEuclideanCLM_ceAh0_le _
        _ = (1 + 3 * T) * ‖x - y‖ := by ring
        _ ≤ (1 + 3 * T) * (3 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hdist (by linarith [ht.1, ht.2])
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hMpos]
            nlinarith [(div_le_iff₀ hε).mp hMge]
    have hcard : F.card ≤ M * M := by
      calc F.card
        _ ≤ (Finset.univ : Finset (Fin M × Fin M)).card := Finset.card_image_le
        _ = M * M := by simp
    exact (spanningMincard_le_card hspan).trans (Nat.cast_le.mpr hcard)
  let C : ℝ := 12 / ε + 2
  have hCpos : 0 < C := by positivity
  have hlog_tendsto : Tendsto (fun T : ℝ ↦ 2 * Real.log (C * T) / T) atTop (𝓝 0) := by
    have hsplit : ∀ᶠ T : ℝ in atTop,
        2 * Real.log (C * T) / T = 2 * Real.log C / T + 2 * (Real.log T / T) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [Real.log_mul hCpos.ne' hT.ne']
      ring
    rw [tendsto_congr' hsplit]
    have h1 : Tendsto (fun T : ℝ ↦ 2 * Real.log C / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun T : ℝ ↦ 2 * (Real.log T / T)) atTop (𝓝 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul 2
    simpa using h1.add h2
  have hupper : ∀ᶠ T : ℝ in atTop,
      enatLogDiv (spanningMincard (evolOp ceAh (fun _ ↦ 0)) ceUnitBall ceUnitBall T ε) T ≤
        ((2 * Real.log (C * T) / T : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := zero_lt_one.trans_le hT
    have hmono := enatLogDiv_mono (hle_grid T hT) hTpos
    refine hmono.trans ?_
    let M : ℕ := Nat.ceil (3 * (1 + 3 * T) / ε) + 1
    have hMpos_nat : 0 < M * M := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [enatLogDiv_natCast_of_pos hMpos_nat, EReal.coe_le_coe_iff]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hMle : (M : ℝ) ≤ C * T := by
      have hceil : (Nat.ceil (3 * (1 + 3 * T) / ε) : ℝ) < 3 * (1 + 3 * T) / ε + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hTinv : 1 ≤ T := hT
      have h9 : 3 * (1 + 3 * T) / ε ≤ (12 / ε) * T := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε]
        nlinarith
      dsimp [M, C]
      push_cast
      nlinarith
    have hlogM : Real.log ((M * M : ℕ) : ℝ) ≤ 2 * Real.log (C * T) := by
      push_cast
      rw [← sq, Real.log_pow, Nat.cast_ofNat]
      gcongr
    exact div_le_div_of_nonneg_right hlogM hTpos.le
  have hlim : Filter.limsup (fun T : ℝ ↦
      enatLogDiv (spanningMincard (evolOp ceAh (fun _ ↦ 0)) ceUnitBall ceUnitBall T ε) T) atTop ≤
      0 := by
    have h0 := Filter.limsup_le_limsup hupper isCobounded_le_of_bot isBounded_le_of_top
    have htend_ereal : Filter.limsup (fun T : ℝ ↦ ((2 * Real.log (C * T) / T : ℝ) : EReal)) atTop =
        0 := ((EReal.tendsto_coe.mpr hlog_tendsto).limsup_eq).trans EReal.coe_zero
    exact h0.trans_eq htend_ereal
  exact hlim

/-- Period-$2$ piecewise-constant switching signal alternating between mode `0` on `[2k, 2k+1)`
and mode `1` on `[2k+1, 2k+2)`. -/
noncomputable def ceSwitch : ℝ → Fin 2 :=
  fun t ↦ if Int.floor t % 2 = 0 then 0 else 1

/-- `ceSwitch` has finitely many discontinuities on every compact prefix `[0, T]`, hence is an
admissible switching signal. -/
theorem isAdmissibleSwitching_ceSwitch : IsAdmissibleSwitching ceSwitch := by
  rw [isAdmissibleSwitching_iff]
  intro T hT
  refine ⟨(Finset.range (Nat.ceil T + 2)).image (fun k : ℕ ↦ (k : ℝ)), fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := hs.1.1.le
  let k : ℕ := Nat.floor s
  have hk_le : k ≤ Nat.ceil T := Nat.floor_le_ceil s |>.trans (Nat.ceil_mono hs.1.2.le)
  have hk_not : s ≠ (k : ℝ) := fun heq ↦ hs.2 <| Finset.mem_coe.mpr <|
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), heq.symm⟩
  have hk1_not : s ≠ ((k + 1 : ℕ) : ℝ) := fun heq ↦ hs.2 <| Finset.mem_coe.mpr <|
    Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), heq.symm⟩
  have hk_lt : (k : ℝ) < s := lt_of_le_of_ne (Nat.floor_le hs0) hk_not.symm
  have hs_lt : s < ((k : ℝ) + 1) := Nat.lt_floor_add_one s
  have hsub : Ioo (k : ℝ) ((k : ℝ) + 1) ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨hk_lt, hs_lt⟩
  refine eventually_of_mem hsub fun y hy ↦ ?_
  have hfl_s : Int.floor s = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hk_lt.le,
    by exact_mod_cast hs_lt⟩
  have hfl_y : Int.floor y = (k : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hy.1.le,
    by exact_mod_cast hy.2⟩
  simp [ceSwitch, hfl_s, hfl_y]

private lemma ceSwitch_on_even_Ioo (k : ℕ) :
    ∀ s ∈ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1), ceSwitch s = 0 := by
  intro s hs
  have hfl : Int.floor s = ((2 * k : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨hs.1.le, hs.2⟩
  simp [ceSwitch, hfl]

private lemma ceSwitch_on_odd_Ioo (k : ℕ) :
    ∀ s ∈ Ioo (2 * (k : ℝ) + 1) ((2 * (k : ℝ) + 1) + 1), ceSwitch s = 1 := by
  intro s hs
  have hfl : Int.floor s = ((2 * k + 1 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨hs.1.le, by linarith [hs.2]⟩
  simp [ceSwitch, hfl, Int.add_emod]

/-- Period-$2$ Floquet monodromy formula for `ceA` under `ceSwitch`. -/
theorem evolOp_ceA_ceSwitch_two_mul (k : ℕ) :
    evolOp ceA ceSwitch (2 * (k : ℝ)) =
      (NormedSpace.exp (ceA 1) * NormedSpace.exp (ceA 0)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep1 := evolOp_add_eq_exp_mul_of_const_on_Ioo ceA isAdmissibleSwitching_ceSwitch
      (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) zero_le_one 0 (ceSwitch_on_even_Ioo k)
    have hstep2 := evolOp_add_eq_exp_mul_of_const_on_Ioo ceA isAdmissibleSwitching_ceSwitch
      (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1) zero_le_one 1 (ceSwitch_on_odd_Ioo k)
    have h2 : 2 * ((k + 1 : ℕ) : ℝ) = (2 * (k : ℝ) + 1) + 1 := by push_cast; ring
    rw [h2, hstep2, hstep1, ih, one_smul, one_smul, ← mul_assoc, pow_succ']

/-- `ceA` is **not** globally uniformly exponentially stable (`¬ IsGUES ceA`): along `ceSwitch`, the
eigenvalue $-2 e^{-1/5}$ of the period-$2$ monodromy matrix has magnitude strictly greater than $1$.
-/
theorem not_isGUES_ceA : ¬ IsGUES ceA := by
  rw [isGUES_iff]
  intro hG
  rcases hG with ⟨M, lam, hMpos, hlam_pos, hbound⟩
  let R : Matrix (Fin 2) (Fin 2) ℝ := (1 + ceAh 1) * (1 + ceAh 0)
  have hexp0 : NormedSpace.exp (ceA 0) = Real.exp (-(1 / 10 : ℝ)) • (1 + ceAh 0) := by
    simpa [ceA, ceAm] using exp_smul_add_nilpotent (-(1 / 10 : ℝ)) 1 ceAh_zero_sq
  have hexp1 : NormedSpace.exp (ceA 1) = Real.exp (-(1 / 10 : ℝ)) • (1 + ceAh 1) := by
    simpa [ceA, ceAm] using exp_smul_add_nilpotent (-(1 / 10 : ℝ)) 1 ceAh_one_sq
  have hmono : NormedSpace.exp (ceA 1) * NormedSpace.exp (ceA 0) =
      Real.exp (-(1 / 5 : ℝ)) • R := by
    rw [hexp1, hexp0, smul_mul_smul_comm, ← Real.exp_add]
    congr 1
    norm_num
  let v₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v₀
  have hx0_norm : 0 < ‖x₀‖ := by
    rw [norm_pos_iff]
    intro hz
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hz
    simp [x₀, v₀] at h
  have hRv : R *ᵥ v₀ = (-2 : ℝ) • v₀ := by
    ext i
    fin_cases i <;>
    · simp [R, ceAh, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, v₀]
      norm_num
  have hmono_v : (NormedSpace.exp (ceA 1) * NormedSpace.exp (ceA 0)) *ᵥ v₀ =
      (-2 * Real.exp (-(1 / 5 : ℝ))) • v₀ := by
    rw [hmono, Matrix.smul_mulVec, hRv, smul_smul]
    ring_nf
  have hpow_v : ∀ k : ℕ,
      (NormedSpace.exp (ceA 1) * NormedSpace.exp (ceA 0)) ^ k *ᵥ v₀ =
        (-2 * Real.exp (-(1 / 5 : ℝ))) ^ k • v₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmono_v, smul_smul,
        pow_succ', mul_comm]
  have hgrowth_gt_one : 1 < 2 * Real.exp (-(1 / 5 : ℝ)) := by
    have hexp15 : Real.exp (1 / 5 : ℝ) < 2 := by
      have hpow5 : (Real.exp (1 / 5 : ℝ)) ^ 5 < (2 : ℝ) ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : 5 ≠ 0)).mp hpow5
    rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)]
    exact hexp15
  have hG_at : ∀ k : ℕ, 1 ≤ M * Real.exp (-lam * (2 * (k : ℝ))) := by
    intro k
    have hk_bound := hbound ceSwitch isAdmissibleSwitching_ceSwitch x₀ (2 * (k : ℝ))
      (by positivity)
    rw [evolOp_ceA_ceSwitch_two_mul k] at hk_bound
    have hact : Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((NormedSpace.exp (ceA 1) * NormedSpace.exp (ceA 0)) ^ k) x₀ =
        ((-2 * Real.exp (-(1 / 5 : ℝ))) ^ k) • x₀ := by
      apply WithLp.equiv 2 (Fin 2 → ℝ) |>.injective
      change ((NormedSpace.exp (ceA 1) * NormedSpace.exp (ceA 0)) ^ k) *ᵥ v₀ =
        (-2 * Real.exp (-(1 / 5 : ℝ))) ^ k • v₀
      exact hpow_v k
    rw [hact, norm_smul, Real.norm_eq_abs, abs_pow,
      abs_of_neg (by linarith [Real.exp_pos (-(1 / 5 : ℝ))]), ← neg_mul, neg_neg] at hk_bound
    have hpow_ge : (1 : ℝ) ≤ (2 * Real.exp (-(1 / 5 : ℝ))) ^ k :=
      one_le_pow₀ hgrowth_gt_one.le
    have h1 : ‖x₀‖ ≤ M * Real.exp (-lam * (2 * (k : ℝ))) * ‖x₀‖ := by
      have hle : 1 * ‖x₀‖ ≤ (2 * Real.exp (-(1 / 5 : ℝ))) ^ k * ‖x₀‖ :=
        mul_le_mul_of_nonneg_right hpow_ge hx0_norm.le
      linarith
    exact (mul_le_mul_iff_left₀ hx0_norm).mp (by simpa [one_mul] using h1)
  have htend : Tendsto (fun k : ℕ ↦ M * Real.exp (-lam * (2 * (k : ℝ)))) atTop (𝓝 0) := by
    have harg : Tendsto (fun k : ℕ ↦ (-2 * lam) * (k : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    have hexp := Real.tendsto_exp_atBot.comp harg
    have hfn : (fun k : ℕ ↦ M * Real.exp (-lam * (2 * (k : ℝ)))) =
        fun k : ℕ ↦ M * Real.exp ((-2 * lam) * (k : ℝ)) := by
      ext k; ring_nf
    rw [hfn]
    simpa using hexp.const_mul M
  have hlim_ge : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hG_at)
  linarith

end RefutationMachinery

end Papers.arxiv_1310_5351
