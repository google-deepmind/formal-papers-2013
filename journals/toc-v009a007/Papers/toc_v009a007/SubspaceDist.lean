module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Zeev Dvir, Elad Verbin,
   Amir Yehudayoff, "Pseudorandomness for Width-2 Branching Programs", toc-v009a007, DOI:
   https://doi.org/10.4086/toc.2013.v009a007. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v009a007.Defs
public import Papers.toc_v009a007.RankNC2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limitations of the Bogdanov–Viola Construction (Section 3: Claims 3.1, 3.2 and Theorem 1.2)

Formalizes Section 3 of *Pseudorandomness for Width-2 Branching Programs* (Bogdanov–Dvir–Verbin–
Yehudayoff, *Theory of Computing* 9(7), 2013):

* **Subspace distribution `subspaceDist`**: pick a uniformly random `r`-dimensional subspace `S`
  of `𝔽₂^m` (where `m = k * r + 1` with `r = ⌈log₂(1/ε)⌉`) and sample each consecutive length-`m`
  block of `x ∈ {0, 1}^n` independently and uniformly from `S` (with any `n % m` trailing bits
  sampled independently and uniformly).
* **Claim 3.1** (`claim_3_1`, `isSmallBias_subspaceDist`): `subspaceDist` is `2^{-r}`-biased
  (with exact per-block probability `(2^{m-r} - 1) / (2^m - 1) ≤ 2^{-r}` via `GL_m(𝔽₂)`
  transitivity and double counting), hence `ε`-pseudorandom against linear functions.
* **Claim 3.2** (`claim_3_2`): the sum `sumOfCopies D k` of `k` independent copies has its first
  `2 m` blocks inside a subspace of dimension at most `k * r = m - 1`, so its `m × 2 m` matrix
  never has full rank `m`, whereas a uniformly random `m × 2 m` matrix over `𝔽₂` has full rank `m`
  with probability at least `3 / 4`. Paired with the `NC²` circuit `fullRankCircuit` from
  `Papers.«toc-v009a007».RankNC2`, `sumOfCopies D k` is not `1/3`-pseudorandom against bounded
  fan-in circuits of depth `≤ 120 * (Nat.log 2 m + 1) ^ 2` and size `≤ 500000 * (m + 1) ^ 12`.
* **Theorem 1.2** (`theorem_1_2`): combines Claims 3.1 and 3.2 for all `k ≥ 1`, `ε > 0`, and
  `n ≥ 2 m²`.
-/

public section

namespace Papers.toc_v009a007

open Finset Matrix Cslib Cslib.BitString Cslib.Circuits
open scoped BigOperators

/-! ### Grassmannian of `r`-dimensional subspaces of `𝔽₂^m` and orthogonal complements -/

/-- An `r`-dimensional `𝔽₂`-linear subspace of `𝔽₂^m`. -/
@[ext]
structure SubspaceOfDim (m r : ℕ) where
  /-- The underlying `𝔽₂`-submodule of `Fin m → ZMod 2`. -/
  sub : Submodule (ZMod 2) (Fin m → ZMod 2)
  /-- Its `𝔽₂`-dimension equals `r`. -/
  finrank_eq : Module.finrank (ZMod 2) sub = r

/-- Finiteness of `SubspaceOfDim m r`. -/
instance instFiniteSubspaceOfDim (m r : ℕ) : Finite (SubspaceOfDim m r) := by
  have hinj : Function.Injective (fun S : SubspaceOfDim m r => (S.sub : Set (Fin m → ZMod 2))) :=
    fun S₁ S₂ h => SubspaceOfDim.ext (SetLike.coe_injective h)
  exact Finite.of_injective _ hinj

/-- Finite enumeration of `SubspaceOfDim m r`. -/
noncomputable instance instFintypeSubspaceOfDim (m r : ℕ) : Fintype (SubspaceOfDim m r) :=
  Fintype.ofFinite (SubspaceOfDim m r)

/-- Nonemptiness of `SubspaceOfDim m r` whenever `r ≤ m`, witnessed by the first `r` coordinates. -/
theorem nonempty_subspaceOfDim {m r : ℕ} (hrm : r ≤ m) : Nonempty (SubspaceOfDim m r) := by
  let f : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun v j => if hj : j.val < r then v ⟨j.val, hj⟩ else 0
      map_add' := fun u v => by
        funext j; by_cases hj : j.val < r <;> simp [hj]
      map_smul' := fun c v => by
        funext j; by_cases hj : j.val < r <;> simp [hj] }
  have hinj : Function.Injective f := by
    intro u v h
    funext i
    have hi := congrFun h ⟨i.val, Nat.lt_of_lt_of_le i.isLt hrm⟩
    simpa [f, i.isLt] using hi
  refine ⟨⟨LinearMap.range f, ?_⟩⟩
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- The dot-product orthogonal complement `S^⊥ = {y ∈ 𝔽₂^m | ∀ x ∈ S, ⟨y, x⟩ = 0}`. -/
def orthSubspace {m : ℕ} (S : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    Submodule (ZMod 2) (Fin m → ZMod 2) where
  carrier := {y | ∀ x ∈ S, y ⬝ᵥ x = 0}
  add_mem' := fun ha hb x hx => by rw [add_dotProduct, ha x hx, hb x hx, add_zero]
  zero_mem' := fun x _ => by simp
  smul_mem' := fun c _ ha x hx => by rw [smul_dotProduct, ha x hx, smul_zero]

@[simp]
theorem mem_orthSubspace_iff {m : ℕ} {S : Submodule (ZMod 2) (Fin m → ZMod 2)}
    {y : Fin m → ZMod 2} : y ∈ orthSubspace S ↔ ∀ x ∈ S, y ⬝ᵥ x = 0 :=
  Iff.rfl

/-- Dimension identity `dim(S^⊥) + dim(S) = m` in `𝔽₂^m`. -/
private theorem finrank_orthSubspace_add {m : ℕ} (S : Submodule (ZMod 2) (Fin m → ZMod 2)) :
    Module.finrank (ZMod 2) (orthSubspace S) + Module.finrank (ZMod 2) S = m := by
  let b := Module.finBasis (ZMod 2) S
  let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) S) → ZMod 2) :=
    { toFun := fun y j => y ⬝ᵥ (b j).1
      map_add' := fun y₁ y₂ => by funext j; simp [add_dotProduct]
      map_smul' := fun c y => by funext j; simp [smul_dotProduct] }
  have hker : LinearMap.ker φ = orthSubspace S := by
    ext y
    simp only [LinearMap.mem_ker, mem_orthSubspace_iff]
    constructor
    · intro hy x hx
      have hx_eq : x = ∑ j, (b.repr ⟨x, hx⟩ j) • (b j).1 := by
        have h := congrArg S.subtype (b.sum_repr ⟨x, hx⟩).symm
        simpa only [map_sum, map_smul, Submodule.coe_subtype] using h
      rw [hx_eq, dotProduct_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : y ⬝ᵥ (b j).1 = 0 := congrFun hy j
      rw [dotProduct_smul, hj, smul_zero]
    · intro hy
      funext j
      exact hy (b j).1 (b j).2
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨S', hS'⟩ := Submodule.exists_isCompl S
    let ψ : S →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) c
    let ψ' : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ.comp (Submodule.projectionOnto S S' hS')
    refine ⟨fun i => ψ' (Pi.single i 1), ?_⟩
    funext j
    have hx_sum : (b j).1 = ∑ i : Fin m, (b j).1 i • Pi.single i (1 : ZMod 2) := by
      ext k; simp [Pi.single_apply]
    have hψj : ψ' (b j).1 = c j := by
      simp only [ψ', LinearMap.comp_apply, Submodule.projectionOnto_apply_left, ψ,
        Module.Basis.constr_basis]
    rw [← hψj]
    conv_rhs => rw [hx_sum]
    rw [map_sum]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hr := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hker,
    Module.finrank_fin_fun, add_comm] at hr
  exact hr

/-- Cardinality of `S^⊥ \ {0}` for an `r`-dimensional subspace `S ⊆ 𝔽₂^m`. -/
private theorem card_orthSubspace_ne_zero {m r : ℕ} (S : SubspaceOfDim m r) :
    Nat.card {u : Fin m → ZMod 2 // u ≠ 0 ∧ u ∈ orthSubspace S.sub} = 2 ^ (m - r) - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfr : Module.finrank (ZMod 2) (orthSubspace S.sub) = m - r := by
    have h := finrank_orthSubspace_add S.sub
    rw [S.finrank_eq] at h
    omega
  have hcard_all : Fintype.card (orthSubspace S.sub) = 2 ^ (m - r) := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := orthSubspace S.sub)
    rw [ZMod.card, hfr] at h
    exact h
  have hfilt : #{u : Fin m → ZMod 2 | u ∈ orthSubspace S.sub} = 2 ^ (m - r) := by
    rw [← hcard_all]
    exact (Fintype.card_subtype (· ∈ orthSubspace S.sub)).symm
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ.filter fun u : Fin m → ZMod 2 => u ∈ orthSubspace S.sub)) (fun u => u = 0)
  have h0 : #{u ∈ univ.filter (· ∈ orthSubspace S.sub) | u = 0} = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h ▸ Submodule.zero_mem _, h⟩⟩
  have hne :
      #{u ∈ univ.filter (· ∈ orthSubspace S.sub) | ¬u = 0} =
        #{u : Fin m → ZMod 2 | u ≠ 0 ∧ u ∈ orthSubspace S.sub} := by
    congr 1; ext u; simp [and_comm]
  rw [h0, hne, hfilt] at hsplit
  omega

/-- Transitivity of `GL_m(𝔽₂)` on nonzero vectors: for any `u, v ≠ 0` in `𝔽₂^m`, there is a
linear equivalence `e` mapping `v` to `u`. -/
private theorem exists_linearEquiv_apply {m : ℕ} {u v : Fin m → ZMod 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2), e v = u := by
  classical
  -- Extend `{u}` and `{v}` to bases of `Fin m → ZMod 2` via `Submodule.exists_isCompl`.
  let U : Submodule (ZMod 2) (Fin m → ZMod 2) := Submodule.span (ZMod 2) {u}
  let V : Submodule (ZMod 2) (Fin m → ZMod 2) := Submodule.span (ZMod 2) {v}
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  obtain ⟨V', hV'⟩ := Submodule.exists_isCompl V
  have hdimU : Module.finrank (ZMod 2) U = 1 := by
    rw [finrank_span_singleton hu]
  have hdimV : Module.finrank (ZMod 2) V = 1 := by
    rw [finrank_span_singleton hv]
  have hdimU' : Module.finrank (ZMod 2) U' = m - 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hU'
    rw [hdimU, Module.finrank_fin_fun] at h
    omega
  have hdimV' : Module.finrank (ZMod 2) V' = m - 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hV'
    rw [hdimV, Module.finrank_fin_fun] at h
    omega
  -- Over `𝔽₂`, a 1-dimensional subspace has a unique nonzero vector, so any `V ≃ₗ U` sends `v ↦ u`.
  have hv_mem : v ∈ V := Submodule.subset_span (Set.mem_singleton v)
  have hu_mem : u ∈ U := Submodule.subset_span (Set.mem_singleton u)
  let eLine : V ≃ₗ[ZMod 2] U := LinearEquiv.ofFinrankEq V U (by rw [hdimV, hdimU])
  have heLine : eLine ⟨v, hv_mem⟩ = ⟨u, hu_mem⟩ := by
    have hv_ne : (⟨v, hv_mem⟩ : V) ≠ 0 := fun h => hv (congrArg Subtype.val h)
    have he_ne : eLine ⟨v, hv_mem⟩ ≠ 0 := fun h =>
      hv_ne (eLine.injective (h.trans (map_zero eLine).symm))
    have hmem : (eLine ⟨v, hv_mem⟩).1 ∈ U := (eLine ⟨v, hv_mem⟩).2
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc1 : c = 1 := by
      fin_cases c
      · exfalso
        have h0 : eLine ⟨v, hv_mem⟩ = 0 := by
          apply Subtype.ext
          rw [← hc, Submodule.coe_zero]
          change (0 : ZMod 2) • u = 0
          exact zero_smul (ZMod 2) u
        exact he_ne h0
      · rfl
    apply Subtype.ext
    rw [← hc, hc1, one_smul]
  let eCompl : V' ≃ₗ[ZMod 2] U' := LinearEquiv.ofFinrankEq V' U' (by rw [hdimV', hdimU'])
  let e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    (Submodule.prodEquivOfIsCompl V V' hV').symm.trans
      ((eLine.prodCongr eCompl).trans (Submodule.prodEquivOfIsCompl U U' hU'))
  refine ⟨e, ?_⟩
  have hpair :
      (Submodule.prodEquivOfIsCompl V V' hV').symm v =
        (⟨v, hv_mem⟩, 0) := by
    apply (Submodule.prodEquivOfIsCompl V V' hV').injective
    rw [LinearEquiv.apply_symm_apply]
    change v = v + 0
    exact (add_zero v).symm
  simp only [e, LinearEquiv.trans_apply, hpair, LinearEquiv.prodCongr_apply, heLine, map_zero]
  change u + 0 = u
  exact add_zero u

/-- Double-counting formula: for any nonzero `u ∈ 𝔽₂^m` and `r ≤ m`, the number of `r`-dim
subspaces `S` with `u ∈ S^⊥` satisfies `(2^m - 1) * #{S | u ∈ S^⊥} = |Gr(m, r)| * (2^{m-r} - 1)`. -/
private theorem card_subspace_orth_mul {m r : ℕ} {u : Fin m → ZMod 2} (hu : u ≠ 0) :
    (2 ^ m - 1) * Nat.card {S : SubspaceOfDim m r // u ∈ orthSubspace S.sub} =
      Fintype.card (SubspaceOfDim m r) * (2 ^ (m - r) - 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- Step 1: the count `#{S | w ∈ S^⊥}` is independent of `w ≠ 0`.
  have hconst : ∀ v : Fin m → ZMod 2, v ≠ 0 →
      #{S : SubspaceOfDim m r | v ∈ orthSubspace S.sub} =
        #{S : SubspaceOfDim m r | u ∈ orthSubspace S.sub} := by
    intro v hv
    obtain ⟨e, he⟩ := exists_linearEquiv_apply hu hv
    -- Let `T` be the transpose (dot-product adjoint) of `e`.
    let M : Matrix (Fin m) (Fin m) (ZMod 2) := LinearMap.toMatrix' e.toLinearMap
    let MInv : Matrix (Fin m) (Fin m) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
    have hMM : M * MInv = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hM'M : MInv * M = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    let T : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
      LinearEquiv.ofLinearMap Mᵀ.mulVecLin MInvᵀ.mulVecLin
        (LinearMap.ext fun w => by
          simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
            Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hM'M, Matrix.transpose_one,
            Matrix.one_mulVec])
        (LinearMap.ext fun w => by
          simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
            Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMM, Matrix.transpose_one,
            Matrix.one_mulVec])
    have hadj : ∀ y x : Fin m → ZMod 2, y ⬝ᵥ T x = e y ⬝ᵥ x := by
      intro y x
      have hey : e y = M.mulVec y := by simp [M]
      change y ⬝ᵥ Mᵀ.mulVec x = e y ⬝ᵥ x
      rw [hey, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    let Φ : SubspaceOfDim m r ≃ SubspaceOfDim m r :=
      { toFun := fun S => ⟨S.sub.map T.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq, S.finrank_eq]⟩
        invFun := fun S => ⟨S.sub.map T.symm.toLinearMap, by
          rw [LinearEquiv.finrank_map_eq, S.finrank_eq]⟩
        left_inv := fun S => by
          ext x
          simp only [Submodule.mem_map, LinearEquiv.coe_coe]
          exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hxy⟩ => by simpa [← hxy, ← hyz] using hz,
            fun hx => ⟨T x, ⟨x, hx, rfl⟩, T.symm_apply_apply x⟩⟩
        right_inv := fun S => by
          ext x
          simp only [Submodule.mem_map, LinearEquiv.coe_coe]
          exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hxy⟩ => by simpa [← hxy, ← hyz] using hz,
            fun hx => ⟨T.symm x, ⟨x, hx, rfl⟩, T.apply_symm_apply x⟩⟩ }
    have hiff : ∀ S : SubspaceOfDim m r,
        v ∈ orthSubspace (Φ S).sub ↔ u ∈ orthSubspace S.sub := fun S => by
      simp only [Φ, Equiv.coe_fn_mk, mem_orthSubspace_iff, Submodule.mem_map, LinearEquiv.coe_coe,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hadj, he]
    refine Finset.card_bij (fun S _ => Φ.symm S) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      refine ⟨Finset.mem_univ _, (hiff (Φ.symm S)).mp ?_⟩
      simpa using hS.2
    · intro S₁ _ S₂ _ h; exact Φ.symm.injective h
    · intro S hS
      rw [Finset.mem_filter] at hS
      exact ⟨Φ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff S).mpr hS.2⟩,
        Φ.symm_apply_apply S⟩
  -- Step 2: double-count `{(w, S) | w ≠ 0 ∧ w ∈ S^⊥}`.
  have hcard_ne0 : #{w : Fin m → ZMod 2 | w ≠ 0} = 2 ^ m - 1 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m → ZMod 2)))
      (fun w => w = 0)
    have h0 : #{w : Fin m → ZMod 2 | w = 0} = 1 := by
      rw [Finset.card_eq_one]
      exact ⟨0, by ext w; simp⟩
    have hall : (univ : Finset (Fin m → ZMod 2)).card = 2 ^ m := by
      simp [ZMod.card]
    rw [h0, hall] at hsplit
    have : #{w : Fin m → ZMod 2 | ¬w = 0} = #{w : Fin m → ZMod 2 | w ≠ 0} := rfl
    omega
  have hdouble :
      ∑ w ∈ univ.filter (fun w : Fin m → ZMod 2 => w ≠ 0),
          #{S : SubspaceOfDim m r | w ∈ orthSubspace S.sub} =
        ∑ S : SubspaceOfDim m r,
          #{w : Fin m → ZMod 2 | w ≠ 0 ∧ w ∈ orthSubspace S.sub} := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => by by_cases h : w ≠ 0 <;> simp [h]
  have hlhs :
      ∑ w ∈ univ.filter (fun w : Fin m → ZMod 2 => w ≠ 0),
          #{S : SubspaceOfDim m r | w ∈ orthSubspace S.sub} =
        (2 ^ m - 1) * #{S : SubspaceOfDim m r | u ∈ orthSubspace S.sub} := by
    rw [Finset.sum_congr rfl fun w hw => hconst w (Finset.mem_filter.mp hw).2, Finset.sum_const,
      hcard_ne0, smul_eq_mul]
  have hrhs :
      ∑ S : SubspaceOfDim m r, #{w : Fin m → ZMod 2 | w ≠ 0 ∧ w ∈ orthSubspace S.sub} =
        Fintype.card (SubspaceOfDim m r) * (2 ^ (m - r) - 1) := by
    have hcardS : ∀ S : SubspaceOfDim m r,
        #{w : Fin m → ZMod 2 | w ≠ 0 ∧ w ∈ orthSubspace S.sub} = 2 ^ (m - r) - 1 := fun S => by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact card_orthSubspace_ne_zero S
    rw [Finset.sum_congr rfl fun S _ => hcardS S, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hlhs, ← hrhs]
  exact hdouble

/-- Exact probability bound: for any nonzero `u ∈ 𝔽₂^m` and `r ≤ m`, `1 ≤ m`,
`Pr_{S ~ Gr(m, r)}[u ∈ S^⊥] ≤ (2⁻¹ : ℝ) ^ r`. -/
theorem prob_mem_orthSubspace_le {m r : ℕ} (hrm : r ≤ m) (hm : 1 ≤ m)
    {u : Fin m → ZMod 2} (hu : u ≠ 0) :
    (Nat.card {S : SubspaceOfDim m r // u ∈ orthSubspace S.sub} : ℝ) /
        (Fintype.card (SubspaceOfDim m r) : ℝ) ≤ (2⁻¹ : ℝ) ^ r := by
  have : Nonempty (SubspaceOfDim m r) := nonempty_subspaceOfDim hrm
  have hcard_pos : (0 : ℝ) < Fintype.card (SubspaceOfDim m r) := by
    exact_mod_cast Fintype.card_pos (α := SubspaceOfDim m r)
  have h2m_gt1 : 1 < 2 ^ m := one_lt_pow₀ (by decide : 1 < 2) (by omega)
  have h2m_pos : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ m - 1)
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hmul : (((2 ^ m - 1 : ℕ) : ℝ)) *
      (Nat.card {S : SubspaceOfDim m r // u ∈ orthSubspace S.sub} : ℝ) =
      (Fintype.card (SubspaceOfDim m r) : ℝ) * ((2 ^ (m - r) - 1 : ℕ) : ℝ) := by
    exact_mod_cast card_subspace_orth_mul (r := r) hu
  have hfrac :
      (Nat.card {S : SubspaceOfDim m r // u ∈ orthSubspace S.sub} : ℝ) /
          (Fintype.card (SubspaceOfDim m r) : ℝ) =
        ((2 ^ (m - r) - 1 : ℕ) : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) := by
    rw [div_eq_div_iff hcard_pos.ne' h2m_pos.ne']
    linarith
  rw [hfrac, inv_pow, div_le_iff₀ h2m_pos, inv_mul_eq_div, le_div_iff₀ h2r_pos]
  have hpow_nat : (2 ^ (m - r) - 1) * 2 ^ r ≤ 2 ^ m - 1 := by
    have h1 : 1 ≤ 2 ^ (m - r) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hmul_pow : 2 ^ (m - r) * 2 ^ r = 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hrm]
    rw [Nat.sub_mul, one_mul, hmul_pow]
    omega
  exact_mod_cast hpow_nat

/-! ### Block-tail partition and the subspace distribution `D` (Section 3.1) -/

private theorem block_idx_lt {m n : ℕ} (b : Fin (n / m)) (j : Fin m) :
    b.val * m + j.val < (n / m) * m := by
  have h1 : (b.val + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m b.isLt
  have hj : j.val < m := j.isLt
  rw [Nat.add_one_mul] at h1
  omega

private theorem block_idx_lt_n {m n : ℕ} (b : Fin (n / m)) (j : Fin m) :
    b.val * m + j.val < n :=
  lt_of_lt_of_le (block_idx_lt b j) (Nat.div_mul_le_self n m)

/-- Partition `Fin n` into `n / m` consecutive blocks of length `m` plus `n % m` trailing bits. -/
def blockTailEquiv (m n : ℕ) (hm : 1 ≤ m) :
    (Fin (n / m) → BitString m) × BitString (n % m) ≃ BitString n where
  toFun p i :=
    if h : i.val < (n / m) * m then
      p.1 ⟨i.val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr h⟩
        ⟨i.val % m, Nat.mod_lt _ (by omega)⟩
    else
      p.2 ⟨i.val - (n / m) * m, by
        have hdm := Nat.div_add_mod' n m
        have hi := i.isLt
        omega⟩
  invFun x :=
    (fun b j => x ⟨b.val * m + j.val, block_idx_lt_n b j⟩,
     fun t => x ⟨(n / m) * m + t.val, by
      have ht := t.isLt
      have hdm := Nat.div_add_mod' n m
      omega⟩)
  left_inv p := by
    rcases p with ⟨bs, tl⟩
    ext b j
    · have hlt : b.val * m + j.val < (n / m) * m := block_idx_lt b j
      simp only [dite_eq_left hlt]
      have hdiv : (b.val * m + j.val) / m = b.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (b.val * m + j.val) % m = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      congr 1 <;> [exact Fin.ext hdiv; exact Fin.ext hmod]
    · have hge : ¬ (n / m) * m + b.val < (n / m) * m := by omega
      simp only [dite_eq_right hge]
      congr 1
      ext; simp
  right_inv x := by
    funext i
    by_cases h : i.val < (n / m) * m
    · simp only [dite_eq_left h]
      congr 1
      ext
      have hdm := Nat.div_add_mod i.val m
      linarith [mul_comm m (i.val / m)]
    · simp only [dite_eq_right h]
      congr 1
      ext; simp; omega

/-- Uniform distribution on a single block drawn from a fixed `r`-dim subspace `S ⊆ 𝔽₂^m`. -/
noncomputable def blockSubspaceDist {m r : ℕ} (S : SubspaceOfDim m r) : PMF (BitString m) :=
  let _ : Fintype S.sub := Fintype.ofFinite S.sub
  (Cslib.Probability.PMF.uniformOfFintype S.sub).map fun v => (toZModSpace (Fin m)).symm v.1

/-- Distribution on `BitString n` conditioned on a fixed subspace `S`: `n / m` independent blocks
uniform in `S`, plus `n % m` independent uniform trailing bits. -/
noncomputable def condSubspaceDist {m r : ℕ} (n : ℕ) (hm : 1 ≤ m) (S : SubspaceOfDim m r) :
    PMF (BitString n) :=
  (Cslib.Probability.PMF.iid (blockSubspaceDist S) (n / m)).bind fun bs =>
    (Cslib.Probability.PMF.uniformOfFintype (BitString (n % m))).map fun tl =>
      blockTailEquiv m n hm (bs, tl)

/-- The Section 3.1 distribution `D` on `{0, 1}^n`: pick a uniformly random `r`-dimensional
subspace `S ⊆ 𝔽₂^m`, sample `n / m` consecutive blocks independently and uniformly from `S`,
and sample any `n % m` trailing bits independently and uniformly. -/
noncomputable def subspaceDist (m r n : ℕ) (hrm : r ≤ m) (hm : 1 ≤ m) : PMF (BitString n) :=
  have : Nonempty (SubspaceOfDim m r) := nonempty_subspaceOfDim hrm
  (Cslib.Probability.PMF.uniformOfFintype (SubspaceOfDim m r)).bind (condSubspaceDist n hm)

/-! ### Claim 3.1: `subspaceDist` is `2^{-r}`-biased and `ε`-pseudorandom against linear
functions -/

/-- Character expectation on a single block drawn uniformly from `S`: equals `1` if `a ∈ S^⊥` and
`0` otherwise (Section 3.1, line 218). -/
private theorem bias_blockSubspaceDist {m r : ℕ} (S : SubspaceOfDim m r) (T : Finset (Fin m))
    [Decidable ((fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ∈ orthSubspace S.sub)] :
    bias (blockSubspaceDist S) T =
      if (fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ∈ orthSubspace S.sub then 1
      else 0 := by
  let _ : Fintype S.sub := Fintype.ofFinite S.sub
  let a : BitString m := fun i => decide (i ∈ T)
  have hTa : ({i : Fin m | a i} : Finset (Fin m)) = T := by
    ext i; simp [a]
  have ha_zmod : toZModSpace (Fin m) a = fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0 := by
    funext i
    rw [toZModSpace_apply]
    by_cases hi : i ∈ T <;> simp [a, hi, bitEquiv_symm_true, bitEquiv_symm_false]
  rw [blockSubspaceDist, bias_uniformOfFintype_map]
  have hchi : ∀ v : S.sub,
      chi ℝ T ((toZModSpace (Fin m)).symm v.1) =
        signVal (bitEquiv (toZModSpace (Fin m) a ⬝ᵥ v.1)) := fun v => by
    rw [← hTa, ← signVal_dotProduct]
    congr 1
    rw [← bitEquiv.symm.injective.eq_iff, RingEquiv.symm_apply_apply, ← toZModSpace_dotProduct,
      LinearEquiv.apply_symm_apply]
  simp_rw [hchi, ha_zmod]
  by_cases horth : (fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ∈ orthSubspace S.sub
  · rw [ite_eq_left horth]
    have hall : ∀ v : S.sub,
        signVal (bitEquiv ((fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ⬝ᵥ v.1)) = 1 := by
      intro v
      rw [horth v.1 v.2, map_zero]
      rfl
    simp_rw [hall]
    exact Finset.expect_const (Finset.univ_nonempty_iff.mpr ⟨0⟩) (1 : ℝ)
  · rw [ite_eq_right horth]
    rw [mem_orthSubspace_iff] at horth
    push Not at horth
    obtain ⟨x₀, hx₀S, hx₀_ne⟩ := horth
    have hx₀_one : (fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ⬝ᵥ x₀ = 1 := by
      generalize hz : (fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ⬝ᵥ x₀ = z
      rw [hz] at hx₀_ne
      fin_cases z
      · exact absurd rfl hx₀_ne
      · rfl
    let e : S.sub ≃ S.sub := Equiv.addRight (⟨x₀, hx₀S⟩ : S.sub)
    let f : S.sub → ℝ := fun v =>
      signVal (bitEquiv ((fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ⬝ᵥ v.1))
    have hshift : 𝔼 v : S.sub, f v = -(𝔼 v : S.sub, f v) := by
      have heq : 𝔼 v : S.sub, f v = 𝔼 v : S.sub, f (e v) :=
        (Fintype.expect_equiv e (fun v => f (e v)) f (fun _ => rfl)).symm
      have hneg : ∀ v : S.sub, f (e v) = -f v := fun v => by
        dsimp only [f]
        have hdot : (fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ⬝ᵥ (e v).1 =
            ((fun i : Fin m => if i ∈ T then (1 : ZMod 2) else 0) ⬝ᵥ v.1) + 1 := by
          change _ ⬝ᵥ (v.1 + x₀) = _
          rw [dotProduct_add, hx₀_one]
        rw [hdot, map_add, map_one]
        change signVal (bitEquiv _ ^^ true) = _
        rw [signVal_xor, signVal_true, mul_neg_one]
      calc 𝔼 v : S.sub, f v
          = 𝔼 v : S.sub, f (e v) := heq
        _ = 𝔼 v : S.sub, -f v := by simp_rw [hneg]
        _ = -(𝔼 v : S.sub, f v) := by
            rw [Fintype.expect_eq_sum_div_card, Finset.sum_neg_distrib, neg_div,
              ← Fintype.expect_eq_sum_div_card]
    change 𝔼 v : S.sub, f v = 0
    linarith

/-- Product factorization of the bias of `condSubspaceDist` across independent blocks and tail. -/
private theorem bias_condSubspaceDist {m r : ℕ} (n : ℕ) (hm : 1 ≤ m) (S : SubspaceOfDim m r)
    (T : Finset (Fin n)) :
    let Tblock : Fin (n / m) → Finset (Fin m) := fun b =>
      univ.filter fun j : Fin m => (⟨b.val * m + j.val, block_idx_lt_n b j⟩ : Fin n) ∈ T
    let Ttail : Finset (Fin (n % m)) :=
      univ.filter fun t : Fin (n % m) =>
        (⟨(n / m) * m + t.val, by
          have ht := t.isLt; have hdm := Nat.div_add_mod' n m; omega⟩ : Fin n) ∈ T
    bias (condSubspaceDist n hm S) T =
      (∏ b : Fin (n / m), bias (blockSubspaceDist S) (Tblock b)) *
        if Ttail = ∅ then 1 else 0 := by
  intro Tblock Ttail
  have hchi_split : ∀ (bs : Fin (n / m) → BitString m) (tl : BitString (n % m)),
      chi ℝ T (blockTailEquiv m n hm (bs, tl)) =
        (∏ b : Fin (n / m), chi ℝ (Tblock b) (bs b)) * chi ℝ Ttail tl := by
    intro bs tl
    simp only [chi_eq_prod_univ]
    have hprod_blocks :
        ∏ b : Fin (n / m), ∏ j : Fin m,
            (if j ∈ Tblock b then (-1 : ℝ) ^ (bs b j).toNat else 1) =
          ∏ i ∈ univ.filter (fun i : Fin n => i.val < (n / m) * m),
            if i ∈ T then (-1 : ℝ) ^ (blockTailEquiv m n hm (bs, tl) i).toNat else 1 := by
      rw [← Fintype.prod_prod_type']
      refine Finset.prod_bij
        (fun (p : Fin (n / m) × Fin m) _ =>
          (⟨p.1.val * m + p.2.val, block_idx_lt_n p.1 p.2⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro p _
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, block_idx_lt p.1 p.2⟩
      · intro p₁ _ p₂ _ h
        have hv : p₁.1.val * m + p₁.2.val = p₂.1.val * m + p₂.2.val := by
          simpa using congrArg Fin.val h
        have hdiv : p₁.1.val = p₂.1.val := by
          have h1 : (p₁.1.val * m + p₁.2.val) / m = p₁.1.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt p₁.2.isLt,
              zero_add]
          have h2 : (p₂.1.val * m + p₂.2.val) / m = p₂.1.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt p₂.2.isLt,
              zero_add]
          rw [← h1, ← h2, hv]
        have hmod : p₁.2.val = p₂.2.val := by
          rw [hdiv] at hv
          omega
        exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
      · intro i hi
        have hlt : i.val < (n / m) * m := (Finset.mem_filter.mp hi).2
        refine ⟨(⟨i.val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩,
          ⟨i.val % m, Nat.mod_lt _ (by omega)⟩), Finset.mem_univ _, ?_⟩
        ext
        have hdm := Nat.div_add_mod i.val m
        linarith [mul_comm m (i.val / m)]
      · intro p _
        have hlt : p.1.val * m + p.2.val < (n / m) * m := block_idx_lt p.1 p.2
        have hval :
            blockTailEquiv m n hm (bs, tl)
                ⟨p.1.val * m + p.2.val, block_idx_lt_n p.1 p.2⟩ = bs p.1 p.2 := by
          simp only [blockTailEquiv, Equiv.coe_fn_mk, dite_eq_left hlt]
          have hdiv : (p.1.val * m + p.2.val) / m = p.1.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt p.2.isLt,
              zero_add]
          have hmod : (p.1.val * m + p.2.val) % m = p.2.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
          congr 1 <;> [exact Fin.ext hdiv; exact Fin.ext hmod]
        simp only [Tblock, Finset.mem_filter, Finset.mem_univ, true_and, hval]
    have hprod_tail :
        ∏ t : Fin (n % m), (if t ∈ Ttail then (-1 : ℝ) ^ (tl t).toNat else 1) =
          ∏ i ∈ univ.filter (fun i : Fin n => ¬ i.val < (n / m) * m),
            if i ∈ T then (-1 : ℝ) ^ (blockTailEquiv m n hm (bs, tl) i).toNat else 1 := by
      refine Finset.prod_bij
        (fun (t : Fin (n % m)) _ =>
          (⟨(n / m) * m + t.val, by
            have ht := t.isLt; have hdm := Nat.div_add_mod' n m; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro t _
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; simp only; omega
      · intro t₁ _ t₂ _ h
        apply Fin.ext
        have hv : (n / m) * m + t₁.val = (n / m) * m + t₂.val := congrArg Fin.val h
        omega
      · intro i hi
        have hge : ¬ i.val < (n / m) * m := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val - (n / m) * m, by
          have hdm := Nat.div_add_mod' n m; have := i.isLt; omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp; omega
      · intro t _
        have hge : ¬ (n / m) * m + t.val < (n / m) * m := by omega
        have hval :
            blockTailEquiv m n hm (bs, tl)
                ⟨(n / m) * m + t.val, by
                  have ht := t.isLt; have hdm := Nat.div_add_mod' n m; omega⟩ = tl t := by
          simp only [blockTailEquiv, Equiv.coe_fn_mk, dite_eq_right hge]
          congr 1; ext; simp
        simp only [Ttail, Finset.mem_filter, Finset.mem_univ, true_and, hval]
    rw [hprod_blocks, hprod_tail, Finset.prod_filter_mul_prod_filter_not]
  rw [bias, condSubspaceDist, Cslib.Probability.PMF.sum_bind_mul]
  have hinner : ∀ bs : Fin (n / m) → BitString m,
      ∑ x : BitString n,
          (((Cslib.Probability.PMF.uniformOfFintype (BitString (n % m))).map fun tl =>
              blockTailEquiv m n hm (bs, tl)) x).toReal * chi ℝ T x =
        (∏ b : Fin (n / m), chi ℝ (Tblock b) (bs b)) * if Ttail = ∅ then 1 else 0 := by
    intro bs
    rw [Cslib.Probability.PMF.sum_map_mul]
    simp_rw [hchi_split]
    have htl :
        ∑ tl : BitString (n % m),
            ((Cslib.Probability.PMF.uniformOfFintype (BitString (n % m))) tl).toReal *
              chi ℝ Ttail tl =
          if Ttail = ∅ then 1 else 0 := by
      rw [sum_uniformOfFintype_mul, expect_chi]
    rw [Finset.sum_congr rfl fun tl _ => mul_left_comm _ _ _, ← Finset.mul_sum, htl]
  simp_rw [hinner, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have hiid :
      ∑ bs : Fin (n / m) → BitString m,
          ((Cslib.Probability.PMF.iid (blockSubspaceDist S) (n / m)) bs).toReal *
            ∏ b : Fin (n / m), chi ℝ (Tblock b) (bs b) =
        ∏ b : Fin (n / m), bias (blockSubspaceDist S) (Tblock b) := by
    have hprod_toReal : ∀ bs : Fin (n / m) → BitString m,
        ((Cslib.Probability.PMF.iid (blockSubspaceDist S) (n / m)) bs).toReal =
          ∏ b : Fin (n / m), (blockSubspaceDist S (bs b)).toReal := fun bs => by
      rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
    simp_rw [hprod_toReal, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun b x => (blockSubspaceDist S x).toReal * chi ℝ (Tblock b) x).symm
  exact hiid

/-- **Claim 3.1 (small-bias form)**: `subspaceDist m r n hrm hm` is `(2⁻¹ ^ r)`-biased. -/
theorem isSmallBias_subspaceDist {m r n : ℕ} (hrm : r ≤ m) (hm : 1 ≤ m) :
    IsSmallBias ((2⁻¹ : ℝ) ^ r) (subspaceDist m r n hrm hm) := by
  classical
  have : Nonempty (SubspaceOfDim m r) := nonempty_subspaceOfDim hrm
  intro T hT
  let Tblock : Fin (n / m) → Finset (Fin m) := fun b =>
    univ.filter fun j : Fin m => (⟨b.val * m + j.val, block_idx_lt_n b j⟩ : Fin n) ∈ T
  let Ttail : Finset (Fin (n % m)) :=
    univ.filter fun t : Fin (n % m) =>
      (⟨(n / m) * m + t.val, by
        have ht := t.isLt; have hdm := Nat.div_add_mod' n m; omega⟩ : Fin n) ∈ T
  have hbias_eq :
      bias (subspaceDist m r n hrm hm) T =
        𝔼 S : SubspaceOfDim m r,
          (∏ b : Fin (n / m), bias (blockSubspaceDist S) (Tblock b)) *
            if Ttail = ∅ then 1 else 0 := by
    rw [bias, subspaceDist, Cslib.Probability.PMF.sum_bind_mul]
    have hb : ∀ S : SubspaceOfDim m r,
        ∑ x : BitString n, (condSubspaceDist n hm S x).toReal * chi ℝ T x =
          bias (condSubspaceDist n hm S) T := fun _ => rfl
    simp_rw [hb, bias_condSubspaceDist]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_inv_mul]
    rfl
  rw [hbias_eq]
  by_cases htail : Ttail = ∅
  · simp only [ite_eq_left htail, mul_one]
    -- Since `T` is nonempty and `Ttail = ∅`, some block `b₀` has `Tblock b₀` nonempty.
    obtain ⟨i₀, hi₀⟩ := hT
    have hi₀_lt : i₀.val < (n / m) * m := by
      by_contra hge
      have hmem : (⟨i₀.val - (n / m) * m, by
          have hdm := Nat.div_add_mod' n m; have := i₀.isLt; omega⟩ : Fin (n % m)) ∈ Ttail := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        convert hi₀ using 1
        ext; simp; omega
      rw [htail] at hmem
      exact Finset.notMem_empty _ hmem
    let b₀ : Fin (n / m) := ⟨i₀.val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr hi₀_lt⟩
    let j₀ : Fin m := ⟨i₀.val % m, Nat.mod_lt _ (by omega)⟩
    have hj₀ : j₀ ∈ Tblock b₀ := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      convert hi₀ using 1
      ext
      simp only [b₀, j₀]
      have hdm := Nat.div_add_mod i₀.val m
      linarith [mul_comm m (i₀.val / m)]
    let u₀ : Fin m → ZMod 2 := fun j => if j ∈ Tblock b₀ then 1 else 0
    have hu₀ : u₀ ≠ 0 := by
      intro h0
      have h := congrFun h0 j₀
      simp [u₀, hj₀] at h
    have hnonneg : ∀ S : SubspaceOfDim m r,
        0 ≤ ∏ b : Fin (n / m), bias (blockSubspaceDist S) (Tblock b) := fun S =>
      Finset.prod_nonneg fun b _ => by
        rw [bias_blockSubspaceDist]
        split_ifs <;> norm_num
    have hle_b₀ : ∀ S : SubspaceOfDim m r,
        (∏ b : Fin (n / m), bias (blockSubspaceDist S) (Tblock b)) ≤
          if u₀ ∈ orthSubspace S.sub then 1 else 0 := fun S => by
      have hterm01 : ∀ b : Fin (n / m),
          0 ≤ bias (blockSubspaceDist S) (Tblock b) ∧
            bias (blockSubspaceDist S) (Tblock b) ≤ 1 := fun b => by
        rw [bias_blockSubspaceDist]; split_ifs <;> norm_num
      have hprod_le :
          ∏ b : Fin (n / m), bias (blockSubspaceDist S) (Tblock b) ≤
            bias (blockSubspaceDist S) (Tblock b₀) := by
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ b₀)]
        have hrest : ∏ b ∈ univ.erase b₀, bias (blockSubspaceDist S) (Tblock b) ≤ 1 := by
          have hgen : ∀ s : Finset (Fin (n / m)),
              ∏ b ∈ s, bias (blockSubspaceDist S) (Tblock b) ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              calc bias (blockSubspaceDist S) (Tblock a) *
                    ∏ b ∈ s, bias (blockSubspaceDist S) (Tblock b)
                  ≤ 1 * 1 := mul_le_mul (hterm01 a).2 ih
                    (Finset.prod_nonneg fun b _ => (hterm01 b).1) (by norm_num)
                _ = 1 := one_mul 1
          exact hgen _
        calc bias (blockSubspaceDist S) (Tblock b₀) *
              ∏ b ∈ univ.erase b₀, bias (blockSubspaceDist S) (Tblock b)
            ≤ bias (blockSubspaceDist S) (Tblock b₀) * 1 :=
              mul_le_mul_of_nonneg_left hrest (hterm01 b₀).1
          _ = bias (blockSubspaceDist S) (Tblock b₀) := mul_one _
      simpa [bias_blockSubspaceDist, u₀] using hprod_le
    have hexp_nonneg :
        0 ≤ 𝔼 S : SubspaceOfDim m r, ∏ b : Fin (n / m), bias (blockSubspaceDist S) (Tblock b) :=
      Finset.expect_nonneg fun S _ => hnonneg S
    rw [abs_of_nonneg hexp_nonneg]
    calc 𝔼 S : SubspaceOfDim m r, ∏ b : Fin (n / m), bias (blockSubspaceDist S) (Tblock b)
        ≤ 𝔼 S : SubspaceOfDim m r, (if u₀ ∈ orthSubspace S.sub then (1 : ℝ) else 0) :=
          Finset.expect_le_expect fun S _ => hle_b₀ S
      _ = (Nat.card {S : SubspaceOfDim m r // u₀ ∈ orthSubspace S.sub} : ℝ) /
            (Fintype.card (SubspaceOfDim m r) : ℝ) := by
          rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Nat.card_eq_fintype_card,
            Fintype.card_subtype]
      _ ≤ (2⁻¹ : ℝ) ^ r := prob_mem_orthSubspace_le hrm hm hu₀
  · simp only [ite_eq_right htail, mul_zero]
    rw [Finset.expect_const_zero, abs_zero]
    positivity

/-- **Claim 3.1**: for `ε > 0`, `k ≥ 1`, `r = ⌈log₂(1/ε)⌉`, `m = k * r + 1`, the distribution
`subspaceDist m r n` is `ε`-pseudorandom against all linear functions over `𝔽₂^n`. -/
theorem claim_3_1 {k n : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    let r := Nat.ceil (Real.logb 2 (1 / ε))
    let m := k * r + 1
    have hrm : r ≤ m := Nat.le_succ_of_le (Nat.le_mul_of_pos_left r hk)
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    IsEpsPseudorandom (subspaceDist m r n hrm hm) ε (LinearClass n) := by
  intro r m hrm hm
  have hbias := isSmallBias_subspaceDist (n := n) hrm hm
  have h2r_le : (2⁻¹ : ℝ) ^ r ≤ ε := by
    by_cases hε1 : 1 ≤ ε
    · have hle : (2⁻¹ : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · push Not at hε1
      have hlog : Real.logb 2 (1 / ε) ≤ (r : ℝ) := Nat.le_ceil _
      have h1 : (1 / ε) ≤ (2 : ℝ) ^ (r : ℝ) := by
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (by positivity : 0 < 1 / ε)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      rw [Real.rpow_natCast] at h1
      rw [inv_pow]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      rw [inv_le_comm₀ h2pos hε]
      simpa [one_div] using h1
  exact IsSmallBias.isEpsPseudorandom_linearClass (hbias.mono h2r_le) hε.le

/-! ### Claim 3.2: Sum of `k` copies fails the `NC²` full-rank test -/

/-- Support of `subspaceDist`: every string in the support has all `n / m` blocks lying in a
common `r`-dimensional subspace `S ⊆ 𝔽₂^m`. -/
private theorem mem_support_subspaceDist {m r n : ℕ} (hrm : r ≤ m) (hm : 1 ≤ m) {x : BitString n}
    (hx : x ∈ (subspaceDist m r n hrm hm).support) :
    ∃ S : SubspaceOfDim m r, ∀ b : Fin (n / m),
      toZModSpace (Fin m) (((blockTailEquiv m n hm).symm x).1 b) ∈ S.sub := by
  have : Nonempty (SubspaceOfDim m r) := nonempty_subspaceOfDim hrm
  rw [subspaceDist, PMF.mem_support_bind_iff] at hx
  obtain ⟨S, -, hxS⟩ := hx
  rw [condSubspaceDist, PMF.mem_support_bind_iff] at hxS
  obtain ⟨bs, hbs, htl⟩ := hxS
  rw [Cslib.Probability.PMF.mem_support_iid_iff] at hbs
  rw [PMF.mem_support_map_iff] at htl
  obtain ⟨tl, -, hxeq⟩ := htl
  refine ⟨S, fun b => ?_⟩
  have h1 : (blockTailEquiv m n hm).symm x = (bs, tl) := by
    rw [← hxeq, Equiv.symm_apply_apply]
  have h2 : ((blockTailEquiv m n hm).symm x).1 b = bs b := by
    rw [h1]
  rw [h2]
  have hb := hbs b
  rw [blockSubspaceDist, PMF.mem_support_map_iff] at hb
  obtain ⟨v, -, hveq⟩ := hb
  rw [← hveq, LinearEquiv.apply_symm_apply]
  exact v.2

/-- Every string in the support of `sumOfCopies (subspaceDist m r n) k` (with `k * r + 1 = m`)
produces an `m × 2 m` matrix of rank strictly less than `m`. -/
private theorem rank_bitsToMatrix_lt_of_mem_support_sumOfCopies {k r n : ℕ} (hk : 1 ≤ k)
    (hn : 2 * (k * r + 1) * (k * r + 1) ≤ n) {x : BitString n}
    (hx : x ∈ (sumOfCopies (subspaceDist (k * r + 1) r n
      (Nat.le_succ_of_le (Nat.le_mul_of_pos_left r hk))
      (Nat.succ_le_succ (Nat.zero_le _))) k).support) :
    (bitsToMatrix (k * r + 1) n hn x).rank < k * r + 1 := by
  let m := k * r + 1
  have hrm : r ≤ m := Nat.le_succ_of_le (Nat.le_mul_of_pos_left r hk)
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  rw [mem_support_sumOfCopies_iff] at hx
  obtain ⟨xs, hxs, rfl⟩ := hx
  choose Ss hSs using fun j : Fin k => mem_support_subspaceDist hrm hm (hxs j)
  let W : Submodule (ZMod 2) (Fin m → ZMod 2) := ⨆ j : Fin k, (Ss j).sub
  have hW_dim : Module.finrank (ZMod 2) W ≤ k * r := by
    have hsup : ∀ s : Finset (Fin k),
        Module.finrank (ZMod 2)
          ((⨆ j ∈ s, (Ss j).sub : Submodule (ZMod 2) (Fin m → ZMod 2))) ≤ s.card * r := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha, Nat.add_one_mul]
        have hle := Submodule.finrank_sup_add_finrank_inf_eq (Ss a).sub
          (⨆ j ∈ s, (Ss j).sub : Submodule (ZMod 2) (Fin m → ZMod 2))
        rw [(Ss a).finrank_eq] at hle
        omega
    have hW_eq : W = (⨆ j ∈ (univ : Finset (Fin k)), (Ss j).sub) := by
      simp [W]
    rw [hW_eq]
    simpa using hsup univ
  have hcol_mem : ∀ c : Fin (2 * m), (bitsToMatrix m n hn (∑ j : Fin k, xs j)).col c ∈ W := by
    intro c
    have hc_div : c.val < n / m := by
      rw [Nat.lt_div_iff_mul_lt (by omega)]
      have h1 : (c.val + 1) * m ≤ (2 * m) * m := Nat.mul_le_mul_right m c.isLt
      rw [Nat.add_one_mul] at h1
      have hn' : 2 * m * m ≤ n := hn
      omega
    let b : Fin (n / m) := ⟨c.val, hc_div⟩
    have hcol_sum :
        (bitsToMatrix m n hn (∑ j : Fin k, xs j)).col c =
          ∑ j : Fin k, toZModSpace (Fin m) (((blockTailEquiv m n hm).symm (xs j)).1 b) := by
      ext i
      simp only [Matrix.col_apply, bitsToMatrix_apply, Finset.sum_apply,
        toZModSpace_apply, blockTailEquiv, Equiv.coe_fn_symm_mk, b]
      rw [map_sum]
    rw [hcol_sum]
    refine Submodule.sum_mem W fun j _ => ?_
    exact le_iSup (fun j : Fin k => (Ss j).sub) j (hSs j b)
  have hrange_le : LinearMap.range (bitsToMatrix m n hn (∑ j : Fin k, xs j)).mulVecLin ≤ W := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact hcol_mem c
  have hrank_le : (bitsToMatrix m n hn (∑ j : Fin k, xs j)).rank ≤ Module.finrank (ZMod 2) W :=
    Submodule.finrank_mono hrange_le
  exact lt_of_le_of_lt (hrank_le.trans hW_dim) (Nat.lt_succ_self (k * r))

private theorem card_matrix_zmod2 (a b : ℕ) :
    Fintype.card (Matrix (Fin a) (Fin b) (ZMod 2)) = 2 ^ (a * b) := by
  change Fintype.card (Fin a → Fin b → ZMod 2) = 2 ^ (a * b)
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, mul_comm]

/-- Number of `i × c` matrices over `𝔽₂` of rank `< i` is bounded inductively:
`#{M : Matrix (Fin i) (Fin c) (ZMod 2) | M.rank < i} / 2^{i * c} ≤ ∑_{t < i} 2^t / 2^c`. -/
private theorem prob_matrix_rank_lt_le (c : ℕ) :
    ∀ i : ℕ,
      (#{M : Matrix (Fin i) (Fin c) (ZMod 2) | M.rank < i} : ℝ) / ((2 : ℝ) ^ (i * c)) ≤
        ∑ t ∈ Finset.range i, (2 : ℝ) ^ t / (2 : ℝ) ^ c
  | 0 => by simp
  | i + 1 => by
    classical
    let splitEquiv : Matrix (Fin (i + 1)) (Fin c) (ZMod 2) ≃
        Matrix (Fin i) (Fin c) (ZMod 2) × (Fin c → ZMod 2) :=
      { toFun := fun M => (M.submatrix Fin.castSucc id, M (Fin.last i))
        invFun := fun p => Matrix.of fun r => Fin.lastCases p.2 (fun r' => p.1 r') r
        left_inv := fun M => by
          ext r j
          induction r using Fin.lastCases <;> simp
        right_inv := fun p => by
          rcases p with ⟨M₀, v⟩
          ext r j
          · simp
          · simp }
    have hrank_lt : ∀ (M₀ : Matrix (Fin i) (Fin c) (ZMod 2)) (v : Fin c → ZMod 2),
        (splitEquiv.symm (M₀, v)).rank < i + 1 →
          M₀.rank < i ∨ (M₀.rank = i ∧ v ∈ Submodule.span (ZMod 2) (Set.range M₀.row)) := by
      intro M₀ v hlt
      by_cases h0 : M₀.rank < i
      · exact Or.inl h0
      · have heq : M₀.rank = i := le_antisymm (M₀.rank_le_height.trans (by simp)) (by omega)
        refine Or.inr ⟨heq, ?_⟩
        by_contra hnotmem
        -- If `M₀` has rank `i` and `v ∉ rowSpan M₀`, then the `i + 1` rows are independent.
        have hli0 : LinearIndependent (ZMod 2) M₀.row := by
          have hker0 : LinearMap.ker M₀ᵀ.mulVecLin = ⊥ := by
            have hfr := LinearMap.finrank_range_add_finrank_ker M₀ᵀ.mulVecLin
            have hrt : Module.finrank (ZMod 2) (LinearMap.range M₀ᵀ.mulVecLin) = i :=
              (Matrix.rank_transpose M₀).trans heq
            rw [hrt, Module.finrank_fin_fun] at hfr
            exact Submodule.finrank_eq_zero.mp (by omega)
          rw [Fintype.linearIndependent_iff]
          intro g hg r
          have hmem : g ∈ LinearMap.ker M₀ᵀ.mulVecLin := by
            rw [LinearMap.mem_ker]
            ext j
            have hj := congrFun hg j
            simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
              Pi.zero_apply] at hj
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              Pi.zero_apply]
            simpa only [mul_comm] using hj
          rw [hker0, Submodule.mem_bot] at hmem
          exact congrFun hmem r
        have hli_all : LinearIndependent (ZMod 2) (splitEquiv.symm (M₀, v)).row := by
          rw [Fintype.linearIndependent_iff]
          intro g hg r
          rw [Fin.sum_univ_castSucc] at hg
          have hrow_cast : ∀ r' : Fin i,
              (splitEquiv.symm (M₀, v)).row r'.castSucc = M₀.row r' := by
            intro r'; ext j; simp [splitEquiv]
          have hrow_last : (splitEquiv.symm (M₀, v)).row (Fin.last i) = v := by
            ext j; simp [splitEquiv]
          simp_rw [hrow_cast, hrow_last] at hg
          have hglast : g (Fin.last i) = 0 := by
            by_contra hne
            have hglast_one : g (Fin.last i) = 1 := by
              generalize hz : g (Fin.last i) = z
              rw [hz] at hne
              fin_cases z
              · exact absurd rfl hne
              · rfl
            rw [hglast_one, one_smul] at hg
            have hv_eq : v = -(∑ r' : Fin i, g r'.castSucc • M₀.row r') :=
              eq_neg_of_add_eq_zero_right hg
            have hv_mem : v ∈ Submodule.span (ZMod 2) (Set.range M₀.row) := by
              rw [hv_eq]
              exact Submodule.neg_mem _ (Submodule.sum_mem _ fun r' _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨r', rfl⟩))
            exact hnotmem hv_mem
          rw [hglast, zero_smul, add_zero] at hg
          induction r using Fin.lastCases with
          | last => exact hglast
          | cast r' => exact Fintype.linearIndependent_iff.mp hli0 (fun k => g k.castSucc) hg r'
        have hfr_all :
            Module.finrank (ZMod 2)
                (Submodule.span (ZMod 2) (Set.range (splitEquiv.symm (M₀, v)).row)) = i + 1 := by
          rw [finrank_span_eq_card hli_all, Fintype.card_fin]
        have hrank_all : (splitEquiv.symm (M₀, v)).rank = i + 1 := by
          rw [← Matrix.rank_transpose]
          change Module.finrank (ZMod 2) (LinearMap.range (splitEquiv.symm (M₀, v))ᵀ.mulVecLin) = _
          rw [Matrix.range_mulVecLin]
          exact hfr_all
        omega
    -- Count pairs in the two cases.
    have hcard_le :
        #{M : Matrix (Fin (i + 1)) (Fin c) (ZMod 2) | M.rank < i + 1} ≤
          #{M₀ : Matrix (Fin i) (Fin c) (ZMod 2) | M₀.rank < i} * 2 ^ c +
            2 ^ (i * c) * 2 ^ i := by
      have hbij :
          #{M : Matrix (Fin (i + 1)) (Fin c) (ZMod 2) | M.rank < i + 1} =
            #{p : Matrix (Fin i) (Fin c) (ZMod 2) × (Fin c → ZMod 2) |
              (splitEquiv.symm p).rank < i + 1} :=
        Finset.card_bij (fun M _ => splitEquiv M)
          (fun M hM => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hM).2⟩)
          (fun _ _ _ _ h => splitEquiv.injective h)
          (fun p hp => ⟨splitEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hp).2⟩, splitEquiv.apply_symm_apply p⟩)
      rw [hbij]
      let A : Finset (Matrix (Fin i) (Fin c) (ZMod 2) × (Fin c → ZMod 2)) :=
        (univ.filter fun M₀ : Matrix (Fin i) (Fin c) (ZMod 2) => M₀.rank < i) ×ˢ univ
      let B : Finset (Matrix (Fin i) (Fin c) (ZMod 2) × (Fin c → ZMod 2)) :=
        univ.filter fun p =>
          p.1.rank = i ∧ p.2 ∈ Submodule.span (ZMod 2) (Set.range p.1.row)
      have hsub :
          (univ.filter fun p : Matrix (Fin i) (Fin c) (ZMod 2) × (Fin c → ZMod 2) =>
              (splitEquiv.symm p).rank < i + 1) ⊆ A ∪ B := by
        intro p hp
        rcases hrank_lt p.1 p.2 (Finset.mem_filter.mp hp).2 with h1 | h2
        · exact Finset.mem_union_left B (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_univ _⟩)
        · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hA : A.card = #{M₀ : Matrix (Fin i) (Fin c) (ZMod 2) | M₀.rank < i} * 2 ^ c := by
        simp [A, ZMod.card]
      have hB : B.card ≤ 2 ^ (i * c) * 2 ^ i := by
        have hB_eq :
            B.card = ∑ M₀ : Matrix (Fin i) (Fin c) (ZMod 2),
              if M₀.rank = i then
                #{v : Fin c → ZMod 2 | v ∈ Submodule.span (ZMod 2) (Set.range M₀.row)}
              else 0 := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun M₀ _ => ?_
          by_cases hM₀ : M₀.rank = i
          · simp only [hM₀, true_and, ↓reduceIte, Finset.card_filter]
          · simp only [hM₀, false_and, ↓reduceIte, Finset.sum_const_zero]
        rw [hB_eq]
        calc ∑ M₀ : Matrix (Fin i) (Fin c) (ZMod 2), _
            ≤ ∑ _M₀ : Matrix (Fin i) (Fin c) (ZMod 2), 2 ^ i := by
              refine Finset.sum_le_sum fun M₀ _ => ?_
              split_ifs with hM₀
              · have hfr : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M₀.row)) =
                    i := by
                  have hrt : M₀ᵀ.rank = M₀.rank := Matrix.rank_transpose M₀
                  have hcol : Set.range M₀ᵀ.col = Set.range M₀.row := rfl
                  rw [← hcol, ← Matrix.range_mulVecLin]
                  exact hrt.trans hM₀
                have hc_eq :
                    #{v : Fin c → ZMod 2 | v ∈ Submodule.span (ZMod 2) (Set.range M₀.row)} =
                      2 ^ i := by
                  have h1 := Module.card_eq_pow_finrank (K := ZMod 2)
                    (V := Submodule.span (ZMod 2) (Set.range M₀.row))
                  rw [ZMod.card, hfr] at h1
                  rw [← h1]
                  exact (Fintype.card_subtype
                    (· ∈ Submodule.span (ZMod 2) (Set.range M₀.row))).symm
                exact hc_eq.le
              · exact Nat.zero_le _
          _ = Fintype.card (Matrix (Fin i) (Fin c) (ZMod 2)) * 2 ^ i := by simp
          _ = 2 ^ (i * c) * 2 ^ i := by
              congr 1
              convert card_matrix_zmod2 i c
      calc #{p : Matrix (Fin i) (Fin c) (ZMod 2) × (Fin c → ZMod 2) |
              (splitEquiv.symm p).rank < i + 1}
          ≤ (A ∪ B).card := Finset.card_le_card hsub
        _ ≤ A.card + B.card := Finset.card_union_le A B
        _ ≤ #{M₀ : Matrix (Fin i) (Fin c) (ZMod 2) | M₀.rank < i} * 2 ^ c +
              2 ^ (i * c) * 2 ^ i := by
            rw [hA]; exact Nat.add_le_add_left hB _
    have hcard_real :
        (#{M : Matrix (Fin (i + 1)) (Fin c) (ZMod 2) | M.rank < i + 1} : ℝ) ≤
          (#{M₀ : Matrix (Fin i) (Fin c) (ZMod 2) | M₀.rank < i} : ℝ) * (2 : ℝ) ^ c +
            (2 : ℝ) ^ (i * c) * (2 : ℝ) ^ i := by
      exact_mod_cast hcard_le
    have hpow_split : (2 : ℝ) ^ ((i + 1) * c) = (2 : ℝ) ^ (i * c) * (2 : ℝ) ^ c := by
      rw [Nat.add_one_mul, pow_add]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (i * c) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
    have ih := prob_matrix_rank_lt_le c i
    rw [Finset.sum_range_succ, hpow_split]
    calc (#{M : Matrix (Fin (i + 1)) (Fin c) (ZMod 2) | M.rank < i + 1} : ℝ) /
            ((2 : ℝ) ^ (i * c) * (2 : ℝ) ^ c)
        ≤ ((#{M₀ : Matrix (Fin i) (Fin c) (ZMod 2) | M₀.rank < i} : ℝ) * (2 : ℝ) ^ c +
            (2 : ℝ) ^ (i * c) * (2 : ℝ) ^ i) / ((2 : ℝ) ^ (i * c) * (2 : ℝ) ^ c) := by
          gcongr
      _ = (#{M₀ : Matrix (Fin i) (Fin c) (ZMod 2) | M₀.rank < i} : ℝ) / (2 : ℝ) ^ (i * c) +
            (2 : ℝ) ^ i / (2 : ℝ) ^ c := by
          field_simp [hpos1.ne', hpos2.ne']
      _ ≤ (∑ t ∈ Finset.range i, (2 : ℝ) ^ t / (2 : ℝ) ^ c) + (2 : ℝ) ^ i / (2 : ℝ) ^ c := by
          linarith

/-- A uniformly random `m × 2 m` matrix over `𝔽₂` (`m ≥ 1`) has full rank `m` with probability at
least `3 / 4`. -/
theorem uniform_expect_fullRank_ge {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m * m ≤ n) :
    (3 : ℝ) / 4 ≤ 𝔼 x : BitString n, bitVal ℝ (decide ((bitsToMatrix m n hn x).rank = m)) := by
  -- Split `BitString n` into the `m × 2 m` prefix matrix and the `n - 2 m²` remaining bits.
  let e : BitString n ≃ Matrix (Fin m) (Fin (2 * m)) (ZMod 2) × BitString (n - 2 * m * m) :=
    { toFun := fun x =>
        (bitsToMatrix m n hn x, fun j => x ⟨2 * m * m + j.val, by have := j.isLt; omega⟩)
      invFun := fun p i =>
        if h : i.val < 2 * m * m then
          bitEquiv (p.1 ⟨i.val % m, Nat.mod_lt _ (by omega)⟩
            ⟨i.val / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr h⟩)
        else
          p.2 ⟨i.val - 2 * m * m, by have := i.isLt; omega⟩
      left_inv := fun x => by
        funext i
        by_cases h : i.val < 2 * m * m
        · simp only [dite_eq_left h, bitsToMatrix_apply, RingEquiv.apply_symm_apply]
          congr 1; ext
          have hdm := Nat.div_add_mod i.val m
          linarith [mul_comm m (i.val / m)]
        · simp only [dite_eq_right h]
          congr 1; ext; simp; omega
      right_inv := fun p => by
        rcases p with ⟨M, rest⟩
        apply Prod.ext
        · ext r c
          have hlt : c.val * m + r.val < 2 * m * m := by
            have hc : c.val + 1 ≤ 2 * m := c.isLt
            have hr : r.val < m := r.isLt; nlinarith
          simp only [bitsToMatrix_apply, dite_eq_left hlt, RingEquiv.symm_apply_apply]
          have hdiv : (c.val * m + r.val) / m = c.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r.isLt,
              zero_add]
          have hmod : (c.val * m + r.val) % m = r.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          congr 1 <;> [exact Fin.ext hmod; exact Fin.ext hdiv]
        · funext j
          have hge : ¬ 2 * m * m + j.val < 2 * m * m := by omega
          simp only [dite_eq_right hge]
          congr 1; ext; simp }
  have hexp_eq :
      𝔼 x : BitString n, bitVal ℝ (decide ((bitsToMatrix m n hn x).rank = m)) =
        𝔼 M : Matrix (Fin m) (Fin (2 * m)) (ZMod 2), bitVal ℝ (decide (M.rank = m)) := by
    rw [Fintype.expect_equiv e
      (fun x : BitString n => bitVal ℝ (decide ((bitsToMatrix m n hn x).rank = m)))
      (fun p : Matrix (Fin m) (Fin (2 * m)) (ZMod 2) × BitString (n - 2 * m * m) =>
        bitVal ℝ (decide (p.1.rank = m))) (fun _ => rfl)]
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Fintype.expect_eq_sum_div_card]
    have hsum :
        ∑ M : Matrix (Fin m) (Fin (2 * m)) (ZMod 2),
            ∑ _ : BitString (n - 2 * m * m), bitVal ℝ (decide (M.rank = m)) =
          (Fintype.card (BitString (n - 2 * m * m)) : ℝ) *
            ∑ M : Matrix (Fin m) (Fin (2 * m)) (ZMod 2), bitVal ℝ (decide (M.rank = m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only
    rw [hsum]
    have hpos : (Fintype.card (BitString (n - 2 * m * m)) : ℝ) ≠ 0 := by positivity
    rw [mul_comm (Fintype.card (Matrix (Fin m) (Fin (2 * m)) (ZMod 2)) : ℝ),
      mul_div_mul_left _ _ hpos]
  rw [hexp_eq]
  have hcomp :
      𝔼 M : Matrix (Fin m) (Fin (2 * m)) (ZMod 2), bitVal ℝ (decide (M.rank = m)) =
        1 - (#{M : Matrix (Fin m) (Fin (2 * m)) (ZMod 2) | M.rank < m} : ℝ) /
          (2 : ℝ) ^ (m * (2 * m)) := by
    have hcardM : (Fintype.card (Matrix (Fin m) (Fin (2 * m)) (ZMod 2)) : ℝ) =
        (2 : ℝ) ^ (m * (2 * m)) := by
      exact_mod_cast card_matrix_zmod2 m (2 * m)
    have hpt : ∀ M : Matrix (Fin m) (Fin (2 * m)) (ZMod 2),
        bitVal ℝ (decide (M.rank = m)) = 1 - if M.rank < m then 1 else 0 := fun M => by
      have hle : M.rank ≤ m := M.rank_le_height.trans (by simp)
      by_cases heq : M.rank = m
      · simp [heq, bitVal]
      · have hlt : M.rank < m := lt_of_le_of_ne hle heq
        simp [heq, hlt, bitVal]
    simp_rw [hpt]
    rw [Finset.expect_sub_distrib, Finset.expect_const univ_nonempty,
      Fintype.expect_eq_sum_div_card, hcardM, Finset.sum_boole]
  rw [hcomp]
  have hlt_prob := prob_matrix_rank_lt_le (2 * m) m
  have hgeom : ∑ t ∈ Finset.range m, (2 : ℝ) ^ t = (2 : ℝ) ^ m - 1 := by
    have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) m
    linarith
  have hsum_eq :
      ∑ t ∈ Finset.range m, (2 : ℝ) ^ t / (2 : ℝ) ^ (2 * m) =
        ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ (2 * m) := by
    rw [← Finset.sum_div, hgeom]
  rw [hsum_eq] at hlt_prob
  have hquarter : ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ (2 * m) ≤ 1 / 4 := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    rw [div_le_div_iff₀ h2m_pos (by norm_num : (0 : ℝ) < 4), one_mul]
    have hsq : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hsq]
    nlinarith [sq_nonneg ((2 : ℝ) ^ m - 2)]
  linarith

/-- **Claim 3.2**: for `k ≥ 1`, `r : ℕ`, `m = k * r + 1`, and `n ≥ 2 m²`, the sum of `k`
independent copies of `subspaceDist m r n` is NOT `1 / 3`-pseudorandom against bounded fan-in
De Morgan circuits of depth `≤ 120 * (Nat.log 2 m + 1) ^ 2` and size `≤ 500000 * (m + 1) ^ 12`. -/
theorem claim_3_2 {k r n : ℕ} (hk : 1 ≤ k) (hn : 2 * (k * r + 1) * (k * r + 1) ≤ n) :
    let m := k * r + 1
    have hrm : r ≤ m := Nat.le_succ_of_le (Nat.le_mul_of_pos_left r hk)
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    ¬ IsEpsPseudorandom (sumOfCopies (subspaceDist m r n hrm hm) k) (1 / 3)
        (BoundedFanInCircuitClass n (120 * (Nat.log 2 m + 1) ^ 2) (500000 * (m + 1) ^ 12)) := by
  intro m hrm hm hprg
  let f : BooleanFunction n := fun x => decide ((bitsToMatrix m n hn x).rank = m)
  have hf_mem : f ∈ BoundedFanInCircuitClass n (120 * (Nat.log 2 m + 1) ^ 2)
      (500000 * (m + 1) ^ 12) :=
    mem_boundedFanInCircuitClass_iff.mpr (exists_fullRank_circuit hm hn)
  have hfools : Fools (sumOfCopies (subspaceDist m r n hrm hm) k) (1 / 3)
      fun x => bitVal ℝ (f x) := (isEpsPseudorandom_iff.mp hprg) f hf_mem
  rw [Fools] at hfools
  have hsum0 :
      ∑ x : BitString n,
          ((sumOfCopies (subspaceDist m r n hrm hm) k) x).toReal * bitVal ℝ (f x) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ (sumOfCopies (subspaceDist m r n hrm hm) k).support
    · have hlt := rank_bitsToMatrix_lt_of_mem_support_sumOfCopies hk hn hx
      have hfx : f x = false := decide_eq_false (ne_of_lt hlt)
      simp [hfx, bitVal]
    · rw [PMF.mem_support_iff, not_not] at hx
      simp [hx]
  have hunif : (3 : ℝ) / 4 ≤ 𝔼 x : BitString n, bitVal ℝ (f x) :=
    uniform_expect_fullRank_ge hm hn
  rw [hsum0, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hfools
  linarith

/-- **Theorem 1.2** (Bogdanov–Dvir–Verbin–Yehudayoff): for every integer `k ≥ 1` and `ε > 0`,
setting `m = k * ⌈log₂(1 / ε)⌉ + 1`, for every `n ≥ 2 m²` there exists a distribution `D` on
`{0, 1}^n` that is `ε`-pseudorandom against linear functions over `𝔽₂^n`, yet the sum of `k`
independent copies of `D` is not `1 / 3`-pseudorandom against bounded fan-in De Morgan circuits of
depth `≤ 120 * (Nat.log 2 m + 1) ^ 2` (`O(log² m)`) and size `≤ 500000 * (m + 1) ^ 12`
(`poly(m)`). -/
theorem theorem_1_2 {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    let m := k * Nat.ceil (Real.logb 2 (1 / ε)) + 1
    ∀ {n : ℕ}, 2 * m ^ 2 ≤ n →
      ∃ D : PMF (BitString n),
        IsEpsPseudorandom D ε (LinearClass n) ∧
        ¬ IsEpsPseudorandom (sumOfCopies D k) (1 / 3)
            (BoundedFanInCircuitClass n (120 * (Nat.log 2 m + 1) ^ 2)
              (500000 * (m + 1) ^ 12)) := by
  intro m n hn
  have hn' : 2 * (k * Nat.ceil (Real.logb 2 (1 / ε)) + 1) *
      (k * Nat.ceil (Real.logb 2 (1 / ε)) + 1) ≤ n := by
    simpa [m, sq, mul_assoc] using hn
  exact ⟨subspaceDist m (Nat.ceil (Real.logb 2 (1 / ε))) n
      (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ hk))
      (Nat.succ_le_succ (Nat.zero_le _)),
    claim_3_1 hk hε,
    claim_3_2 hk hn'⟩

end Papers.toc_v009a007
