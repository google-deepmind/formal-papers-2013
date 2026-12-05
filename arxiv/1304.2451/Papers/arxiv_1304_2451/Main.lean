module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro Cioletti, José Antônio Freitas,
   Dimas José Gonçalves, "Multihomogeneous Normed Algebras and Polynomial Identities",
   arXiv:1304.2451 (v1), https://arxiv.org/abs/1304.2451. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.NilNilpotent
public import Papers.arxiv_1304_2451.Basic

/-!
# Main Theorems: Banach PI-Algebras and Nilpotency Applications

This module formalizes the main theorems, corollaries, and finite-field remarks of
Cioletti–Freitas–Gonçalves (`arXiv:1304.2451v1`) inside `namespace Papers.«arxiv-1304.2451»`:

1. **Banach quotient invariance and existence (Theorem 3, `identities-in-banach`)**:
   - `ordinaryTIdeal_quotient_idIdeal_eq`: `Id(F⟨X⟩ / Id(A)) = Id(A)`.
   - `ordinaryTIdeal_completion_quotient_eq`: `Id(C(F⟨X⟩ / Id(A))) = Id(A)`.
   - `identities_in_banach_quotient`: if `p` is a multihomogeneous norm and `A` is a PI-algebra,
     then `C(WithAlgebraNorm p ⧸ idIdeal F A p)` is a Banach PI-algebra with the same
     polynomial identities as `A`.
   - `exists_banach_PI_algebra_with_same_identities`: every PI-algebra `A` over a complete
     nontrivially normed field `F` has the same polynomial identities as some Banach PI-algebra.
2. **Grabiner's theorem and nilpotency corollaries (Theorem 4 `banachnilnilpotente`, Corollary 5
   `CAnilthenAnilpot`, Corollary 6 `quotnilthenAnilp`)**:
   - `banach_nil_isNilpotent`, `banach_nil_exists_prod_eq_zero`: Grabiner's theorem for Banach nil
     algebras.
   - `isNilpotent_of_isPrincipalNil_completion`: if `C(A)` is nil then `A` is nilpotent.
   - `isNilpotent_of_isPrincipalNil_completion_quotient`: if `C(F⟨X⟩ / Id(A))` is nil under a
     multihomogeneous norm, then `A` is nilpotent.
3. **Multihomogeneous invariance over infinite fields (Theorem 7 `identpolhomopol`, Remark
   L320)**: `multidegreePart_satisfiesPoly_of_infinite`,
   `tupleMultidegreePart_satisfiesPoly_of_infinite`, and
   `finite_field_multihomogeneous_counterexample`.
4. **Joint non-vacuity and sharpness witnesses**: `strictUpper3Real_joint_witness`,
   `grabiner_sharpness_witnesses`.

## Source correspondence

- `main.tex` (`arXiv:1304.2451v1`):
  - Theorem 3 (`\ref{identities-in-banach}`, `L150-L152`, `L194-L195`, `L226-L232`, `L388-L394`):
    `ordinaryTIdeal_quotient_idIdeal_eq`, `ordinaryTIdeal_completion_quotient_eq`,
    `identities_in_banach_quotient`, `exists_banach_PI_algebra_with_same_identities`.
  - Theorem 4 (`\ref{banachnilnilpotente}`, `L236-L238`):
    `banach_nil_isNilpotent`, `banach_nil_exists_prod_eq_zero`.
  - Corollary 5 (`\ref{CAnilthenAnilpot}`, `L244-L246`, `L397-L402`):
    `isNilpotent_of_isPrincipalNil_completion`.
  - Corollary 6 (`\ref{quotnilthenAnilp}`, `L250-L256`, `L404-L408`):
    `isNilpotent_of_isPrincipalNil_completion_quotient`.
  - Theorem 7 (`\ref{identpolhomopol}`, `L311-L315`) & finite-field remark (`L320`):
    `multidegreePart_satisfiesPoly_of_infinite`,
    `tupleMultidegreePart_satisfiesPoly_of_infinite`,
    `finite_field_multihomogeneous_counterexample`.
-/

public section

namespace Papers.arxiv_1304_2451

section NilpotenceHelpers

private lemma lift_map {X Y S : Type*} [Semigroup S] (g : Y → S) (f : X → Y)
    (w : FreeSemigroup X) :
    FreeSemigroup.lift g (FreeSemigroup.map f w) = FreeSemigroup.lift (g ∘ f) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => rfl
  | ih2 x u _ ih => simp [ih]

private lemma lift_ofFin_snoc {A : Type*} [NonUnitalRing A] {k : ℕ} (hk : 1 ≤ k)
    (v : Fin k → A) (y : A) :
    FreeSemigroup.lift (Fin.snoc v y) (FreeSemigroup.ofFin (Nat.succ_pos k) id) =
      FreeSemigroup.lift v (FreeSemigroup.ofFin hk id) * y := by
  have heq : (FreeSemigroup.ofFin (Nat.succ_pos k) id : FreeSemigroup (Fin (k + 1))) =
      FreeSemigroup.map Fin.castSucc (FreeSemigroup.ofFin hk id) *
        FreeSemigroup.of (Fin.last k) := by
    apply FreeSemigroup.toFreeMonoid_injective
    rw [map_mul, FreeSemigroup.map_ofFin, FreeSemigroup.toFreeMonoid_ofFin,
      FreeSemigroup.toFreeMonoid_ofFin, FreeSemigroup.toFreeMonoid_of,
      ← FreeMonoid.ofList_singleton, ← FreeMonoid.ofList_append]
    congr 1
    rw [List.ofFn_succ_last]
    rfl
  rw [heq, map_mul, lift_map, FreeSemigroup.lift_of]
  have hcomp : Fin.snoc v y ∘ (Fin.castSucc : Fin k → Fin (k + 1)) = v := funext fun i ↦ by
    simp
  rw [hcomp, Fin.snoc_last]

private def wordProdSubmodule (F A : Type*) [CommRing F] [NonUnitalRing A] [Module F A]
    (k : ℕ) (hk : 1 ≤ k) : Submodule F A :=
  Submodule.span F {z : A | ∃ v : Fin k → A, FreeSemigroup.lift v (FreeSemigroup.ofFin hk id) = z}

private lemma rightPower_le_wordProdSubmodule {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] :
    ∀ {k : ℕ} (hk : 1 ≤ k), NonAssocAlgebra.rightPower F A k ≤ wordProdSubmodule F A k hk
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, hk => by
    rw [NonAssocAlgebra.rightPower_one, top_le_iff, eq_top_iff]
    intro x _
    exact Submodule.subset_span ⟨fun _ ↦ x, by simp [FreeSemigroup.ofFin_one]⟩
  | k + 2, hk => by
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have ih := rightPower_le_wordProdSubmodule (F := F) (A := A) hk1
    rw [NonAssocAlgebra.rightPower_succ F A hk1, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y _
    have hx' : x ∈ wordProdSubmodule F A (k + 1) hk1 := ih hx
    refine Submodule.span_induction
      (p := fun a _ ↦ a * y ∈ wordProdSubmodule F A (k + 2) hk)
      ?_ (by simp) ?_ ?_ hx'
    · rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨Fin.snoc v y, lift_ofFin_snoc hk1 v y⟩
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

private lemma isNilpotent_of_permMonomial_mem_ordinaryTIdeal {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {N : ℕ} (hN : 0 < N)
    (hmem : NonUnitalFreeAlgebra.rename (Fin.val : Fin N → ℕ)
      (NonUnitalFreeAlgebra.permMonomial (R := F) hN 1) ∈
        NonUnitalAlgebra.ordinaryTIdeal F A ℕ) :
    NonAssocAlgebra.IsNilpotent F A := by
  have hprod : ∀ v : Fin N → A, FreeSemigroup.lift v (FreeSemigroup.ofFin hN id) = 0 := by
    intro v
    let v' : ℕ → A := fun k ↦ if hk : k < N then v ⟨k, hk⟩ else 0
    have hvcomp : v' ∘ (Fin.val : Fin N → ℕ) = v := funext fun i ↦ by
      simp [v', i.isLt]
    have hev := (NonUnitalAlgebra.mem_ordinaryTIdeal_iff.mp hmem) v'
    rw [NonUnitalFreeAlgebra.eval_rename_apply, hvcomp,
      NonUnitalFreeAlgebra.eval_permMonomial] at hev
    simpa [NonUnitalFreeAlgebra.permWord_def] using hev
  have hbot : NonAssocAlgebra.rightPower F A N = ⊥ := by
    rw [eq_bot_iff]
    refine (rightPower_le_wordProdSubmodule (F := F) (A := A) hN).trans ?_
    change Submodule.span F _ ≤ ⊥
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    simp [hprod v]
  refine ⟨N, hN, ?_⟩
  rw [NonAssocAlgebra.lowerPower_eq_rightPower_of_assoc F hN, hbot]

private lemma permMonomial_mem_ordinaryTIdeal_of_forall_lift_eq_zero {F B : Type*} [CommRing F]
    [NonUnitalRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]
    {N : ℕ} (hN : 0 < N)
    (hprod : ∀ v : Fin N → B, FreeSemigroup.lift v (FreeSemigroup.ofFin hN id) = 0) :
    NonUnitalFreeAlgebra.rename (Fin.val : Fin N → ℕ)
      (NonUnitalFreeAlgebra.permMonomial (R := F) hN 1) ∈
        NonUnitalAlgebra.ordinaryTIdeal F B ℕ := by
  rw [NonUnitalAlgebra.mem_ordinaryTIdeal_iff]
  intro v
  rw [NonUnitalFreeAlgebra.eval_rename_apply, NonUnitalFreeAlgebra.eval_permMonomial]
  simpa [NonUnitalFreeAlgebra.permWord_def] using hprod (v ∘ Fin.val)

end NilpotenceHelpers

/-! ### 1. Identities in the Banach quotient (Theorem 3) -/

section BanachQuotient

universe u v

/-- Quotient reciprocity for `WithAlgebraNorm p ⧸ idIdeal F A p`:
`Id(F⟨X⟩ / Id(A)) = Id(A)`. -/
theorem ordinaryTIdeal_quotient_idIdeal_eq {F A : Type*} [NormedField F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) :
    NonUnitalAlgebra.ordinaryTIdeal F (WithAlgebraNorm p ⧸ idIdeal F A p) ℕ =
      NonUnitalAlgebra.ordinaryTIdeal F A ℕ := by
  let φ : NonUnitalFreeAlgebra F ℕ →ₙₐ[F] (WithAlgebraNorm p ⧸ idIdeal F A p) :=
    (TwoSidedIdeal.Quotient.mkNonUnitalAlgHom F (idIdeal F A p)).comp (WithAlgebraNorm.toWith p)
  have hφ_surj : Function.Surjective φ :=
    (TwoSidedIdeal.Quotient.mkNonUnitalAlgHom_surjective (F := F) (idIdeal F A p)).comp
      (WithAlgebraNorm.toWith_surjective p)
  ext f
  simp only [NonUnitalAlgebra.mem_ordinaryTIdeal_iff]
  refine ⟨fun hsat ↦ ?_, fun hf v ↦ ?_⟩
  · have hv := hsat (fun x ↦ φ (NonUnitalFreeAlgebra.of x))
    have hcomp : NonUnitalFreeAlgebra.eval (fun x ↦ φ (NonUnitalFreeAlgebra.of x)) = φ := by
      ext x; simp
    rw [hcomp] at hv
    change TwoSidedIdeal.Quotient.mk (idIdeal F A p) (WithAlgebraNorm.toWith p f) = 0 at hv
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_idIdeal_iff,
      WithAlgebraNorm.toWith_val] at hv
    exact hv
  · choose u hu using fun x ↦ hφ_surj (v x)
    have hcomp : φ.comp (NonUnitalFreeAlgebra.eval (R := F) u) =
        NonUnitalFreeAlgebra.eval (R := F) v := by
      ext x; simp [hu x]
    rw [← hcomp, NonUnitalAlgHom.comp_apply]
    have hmem : NonUnitalFreeAlgebra.eval (R := F) u f ∈
        NonUnitalAlgebra.ordinaryTIdeal F A ℕ := by
      rw [NonUnitalAlgebra.mem_ordinaryTIdeal_iff]
      exact hf.comp_nonUnitalAlgHom (NonUnitalFreeAlgebra.eval (R := F) u)
    change TwoSidedIdeal.Quotient.mk (idIdeal F A p)
      (WithAlgebraNorm.toWith p (NonUnitalFreeAlgebra.eval (R := F) u f)) = 0
    rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_idIdeal_iff, WithAlgebraNorm.toWith_val]
    exact hmem

/-- Unconditional `T`-ideal equality for the Banach quotient: for any multihomogeneous norm `p`
on `NonUnitalFreeAlgebra F ℕ` over a complete nontrivially normed field `F`,
`Id(C(F⟨X⟩ / Id(A))) = Id(A)`. -/
theorem ordinaryTIdeal_completion_quotient_eq {F A : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) (hp : IsMultihomogeneousNorm p) :
    NonUnitalAlgebra.ordinaryTIdeal F
        (UniformSpace.Completion (WithAlgebraNorm p ⧸ idIdeal F A p)) ℕ =
      NonUnitalAlgebra.ordinaryTIdeal F A ℕ := by
  have : IsClosed (idIdeal F A p : Set (WithAlgebraNorm p)) := isClosed_idIdeal p hp
  rw [ordinaryTIdeal_completion_eq, ordinaryTIdeal_quotient_idIdeal_eq]

/-- If `p` is a multihomogeneous norm on `NonUnitalFreeAlgebra F ℕ` over a complete nontrivially
normed field `F` and `A` is a PI-algebra, then `C(WithAlgebraNorm p ⧸ idIdeal F A p)` is a
Banach PI-algebra with the same polynomial identities as `A`. -/
theorem identities_in_banach_quotient {F A : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hPI : NonUnitalAlgebra.IsPI F A)
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) (hp : IsMultihomogeneousNorm p) :
    NonUnitalAlgebra.IsPI F (UniformSpace.Completion (WithAlgebraNorm p ⧸ idIdeal F A p)) ∧
      NonUnitalAlgebra.ordinaryTIdeal F
          (UniformSpace.Completion (WithAlgebraNorm p ⧸ idIdeal F A p)) ℕ =
        NonUnitalAlgebra.ordinaryTIdeal F A ℕ := by
  have heq := ordinaryTIdeal_completion_quotient_eq (A := A) p hp
  refine ⟨?_, heq⟩
  rw [NonUnitalAlgebra.isPI_iff_ordinaryTIdeal_ne_bot, heq]
  exact (NonUnitalAlgebra.isPI_iff_ordinaryTIdeal_ne_bot F A).mp hPI

/-- Given any non-unital PI-algebra `A` over a complete nontrivially normed field `F`, there
exists a Banach PI-algebra `B` over `F` satisfying `Id(B) = Id(A)`. -/
theorem exists_banach_PI_algebra_with_same_identities {F : Type u} {A : Type v}
    [NontriviallyNormedField F] [CompleteSpace F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hPI : NonUnitalAlgebra.IsPI F A) :
    ∃ (B : Type u) (_ : NonUnitalNormedRing B) (_ : CompleteSpace B) (_ : NormedSpace F B)
      (_ : IsScalarTower F B B) (_ : SMulCommClass F B B),
      NonUnitalAlgebra.IsPI F B ∧
        NonUnitalAlgebra.ordinaryTIdeal F B ℕ = NonUnitalAlgebra.ordinaryTIdeal F A ℕ := by
  let p := l1FreeNorm F
  have hp : IsMultihomogeneousNorm p := isMultihomogeneousNorm_l1FreeNorm F
  let B := UniformSpace.Completion (WithAlgebraNorm p ⧸ idIdeal F A p)
  have hmain := identities_in_banach_quotient hPI p hp
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hmain⟩

end BanachQuotient

/-! ### 2. Grabiner's theorem and nilpotency corollaries (Theorem 4, Corollaries 5 and 6) -/

section NilpotenceApplications

/-- Every principal-nil Banach algebra over a characteristic-zero nontrivially normed field `F`
is nilpotent (Grabiner 1969). -/
theorem banach_nil_isNilpotent {F B : Type*} [NontriviallyNormedField F] [CharZero F]
    [NonUnitalNormedRing B] [CompleteSpace B] [NormedSpace F B] [IsScalarTower F B B]
    [SMulCommClass F B B] (hnil : NonAssocAlgebra.IsPrincipalNil B) :
    NonAssocAlgebra.IsNilpotent F B :=
  hnil.isNilpotent_of_complete

/-- Every principal-nil Banach algebra `B` over a characteristic-zero nontrivially normed field
`F` satisfies a monomial identity `x_0 * ... * x_{N-1} = 0` for some `N > 0`. -/
theorem banach_nil_exists_prod_eq_zero {F B : Type*} [NontriviallyNormedField F] [CharZero F]
    [NonUnitalNormedRing B] [CompleteSpace B] [NormedSpace F B] [IsScalarTower F B B]
    [SMulCommClass F B B] (hnil : NonAssocAlgebra.IsPrincipalNil B) :
    ∃ (N : ℕ) (hN : 0 < N),
      ∀ v : Fin N → B, FreeSemigroup.lift v (FreeSemigroup.ofFin hN id) = 0 :=
  hnil.exists_lift_ofFin_eq_zero_of_complete (F := F)

/-- If `A` is a normed `F`-algebra over a characteristic-zero nontrivially normed field `F` whose
completion `UniformSpace.Completion A` is principal-nil, then `A` is nilpotent (and hence a
PI-algebra). -/
theorem isNilpotent_of_isPrincipalNil_completion {F A : Type*} [NontriviallyNormedField F]
    [CharZero F] [NonUnitalNormedRing A] [NormedSpace F A] [IsScalarTower F A A]
    [SMulCommClass F A A] (hnil : NonAssocAlgebra.IsPrincipalNil (UniformSpace.Completion A)) :
    NonAssocAlgebra.IsNilpotent F A := by
  obtain ⟨N, hN, hprod⟩ := banach_nil_exists_prod_eq_zero (F := F) hnil
  have hmem : NonUnitalFreeAlgebra.rename (Fin.val : Fin N → ℕ)
      (NonUnitalFreeAlgebra.permMonomial (R := F) hN 1) ∈
        NonUnitalAlgebra.ordinaryTIdeal F (UniformSpace.Completion A) ℕ :=
    permMonomial_mem_ordinaryTIdeal_of_forall_lift_eq_zero hN hprod
  rw [ordinaryTIdeal_completion_eq] at hmem
  exact isNilpotent_of_permMonomial_mem_ordinaryTIdeal hN hmem

/-- If `p` is a multihomogeneous norm on `NonUnitalFreeAlgebra F ℕ` over a characteristic-zero
complete nontrivially normed field `F` and `C(WithAlgebraNorm p ⧸ idIdeal F A p)` is
principal-nil, then `A` is nilpotent. -/
theorem isNilpotent_of_isPrincipalNil_completion_quotient {F A : Type*}
    [NontriviallyNormedField F] [CompleteSpace F] [CharZero F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) (hp : IsMultihomogeneousNorm p)
    (hnil : NonAssocAlgebra.IsPrincipalNil
      (UniformSpace.Completion (WithAlgebraNorm p ⧸ idIdeal F A p))) :
    NonAssocAlgebra.IsNilpotent F A := by
  obtain ⟨N, hN, hprod⟩ := banach_nil_exists_prod_eq_zero (F := F) hnil
  have hmem : NonUnitalFreeAlgebra.rename (Fin.val : Fin N → ℕ)
      (NonUnitalFreeAlgebra.permMonomial (R := F) hN 1) ∈
        NonUnitalAlgebra.ordinaryTIdeal F
          (UniformSpace.Completion (WithAlgebraNorm p ⧸ idIdeal F A p)) ℕ :=
    permMonomial_mem_ordinaryTIdeal_of_forall_lift_eq_zero hN hprod
  rw [ordinaryTIdeal_completion_quotient_eq p hp] at hmem
  exact isNilpotent_of_permMonomial_mem_ordinaryTIdeal hN hmem

end NilpotenceApplications

/-! ### 3. Multihomogeneous invariance over infinite fields (Theorem 7 and Remark) -/

section MultihomogeneousIdentities

/-- Over an infinite field `F`, every multihomogeneous component of a polynomial identity of `A`
is again a polynomial identity of `A`. -/
theorem multidegreePart_satisfiesPoly_of_infinite {F A : Type*} [Field F] [Infinite F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {f : NonUnitalFreeAlgebra F ℕ} (hf : NonUnitalAlgebra.SatisfiesPoly F A f) (d : ℕ →₀ ℕ) :
    NonUnitalAlgebra.SatisfiesPoly F A (NonUnitalFreeAlgebra.multidegreePart f d) :=
  hf.multidegreePart_of_infinite d

/-- Over an infinite field `F`, every multihomogeneous component `tupleMultidegreePart f d` of a
polynomial identity `f` of `A` is again a polynomial identity of `A`. -/
theorem tupleMultidegreePart_satisfiesPoly_of_infinite {F A : Type*} [Field F] [Infinite F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {f : NonUnitalFreeAlgebra F ℕ} (hf : NonUnitalAlgebra.SatisfiesPoly F A f)
    {m : ℕ} (d : Fin m → ℕ) :
    NonUnitalAlgebra.SatisfiesPoly F A (tupleMultidegreePart f d) := by
  rw [tupleMultidegreePart_def]
  exact hf.multidegreePart_of_infinite (tupleToMultidegree d)

/-- Over `ZMod 2`, `x₀^2 - x₀` is a polynomial identity of `ZMod 2`, whereas its multihomogeneous
component `x₀^2` is not. -/
theorem finite_field_multihomogeneous_counterexample :
    let f : NonUnitalFreeAlgebra (ZMod 2) ℕ :=
      NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.of 0 - NonUnitalFreeAlgebra.of 0
    NonUnitalAlgebra.SatisfiesPoly (ZMod 2) (ZMod 2) f ∧
      ¬ NonUnitalAlgebra.SatisfiesPoly (ZMod 2) (ZMod 2)
        (NonUnitalFreeAlgebra.multidegreePart f (Finsupp.single 0 2)) :=
  NonUnitalAlgebra.not_satisfiesPoly_multidegreePart_zmod_two

end MultihomogeneousIdentities

/-! ### 4. Joint non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Joint non-vacuity witness**: over `ℝ`, the noncommutative nil Banach algebra
`NonAssocAlgebra.StrictUpper3Real` together with `l1FreeNorm ℝ` jointly satisfies every standing
and theorem hypothesis (nontriviality, noncommutativity, PI, multihomogeneous norm, closed nonzero
$T$-ideal, principal-nil completion, and principal-nil Banach quotient completion). -/
theorem strictUpper3Real_joint_witness :
    let A := NonAssocAlgebra.StrictUpper3Real
    let p := l1FreeNorm ℝ
    Nontrivial A ∧
      NonAssocAlgebra.StrictUpperMat.shiftMat 3 * NonAssocAlgebra.StrictUpperMat.shiftMat 3 ≠ 0 ∧
      NonUnitalAlgebra.IsPI ℝ A ∧
      IsMultihomogeneousNorm p ∧
      IsClosed (idIdeal ℝ A p : Set (WithAlgebraNorm p)) ∧
      idIdeal ℝ A p ≠ ⊥ ∧
      NonAssocAlgebra.IsPrincipalNil (UniformSpace.Completion A) ∧
      NonAssocAlgebra.IsPrincipalNil
        (UniformSpace.Completion (WithAlgebraNorm p ⧸ idIdeal ℝ A p)) := by
  let A := NonAssocAlgebra.StrictUpper3Real
  let p := l1FreeNorm ℝ
  have hpi : NonUnitalAlgebra.IsPI ℝ A := by
    obtain ⟨N, hN, hprod⟩ :=
      banach_nil_exists_prod_eq_zero (F := ℝ) NonAssocAlgebra.isPrincipalNil_strictUpper3Real
    refine ⟨N, NonUnitalFreeAlgebra.permMonomial hN 1, ⟨NonUnitalFreeAlgebra.permWord hN 1, ?_⟩,
      fun v ↦ ?_⟩
    · simp
    · rw [NonUnitalFreeAlgebra.eval_permMonomial, NonUnitalFreeAlgebra.permWord_def]
      exact hprod v
  have hp : IsMultihomogeneousNorm p := isMultihomogeneousNorm_l1FreeNorm ℝ
  have hclosed_ne := isClosed_idIdeal_and_ne_bot_of_isPI hpi p hp
  let q : NonUnitalFreeAlgebra ℝ ℕ :=
    (NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.of 0) * NonUnitalFreeAlgebra.of 0
  have hq_mem : q ∈ NonUnitalAlgebra.ordinaryTIdeal ℝ A ℕ := by
    intro v
    have hv := NonAssocAlgebra.isPrincipalNil_strictUpper3Real
    have hpow := NonAssocAlgebra.StrictUpperMat.principalPow_self_eq_zero (n := 3) (by decide)
      (v 0)
    have hpow3 : NonAssocAlgebra.principalPow (v 0) 3 = (v 0 * v 0) * v 0 := by
      rw [NonAssocAlgebra.principalPow_succ (v 0) (by decide),
        NonAssocAlgebra.principalPow_succ (v 0) (by decide), NonAssocAlgebra.principalPow_one]
    simpa [q, hpow3] using hpow
  have hnil_comp : NonAssocAlgebra.IsPrincipalNil (UniformSpace.Completion A) := by
    intro z
    refine ⟨3, by decide, ?_⟩
    have hq_comp : q ∈ NonUnitalAlgebra.ordinaryTIdeal ℝ (UniformSpace.Completion A) ℕ := by
      rw [ordinaryTIdeal_completion_eq]
      exact hq_mem
    have hev := (NonUnitalAlgebra.mem_ordinaryTIdeal_iff.mp hq_comp) (fun _ ↦ z)
    have hpow3 : NonAssocAlgebra.principalPow z 3 = (z * z) * z := by
      rw [NonAssocAlgebra.principalPow_succ z (by decide),
        NonAssocAlgebra.principalPow_succ z (by decide), NonAssocAlgebra.principalPow_one]
    simpa [q, hpow3] using hev
  have hnil_quot :
      NonAssocAlgebra.IsPrincipalNil
        (UniformSpace.Completion (WithAlgebraNorm p ⧸ idIdeal ℝ A p)) := by
    intro z
    refine ⟨3, by decide, ?_⟩
    have hq_quot : q ∈ NonUnitalAlgebra.ordinaryTIdeal ℝ
        (UniformSpace.Completion (WithAlgebraNorm p ⧸ idIdeal ℝ A p)) ℕ := by
      rw [ordinaryTIdeal_completion_quotient_eq p hp]
      exact hq_mem
    have hev := (NonUnitalAlgebra.mem_ordinaryTIdeal_iff.mp hq_quot) (fun _ ↦ z)
    have hpow3 : NonAssocAlgebra.principalPow z 3 = (z * z) * z := by
      rw [NonAssocAlgebra.principalPow_succ z (by decide),
        NonAssocAlgebra.principalPow_succ z (by decide), NonAssocAlgebra.principalPow_one]
    simpa [q, hpow3] using hev
  exact ⟨inferInstance, NonAssocAlgebra.strictUpper3Real_shift_sq_ne_zero, hpi, hp,
    hclosed_ne.1, hclosed_ne.2, hnil_comp, hnil_quot⟩

/-- **Sharpness witnesses**: completeness (`StrictUpperDirectSumReal`) and the nil hypothesis
(`ℝ`) are both essential for Grabiner's theorem, while `NonUnitalFreeAlgebra ℝ ℕ` is not a
PI-algebra. -/
theorem grabiner_sharpness_witnesses :
    NonAssocAlgebra.IsPrincipalNil NonAssocAlgebra.StrictUpperDirectSumReal ∧
      ¬ NonAssocAlgebra.IsNilpotent ℝ NonAssocAlgebra.StrictUpperDirectSumReal ∧
      ¬ CompleteSpace NonAssocAlgebra.StrictUpperDirectSumReal ∧
      ¬ NonAssocAlgebra.IsNilpotent ℝ ℝ ∧
      ¬ NonUnitalAlgebra.IsPI ℝ (NonUnitalFreeAlgebra ℝ ℕ) :=
  ⟨NonAssocAlgebra.isPrincipalNil_strictUpperDirectSumReal,
    NonAssocAlgebra.not_isNilpotent_strictUpperDirectSumReal,
    NonAssocAlgebra.not_completeSpace_strictUpperDirectSumReal,
    NonAssocAlgebra.not_isNilpotent_real,
    NonUnitalAlgebra.not_isPI_nonUnitalFreeAlgebra⟩

end Witnesses

end Papers.arxiv_1304_2451
