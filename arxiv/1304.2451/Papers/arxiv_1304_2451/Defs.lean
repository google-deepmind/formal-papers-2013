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

public import PaperLib.Algebra.PolynomialIdentity.NonUnitalHomogeneous
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.Analysis.Normed.Ring.TwoSidedIdeal

/-!
# Definitions for Multihomogeneous Normed Algebras and Polynomial Identities

This module sets up the paper's core definitions inside `namespace Papers.«arxiv-1304.2451»`:

1. **Unbundled non-unital algebra norms (`NonUnitalAlgebraNorm`) and normed-algebra wrapper
   (`WithAlgebraNorm`)**: norms on non-unital associative `F`-algebras supporting multiple
   algebra norms on a single underlying algebra such as `NonUnitalFreeAlgebra F ℕ`.
2. **Multihomogeneous components by tuple multidegree (`tupleToMultidegree`,
   `tupleMultidegreePart`) and Definition 2 multihomogeneous norms (`IsMultihomogeneousNorm`)**:
   matching the paper's tuple notation `f^{(d_1, \dots, d_n)}` and padding/truncation conventions.
3. **Verbal $T$-ideal carrier (`idIdeal`) and quotient normed-space structure** on
   `WithAlgebraNorm p ⧸ I`.

## Main declarations

- `Papers.«arxiv-1304.2451».NonUnitalAlgebraNorm`, `NonUnitalAlgebraNorm.normAlgebraNorm`
- `Papers.«arxiv-1304.2451».WithAlgebraNorm`, `WithAlgebraNorm.toWith`, `WithAlgebraNorm.ofWith`
- `Papers.«arxiv-1304.2451».tupleToMultidegree`, `Papers.«arxiv-1304.2451».tupleMultidegreePart`,
  `Papers.«arxiv-1304.2451».tupleMultidegreeSubmodule`
- `Papers.«arxiv-1304.2451».IsMultihomogeneousNorm`,
  `Papers.«arxiv-1304.2451».isMultihomogeneousNorm_iff_tuple`
- `Papers.«arxiv-1304.2451».idIdeal`, `Papers.«arxiv-1304.2451».instNormedSpaceQuotient`

## Source correspondence

- `main.tex` (`arXiv:1304.2451v1`):
  - Section 1 (`L198-L202`, `L297-L307`, `L334-L339`) & Definition 2 (`L204-L212`):
    `tupleToMultidegree`, `tupleMultidegreePart`, `tupleMultidegreeSubmodule`,
    `IsMultihomogeneousNorm`.
  - Section 2 (`L262-L267`): `NonUnitalAlgebraNorm`, `WithAlgebraNorm`.
  - Section 1 (`L219-L225`) & Section 3 (`L379-L382`): `idIdeal`, `instNormedSpaceQuotient`.
-/

public section

namespace Papers.arxiv_1304_2451

/-! ### 1. Non-unital algebra norms and carrier wrapper -/

/-- An `F`-algebra norm on a non-unital associative `F`-algebra `A`: a subadditive,
submultiplicative, positive-definite real-valued function satisfying `p (r • x) = ‖r‖ * p x`. -/
structure NonUnitalAlgebraNorm (F A : Type*) [SeminormedCommRing F]
    [NonUnitalRing A] [Module F A] where
  /-- Underlying real-valued norm function. -/
  toFun : A → ℝ
  /-- Value at zero is zero. -/
  map_zero' : toFun 0 = 0
  /-- Subadditivity (triangle inequality). -/
  add_le' : ∀ x y : A, toFun (x + y) ≤ toFun x + toFun y
  /-- Sign invariance. -/
  neg' : ∀ x : A, toFun (-x) = toFun x
  /-- Submultiplicativity. -/
  mul_le' : ∀ x y : A, toFun (x * y) ≤ toFun x * toFun y
  /-- Definiteness. -/
  eq_zero_of_map_eq_zero' : ∀ x : A, toFun x = 0 → x = 0
  /-- Compatibility with scalar multiplication. -/
  smul' : ∀ (r : F) (x : A), toFun (r • x) = ‖r‖ * toFun x

namespace NonUnitalAlgebraNorm

section Basic

variable {F A : Type*} [SeminormedCommRing F] [NonUnitalRing A] [Module F A]

instance instFunLike : FunLike (NonUnitalAlgebraNorm F A) A ℝ where
  coe p := p.toFun
  coe_injective p q h := by
    cases p
    cases q
    congr

instance instRingNormClass : RingNormClass (NonUnitalAlgebraNorm F A) A ℝ where
  map_zero p := p.map_zero'
  map_add_le_add p := p.add_le'
  map_mul_le_mul p := p.mul_le'
  map_neg_eq_map p := p.neg'
  eq_zero_of_map_eq_zero p := p.eq_zero_of_map_eq_zero' _

instance instSeminormClass : SeminormClass (NonUnitalAlgebraNorm F A) F A where
  map_zero p := p.map_zero'
  map_add_le_add p := p.add_le'
  map_neg_eq_map p := p.neg'
  map_smul_eq_mul p := p.smul'

@[ext]
theorem ext {p q : NonUnitalAlgebraNorm F A} (h : ∀ x : A, p x = q x) : p = q :=
  DFunLike.ext p q h

/-- Reinterpret a `NonUnitalAlgebraNorm F A` as a Mathlib `RingNorm A`. -/
def toRingNorm (p : NonUnitalAlgebraNorm F A) : RingNorm A where
  toFun := p
  map_zero' := p.map_zero'
  add_le' := p.add_le'
  neg' := p.neg'
  mul_le' := p.mul_le'
  eq_zero_of_map_eq_zero' := p.eq_zero_of_map_eq_zero'

@[simp]
theorem toRingNorm_apply (p : NonUnitalAlgebraNorm F A) (x : A) :
    p.toRingNorm x = p x := by
  unfold toRingNorm
  rfl

/-- Reinterpret a `NonUnitalAlgebraNorm F A` as a Mathlib `Seminorm F A`. -/
def toSeminorm (p : NonUnitalAlgebraNorm F A) : Seminorm F A where
  toFun := p
  map_zero' := p.map_zero'
  add_le' := p.add_le'
  neg' := p.neg'
  smul' := p.smul'

@[simp]
theorem toSeminorm_apply (p : NonUnitalAlgebraNorm F A) (x : A) :
    p.toSeminorm x = p x := by
  unfold toSeminorm
  rfl

end Basic

/-- The canonical `NonUnitalAlgebraNorm F A` extracted from a normed `F`-algebra `A`. -/
noncomputable def normAlgebraNorm (F A : Type*) [NormedField F] [NonUnitalNormedRing A]
    [NormedSpace F A] : NonUnitalAlgebraNorm F A where
  toFun := norm
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  mul_le' := norm_mul_le
  eq_zero_of_map_eq_zero' _ := norm_eq_zero.mp
  smul' := norm_smul

@[simp]
theorem normAlgebraNorm_apply {F A : Type*} [NormedField F] [NonUnitalNormedRing A]
    [NormedSpace F A] (x : A) :
    normAlgebraNorm F A x = ‖x‖ := by
  unfold normAlgebraNorm
  rfl

end NonUnitalAlgebraNorm

/-- Wrapper type equipping a non-unital `F`-algebra `A` with the normed-algebra topology
induced by an explicit `p : NonUnitalAlgebraNorm F A`. -/
@[ext]
structure WithAlgebraNorm {F A : Type*} [SeminormedCommRing F] [NonUnitalRing A] [Module F A]
    (p : NonUnitalAlgebraNorm F A) where
  /-- Underlying element of `A`. -/
  val : A

namespace WithAlgebraNorm

section Instances

variable {F A : Type*} [SeminormedCommRing F] [NonUnitalRing A] [Module F A]
  (p : NonUnitalAlgebraNorm F A)

instance : Zero (WithAlgebraNorm p) := ⟨⟨0⟩⟩
instance : Add (WithAlgebraNorm p) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (WithAlgebraNorm p) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (WithAlgebraNorm p) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul F (WithAlgebraNorm p) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance : Mul (WithAlgebraNorm p) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
instance : Norm (WithAlgebraNorm p) := ⟨fun x ↦ p x.val⟩

@[simp] theorem val_zero : (0 : WithAlgebraNorm p).val = 0 := rfl
@[simp] theorem val_add (x y : WithAlgebraNorm p) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : WithAlgebraNorm p) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : WithAlgebraNorm p) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_smul (r : F) (x : WithAlgebraNorm p) : (r • x).val = r • x.val := rfl
@[simp] theorem val_mul (x y : WithAlgebraNorm p) : (x * y).val = x.val * y.val := rfl

theorem norm_def (x : WithAlgebraNorm p) : ‖x‖ = p x.val := rfl

instance : NonUnitalRing (WithAlgebraNorm p) where
  add_assoc a b c := by ext; simp [add_assoc]
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  neg_add_cancel a := by ext; simp
  sub_eq_add_neg a b := by ext; simp [sub_eq_add_neg]
  add_comm a b := by ext; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by ext; simp [mul_add]
  right_distrib a b c := by ext; simp [add_mul]
  zero_mul a := by ext; simp
  mul_zero a := by ext; simp
  mul_assoc a b c := by ext; simp [mul_assoc]

instance : Module F (WithAlgebraNorm p) where
  one_smul a := by ext; simp
  mul_smul r s a := by ext; simp [mul_smul]
  smul_zero r := by ext; simp
  smul_add r a b := by ext; simp [smul_add]
  add_smul r s a := by ext; simp [add_smul]
  zero_smul a := by ext; simp

instance [IsScalarTower F A A] : IsScalarTower F (WithAlgebraNorm p) (WithAlgebraNorm p) where
  smul_assoc r a b := by ext; simp [smul_mul_assoc]

instance [SMulCommClass F A A] : SMulCommClass F (WithAlgebraNorm p) (WithAlgebraNorm p) where
  smul_comm r a b := by ext; simp [mul_smul_comm]

noncomputable instance : NonUnitalNormedRing (WithAlgebraNorm p) :=
  let g : NormedAddCommGroup (WithAlgebraNorm p) :=
    AddGroupNorm.toNormedAddCommGroup
      { toFun := fun x ↦ p x.val
        map_zero' := by simp [map_zero]
        add_le' := fun x y ↦ by simpa using map_add_le_add p x.val y.val
        neg' := fun x ↦ by simp [map_neg_eq_map p]
        eq_zero_of_map_eq_zero' := fun x hx ↦ by
          ext; simpa using p.eq_zero_of_map_eq_zero' x.val hx }
  { toMetricSpace := g.toMetricSpace
    dist_eq := g.dist_eq
    norm_mul_le := fun x y ↦ map_mul_le_mul p x.val y.val }

instance {K : Type*} [NormedField K] [Module K A] (q : NonUnitalAlgebraNorm K A) :
    NormedSpace K (WithAlgebraNorm q) where
  norm_smul_le r x := by
    change q (r • x.val) ≤ ‖r‖ * q x.val
    exact (map_smul_eq_mul q r x.val).le

/-- Canonical non-unital `F`-algebra homomorphism `A →ₙₐ[F] WithAlgebraNorm p`. -/
def toWith : A →ₙₐ[F] WithAlgebraNorm p where
  toFun := WithAlgebraNorm.mk
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical non-unital `F`-algebra homomorphism `WithAlgebraNorm p →ₙₐ[F] A`. -/
def ofWith : WithAlgebraNorm p →ₙₐ[F] A where
  toFun := WithAlgebraNorm.val
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toWith_val (a : A) : (toWith p a).val = a := by unfold toWith; rfl
@[simp] theorem toWith_val_eq (x : WithAlgebraNorm p) : toWith p x.val = x := by
  unfold toWith; rfl
@[simp] theorem ofWith_apply (x : WithAlgebraNorm p) : ofWith p x = x.val := by
  unfold ofWith; rfl
/-- Left inverse identity `ofWith p (toWith p a) = a`. -/
theorem ofWith_toWith (a : A) : ofWith p (toWith p a) = a := by
  unfold ofWith toWith; rfl

/-- Right inverse identity `toWith p (ofWith p x) = x`. -/
theorem toWith_ofWith (x : WithAlgebraNorm p) : toWith p (ofWith p x) = x := by
  unfold ofWith toWith; rfl
@[simp] theorem norm_toWith (a : A) : ‖toWith p a‖ = p a := by
  rw [norm_def, toWith_val]

/-- `WithAlgebraNorm.toWith p` is surjective. -/
theorem toWith_surjective : Function.Surjective (toWith p) := fun x ↦ ⟨x.val, by
  unfold toWith; rfl⟩

/-- `WithAlgebraNorm.toWith p` is injective. -/
theorem toWith_injective : Function.Injective (toWith p) := fun _ _ h ↦ by
  have := congrArg val h
  simpa using this

/-- `WithAlgebraNorm.ofWith p` is surjective. -/
theorem ofWith_surjective : Function.Surjective (ofWith p) := fun a ↦ ⟨toWith p a, by simp⟩

/-- `WithAlgebraNorm.ofWith p` is injective. -/
theorem ofWith_injective : Function.Injective (ofWith p) := fun _ _ h ↦
  WithAlgebraNorm.ext (by simpa using h)

/-- Canonical `F`-linear equivalence `A ≃ₗ[F] WithAlgebraNorm p`. -/
def toWithLinearEquiv : A ≃ₗ[F] WithAlgebraNorm p where
  toFun := toWith p
  invFun := ofWith p
  left_inv := ofWith_toWith p
  right_inv := toWith_ofWith p
  map_add' := map_add (toWith p)
  map_smul' := map_smul (toWith p)

@[simp] theorem toWithLinearEquiv_apply (a : A) :
    toWithLinearEquiv p a = toWith p a := by
  unfold toWithLinearEquiv; rfl

@[simp] theorem toWithLinearEquiv_symm_apply (x : WithAlgebraNorm p) :
    (toWithLinearEquiv p).symm x = ofWith p x := by
  unfold toWithLinearEquiv; rfl

/-- Canonical non-unital ring equivalence `A ≃+* WithAlgebraNorm p`. -/
def toWithRingEquiv : A ≃+* WithAlgebraNorm p where
  toFun := toWith p
  invFun := ofWith p
  left_inv := ofWith_toWith p
  right_inv := toWith_ofWith p
  map_mul' := map_mul (toWith p)
  map_add' := map_add (toWith p)

@[simp] theorem toWithRingEquiv_apply (a : A) : toWithRingEquiv p a = toWith p a := by
  unfold toWithRingEquiv; rfl

@[simp] theorem toWithRingEquiv_symm_apply (x : WithAlgebraNorm p) :
    (toWithRingEquiv p).symm x = ofWith p x := by
  unfold toWithRingEquiv; rfl

end Instances

end WithAlgebraNorm

/-! ### 2. Tuple multidegrees and multihomogeneous norms -/

section Multidegree

/-- Embed a finite multidegree tuple `(d₀, ..., d_{m-1}) : Fin m → ℕ` into `ℕ →₀ ℕ` by
padding all higher variable indices `k ≥ m` with `0`. -/
noncomputable def tupleToMultidegree {m : ℕ} (d : Fin m → ℕ) : ℕ →₀ ℕ :=
  ∑ i : Fin m, Finsupp.single (i : ℕ) (d i)

theorem tupleToMultidegree_def {m : ℕ} (d : Fin m → ℕ) :
    tupleToMultidegree d = ∑ i : Fin m, Finsupp.single (i : ℕ) (d i) := by
  unfold tupleToMultidegree; rfl

@[simp]
theorem tupleToMultidegree_apply_lt {m : ℕ} (d : Fin m → ℕ) {k : ℕ} (hk : k < m) :
    tupleToMultidegree d k = d ⟨k, hk⟩ := by
  classical
  rw [tupleToMultidegree_def, Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hne
    have hne' : (i : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
    simp [hne']
  · intro hnot
    exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin m)) hnot

@[simp]
theorem tupleToMultidegree_apply_ge {m : ℕ} (d : Fin m → ℕ) {k : ℕ} (hk : m ≤ k) :
    tupleToMultidegree d k = 0 := by
  classical
  rw [tupleToMultidegree_def, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : (i : ℕ) ≠ k := by omega
  simp [hne]

/-- The multihomogeneous component `f^{(d₀, ..., d_{m-1})}` of `f : NonUnitalFreeAlgebra R ℕ`
associated to a tuple multidegree `d : Fin m → ℕ`. -/
noncomputable def tupleMultidegreePart {R : Type*} [CommSemiring R] {m : ℕ}
    (f : NonUnitalFreeAlgebra R ℕ) (d : Fin m → ℕ) : NonUnitalFreeAlgebra R ℕ :=
  NonUnitalFreeAlgebra.multidegreePart f (tupleToMultidegree d)

theorem tupleMultidegreePart_def {R : Type*} [CommSemiring R] {m : ℕ}
    (f : NonUnitalFreeAlgebra R ℕ) (d : Fin m → ℕ) :
    tupleMultidegreePart f d = NonUnitalFreeAlgebra.multidegreePart f (tupleToMultidegree d) := by
  unfold tupleMultidegreePart; rfl

/-- The `F`-submodule `F⟨X⟩^{(d₀, ..., d_{m-1})}` of polynomials multihomogeneous of tuple
multidegree `d : Fin m → ℕ`. -/
noncomputable def tupleMultidegreeSubmodule (F : Type*) [Field F] {m : ℕ} (d : Fin m → ℕ) :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  NonUnitalFreeAlgebra.multidegreeSubmodule F ℕ (tupleToMultidegree d)

theorem tupleMultidegreeSubmodule_def (F : Type*) [Field F] {m : ℕ} (d : Fin m → ℕ) :
    tupleMultidegreeSubmodule F d =
      NonUnitalFreeAlgebra.multidegreeSubmodule F ℕ (tupleToMultidegree d) := by
  unfold tupleMultidegreeSubmodule; rfl

/-- A `NonUnitalAlgebraNorm` on `NonUnitalFreeAlgebra F ℕ` is **multihomogeneous** (making
`NonUnitalFreeAlgebra F ℕ` an MN-algebra) if `p (f^{(d)}) ≤ p f` for every polynomial `f` and
every multidegree `d : ℕ →₀ ℕ`. -/
def IsMultihomogeneousNorm {F : Type*} [SeminormedCommRing F]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) : Prop :=
  ∀ (f : NonUnitalFreeAlgebra F ℕ) (d : ℕ →₀ ℕ),
    p (NonUnitalFreeAlgebra.multidegreePart f d) ≤ p f

theorem isMultihomogeneousNorm_def {F : Type*} [SeminormedCommRing F]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) :
    IsMultihomogeneousNorm p =
      (∀ (f : NonUnitalFreeAlgebra F ℕ) (d : ℕ →₀ ℕ),
        p (NonUnitalFreeAlgebra.multidegreePart f d) ≤ p f) := by
  unfold IsMultihomogeneousNorm; rfl

/-- Equivalence between `IsMultihomogeneousNorm p` (indexed by `ℕ →₀ ℕ`) and the finite-tuple
multidegree condition `p (tupleMultidegreePart f d) ≤ p f` over all `m : ℕ` and `d : Fin m → ℕ`. -/
theorem isMultihomogeneousNorm_iff_tuple {F : Type*} [SeminormedCommRing F]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) :
    IsMultihomogeneousNorm p ↔
      ∀ (f : NonUnitalFreeAlgebra F ℕ) (m : ℕ) (d : Fin m → ℕ),
        p (tupleMultidegreePart f d) ≤ p f := by
  refine ⟨fun hp f m d ↦ hp f (tupleToMultidegree d), fun ht f d ↦ ?_⟩
  let m := d.support.sup id + 1
  let d' : Fin m → ℕ := fun i ↦ d i.1
  have hd : tupleToMultidegree d' = d := by
    ext k
    by_cases hk : k < m
    · rw [tupleToMultidegree_apply_lt d' hk]
    · rw [tupleToMultidegree_apply_ge d' (Nat.le_of_not_lt hk)]
      symm
      refine Finsupp.notMem_support_iff.mp fun hmem ↦ hk ?_
      have hle : k ≤ d.support.sup id := Finset.le_sup (f := id) hmem
      omega
  simpa [tupleMultidegreePart_def, hd] using ht f m d'

end Multidegree

/-! ### 3. Verbal $T$-ideal carrier and quotient normed space -/

section IdealQuotient

/-- The verbal $T$-ideal `Id(A)` embedded as a `TwoSidedIdeal` of `WithAlgebraNorm p` for
`p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)`. -/
noncomputable def idIdeal (F A : Type*) [SeminormedCommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) :
    TwoSidedIdeal (WithAlgebraNorm p) :=
  (NonUnitalAlgebra.ordinaryTwoSidedIdeal F A ℕ).comap
    (NonUnitalRingHomClass.toNonUnitalRingHom (WithAlgebraNorm.ofWith p :
      WithAlgebraNorm p →ₙₐ[F] NonUnitalFreeAlgebra F ℕ))

@[simp]
theorem mem_idIdeal_iff {F A : Type*} [SeminormedCommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)} {x : WithAlgebraNorm p} :
    x ∈ idIdeal F A p ↔ NonUnitalAlgebra.SatisfiesPoly F A x.val := by
  unfold idIdeal
  rw [TwoSidedIdeal.mem_comap, NonUnitalAlgebra.mem_ordinaryTwoSidedIdeal_iff]
  change NonUnitalAlgebra.SatisfiesPoly F A (WithAlgebraNorm.ofWith p x) ↔ _
  rw [WithAlgebraNorm.ofWith_apply]

/-- Scalar multiplication invariance of `idIdeal F A p`. -/
instance instIsSMulInvariantIdIdeal (F A : Type*) [SeminormedCommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) :
    (idIdeal F A p).IsSMulInvariant F :=
  ⟨fun r {_} hx ↦ by
    rw [mem_idIdeal_iff] at hx ⊢
    rw [WithAlgebraNorm.val_smul]
    exact hx.smul r⟩

/-- Quotient normed-space structure on `WithAlgebraNorm p ⧸ I` over a normed field `F`. -/
noncomputable instance instNormedSpaceQuotient {F A : Type*} [NormedField F] [NonUnitalRing A]
    [Module F A] (p : NonUnitalAlgebraNorm F A) (I : TwoSidedIdeal (WithAlgebraNorm p))
    [I.IsSMulInvariant F] : NormedSpace F (WithAlgebraNorm p ⧸ I) where
  norm_smul_le r x := by
    by_cases hr : r = 0
    · subst hr; simp
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
      obtain ⟨a, rfl, ha⟩ := TwoSidedIdeal.Quotient.exists_norm_mk_lt x (div_pos hε hr_pos)
      calc
        ‖r • TwoSidedIdeal.Quotient.mk I a‖ = ‖TwoSidedIdeal.Quotient.mk I (r • a)‖ := by
          rw [TwoSidedIdeal.Quotient.mk_smul]
        _ ≤ ‖r • a‖ := TwoSidedIdeal.Quotient.norm_mk_le I (r • a)
        _ = ‖r‖ * ‖a‖ := norm_smul r a
        _ ≤ ‖r‖ * (‖TwoSidedIdeal.Quotient.mk I a‖ + ε / ‖r‖) :=
          mul_le_mul_of_nonneg_left ha.le hr_pos.le
        _ = ‖r‖ * ‖TwoSidedIdeal.Quotient.mk I a‖ + ε := by
          rw [mul_add, mul_div_cancel₀ _ hr_pos.ne']

end IdealQuotient

end Papers.arxiv_1304_2451
