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

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Width-2 Branching Programs and Pseudorandomness

Core definitions for the formalization of *Pseudorandomness for Width-2 Branching Programs*
(Andrej Bogdanov, Zeev Dvir, Elad Verbin, Amir Yehudayoff, *Theory of Computing* 9(7), 2013,
DOI: `10.4086/toc.2013.v009a007`), built directly on canonical `Cslib` and `CslibFrontier`
carriers (`BitString`, `BooleanFunction`, `Fools`, `lowDegree`, `PMF.iid`, and De Morgan
`Circuit`).

## Main definitions

* `Papers.«toc-v009a007».IsEpsPseudorandom`: a distribution `D` on `{0,1}^n` that `ε`-fools every
  Boolean function in a class `C`.
* `Papers.«toc-v009a007».IsEpsPRG`: a generator `G : {0,1}^m → {0,1}^n` whose output distribution
  is `ε`-pseudorandom against `C`.
* `Papers.«toc-v009a007».F2PolyClass`: Boolean functions of `𝔽₂`-degree at most `k`.
* `Papers.«toc-v009a007».LinearClass`: homogeneous linear functions `x ↦ ⟨a, x⟩` over `𝔽₂^n`.
* `Papers.«toc-v009a007».Width2BP`: a `(k, t, n)`-2BP (width-2 layered branching program of
  length `t` reading `k` bits per transition).
* `Papers.«toc-v009a007».Width2BPClass`: Boolean functions computed by a `(k, t, n)`-2BP.
* `Papers.«toc-v009a007».sumOfCopies`: the `𝔽₂^n`-sum (XOR convolution) of `k` independent copies
  of a distribution `D`.
* `Papers.«toc-v009a007».BoundedFanInCircuitClass`: Boolean functions computed by De Morgan
  circuits (`and`, `or`, `not`, `const`, fan-in at most 2) of bounded depth and size.
-/

public section

namespace Papers.toc_v009a007

open Finset Cslib Cslib.BitString Cslib.Circuits
open scoped BigOperators

/-! ### Pseudorandom distributions and generators (Section 1) -/

/-- A distribution `D` on `{0, 1}^n` is `ε`-pseudorandom against a class `C` of Boolean functions
if `|Pr_{x ~ D}[f x = true] - Pr_{x ~ U}[f x = true]| ≤ ε` for every `f ∈ C`. -/
def IsEpsPseudorandom {n : ℕ} (D : PMF (BitString n)) (ε : ℝ)
    (C : Set (BooleanFunction n)) : Prop :=
  ∀ f ∈ C, Fools D ε fun x => bitVal ℝ (f x)

/-- Characterization of `IsEpsPseudorandom` in terms of `Fools`. -/
theorem isEpsPseudorandom_iff {n : ℕ} {D : PMF (BitString n)} {ε : ℝ}
    {C : Set (BooleanFunction n)} :
    IsEpsPseudorandom D ε C ↔ ∀ f ∈ C, Fools D ε fun x => bitVal ℝ (f x) :=
  Iff.rfl

/-- A map `G : {0, 1}^m → {0, 1}^n` is an `ε`-pseudorandom generator (PRG) against `C` if the
distribution `G(s)` for uniform `s ~ {0, 1}^m` is `ε`-pseudorandom against `C`. -/
def IsEpsPRG {m n : ℕ} (G : BitString m → BitString n) (ε : ℝ)
    (C : Set (BooleanFunction n)) : Prop :=
  IsEpsPseudorandom ((Cslib.Probability.PMF.uniformOfFintype (BitString m)).map G) ε C

/-- Characterization of `IsEpsPRG` in terms of `IsEpsPseudorandom`. -/
theorem isEpsPRG_iff {m n : ℕ} {G : BitString m → BitString n} {ε : ℝ}
    {C : Set (BooleanFunction n)} :
    IsEpsPRG G ε C ↔
      IsEpsPseudorandom ((Cslib.Probability.PMF.uniformOfFintype (BitString m)).map G) ε C :=
  Iff.rfl

/-- Probability of `f x = true` under `D` equals the expectation of `bitVal ℝ (f x)` under `D`. -/
theorem sum_mul_bitVal_eq_prob {n : ℕ} (D : PMF (BitString n)) (f : BooleanFunction n) :
    ∑ x, (D x).toReal * bitVal ℝ (f x) = (D.toOuterMeasure {x | f x = true}).toReal := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine sum_congr rfl fun x _ => ?_
  simp only [Set.mem_ofPred_eq]
  by_cases hfx : f x = true <;> simp [hfx, bitVal]

/-- Uniform probability of `f x = true` equals the uniform expectation of `bitVal ℝ (f x)`. -/
theorem expect_bitVal_eq_prob_uniform {n : ℕ} (f : BooleanFunction n) :
    𝔼 x : BitString n, bitVal ℝ (f x) =
      ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {x | f x = true}).toReal := by
  rw [← sum_uniformOfFintype_mul, sum_mul_bitVal_eq_prob]

/-- Characterization of `IsEpsPseudorandom` directly in terms of event probabilities. -/
theorem isEpsPseudorandom_iff_prob {n : ℕ} {D : PMF (BitString n)} {ε : ℝ}
    {C : Set (BooleanFunction n)} :
    IsEpsPseudorandom D ε C ↔
      ∀ f ∈ C, |(D.toOuterMeasure {x | f x = true}).toReal -
        ((Cslib.Probability.PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {x | f x = true}).toReal| ≤ ε := by
  simp only [IsEpsPseudorandom, Fools, sum_mul_bitVal_eq_prob, expect_bitVal_eq_prob_uniform]

/-- Monotonicity of `IsEpsPseudorandom` in the error parameter `ε`. -/
theorem IsEpsPseudorandom.mono_eps {n : ℕ} {D : PMF (BitString n)} {ε δ : ℝ}
    {C : Set (BooleanFunction n)} (h : IsEpsPseudorandom D ε C) (hεδ : ε ≤ δ) :
    IsEpsPseudorandom D δ C :=
  fun f hf => (h f hf).mono hεδ

/-- Antitonicity of `IsEpsPseudorandom` in the function class `C`. -/
theorem IsEpsPseudorandom.mono_class {n : ℕ} {D : PMF (BitString n)} {ε : ℝ}
    {C₁ C₂ : Set (BooleanFunction n)} (h : IsEpsPseudorandom D ε C₂) (hC : C₁ ⊆ C₂) :
    IsEpsPseudorandom D ε C₁ :=
  fun f hf => h f (hC hf)

/-- For every Boolean function `f`, twice the acceptance-probability gap between `D` and uniform
equals the `±1`-expectation gap `|E_D[(-1)^f] - E_U[(-1)^f]|` (Section 2.1). -/
theorem two_mul_abs_bitVal_sub_eq_abs_signVal_sub {n : ℕ} (D : PMF (BitString n))
    (f : BooleanFunction n) :
    2 * |∑ x, (D x).toReal * bitVal ℝ (f x) - 𝔼 x, bitVal ℝ (f x)| =
      |∑ x, (D x).toReal * signVal (f x) - 𝔼 x, signVal (f x)| := by
  have h1 : ∑ x, (D x).toReal * signVal (f x) =
      1 - 2 * ∑ x, (D x).toReal * bitVal ℝ (f x) := by
    simp only [signVal_eq_one_sub_two_mul_bitVal, mul_sub, mul_one, sum_sub_distrib,
      Cslib.Probability.PMF.sum_toReal, mul_sum]
    congr 1
    exact sum_congr rfl fun x _ => by ring
  have h2 : 𝔼 x : BitString n, signVal (f x) = 1 - 2 * 𝔼 x, bitVal ℝ (f x) := by
    simp only [signVal_eq_one_sub_two_mul_bitVal, expect_sub_distrib, expect_const univ_nonempty,
      Fintype.expect_eq_sum_div_card, ← mul_sum, mul_div_assoc]
  rw [h1, h2]
  have hsub :
      1 - 2 * ∑ x, (D x).toReal * bitVal ℝ (f x) - (1 - 2 * 𝔼 x, bitVal ℝ (f x)) =
        -(2 * (∑ x, (D x).toReal * bitVal ℝ (f x) - 𝔼 x, bitVal ℝ (f x))) := by ring
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-! ### Degree-`k` polynomials and linear functions over `𝔽₂` -/

/-- The class of Boolean functions `f : {0, 1}^n → {0, 1}` of degree at most `k` over `𝔽₂`,
defined via `Cslib.BitString.lowDegree (ZMod 2) (Fin n) k`. -/
def F2PolyClass (n k : ℕ) : Set (BooleanFunction n) :=
  {f | (fun x => bitVal (ZMod 2) (f x)) ∈ lowDegree (ZMod 2) (Fin n) k}

/-- Membership characterization for `F2PolyClass`. -/
theorem mem_f2PolyClass_iff {n k : ℕ} {f : BooleanFunction n} :
    f ∈ F2PolyClass n k ↔ (fun x => bitVal (ZMod 2) (f x)) ∈ lowDegree (ZMod 2) (Fin n) k :=
  Iff.rfl

/-- Evaluating `MvPolynomial.aeval` pointwise at a bitstring `x` agrees with `MvPolynomial.eval`. -/
private theorem aeval_bitVal_apply {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    MvPolynomial.aeval (fun i (y : BitString n) => bitVal (ZMod 2) (y i)) p x =
      MvPolynomial.eval (fun i => bitEquiv.symm (x i)) p := by
  have h := MvPolynomial.hom_eval₂ p (algebraMap (ZMod 2) (BitString n → ZMod 2))
    (Pi.evalRingHom (fun _ : BitString n => ZMod 2) x)
    (fun i y => bitVal (ZMod 2) (y i))
  have hid : (Pi.evalRingHom (fun _ : BitString n => ZMod 2) x).comp
      (algebraMap (ZMod 2) (BitString n → ZMod 2)) = RingHom.id (ZMod 2) :=
    RingHom.ext fun _ => rfl
  rw [hid] at h
  change MvPolynomial.eval₂ (algebraMap (ZMod 2) (BitString n → ZMod 2))
      (fun i y => bitVal (ZMod 2) (y i)) p x =
    MvPolynomial.eval₂ (RingHom.id (ZMod 2)) (fun i => bitEquiv.symm (x i)) p
  simpa only [Pi.evalRingHom_apply, Function.comp_def, bitEquiv_symm_apply] using h

/-- `F2PolyClass n k` consists exactly of functions represented by multivariate polynomials in
`𝔽₂[x₁, …, xₙ]` of total degree at most `k`. -/
theorem mem_f2PolyClass_iff_mvPolynomial {n k : ℕ} {f : BooleanFunction n} :
    f ∈ F2PolyClass n k ↔
      ∃ p : MvPolynomial (Fin n) (ZMod 2), p.totalDegree ≤ k ∧
        ∀ x : BitString n,
          bitEquiv (MvPolynomial.eval (fun i => bitEquiv.symm (x i)) p) = f x := by
  simp only [F2PolyClass, Set.mem_ofPred_eq, lowDegree_eq_map_restrictTotalDegree,
    Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    refine ⟨p, hp, fun x => ?_⟩
    have hx := congrFun hpeq x
    simp only [AlgHom.toLinearMap_apply] at hx
    rw [← aeval_bitVal_apply p x, hx]
    cases f x <;> rfl
  · rintro ⟨p, hp, hpeq⟩
    refine ⟨p, hp, funext fun x => ?_⟩
    simp only [AlgHom.toLinearMap_apply, aeval_bitVal_apply]
    have hfx := congrArg bitEquiv.symm (hpeq x)
    rw [bitEquiv.symm_apply_apply, bitEquiv_symm_apply] at hfx
    exact hfx

/-- Constant functions belong to `F2PolyClass n k` for every `k`. -/
theorem const_mem_f2PolyClass (n k : ℕ) (b : Bool) :
    (fun _ : BitString n => b) ∈ F2PolyClass n k :=
  const_mem_lowDegree (R := ZMod 2) (ι := Fin n) k (bitVal (ZMod 2) b)

/-- Pointwise XOR of two degree-`≤ k` Boolean functions over `𝔽₂` has degree at most `k`. -/
theorem xor_mem_f2PolyClass {n k : ℕ} {f g : BooleanFunction n}
    (hf : f ∈ F2PolyClass n k) (hg : g ∈ F2PolyClass n k) :
    (fun x => f x ^^ g x) ∈ F2PolyClass n k := by
  have hadd : (fun x => bitVal (ZMod 2) (f x ^^ g x)) =
      (fun x => bitVal (ZMod 2) (f x)) + (fun x => bitVal (ZMod 2) (g x)) := by
    funext x
    simp only [Pi.add_apply]
    cases f x <;> cases g x <;> decide
  rw [F2PolyClass, Set.mem_ofPred_eq, hadd]
  exact Submodule.add_mem _ hf hg

/-- Pointwise AND of functions of degrees at most `a` and `b` over `𝔽₂` has degree at most
`a + b`. -/
theorem and_mem_f2PolyClass {n a b : ℕ} {f g : BooleanFunction n}
    (hf : f ∈ F2PolyClass n a) (hg : g ∈ F2PolyClass n b) :
    (fun x => f x && g x) ∈ F2PolyClass n (a + b) := by
  have hmul : (fun x => bitVal (ZMod 2) (f x && g x)) =
      (fun x => bitVal (ZMod 2) (f x)) * (fun x => bitVal (ZMod 2) (g x)) := by
    funext x
    simp only [Pi.mul_apply]
    cases f x <;> cases g x <;> decide
  rw [F2PolyClass, Set.mem_ofPred_eq, hmul]
  exact mul_mem_lowDegree hf hg

/-- Pullback of a low-degree function along any coordinate map `ρ : ι → κ` preserves degree. -/
theorem comp_mem_lowDegree {R : Type*} [CommRing R] {ι κ : Type*} {D : ℕ}
    (ρ : ι → κ) {h : (ι → Bool) → R} (hh : h ∈ lowDegree R ι D) :
    (fun x : κ → Bool => h (x ∘ ρ)) ∈ lowDegree R κ D := by
  classical
  refine (Submodule.span_le.2 ?_ : lowDegree R ι D ≤
    (lowDegree R κ D).comap (LinearMap.funLeft R R fun (x : κ → Bool) => x ∘ ρ)) hh
  rintro _ ⟨S, hS, rfl⟩
  change (fun x : κ → Bool => monomial R S (x ∘ ρ)) ∈ lowDegree R κ D
  have heq : (fun x : κ → Bool => monomial R S (x ∘ ρ)) = monomial R (S.image ρ) := by
    funext x
    simp only [monomial_apply, Function.comp_apply, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  rw [heq]
  exact monomial_mem_lowDegree (card_image_le.trans hS)

/-- Any Boolean function depending only on `k` coordinates `x ∘ ρ` has `𝔽₂`-degree at most `k`. -/
theorem comp_mem_f2PolyClass {n k : ℕ} (ρ : Fin k → Fin n) (p : BitString k → Bool) :
    (fun x : BitString n => p (x ∘ ρ)) ∈ F2PolyClass n k := by
  have hp : (fun y : BitString k => bitVal (ZMod 2) (p y)) ∈ lowDegree (ZMod 2) (Fin k) k := by
    simpa only [Fintype.card_fin] using
      mem_lowDegree_self (R := ZMod 2) (fun y : BitString k => bitVal (ZMod 2) (p y))
  exact comp_mem_lowDegree ρ hp

/-- Homogeneous linear functions `x ↦ ⟨a, x⟩` over `𝔽₂^n` (Section 3.1). -/
def LinearClass (n : ℕ) : Set (BooleanFunction n) :=
  {f | ∃ a : BitString n, ∀ x, f x = a ⬝ᵥ x}

/-- Membership characterization for `LinearClass`. -/
theorem mem_linearClass_iff {n : ℕ} {f : BooleanFunction n} :
    f ∈ LinearClass n ↔ ∃ a : BitString n, ∀ x, f x = a ⬝ᵥ x :=
  Iff.rfl

/-- Every homogeneous linear function over `𝔽₂^n` has `𝔽₂`-degree at most `1`. -/
theorem linearClass_subset_f2PolyClass_one (n : ℕ) : LinearClass n ⊆ F2PolyClass n 1 := by
  rintro f ⟨a, hf⟩
  have heq : (fun x => bitVal (ZMod 2) (f x)) =
      ∑ i ∈ univ.filter fun i => a i = true, fun x : BitString n => bitVal (ZMod 2) (x i) := by
    funext x
    rw [hf x, Finset.sum_apply, ← bitEquiv_symm_apply]
    change bitEquiv.symm (∑ i : Fin n, a i * x i) = _
    rw [map_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    cases a i <;> cases x i <;> decide
  rw [F2PolyClass, Set.mem_ofPred_eq, heq]
  exact sum_mem_lowDegree _ fun i _ => bitVal_mem_lowDegree i

/-- Every `ε`-biased distribution is `(ε / 2)`-pseudorandom against linear functions, and in
particular `ε`-pseudorandom when `0 ≤ ε`. -/
theorem IsSmallBias.isEpsPseudorandom_linearClass {n : ℕ} {D : PMF (BitString n)} {ε : ℝ}
    (hD : IsSmallBias ε D) (hε : 0 ≤ ε) : IsEpsPseudorandom D ε (LinearClass n) := by
  rintro f ⟨a, hf⟩
  rw [Fools]
  have hfeq : f = fun x => a ⬝ᵥ x := funext hf
  subst hfeq
  have h2 := two_mul_abs_bitVal_sub_eq_abs_signVal_sub D (fun x => a ⬝ᵥ x)
  have hsign : ∑ x, (D x).toReal * signVal (a ⬝ᵥ x) = bias D {i | a i} := by
    simp only [bias, signVal_dotProduct]
  have hexp : 𝔼 x : BitString n, signVal (a ⬝ᵥ x) = if ({i | a i} : Finset (Fin n)) = ∅ then 1
      else 0 := by
    simp only [signVal_dotProduct, expect_chi]
  rw [hsign, hexp] at h2
  by_cases hS : ({i | a i} : Finset (Fin n)) = ∅
  · rw [ite_eq_left hS, hS, bias_empty, sub_self, abs_zero] at h2
    linarith
  · rw [ite_eq_right hS, sub_zero] at h2
    have hbias : |bias D {i | a i}| ≤ ε := hD _ (nonempty_iff_ne_empty.2 hS)
    linarith

/-! ### `(k, t, n)`-2BP: Width-2 branching programs reading `k` bits at a time (Section 1.1) -/

/-- A `(k, t, n)`-2BP: a layered width-2 branching program with `t` layers (so `t - 1` transitions),
starting at node `0` (`false`) in layer `1`, where each transition reads `k` coordinates of the
`n`-bit input and transitions to a node (`false`/`true`) in the next layer (Section 1.1). -/
@[ext]
structure Width2BP (k t n : ℕ) where
  /-- The `k` input coordinates read at transition `j < t - 1`. -/
  vars : Fin (t - 1) → Fin k → Fin n
  /-- The transition map at layer `j`: given current node (`Bool`) and the `k`-bit block read,
  produces the next node (`Bool`). -/
  step : Fin (t - 1) → Bool → BitString k → Bool

namespace Width2BP

/-- Evaluate a `(k, t, n)`-2BP on input `x : {0, 1}^n`, starting at node `false` in layer `1` and
returning the node reached in layer `t`. -/
def eval {k t n : ℕ} (B : Width2BP k t n) (x : BitString n) : Bool :=
  Fin.foldl (t - 1) (fun s j => B.step j s (x ∘ B.vars j)) false

/-- Prefix truncation of a `(k, t + 2, n)`-2BP to its first `t + 1` layers (`t` transitions). -/
def prefixBP {k t n : ℕ} (B : Width2BP k (t + 2) n) : Width2BP k (t + 1) n where
  vars j := B.vars j.castSucc
  step j := B.step j.castSucc

/-- Unfolding lemma for `Width2BP.eval` as a `Fin.foldl`. -/
theorem eval_eq_foldl {k t n : ℕ} (B : Width2BP k t n) (x : BitString n) :
    B.eval x = Fin.foldl (t - 1) (fun s j => B.step j s (x ∘ B.vars j)) false := by
  rfl

/-- A `(k, 0, n)`-2BP has no transitions and always outputs `false`. -/
@[simp]
theorem eval_zero {k n : ℕ} (B : Width2BP k 0 n) (x : BitString n) : B.eval x = false := by
  simp [eval]

/-- A `(k, 1, n)`-2BP has no transitions and always outputs `false`. -/
@[simp]
theorem eval_one {k n : ℕ} (B : Width2BP k 1 n) (x : BitString n) : B.eval x = false := by
  simp [eval]

/-- A `(k, 2, n)`-2BP applies its single transition from the start node `false`. -/
@[simp]
theorem eval_two {k n : ℕ} (B : Width2BP k 2 n) (x : BitString n) :
    B.eval x = B.step 0 false (x ∘ B.vars 0) := by
  unfold eval
  change Fin.foldl 1 (fun s j => B.step j s (x ∘ B.vars j)) false = _
  rw [Fin.foldl_succ]
  rfl

/-- Evaluating a `(k, t + 2, n)`-2BP applies its final transition to the output of `prefixBP` and
the `k`-bit block read at the last transition (Section 2.2). -/
theorem eval_succ_succ {k t n : ℕ} (B : Width2BP k (t + 2) n) (x : BitString n) :
    B.eval x = B.step (Fin.last t) (B.prefixBP.eval x) (x ∘ B.vars (Fin.last t)) := by
  unfold eval prefixBP
  change Fin.foldl (t + 1) (fun s j => B.step j s (x ∘ B.vars j)) false = _
  rw [Fin.foldl_succ_last]
  rfl

end Width2BP

/-- The class of Boolean functions computed by a `(k, t, n)`-2BP. -/
def Width2BPClass (k t n : ℕ) : Set (BooleanFunction n) :=
  {f | ∃ B : Width2BP k t n, B.eval = f}

/-- Membership characterization for `Width2BPClass`. -/
theorem mem_width2BPClass_iff {k t n : ℕ} {f : BooleanFunction n} :
    f ∈ Width2BPClass k t n ↔ ∃ B : Width2BP k t n, B.eval = f :=
  Iff.rfl

/-! ### Sum of `k` independent copies and bounded fan-in circuits (Section 1.2) -/

/-- The distribution `D^k` obtained by summing (`𝔽₂^n` bitwise XOR) `k` independent samples drawn
from `D` (the Bogdanov–Viola construction). -/
noncomputable def sumOfCopies {n : ℕ} (D : PMF (BitString n)) (k : ℕ) : PMF (BitString n) :=
  (Cslib.Probability.PMF.iid D k).map fun xs => ∑ i : Fin k, xs i

/-- Support membership for `sumOfCopies D k`: a string lies in the support iff it is the sum of
`k` strings in the support of `D`. -/
theorem mem_support_sumOfCopies_iff {n : ℕ} (D : PMF (BitString n)) (k : ℕ) (x : BitString n) :
    x ∈ (sumOfCopies D k).support ↔ ∃ xs : Fin k → BitString n,
      (∀ i, xs i ∈ D.support) ∧ ∑ i, xs i = x := by
  simp only [sumOfCopies, PMF.mem_support_map_iff, Cslib.Probability.PMF.mem_support_iid_iff]

/-- Boolean functions on `{0, 1}^n` computed by bounded fan-in De Morgan circuits (`and`, `or`,
`not`, `const`; fan-in at most 2) of depth at most `d` and size at most `s`. -/
def BoundedFanInCircuitClass (n d s : ℕ) : Set (BooleanFunction n) :=
  {f | ∃ C : Circuit Boolean.signature n 1,
    C.Computes Boolean.interpretation (single f) ∧ C.depth ≤ d ∧ C.size ≤ s}

/-- Membership characterization for `BoundedFanInCircuitClass`. -/
theorem mem_boundedFanInCircuitClass_iff {n d s : ℕ} {f : BooleanFunction n} :
    f ∈ BoundedFanInCircuitClass n d s ↔
      ∃ C : Circuit Boolean.signature n 1,
        C.Computes Boolean.interpretation (single f) ∧ C.depth ≤ d ∧ C.size ≤ s :=
  Iff.rfl

end Papers.toc_v009a007
