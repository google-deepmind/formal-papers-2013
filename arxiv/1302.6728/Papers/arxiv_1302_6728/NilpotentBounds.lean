module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Niroomand, Francesco G. Russo,
   "Estimations of the low dimensional homology of Lie algebras with large abelian ideals",
   arXiv:1302.6728v2, https://arxiv.org/abs/1302.6728, DOI:
   https://doi.org/10.36045/bbms/1407765880. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Frattini
public import PaperLib.Algebra.Lie.Homology.CentralKernelBounds
public import PaperLib.Algebra.Lie.Homology.Kunneth
public import PaperLib.Algebra.Lie.LyndonShirshov.WittFormula
public import PaperLib.Algebra.Lie.SchurMultiplier.Heisenberg
public import PaperLib.Algebra.Lie.SchurMultiplier.HopfFormula

import Mathlib.Algebra.Lie.Abelian

/-!
# Schur Multiplier Bounds for Nilpotent Lie Algebras (Section 1 & Theorem 1.1)

This module formalizes the Schur multiplier bounds, characterization lemmas, and numerical
comparisons for finite-dimensional nilpotent Lie algebras from Section 1 and Section 2 of
Niroomand and Russo (`arXiv:1302.6728v2`, CC BY 3.0):

* Batten--Moneyhun--Stitzinger upper bound (Equation (1.1)):
  `dim M(L) ≤ n(n - 1) / 2`.
* Witt's formula (Equation (1.5)) and the Bosko--Stitzinger lower-central bound (Equation (1.6)):
  `dim M(L) ≤ ∑_{j=1}^c l_n(j + 1)` proved directly from Hopf's formula and Witt's formula.
* Künneth formula (Lemma 2.1): `M(H ⊕ K) ≃ M(H) ⊕ M(K) ⊕ (H/H^2 ⊗ K/K^2)` and dimension
  identity.
* Abelian Schur multiplier characterization (Lemma 2.2):
  `L ≃ A(n) ↔ dim M(L) = n(n - 1) / 2`.
* Araskhan--Edalatzadeh--Salemkar bound (Equation (1.4)) and its explicit nilpotent formula
  (Lemma 2.3): `dim M(L) ≤ dim M(L ⧸ L^2) + dim L^2 * (dim(L ⧸ Z(L)) - 1)` and
  `dim M(L) ≤ (n - m)(n - m - 1) / 2 + m(n - d - 1)`.
* Niroomand--Russo upper bound (Equation (1.3)):
  `dim M(L) ≤ (n + m - 2)(n - m - 1) / 2 + 1` for nonabelian nilpotent `L` of dimension `n` and
  derived dimension `m ≥ 1`.
* Comparison theorem (Theorem 1.1) and non-vacuity witness on `SymplecticHeisenbergLie ℚ 2`.

## Source correspondence

In `main.tex` (`arXiv:1302.6728v2`):
* Equation (1.1): `batten_bound`, `batten_bound_rat`.
* Equation (1.3): `niroomand_russo_bound`.
* Equation (1.4): `salemkar_bound`.
* Equation (1.5): `witt_moebius_formula`.
* Equation (1.6): `bosko_stitzinger_bound`, `bosko_stitzinger_bound_rat`,
  `bosko_stitzinger_bound_finrank`.
* Lemma 2.1: `lemma_l1_kunneth`, `lemma_l1_kunneth_finrank`.
* Lemma 2.2: `lemma_l3_abelian_multiplier_char`, `lemma_l3_abelian_pi_char`,
  `lemma_l3_isLieAbelian`.
* Lemma 2.3: `lemma_l4_salemkar_formula`.
* Theorem 1.1: `theorem_t1_nice_le_salemkar`, `theorem_t1_nice_le_salemkar_rat`,
  `theorem_t1_nice_lt_salemkar`, `theorem_t1_nonvacuous`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_1302_6728/Errata.lean` for Equation (1.2).
In the proof text of Lemma 2.3 (`main.tex:251`), `dim L/Z(L) = m - d` is a typographical
slip for `n - d`; the statement of Lemma 2.3 (`main.tex:249`) has the correct `n - d - 1`.
-/

public section

namespace Papers.arxiv_1302_6728

open LieAlgebra TensorProduct

section BasicAndWitt

/-- **Batten--Moneyhun--Stitzinger bound** (Equation (1.1)): for any finite-dimensional Lie
algebra `L` over a field `k` with `n = dim L`, `dim M(L) ≤ n(n - 1) / 2`. -/
theorem batten_bound {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] :
    Module.finrank k (SecondHomology k L) ≤ Module.finrank k L * (Module.finrank k L - 1) / 2 :=
  finrank_secondHomology_le k L

/-- Rational version of `batten_bound` (Equation (1.1)):
`(dim M(L) : ℚ) ≤ (1 / 2) * n * (n - 1)`. -/
theorem batten_bound_rat {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] :
    (Module.finrank k (SecondHomology k L) : ℚ) ≤
      (1 / 2 : ℚ) * (Module.finrank k L : ℚ) * ((Module.finrank k L : ℚ) - 1) := by
  have h := batten_bound (k := k) (L := L)
  set n := Module.finrank k L
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · rw [hn0, zero_mul, Nat.zero_div, Nat.le_zero] at h
    rw [h, hn0, Nat.cast_zero]
    norm_num
  · have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have hq : ((n * (n - 1) / 2 : ℕ) : ℚ) = (1 / 2 : ℚ) * (n : ℚ) * ((n : ℚ) - 1) := by
      rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
      ring
    rw [← hq]
    exact_mod_cast h

/-- **Witt's Möbius formula** (Equation (1.5)): for a commutative ring `R` with strong rank
condition, finite linearly ordered alphabet `X`, and `d > 0`,
`dim (F^d ⧸ F^{d+1}) = (1 / d) * ∑ r ∣ d, μ(r) * (card X)^(d / r)`. -/
theorem witt_moebius_formula {R : Type*} [CommRing R] [StrongRankCondition R]
    {X : Type*} [Fintype X] [LinearOrder X] {d : ℕ} (hd : 0 < d) :
    (Module.finrank R
        (↥(LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
            (FreeLieAlgebra R X) (d - 1)).toSubmodule ⧸
          ((LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
              (FreeLieAlgebra R X) d).toSubmodule.comap
            (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
              (FreeLieAlgebra R X) (d - 1)).toSubmodule.subtype)) : ℚ) =
      (1 / (d : ℚ)) * ∑ r ∈ d.divisors,
        (ArithmeticFunction.moebius r : ℚ) * (Fintype.card X : ℚ) ^ (d / r) :=
  _root_.FreeLieAlgebra.finrank_lowerCentralSeries_quotient_eq_wittRat R X hd

private lemma finite_freeMagma_le {X : Type*} [Finite X] :
    ∀ n : ℕ, Finite {w : FreeMagma X // w.length ≤ n} := by
  intro n
  induction n with
  | zero =>
    refine @Finite.of_subsingleton _ ⟨fun ⟨w, hw⟩ ↦ ?_⟩
    exact absurd hw (Nat.not_le.mpr w.length_pos)
  | succ n ih =>
    let U := {w : FreeMagma X // w.length ≤ n}
    let f : {w : FreeMagma X // w.length ≤ n + 1} → X ⊕ (U × U) := fun ⟨w, hw⟩ ↦
      match w, hw with
      | FreeMagma.of x, _ => Sum.inl x
      | FreeMagma.mul u v, hmul =>
        have hsum : u.length + v.length ≤ n + 1 := hmul
        have hu : u.length ≤ n := by have := v.length_pos; omega
        have hv : v.length ≤ n := by have := u.length_pos; omega
        Sum.inr (⟨u, hu⟩, ⟨v, hv⟩)
    refine Finite.of_injective f ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    cases a with
    | of x =>
      cases b with
      | of y =>
        dsimp [f] at hab
        obtain rfl := Sum.inl.inj hab
        rfl
      | mul u v =>
        dsimp [f] at hab
        exact nomatch hab
    | mul u₁ v₁ =>
      cases b with
      | of y =>
        dsimp [f] at hab
        exact nomatch hab
      | mul u₂ v₂ =>
        dsimp [f] at hab
        have hpair := Sum.inr.inj hab
        have hu : u₁ = u₂ := congrArg (fun p ↦ p.1.1) hpair
        have hv : v₁ = v₂ := congrArg (fun p ↦ p.2.1) hpair
        subst hu hv
        rfl

private lemma finite_freeMagma_eq {X : Type*} [Finite X] (d : ℕ) :
    Finite {w : FreeMagma X // w.length = d} :=
  let _ := finite_freeMagma_le (X := X) d
  Finite.of_injective (fun w : {w : FreeMagma X // w.length = d} ↦
      (⟨w.1, w.2.le⟩ : {w : FreeMagma X // w.length ≤ d})) fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg (fun x : {w : FreeMagma X // w.length ≤ d} ↦ x.1) h)

private lemma finite_derivedSeries_quot_lowerCentralSeries (k : Type*) [Field k]
    (X : Type*) [Finite X] [LinearOrder X] (c : ℕ) :
    Module.Finite k
      (↥(derivedSeries k (FreeLieAlgebra k X) 1).toSubmodule ⧸
        ((LieModule.lowerCentralSeries k (FreeLieAlgebra k X)
            (FreeLieAlgebra k X) (c + 1)).toSubmodule.comap
          (derivedSeries k (FreeLieAlgebra k X) 1).toSubmodule.subtype)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let F := FreeLieAlgebra k X
  have hder : derivedSeries k F 1 = LieModule.lowerCentralSeries k F F 1 := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  rw [hder]
  let L : ℕ → Submodule k F := fun m ↦ (LieModule.lowerCentralSeries k F F m).toSubmodule
  have hL_anti : Antitone L := fun m n hmn ↦ LieModule.antitone_lowerCentralSeries k F F hmn
  induction c with
  | zero =>
    have htop : (L 1).comap (L 1).subtype = ⊤ := Submodule.comap_subtype_self (L 1)
    have : Subsingleton (↥(L 1) ⧸ (L 1).comap (L 1).subtype) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact Module.Finite.of_finite
  | succ c ih =>
    let S' : Submodule k ↥(L 1) := (L (c + 2)).comap (L 1).subtype
    let T' : Submodule k ↥(L 1) := (L (c + 1)).comap (L 1).subtype
    have hST : S' ≤ T' := Submodule.comap_mono (hL_anti (Nat.le_succ _))
    let qIso : ((↥(L 1) ⧸ S') ⧸ T'.map S'.mkQ) ≃ₗ[k] (↥(L 1) ⧸ T') :=
      Submodule.quotientQuotientEquivQuotient S' T' hST
    let incl : ↥(L (c + 1)) →ₗ[k] ↥(L 1) :=
      Submodule.inclusion (hL_anti (by omega : 1 ≤ c + 1))
    let φ : ↥(L (c + 1)) →ₗ[k] (↥(L 1) ⧸ S') := S'.mkQ.comp incl
    have hrange_φ : LinearMap.range φ = T'.map S'.mkQ := by
      ext q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective S' q
      rw [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨⟨y, hy⟩, hyq⟩
        exact ⟨⟨y, hL_anti (by omega : 1 ≤ c + 1) hy⟩, hy, hyq⟩
      · rintro ⟨⟨y, hy⟩, hyT, hyq⟩
        exact ⟨⟨y, hyT⟩, hyq⟩
    have hker_φ : LinearMap.ker φ = (L (c + 2)).comap (L (c + 1)).subtype := by
      ext ⟨y, hy⟩
      simp [φ, incl, S']
    let eSub : (↥(L (c + 1)) ⧸ (L (c + 2)).comap (L (c + 1)).subtype) ≃ₗ[k] T'.map S'.mkQ :=
      (Submodule.quotEquivOfEq _ _ hker_φ.symm).trans
        (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange_φ))
    have : Finite {t : {t : FreeMagma X // t.IsNLSW} // t.1.length = c + 2} :=
      let _ := finite_freeMagma_eq (X := X) (c + 2)
      Finite.of_injective
        (fun t : {t : {t : FreeMagma X // t.IsNLSW} // t.1.length = c + 2} ↦
          (⟨t.1.1, t.2⟩ : {w : FreeMagma X // w.length = c + 2}))
        fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ Subtype.ext (Subtype.ext
          (congrArg (fun x : {w : FreeMagma X // w.length = c + 2} ↦ x.1) h))
    let _ : Fintype {t : {t : FreeMagma X // t.IsNLSW} // t.1.length = c + 2} := Fintype.ofFinite _
    let bHom : Module.Basis {t : {t : FreeMagma X // t.IsNLSW} // t.1.length = c + 2} k
        (↥(L (c + 1)) ⧸ (L (c + 2)).comap (L (c + 1)).subtype) :=
      (_root_.FreeLieAlgebra.homogeneousSubmoduleBasis k X (c + 2)).map
        (_root_.FreeLieAlgebra.lowerCentralQuotientEquivHomogeneous k X
          (Nat.succ_pos (c + 1))).symm
    have : Module.Finite k (↥(L (c + 1)) ⧸ (L (c + 2)).comap (L (c + 1)).subtype) :=
      Module.Finite.of_basis bHom
    have : Module.Finite k (T'.map S'.mkQ) := Module.Finite.equiv eSub
    have : Module.Finite k ((↥(L 1) ⧸ S') ⧸ T'.map S'.mkQ) :=
      Module.Finite.equiv qIso.symm
    exact Module.Finite.of_submodule_quotient (T'.map S'.mkQ)

/-- **Bosko--Stitzinger lower-central bound** (Equation (1.6)): for any surjective free
presentation `π : FreeLieAlgebra k X →ₗ⁅k⁆ L` of a Lie algebra `L` of nilpotency class at most
`c` (`LieModule.lowerCentralSeries k L L c = ⊥`) over a finite linearly ordered alphabet `X`,
`dim M(L) ≤ ∑_{j=1}^c wittNecklace (card X) (j + 1)`. -/
theorem bosko_stitzinger_bound {k L X : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype X] [LinearOrder X] {c : ℕ} (hc : LieModule.lowerCentralSeries k L L c = ⊥)
    (π : FreeLieAlgebra k X →ₗ⁅k⁆ L) (hπ : Function.Surjective π) :
    Module.finrank k (SecondHomology k L) ≤
      ∑ j ∈ Finset.Icc 1 c, FreeGroup.wittNecklace (Fintype.card X) (j + 1) := by
  let F := FreeLieAlgebra k X
  have hlc_ker : LieModule.lowerCentralSeries k F F c ≤ π.ker := by
    intro x hx
    rw [LieHom.mem_ker]
    have hmap := LieIdeal.map_lowerCentralSeries_le (f := π) c
    have hx' : π x ∈ LieModule.lowerCentralSeries k L L c := hmap (LieIdeal.mem_map hx)
    rw [hc, LieSubmodule.mem_bot] at hx'
    exact hx'
  have hlc_hopf : LieModule.lowerCentralSeries k F F (c + 1) ≤ hopfRel π := by
    rw [LieModule.lowerCentralSeries_succ, hopfRel_def]
    exact LieSubmodule.mono_lie_right _ hlc_ker
  have hder1 : derivedSeries k F 1 = LieModule.lowerCentralSeries k F F 1 := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  have hlc_der : LieModule.lowerCentralSeries k F F (c + 1) ≤ derivedSeries k F 1 := by
    rw [hder1]
    exact LieModule.antitone_lowerCentralSeries k F F (by omega)
  let D : LieIdeal k F := derivedSeries k F 1
  let Q := ↥D.toSubmodule ⧸
    ((LieModule.lowerCentralSeries k F F (c + 1)).toSubmodule.comap D.toSubmodule.subtype)
  have : Module.Finite k Q := finite_derivedSeries_quot_lowerCentralSeries k X c
  let T : Submodule k ↥D.toSubmodule := (hopfNum π).comap D.toSubmodule.subtype
  let B : Submodule k ↥D.toSubmodule :=
    (LieModule.lowerCentralSeries k F F (c + 1)).toSubmodule.comap D.toSubmodule.subtype
  let incl : T →ₗ[k] Q := B.mkQ.comp T.subtype
  let Tquot := T ⧸ B.comap T.subtype
  have hker_incl : LinearMap.ker incl = B.comap T.subtype := by
    ext ⟨x, hx⟩
    change B.mkQ x = 0 ↔ x ∈ B
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let eT : Tquot ≃ₗ[k] LinearMap.range incl :=
    (Submodule.quotEquivOfEq _ _ hker_incl.symm).trans incl.quotKerEquivRange
  have : Module.Finite k Tquot := Module.Finite.equiv eT.symm
  have hT_le_Q : Module.finrank k Tquot ≤ Module.finrank k Q := by
    rw [eT.finrank_eq]
    exact Submodule.finrank_le (LinearMap.range incl)
  let f₀ : T →ₗ[k] HopfQuotient π :=
    { toFun := fun ⟨⟨x, _⟩, hxN⟩ ↦ Submodule.Quotient.mk ⟨x, hxN⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf_surj : Function.Surjective f₀ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨⟨⟨x, ((mem_hopfNum_iff π x).mp hx).1⟩, hx⟩, rfl⟩
  have hB_le_ker : B.comap T.subtype ≤ LinearMap.ker f₀ := by
    rintro ⟨⟨x, hxD⟩, hxN⟩ hxB
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk ⟨x, hxN⟩ : HopfQuotient π) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact hlc_hopf hxB
  let f : Tquot →ₗ[k] HopfQuotient π := (B.comap T.subtype).liftQ f₀ hB_le_ker
  have hf_surj' : Function.Surjective f := fun q ↦ by
    obtain ⟨t, rfl⟩ := hf_surj q
    exact ⟨(B.comap T.subtype).mkQ t, rfl⟩
  have hHopf_le_T : Module.finrank k (HopfQuotient π) ≤ Module.finrank k Tquot :=
    LinearMap.finrank_le_finrank_of_surjective hf_surj'
  rw [(secondHomologyEquivHopfQuotient π hπ).finrank_eq]
  calc Module.finrank k (HopfQuotient π)
      ≤ Module.finrank k Tquot := hHopf_le_T
    _ ≤ Module.finrank k Q := hT_le_Q
    _ = ∑ j ∈ Finset.Icc 1 c, FreeGroup.wittNecklace (Fintype.card X) (j + 1) :=
        _root_.FreeLieAlgebra.finrank_derivedSeries_quot_lowerCentralSeries k X c

/-- Rational Möbius form of `bosko_stitzinger_bound` (Equation (1.6)). -/
theorem bosko_stitzinger_bound_rat {k L X : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype X] [LinearOrder X] {c : ℕ} (hc : LieModule.lowerCentralSeries k L L c = ⊥)
    (π : FreeLieAlgebra k X →ₗ⁅k⁆ L) (hπ : Function.Surjective π) :
    (Module.finrank k (SecondHomology k L) : ℚ) ≤
      ∑ j ∈ Finset.Icc 1 c,
        (1 / ((j + 1 : ℕ) : ℚ)) * ∑ i ∈ (j + 1).divisors,
          (ArithmeticFunction.moebius i : ℚ) * (Fintype.card X : ℚ) ^ ((j + 1) / i) := by
  have h := bosko_stitzinger_bound hc π hπ
  have hq : (Module.finrank k (SecondHomology k L) : ℚ) ≤
      ∑ j ∈ Finset.Icc 1 c, (FreeGroup.wittNecklace (Fintype.card X) (j + 1) : ℚ) := by
    exact_mod_cast h
  refine hq.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [FreeGroup.cast_wittNecklace_eq_wittRat, FreeGroup.wittRat_def]

/-- **Bosko--Stitzinger bound (Equation (1.6)) in dimension `n = dim L`**: for a finite-dimensional
Lie algebra `L` of nilpotency class at most `c`,
`dim M(L) ≤ ∑_{j=1}^c wittNecklace (dim L) (j + 1)`. -/
theorem bosko_stitzinger_bound_finrank {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] {c : ℕ} (hc : LieModule.lowerCentralSeries k L L c = ⊥) :
    Module.finrank k (SecondHomology k L) ≤
      ∑ j ∈ Finset.Icc 1 c, FreeGroup.wittNecklace (Module.finrank k L) (j + 1) := by
  let b := Module.finBasis k L
  let π : FreeLieAlgebra k (Fin (Module.finrank k L)) →ₗ⁅k⁆ L := FreeLieAlgebra.lift k b
  have hπ : Function.Surjective π := by
    intro y
    have hsp : (LieHom.range π).toSubmodule = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨FreeLieAlgebra.of k i, ?_⟩
      exact congrFun ((FreeLieAlgebra.lift k).left_inv b) i
    have hy : y ∈ (LieHom.range π).toSubmodule := hsp.symm ▸ Submodule.mem_top
    exact hy
  have h := bosko_stitzinger_bound hc π hπ
  rwa [Fintype.card_fin] at h

end BasicAndWitt

section KunnethAndAbelian

/-- **Lemma 2.1 (Künneth Formula)**: for any Lie algebras `H, K` over a commutative ring
`R`, `M(H × K) ≃ₗ[R] M(H) × M(K) × (H/[H, H] ⊗ K/[K, K])`. -/
noncomputable def lemma_l1_kunneth (R H K : Type*) [CommRing R] [LieRing H] [LieAlgebra R H]
    [LieRing K] [LieAlgebra R K] :
    SecondHomology R (H × K) ≃ₗ[R]
      SecondHomology R H × SecondHomology R K ×
        ((H ⧸ (derivedSeries R H 1).toSubmodule) ⊗[R] (K ⧸ (derivedSeries R K 1).toSubmodule)) :=
  SecondHomology.prodEquiv R H K

/-- Dimension identity of **Lemma 2.1**: for finite-dimensional Lie algebras `H, K` over a
field `k`, `dim M(H × K) = dim M(H) + dim M(K) + dim(H/H^2 ⊗ K/K^2)`. -/
theorem lemma_l1_kunneth_finrank (k H K : Type*) [Field k] [LieRing H] [LieAlgebra k H]
    [LieRing K] [LieAlgebra k K] [FiniteDimensional k H] [FiniteDimensional k K] :
    Module.finrank k (SecondHomology k (H × K)) =
      Module.finrank k (SecondHomology k H) + Module.finrank k (SecondHomology k K) +
        Module.finrank k
          ((H ⧸ (derivedSeries k H 1).toSubmodule) ⊗[k]
            (K ⧸ (derivedSeries k K 1).toSubmodule)) := by
  rw [(lemma_l1_kunneth k H K).finrank_eq, Module.finrank_prod, Module.finrank_prod]
  ring

/-- **Lemma 2.2**: a finite-dimensional Lie algebra `L` of dimension `n` over a field `k`
is isomorphic to an `n`-dimensional abelian Lie algebra `A` iff `dim M(L) = n * (n - 1) / 2`. -/
theorem lemma_l3_abelian_multiplier_char {k L A : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing A] [LieAlgebra k A] [FiniteDimensional k A] [IsLieAbelian A]
    {n : ℕ} (hnL : Module.finrank k L = n) (hnA : Module.finrank k A = n) :
    Nonempty (L ≃ₗ⁅k⁆ A) ↔
      Module.finrank k (SecondHomology k L) = n * (n - 1) / 2 := by
  rw [← hnL, finrank_secondHomology_eq_iff_isLieAbelian k L]
  constructor
  · rintro ⟨e⟩
    exact (lie_abelian_iff_equiv_lie_abelian e).mpr inferInstance
  · intro hab
    let eLin : L ≃ₗ[k] A := LinearEquiv.ofFinrankEq L A (hnL.trans hnA.symm)
    refine ⟨{ eLin with map_lie' := fun {x y} ↦ ?_ }⟩
    rw [trivial_lie_zero]
    change eLin 0 = ⁅eLin x, eLin y⁆
    rw [map_zero, trivial_lie_zero]

section PiAbelian

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Coordinate-space form of **Lemma 2.2**: `L ≃ Fin n → k` iff
`dim M(L) = n * (n - 1) / 2`. -/
theorem lemma_l3_abelian_pi_char {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] {n : ℕ} (hn : Module.finrank k L = n) :
    Nonempty (L ≃ₗ⁅k⁆ (Fin n → k)) ↔
      Module.finrank k (SecondHomology k L) = n * (n - 1) / 2 :=
  lemma_l3_abelian_multiplier_char hn (Module.finrank_fin_fun k)

end PiAbelian

/-- Ideal-free abelian characterization form of **Lemma 2.2**:
`IsLieAbelian L ↔ dim M(L) = dim L * (dim L - 1) / 2`. -/
theorem lemma_l3_isLieAbelian {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] :
    IsLieAbelian L ↔
      Module.finrank k (SecondHomology k L) = Module.finrank k L * (Module.finrank k L - 1) / 2 :=
  (finrank_secondHomology_eq_iff_isLieAbelian k L).symm

end KunnethAndAbelian

section NilpotentMultiplierBounds

private lemma isLieAbelian_iff_derivedSeries_one_eq_bot (k : Type*) {L : Type*} [Field k]
    [LieRing L] [LieAlgebra k L] :
    IsLieAbelian L ↔ derivedSeries k L 1 = ⊥ := by
  rw [derivedSeries_def, ← abelian_iff_derived_one_eq_bot,
    lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv]

private lemma finrank_derivedSeries_pos_and_center_pos (k : Type*) {L : Type*} [Field k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [LieRing.IsNilpotent L]
    (hnonab : ¬ IsLieAbelian L) :
    1 ≤ Module.finrank k ↥(derivedSeries k L 1) ∧ 1 ≤ Module.finrank k ↥(center k L) := by
  have hm : 1 ≤ Module.finrank k ↥(derivedSeries k L 1) := by
    by_contra h0
    apply hnonab
    rw [isLieAbelian_iff_derivedSeries_one_eq_bot k]
    apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.bot_toSubmodule]
    have hm0 : Module.finrank k (derivedSeries k L 1).toSubmodule = 0 := by
      change ¬ 1 ≤ Module.finrank k (derivedSeries k L 1).toSubmodule at h0
      omega
    exact Submodule.finrank_eq_zero.mp hm0
  have hd : 1 ≤ Module.finrank k ↥(center k L) := by
    have : Nontrivial L := by
      rw [nontrivial_iff]
      by_contra hsub
      apply hnonab
      refine ⟨fun x y ↦ ?_⟩
      push Not at hsub
      rw [hsub x y, lie_self]
    have : Nontrivial ↥(center k L) := LieModule.nontrivial_max_triv_of_isNilpotent k L L
    exact Nat.pos_of_ne_zero fun h0 ↦ by
      have hbot : (center k L).toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp h0
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := exists_pair_ne ↥(center k L)
      have hx0 : x = 0 := by change x ∈ (center k L).toSubmodule at hx; rwa [hbot] at hx
      have hy0 : y = 0 := by change y ∈ (center k L).toSubmodule at hy; rwa [hbot] at hy
      exact hxy (Subtype.ext (hx0.trans hy0.symm))
  exact ⟨hm, hd⟩

private lemma finrank_derivedSeries_quot_one {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (C : LieIdeal k L) (hCD : C ≤ derivedSeries k L 1)
    (hC_dim : Module.finrank k C = 1) :
    Module.finrank k ↥(derivedSeries k (L ⧸ C) 1) =
      Module.finrank k ↥(derivedSeries k L 1) - 1 := by
  rw [← LieIdeal.derivedSeries_map_eq 1 C.surjective_mkQ]
  let f : ↥(derivedSeries k L 1) →ₗ[k] ↥((derivedSeries k L 1).map C.mkQ) :=
    { toFun := fun x ↦ ⟨C.mkQ x.1, LieIdeal.mem_map x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add C.mkQ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul C.mkQ r _) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective C.surjective_mkQ,
      Submodule.mem_map] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hker : LinearMap.ker f ≃ₗ[k] C.toSubmodule :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, C.mkQ_eq_zero.mp (congrArg Subtype.val hx)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hCD hx⟩, Subtype.ext (C.mkQ_eq_zero.mpr hx)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hker.finrank_eq] at hrn
  have hC_sub : Module.finrank k C.toSubmodule = 1 := hC_dim
  omega

private lemma isNilpotent_quotient {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing.IsNilpotent L] (I : LieIdeal k L) : LieRing.IsNilpotent (L ⧸ I) := by
  dsimp only [LieRing.IsNilpotent]
  rw [LieModule.isNilpotent_iff k (L ⧸ I) (L ⧸ I)]
  obtain ⟨r, hr⟩ := LieModule.IsNilpotent.nilpotent k L L
  refine ⟨r, eq_bot_iff.mpr fun q hq ↦ ?_⟩
  have htop : (⊤ : LieIdeal k L).map I.mkQ = ⊤ := eq_top_iff.mpr fun y _ ↦
    let ⟨x, hx⟩ := I.surjective_mkQ y; hx ▸ LieIdeal.mem_map trivial
  have hder : ∀ m : ℕ, LieIdeal.map I.mkQ (LieModule.lowerCentralSeries k L L m) =
      LieModule.lowerCentralSeries k (L ⧸ I) (L ⧸ I) m := by
    intro m
    induction m with
    | zero => simpa [LieModule.lowerCentralSeries_zero] using htop
    | succ m ih =>
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ,
        LieIdeal.map_bracket_eq _ I.surjective_mkQ, htop, ih]
  rw [← hder r, hr] at hq
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective I.surjective_mkQ,
    LieSubmodule.bot_toSubmodule, Submodule.map_bot, Submodule.mem_bot] at hq
  exact hq

private lemma exists_oneDim_ideal_le_derived_inf_center {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [LieRing.IsNilpotent L] (hne : derivedSeries k L 1 ≠ ⊥) :
    ∃ C : LieIdeal k L, C ≤ derivedSeries k L 1 ∧ C ≤ center k L ∧ Module.finrank k C = 1 := by
  classical
  have hnil := LieModule.IsNilpotent.nilpotent k L L
  have hder1 : derivedSeries k L 1 = LieModule.lowerCentralSeries k L L 1 := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
  let P : ℕ → Prop := fun m ↦ LieModule.lowerCentralSeries k L L (m + 1) = ⊥
  have hP : ∃ m, P m := by
    obtain ⟨r, hr⟩ := hnil
    rcases r with _ | m
    · exfalso
      apply hne
      rw [eq_bot_iff]
      intro x _
      have hx : x ∈ (⊤ : LieIdeal k L) := LieSubmodule.mem_top x
      change LieModule.lowerCentralSeries k L L 0 = ⊥ at hr
      rw [LieModule.lowerCentralSeries_zero] at hr
      rwa [hr] at hx
    · exact ⟨m, hr⟩
  let r := Nat.find hP
  have hr_bot : LieModule.lowerCentralSeries k L L (r + 1) = ⊥ := Nat.find_spec hP
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hr_bot
    exact hne (hder1.trans hr_bot)
  have hr_ne : LieModule.lowerCentralSeries k L L r ≠ ⊥ := by
    obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr_pos)
    have hlt : r' < r := by omega
    exact fun h ↦ Nat.find_min hP hlt (by
      dsimp [P]
      rwa [← Nat.succ_eq_add_one, ← hr'])
  have hle_der : LieModule.lowerCentralSeries k L L r ≤ derivedSeries k L 1 := by
    rw [hder1]
    exact LieModule.antitone_lowerCentralSeries k L L hr_pos
  have hle_cent : LieModule.lowerCentralSeries k L L r ≤ center k L := by
    intro z hz
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    have hmem : ⁅x, z⁆ ∈ LieModule.lowerCentralSeries k L L (r + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hz
    rw [hr_bot, LieSubmodule.mem_bot] at hmem
    exact hmem
  have hex : ∃ z : L, z ∈ LieModule.lowerCentralSeries k L L r ∧ z ≠ 0 := by
    by_contra hno
    apply hr_ne
    rw [eq_bot_iff]
    intro z hz
    rw [LieSubmodule.mem_bot]
    by_contra hz0
    exact hno ⟨z, hz, hz0⟩
  obtain ⟨z, hz, hz0⟩ := hex
  let C : LieIdeal k L :=
    { __ := Submodule.span k {z}
      lie_mem := fun {x _} hy ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [lie_smul, (LieModule.mem_maxTrivSubmodule k L L _).mp (hle_cent hz) x, smul_zero]
        exact Submodule.zero_mem _ }
  refine ⟨C, ?_, ?_, ?_⟩
  · intro _ hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact (derivedSeries k L 1).smul_mem a (hle_der hz)
  · intro _ hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact (center k L).smul_mem a (hle_cent hz)
  · change Module.finrank k (Submodule.span k {z}) = 1
    exact finrank_span_singleton hz0

private noncomputable def quotMapQuotLieEquiv {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    {I C : LieIdeal k L} (hCI : C ≤ I) :
    ((L ⧸ C) ⧸ I.map C.mkQ) ≃ₗ⁅k⁆ (L ⧸ I) := by
  let f : (L ⧸ C) →ₗ⁅k⁆ (L ⧸ I) :=
    C.liftQ I.mkQ fun x hx ↦ by
      rw [LieHom.mem_ker, LieIdeal.mkQ_eq_zero]
      exact hCI hx
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := I.surjective_mkQ y
    refine ⟨C.mkQ x, ?_⟩
    change C.liftQ I.mkQ _ (C.mkQ x) = I.mkQ x
    rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]
  have hf_ker : f.ker = I.map C.mkQ := by
    ext q
    obtain ⟨x, rfl⟩ := C.surjective_mkQ q
    rw [LieHom.mem_ker]
    change C.liftQ I.mkQ _ (C.mkQ x) = 0 ↔ C.mkQ x ∈ I.map C.mkQ
    conv_lhs => rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]
    conv_rhs =>
      rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective C.surjective_mkQ,
        Submodule.mem_map]
    rw [LieIdeal.mkQ_eq_zero]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨n, hn, hnx⟩
      have hdiff : x - n ∈ C := by
        rw [← C.mkQ_eq_zero, map_sub]
        change C.mkQ x - (C.mkQ : L →ₗ[k] L ⧸ C) n = 0
        rw [hnx, sub_self]
      simpa using I.add_mem (hCI hdiff) hn
  let g : ((L ⧸ C) ⧸ I.map C.mkQ) →ₗ⁅k⁆ (L ⧸ I) :=
    (I.map C.mkQ).liftQ f fun _ hq ↦ hf_ker.symm ▸ hq
  refine LieEquiv.ofBijective g ⟨?_, ?_⟩
  · rw [← LieHom.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨u, rfl⟩ := (I.map C.mkQ).surjective_mkQ q
    rw [LieHom.mem_ker] at hq
    change (I.map C.mkQ).liftQ f _ ((I.map C.mkQ).mkQ u) = 0 at hq
    rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply] at hq
    rw [LieSubmodule.mem_bot, LieIdeal.mkQ_eq_zero, ← hf_ker]
    exact hq
  · intro y
    obtain ⟨u, rfl⟩ := hf_surj y
    refine ⟨(I.map C.mkQ).mkQ u, ?_⟩
    change (I.map C.mkQ).liftQ f _ ((I.map C.mkQ).mkQ u) = f u
    rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]

private lemma finrank_quot_center_quot_le {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] (C : LieIdeal k L) :
    Module.finrank k ((L ⧸ C) ⧸ (center k (L ⧸ C)).toSubmodule) ≤
      Module.finrank k (L ⧸ (center k L).toSubmodule) := by
  let ψ : L →ₗ[k] ((L ⧸ C) ⧸ (center k (L ⧸ C)).toSubmodule) :=
    (center k (L ⧸ C)).toSubmodule.mkQ.comp C.mkQ.toLinearMap
  have hψ_surj : Function.Surjective ψ :=
    (Submodule.mkQ_surjective _).comp C.surjective_mkQ
  have hZ_ker : (center k L).toSubmodule ≤ LinearMap.ker ψ := by
    intro z hz
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LieHom.coe_toLinearMap, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
    intro q
    obtain ⟨x, rfl⟩ := C.surjective_mkQ q
    rw [← LieHom.map_lie, (LieModule.mem_maxTrivSubmodule k L L _).mp hz x, map_zero]
  let qψ : (L ⧸ (center k L).toSubmodule) →ₗ[k]
      ((L ⧸ C) ⧸ (center k (L ⧸ C)).toSubmodule) :=
    (center k L).toSubmodule.liftQ ψ hZ_ker
  have hqψ_surj : Function.Surjective qψ := fun y ↦ by
    obtain ⟨x, rfl⟩ := hψ_surj y
    exact ⟨(center k L).toSubmodule.mkQ x, rfl⟩
  exact LinearMap.finrank_le_finrank_of_surjective hqψ_surj

private lemma garlandCover_pair_derived_center_eq_zero {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] {c z : L} (hc : c ∈ derivedSeries k L 1) (hz : z ∈ center k L) :
    GarlandCover.pair k L ![c, z] = 0 := by
  have hc' : c ∈ Submodule.span k {t | ∃ a b : L, ⁅a, b⁆ = t} := by
    rw [← coe_derivedSeries_one_eq]
    exact hc
  clear hc
  induction hc' using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨a, b, rfl⟩
    have hjac := GarlandCover.pair_jacobi k L a b z
    have hbz : ⁅b, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule k L L _).mp hz b
    have hza : ⁅z, a⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L _).mp hz a, neg_zero]
    have hz1 : GarlandCover.pair k L ![0, a] = 0 := (GarlandCover.pair k L).map_coord_zero 0 rfl
    have hz2 : GarlandCover.pair k L ![0, b] = 0 := (GarlandCover.pair k L).map_coord_zero 0 rfl
    rw [hbz, hza, hz1, hz2, add_zero, add_zero] at hjac
    exact hjac
  | zero => exact (GarlandCover.pair k L).map_coord_zero 0 rfl
  | add x y _ _ hx hy =>
    have h0 : ![x + y, z] = Function.update ![x, z] 0 (x + y) := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, z] 0 x = ![x, z] := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![x, z] 0 y = ![y, z] := by ext i; fin_cases i <;> rfl
    rw [h0, (GarlandCover.pair k L).map_update_add, h1, h2, hx, hy, add_zero]
  | smul r x _ hx =>
    have h0 : ![r • x, z] = Function.update ![x, z] 0 (r • x) := by
      ext i; fin_cases i <;> rfl
    have h1 : Function.update ![x, z] 0 x = ![x, z] := by ext i; fin_cases i <;> rfl
    rw [h0, (GarlandCover.pair k L).map_update_smul, h1, hx, smul_zero]

private lemma finrank_range_centralPairTensor_le_quot_center {k L : Type*} [Field k] [LieRing L]
    [LieAlgebra k L] [FiniteDimensional k L] (C : LieIdeal k L) (hCD : C ≤ derivedSeries k L 1)
    (hCZ : C ≤ center k L) :
    Module.finrank k (LinearMap.range (centralPairTensorToSecondHomology k L C hCZ)) ≤
      Module.finrank k C * Module.finrank k (L ⧸ (center k L).toSubmodule) := by
  let B : C →ₗ[k] L →ₗ[k] SecondHomology k L :=
    { toFun := fun c ↦
        { toFun := fun x ↦ centralPairTensorToSecondHomology k L C hCZ
            (c ⊗ₜ[k] Abelianization.mk k L x)
          map_add' := fun x₁ x₂ ↦ by rw [map_add, tmul_add, map_add]
          map_smul' := fun r x ↦ by rw [map_smul, tmul_smul, map_smul, RingHom.id_apply] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ by
        dsimp; rw [add_tmul, map_add]
      map_smul' := fun r c ↦ LinearMap.ext fun x ↦ by
        dsimp
        rw [← TensorProduct.smul_tmul', map_smul] }
  let Bbar : C →ₗ[k] (L ⧸ (center k L).toSubmodule) →ₗ[k] SecondHomology k L :=
    { toFun := fun c ↦ (center k L).toSubmodule.liftQ (B c) fun x hx ↦ by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        exact (coe_centralPairTensorToSecondHomology_tmul (R := k) (L := L) (Z := C) (hZ := hCZ)
          (z := c) (x := x)).trans (garlandCover_pair_derived_center_eq_zero (hCD c.2) hx)
      map_add' := fun c₁ c₂ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
        change B (c₁ + c₂) x = B c₁ x + B c₂ x
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun r c ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
        change B (r • c) x = r • B c x
        rw [map_smul, LinearMap.smul_apply] }
  let φ : C ⊗[k] (L ⧸ (center k L).toSubmodule) →ₗ[k] SecondHomology k L :=
    TensorProduct.lift Bbar
  have hle : LinearMap.range (centralPairTensorToSecondHomology k L C hCZ) ≤
      LinearMap.range φ := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul c q =>
      obtain ⟨x, rfl⟩ := Abelianization.mk_surjective k L q
      refine ⟨c ⊗ₜ[k] (center k L).toSubmodule.mkQ x, ?_⟩
      change φ (c ⊗ₜ[k] (center k L).toSubmodule.mkQ x) = B c x
      rw [TensorProduct.lift.tmul]
      exact Submodule.liftQ_apply _ _ _
    | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  calc Module.finrank k (LinearMap.range (centralPairTensorToSecondHomology k L C hCZ))
      ≤ Module.finrank k (LinearMap.range φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank k (C ⊗[k] (L ⧸ (center k L).toSubmodule)) := LinearMap.finrank_range_le φ
    _ = Module.finrank k C * Module.finrank k (L ⧸ (center k L).toSubmodule) :=
        Module.finrank_tensorProduct

private lemma finrank_secondHomology_add_inf_le_quot_center_mul {k L : Type*} [Field k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] (C : LieIdeal k L)
    (hCD : C ≤ derivedSeries k L 1) (hCZ : C ≤ center k L) :
    Module.finrank k (SecondHomology k L) + Module.finrank k ↥(derivedSeries k L 1 ⊓ C) ≤
      Module.finrank k (SecondHomology k (L ⧸ C)) +
        Module.finrank k C * Module.finrank k (L ⧸ (center k L).toSubmodule) := by
  have hrn_β := LinearMap.finrank_range_add_finrank_ker (secondHomologyMap C.mkQ)
  have hrn_γ := LinearMap.finrank_range_add_finrank_ker
    (secondHomologyQuotMapToDerivedInfCenter k L C hCZ)
  have hrange_γ :
      LinearMap.range (secondHomologyQuotMapToDerivedInfCenter k L C hCZ) = ⊤ :=
    LinearMap.range_eq_top.mpr (secondHomologyQuotMapToDerivedInfCenter_surjective k L C hCZ)
  have hker_γ :
      LinearMap.ker (secondHomologyQuotMapToDerivedInfCenter k L C hCZ) =
        LinearMap.range (secondHomologyMap C.mkQ) :=
    (exact_secondHomologyMap_secondHomologyQuotMapToDerivedInfCenter k L C hCZ).linearMap_ker_eq
  have hker_β :
      LinearMap.ker (secondHomologyMap C.mkQ) =
        LinearMap.range (centralPairTensorToSecondHomology k L C hCZ) :=
    (exact_centralPairTensorToSecondHomology_secondHomologyMap k L C hCZ).linearMap_ker_eq
  rw [hrange_γ, finrank_top, hker_γ] at hrn_γ
  rw [hker_β] at hrn_β
  have htens := finrank_range_centralPairTensor_le_quot_center C hCD hCZ
  omega

private lemma salemkar_bound_aux {k : Type*} [Field k] :
    ∀ (m : ℕ) {L : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
      [LieRing.IsNilpotent L],
      Module.finrank k ↥(derivedSeries k L 1) = m →
      Module.finrank k (SecondHomology k L) ≤
        Module.finrank k (SecondHomology k (L ⧸ derivedSeries k L 1)) +
          m * (Module.finrank k (L ⧸ (center k L).toSubmodule) - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L _ _ _ _ hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hbot : derivedSeries k L 1 = ⊥ := by
        apply LieSubmodule.toSubmodule_injective
        rw [LieSubmodule.bot_toSubmodule]
        exact Submodule.finrank_eq_zero.mp hm
      let e : L ≃ₗ⁅k⁆ (L ⧸ derivedSeries k L 1) :=
        { (derivedSeries k L 1).mkQ with
          invFun := fun q ↦ (derivedSeries k L 1).liftQ LieHom.id
            (fun x hx ↦ by
              rw [LieHom.mem_ker, LieHom.id_apply]
              rw [hbot, LieSubmodule.mem_bot] at hx
              exact hx) q
          left_inv := fun x ↦ by
            change (derivedSeries k L 1).liftQ LieHom.id _ ((derivedSeries k L 1).mkQ x) = x
            rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, LieHom.id_apply]
          right_inv := fun q ↦ by
            obtain ⟨x, rfl⟩ := (derivedSeries k L 1).surjective_mkQ q
            change (derivedSeries k L 1).mkQ ((derivedSeries k L 1).liftQ LieHom.id _
              ((derivedSeries k L 1).mkQ x)) = (derivedSeries k L 1).mkQ x
            rw [show (derivedSeries k L 1).liftQ LieHom.id _ ((derivedSeries k L 1).mkQ x) = x by
              rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, LieHom.id_apply]] }
      rw [(secondHomologyCongr e).finrank_eq, zero_mul, add_zero]
    · have hne : derivedSeries k L 1 ≠ ⊥ := by
        intro hbot
        have hm0 : Module.finrank k ↥(derivedSeries k L 1) = 0 := by
          change Module.finrank k (derivedSeries k L 1).toSubmodule = 0
          rw [hbot, LieSubmodule.bot_toSubmodule, finrank_bot]
        omega
      obtain ⟨C, hCD, hCZ, hC_dim⟩ := exists_oneDim_ideal_le_derived_inf_center hne
      have : LieRing.IsNilpotent (L ⧸ C) := isNilpotent_quotient C
      have hder_quot : derivedSeries k (L ⧸ C) 1 = (derivedSeries k L 1).map C.mkQ :=
        (LieIdeal.derivedSeries_map_eq 1 C.surjective_mkQ).symm
      have hm_quot : Module.finrank k ↥(derivedSeries k (L ⧸ C) 1) = m - 1 := by
        rw [finrank_derivedSeries_quot_one C hCD hC_dim, hm]
      have hih := ih (m - 1) (by omega) hm_quot
      have hM_quot :
          Module.finrank k (SecondHomology k ((L ⧸ C) ⧸ derivedSeries k (L ⧸ C) 1)) =
            Module.finrank k (SecondHomology k (L ⧸ derivedSeries k L 1)) := by
        rw [hder_quot]
        exact (secondHomologyCongr (quotMapQuotLieEquiv hCD)).finrank_eq
      have hZ_quot :
          Module.finrank k ((L ⧸ C) ⧸ (center k (L ⧸ C)).toSubmodule) ≤
            Module.finrank k (L ⧸ (center k L).toSubmodule) :=
        finrank_quot_center_quot_le C
      have hstep := finrank_secondHomology_add_inf_le_quot_center_mul C hCD hCZ
      have hinf_eq : Module.finrank k ↥(derivedSeries k L 1 ⊓ C) = 1 := by
        rw [inf_of_le_right hCD, hC_dim]
      have hZ_pos : 1 ≤ Module.finrank k (L ⧸ (center k L).toSubmodule) := by
        by_contra h0
        have h0' : Module.finrank k (L ⧸ (center k L).toSubmodule) = 0 := by omega
        have htop : (center k L).toSubmodule = ⊤ :=
          Submodule.Quotient.subsingleton_iff.mp ((Module.finrank_zero_iff (R := k)).mp h0')
        apply hne
        rw [← isLieAbelian_iff_derivedSeries_one_eq_bot k]
        refine ⟨fun x y ↦ ?_⟩
        have hy : y ∈ center k L := by change y ∈ (center k L).toSubmodule; rw [htop]; trivial
        exact (LieModule.mem_maxTrivSubmodule k L L _).mp hy x
      have hmul :
          (m - 1) * (Module.finrank k ((L ⧸ C) ⧸ (center k (L ⧸ C)).toSubmodule) - 1) ≤
            (m - 1) * (Module.finrank k (L ⧸ (center k L).toSubmodule) - 1) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hZ_quot 1)
      rw [hinf_eq, hC_dim, one_mul] at hstep
      rw [hM_quot] at hih
      have hm_eq : 1 + (m - 1) = m := by omega
      have hsum_mul :
          (m - 1) * (Module.finrank k (L ⧸ (center k L).toSubmodule) - 1) +
              (Module.finrank k (L ⧸ (center k L).toSubmodule) - 1) =
            m * (Module.finrank k (L ⧸ (center k L).toSubmodule) - 1) := by
        rw [← add_one_mul, add_comm, hm_eq]
      omega

/-- **Araskhan--Edalatzadeh--Salemkar bound** (Equation (1.4)): for any finite-dimensional
nilpotent Lie algebra `L` over a field `k`,
`dim M(L) ≤ dim M(L ⧸ L^2) + dim L^2 * (dim (L ⧸ Z(L)) - 1)`. -/
theorem salemkar_bound {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] :
    Module.finrank k (SecondHomology k L) ≤
      Module.finrank k (SecondHomology k (L ⧸ derivedSeries k L 1)) +
        Module.finrank k ↥(derivedSeries k L 1) *
          (Module.finrank k (L ⧸ (center k L).toSubmodule) - 1) :=
  salemkar_bound_aux (Module.finrank k ↥(derivedSeries k L 1)) rfl

/-- **Lemma 2.3**: for a finite-dimensional nilpotent Lie algebra `L` of dimension `n`
with `m = dim L^2` and `d = dim Z(L)`,
`dim M(L) ≤ (n - m)(n - m - 1) / 2 + m(n - d - 1)`. -/
theorem lemma_l4_salemkar_formula {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] :
    Module.finrank k (SecondHomology k L) ≤
      (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1)) *
          (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1) - 1) / 2 +
        Module.finrank k ↥(derivedSeries k L 1) *
          (Module.finrank k L - Module.finrank k ↥(center k L) - 1) := by
  have hsal := salemkar_bound (k := k) (L := L)
  have hder_sum := Submodule.finrank_quotient_add_finrank (derivedSeries k L 1).toSubmodule
  have hZ_sum := Submodule.finrank_quotient_add_finrank (center k L).toSubmodule
  have hq_ab : IsLieAbelian (L ⧸ derivedSeries k L 1) := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (derivedSeries k L 1).surjective_mkQ u
    obtain ⟨y, rfl⟩ := (derivedSeries k L 1).surjective_mkQ v
    rw [← LieHom.map_lie, (derivedSeries k L 1).mkQ_eq_zero]
    exact bracket_mem_derivedSeries_one k L x y
  have hq_mult := (finrank_secondHomology_eq_iff_isLieAbelian k (L ⧸ derivedSeries k L 1)).mpr hq_ab
  have hq_dim : Module.finrank k (L ⧸ derivedSeries k L 1) =
      Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1) := by
    change Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) +
        Module.finrank k ↥(derivedSeries k L 1) = Module.finrank k L at hder_sum
    change Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) = _
    omega
  have hZ_dim : Module.finrank k (L ⧸ (center k L).toSubmodule) =
      Module.finrank k L - Module.finrank k ↥(center k L) := by
    change _ + Module.finrank k ↥(center k L) = Module.finrank k L at hZ_sum
    omega
  rw [hq_mult, hq_dim, hZ_dim] at hsal
  exact hsal

private lemma niroomand_russo_base {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L]
    (hm1 : Module.finrank k ↥(derivedSeries k L 1) = 1) :
    Module.finrank k (SecondHomology k L) ≤
      (Module.finrank k L - 1) * (Module.finrank k L - 2) / 2 + 1 := by
  let C : LieIdeal k L := derivedSeries k L 1
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank k C.toSubmodule = 0 := by
      rw [hbot, LieSubmodule.bot_toSubmodule, finrank_bot]
    change Module.finrank k C.toSubmodule = 1 at hm1
    omega
  obtain ⟨C₀, hC₀D, hC₀Z, hC₀_dim⟩ := exists_oneDim_ideal_le_derived_inf_center hC_ne
  have hC_eq : C₀ = C := by
    apply LieSubmodule.toSubmodule_injective
    apply Submodule.eq_of_le_of_finrank_eq hC₀D
    have h1 : Module.finrank k C₀.toSubmodule = 1 := hC₀_dim
    have h2 : Module.finrank k C.toSubmodule = 1 := hm1
    exact h1.trans h2.symm
  have hCZ : C ≤ center k L := hC_eq ▸ hC₀Z
  obtain ⟨z, hz_ne, hz_span⟩ := finrank_eq_one_iff'.mp (hm1 : Module.finrank k C = 1)
  have hbr_exists : ∃ a b : L, ⁅a, b⁆ = z.1 := by
    have hne0 : ∃ a b : L, ⁅a, b⁆ ≠ 0 := by
      by_contra hno
      push Not at hno
      have hbot : C.toSubmodule = ⊥ := by
        change (derivedSeries k L 1).toSubmodule = ⊥
        rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq, eq_bot_iff,
          Submodule.span_le]
        rintro _ ⟨a, b, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_bot]
        exact hno a b
      exact hC_ne (LieSubmodule.toSubmodule_injective (by simpa using hbot))
    obtain ⟨a, b, hab⟩ := hne0
    obtain ⟨c, hc⟩ := hz_span ⟨⁅a, b⁆, bracket_mem_derivedSeries_one k L a b⟩
    have hc0 : c ≠ 0 := by
      intro hc0
      apply hab
      have := congrArg Subtype.val hc
      simpa [hc0] using this.symm
    refine ⟨c⁻¹ • a, b, ?_⟩
    have hval := congrArg Subtype.val hc
    change c • z.1 = ⁅a, b⁆ at hval
    rw [smul_lie, ← hval, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  obtain ⟨a, b, hab⟩ := hbr_exists
  have hgar_mem : ∀ w : C, ∀ x : L,
      GarlandCover.pair k L ![w.1, x] ∈ SecondHomology k L := fun w x ↦ by
    change GarlandCover.pair k L ![w.1, x] ∈ (GarlandCover.proj k L).ker
    rw [LieHom.mem_ker, GarlandCover.proj_pair]
    change ⁅w.1, x⁆ = 0
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k L L _).mp (hCZ w.2) x, neg_zero]
  let ua : SecondHomology k L := ⟨GarlandCover.pair k L ![z.1, a], hgar_mem z a⟩
  let ub : SecondHomology k L := ⟨GarlandCover.pair k L ![z.1, b], hgar_mem z b⟩
  let ψ : (Fin 2 → k) →ₗ[k] SecondHomology k L :=
    { toFun := fun c ↦ c 0 • ua + c 1 • ub
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply] }
  have hrange_le : LinearMap.range (centralPairTensorToSecondHomology k L C hCZ) ≤
      LinearMap.range ψ := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul w q =>
      obtain ⟨x, rfl⟩ := Abelianization.mk_surjective k L q
      obtain ⟨s, hs⟩ := hz_span w
      have hw1 : w.1 = s • z.1 := by rw [← hs]; rfl
      obtain ⟨α, hα⟩ := hz_span ⟨⁅a, x⁆, bracket_mem_derivedSeries_one k L a x⟩
      obtain ⟨β, hβ⟩ := hz_span ⟨⁅b, x⁆, bracket_mem_derivedSeries_one k L b x⟩
      have hα' : α • z.1 = ⁅a, x⁆ := congrArg Subtype.val hα
      have hβ' : β • z.1 = ⁅b, x⁆ := congrArg Subtype.val hβ
      let r : L := x + β • a - α • b
      have har : ⁅a, r⁆ = 0 := by
        dsimp [r]
        rw [lie_sub, lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero, hab, hα', sub_self]
      have hbr : ⁅b, r⁆ = 0 := by
        dsimp [r]
        rw [lie_sub, lie_add, lie_smul, lie_smul, lie_self, smul_zero, sub_zero,
          ← lie_skew b a, hab, smul_neg, hβ', add_neg_cancel]
      have hpair_zr : GarlandCover.pair k L ![z.1, r] = 0 := by
        have hjac := GarlandCover.pair_jacobi k L a b r
        have hra : ⁅r, a⁆ = 0 := by rw [← lie_skew, har, neg_zero]
        have hz1 : GarlandCover.pair k L ![0, a] = 0 := (GarlandCover.pair k L).map_coord_zero 0 rfl
        have hz2 : GarlandCover.pair k L ![0, b] = 0 := (GarlandCover.pair k L).map_coord_zero 0 rfl
        rw [hab, hbr, hra, hz1, hz2, add_zero, add_zero] at hjac
        exact hjac
      have hxeq : x = (-β) • a + α • b + r := by dsimp [r]; rw [neg_smul]; abel
      have hpair_eq : GarlandCover.pair k L ![w.1, x] =
          (s * (-β)) • GarlandCover.pair k L ![z.1, a] +
            (s * α) • GarlandCover.pair k L ![z.1, b] := by
        have hu0 : ![w.1, x] = Function.update ![z.1, x] 0 (s • z.1) := by
          ext i; fin_cases i <;> simp [hw1]
        have hu1 : Function.update ![z.1, x] 0 z.1 = ![z.1, x] := by ext i; fin_cases i <;> rfl
        rw [hu0, (GarlandCover.pair k L).map_update_smul, hu1]
        have hv0 : ![z.1, x] = Function.update ![z.1, (-β) • a + α • b] 1
            (((-β) • a + α • b) + r) := by
          ext i; fin_cases i <;> simp [hxeq]
        have hv1 : Function.update ![z.1, (-β) • a + α • b] 1 ((-β) • a + α • b) =
            ![z.1, (-β) • a + α • b] := by ext i; fin_cases i <;> rfl
        have hv2 : Function.update ![z.1, (-β) • a + α • b] 1 r = ![z.1, r] := by
          ext i; fin_cases i <;> rfl
        rw [hv0, (GarlandCover.pair k L).map_update_add, hv1, hv2, hpair_zr, add_zero]
        have hw0 : ![z.1, (-β) • a + α • b] = Function.update ![z.1, (-β) • a] 1
            ((-β) • a + α • b) := by ext i; fin_cases i <;> rfl
        have hw1' : Function.update ![z.1, (-β) • a] 1 ((-β) • a) = ![z.1, (-β) • a] := by
          ext i; fin_cases i <;> rfl
        have hw2' : Function.update ![z.1, (-β) • a] 1 (α • b) = ![z.1, α • b] := by
          ext i; fin_cases i <;> rfl
        rw [hw0, (GarlandCover.pair k L).map_update_add, hw1', hw2']
        have ha0 : ![z.1, (-β) • a] = Function.update ![z.1, a] 1 ((-β) • a) := by
          ext i; fin_cases i <;> rfl
        have ha1 : Function.update ![z.1, a] 1 a = ![z.1, a] := by ext i; fin_cases i <;> rfl
        have hb0 : ![z.1, α • b] = Function.update ![z.1, b] 1 (α • b) := by
          ext i; fin_cases i <;> rfl
        have hb1 : Function.update ![z.1, b] 1 b = ![z.1, b] := by ext i; fin_cases i <;> rfl
        rw [ha0, (GarlandCover.pair k L).map_update_smul, ha1,
          hb0, (GarlandCover.pair k L).map_update_smul, hb1, smul_add, smul_smul, smul_smul]
      have hvec : centralPairTensorToSecondHomology k L C hCZ
          (w ⊗ₜ[k] Abelianization.mk k L x) =
          (s * (-β)) • ua + (s * α) • ub := Subtype.ext <| by
        change (centralPairTensorToSecondHomology k L C hCZ
          (w ⊗ₜ[k] Abelianization.mk k L x)).1 = (s * (-β)) • ua.1 + (s * α) • ub.1
        exact (coe_centralPairTensorToSecondHomology_tmul (R := k) (L := L) (Z := C) (hZ := hCZ)
          (z := w) (x := x)).trans hpair_eq
      refine ⟨![s * (-β), s * α], ?_⟩
      change (s * (-β)) • ua + (s * α) • ub = _
      exact hvec.symm
    | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  have hker_dim : Module.finrank k (LinearMap.ker (secondHomologyMap C.mkQ)) ≤ 2 := by
    rw [(exact_centralPairTensorToSecondHomology_secondHomologyMap k L C hCZ).linearMap_ker_eq]
    refine (Submodule.finrank_mono hrange_le).trans ?_
    exact (LinearMap.finrank_range_le ψ).trans (by rw [Module.finrank_fin_fun])
  have hq_ab : IsLieAbelian (L ⧸ C) := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := C.surjective_mkQ u
    obtain ⟨y, rfl⟩ := C.surjective_mkQ v
    rw [← LieHom.map_lie, C.mkQ_eq_zero]
    exact bracket_mem_derivedSeries_one k L x y
  have hq_mult := (finrank_secondHomology_eq_iff_isLieAbelian k (L ⧸ C)).mpr hq_ab
  have hq_dim : Module.finrank k (L ⧸ C) = Module.finrank k L - 1 := by
    have hq := Submodule.finrank_quotient_add_finrank C.toSubmodule
    change Module.finrank k (L ⧸ C) + Module.finrank k C.toSubmodule = Module.finrank k L at hq
    have hm1' : Module.finrank k C.toSubmodule = 1 := hm1
    omega
  have hrn_β := LinearMap.finrank_range_add_finrank_ker (secondHomologyMap C.mkQ)
  have hrn_γ := LinearMap.finrank_range_add_finrank_ker
    (secondHomologyQuotMapToDerivedInfCenter k L C hCZ)
  have hrange_γ :
      LinearMap.range (secondHomologyQuotMapToDerivedInfCenter k L C hCZ) = ⊤ :=
    LinearMap.range_eq_top.mpr (secondHomologyQuotMapToDerivedInfCenter_surjective k L C hCZ)
  have hker_γ :
      LinearMap.ker (secondHomologyQuotMapToDerivedInfCenter k L C hCZ) =
        LinearMap.range (secondHomologyMap C.mkQ) :=
    (exact_secondHomologyMap_secondHomologyQuotMapToDerivedInfCenter k L C hCZ).linearMap_ker_eq
  rw [hrange_γ, finrank_top, hker_γ] at hrn_γ
  have hinf_eq : Module.finrank k ↥(derivedSeries k L 1 ⊓ C) = 1 := by
    rw [inf_idem]
    exact hm1
  rw [hinf_eq, hq_mult, hq_dim, show Module.finrank k L - 1 - 1 = Module.finrank k L - 2 by omega]
    at hrn_γ
  omega

private lemma niroomand_russo_bound_aux {k : Type*} [Field k] :
    ∀ (m : ℕ) {L : Type*} [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
      [LieRing.IsNilpotent L], ¬ IsLieAbelian L →
      Module.finrank k ↥(derivedSeries k L 1) = m →
      Module.finrank k (SecondHomology k L) ≤
        (Module.finrank k L + m - 2) * (Module.finrank k L - m - 1) / 2 + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L _ _ _ _ hnonab' hm
    have hne : derivedSeries k L 1 ≠ ⊥ := by
      rw [isLieAbelian_iff_derivedSeries_one_eq_bot k] at hnonab'
      exact hnonab'
    have hm_pos : 1 ≤ m := hm ▸ (finrank_derivedSeries_pos_and_center_pos k hnonab').1
    rcases eq_or_lt_of_le hm_pos with rfl | hm2
    · have hbase := niroomand_russo_base (k := k) (L := L) hm
      simpa [show Module.finrank k L + 1 - 2 = Module.finrank k L - 1 by omega,
        show Module.finrank k L - 1 - 1 = Module.finrank k L - 2 by omega] using hbase
    · obtain ⟨C, hCD, hCZ, hC_dim⟩ := exists_oneDim_ideal_le_derived_inf_center hne
      have : LieRing.IsNilpotent (L ⧸ C) := isNilpotent_quotient C
      have hm_quot : Module.finrank k ↥(derivedSeries k (L ⧸ C) 1) = m - 1 := by
        rw [finrank_derivedSeries_quot_one C hCD hC_dim, hm]
      have hquot_nonab : ¬ IsLieAbelian (L ⧸ C) := by
        rw [isLieAbelian_iff_derivedSeries_one_eq_bot k]
        intro hbot
        have h0 : Module.finrank k ↥(derivedSeries k (L ⧸ C) 1) = 0 := by
          change Module.finrank k (derivedSeries k (L ⧸ C) 1).toSubmodule = 0
          rw [hbot, LieSubmodule.bot_toSubmodule, finrank_bot]
        omega
      have hih := ih (m - 1) (by omega) hquot_nonab hm_quot
      have hstep := finrank_secondHomology_add_inf_le_quot_add_mul k L C hCZ
      have hinf_eq : Module.finrank k ↥(derivedSeries k L 1 ⊓ C) = 1 := by
        rw [inf_of_le_right hCD, hC_dim]
      have hquot_n : Module.finrank k (L ⧸ C) = Module.finrank k L - 1 := by
        have hq := Submodule.finrank_quotient_add_finrank C.toSubmodule
        change Module.finrank k (L ⧸ C) + Module.finrank k C.toSubmodule = Module.finrank k L at hq
        have hC_sub : Module.finrank k C.toSubmodule = 1 := hC_dim
        omega
      have hu_ge2 : 2 ≤ Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) :=
        two_le_finrank_quot_derivedSeries_of_isNilpotent k L hnonab'
      have hsum_m : Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) + m =
          Module.finrank k L := by
        rw [← hm]
        exact Submodule.finrank_quotient_add_finrank (derivedSeries k L 1).toSubmodule
      have hab_eq : Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) =
          Module.finrank k L - m := by
        have hq := Submodule.finrank_quotient_add_finrank (derivedSeries k L 1).toSubmodule
        change Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) +
          Module.finrank k ↥(derivedSeries k L 1) =
          Module.finrank k L at hq
        omega
      set n := Module.finrank k L
      have hn_ge : m + 2 ≤ n := by omega
      have h1 : n - 1 + (m - 1) - 2 = n + m - 4 := by omega
      have h2 : n - 1 - (m - 1) - 1 = n - m - 1 := by omega
      rw [hquot_n, h1, h2] at hih
      change Module.finrank k (SecondHomology k L) +
          Module.finrank k ↥(derivedSeries k L 1 ⊓ C) ≤
        Module.finrank k (SecondHomology k (L ⧸ C)) +
          Module.finrank k C * Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) at hstep
      rw [hinf_eq, hC_dim, one_mul, hab_eq] at hstep
      have hdvd : 2 ∣ (n + m - 4) * (n - m - 1) := by
        rcases Nat.even_or_odd (n - m - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨(n + m - 4) * q, by rw [hq]; ring⟩
        · refine ⟨((n + m - 4) / 2) * (n - m - 1), ?_⟩
          have hev : 2 ∣ n + m - 4 := by omega
          rcases hev with ⟨p, hp⟩
          rw [hp, Nat.mul_div_cancel_left _ two_pos]
          ring
      have hdiv_step :
          (n + m - 4) * (n - m - 1) / 2 + (n - m - 1) =
            (n + m - 2) * (n - m - 1) / 2 := by
        rcases hdvd with ⟨q, hq⟩
        have hq2 : (n + m - 2) * (n - m - 1) = 2 * (q + (n - m - 1)) := by
          have hsub : n + m - 2 = (n + m - 4) + 2 := by omega
          rw [hsub, add_mul, hq]
          ring
        rw [hq, hq2, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
      omega

/-- **Niroomand--Russo upper bound** (Equation (1.3)): for any finite-dimensional nonabelian
nilpotent Lie algebra `L` over a field `k` with `n = dim L` and `m = dim L^2 ≥ 1`,
`dim M(L) ≤ (n + m - 2)(n - m - 1) / 2 + 1`. -/
theorem niroomand_russo_bound {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] (hnonab : ¬ IsLieAbelian L) :
    Module.finrank k (SecondHomology k L) ≤
      (Module.finrank k L + Module.finrank k ↥(derivedSeries k L 1) - 2) *
          (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1) - 1) / 2 + 1 :=
  niroomand_russo_bound_aux (Module.finrank k ↥(derivedSeries k L 1)) hnonab rfl

end NilpotentMultiplierBounds

section TheoremT1

/-- Strict separation in **Theorem 1.1**: under the exact hypotheses of
`theorem_t1_nice_le_salemkar` (`n ≥ 3`, `d ≥ 1`, `m ≥ 1`, `m ≤ ⌊(n - 2) / (d + 1)⌋`),
Equation (1.3) is **strictly** tighter than Equation (1.4) because `m^2 ≥ 1`. -/
theorem theorem_t1_nice_lt_salemkar {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] (hnonab : ¬ IsLieAbelian L)
    (hm_bound : Module.finrank k ↥(derivedSeries k L 1) ≤
      (Module.finrank k L - 2) / (Module.finrank k ↥(center k L) + 1)) :
    (Module.finrank k L + Module.finrank k ↥(derivedSeries k L 1) - 2) *
          (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1) - 1) / 2 + 1 <
      (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1)) *
          (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1) - 1) / 2 +
        Module.finrank k ↥(derivedSeries k L 1) *
          (Module.finrank k L - Module.finrank k ↥(center k L) - 1) := by
  set n := Module.finrank k L
  set m := Module.finrank k ↥(derivedSeries k L 1)
  set d := Module.finrank k ↥(center k L)
  obtain ⟨hm_pos, _⟩ := finrank_derivedSeries_pos_and_center_pos k hnonab
  have hu2 : 2 ≤ Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) :=
    two_le_finrank_quot_derivedSeries_of_isNilpotent k L hnonab
  have hsum : Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) + m = n :=
    Submodule.finrank_quotient_add_finrank (derivedSeries k L 1).toSubmodule
  have hmul_le : m * (d + 1) ≤ n - 2 := (Nat.le_div_iff_mul_le (by omega)).mp hm_bound
  have hev_l : 2 ∣ (n + m - 2) * (n - m - 1) := by
    rcases Nat.even_or_odd (n - m - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨(n + m - 2) * q, by rw [hq]; ring⟩
    · have hev : 2 ∣ n + m - 2 := by omega
      rcases hev with ⟨p, hp⟩
      exact ⟨p * (n - m - 1), by rw [hp]; ring⟩
  have hev_r : 2 ∣ (n - m) * (n - m - 1) := (Nat.even_mul_pred_self (n - m)).two_dvd
  rcases hev_l with ⟨ql, hql⟩
  rcases hev_r with ⟨qr, hqr⟩
  have hd_le_n : d + 1 ≤ n := by
    have : 1 * (d + 1) ≤ m * (d + 1) := Nat.mul_le_mul_right _ hm_pos
    omega
  have hdiff_2 : 2 * qr + 2 * (m * (n - d - 1)) ≥ 2 * ql + 4 := by
    zify [show 2 ≤ n + m by omega, show m ≤ n by omega, show 1 ≤ n - m by omega,
      show d ≤ n by omega, show 1 ≤ n - d by omega, show 2 ≤ n by omega] at hql hqr hmul_le ⊢
    nlinarith
  rw [hql, hqr, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
  omega

/-- **Comparison theorem (Theorem 1.1, integer inequality)**: for any finite-dimensional
nonabelian nilpotent Lie algebra `L` of dimension `n = dim L`, derived dimension `m = dim L^2`, and
center dimension `d = dim Z(L)`, whenever `m ≤ (n - 2) / (d + 1)`, the Niroomand--Russo bound
Equation (1.3) is at least as sharp as the Salemkar bound (Lemma 2.3). -/
theorem theorem_t1_nice_le_salemkar {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] (hnonab : ¬ IsLieAbelian L)
    (hm_bound : Module.finrank k ↥(derivedSeries k L 1) ≤
      (Module.finrank k L - 2) / (Module.finrank k ↥(center k L) + 1)) :
    (Module.finrank k L + Module.finrank k ↥(derivedSeries k L 1) - 2) *
          (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1) - 1) / 2 + 1 ≤
      (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1)) *
          (Module.finrank k L - Module.finrank k ↥(derivedSeries k L 1) - 1) / 2 +
        Module.finrank k ↥(derivedSeries k L 1) *
          (Module.finrank k L - Module.finrank k ↥(center k L) - 1) :=
  (theorem_t1_nice_lt_salemkar hnonab hm_bound).le

/-- Rational form of **Theorem 1.1**:
`(1/2)(n + m - 2)(n - m - 1) + 1 ≤ (1/2)(n - m)(n - m - 1) + m(n - d - 1)`. -/
theorem theorem_t1_nice_le_salemkar_rat {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [FiniteDimensional k L] [LieRing.IsNilpotent L] (hnonab : ¬ IsLieAbelian L)
    (hm_bound : Module.finrank k ↥(derivedSeries k L 1) ≤
      (Module.finrank k L - 2) / (Module.finrank k ↥(center k L) + 1)) :
    (1 / 2 : ℚ) * ((Module.finrank k L : ℚ) + (Module.finrank k ↥(derivedSeries k L 1) : ℚ) - 2) *
          ((Module.finrank k L : ℚ) - (Module.finrank k ↥(derivedSeries k L 1) : ℚ) - 1) + 1 ≤
      (1 / 2 : ℚ) * ((Module.finrank k L : ℚ) - (Module.finrank k ↥(derivedSeries k L 1) : ℚ)) *
          ((Module.finrank k L : ℚ) - (Module.finrank k ↥(derivedSeries k L 1) : ℚ) - 1) +
        (Module.finrank k ↥(derivedSeries k L 1) : ℚ) *
          ((Module.finrank k L : ℚ) - (Module.finrank k ↥(center k L) : ℚ) - 1) := by
  set n := Module.finrank k L
  set m := Module.finrank k ↥(derivedSeries k L 1)
  set d := Module.finrank k ↥(center k L)
  have hnat := theorem_t1_nice_le_salemkar (k := k) (L := L) hnonab hm_bound
  obtain ⟨hm_pos, _⟩ := finrank_derivedSeries_pos_and_center_pos k hnonab
  have hu2 : 2 ≤ Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) :=
    two_le_finrank_quot_derivedSeries_of_isNilpotent k L hnonab
  have hsum : Module.finrank k (L ⧸ (derivedSeries k L 1).toSubmodule) + m = n :=
    Submodule.finrank_quotient_add_finrank (derivedSeries k L 1).toSubmodule
  have hmul_le : m * (d + 1) ≤ n - 2 := (Nat.le_div_iff_mul_le (by omega)).mp hm_bound
  have hd_le_n : d + 1 ≤ n := by
    have : 1 * (d + 1) ≤ m * (d + 1) := Nat.mul_le_mul_right _ hm_pos
    omega
  have hev_l : 2 ∣ (n + m - 2) * (n - m - 1) := by
    rcases Nat.even_or_odd (n - m - 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨(n + m - 2) * q, by rw [hq]; ring⟩
    · have hev : 2 ∣ n + m - 2 := by omega
      rcases hev with ⟨p, hp⟩
      exact ⟨p * (n - m - 1), by rw [hp]; ring⟩
  have hev_r : 2 ∣ (n - m) * (n - m - 1) := (Nat.even_mul_pred_self (n - m)).two_dvd
  have hl_eq : (((n + m - 2) * (n - m - 1) / 2 + 1 : ℕ) : ℚ) =
      (1 / 2 : ℚ) * ((n : ℚ) + (m : ℚ) - 2) * ((n : ℚ) - (m : ℚ) - 1) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_div hev_l (by norm_num), Nat.cast_mul,
      Nat.cast_sub (by omega : 2 ≤ n + m), Nat.cast_sub (by omega : 1 ≤ n - m),
      Nat.cast_add, Nat.cast_sub (by omega : m ≤ n), Nat.cast_ofNat, Nat.cast_one]
    ring
  have hr_eq : (((n - m) * (n - m - 1) / 2 + m * (n - d - 1) : ℕ) : ℚ) =
      (1 / 2 : ℚ) * ((n : ℚ) - (m : ℚ)) * ((n : ℚ) - (m : ℚ) - 1) +
        (m : ℚ) * ((n : ℚ) - (d : ℚ) - 1) := by
    rw [Nat.cast_add, Nat.cast_div hev_r (by norm_num), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n - m), Nat.cast_sub (by omega : m ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n - d), Nat.cast_sub (by omega : d ≤ n), Nat.cast_one]
    ring
  rw [← hl_eq, ← hr_eq]
  exact_mod_cast hnat

/-- Non-vacuity witness for **Theorem 1.1** on `SymplecticHeisenbergLie ℚ 2`:
`n = 5`, `m = 1`, `d = 1`, `m ≤ ⌊(5 - 2) / (1 + 1)⌋ = 1`, and Equation (1.3) gives `7` whereas
Equation (1.4) gives `9` (`7 < 9`). -/
theorem theorem_t1_nonvacuous :
    let L := SymplecticHeisenbergLie ℚ 2
    let _ : LieRing.IsNilpotent L :=
      (LieModule.isNilpotent_iff ℚ L L).mpr
        ⟨2, SymplecticHeisenbergLie.lowerCentralSeries_two_eq_bot ℚ 2⟩
    ¬ IsLieAbelian L ∧
      Module.finrank ℚ L = 5 ∧
      Module.finrank ℚ ↥(derivedSeries ℚ L 1) = 1 ∧
      Module.finrank ℚ ↥(center ℚ L) = 1 ∧
      Module.finrank ℚ (SecondHomology ℚ L) ≤ 7 ∧
      7 < 9 ∧
      (Module.finrank ℚ L + Module.finrank ℚ ↥(derivedSeries ℚ L 1) - 2) *
          (Module.finrank ℚ L - Module.finrank ℚ ↥(derivedSeries ℚ L 1) - 1) / 2 + 1 = 7 ∧
      (Module.finrank ℚ L - Module.finrank ℚ ↥(derivedSeries ℚ L 1)) *
          (Module.finrank ℚ L - Module.finrank ℚ ↥(derivedSeries ℚ L 1) - 1) / 2 +
        Module.finrank ℚ ↥(derivedSeries ℚ L 1) *
          (Module.finrank ℚ L - Module.finrank ℚ ↥(center ℚ L) - 1) = 9 := by
  let L := SymplecticHeisenbergLie ℚ 2
  have : LieRing.IsNilpotent L :=
    (LieModule.isNilpotent_iff ℚ L L).mpr
      ⟨2, SymplecticHeisenbergLie.lowerCentralSeries_two_eq_bot ℚ 2⟩
  have hn : Module.finrank ℚ L = 5 := SymplecticHeisenbergLie.finrank_eq ℚ 2
  have hcenter_eq : center ℚ L = derivedSeries ℚ L 1 :=
    SymplecticHeisenbergLie.center_eq_derivedSeries_one ℚ (by decide)
  have hm : Module.finrank ℚ ↥(derivedSeries ℚ L 1) = 1 := by
    let e : ↥(derivedSeries ℚ L 1) ≃ₗ[ℚ] ℚ :=
      { toFun := fun x ↦ x.1.centerCoord
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun r ↦ ⟨⟨0, r⟩, (SymplecticHeisenbergLie.mem_derivedSeries_one_iff ℚ
          (by decide) _).mpr rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| SymplecticHeisenbergLie.ext
          ((SymplecticHeisenbergLie.mem_derivedSeries_one_iff ℚ (by decide) x).mp hx).symm rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq.trans (Module.finrank_self ℚ)
  have hd : Module.finrank ℚ ↥(center ℚ L) = 1 := by
    rw [hcenter_eq]
    exact hm
  have hnonab : ¬ IsLieAbelian L := by
    rw [isLieAbelian_iff_derivedSeries_one_eq_bot ℚ]
    intro hbot
    have h0 : Module.finrank ℚ ↥(derivedSeries ℚ L 1) = 0 := by
      change Module.finrank ℚ (derivedSeries ℚ L 1).toSubmodule = 0
      rw [hbot, LieSubmodule.bot_toSubmodule, finrank_bot]
    omega
  have hnice := niroomand_russo_bound (k := ℚ) (L := L) hnonab
  rw [hn, hm] at hnice
  have h7 : Module.finrank ℚ (SecondHomology ℚ L) ≤ 7 := by norm_num at hnice; exact hnice
  refine ⟨hnonab, hn, hm, hd, h7, by decide, ?_, ?_⟩
  · rw [hn, hm]
  · rw [hn, hm, hd]

end TheoremT1

end Papers.arxiv_1302_6728
