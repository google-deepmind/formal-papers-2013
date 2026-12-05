module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jianbing Cao and Yifeng Xue,
"Perturbation analysis for the generalized inverses with prescribed idempotents in Banach
algebras", arXiv:1301.4314 (v1), https://arxiv.org/abs/1301.4314.
Original paper copyright (c) 2013 Jianbing Cao and Yifeng Xue, licensed under Creative Commons
Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1301_4314.Preliminaries

/-!
# Stable Perturbations for Prescribed-Idempotent Generalized Inverses

This module formalizes Section 3 of `arXiv:1301.4314v1` (`main.tex`, lines 191–428), establishing
algebraic and gap-analytic characterizations of perturbations $\bar{a} = a + \delta a$ that
preserve $(p, q, l)$-outer, $(p, q, l)$-generalized, and $(p, q)$-outer generalized inverses:
`Ring.IsStablePerturbation`, Jacobson unit/inverse transfers between $1 + a b$ and $1 + b a$,
forward/two-sided resolvent perturbation equivalences for $a^{(2, l)}_{p, q}$, auxiliary idempotent
and Kato directed-gap criteria for $(a + \delta a)^{(l)}_{p, q}$, and intertwining/Peirce
characterizations for $(a + \delta a)^{(2)}_{p, q}$.

## Main declarations

- `Ring.IsStablePerturbation`, `Ring.isStablePerturbation_iff_submodule`,
  `Ring.IsPQLOuterInverse.isStablePerturbation_iff_rightRange_inf_eq_bot`,
  `Ring.HasPQLOuterInverse.isStablePerturbation_pqlOuterInverse_iff`.
- `Ring.exists_left_inv_one_add_mul_of_exists_left_inv`, `Ring.exists_left_inv_one_add_mul_iff`,
  `Ring.exists_right_inv_one_add_mul_iff`, `Ring.isUnit_one_add_mul_iff`,
  `Ring.mul_inverse_one_add_mul`.
- `Ring.HasPQLOuterInverse.isPQLOuterInverse_add_of_isUnit_right`,
  `Ring.HasPQLOuterInverse.hasPQLOuterInverse_add_of_isUnit_right`,
  `Ring.HasPQLOuterInverse.pqlOuterInverse_add_eq_of_isUnit_right`,
  `Ring.HasPQLOuterInverse.isPQLOuterInverse_add_of_isUnit_left`,
  `Ring.HasPQLOuterInverse.hasPQLOuterInverse_add_of_isUnit_left`,
  `Ring.HasPQLOuterInverse.pqlOuterInverse_add_eq_of_isUnit_left`.
- `Ring.isPQLOuterInverse_iff_leftRange_and_leftKer`, `Ring.hasPQLOuterInverse_dual_tfae`,
  `Ring.hasPQLOuterInverse_iff_leftKer_inf_eq_bot_and_isCompl`, `Ring.hasPQLOuterInverse_add_tfae`,
  `Ring.HasPQLOuterInverse.hasPQLOuterInverse_add_iff_isUnit_right`,
  `Ring.HasPQLOuterInverse.hasPQLOuterInverse_add_iff_isUnit_left`,
  `Ring.HasPQLOuterInverse.pqlOuterInverse_add_eq`.
- `Ring.HasPQLOuterInverse.isIdempotentElem_inverse_mul_one_sub_mul`,
  `Ring.HasPQLOuterInverse.rightKer_add_le_rightRange_inverse_mul_one_sub`,
  `Ring.HasPQLOuterInverse.rightKer_add_eq_rightRange_iff_rightRange_inf_eq_bot`,
  `Ring.isPQLGenInverse_iff_hasPQLGenInverse_and_eq`, `Ring.stablePerturbation_pqlGenInverse_tfae`,
  `Ring.HasPQLOuterInverse.hasPQLGenInverse_add_and_eq_iff_rightRange_inf_eq_bot`,
  `Ring.stablePerturbation_mapped_ker_range_tfae`,
  `Ring.HasPQLGenInverse.isUnit_and_rightRange_and_hasPQLGenInverse_add_iff`,
  `Ring.HasPQLGenInverse.isUnit_and_rightRange_and_isPQLGenInverse_add_iff`.
- `Ring.HasPQLGenInverse.rightRange_add_inf_eq_bot_of_directedGap_mul_lt_one`,
  `Ring.HasPQLGenInverse.rightRange_add_inf_eq_bot_of_directedGap_lt`,
  `Ring.HasPQLGenInverse.rightKer_add_inf_eq_bot_of_directedGap_mul_lt_one`,
  `Ring.HasPQLGenInverse.rightKer_add_inf_eq_bot_of_directedGap_lt`,
  `Ring.HasPQLGenInverse.hasPQLGenInverse_add_of_directedGap_and_map`,
  `Ring.HasPQLGenInverse.hasPQLGenInverse_add_of_isUnit_and_directedGap`,
  `Ring.HasPQLGenInverse.hasPQLGenInverse_add_of_or`.
- `Ring.isPQOuterInverse_iff_hasPQOuterInverse_and_eq`, `Ring.hasPQOuterInverse_add_tfae`,
  `Ring.HasPQOuterInverse.hasPQOuterInverse_add_of_commute_perturbation`,
  `Ring.HasPQOuterInverse.hasPQOuterInverse_add_of_perturbation_peirce`.

## Source correspondence

- `main.tex` (`arXiv:1301.4314v1`):
  - Section 3 (lines 193–195): `Ring.IsStablePerturbation`,
    `Ring.isStablePerturbation_iff_submodule`,
    `Ring.IsPQLOuterInverse.isStablePerturbation_iff_rightRange_inf_eq_bot`.
  - Lemma 3.1 (`\label{mlem2.1}`, lines 197–199) & Lemma 3.2 (`\label{mlem2.2}`, lines 201–223):
    `Ring.exists_left_inv_one_add_mul_of_exists_left_inv`, `Ring.isUnit_one_add_mul_iff`,
    `Ring.mul_inverse_one_add_mul`, `Ring.HasPQLOuterInverse.isPQLOuterInverse_add_of_isUnit_right`,
    `Ring.HasPQLOuterInverse.isPQLOuterInverse_add_of_isUnit_left`.
  - Proposition 3.3 (`\label{mprop2.3}`, lines 229–250) & Theorem 3.4 (`\label{mthm2.4}`,
    lines 254–296): `Ring.isPQLOuterInverse_iff_leftRange_and_leftKer`,
    `Ring.hasPQLOuterInverse_dual_tfae`, `Ring.hasPQLOuterInverse_add_tfae`,
    `Ring.HasPQLOuterInverse.pqlOuterInverse_add_eq`.
  - Lemma 3.5 (`\label{mlem2.6}`, lines 298–330), Theorem 3.6 (`\label{mthm2.7}`, lines 334–353),
    & Corollary 3.7 (`\label{mcor2.8}`, lines 356–367):
    `Ring.HasPQLOuterInverse.rightKer_add_eq_rightRange_iff_rightRange_inf_eq_bot`,
    `Ring.stablePerturbation_pqlGenInverse_tfae`, `Ring.stablePerturbation_mapped_ker_range_tfae`.
  - Theorem 3.8 (`\label{tmthm2.7}`, lines 369–384), Lemma 3.9 (`\label{mlem2.10}`, lines 388–394),
    & Corollary 3.10 (`\label{lemas1}`, lines 397–404):
    `Ring.HasPQLGenInverse.isUnit_and_rightRange_and_hasPQLGenInverse_add_iff`,
    `Ring.HasPQLGenInverse.rightRange_add_inf_eq_bot_of_directedGap_lt`,
    `Ring.HasPQLGenInverse.rightKer_add_inf_eq_bot_of_directedGap_lt`,
    `Ring.HasPQLGenInverse.hasPQLGenInverse_add_of_or`.
  - Theorem 3.11 (`\label{mthm2.12}`, lines 408–419) & Corollary 3.12 (lines 421–427):
    `Ring.hasPQOuterInverse_add_tfae`,
    `Ring.HasPQOuterInverse.hasPQOuterInverse_add_of_commute_perturbation`,
    `Ring.HasPQOuterInverse.hasPQOuterInverse_add_of_perturbation_peirce`.
-/

@[expose] public section

namespace Papers.arxiv_1301_4314

namespace Ring

/-! ### 1. Stable perturbation predicate -/

section StablePerturbationDef
variable {A : Type*} [Ring A]

/-- Relative to a generalized inverse $b$ of $a \in A$, an element $a' \in A$ is a *stable
perturbation* of $a$ if $R_r(a') \cap K_r(b) = \{0\}$. -/
def IsStablePerturbation : A → A → A → Prop := fun _ b a' ↦ rightRange ℤ a' ⊓ rightKer ℤ b = ⊥

lemma isStablePerturbation_def (a b a' : A) :
    IsStablePerturbation a b a' = (rightRange ℤ a' ⊓ rightKer ℤ b = ⊥) := rfl
@[grind =] theorem isStablePerturbation_iff {a b a' : A} :
    IsStablePerturbation a b a' ↔ rightRange ℤ a' ⊓ rightKer ℤ b = ⊥ := Iff.rfl

/-- Characterization of `IsStablePerturbation` over an arbitrary commutative base semiring `𝕜`. -/
theorem isStablePerturbation_iff_submodule (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    {a b a' : A} : IsStablePerturbation a b a' ↔ rightRange 𝕜 a' ⊓ rightKer 𝕜 b = ⊥ := by
  rw [isStablePerturbation_iff, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩ <;>
  · rcases Submodule.mem_inf.mp hx with ⟨hxr, hxk⟩
    rw [mem_rightRange_iff] at hxr; rw [mem_rightKer_iff] at hxk
    exact h x (Submodule.mem_inf.mpr ⟨mem_rightRange_iff.mpr hxr, mem_rightKer_iff.mpr hxk⟩)

/-- For $b = a^{(2, l)}_{p, q}$, $a'$ is a stable perturbation of $a$ iff
$R_r(a') \cap R_r(q) = \{0\}$. -/
theorem IsPQLOuterInverse.isStablePerturbation_iff_rightRange_inf_eq_bot (𝕜 : Type*)
    [CommSemiring 𝕜] [Algebra 𝕜 A] {a p q b a' : A} (hb : IsPQLOuterInverse a p q b) :
    IsStablePerturbation a b a' ↔ rightRange 𝕜 a' ⊓ rightRange 𝕜 q = ⊥ := by
  rw [isStablePerturbation_iff_submodule 𝕜, hb.rightKer_eq 𝕜]

/-- Specialization of `IsStablePerturbation` to `pqlOuterInverse a p q`. -/
theorem HasPQLOuterInverse.isStablePerturbation_pqlOuterInverse_iff (𝕜 : Type*)
    [CommSemiring 𝕜] [Algebra 𝕜 A] {a p q a' : A} (ha : HasPQLOuterInverse a p q) :
    IsStablePerturbation a (pqlOuterInverse a p q) a' ↔ rightRange 𝕜 a' ⊓ rightRange 𝕜 q = ⊥ :=
  ha.isPQLOuterInverse_pqlOuterInverse.isStablePerturbation_iff_rightRange_inf_eq_bot 𝕜

end StablePerturbationDef

/-! ### 2. Jacobson one-sided and two-sided invertibility transfer -/

section JacobsonTransfer
variable {A : Type*} [Ring A]

/-- If $1 + a b$ is left invertible in $A$, then $1 + b a$ is left invertible via $1 - b u a$. -/
theorem exists_left_inv_one_add_mul_of_exists_left_inv {a b : A}
    (h : ∃ u : A, u * (1 + a * b) = 1) : ∃ v : A, v * (1 + b * a) = 1 := by
  rcases h with ⟨u, hu⟩
  have hcomm : a * (1 + b * a) = (1 + a * b) * a := by
    rw [mul_add, mul_one, add_mul, one_mul, mul_assoc]
  have key : b * u * a * (1 + b * a) = b * a := by
    calc b * u * a * (1 + b * a) = b * (u * (a * (1 + b * a))) := by simp only [mul_assoc]
      _ = b * (u * (1 + a * b)) * a := by rw [hcomm]; simp only [mul_assoc]
      _ = b * a := by rw [hu, mul_one]
  exact ⟨1 - b * u * a, by rw [sub_mul, one_mul, key, add_sub_cancel_right]⟩

/-- Symmetric left-invertibility equivalence between $1 + a b$ and $1 + b a$. -/
theorem exists_left_inv_one_add_mul_iff {a b : A} :
    (∃ u : A, u * (1 + a * b) = 1) ↔ ∃ v : A, v * (1 + b * a) = 1 :=
  ⟨exists_left_inv_one_add_mul_of_exists_left_inv, exists_left_inv_one_add_mul_of_exists_left_inv⟩

private lemma exists_right_inv_one_add_mul_of_exists_right_inv {a b : A}
    (h : ∃ u : A, (1 + a * b) * u = 1) : ∃ v : A, (1 + b * a) * v = 1 := by
  rcases h with ⟨u, hu⟩
  have hcomm : (1 + b * a) * b = b * (1 + a * b) := by
    rw [add_mul, one_mul, mul_add, mul_one, mul_assoc]
  have key : (1 + b * a) * (b * u * a) = b * a := by
    calc (1 + b * a) * (b * u * a) = ((1 + b * a) * b) * u * a := by simp only [mul_assoc]
      _ = b * ((1 + a * b) * u) * a := by rw [hcomm]; simp only [mul_assoc]
      _ = b * a := by rw [hu, mul_one]
  exact ⟨1 - b * u * a, by rw [mul_sub, mul_one, key, add_sub_cancel_right]⟩

/-- Symmetric right-invertibility equivalence between $1 + a b$ and $1 + b a$. -/
theorem exists_right_inv_one_add_mul_iff {a b : A} :
    (∃ u : A, (1 + a * b) * u = 1) ↔ ∃ v : A, (1 + b * a) * v = 1 :=
  ⟨exists_right_inv_one_add_mul_of_exists_right_inv,
    exists_right_inv_one_add_mul_of_exists_right_inv⟩

/-- Jacobson's lemma: $1 + a b$ is a unit if and only if $1 + b a$ is a unit. -/
theorem isUnit_one_add_mul_iff {a b : A} : IsUnit (1 + a * b) ↔ IsUnit (1 + b * a) := by
  rw [isUnit_iff_exists_and_exists, isUnit_iff_exists_and_exists,
    exists_right_inv_one_add_mul_iff, exists_left_inv_one_add_mul_iff]

/-- Intertwining identity $b (1 + a b)^{-1} = (1 + b a)^{-1} b$ when $1 + a b$ is invertible. -/
theorem mul_inverse_one_add_mul {a b : A} (hu : IsUnit (1 + a * b)) :
    b * Ring.inverse (1 + a * b) = Ring.inverse (1 + b * a) * b := by
  have hv : IsUnit (1 + b * a) := isUnit_one_add_mul_iff.mp hu
  have hcomm : (1 + b * a) * b = b * (1 + a * b) := by
    rw [add_mul, one_mul, mul_add, mul_one, mul_assoc]
  calc b * Ring.inverse (1 + a * b)
      = (Ring.inverse (1 + b * a) * (1 + b * a)) * (b * Ring.inverse (1 + a * b)) := by
          rw [Ring.inverse_mul_cancel _ hv, one_mul]
    _ = Ring.inverse (1 + b * a) * b * ((1 + a * b) * Ring.inverse (1 + a * b)) := by
          simp only [mul_assoc]; rw [← mul_assoc (1 + b * a) b, hcomm]; simp only [mul_assoc]
    _ = Ring.inverse (1 + b * a) * b := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

private lemma isUnit_inverse_of_isUnit {x : A} (hx : IsUnit x) : IsUnit (Ring.inverse x) :=
  isUnit_iff_exists_and_exists.mpr
    ⟨⟨x, Ring.inverse_mul_cancel x hx⟩, ⟨x, Ring.mul_inverse_cancel x hx⟩⟩

end JacobsonTransfer

/-! ### 3. Forward perturbation formulas and dual characterization of $a^{(2, l)}_{p, q}$ -/

section PQLForwardPerturbation
variable {A : Type*} [Ring A]

/-- Right-resolvent witness for $(a + \delta a)^{(2, l)}_{p, q}$ when
$1 + \delta a \, a^{(2, l)}_{p, q}$ is invertible. -/
theorem HasPQLOuterInverse.isPQLOuterInverse_add_of_isUnit_right {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hu : IsUnit (1 + δa * pqlOuterInverse a p q)) :
    IsPQLOuterInverse (a + δa) p q
      (pqlOuterInverse a p q * Ring.inverse (1 + δa * pqlOuterInverse a p q)) := by
  set b := pqlOuterInverse a p q
  have hb : IsPQLOuterInverse a p q b := ha.isPQLOuterInverse_pqlOuterInverse
  have hv : IsUnit (1 + b * δa) := isUnit_one_add_mul_iff.mp hu
  have hw_eq : b * Ring.inverse (1 + δa * b) = Ring.inverse (1 + b * δa) * b :=
    mul_inverse_one_add_mul hu
  refine isPQLOuterInverse_iff.mpr ⟨?_, ?_, ?_⟩
  · have hbab : b * (a + δa) * b = (1 + b * δa) * b := by
      rw [mul_add, add_mul, hb.mul_self, add_mul, one_mul]
    calc (b * Ring.inverse (1 + δa * b)) * (a + δa) * (b * Ring.inverse (1 + δa * b))
        = (Ring.inverse (1 + b * δa) * (b * (a + δa) * b)) * Ring.inverse (1 + δa * b) := by
            nth_rw 1 [hw_eq]; simp only [mul_assoc]
      _ = (Ring.inverse (1 + b * δa) * (1 + b * δa)) * b * Ring.inverse (1 + δa * b) := by
            rw [hbab]; simp only [mul_assoc]
      _ = b * Ring.inverse (1 + δa * b) := by rw [Ring.inverse_mul_cancel _ hv, one_mul]
  · rw [rightRange_mul_of_isUnit (isUnit_inverse_of_isUnit hu), hb.rightRange_eq ℤ]
  · rw [hw_eq, rightKer_mul_of_isUnit (isUnit_inverse_of_isUnit hv), hb.rightKer_eq ℤ]

/-- Existence of $(a + \delta a)^{(2, l)}_{p, q}$ when $1 + \delta a \, a^{(2, l)}_{p, q}$ is a
unit. -/
theorem HasPQLOuterInverse.hasPQLOuterInverse_add_of_isUnit_right {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hu : IsUnit (1 + δa * pqlOuterInverse a p q)) :
    HasPQLOuterInverse (a + δa) p q :=
  (ha.isPQLOuterInverse_add_of_isUnit_right hu).hasPQLOuterInverse

/-- Right-resolvent formula
$(a + \delta a)^{(2, l)}_{p, q} = a^{(2, l)}_{p, q} (1 + \delta a \, a^{(2, l)}_{p, q})^{-1}$. -/
theorem HasPQLOuterInverse.pqlOuterInverse_add_eq_of_isUnit_right {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hu : IsUnit (1 + δa * pqlOuterInverse a p q)) :
    pqlOuterInverse (a + δa) p q =
      pqlOuterInverse a p q * Ring.inverse (1 + δa * pqlOuterInverse a p q) :=
  (ha.isPQLOuterInverse_add_of_isUnit_right hu).eq_pqlOuterInverse.symm

/-- Left-resolvent witness for $(a + \delta a)^{(2, l)}_{p, q}$ when
$1 + a^{(2, l)}_{p, q} \, \delta a$ is invertible. -/
theorem HasPQLOuterInverse.isPQLOuterInverse_add_of_isUnit_left {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hv : IsUnit (1 + pqlOuterInverse a p q * δa)) :
    IsPQLOuterInverse (a + δa) p q
      (Ring.inverse (1 + pqlOuterInverse a p q * δa) * pqlOuterInverse a p q) := by
  have hu : IsUnit (1 + δa * pqlOuterInverse a p q) := isUnit_one_add_mul_iff.mpr hv
  exact mul_inverse_one_add_mul hu ▸ ha.isPQLOuterInverse_add_of_isUnit_right hu

/-- Existence of $(a + \delta a)^{(2, l)}_{p, q}$ when $1 + a^{(2, l)}_{p, q} \, \delta a$ is a
unit. -/
theorem HasPQLOuterInverse.hasPQLOuterInverse_add_of_isUnit_left {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hv : IsUnit (1 + pqlOuterInverse a p q * δa)) :
    HasPQLOuterInverse (a + δa) p q :=
  (ha.isPQLOuterInverse_add_of_isUnit_left hv).hasPQLOuterInverse

/-- Left-resolvent formula
$(a + \delta a)^{(2, l)}_{p, q} = (1 + a^{(2, l)}_{p, q} \, \delta a)^{-1} a^{(2, l)}_{p, q}$. -/
theorem HasPQLOuterInverse.pqlOuterInverse_add_eq_of_isUnit_left {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hv : IsUnit (1 + pqlOuterInverse a p q * δa)) :
    pqlOuterInverse (a + δa) p q =
      Ring.inverse (1 + pqlOuterInverse a p q * δa) * pqlOuterInverse a p q :=
  (ha.isPQLOuterInverse_add_of_isUnit_left hv).eq_pqlOuterInverse.symm

end PQLForwardPerturbation

section PQLDualCharacterization
variable {𝕜 A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Dual left-range and left-kernel characterization of `IsPQLOuterInverse` for idempotents
$p, q \in A$. -/
theorem isPQLOuterInverse_iff_leftRange_and_leftKer {a p q c : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    IsPQLOuterInverse a p q c ↔
      c * a * c = c ∧ leftRange 𝕜 c = leftRange 𝕜 (1 - q) ∧ leftKer 𝕜 c = leftRange 𝕜 (1 - p) := by
  rw [isPQLOuterInverse_iff_peirce_eqns hp hq]
  refine ⟨fun ⟨hc1, hc2, hc3, hc4⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hcac, hlr, hlk⟩ ↦ ?_⟩
  · calc c * a * c = (c * a * p) * c := by nth_rw 2 [hc1]; simp only [mul_assoc]
      _ = c := by rw [← hc2, ← hc1]
  · rw [leftRange_eq_iff]; exact ⟨⟨c, hc3⟩, ⟨(1 - q) * a, hc4.symm⟩⟩
  · rw [← IsIdempotentElem.leftKer_eq_leftRange_one_sub hp, leftKer_eq_iff]
    exact fun x ↦ ⟨fun hxc ↦ by rw [hc2, ← mul_assoc, ← mul_assoc, hxc, zero_mul, zero_mul],
      fun hxp ↦ by rw [hc1, ← mul_assoc, hxp, zero_mul]⟩
  · have hc1 : c = p * c := by
      have hzero : (1 - p) * c = 0 := mem_leftKer_iff.mp (hlk.symm ▸ self_mem_leftRange (1 - p))
      rw [sub_mul, one_mul, sub_eq_zero] at hzero; exact hzero
    have hc2 : p = c * a * p := by
      have hkc : (p - c * a * p) * c = 0 := by
        rw [sub_mul, ← hc1, mul_assoc (c * a) p c, ← hc1, hcac, sub_self]
      have hfix : (p - c * a * p) * (1 - p) = p - c * a * p :=
        (IsIdempotentElem.mem_leftRange_iff hp.one_sub).mp (hlk ▸ mem_leftKer_iff.mpr hkc)
      have hp1p : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.eq, sub_self]
      rw [sub_mul, mul_assoc (c * a) p (1 - p), hp1p, mul_zero, sub_zero] at hfix
      exact sub_eq_zero.mp hfix.symm
    have hc3 : c * (1 - q) = c :=
      (IsIdempotentElem.mem_leftRange_iff hq.one_sub).mp (hlr ▸ self_mem_leftRange c)
    have hc4 : 1 - q = (1 - q) * a * c := by
      rcases mem_leftRange_iff.mp (hlr.symm ▸ self_mem_leftRange (1 - q)) with ⟨v, hv⟩
      calc 1 - q = v * (c * a * c) := by rw [hcac, hv]
        _ = (1 - q) * a * c := by simp only [← mul_assoc, hv]
    exact ⟨hc1, hc2, hc3, hc4⟩

/-- Three-way `List.TFAE` dual characterization of `HasPQLOuterInverse` via right multiplication by
$a$ and left ranges/kernels for idempotents $p, q \in A$. -/
theorem hasPQLOuterInverse_dual_tfae {a p q : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    List.TFAE [HasPQLOuterInverse a p q,
      ∃ c : A,
        c * a * c = c ∧ leftRange 𝕜 c = leftRange 𝕜 (1 - q) ∧ leftKer 𝕜 c = leftRange 𝕜 (1 - p),
      leftKer 𝕜 a ⊓ leftRange 𝕜 (1 - q) = ⊥ ∧
        IsCompl ((leftRange 𝕜 (1 - q)).map (LinearMap.mulRight 𝕜 a)) (leftRange 𝕜 (1 - p))] := by
  tfae_have 1 → 2 := fun ⟨c, hc⟩ ↦ ⟨c, (isPQLOuterInverse_iff_leftRange_and_leftKer hp hq).mp hc⟩
  tfae_have 2 → 3 := by
    rintro ⟨c, hcac, hlr, hlk⟩
    refine ⟨(Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, ?_⟩
    · rcases Submodule.mem_inf.mp hx with ⟨hxa, hxq⟩; rw [mem_leftKer_iff] at hxa
      rcases mem_leftRange_iff.mp (hlr.symm ▸ hxq) with ⟨y, rfl⟩
      calc y * c = ((y * c) * a) * c := by nth_rw 1 [← hcac]; simp only [mul_assoc]
        _ = 0 := by rw [hxa, zero_mul]
    · have hidem : IsIdempotentElem (c * a) := by rw [IsIdempotentElem, ← mul_assoc, hcac]
      rw [← hlr, map_mulRight_leftRange, ← hlk, ← IsInnerInverse.leftKer_mul_right (𝕜 := 𝕜) hcac]
      exact IsIdempotentElem.isCompl_leftRange_leftKer hidem
  tfae_have 3 → 1 := by
    rintro ⟨hlker, hcompl⟩
    have h1 : (1 : A) ∈ (leftRange 𝕜 (1 - q)).map (LinearMap.mulRight 𝕜 a) ⊔ leftRange 𝕜 (1 - p) :=
      hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp h1 with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_map.mp hu with ⟨w, hw, rfl⟩
    rcases mem_leftRange_iff.mp hw with ⟨s, rfl⟩; rcases mem_leftRange_iff.mp hv with ⟨z, rfl⟩
    simp only [LinearMap.mulRight_apply] at huv
    set c : A := s * (1 - q)
    have hc3 : c * (1 - q) = c := by simp only [c, mul_assoc, hq.one_sub.eq]
    have hc2 : p = c * a * p := by
      have hmul := congrArg (· * p) huv
      have hp0 : z * (1 - p) * p = 0 := by
        rw [mul_assoc, sub_mul, one_mul, hp.eq, sub_self, mul_zero]
      rw [add_mul, hp0, add_zero, one_mul] at hmul; exact hmul.symm
    have hc1 : c = p * c := by
      have hmul := congrArg ((1 - p) * ·) huv
      rw [mul_add, mul_one, ← mul_assoc (1 - p) c a] at hmul
      have hsub : ((1 - p) * c) * a = (1 - (1 - p) * z) * (1 - p) := by
        rw [sub_mul 1 ((1 - p) * z) (1 - p), one_mul, mul_assoc (1 - p) z (1 - p)]
        exact eq_sub_of_add_eq hmul
      have hpc_mem : (1 - p) * c ∈ leftRange 𝕜 (1 - q) :=
        mem_leftRange_iff.mpr ⟨(1 - p) * s, mul_assoc (1 - p) s (1 - q)⟩
      have ha0 : ((1 - p) * c) * a = 0 := Submodule.disjoint_def.mp hcompl.disjoint _
        (Submodule.mem_map_of_mem hpc_mem) (hsub ▸ mul_mem_leftRange (1 - (1 - p) * z) (1 - p))
      have hzero : (1 - p) * c = 0 := (Submodule.mem_bot 𝕜).mp
        (hlker ▸ Submodule.mem_inf.mpr ⟨mem_leftKer_iff.mpr ha0, hpc_mem⟩)
      rw [sub_mul, one_mul, sub_eq_zero] at hzero; exact hzero
    have hc4 : 1 - q = (1 - q) * a * c := by
      have hmul := congrArg (((1 - q) * a) * ·) huv
      rw [mul_add, mul_one, ← mul_assoc ((1 - q) * a) c a] at hmul
      have hdiff : ((1 - q) - (1 - q) * a * c) * a = ((1 - q) * a * z) * (1 - p) := by
        rw [sub_mul, mul_assoc ((1 - q) * a) z (1 - p)]; exact sub_eq_of_eq_add' hmul.symm
      have hq_mem : (1 - q) - (1 - q) * a * c ∈ leftRange 𝕜 (1 - q) := mem_leftRange_iff.mpr
        ⟨1 - (1 - q) * a * s, by rw [sub_mul, one_mul]; simp only [c, mul_assoc]⟩
      have ha0 : ((1 - q) - (1 - q) * a * c) * a = 0 := Submodule.disjoint_def.mp hcompl.disjoint _
        (Submodule.mem_map_of_mem hq_mem) (hdiff ▸ mul_mem_leftRange ((1 - q) * a * z) (1 - p))
      exact sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp
        (hlker ▸ Submodule.mem_inf.mpr ⟨mem_leftKer_iff.mpr ha0, hq_mem⟩))
    exact hasPQLOuterInverse_iff.mpr ⟨c, (isPQLOuterInverse_iff_peirce_eqns hp hq).mpr
      ⟨hc1, hc2, hc3, hc4⟩⟩
  tfae_finish

/-- Dual direct-sum characterization: $a^{(2, l)}_{p, q}$ exists iff $K_l(a) \cap R_l(1 - q) = 0$
and $A = R_l(1 - q) a \dotplus R_l(1 - p)$. -/
theorem hasPQLOuterInverse_iff_leftKer_inf_eq_bot_and_isCompl {a p q : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    HasPQLOuterInverse a p q ↔
      leftKer 𝕜 a ⊓ leftRange 𝕜 (1 - q) = ⊥ ∧
        IsCompl ((leftRange 𝕜 (1 - q)).map (LinearMap.mulRight 𝕜 a)) (leftRange 𝕜 (1 - p)) :=
  (hasPQLOuterInverse_dual_tfae (𝕜 := 𝕜) hp hq).out 1 3

end PQLDualCharacterization

/-! ### 4. Necessary and sufficient resolvent conditions for $(a + \delta a)^{(2, l)}_{p, q}$ -/

section PQLPerturbationEquivalence
variable {A : Type*} [Ring A]

/-- Three-way `List.TFAE` equivalence between invertibility of $1 + \delta a \, a^{(2, l)}_{p, q}$,
invertibility of $1 + a^{(2, l)}_{p, q} \, \delta a$, and existence of
$(a + \delta a)^{(2, l)}_{p, q}$ for idempotents $p, q \in A$. -/
theorem hasPQLOuterInverse_add_tfae {a δa p q : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q) :
    List.TFAE [IsUnit (1 + δa * pqlOuterInverse a p q), IsUnit (1 + pqlOuterInverse a p q * δa),
      HasPQLOuterInverse (a + δa) p q] := by
  tfae_have 1 → 2 := isUnit_one_add_mul_iff.mp
  tfae_have 2 → 3 := ha.hasPQLOuterInverse_add_of_isUnit_left
  tfae_have 3 → 1 := by
    intro hbar; set b := pqlOuterInverse a p q
    have hb : IsPQLOuterInverse a p q b := ha.isPQLOuterInverse_pqlOuterInverse
    rw [isUnit_iff_exists_and_exists]; refine ⟨?_, ?_⟩
    · rcases (hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl (𝕜 := ℤ) hp hq).mp hbar with
        ⟨_, hcompl_r⟩
      rw [← hb.rightRange_eq ℤ, ← hb.rightKer_eq ℤ] at hcompl_r
      have h1 : (1 : A) ∈ (rightRange ℤ b).map (LinearMap.mulLeft ℤ (a + δa)) ⊔ rightKer ℤ b :=
        hcompl_r.codisjoint.eq_top.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp h1 with ⟨u, hu, t₂, ht₂, hut⟩
      rcases Submodule.mem_map.mp hu with ⟨y, hy, rfl⟩
      rcases mem_rightRange_iff.mp hy with ⟨t₁, rfl⟩
      simp only [LinearMap.mulLeft_apply] at hut; rw [mem_rightKer_iff] at ht₂
      have hleft : (1 + δa * b) * (a * b * t₁) = (a + δa) * (b * t₁) := by
        calc (1 + δa * b) * (a * b * t₁) = a * b * t₁ + δa * (b * a * b) * t₁ := by
              rw [add_mul, one_mul]; simp only [mul_assoc]
          _ = (a + δa) * (b * t₁) := by rw [hb.mul_self, add_mul]; simp only [mul_assoc]
      have hright : (1 + δa * b) * t₂ = t₂ := by
        rw [add_mul, one_mul, mul_assoc, ht₂, mul_zero, add_zero]
      exact ⟨a * b * t₁ + t₂, by rw [mul_add, hleft, hright, hut]⟩
    · apply exists_left_inv_one_add_mul_of_exists_left_inv
      rcases (hasPQLOuterInverse_iff_leftKer_inf_eq_bot_and_isCompl (𝕜 := ℤ) hp hq).mp hbar with
        ⟨_, hcompl_l⟩
      rcases (isPQLOuterInverse_iff_leftRange_and_leftKer (𝕜 := ℤ) hp hq).mp hb with
        ⟨_, hlr_b, hlk_b⟩
      rw [← hlr_b, ← hlk_b] at hcompl_l
      have h1 : (1 : A) ∈ (leftRange ℤ b).map (LinearMap.mulRight ℤ (a + δa)) ⊔ leftKer ℤ b :=
        hcompl_l.codisjoint.eq_top.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp h1 with ⟨u', hu', s₂, hs₂, hus⟩
      rcases Submodule.mem_map.mp hu' with ⟨y, hy, rfl⟩
      rcases mem_leftRange_iff.mp hy with ⟨u, rfl⟩
      simp only [LinearMap.mulRight_apply] at hus; rw [mem_leftKer_iff] at hs₂
      have hleft : (u * b * a) * (1 + b * δa) = (u * b) * (a + δa) := by
        calc (u * b * a) * (1 + b * δa) = u * b * a + u * (b * a * b) * δa := by
              rw [mul_add, mul_one]; simp only [mul_assoc]
          _ = (u * b) * (a + δa) := by rw [hb.mul_self, mul_add]
      have hright : s₂ * (1 + b * δa) = s₂ := by
        rw [mul_add, mul_one, ← mul_assoc, hs₂, zero_mul, add_zero]
      exact ⟨u * b * a + s₂, by rw [add_mul, hleft, hright, hus]⟩
  tfae_finish

/-- Right-resolvent invertibility characterization of $(a + \delta a)^{(2, l)}_{p, q}$. -/
theorem HasPQLOuterInverse.hasPQLOuterInverse_add_iff_isUnit_right {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    HasPQLOuterInverse (a + δa) p q ↔ IsUnit (1 + δa * pqlOuterInverse a p q) :=
  (hasPQLOuterInverse_add_tfae hp hq ha).out 3 1

/-- Left-resolvent invertibility characterization of $(a + \delta a)^{(2, l)}_{p, q}$. -/
theorem HasPQLOuterInverse.hasPQLOuterInverse_add_iff_isUnit_left {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    HasPQLOuterInverse (a + δa) p q ↔ IsUnit (1 + pqlOuterInverse a p q * δa) :=
  (hasPQLOuterInverse_add_tfae hp hq ha).out 3 2

/-- Two-sided resolvent formulas for $(a + \delta a)^{(2, l)}_{p, q}$ when both $a^{(2, l)}_{p, q}$
and $(a + \delta a)^{(2, l)}_{p, q}$ exist for idempotents $p, q \in A$. -/
theorem HasPQLOuterInverse.pqlOuterInverse_add_eq {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hbar : HasPQLOuterInverse (a + δa) p q) :
    pqlOuterInverse (a + δa) p q =
        pqlOuterInverse a p q * Ring.inverse (1 + δa * pqlOuterInverse a p q) ∧
      pqlOuterInverse (a + δa) p q =
        Ring.inverse (1 + pqlOuterInverse a p q * δa) * pqlOuterInverse a p q :=
  ⟨ha.pqlOuterInverse_add_eq_of_isUnit_right
      ((ha.hasPQLOuterInverse_add_iff_isUnit_right hp hq).mp hbar),
    ha.pqlOuterInverse_add_eq_of_isUnit_left
      ((ha.hasPQLOuterInverse_add_iff_isUnit_left hp hq).mp hbar)⟩

end PQLPerturbationEquivalence

/-! ### 5. Stable perturbation characterizations for $a^{(l)}_{p, q}$ -/

section PQLGenStablePerturbationRing
variable {A : Type*} [Ring A]

/-- Equivalence between `IsPQLGenInverse a p q b` and existence plus equality with
`pqlGenInverse a p q`. -/
theorem isPQLGenInverse_iff_hasPQLGenInverse_and_eq {a p q b : A} :
    IsPQLGenInverse a p q b ↔ HasPQLGenInverse a p q ∧ pqlGenInverse a p q = b :=
  ⟨fun hb ↦ ⟨hb.hasPQLGenInverse, hb.eq_pqlGenInverse.symm⟩,
    fun ⟨ha, heq⟩ ↦ heq ▸ ha.isPQLGenInverse_pqlGenInverse⟩

/-- When $a^{(2, l)}_{p, q}$ exists and $1 + a^{(2, l)}_{p, q} \delta a$ is invertible,
$f = (1 + a^{(2, l)}_{p, q} \delta a)^{-1}(1 - a^{(2, l)}_{p, q} a)$ is idempotent. -/
theorem HasPQLOuterInverse.isIdempotentElem_inverse_mul_one_sub_mul {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hu : IsUnit (1 + pqlOuterInverse a p q * δa)) :
    IsIdempotentElem
      (Ring.inverse (1 + pqlOuterInverse a p q * δa) * (1 - pqlOuterInverse a p q * a)) := by
  set b := pqlOuterInverse a p q
  have hb : IsPQLOuterInverse a p q b := ha.isPQLOuterInverse_pqlOuterInverse
  have hkill : (1 - b * a) * b = 0 := by rw [sub_mul, one_mul, hb.mul_self, sub_self]
  have habsorb : (1 - b * a) * (1 + b * δa) = 1 - b * a := by
    rw [mul_add, mul_one, ← mul_assoc (1 - b * a) b δa, hkill, zero_mul, add_zero]
  have hinv_absorb : (1 - b * a) * Ring.inverse (1 + b * δa) = 1 - b * a := by
    calc (1 - b * a) * Ring.inverse (1 + b * δa)
        = (1 - b * a) * ((1 + b * δa) * Ring.inverse (1 + b * δa)) := by
            nth_rw 1 [← habsorb]; simp only [mul_assoc]
      _ = 1 - b * a := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
  rw [IsIdempotentElem]
  calc (Ring.inverse (1 + b * δa) * (1 - b * a)) * (Ring.inverse (1 + b * δa) * (1 - b * a))
      = Ring.inverse (1 + b * δa) * ((1 - b * a) * Ring.inverse (1 + b * δa)) * (1 - b * a) := by
          simp only [mul_assoc]
    _ = Ring.inverse (1 + b * δa) * (1 - b * a) := by
          rw [hinv_absorb, mul_assoc, hb.isIdempotentElem_one_sub_mul_left.eq]

private lemma inverse_mul_one_sub_mul_apply (a : A) {δa b : A} (hu : IsUnit (1 + b * δa)) (x : A) :
    (Ring.inverse (1 + b * δa) * (1 - b * a)) * x =
      x - Ring.inverse (1 + b * δa) * (b * ((a + δa) * x)) := by
  have hdiff : (1 - b * a) * x = (1 + b * δa) * x - b * ((a + δa) * x) := by
    rw [sub_mul, one_mul, add_mul, one_mul, ← mul_assoc b (a + δa) x, mul_add b a δa,
      add_mul (b * a) (b * δa) x, add_sub_add_right_eq_sub]
  calc (Ring.inverse (1 + b * δa) * (1 - b * a)) * x
      = Ring.inverse (1 + b * δa) * ((1 + b * δa) * x) -
          Ring.inverse (1 + b * δa) * (b * ((a + δa) * x)) := by rw [mul_assoc, hdiff, mul_sub]
    _ = x - Ring.inverse (1 + b * δa) * (b * ((a + δa) * x)) := by
          rw [← mul_assoc (Ring.inverse (1 + b * δa)) (1 + b * δa) x,
            Ring.inverse_mul_cancel _ hu, one_mul]

end PQLGenStablePerturbationRing

section PQLGenStablePerturbationSubmodule
variable {𝕜 A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Kernel inclusion $K_r(a + \delta a) \le R_r((1 + a^{(2, l)}_{p, q} \delta a)^{-1}
(1 - a^{(2, l)}_{p, q} a))$. -/
theorem HasPQLOuterInverse.rightKer_add_le_rightRange_inverse_mul_one_sub {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hu : IsUnit (1 + pqlOuterInverse a p q * δa)) :
    rightKer 𝕜 (a + δa) ≤ rightRange 𝕜
      (Ring.inverse (1 + pqlOuterInverse a p q * δa) * (1 - pqlOuterInverse a p q * a)) := by
  intro x hx; rw [mem_rightKer_iff] at hx
  rw [IsIdempotentElem.mem_rightRange_iff (ha.isIdempotentElem_inverse_mul_one_sub_mul hu),
    inverse_mul_one_sub_mul_apply a hu, hx, mul_zero, mul_zero, sub_zero]

/-- For $f = (1 + a^{(2, l)}_{p, q} \delta a)^{-1}(1 - a^{(2, l)}_{p, q} a)$, one has
$K_r(a + \delta a) = R_r(f)$ if and only if $R_r(a + \delta a) \cap R_r(q) = \{0\}$. -/
theorem HasPQLOuterInverse.rightKer_add_eq_rightRange_iff_rightRange_inf_eq_bot {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hu : IsUnit (1 + pqlOuterInverse a p q * δa)) :
    rightKer 𝕜 (a + δa) = rightRange 𝕜
        (Ring.inverse (1 + pqlOuterInverse a p q * δa) * (1 - pqlOuterInverse a p q * a)) ↔
      rightRange 𝕜 (a + δa) ⊓ rightRange 𝕜 q = ⊥ := by
  set b := pqlOuterInverse a p q
  have hb : IsPQLOuterInverse a p q b := ha.isPQLOuterInverse_pqlOuterInverse
  set f := Ring.inverse (1 + b * δa) * (1 - b * a)
  have hf : IsIdempotentElem f := ha.isIdempotentElem_inverse_mul_one_sub_mul hu
  refine ⟨fun hkr ↦ (Submodule.eq_bot_iff _).mpr fun t ht ↦ ?_,
    fun hinf ↦ le_antisymm (ha.rightKer_add_le_rightRange_inverse_mul_one_sub hu) fun t ht ↦ ?_⟩
  · rcases Submodule.mem_inf.mp ht with ⟨htr, htq⟩; rcases mem_rightRange_iff.mp htr with ⟨x, rfl⟩
    have hbt : b * ((a + δa) * x) = 0 := mem_rightKer_iff.mp ((hb.rightKer_eq 𝕜).symm ▸ htq)
    have hfx : f * x = x := by rw [inverse_mul_one_sub_mul_apply a hu, hbt, mul_zero, sub_zero]
    exact mem_rightKer_iff.mp (hkr.symm ▸ (IsIdempotentElem.mem_rightRange_iff hf).mpr hfx)
  · have hft : f * t = t := (IsIdempotentElem.mem_rightRange_iff hf).mp ht
    have hzero_inv : Ring.inverse (1 + b * δa) * (b * ((a + δa) * t)) = 0 := by
      have h := inverse_mul_one_sub_mul_apply a hu t; rw [hft] at h; exact sub_eq_self.mp h.symm
    have hb_zero : b * ((a + δa) * t) = 0 := by
      calc b * ((a + δa) * t)
          = ((1 + b * δa) * Ring.inverse (1 + b * δa)) * (b * ((a + δa) * t)) := by
              rw [Ring.mul_inverse_cancel _ hu, one_mul]
        _ = 0 := by rw [mul_assoc, hzero_inv, mul_zero]
    have hmem_q : (a + δa) * t ∈ rightRange 𝕜 q := hb.rightKer_eq 𝕜 ▸ mem_rightKer_iff.mpr hb_zero
    exact mem_rightKer_iff.mpr ((Submodule.mem_bot 𝕜).mp
      (hinf ▸ Submodule.mem_inf.mpr ⟨mul_mem_rightRange (a + δa) t, hmem_q⟩))

/-- Four-way `List.TFAE` characterization of stable perturbations for $(p, q, l)$-generalized
inverses when $a^{(2, l)}_{p, q}$ exists and $1 + a^{(2, l)}_{p, q} \delta a$ is invertible. -/
theorem stablePerturbation_pqlGenInverse_tfae {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hu : IsUnit (1 + pqlOuterInverse a p q * δa)) :
    List.TFAE [
      IsPQLGenInverse (a + δa) p q
        (Ring.inverse (1 + pqlOuterInverse a p q * δa) * pqlOuterInverse a p q),
      rightRange 𝕜 (a + δa) ⊓ rightRange 𝕜 q = ⊥,
      (a + δa) * Ring.inverse (1 + pqlOuterInverse a p q * δa) *
        (1 - pqlOuterInverse a p q * a) = 0,
      (1 - a * pqlOuterInverse a p q) *
        Ring.inverse (1 + δa * pqlOuterInverse a p q) * (a + δa) = 0] := by
  set b := pqlOuterInverse a p q
  tfae_have 1 → 2 := fun hw ↦ (hw.isCompl_rightRange_rightRange 𝕜).disjoint.eq_bot
  tfae_have 2 → 1 := by
    intro hinf; have hw_out := ha.isPQLOuterInverse_add_of_isUnit_left hu
    rcases (hasPQLGenInverse_iff_hasPQLOuterInverse_and_inf_eq_bot (𝕜 := 𝕜)).mpr
      ⟨hw_out.hasPQLOuterInverse, hinf⟩ with ⟨g, hg⟩
    exact hw_out.unique hg.isPQLOuterInverse ▸ hg
  tfae_have 2 → 3 := by
    intro hinf
    have hkr := (ha.rightKer_add_eq_rightRange_iff_rightRange_inf_eq_bot (𝕜 := 𝕜) hu).mpr hinf
    have hf_mem : Ring.inverse (1 + b * δa) * (1 - b * a) ∈ rightKer 𝕜 (a + δa) :=
      hkr.symm ▸ self_mem_rightRange (Ring.inverse (1 + b * δa) * (1 - b * a))
    rw [mem_rightKer_iff, ← mul_assoc] at hf_mem; exact hf_mem
  tfae_have 3 → 2 := by
    intro hzero
    refine (ha.rightKer_add_eq_rightRange_iff_rightRange_inf_eq_bot (𝕜 := 𝕜) hu).mp
      (le_antisymm (ha.rightKer_add_le_rightRange_inverse_mul_one_sub hu) fun x hx ↦ ?_)
    rcases mem_rightRange_iff.mp hx with ⟨y, rfl⟩
    rw [mem_rightKer_iff, ← mul_assoc (a + δa) _ y, ← mul_assoc (a + δa), hzero, zero_mul]
  tfae_have 3 ↔ 4 := by
    have hu_right : IsUnit (1 + δa * b) := isUnit_one_add_mul_iff.mpr hu
    suffices h_id : (a + δa) * Ring.inverse (1 + b * δa) * (1 - b * a) =
        (1 - a * b) * Ring.inverse (1 + δa * b) * (a + δa) by rw [h_id]
    have h1ba : 1 - b * a = (1 + b * δa) - b * (a + δa) := by
      rw [mul_add, sub_add_eq_sub_sub, sub_right_comm, add_sub_cancel_right]
    have h1ab : 1 - a * b = (1 + δa * b) - (a + δa) * b := by
      rw [add_mul, sub_add_eq_sub_sub, sub_right_comm, add_sub_cancel_right]
    calc (a + δa) * Ring.inverse (1 + b * δa) * (1 - b * a)
        = (a + δa) * (Ring.inverse (1 + b * δa) * (1 + b * δa)) -
            (a + δa) * (Ring.inverse (1 + b * δa) * b) * (a + δa) := by
              rw [h1ba, mul_sub]; simp only [mul_assoc]
      _ = ((1 + δa * b) * Ring.inverse (1 + δa * b)) * (a + δa) -
            (a + δa) * b * Ring.inverse (1 + δa * b) * (a + δa) := by
              rw [Ring.inverse_mul_cancel _ hu, mul_one, ← mul_inverse_one_add_mul hu_right,
                Ring.mul_inverse_cancel _ hu_right, one_mul]
              simp only [mul_assoc]
      _ = (1 - a * b) * Ring.inverse (1 + δa * b) * (a + δa) := by rw [h1ab, sub_mul, sub_mul]
  tfae_finish

/-- Equivalence between existence/formula of $(a + \delta a)^{(l)}_{p, q}$ and
$R_r(a + \delta a) \cap R_r(q) = \{0\}$ when $1 + a^{(2, l)}_{p, q} \delta a$ is invertible. -/
theorem HasPQLOuterInverse.hasPQLGenInverse_add_and_eq_iff_rightRange_inf_eq_bot {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hu : IsUnit (1 + pqlOuterInverse a p q * δa)) :
    (HasPQLGenInverse (a + δa) p q ∧ pqlGenInverse (a + δa) p q =
        Ring.inverse (1 + pqlOuterInverse a p q * δa) * pqlOuterInverse a p q) ↔
      rightRange 𝕜 (a + δa) ⊓ rightRange 𝕜 q = ⊥ :=
  isPQLGenInverse_iff_hasPQLGenInverse_and_eq.symm.trans
    ((stablePerturbation_pqlGenInverse_tfae (𝕜 := 𝕜) ha hu).out 1 2)

/-- Three-way `List.TFAE` mapped-kernel and mapped-range characterization of stable perturbations.
-/
theorem stablePerturbation_mapped_ker_range_tfae {a δa p q : A}
    (ha : HasPQLOuterInverse a p q) (hu : IsUnit (1 + pqlOuterInverse a p q * δa)) :
    List.TFAE [rightRange 𝕜 (a + δa) ⊓ rightRange 𝕜 q = ⊥,
      (rightKer 𝕜 (pqlOuterInverse a p q * a)).map
        (LinearMap.mulLeft 𝕜 (Ring.inverse (1 + pqlOuterInverse a p q * δa))) =
          rightKer 𝕜 (a + δa),
      (rightRange 𝕜 (a + δa)).map
        (LinearMap.mulLeft 𝕜 (Ring.inverse (1 + δa * pqlOuterInverse a p q))) =
          rightRange 𝕜 (a * pqlOuterInverse a p q)] := by
  set b := pqlOuterInverse a p q
  have hb : IsPQLOuterInverse a p q b := ha.isPQLOuterInverse_pqlOuterInverse
  tfae_have 1 ↔ 2 := by
    rw [IsIdempotentElem.rightKer_eq_rightRange_one_sub hb.isIdempotentElem_mul_left,
      map_mulLeft_rightRange, eq_comm (a := rightRange 𝕜 _)]
    exact (ha.rightKer_add_eq_rightRange_iff_rightRange_inf_eq_bot (𝕜 := 𝕜) hu).symm
  tfae_have 1 ↔ 3 := by
    have h24 : rightRange 𝕜 (a + δa) ⊓ rightRange 𝕜 q = ⊥ ↔
        (1 - a * b) * Ring.inverse (1 + δa * b) * (a + δa) = 0 :=
      (stablePerturbation_pqlGenInverse_tfae (𝕜 := 𝕜) ha hu).out 2 4
    rw [h24, map_mulLeft_rightRange]
    have hu_right : IsUnit (1 + δa * b) := isUnit_one_add_mul_iff.mpr hu
    have hle_uncond : rightRange 𝕜 (a * b) ≤
        rightRange 𝕜 (Ring.inverse (1 + δa * b) * (a + δa)) := by
      refine rightRange_le_iff.mpr ⟨b, ?_⟩
      have h1 : (1 + δa * b) * (a * b) = (a + δa) * b := by
        calc (1 + δa * b) * (a * b) = a * b + δa * (b * a * b) := by
              rw [add_mul, one_mul]; simp only [mul_assoc]
          _ = (a + δa) * b := by rw [hb.mul_self, add_mul]
      calc (Ring.inverse (1 + δa * b) * (a + δa)) * b
          = (Ring.inverse (1 + δa * b) * (1 + δa * b)) * (a * b) := by
              rw [mul_assoc, ← h1, mul_assoc]
        _ = a * b := by rw [Ring.inverse_mul_cancel _ hu_right, one_mul]
    refine ⟨fun hzero ↦ le_antisymm ?_ hle_uncond, fun heq ↦ ?_⟩
    · rw [← IsIdempotentElem.mul_eq_self_iff_rightRange_le hb.isIdempotentElem_mul_right]
      rw [mul_assoc (1 - a * b), sub_mul, one_mul, sub_eq_zero] at hzero; exact hzero.symm
    · have hfix :=
        (IsIdempotentElem.mul_eq_self_iff_rightRange_le hb.isIdempotentElem_mul_right).mpr heq.le
      rw [mul_assoc (1 - a * b), sub_mul, one_mul, hfix, sub_self]
  tfae_finish

/-- Characterization of stable perturbations of $a^{(l)}_{p, q}$ with prescribed range
$R_r(a + \delta a) = K_r(q)$ for idempotents $p, q \in A$. -/
theorem HasPQLGenInverse.isUnit_and_rightRange_and_hasPQLGenInverse_add_iff {a δa p q : A}
    (ha : HasPQLGenInverse a p q) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    (IsUnit (1 + pqlGenInverse a p q * δa) ∧ rightRange 𝕜 (a + δa) = rightKer 𝕜 q ∧
        HasPQLGenInverse (a + δa) p q ∧ pqlGenInverse (a + δa) p q =
          pqlGenInverse a p q * Ring.inverse (1 + δa * pqlGenInverse a p q)) ↔
      (rightRange 𝕜 (a + δa) ⊓ rightRange 𝕜 q = ⊥ ∧
        rightKer 𝕜 (a + δa) ⊓ rightRange 𝕜 p = ⊥ ∧
        (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 (a + δa)) = rightKer 𝕜 q) := by
  have ha_out : HasPQLOuterInverse a p q := ha.hasPQLOuterInverse
  have hg_eq : pqlGenInverse a p q = pqlOuterInverse a p q := ha.pqlGenInverse_eq_pqlOuterInverse
  have map_eq_rightRange (hbar : HasPQLGenInverse (a + δa) p q) :
      (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 (a + δa)) = rightRange 𝕜 (a + δa) := by
    rcases (hasPQLGenInverse_iff_isCompl (𝕜 := 𝕜) hp hq).mp hbar with ⟨hc_r, _⟩
    rcases (hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl (𝕜 := 𝕜) hp hq).mp
      hbar.hasPQLOuterInverse with ⟨_, hcompl⟩
    have hle : (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 (a + δa)) ≤ rightRange 𝕜 (a + δa) := by
      rw [map_mulLeft_rightRange]; exact rightRange_mul_le (a + δa) p
    refine le_antisymm hle fun x hx ↦ ?_
    have htop : x ∈ (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 (a + δa)) ⊔ rightRange 𝕜 q :=
      hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases mem_rightRange_iff.mp hx with ⟨u, hu⟩
    rcases mem_rightRange_iff.mp (hle hx₁) with ⟨v, hv⟩
    have hx₂_r : x₂ ∈ rightRange 𝕜 (a + δa) :=
      mem_rightRange_iff.mpr ⟨u - v, by rw [mul_sub, hu, hv, add_sub_cancel_left]⟩
    have hx₂0 : x₂ = 0 := Submodule.disjoint_def.mp hc_r.disjoint _ hx₂_r hx₂
    simpa only [hx₂0, add_zero] using hx₁
  refine ⟨fun ⟨_, hr_eq, hbar, _⟩ ↦ ?_, fun ⟨hinf_r, hinf_k, hmap⟩ ↦ ?_⟩
  · rcases (hasPQLGenInverse_iff_isCompl (𝕜 := 𝕜) hp hq).mp hbar with ⟨hc_r, hc_k⟩
    exact ⟨hc_r.disjoint.eq_bot, hc_k.disjoint.eq_bot, (map_eq_rightRange hbar).trans hr_eq⟩
  · have hcompl : IsCompl ((rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 (a + δa))) (rightRange 𝕜 q) :=
      hmap.symm ▸ IsIdempotentElem.isCompl_rightKer_rightRange hq
    have hbar_out : HasPQLOuterInverse (a + δa) p q :=
      (hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl (𝕜 := 𝕜) hp hq).mpr ⟨hinf_k, hcompl⟩
    have hbar : HasPQLGenInverse (a + δa) p q :=
      (hasPQLGenInverse_iff_hasPQLOuterInverse_and_inf_eq_bot (𝕜 := 𝕜)).mpr ⟨hbar_out, hinf_r⟩
    have hu_out : IsUnit (1 + pqlOuterInverse a p q * δa) :=
      (ha_out.hasPQLOuterInverse_add_iff_isUnit_left hp hq).mp hbar_out
    have hform_out : pqlOuterInverse (a + δa) p q =
        pqlOuterInverse a p q * Ring.inverse (1 + δa * pqlOuterInverse a p q) :=
      (ha_out.pqlOuterInverse_add_eq hp hq hbar_out).1
    refine ⟨hg_eq.symm ▸ hu_out, (map_eq_rightRange hbar).symm.trans hmap, hbar, ?_⟩
    rw [hbar.pqlGenInverse_eq_pqlOuterInverse, hg_eq, hform_out]

/-- Companion formulation of
`HasPQLGenInverse.isUnit_and_rightRange_and_hasPQLGenInverse_add_iff` using `IsPQLGenInverse`. -/
theorem HasPQLGenInverse.isUnit_and_rightRange_and_isPQLGenInverse_add_iff {a δa p q : A}
    (ha : HasPQLGenInverse a p q) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    (IsUnit (1 + pqlGenInverse a p q * δa) ∧ rightRange 𝕜 (a + δa) = rightKer 𝕜 q ∧
        IsPQLGenInverse (a + δa) p q
          (pqlGenInverse a p q * Ring.inverse (1 + δa * pqlGenInverse a p q))) ↔
      (rightRange 𝕜 (a + δa) ⊓ rightRange 𝕜 q = ⊥ ∧
        rightKer 𝕜 (a + δa) ⊓ rightRange 𝕜 p = ⊥ ∧
        (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 (a + δa)) = rightKer 𝕜 q) := by
  rw [isPQLGenInverse_iff_hasPQLGenInverse_and_eq]
  exact ha.isUnit_and_rightRange_and_hasPQLGenInverse_add_iff hp hq

end PQLGenStablePerturbationSubmodule

/-! ### 6. Kato directed-gap criteria for stable perturbations on normed algebras -/

section PQLGapPerturbation
variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

private lemma eq_zero_of_directedGap_mul_norm_lt_one {M N : Submodule 𝕜 A} {e x : A}
    (hNe : ∀ y ∈ N, e * y = 0) (hgap : Submodule.directedGap M N * ‖e‖ < 1)
    (hxM : x ∈ M) (hex : e * x = x) : x = 0 := by
  by_contra hx0
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hne : 0 < ‖e‖ := by
    by_contra hle; push Not at hle
    have he0 : ‖e‖ = 0 := le_antisymm hle (norm_nonneg e)
    exact (not_le_of_gt hnx) ((hex ▸ norm_mul_le e x).trans_eq (by rw [he0, zero_mul]))
  have hdist_mul : ‖e‖ * Metric.infDist x (N : Set A) < ‖x‖ := by
    calc ‖e‖ * Metric.infDist x (N : Set A)
        ≤ ‖e‖ * (Submodule.directedGap M N * ‖x‖) :=
          mul_le_mul_of_nonneg_left (Submodule.infDist_le_directedGap_mul_norm hxM) hne.le
      _ = (Submodule.directedGap M N * ‖e‖) * ‖x‖ := by ring
      _ < 1 * ‖x‖ := mul_lt_mul_of_pos_right hgap hnx
      _ = ‖x‖ := one_mul ‖x‖
  have hdist_lt : Metric.infDist x (N : Set A) < ‖x‖ / ‖e‖ := (lt_div_iff₀' hne).mpr hdist_mul
  rcases Submodule.exists_mem_norm_sub_lt_of_mem N x (sub_pos.mpr hdist_lt) with ⟨y, hyN, hxy⟩
  rw [add_sub_cancel] at hxy
  have hdiff_eq : e * (x - y) = x := by rw [mul_sub, hex, hNe y hyN, sub_zero]
  have hlt_self : ‖x‖ < ‖x‖ := by
    calc ‖x‖ = ‖e * (x - y)‖ := by rw [hdiff_eq]
      _ ≤ ‖e‖ * ‖x - y‖ := norm_mul_le e (x - y)
      _ < ‖e‖ * (‖x‖ / ‖e‖) := mul_lt_mul_of_pos_left hxy hne
      _ = ‖x‖ := mul_div_cancel₀ ‖x‖ hne.ne'
  exact lt_irrefl ‖x‖ hlt_self

/-- Multiplicative directed-gap criterion for $R_r(a + \delta a) \cap R_r(q) = \{0\}$. -/
theorem HasPQLGenInverse.rightRange_add_inf_eq_bot_of_directedGap_mul_lt_one {a δa p q : A}
    (ha : HasPQLGenInverse a p q)
    (hgap : Submodule.directedGap (rightRange 𝕜 (a + δa)) (rightRange 𝕜 a) *
      ‖1 - a * pqlGenInverse a p q‖ < 1) : rightRange 𝕜 (a + δa) ⊓ rightRange 𝕜 q = ⊥ := by
  have hg := ha.isPQLGenInverse_pqlGenInverse
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  rcases Submodule.mem_inf.mp hx with ⟨hxr, hxq⟩
  rw [← hg.isPQLOuterInverse.rightRange_one_sub_mul_right 𝕜,
    IsIdempotentElem.mem_rightRange_iff
      hg.isPQLOuterInverse.isIdempotentElem_one_sub_mul_right] at hxq
  refine eq_zero_of_directedGap_mul_norm_lt_one ?_ hgap hxr hxq
  intro y hy; rcases mem_rightRange_iff.mp hy with ⟨z, rfl⟩
  rw [sub_mul, one_mul, ← mul_assoc (a * pqlGenInverse a p q) a z, hg.inner_eq, sub_self]

/-- Directed-gap criterion: $\delta(R_r(a + \delta a), R_r(a)) < \|1 - a \, a^{(l)}_{p, q}\|^{-1}$
implies $R_r(a + \delta a) \cap R_r(q) = \{0\}$. -/
theorem HasPQLGenInverse.rightRange_add_inf_eq_bot_of_directedGap_lt {a δa p q : A}
    (ha : HasPQLGenInverse a p q)
    (hgap : Submodule.directedGap (rightRange 𝕜 (a + δa)) (rightRange 𝕜 a) <
      ‖1 - a * pqlGenInverse a p q‖⁻¹) : rightRange 𝕜 (a + δa) ⊓ rightRange 𝕜 q = ⊥ := by
  have hnorm_pos : 0 < ‖1 - a * pqlGenInverse a p q‖ :=
    inv_pos.mp ((Submodule.directedGap_nonneg _ _).trans_lt hgap)
  exact ha.rightRange_add_inf_eq_bot_of_directedGap_mul_lt_one
    ((mul_lt_mul_of_pos_right hgap hnorm_pos).trans_eq (inv_mul_cancel₀ hnorm_pos.ne'))

/-- Multiplicative directed-gap criterion for $K_r(a + \delta a) \cap R_r(p) = \{0\}$. -/
theorem HasPQLGenInverse.rightKer_add_inf_eq_bot_of_directedGap_mul_lt_one {a δa p q : A}
    (ha : HasPQLGenInverse a p q)
    (hgap : Submodule.directedGap (rightKer 𝕜 (a + δa)) (rightKer 𝕜 a) *
      ‖pqlGenInverse a p q * a‖ < 1) : rightKer 𝕜 (a + δa) ⊓ rightRange 𝕜 p = ⊥ := by
  have hg := ha.isPQLGenInverse_pqlGenInverse
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  rcases Submodule.mem_inf.mp hx with ⟨hxk, hxp⟩
  rw [← hg.isPQLOuterInverse.rightRange_mul_left 𝕜,
    IsIdempotentElem.mem_rightRange_iff hg.isPQLOuterInverse.isIdempotentElem_mul_left] at hxp
  refine eq_zero_of_directedGap_mul_norm_lt_one ?_ hgap hxk hxp
  intro y hy; rw [mem_rightKer_iff] at hy; rw [mul_assoc, hy, mul_zero]

/-- Directed-gap criterion: $\delta(K_r(a + \delta a), K_r(a)) < \|a^{(l)}_{p, q} \, a\|^{-1}$
implies $K_r(a + \delta a) \cap R_r(p) = \{0\}$. -/
theorem HasPQLGenInverse.rightKer_add_inf_eq_bot_of_directedGap_lt {a δa p q : A}
    (ha : HasPQLGenInverse a p q)
    (hgap : Submodule.directedGap (rightKer 𝕜 (a + δa)) (rightKer 𝕜 a) <
      ‖pqlGenInverse a p q * a‖⁻¹) : rightKer 𝕜 (a + δa) ⊓ rightRange 𝕜 p = ⊥ := by
  have hnorm_pos : 0 < ‖pqlGenInverse a p q * a‖ :=
    inv_pos.mp ((Submodule.directedGap_nonneg _ _).trans_lt hgap)
  exact ha.rightKer_add_inf_eq_bot_of_directedGap_mul_lt_one
    ((mul_lt_mul_of_pos_right hgap hnorm_pos).trans_eq (inv_mul_cancel₀ hnorm_pos.ne'))

/-- First sufficient condition for $(a + \delta a)^{(l)}_{p, q}$ via kernel/range directed gaps and
$(a + \delta a) R_r(p) = K_r(q)$. -/
theorem HasPQLGenInverse.hasPQLGenInverse_add_of_directedGap_and_map {a δa p q : A}
    (ha : HasPQLGenInverse a p q) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hker : Submodule.directedGap (rightKer 𝕜 (a + δa)) (rightKer 𝕜 a) <
      ‖pqlGenInverse a p q * a‖⁻¹)
    (hrange : Submodule.directedGap (rightRange 𝕜 (a + δa)) (rightRange 𝕜 a) <
      ‖1 - a * pqlGenInverse a p q‖⁻¹)
    (hmap : (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 (a + δa)) = rightKer 𝕜 q) :
    HasPQLGenInverse (a + δa) p q ∧ pqlGenInverse (a + δa) p q =
      pqlGenInverse a p q * Ring.inverse (1 + δa * pqlGenInverse a p q) :=
  ((ha.isUnit_and_rightRange_and_hasPQLGenInverse_add_iff (𝕜 := 𝕜) hp hq).mpr
    ⟨ha.rightRange_add_inf_eq_bot_of_directedGap_lt hrange,
      ha.rightKer_add_inf_eq_bot_of_directedGap_lt hker, hmap⟩).2.2

/-- Second sufficient condition for $(a + \delta a)^{(l)}_{p, q}$ via invertibility of
$1 + a^{(l)}_{p, q} \delta a$ and the range directed-gap bound. -/
theorem HasPQLGenInverse.hasPQLGenInverse_add_of_isUnit_and_directedGap {a δa p q : A}
    (ha : HasPQLGenInverse a p q) (hu : IsUnit (1 + pqlGenInverse a p q * δa))
    (hrange : Submodule.directedGap (rightRange 𝕜 (a + δa)) (rightRange 𝕜 a) <
      ‖1 - a * pqlGenInverse a p q‖⁻¹) :
    HasPQLGenInverse (a + δa) p q ∧ pqlGenInverse (a + δa) p q =
      pqlGenInverse a p q * Ring.inverse (1 + δa * pqlGenInverse a p q) := by
  have hg_eq : pqlGenInverse a p q = pqlOuterInverse a p q := ha.pqlGenInverse_eq_pqlOuterInverse
  have hu_out : IsUnit (1 + pqlOuterInverse a p q * δa) := hg_eq ▸ hu
  have hu_right : IsUnit (1 + δa * pqlGenInverse a p q) := isUnit_one_add_mul_iff.mpr hu
  rcases (ha.hasPQLOuterInverse.hasPQLGenInverse_add_and_eq_iff_rightRange_inf_eq_bot
    (𝕜 := 𝕜) hu_out).mpr (ha.rightRange_add_inf_eq_bot_of_directedGap_lt hrange) with
    ⟨hbar, hbar_eq⟩
  exact ⟨hbar, by rw [hbar_eq, ← hg_eq, ← mul_inverse_one_add_mul hu_right]⟩

/-- Combined disjunctive sufficient condition for existence and closed-form expression of
$(a + \delta a)^{(l)}_{p, q}$ on a normed algebra over `𝕜`. -/
theorem HasPQLGenInverse.hasPQLGenInverse_add_of_or {a δa p q : A}
    (ha : HasPQLGenInverse a p q) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h : ((Submodule.directedGap (rightKer 𝕜 (a + δa)) (rightKer 𝕜 a) <
            ‖pqlGenInverse a p q * a‖⁻¹ ∧
          Submodule.directedGap (rightRange 𝕜 (a + δa)) (rightRange 𝕜 a) <
            ‖1 - a * pqlGenInverse a p q‖⁻¹ ∧
          (rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 (a + δa)) = rightKer 𝕜 q) ∨
        (IsUnit (1 + pqlGenInverse a p q * δa) ∧
          Submodule.directedGap (rightRange 𝕜 (a + δa)) (rightRange 𝕜 a) <
            ‖1 - a * pqlGenInverse a p q‖⁻¹))) :
    HasPQLGenInverse (a + δa) p q ∧ pqlGenInverse (a + δa) p q =
      pqlGenInverse a p q * Ring.inverse (1 + δa * pqlGenInverse a p q) :=
  h.elim
    (fun ⟨hk, hr, hm⟩ ↦ ha.hasPQLGenInverse_add_of_directedGap_and_map hp hq hk hr hm)
    (fun ⟨hu, hr⟩ ↦ ha.hasPQLGenInverse_add_of_isUnit_and_directedGap hu hr)

end PQLGapPerturbation

/-! ### 7. Perturbation characterizations for the $(p, q)$-outer generalized inverse -/

section PQOuterPerturbation

variable {A : Type*} [Ring A]

/-- Equivalence between `IsPQOuterInverse a p q b` and existence plus equality with
`pqOuterInverse a p q`. -/
theorem isPQOuterInverse_iff_hasPQOuterInverse_and_eq {a p q b : A} :
    IsPQOuterInverse a p q b ↔ HasPQOuterInverse a p q ∧ pqOuterInverse a p q = b :=
  ⟨fun hb ↦ ⟨hb.hasPQOuterInverse, hb.eq_pqOuterInverse.symm⟩,
    fun ⟨ha, heq⟩ ↦ heq ▸ ha.isPQOuterInverse_pqOuterInverse⟩

/-- Three-way `List.TFAE` characterization of perturbations preserving $a^{(2)}_{p, q}$ when
$1 + a^{(2)}_{p, q} \delta a$ is invertible. -/
theorem hasPQOuterInverse_add_tfae {a δa p q : A}
    (ha : HasPQOuterInverse a p q) (hu : IsUnit (1 + pqOuterInverse a p q * δa)) :
    List.TFAE [
      HasPQOuterInverse (a + δa) p q ∧ pqOuterInverse (a + δa) p q =
        pqOuterInverse a p q * Ring.inverse (1 + δa * pqOuterInverse a p q),
      (a + δa) * p = (1 - q) * (a + δa),
      (a + δa) * pqOuterInverse a p q = (1 - q) * (a + δa) * pqOuterInverse a p q ∧
        pqOuterInverse a p q * (a + δa) = pqOuterInverse a p q * (a + δa) * p] := by
  set b := pqOuterInverse a p q
  have hb : IsPQOuterInverse a p q b := ha.isPQOuterInverse_pqOuterInverse
  tfae_have 1 → 2 := fun ⟨hbar, _⟩ ↦ hbar.isPQOuterInverse_pqOuterInverse.commute_intertwine.symm
  tfae_have 2 → 3 := by
    intro h2; refine ⟨?_, ?_⟩
    · calc (a + δa) * b = (a + δa) * (p * b) := by rw [hb.mul_idempotent_left]
        _ = (1 - q) * (a + δa) * b := by rw [← mul_assoc, h2]
    · calc b * (a + δa) = (b * (1 - q)) * (a + δa) := by rw [hb.mul_idempotent_right]
        _ = b * (a + δa) * p := by rw [mul_assoc, ← h2, ← mul_assoc]
  tfae_have 3 → 2 := by
    rintro ⟨h3a, h3b⟩
    have hleft : (a + δa) * p = (1 - q) * (a + δa) * p := by
      calc (a + δa) * p = ((a + δa) * b) * a := by rw [mul_assoc, hb.mul_left]
        _ = (1 - q) * (a + δa) * p := by rw [h3a, mul_assoc _ b a, hb.mul_left]
    have hright : (1 - q) * (a + δa) = (1 - q) * (a + δa) * p := by
      calc (1 - q) * (a + δa) = a * (b * (a + δa)) := by rw [← mul_assoc, hb.mul_right_eq_one_sub]
        _ = a * (b * (a + δa) * p) := by nth_rw 1 [h3b]
        _ = (1 - q) * (a + δa) * p := by simp only [← mul_assoc]; rw [hb.mul_right_eq_one_sub]
    exact hleft.trans hright.symm
  tfae_have 2 → 1 := by
    intro h2
    have hu_right : IsUnit (1 + δa * b) := isUnit_one_add_mul_iff.mpr hu
    have hδ : δa * p = (1 - q) * δa := by
      have hap : a * p = (1 - q) * a := hb.commute_intertwine.symm
      rw [add_mul, mul_add, hap] at h2; exact add_left_cancel h2
    set w := b * Ring.inverse (1 + δa * b)
    have hw_eq : w = Ring.inverse (1 + b * δa) * b := mul_inverse_one_add_mul hu_right
    have hwa : w * (a + δa) = p := by
      have h1 : (1 + b * δa) * p = b * (a + δa) := by
        calc (1 + b * δa) * p = p + b * (δa * p) := by rw [add_mul, one_mul, mul_assoc]
          _ = b * a + (b * (1 - q)) * δa := by rw [hδ, hb.mul_left, ← mul_assoc]
          _ = b * (a + δa) := by rw [hb.mul_idempotent_right, mul_add]
      calc w * (a + δa) = (Ring.inverse (1 + b * δa) * (1 + b * δa)) * p := by
              rw [hw_eq, mul_assoc, ← h1, mul_assoc]
        _ = p := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
    have haw : 1 - (a + δa) * w = q := by
      have h1 : (1 - q) * (1 + δa * b) = (a + δa) * b := by
        calc (1 - q) * (1 + δa * b) = (1 - q) + ((1 - q) * δa) * b := by
              rw [mul_add, mul_one, mul_assoc]
          _ = a * b + δa * (p * b) := by rw [← hδ, hb.mul_right_eq_one_sub, mul_assoc]
          _ = (a + δa) * b := by rw [hb.mul_idempotent_left, add_mul]
      have haw' : (a + δa) * w = 1 - q := by
        calc (a + δa) * w = (1 - q) * ((1 + δa * b) * Ring.inverse (1 + δa * b)) := by
                simp only [w, ← mul_assoc]; rw [← h1, mul_assoc]
          _ = 1 - q := by rw [Ring.mul_inverse_cancel _ hu_right, mul_one]
      rw [haw', sub_sub_cancel]
    have hpw : p * w = w := by simp only [w, ← mul_assoc, hb.mul_idempotent_left]
    exact isPQOuterInverse_iff_hasPQOuterInverse_and_eq.mp
      (isPQOuterInverse_iff.mpr ⟨by rw [hwa, hpw], hwa, haw⟩)
  tfae_finish

/-- Intertwining perturbation sufficient condition $(1 - q) \delta a = \delta a \, p$ for
$(a + \delta a)^{(2)}_{p, q}$. -/
theorem HasPQOuterInverse.hasPQOuterInverse_add_of_commute_perturbation {a δa p q : A}
    (ha : HasPQOuterInverse a p q) (hu : IsUnit (1 + pqOuterInverse a p q * δa))
    (hδ : (1 - q) * δa = δa * p) :
    HasPQOuterInverse (a + δa) p q ∧ pqOuterInverse (a + δa) p q =
        pqOuterInverse a p q * Ring.inverse (1 + δa * pqOuterInverse a p q) ∧
      pqOuterInverse (a + δa) p q =
        Ring.inverse (1 + pqOuterInverse a p q * δa) * pqOuterInverse a p q := by
  have hb := ha.isPQOuterInverse_pqOuterInverse
  have h2 : (a + δa) * p = (1 - q) * (a + δa) := by
    rw [add_mul, mul_add, ← hb.commute_intertwine, hδ]
  rcases ((hasPQOuterInverse_add_tfae ha hu).out 2 1).mp h2 with ⟨hbar, hform_r⟩
  exact ⟨hbar, hform_r, hform_r.trans (mul_inverse_one_add_mul (isUnit_one_add_mul_iff.mpr hu))⟩

/-- Peirce-corner perturbation corollary for $(a + \delta a)^{(2)}_{p, q}$ under
$\delta a = (1 - q) \delta a$ and $\delta a = \delta a \, p$. -/
theorem HasPQOuterInverse.hasPQOuterInverse_add_of_perturbation_peirce {a δa p q : A}
    (ha : HasPQOuterInverse a p q) (hu : IsUnit (1 + pqOuterInverse a p q * δa))
    (h1 : δa = (1 - q) * δa) (h2 : δa = δa * p) :
    HasPQOuterInverse (a + δa) p q ∧ pqOuterInverse (a + δa) p q =
        pqOuterInverse a p q * Ring.inverse (1 + δa * pqOuterInverse a p q) ∧
      pqOuterInverse (a + δa) p q =
        Ring.inverse (1 + pqOuterInverse a p q * δa) * pqOuterInverse a p q :=
  ha.hasPQOuterInverse_add_of_commute_perturbation hu (h1.symm.trans h2)

end PQOuterPerturbation

end Ring

end Papers.arxiv_1301_4314
