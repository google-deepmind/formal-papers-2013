module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Gao, Qiong Kong, "One generator
   $(1+u)$-quasi twisted codes over $F_2+uF_2$", arXiv:1307.0180 (v1),
   https://arxiv.org/abs/1307.0180. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1307_0180.Defs

/-!
# Quotient Isomorphism, Minimum Lee Distance, and Section 3 QT Carriers

This module continues the foundational definitions for Jian Gao and Qiong Kong,
*"One generator $(1+u)$-quasi twisted codes over $F_2+uF_2$"* (`arXiv:1307.0180v1`):

* The canonical ring isomorphism $\mathbb{F}_2[x] / ((x^n - 1)^2) \simeq+* S_n$ (`f2QuotEquivS n`)
  induced by $\bar{x}^n - 1 = u$ in $S_n$, characterizing divisibility and annihilators in $S_n$.
* Minimum Lee distance (`minLeeDist`) and its Gray map linear isometry bridge to minimum Hamming
  distance (`hammingMinDist_grayImage_eq_minLeeDist`, `le_minLeeDist_iff_leeWeight`).
* The Section 3 one-to-one correspondence $\rho : R^{n l} \simeq_R S_n^l$ (`rhoEquiv n l`),
  coordinate projections $\psi_i : S_n^l \to_{S_n} S_n$ (`psiProj n l i`), one-generator
  $(1+u)$-QT submodules $S_n \underline{f}$ (`oneGenQTSubmodule`), and the block-sum decomposition
  of Lee weight across the $l$ projections (`leeWeight_eq_sum_qtBlockExtract`).
-/

namespace Papers.arxiv_1307_0180

open Polynomial DualNumber TauCeti

public section

/-! ### Divisibility in $S_n$ via $\mathbb{F}_2[x] / ((x^n - 1)^2) \simeq+* S_n$ -/

/-- Canonical ring homomorphism $\mathbb{F}_2[x] \to+* S_n$. -/
noncomputable def f2ToS (n : ℕ) : F2[X] →+* S n :=
  (mkS n).comp liftF2Poly

theorem f2ToS_apply (n : ℕ) (f : F2[X]) : f2ToS n f = mkS n (liftF2Poly f) := by rfl

@[simp]
theorem f2ToS_X (n : ℕ) : f2ToS n X = xS n := by
  rw [f2ToS_apply, liftF2Poly_X, xS_def]

theorem f2ToS_X_pow_sub_one (n : ℕ) : f2ToS n (X ^ n - 1) = uS n :=
  mkS_liftF2Poly_X_pow_sub_one n

theorem f2ToS_X_pow_sub_one_sq (n : ℕ) : f2ToS n ((X ^ n - 1) ^ 2) = 0 := by
  rw [map_pow, f2ToS_X_pow_sub_one, uS_sq]

/-- Every element of $S_n$ is in the image of `f2ToS n : F2[X] →+* S n`, because
$u = \bar{x}^n - 1$ in $S_n$. -/
theorem f2ToS_surjective (n : ℕ) : Function.Surjective (f2ToS n) := by
  intro s
  induction s using S_induction_on with
  | h p =>
    refine ⟨fstPolyHom p + (X ^ n - 1) * sndPoly p, ?_⟩
    rw [map_add, map_mul, f2ToS_X_pow_sub_one, f2ToS_apply, f2ToS_apply]
    conv_rhs => rw [poly_decomp_R p]
    rw [map_add, map_mul, uS_def]

/-- Normal form for `f2ToS n f` using two Euclidean divisions by $X^n - 1$ in $\mathbb{F}_2[x]$. -/
theorem f2ToS_eq_normalForm (n : ℕ) (f : F2[X]) :
    let m : F2[X] := X ^ n - 1
    let r₀ : F2[X] := f %ₘ m
    let q₀ : F2[X] := f /ₘ m
    let r₁ : F2[X] := q₀ %ₘ m
    f2ToS n f = mkS n (liftF2Poly r₀ + C uElem * liftF2Poly r₁) := by
  intro m r₀ q₀ r₁
  have h1 : r₀ + m * q₀ = f := Polynomial.modByMonic_add_div f m
  have h2 : r₁ + m * (q₀ /ₘ m) = q₀ := Polynomial.modByMonic_add_div q₀ m
  have hf : f = r₀ + m * r₁ + m ^ 2 * (q₀ /ₘ m) := by
    calc
      f = r₀ + m * q₀ := h1.symm
      _ = r₀ + m * (r₁ + m * (q₀ /ₘ m)) := by rw [h2]
      _ = r₀ + m * r₁ + m ^ 2 * (q₀ /ₘ m) := by ring
  rw [hf, map_add, map_add, map_mul, map_mul, f2ToS_X_pow_sub_one, f2ToS_X_pow_sub_one_sq,
    zero_mul, add_zero, f2ToS_apply, f2ToS_apply, map_add, map_mul, uS_def]

/-- For $f \in \mathbb{F}_2[x]$, $u \cdot f(\bar{x}) = 0$ in $S_n$ if and only if
$(x^n - 1) \mid f(x)$ in $\mathbb{F}_2[x]$. -/
theorem uS_mul_f2ToS_eq_zero_iff (n : ℕ) [NeZero n] (f : F2[X]) :
    uS n * f2ToS n f = 0 ↔ (X ^ n - 1 : F2[X]) ∣ f := by
  have hm : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  have hnf := f2ToS_eq_normalForm n f
  dsimp only at hnf
  rw [hnf, map_add, map_mul, mul_add, ← mul_assoc, ← uS_def, uS_mul_self, zero_mul, add_zero]
  rw [uS_def, ← map_mul]
  have hdeg : (C uElem * liftF2Poly (f %ₘ (X ^ n - 1))).degree < (n : WithBot ℕ) := by
    calc
      (C uElem * liftF2Poly (f %ₘ (X ^ n - 1))).degree ≤
          (C uElem).degree + (liftF2Poly (f %ₘ (X ^ n - 1))).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (f %ₘ (X ^ n - 1)).degree := by
        rw [degree_liftF2Poly]
        exact add_le_add_left Polynomial.degree_C_le _
      _ = (f %ₘ (X ^ n - 1)).degree := zero_add _
      _ < (X ^ n - 1 : F2[X]).degree := Polynomial.degree_modByMonic_lt f hm
      _ = (n : WithBot ℕ) := Polynomial.degree_X_pow_sub_C (NeZero.pos n) 1
  rw [mkS_eq_zero_iff_of_degree_lt hdeg]
  constructor
  · intro h0
    have hrem : f %ₘ (X ^ n - 1) = 0 := by
      ext k
      have hk := congr_arg (fun p : R[X] ↦ (p.coeff k).snd) h0
      simpa using hk
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp hrem
  · intro hdvd
    have hrem : f %ₘ (X ^ n - 1) = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hdvd
    simp [hrem]

/-- For $f \in \mathbb{F}_2[x]$, $f(\bar{x}) = 0$ in $S_n$ if and only if
$(x^n - 1)^2 \mid f(x)$ in $\mathbb{F}_2[x]$. -/
theorem f2ToS_eq_zero_iff (n : ℕ) [NeZero n] (f : F2[X]) :
    f2ToS n f = 0 ↔ ((X ^ n - 1 : F2[X]) ^ 2) ∣ f := by
  have hm : (X ^ n - 1 : F2[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n)
  let m : F2[X] := X ^ n - 1
  let r₀ : F2[X] := f %ₘ m
  let q₀ : F2[X] := f /ₘ m
  let r₁ : F2[X] := q₀ %ₘ m
  have hnf := f2ToS_eq_normalForm n f
  dsimp only at hnf
  have hr₀_deg : r₀.degree < (n : WithBot ℕ) := by
    calc
      r₀.degree < m.degree := Polynomial.degree_modByMonic_lt f hm
      _ = (n : WithBot ℕ) := Polynomial.degree_X_pow_sub_C (NeZero.pos n) 1
  have hr₁_deg : r₁.degree < (n : WithBot ℕ) := by
    calc
      r₁.degree < m.degree := Polynomial.degree_modByMonic_lt q₀ hm
      _ = (n : WithBot ℕ) := Polynomial.degree_X_pow_sub_C (NeZero.pos n) 1
  have hsum_deg : (liftF2Poly r₀ + C uElem * liftF2Poly r₁).degree < (n : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    apply max_lt
    · rw [degree_liftF2Poly]
      exact hr₀_deg
    · calc
        (C uElem * liftF2Poly r₁).degree ≤ (C uElem).degree + (liftF2Poly r₁).degree :=
          Polynomial.degree_mul_le _ _
        _ ≤ 0 + r₁.degree := by
          rw [degree_liftF2Poly]
          exact add_le_add_left Polynomial.degree_C_le _
        _ = r₁.degree := zero_add _
        _ < (n : WithBot ℕ) := hr₁_deg
  rw [hnf, mkS_eq_zero_iff_of_degree_lt hsum_deg]
  constructor
  · intro h0
    have hr₀ : r₀ = 0 := by
      ext k
      have hk := congr_arg (fun p : R[X] ↦ (p.coeff k).fst) h0
      simpa using hk
    have hr₁ : r₁ = 0 := by
      ext k
      have hk := congr_arg (fun p : R[X] ↦ (p.coeff k).snd) h0
      simpa using hk
    have hdiv1 : m ∣ f := (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp hr₀
    have hdiv2 : m ∣ q₀ := (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp hr₁
    have h1 : r₀ + m * q₀ = f := Polynomial.modByMonic_add_div f m
    rw [hr₀, zero_add] at h1
    rw [← h1, sq]
    exact mul_dvd_mul_left m hdiv2
  · intro hdvd
    have h1 : r₀ + m * q₀ = f := Polynomial.modByMonic_add_div f m
    have hdiv1 : m ∣ f := dvd_trans (dvd_pow_self m two_ne_zero) hdvd
    have hr₀ : r₀ = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hdiv1
    rw [hr₀, zero_add] at h1
    rw [← h1, sq] at hdvd
    have hdiv2 : m ∣ q₀ := (mul_dvd_mul_iff_left hm.ne_zero).mp hdvd
    have hr₁ : r₁ = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hdiv2
    simp [hr₀, hr₁]

/-- The kernel of `f2ToS n : F2[X] →+* S n` is `Ideal.span {(X ^ n - 1) ^ 2}`. -/
theorem ker_f2ToS (n : ℕ) [NeZero n] :
    RingHom.ker (f2ToS n) = Ideal.span {((X ^ n - 1 : F2[X]) ^ 2)} := by
  ext f
  rw [RingHom.mem_ker, f2ToS_eq_zero_iff, Ideal.mem_span_singleton]

/-- Canonical ring isomorphism $\mathbb{F}_2[x] / ((x^n - 1)^2) \simeq+* S_n$. -/
noncomputable def f2QuotEquivS (n : ℕ) [NeZero n] :
    (F2[X] ⧸ Ideal.span {((X ^ n - 1 : F2[X]) ^ 2)}) ≃+* S n :=
  (Ideal.quotEquivOfEq (ker_f2ToS n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f2ToS_surjective n))

/-! ### Minimum Lee Distance and Gray Map Bridge -/

/-- Minimum Lee distance of a code $C \subseteq R^\iota$, defined via the Gray map isometry
into $\mathbb{F}_2^{\iota \oplus \iota}$. -/
noncomputable def minLeeDist {ι : Type*} [Fintype ι] (C : Set (ι → R)) : ℕ :=
  Set.hammingMinDist (TauCeti.grayMap ι '' C)

theorem hammingMinDist_grayImage_eq_minLeeDist {ι : Type*} [Fintype ι] (C : LinearCode R ι) :
    Set.hammingMinDist (TauCeti.grayImage C : Set (ι ⊕ ι → F2)) =
      minLeeDist (C : Set (ι → R)) := by
  have hset :
      (TauCeti.grayImage C : Set (ι ⊕ ι → F2)) = TauCeti.grayMap ι '' (C : Set (ι → R)) := by
    ext v
    simp only [SetLike.mem_coe, TauCeti.mem_grayImage_iff, Set.mem_image]
    constructor
    · intro hv
      exact ⟨(TauCeti.grayMap ι).symm v, hv, (TauCeti.grayMap ι).apply_symm_apply v⟩
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
  rw [hset, minLeeDist]

theorem minLeeDist_eq_sInf_leeDist {ι : Type*} [Fintype ι] (C : Set (ι → R)) :
    minLeeDist C = sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ TauCeti.leeDist x y = d} := by
  rw [minLeeDist, Set.hammingMinDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, rfl⟩
    refine ⟨x, hx, y, hy, fun hxy ↦ hne (by simp [hxy]), ?_⟩
    exact (TauCeti.hammingDist_grayMap x y).symm
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨TauCeti.grayMap ι x, ⟨x, hx, rfl⟩, TauCeti.grayMap ι y, ⟨y, hy, rfl⟩, ?_, ?_⟩
    · intro h
      exact hxy ((TauCeti.grayMap ι).injective h)
    · exact TauCeti.hammingDist_grayMap x y

theorem le_minLeeDist_iff_leeWeight {ι : Type*} [Fintype ι] (C : LinearCode R ι)
    (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minLeeDist (C : Set (ι → R)) ↔ ∀ x ∈ C, x ≠ 0 → d ≤ TauCeti.leeWeight x := by
  have hG : (TauCeti.grayImage C).toAddSubgroup ≠ ⊥ := by
    intro hbot
    apply hC
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have hgx : TauCeti.grayMap ι x ∈ (TauCeti.grayImage C).toAddSubgroup := by
        change TauCeti.grayMap ι x ∈ TauCeti.grayImage C
        rw [TauCeti.mem_grayImage_iff]
        simpa using hx
      rw [hbot, AddSubgroup.mem_bot] at hgx
      exact (map_eq_zero_iff (TauCeti.grayMap ι) (TauCeti.grayMap ι).injective).mp hgx
    · rintro rfl
      exact Submodule.zero_mem C
  rw [← hammingMinDist_grayImage_eq_minLeeDist]
  change d ≤ Set.hammingMinDist ((TauCeti.grayImage C).toAddSubgroup : Set (ι ⊕ ι → F2)) ↔ _
  rw [Set.le_hammingMinDist_iff_hammingNorm hG]
  constructor
  · intro hall x hx hx0
    have hgx : TauCeti.grayMap ι x ∈ (TauCeti.grayImage C).toAddSubgroup := by
      change TauCeti.grayMap ι x ∈ TauCeti.grayImage C
      rw [TauCeti.mem_grayImage_iff]
      simpa using hx
    have hgx0 : TauCeti.grayMap ι x ≠ 0 := by
      intro h0
      exact hx0 ((map_eq_zero_iff (TauCeti.grayMap ι) (TauCeti.grayMap ι).injective).mp h0)
    have hle := hall (TauCeti.grayMap ι x) hgx hgx0
    rwa [TauCeti.hammingNorm_grayMap] at hle
  · intro hall y hy hy0
    change y ∈ TauCeti.grayImage C at hy
    rw [TauCeti.mem_grayImage_iff] at hy
    have hsymm0 : (TauCeti.grayMap ι).symm y ≠ 0 := by
      intro h0
      exact hy0 ((map_eq_zero_iff (TauCeti.grayMap ι).symm
        (TauCeti.grayMap ι).symm.injective).mp h0)
    have hle := hall ((TauCeti.grayMap ι).symm y) hy hsymm0
    rw [← TauCeti.hammingNorm_grayMap, LinearEquiv.apply_symm_apply] at hle
    exact hle

/-! ### Section 3 Carriers: $\rho : R^{n l} \simeq_R S_n^l$ and Projections $\psi_i$ -/

private lemma qtIndex_lt {n l : ℕ} (i : Fin n) (j : Fin l) :
    (i : ℕ) * l + (j : ℕ) < n * l := by
  have hi : (i : ℕ) + 1 ≤ n := i.2
  have hj : (j : ℕ) < l := j.2
  calc
    (i : ℕ) * l + (j : ℕ) < (i : ℕ) * l + l := Nat.add_lt_add_left hj _
    _ = ((i : ℕ) + 1) * l := by ring
    _ ≤ n * l := Nat.mul_le_mul_right l hi

/-- Row-major block index equivalence
$\mathrm{Fin}\,n \times \mathrm{Fin}\,l \simeq \mathrm{Fin}\,(n l)$
sending $(i, j) \mapsto i \cdot l + j$, matching Section 3's indexing. -/
def qtIndexEquiv (n l : ℕ) [NeZero l] : Fin n × Fin l ≃ Fin (n * l) where
  toFun p := ⟨(p.1 : ℕ) * l + (p.2 : ℕ), qtIndex_lt p.1 p.2⟩
  invFun k :=
    (⟨(k : ℕ) / l, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.2 (Nat.mul_comm n l))⟩,
     ⟨(k : ℕ) % l, Nat.mod_lt (k : ℕ) (NeZero.pos l)⟩)
  left_inv := by
    rintro ⟨i, j⟩
    have hl : 0 < l := NeZero.pos l
    ext
    · dsimp
      rw [Nat.mul_comm (i : ℕ) l, Nat.add_comm, Nat.add_mul_div_left _ _ hl,
        Nat.div_eq_of_lt j.2, zero_add]
    · dsimp
      rw [Nat.mul_comm (i : ℕ) l, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt j.2]
  right_inv := by
    intro k
    ext
    dsimp
    rw [Nat.mul_comm ((k : ℕ) / l) l]
    exact Nat.div_add_mod (k : ℕ) l

@[simp]
theorem qtIndexEquiv_apply_val (n l : ℕ) [NeZero l] (i : Fin n) (j : Fin l) :
    ((qtIndexEquiv n l (i, j) : Fin (n * l)) : ℕ) = (i : ℕ) * l + (j : ℕ) := by rfl

/-- Extraction of the $j$-th column $(a_{0,j}, a_{1,j}, \ldots, a_{n-1,j}) \in R^n$ from a vector
$v \in R^{n l}$. -/
def qtBlockExtract (n l : ℕ) [NeZero l] (j : Fin l) :
    (Fin (n * l) → R) →ₗ[R] (Fin n → R) where
  toFun v i := v (qtIndexEquiv n l (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem qtBlockExtract_apply (n l : ℕ) [NeZero l] (j : Fin l) (v : Fin (n * l) → R) (i : Fin n) :
    qtBlockExtract n l j v i = v (qtIndexEquiv n l (i, j)) := by rfl

/-- The $R$-linear equivalence $R^{n l} \simeq_R (R^n)^l$ decomposing a length-$n l$ vector into its
$l$ interleaved columns of length $n$. -/
def qtBlockEquiv (n l : ℕ) [NeZero l] :
    (Fin (n * l) → R) ≃ₗ[R] (Fin l → Fin n → R) where
  toFun v j := qtBlockExtract n l j v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w k := w ((qtIndexEquiv n l).symm k).2 ((qtIndexEquiv n l).symm k).1
  left_inv v := by
    funext k
    change v (qtIndexEquiv n l (((qtIndexEquiv n l).symm k).1, ((qtIndexEquiv n l).symm k).2)) = v k
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv w := by
    funext j i
    change w ((qtIndexEquiv n l).symm (qtIndexEquiv n l (i, j))).2
      ((qtIndexEquiv n l).symm (qtIndexEquiv n l (i, j))).1 = w j i
    rw [Equiv.symm_apply_apply]

@[simp]
theorem qtBlockEquiv_apply (n l : ℕ) [NeZero l] (v : Fin (n * l) → R) (j : Fin l) :
    qtBlockEquiv n l v j = qtBlockExtract n l j v := by rfl

@[simp]
theorem qtBlockExtract_qtBlockEquiv_symm (n l : ℕ) [NeZero l]
    (w : Fin l → Fin n → R) (j : Fin l) :
    qtBlockExtract n l j ((qtBlockEquiv n l).symm w) = w j :=
  congr_fun ((qtBlockEquiv n l).apply_symm_apply w) j

/-- The Lee weight of a vector $v \in R^{n l}$ equals the sum of the Lee weights of its $l$ column
vectors `qtBlockExtract n l j v`. -/
theorem leeWeight_eq_sum_qtBlockExtract {n l : ℕ} [NeZero l] (v : Fin (n * l) → R) :
    TauCeti.leeWeight v = ∑ j : Fin l, TauCeti.leeWeight (qtBlockExtract n l j v) := by
  simp only [TauCeti.leeWeight_def, qtBlockExtract_apply]
  rw [← (qtIndexEquiv n l).sum_comp]
  rw [Fintype.sum_prod_type_right]

/-- The Section 3 one-to-one $R$-linear correspondence $\rho : R^{n l} \simeq_R S_n^l$ mapping
$(a_{0,0}, \ldots, a_{n-1,l-1}) \mapsto (f_0(x), \ldots, f_{l-1}(x))$ where
$f_j(x) = \sum_{i=0}^{n-1} a_{i,j} x^i \in S_n$. -/
noncomputable def rhoEquiv (n l : ℕ) [NeZero n] [NeZero l] :
    (Fin (n * l) → R) ≃ₗ[R] (Fin l → S n) :=
  (qtBlockEquiv n l).trans (LinearEquiv.piCongrRight (fun _ ↦ phiEquiv n))

theorem rhoEquiv_apply (n l : ℕ) [NeZero n] [NeZero l] (v : Fin (n * l) → R) (j : Fin l) :
    rhoEquiv n l v j = phiEquiv n (qtBlockExtract n l j v) := by rfl

theorem qtBlockExtract_rhoEquiv_symm (n l : ℕ) [NeZero n] [NeZero l]
    (f : Fin l → S n) (j : Fin l) :
    qtBlockExtract n l j ((rhoEquiv n l).symm f) = (phiEquiv n).symm (f j) := by
  change (qtBlockEquiv n l ((qtBlockEquiv n l).symm (fun k ↦ (phiEquiv n).symm (f k)))) j =
    (phiEquiv n).symm (f j)
  rw [LinearEquiv.apply_symm_apply]

/-- The $i$-th coordinate projection $\psi_i : S_n^l \to_{S_n} S_n$ from Section 3. -/
noncomputable def psiProj (n l : ℕ) (i : Fin l) : (Fin l → S n) →ₗ[S n] S n :=
  LinearMap.proj i

@[simp]
theorem psiProj_apply (n l : ℕ) (i : Fin l) (f : Fin l → S n) :
    psiProj n l i f = f i := by rfl

/-- The one-generator $(1+u)$-QT submodule $S_n \underline{f} \le S_n^l$ generated by
$\underline{f} = (f_0, \ldots, f_{l-1}) \in S_n^l$. -/
noncomputable def oneGenQTSubmodule {n l : ℕ} (G : Fin l → S n) :
    Submodule (S n) (Fin l → S n) :=
  Submodule.span (S n) {G}

theorem mem_oneGenQTSubmodule_iff {n l : ℕ} (G : Fin l → S n) (c : Fin l → S n) :
    c ∈ oneGenQTSubmodule G ↔ ∃ f : S n, f • G = c := by
  rw [oneGenQTSubmodule, Submodule.mem_span_singleton]

/-- The image of a one-generator $(1+u)$-QT submodule $C = S_n G \le S_n^l$ under the $i$-th
coordinate projection $\psi_i : S_n^l \to_{S_n} S_n$ is the principal ideal
$(G_i) \subseteq S_n$. -/
theorem map_psiProj_oneGenQTSubmodule {n l : ℕ} (G : Fin l → S n) (i : Fin l) :
    (oneGenQTSubmodule G).map (psiProj n l i) = Ideal.span {G i} := by
  rw [oneGenQTSubmodule, Submodule.map_span, Set.image_singleton, psiProj_apply]

/-- The linear code in $R^{n l}$ corresponding under $\rho^{-1}$ to an $S_n$-submodule
$M \le S_n^l$. -/
noncomputable def qtCodeOfSubmodule {n l : ℕ} [NeZero n] [NeZero l]
    (M : Submodule (S n) (Fin l → S n)) : LinearCode R (Fin (n * l)) :=
  (M.restrictScalars R).map (rhoEquiv n l).symm.toLinearMap

/-- The linear code in $R^{n l}$ corresponding under $\rho^{-1}$ to the one-generator $(1+u)$-QT
submodule $S_n G \le S_n^l$. -/
noncomputable def oneGenQTCode {n l : ℕ} [NeZero n] [NeZero l]
    (G : Fin l → S n) : LinearCode R (Fin (n * l)) :=
  qtCodeOfSubmodule (oneGenQTSubmodule G)

theorem oneGenQTCode_def {n l : ℕ} [NeZero n] [NeZero l] (G : Fin l → S n) :
    oneGenQTCode G = qtCodeOfSubmodule (oneGenQTSubmodule G) := by
  rfl

theorem mem_qtCodeOfSubmodule_iff {n l : ℕ} [NeZero n] [NeZero l]
    (M : Submodule (S n) (Fin l → S n)) (v : Fin (n * l) → R) :
    v ∈ qtCodeOfSubmodule M ↔ rhoEquiv n l v ∈ M := by
  rw [qtCodeOfSubmodule, Submodule.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    change f ∈ M at hf
    simpa using hf
  · intro hv
    exact ⟨rhoEquiv n l v, hv, (rhoEquiv n l).symm_apply_apply v⟩

theorem natCard_qtCodeOfSubmodule {n l : ℕ} [NeZero n] [NeZero l]
    (M : Submodule (S n) (Fin l → S n)) :
    Nat.card (qtCodeOfSubmodule M) = Nat.card M := by
  rw [qtCodeOfSubmodule]
  exact Nat.card_congr ((rhoEquiv n l).symm.submoduleMap (M.restrictScalars R)).toEquiv.symm

end

end Papers.arxiv_1307_0180
