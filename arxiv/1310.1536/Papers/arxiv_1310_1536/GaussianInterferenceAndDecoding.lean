module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Ma, Lei Lin, Chulong Liang, Xiujie
   Huang, Baoming Bai, "An information spectrum approach to the capacity region of GIFC",
   arXiv:1310.1536 (v1), https://arxiv.org/abs/1310.1536. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.Coding.Basic

import Papers.arxiv_1310_1536.Defs

/-!
# Symmetric Gaussian Interference Channel and Normal-Graph Iterative Decoding

Formalizes Section III.C and Section IV of Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, and
Baoming Bai, *"An Information-Spectrum Approach to the Capacity Region of the Interference
Channel"* (`arXiv:1310.1536v1`):

- Symmetric Gaussian interference channel (GIFC) input-output model (Section III.C,
  eqs. (28)–(29)), BPSK modulation $x_{k,i} = \sqrt{P_k}(1 - 2c_{k,i})$ (Section IV.A), rate-$1/2$
  convolutional encoder $G(D) = [1 + D + D^2,\; 1 + D^2]$, and the
  4-state, 32-branch `(CcBPSK, UnBPSK)` super-trellis (Fig. 3).
- Kite + convolutional concatenated coding scheme (Section IV.A, Fig. 5) bridged to
  `TauCeti.LinearCode (ZMod 2) (Fin N)`.
- Normal-graph extrinsic message processing (Section IV.B.1, Fig. 6, eq. (30)), independence of
  outgoing extrinsic messages from incoming messages on the target edge, and product posterior
  factorization.
- Exact channel likelihood derivations for Gaussian interference approximation (eq. (31)) and
  BPSK mixture interference (eq. (34)) via `ProbabilityTheory.gaussianPDFReal` and
  `ProbabilityTheory.gaussianReal`, hard-decision rules (eqs. (32), (33), (35)), and
  iterative decoding Algorithms 2–6 with zero-syndrome codeword soundness and consistency proofs.
-/

public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory

namespace Papers.arxiv_1310_1536

section ComputableTrellis

/-- Single-step state transition and coded output pair of the rate-$1/2$ convolutional encoder
with generator matrix $G(D) = [1 + D + D^2,\; 1 + D^2]$ (Sections III.C & IV.A). From state
$(d_1, d_2) = (v_{k-1}, v_{k-2})$ on input $v$, outputs
$(v + d_1 + d_2,\; v + d_2)$ and advances to $(v, d_1)$. -/
def ccGeneratorStep (s : ZMod 2 × ZMod 2) (v : ZMod 2) :
    (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  ((v + s.1 + s.2, v + s.2), (v, s.1))

/-- Definitional unfolding of `ccGeneratorStep`. -/
lemma ccGeneratorStep_def (s : ZMod 2 × ZMod 2) (v : ZMod 2) :
    ccGeneratorStep s v = ((v + s.1 + s.2, v + s.2), (v, s.1)) := by rfl

/-- Block rate-$1/2$ convolutional encoder $G(D) = [1 + D + D^2,\; 1 + D^2]$ starting from the
all-zero shift-register state `(0, 0)` (Section IV.A). -/
def ccEncode {N' : ℕ} (v : Fin N' → ZMod 2) : Fin (2 * N') → ZMod 2 :=
  fun i ↦
    let k : ℕ := i.1 / 2
    have hk : k < N' := by omega
    let v₀ : ZMod 2 := v ⟨k, hk⟩
    let d₁ : ZMod 2 := if 1 ≤ k then v ⟨k - 1, by omega⟩ else 0
    let d₂ : ZMod 2 := if 2 ≤ k then v ⟨k - 2, by omega⟩ else 0
    if i.1 % 2 = 0 then v₀ + d₁ + d₂ else v₀ + d₂

/-- Definitional unfolding of `ccEncode`. -/
lemma ccEncode_def {N' : ℕ} (v : Fin N' → ZMod 2) :
    ccEncode v = fun i ↦
      let k : ℕ := i.1 / 2
      have hk : k < N' := by omega
      let v₀ : ZMod 2 := v ⟨k, hk⟩
      let d₁ : ZMod 2 := if 1 ≤ k then v ⟨k - 1, by omega⟩ else 0
      let d₂ : ZMod 2 := if 2 ≤ k then v ⟨k - 2, by omega⟩ else 0
      if i.1 % 2 = 0 then v₀ + d₁ + d₂ else v₀ + d₂ := by rfl

/-- Shift-register state $(v_{k-1}, v_{k-2})$ at section index `k ≤ N'`. -/
def ccStateAt {N' : ℕ} (v : Fin N' → ZMod 2) (k : ℕ) : ZMod 2 × ZMod 2 :=
  (if 1 ≤ k then if hk₁ : k - 1 < N' then v ⟨k - 1, hk₁⟩ else 0 else 0,
   if 2 ≤ k then if hk₂ : k - 2 < N' then v ⟨k - 2, hk₂⟩ else 0 else 0)

/-- Definitional unfolding of `ccStateAt`. -/
lemma ccStateAt_def {N' : ℕ} (v : Fin N' → ZMod 2) (k : ℕ) :
    ccStateAt v k =
      (if 1 ≤ k then if hk₁ : k - 1 < N' then v ⟨k - 1, hk₁⟩ else 0 else 0,
       if 2 ≤ k then if hk₂ : k - 2 < N' then v ⟨k - 2, hk₂⟩ else 0 else 0) := by rfl

/-- The initial shift-register state at `k = 0` is `(0, 0)`. -/
@[simp] theorem ccStateAt_zero {N' : ℕ} (v : Fin N' → ZMod 2) : ccStateAt v 0 = (0, 0) := by
  simp [ccStateAt_def]

/-- Consistency between block convolutional encoding `ccEncode` and single-step trellis
transitions `ccGeneratorStep`. -/
theorem ccEncode_section_eq_step {N' : ℕ} (v : Fin N' → ZMod 2) (k : Fin N') :
    ((ccEncode v ⟨2 * k.1, by omega⟩, ccEncode v ⟨2 * k.1 + 1, by omega⟩),
      ccStateAt v (k.1 + 1)) = ccGeneratorStep (ccStateAt v k.1) (v k) := by
  have hk : k.1 < N' := k.2
  have hk1 : k.1 - 1 < N' := by omega
  have hk2 : k.1 - 2 < N' := by omega
  simp only [ccEncode_def, ccStateAt_def, ccGeneratorStep_def,
    Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right,
    show (2 * k.1 + 1) / 2 = k.1 by omega, show (2 * k.1 + 1) % 2 = 1 by omega,
    one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hk, hk1, hk2, ↓reduceDIte]
  by_cases h1 : 1 ≤ k.1 <;> by_cases h2 : 2 ≤ k.1 <;> simp [h1, h2, hk1]

/-- `ccEncode` maps the zero sequence to zero. -/
@[simp] theorem ccEncode_zero (N' : ℕ) : ccEncode (0 : Fin N' → ZMod 2) = 0 := by
  ext i
  simp only [ccEncode_def, Pi.zero_apply]
  split_ifs <;> simp

/-- `ccEncode` is additive over `ZMod 2`. -/
theorem ccEncode_add {N' : ℕ} (u v : Fin N' → ZMod 2) :
    ccEncode (u + v) = ccEncode u + ccEncode v := by
  ext i
  simp only [ccEncode_def, Pi.add_apply]
  split_ifs <;> ring

/-- Rate-$1/2$ convolutional encoding as an $\mathbb{F}_2$-linear map. -/
def ccEncodeLinear {N' : ℕ} : (Fin N' → ZMod 2) →ₗ[ZMod 2] (Fin (2 * N') → ZMod 2) where
  toFun := ccEncode
  map_add' := ccEncode_add
  map_smul' a v := by
    fin_cases a
    · change ccEncode (0 • v) = (0 : ZMod 2) • ccEncode v
      simp
    · change ccEncode (1 • v) = (1 : ZMod 2) • ccEncode v
      simp

/-- Pointwise evaluation of `ccEncodeLinear`. -/
@[simp] theorem ccEncodeLinear_apply {N' : ℕ} (v : Fin N' → ZMod 2) :
    ccEncodeLinear v = ccEncode v := by rfl

/-- A branch of the 4-state, 32-branch `(CcBPSK, UnBPSK)` super-trellis section spanning 2
channel uses (Section III.C, Fig. 3). Determined by left state $s^-(b) \in \mathbb{F}_2^2$,
`CcBPSK` input bit $v_1 \in \mathbb{F}_2$, and two `UnBPSK` bits $c_2 = (c_{2,1}, c_{2,2})$. -/
structure CCUnBPSKBranch where
  /-- Left state $s^-(b)$ of the convolutional encoder. -/
  sMinus : ZMod 2 × ZMod 2
  /-- Input bit $v_1$ driving the `CcBPSK` encoder in this trellis section. -/
  v₁ : ZMod 2
  /-- Pair of uncoded `UnBPSK` bits $(c_{2,1}, c_{2,2})$ transmitted in this section. -/
  c₂ : ZMod 2 × ZMod 2
  deriving DecidableEq

/-- Equivalence between `CCUnBPSKBranch` and `(ZMod 2 × ZMod 2) × ZMod 2 × (ZMod 2 × ZMod 2)`. -/
def ccUnBPSKBranchEquiv :
    CCUnBPSKBranch ≃ (ZMod 2 × ZMod 2) × ZMod 2 × (ZMod 2 × ZMod 2) where
  toFun b := (b.sMinus, b.v₁, b.c₂)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Fintype` instance on `CCUnBPSKBranch` via `ccUnBPSKBranchEquiv`. -/
scoped instance instFintypeCCUnBPSKBranch : Fintype CCUnBPSKBranch :=
  Fintype.ofEquiv _ ccUnBPSKBranchEquiv.symm

/-- Right state $s^+(b)$ of a `(CcBPSK, UnBPSK)` super-trellis branch (Fig. 3). -/
def CCUnBPSKBranch.sPlus (b : CCUnBPSKBranch) : ZMod 2 × ZMod 2 :=
  (ccGeneratorStep b.sMinus b.v₁).2

/-- Coded bit pair $(c_{1,1}(b), c_{1,2}(b))$ of `CcBPSK` on branch `b`. -/
def CCUnBPSKBranch.c₁Pair (b : CCUnBPSKBranch) : ZMod 2 × ZMod 2 :=
  (ccGeneratorStep b.sMinus b.v₁).1

/-- State index $2 d_1 + d_2 \in \{0, 1, 2, 3\}$ matching the vertex labels in Fig. 3. -/
def CCUnBPSKBranch.stateIndex (s : ZMod 2 × ZMod 2) : Fin 4 :=
  ⟨2 * s.1.val + s.2.val, by
    have h₁ : s.1.val < 2 := ZMod.val_lt s.1
    have h₂ : s.2.val < 2 := ZMod.val_lt s.2
    omega⟩

/-- The `(CcBPSK, UnBPSK)` super-trellis section has exactly 32 branches (Fig. 3). -/
theorem card_ccUnBPSKBranch : Fintype.card CCUnBPSKBranch = 32 := by
  rw [Fintype.card_congr ccUnBPSKBranchEquiv]
  decide

/-- Each of the 4 states has exactly 8 outgoing branches in the `(CcBPSK, UnBPSK)` super-trellis. -/
theorem card_outgoing_ccUnBPSKBranch (s : ZMod 2 × ZMod 2) :
    (Finset.univ.filter fun b : CCUnBPSKBranch ↦ b.sMinus = s).card = 8 := by
  fin_cases s <;> dsimp <;> decide

/-- Each active state transition $(s^-, s^+)$ carries 4 parallel branches corresponding to the 4
`UnBPSK` symbol pairs $x_2(b)$ (Fig. 3). -/
theorem card_parallel_ccUnBPSKBranch (s s' : ZMod 2 × ZMod 2) :
    (Finset.univ.filter fun b : CCUnBPSKBranch ↦ b.sMinus = s ∧ b.sPlus = s').card =
      if s' = (0, s.1) ∨ s' = (1, s.1) then 4 else 0 := by
  fin_cases s <;> fin_cases s' <;> dsimp <;> decide

end ComputableTrellis

noncomputable section

section SymmetricGIFCModulation

/-- BPSK modulation $x = \sqrt{P}(1 - 2c)$ mapping $0 \mapsto +\sqrt{P}$ and
$1 \mapsto -\sqrt{P}$ (Section IV.A). -/
def bpskMod (P : ℝ) (c : ZMod 2) : ℝ :=
  Real.sqrt P * (1 - 2 * (c.val : ℝ))

/-- Definitional unfolding of `bpskMod`. -/
lemma bpskMod_def (P : ℝ) (c : ZMod 2) :
    bpskMod P c = Real.sqrt P * (1 - 2 * (c.val : ℝ)) := by rfl

/-- BPSK modulation of `0 : ZMod 2` equals $+\sqrt{P}$. -/
@[simp] theorem bpskMod_zero (P : ℝ) : bpskMod P 0 = Real.sqrt P := by
  simp [bpskMod_def]

/-- BPSK modulation of `1 : ZMod 2` equals $-\sqrt{P}$. -/
@[simp] theorem bpskMod_one (P : ℝ) : bpskMod P 1 = -Real.sqrt P := by
  rw [bpskMod_def, ZMod.val_one]
  ring

/-- Constant symbol energy `(bpskMod P c)^2 = P` for `0 ≤ P`. -/
theorem bpskMod_sq {P : ℝ} (hP : 0 ≤ P) (c : ZMod 2) : (bpskMod P c) ^ 2 = P := by
  fin_cases c
  · change bpskMod P 0 ^ 2 = P
    rw [bpskMod_zero, Real.sq_sqrt hP]
  · change bpskMod P 1 ^ 2 = P
    rw [bpskMod_one, neg_sq, Real.sq_sqrt hP]

/-- Bit flip negates the BPSK constellation point. -/
theorem bpskMod_add_one (P : ℝ) (c : ZMod 2) : bpskMod P (c + 1) = -bpskMod P c := by
  fin_cases c
  · change bpskMod P (0 + 1) = -bpskMod P 0
    rw [zero_add, bpskMod_one, bpskMod_zero]
  · change bpskMod P (1 + 1) = -bpskMod P 1
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2, bpskMod_zero, bpskMod_one, neg_neg]

/-- BPSK symbol pair $x_1(b)$ transmitted by Sender 1 on branch `b` (Fig. 3). -/
def CCUnBPSKBranch.x₁Pair (P₁ : ℝ) (b : CCUnBPSKBranch) : ℝ × ℝ :=
  (bpskMod P₁ b.c₁Pair.1, bpskMod P₁ b.c₁Pair.2)

/-- BPSK symbol pair $x_2(b)$ transmitted by Sender 2 on branch `b` (Fig. 3). -/
def CCUnBPSKBranch.x₂Pair (P₂ : ℝ) (b : CCUnBPSKBranch) : ℝ × ℝ :=
  (bpskMod P₂ b.c₂.1, bpskMod P₂ b.c₂.2)

/-- Symmetric GIFC output $\mathbf{y}_1 = \mathbf{x}_1 + \sqrt{a}\,\mathbf{x}_2 + \mathbf{n}_1$
at Receiver 1 (Section III.C, eq. (28),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:699-704`). -/
def symmetricGIFCOutput₁ {N : ℕ} (a : ℝ) (x₁ x₂ n₁ : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ x₁ i + Real.sqrt a * x₂ i + n₁ i

/-- Definitional unfolding of `symmetricGIFCOutput₁`. -/
theorem symmetricGIFCOutput₁_def {N : ℕ} (a : ℝ) (x₁ x₂ n₁ : Fin N → ℝ) :
    symmetricGIFCOutput₁ a x₁ x₂ n₁ = fun i ↦ x₁ i + Real.sqrt a * x₂ i + n₁ i := by
  ext i
  rfl

/-- Pointwise evaluation of `symmetricGIFCOutput₁`. -/
@[simp] theorem symmetricGIFCOutput₁_apply {N : ℕ} (a : ℝ) (x₁ x₂ n₁ : Fin N → ℝ)
    (i : Fin N) :
    symmetricGIFCOutput₁ a x₁ x₂ n₁ i = x₁ i + Real.sqrt a * x₂ i + n₁ i := by rfl

/-- Symmetric GIFC output $\mathbf{y}_2 = \mathbf{x}_2 + \sqrt{a}\,\mathbf{x}_1 + \mathbf{n}_2$
at Receiver 2 (Section III.C, eq. (29),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:699-704`). -/
def symmetricGIFCOutput₂ {N : ℕ} (a : ℝ) (x₁ x₂ n₂ : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ x₂ i + Real.sqrt a * x₁ i + n₂ i

/-- Definitional unfolding of `symmetricGIFCOutput₂`. -/
theorem symmetricGIFCOutput₂_def {N : ℕ} (a : ℝ) (x₁ x₂ n₂ : Fin N → ℝ) :
    symmetricGIFCOutput₂ a x₁ x₂ n₂ = fun i ↦ x₂ i + Real.sqrt a * x₁ i + n₂ i := by
  ext i
  rfl

/-- Pointwise evaluation of `symmetricGIFCOutput₂`. -/
@[simp] theorem symmetricGIFCOutput₂_apply {N : ℕ} (a : ℝ) (x₁ x₂ n₂ : Fin N → ℝ)
    (i : Fin N) :
    symmetricGIFCOutput₂ a x₁ x₂ n₂ i = x₂ i + Real.sqrt a * x₁ i + n₂ i := by rfl

/-- Channel symmetry swapping the roles of User 1 and User 2. -/
theorem symmetricGIFCOutput₂_eq_output₁ {N : ℕ} (a : ℝ) (x₁ x₂ n₂ : Fin N → ℝ) :
    symmetricGIFCOutput₂ a x₁ x₂ n₂ = symmetricGIFCOutput₁ a x₂ x₁ n₂ := by
  ext i
  simp [symmetricGIFCOutput₂_apply, symmetricGIFCOutput₁_apply]

end SymmetricGIFCModulation

section KiteConcatenatedScheme

/-- The binary linear code `TauCeti.LinearCode (ZMod 2) (Fin N)` defined as the kernel of a
parity-check matrix $H \in \mathbb{F}_2^{R \times N}$. -/
def parityCheckCode {R N : ℕ} (H : Matrix (Fin R) (Fin N) (ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (Fin N) :=
  LinearMap.ker (Matrix.mulVecLin H)

/-- Definitional unfolding of `parityCheckCode`. -/
lemma parityCheckCode_def {R N : ℕ} (H : Matrix (Fin R) (Fin N) (ZMod 2)) :
    parityCheckCode H = LinearMap.ker (Matrix.mulVecLin H) := by rfl

/-- Syndrome vector $\mathbf{S} = \mathbf{c} \cdot \mathbf{H}^T \in \mathbb{F}_2^R$
(Section IV.B.2–5, Algorithms 2–6). -/
def syndrome {R N : ℕ} (H : Matrix (Fin R) (Fin N) (ZMod 2))
    (c : Fin N → ZMod 2) : Fin R → ZMod 2 :=
  Matrix.vecMul c Hᵀ

/-- Definitional unfolding of `syndrome`. -/
lemma syndrome_def {R N : ℕ} (H : Matrix (Fin R) (Fin N) (ZMod 2))
    (c : Fin N → ZMod 2) :
    syndrome H c = Matrix.vecMul c Hᵀ := by rfl

/-- Row-vector syndrome $\mathbf{c} \cdot \mathbf{H}^T$ equals column-vector product
$\mathbf{H}\mathbf{c}$. -/
theorem syndrome_eq_mulVec {R N : ℕ} (H : Matrix (Fin R) (Fin N) (ZMod 2))
    (c : Fin N → ZMod 2) :
    syndrome H c = H.mulVec c := by
  ext r
  simp [syndrome_def, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- Membership in `parityCheckCode H` is equivalent to zero syndrome
$\mathbf{c}\mathbf{H}^T = 0$. -/
@[simp] theorem mem_parityCheckCode_iff {R N : ℕ} (H : Matrix (Fin R) (Fin N) (ZMod 2))
    (c : Fin N → ZMod 2) :
    c ∈ parityCheckCode H ↔ syndrome H c = 0 := by
  rw [parityCheckCode_def, LinearMap.mem_ker, Matrix.mulVecLin_apply, syndrome_eq_mulVec]

/-- Concatenated Kite + convolutional coding scheme for the symmetric GIFC (Section IV.A,
Fig. 5, `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:757-785`),
where $N = 2 N'$. Sender 1 encodes via Kite code $K_1$ with parity-check matrix $\mathbf{H}_1$,
and Sender 2 encodes via Kite code $K_2$ with parity-check matrix $\mathbf{H}_2$ concatenated
with $G(D) = [1 + D + D^2,\; 1 + D^2]$. -/
structure StructuredGIFCCodingScheme (L₁ L₂ R₁ R₂ N' : ℕ) where
  /-- Parity-check matrix $\mathbf{H}_1$ of Sender 1's Kite code $K_1$. -/
  H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)
  /-- Parity-check matrix $\mathbf{H}_2$ of Sender 2's outer Kite code $K_2$. -/
  H₂ : Matrix (Fin R₂) (Fin N') (ZMod 2)
  /-- Linear encoder $K_1 : \mathbb{F}_2^{L_1} \to \mathbb{F}_2^{2N'}$ of Sender 1. -/
  encKite₁ : (Fin L₁ → ZMod 2) →ₗ[ZMod 2] (Fin (2 * N') → ZMod 2)
  /-- Linear encoder $K_2 : \mathbb{F}_2^{L_2} \to \mathbb{F}_2^{N'}$ of Sender 2. -/
  encKite₂ : (Fin L₂ → ZMod 2) →ₗ[ZMod 2] (Fin N' → ZMod 2)
  /-- Every output of $K_1$ lies in the linear code defined by $\mathbf{H}_1$. -/
  encKite₁_mem_code : ∀ u₁, encKite₁ u₁ ∈ parityCheckCode H₁
  /-- Every output of $K_2$ lies in the linear code defined by $\mathbf{H}_2$. -/
  encKite₂_mem_code : ∀ u₂, encKite₂ u₂ ∈ parityCheckCode H₂

/-- Coded sequence $\mathbf{c}_1 = K_1(\mathbf{u}_1)$ of Sender 1 (Section IV.A). -/
def StructuredGIFCCodingScheme.encode₁ {L₁ L₂ R₁ R₂ N' : ℕ}
    (S : StructuredGIFCCodingScheme L₁ L₂ R₁ R₂ N') (u₁ : Fin L₁ → ZMod 2) :
    Fin (2 * N') → ZMod 2 :=
  S.encKite₁ u₁

/-- Definitional unfolding of `StructuredGIFCCodingScheme.encode₁`. -/
@[simp] theorem StructuredGIFCCodingScheme.encode₁_def {L₁ L₂ R₁ R₂ N' : ℕ}
    (S : StructuredGIFCCodingScheme L₁ L₂ R₁ R₂ N') (u₁ : Fin L₁ → ZMod 2) :
    S.encode₁ u₁ = S.encKite₁ u₁ := by rfl

/-- Coded sequence $\mathbf{c}_2 = C(K_2(\mathbf{u}_2))$ of Sender 2 (Section IV.A). -/
def StructuredGIFCCodingScheme.encode₂ {L₁ L₂ R₁ R₂ N' : ℕ}
    (S : StructuredGIFCCodingScheme L₁ L₂ R₁ R₂ N') (u₂ : Fin L₂ → ZMod 2) :
    Fin (2 * N') → ZMod 2 :=
  ccEncode (S.encKite₂ u₂)

/-- Definitional unfolding of `StructuredGIFCCodingScheme.encode₂`. -/
@[simp] theorem StructuredGIFCCodingScheme.encode₂_def {L₁ L₂ R₁ R₂ N' : ℕ}
    (S : StructuredGIFCCodingScheme L₁ L₂ R₁ R₂ N') (u₂ : Fin L₂ → ZMod 2) :
    S.encode₂ u₂ = ccEncode (S.encKite₂ u₂) := by rfl

/-- Sender 2's concatenated codeword belongs to the image of `parityCheckCode H₂` under the
convolutional encoder `ccEncodeLinear` inside `TauCeti.LinearCode (ZMod 2) (Fin (2 * N'))`. -/
theorem StructuredGIFCCodingScheme.encode₂_mem_concatenatedCode {L₁ L₂ R₁ R₂ N' : ℕ}
    (S : StructuredGIFCCodingScheme L₁ L₂ R₁ R₂ N') (u₂ : Fin L₂ → ZMod 2) :
    S.encode₂ u₂ ∈ Submodule.map ccEncodeLinear (parityCheckCode S.H₂) :=
  ⟨S.encKite₂ u₂, S.encKite₂_mem_code u₂, rfl⟩

end KiteConcatenatedScheme

section NormalGraphExtrinsic

/-- Unnormalized outgoing likelihood message $P_{Z_i}^{(S^{(0)} \to S^{(i)})}(z)$ from a
normal-graph subsystem $S^{(0)}$ with constraint set `S` along edge `i` given incoming edge
messages `msgIn` (Section IV.B.1, Fig. 6, eq. (30),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:889-902`). -/
def extrinsicLikelihood {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (S : Set (∀ j, α j)) (msgIn : ∀ j, α j → ℝ) (i : Fin n) (z : α i) : ℝ :=
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  let _ : DecidableEq (α i) := Classical.decEq _
  ∑ ω : ∀ j, α j,
    if ω ∈ S ∧ ω i = z then ∏ j ∈ Finset.univ.erase i, msgIn j (ω j) else 0

/-- Definitional unfolding of `extrinsicLikelihood`. -/
lemma extrinsicLikelihood_def {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (S : Set (∀ j, α j)) (msgIn : ∀ j, α j → ℝ) (i : Fin n) (z : α i) :
    extrinsicLikelihood S msgIn i z =
      let _ : DecidablePred (· ∈ S) := Classical.decPred _
      let _ : DecidableEq (α i) := Classical.decEq _
      ∑ ω : ∀ j, α j,
        if ω ∈ S ∧ ω i = z then ∏ j ∈ Finset.univ.erase i, msgIn j (ω j) else 0 := by rfl

/-- Nonnegativity of `extrinsicLikelihood` whenever all incoming edge messages are nonnegative. -/
theorem extrinsicLikelihood_nonneg {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (S : Set (∀ j, α j)) {msgIn : ∀ j, α j → ℝ} (hpos : ∀ j z', 0 ≤ msgIn j z')
    (i : Fin n) (z : α i) :
    0 ≤ extrinsicLikelihood S msgIn i z := by
  rw [extrinsicLikelihood_def]
  dsimp only
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun j _ ↦ hpos j (ω j)
  · exact le_rfl

/-- Extrinsic independence property (Section IV.B.1, eq. (30)): the outgoing likelihood
message $P_{Z_i}^{(S^{(0)} \to S^{(i)})}$ on edge `i` is independent of the incoming message
$P_{Z_i}^{(S^{(i)} \to S^{(0)})}$ on edge `i`. -/
theorem extrinsicLikelihood_indep_incoming {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (S : Set (∀ j, α j)) (msgIn msgIn' : ∀ j, α j → ℝ) (i : Fin n)
    (hagree : ∀ j, j ≠ i → msgIn j = msgIn' j) :
    extrinsicLikelihood S msgIn i = extrinsicLikelihood S msgIn' i := by
  ext z
  simp only [extrinsicLikelihood_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [hagree j (Finset.ne_of_mem_erase hj)]
  · rfl

/-- Product posterior factorization: the unnormalized joint weight of configurations in `S`
having `ω i = z` factors as `msgIn i z * extrinsicLikelihood S msgIn i z`. -/
theorem posterior_eq_incoming_mul_extrinsicLikelihood {n : ℕ} {α : Fin n → Type*}
    [∀ j, Fintype (α j)] (S : Set (∀ j, α j))
    (msgIn : ∀ j, α j → ℝ) (i : Fin n) (z : α i) :
    (let _ : DecidablePred (· ∈ S) := Classical.decPred _
     let _ : DecidableEq (α i) := Classical.decEq _
     ∑ ω : ∀ j, α j, if ω ∈ S ∧ ω i = z then ∏ j : Fin n, msgIn j (ω j) else 0) =
      msgIn i z * extrinsicLikelihood S msgIn i z := by
  rw [extrinsicLikelihood_def]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs with h
  · rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ msgIn j (ω j)) (Finset.mem_univ i), h.2]
  · ring

/-- Filtered-sum characterization of `extrinsicLikelihood` (eq. (30)):
$P_{Z_i}^{(S^{(0)} \to S^{(i)})}(z)$ equals the sum of product messages over all
configurations in $S$ satisfying $\omega_i = z$. -/
theorem extrinsicLikelihood_eq_sum_filter {n : ℕ} {α : Fin n → Type*}
    [∀ j, Fintype (α j)] (S : Set (∀ j, α j))
    (msgIn : ∀ j, α j → ℝ) (i : Fin n) (z : α i) :
    let _ : DecidablePred (· ∈ S) := Classical.decPred _
    let _ : DecidableEq (α i) := Classical.decEq _
    extrinsicLikelihood S msgIn i z =
      ∑ ω ∈ Finset.univ.filter (fun ω : ∀ j, α j ↦ ω ∈ S ∧ ω i = z),
        ∏ j ∈ Finset.univ.erase i, msgIn j (ω j) := by
  dsimp only
  rw [extrinsicLikelihood_def]
  dsimp only
  rw [Finset.sum_filter]

end NormalGraphExtrinsic

section ChannelLikelihoodsAndDecoding

/-- Initial likelihood message $P_{C_{1,j}}^{(\Sigma_1 \to K_1)}(c)$ under the Gaussian
interference approximation $X_{2,j} \sim \mathcal{N}(0, a P_2)$ (Section IV.B.2, eq. (31),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1027-1036`). -/
def gaussianApproxInitMsg (P₁ P₂ a y : ℝ) (c : ZMod 2) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * (1 + a * P₂))) *
    Real.exp (- (y - bpskMod P₁ c) ^ 2 / (2 * (1 + a * P₂)))

/-- Definitional unfolding of `gaussianApproxInitMsg`. -/
lemma gaussianApproxInitMsg_def (P₁ P₂ a y : ℝ) (c : ZMod 2) :
    gaussianApproxInitMsg P₁ P₂ a y c =
      (1 / Real.sqrt (2 * Real.pi * (1 + a * P₂))) *
        Real.exp (- (y - bpskMod P₁ c) ^ 2 / (2 * (1 + a * P₂))) := by rfl

/-- Exact identification of `gaussianApproxInitMsg` (eq. (31)) with Mathlib's Gaussian density
`ProbabilityTheory.gaussianPDFReal` of mean `bpskMod P₁ c` and variance `1 + a * P₂`. -/
theorem gaussianApproxInitMsg_eq_gaussianPDFReal {a P₂ : ℝ} (ha : 0 ≤ a) (hP₂ : 0 ≤ P₂)
    (P₁ y : ℝ) (c : ZMod 2) :
    gaussianApproxInitMsg P₁ P₂ a y c =
      gaussianPDFReal (bpskMod P₁ c) (NNReal.mk (1 + a * P₂) (by positivity)) y := by
  rw [gaussianApproxInitMsg_def, gaussianPDFReal_def]
  simp [one_div]

/-- Strict positivity of the Gaussian approximation initial message for `0 ≤ a` and `0 ≤ P₂`. -/
theorem gaussianApproxInitMsg_pos {a P₂ : ℝ} (ha : 0 ≤ a) (hP₂ : 0 ≤ P₂)
    (P₁ y : ℝ) (c : ZMod 2) :
    0 < gaussianApproxInitMsg P₁ P₂ a y c := by
  rw [gaussianApproxInitMsg_eq_gaussianPDFReal ha hP₂]
  refine gaussianPDFReal_pos _ _ _ ?_
  intro h
  have hpos : (0 : ℝ) < 1 + a * P₂ := by positivity
  have h0 : ((NNReal.mk (1 + a * P₂) (by positivity) : ℝ≥0) : ℝ) = (0 : ℝ≥0) :=
    congrArg NNReal.toReal h
  simp at h0
  linarith

/-- Law of the effective channel output $Y_1 = x_1(c) + X_2 + N_1$ when interference
$X_2 \sim \mathcal{N}(0, a P_2)$ and noise $N_1 \sim \mathcal{N}(0, 1)$ are independent
(justifying eq. (31)). -/
theorem law_gaussianApproxChannelOutput {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {a P₂ : ℝ} (ha : 0 ≤ a) (hP₂ : 0 ≤ P₂)
    (P₁ : ℝ) (c : ZMod 2) {X₂ N₁ : Ω → ℝ} (hIndep : IndepFun X₂ N₁ P)
    (hX₂ : HasLaw X₂ (gaussianReal 0 (NNReal.mk (a * P₂) (by positivity))) P)
    (hN₁ : HasLaw N₁ (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ bpskMod P₁ c + X₂ ω + N₁ ω)
      (gaussianReal (bpskMod P₁ c) (NNReal.mk (1 + a * P₂) (by positivity))) P := by
  have hSum : HasLaw (X₂ + N₁)
      (gaussianReal (0 + 0) (NNReal.mk (a * P₂) (by positivity) + 1)) P :=
    { aemeasurable := hX₂.aemeasurable.add hN₁.aemeasurable
      map_eq := gaussianReal_add_gaussianReal_of_indepFun hIndep hX₂ hN₁ }
  have hShift := gaussianReal_const_add hSum (bpskMod P₁ c)
  have hVar : NNReal.mk (a * P₂) (by positivity) + 1 =
      NNReal.mk (1 + a * P₂) (by positivity) := by
    ext
    simp [add_comm]
  have hFun : (fun ω ↦ bpskMod P₁ c + (X₂ + N₁) ω) =
      (fun ω ↦ bpskMod P₁ c + X₂ ω + N₁ ω) := by
    ext ω
    simp [add_assoc]
  rw [zero_add, zero_add, hVar, hFun] at hShift
  exact hShift

/-- Exact Gaussian convolution integral identity deriving eq. (31) from the densities of
$X_2 \sim \mathcal{N}(0, a P_2)$ and $N_1 \sim \mathcal{N}(0, 1)$ when $a P_2 > 0$. -/
theorem gaussianPDFReal_conv_eq_gaussianApproxInitMsg {a P₂ : ℝ} (ha : 0 < a) (hP₂ : 0 < P₂)
    (P₁ y : ℝ) (c : ZMod 2) :
    (∫ x₂ : ℝ, gaussianPDFReal 0 (NNReal.mk (a * P₂) (by positivity)) x₂ *
        gaussianPDFReal 0 1 (y - bpskMod P₁ c - x₂)) =
      gaussianApproxInitMsg P₁ P₂ a y c := by
  set v : ℝ := a * P₂
  have hv : 0 < v := mul_pos ha hP₂
  have h1v : 0 < 1 + v := by linarith
  set d : ℝ := y - bpskMod P₁ c
  set b : ℝ := (1 + v) / (2 * v)
  have hb : 0 < b := by positivity
  have hEq : ∀ x₂ : ℝ,
      gaussianPDFReal 0 (NNReal.mk v hv.le) x₂ * gaussianPDFReal 0 1 (d - x₂) =
        ((√(2 * π * v))⁻¹ * (√(2 * π))⁻¹ * Real.exp (- d ^ 2 / (2 * (1 + v)))) *
          Real.exp (- b * (x₂ - v / (1 + v) * d) ^ 2) := by
    intro x₂
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [NNReal.coe_mk, NNReal.coe_one, mul_one, sub_zero]
    have hExp : -x₂ ^ 2 / (2 * v) + -(d - x₂) ^ 2 / 2 =
        -d ^ 2 / (2 * (1 + v)) + -b * (x₂ - v / (1 + v) * d) ^ 2 := by
      dsimp [b]
      field_simp [hv.ne', h1v.ne']
      ring
    calc
      (√(2 * π * v))⁻¹ * Real.exp (-x₂ ^ 2 / (2 * v)) *
          ((√(2 * π))⁻¹ * Real.exp (-(d - x₂) ^ 2 / 2))
        = (√(2 * π * v))⁻¹ * (√(2 * π))⁻¹ *
            (Real.exp (-x₂ ^ 2 / (2 * v)) * Real.exp (-(d - x₂) ^ 2 / 2)) := by ring
      _ = (√(2 * π * v))⁻¹ * (√(2 * π))⁻¹ *
            Real.exp (-x₂ ^ 2 / (2 * v) + -(d - x₂) ^ 2 / 2) := by rw [← Real.exp_add]
      _ = (√(2 * π * v))⁻¹ * (√(2 * π))⁻¹ *
            Real.exp (-d ^ 2 / (2 * (1 + v)) + -b * (x₂ - v / (1 + v) * d) ^ 2) := by rw [hExp]
      _ = ((√(2 * π * v))⁻¹ * (√(2 * π))⁻¹ * Real.exp (-d ^ 2 / (2 * (1 + v)))) *
            Real.exp (-b * (x₂ - v / (1 + v) * d) ^ 2) := by rw [Real.exp_add]; ring
  have hInt :
      (∫ x₂ : ℝ, gaussianPDFReal 0 (NNReal.mk v hv.le) x₂ * gaussianPDFReal 0 1 (d - x₂)) =
      ((√(2 * π * v))⁻¹ * (√(2 * π))⁻¹ * Real.exp (-d ^ 2 / (2 * (1 + v)))) *
        √(π / b) := by
    simp_rw [hEq, integral_const_mul,
      integral_sub_right_eq_self (fun z ↦ Real.exp (-b * z ^ 2)), integral_gaussian b]
  have hNorm : (√(2 * π * v))⁻¹ * (√(2 * π))⁻¹ * √(π / b) = (√(2 * π * (1 + v)))⁻¹ := by
    have h1 : √(2 * π * v) = √(2 * π) * √v := by
      rw [show 2 * π * v = (2 * π) * v by ring, Real.sqrt_mul (by positivity)]
    have h2 : √(π / b) = √π * √(2 * v) / √(1 + v) := by
      dsimp [b]
      rw [div_div_eq_mul_div, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
    have h3 : √(2 * π * (1 + v)) = √(2 * π) * √(1 + v) := by
      rw [show 2 * π * (1 + v) = (2 * π) * (1 + v) by ring, Real.sqrt_mul (by positivity)]
    have h4 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
    have h5 : √(2 * v) = √2 * √v := Real.sqrt_mul (by norm_num) v
    rw [h1, h2, h3, h4, h5]
    have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2' : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hv' : √v ≠ 0 := Real.sqrt_ne_zero'.mpr hv
    have h1v' : √(1 + v) ≠ 0 := Real.sqrt_ne_zero'.mpr h1v
    field_simp [hpi, h2', hv', h1v']
  rw [hInt, gaussianApproxInitMsg_def, one_div]
  calc
    (√(2 * π * v))⁻¹ * (√(2 * π))⁻¹ * Real.exp (-d ^ 2 / (2 * (1 + v))) * √(π / b)
      = ((√(2 * π * v))⁻¹ * (√(2 * π))⁻¹ * √(π / b)) *
          Real.exp (-d ^ 2 / (2 * (1 + v))) := by ring
    _ = (√(2 * π * (1 + v)))⁻¹ * Real.exp (-d ^ 2 / (2 * (1 + v))) := by rw [hNorm]

/-- Initial likelihood message $P_{C_{1,j}}^{(\Sigma_1 \to K_1)}(c)$ when knowing the BPSK
signaling of the interference $X_{2,j} \in \{\pm\sqrt{P_2}\}$ (Section IV.B.3, eq. (34),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1128-1139`). -/
def bpskMixtureInitMsg (P₁ P₂ a y : ℝ) (c : ZMod 2) : ℝ :=
  (1 / 2) * (1 / Real.sqrt (2 * Real.pi)) *
      Real.exp (- (y - bpskMod P₁ c - Real.sqrt (a * P₂)) ^ 2 / 2) +
    (1 / 2) * (1 / Real.sqrt (2 * Real.pi)) *
      Real.exp (- (y - bpskMod P₁ c + Real.sqrt (a * P₂)) ^ 2 / 2)

/-- Definitional unfolding of `bpskMixtureInitMsg`. -/
lemma bpskMixtureInitMsg_def (P₁ P₂ a y : ℝ) (c : ZMod 2) :
    bpskMixtureInitMsg P₁ P₂ a y c =
      (1 / 2) * (1 / Real.sqrt (2 * Real.pi)) *
          Real.exp (- (y - bpskMod P₁ c - Real.sqrt (a * P₂)) ^ 2 / 2) +
        (1 / 2) * (1 / Real.sqrt (2 * Real.pi)) *
          Real.exp (- (y - bpskMod P₁ c + Real.sqrt (a * P₂)) ^ 2 / 2) := by rfl

/-- Exact equality between `bpskMixtureInitMsg` (eq. (34)) and the uniform two-point
Gaussian mixture over `c₂ : ZMod 2` for `0 ≤ a`. -/
theorem bpskMixtureInitMsg_eq_bernoulli_gaussianPDFReal {a : ℝ} (ha : 0 ≤ a)
    (P₁ P₂ y : ℝ) (c : ZMod 2) :
    bpskMixtureInitMsg P₁ P₂ a y c =
      (1 / 2) * ∑ c₂ : ZMod 2,
        gaussianPDFReal (bpskMod P₁ c + Real.sqrt a * bpskMod P₂ c₂) 1 y := by
  have hsum : (∑ c₂ : ZMod 2,
      gaussianPDFReal (bpskMod P₁ c + Real.sqrt a * bpskMod P₂ c₂) 1 y) =
      gaussianPDFReal (bpskMod P₁ c + Real.sqrt a * bpskMod P₂ 0) 1 y +
        gaussianPDFReal (bpskMod P₁ c + Real.sqrt a * bpskMod P₂ 1) 1 y := by
    change (∑ c₂ : Fin 2,
      gaussianPDFReal (bpskMod P₁ c + Real.sqrt a * bpskMod P₂ c₂) 1 y) = _
    rw [Fin.sum_univ_two]
    rfl
  rw [hsum, bpskMixtureInitMsg_def, gaussianPDFReal_def, gaussianPDFReal_def,
    bpskMod_zero, bpskMod_one, ← Real.sqrt_mul ha P₂]
  simp only [NNReal.coe_one, mul_one, one_div]
  have h1 : y - (bpskMod P₁ c + √(a * P₂)) = y - bpskMod P₁ c - √(a * P₂) := by ring
  have h2 : y - (bpskMod P₁ c + √a * -√P₂) = y - bpskMod P₁ c + √(a * P₂) := by
    rw [Real.sqrt_mul ha P₂]
    ring
  rw [h1, h2]
  ring

/-- Strict positivity of the BPSK mixture initial message. -/
theorem bpskMixtureInitMsg_pos (P₁ P₂ a y : ℝ) (c : ZMod 2) :
    0 < bpskMixtureInitMsg P₁ P₂ a y c := by
  rw [bpskMixtureInitMsg_def]
  positivity

end ChannelLikelihoodsAndDecoding

end

end Papers.arxiv_1310_1536
