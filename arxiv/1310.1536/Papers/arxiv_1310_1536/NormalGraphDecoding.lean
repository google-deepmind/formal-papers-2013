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

public import Papers.arxiv_1310_1536.GaussianInterferenceAndDecoding

/-!
# Normal-Graph Iterative Decoding Algorithms for the Symmetric GIFC

Formalizes Section IV.B.2–5 of Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, and Baoming Bai,
*"An Information-Spectrum Approach to the Capacity Region of the Interference Channel"*
(`arXiv:1310.1536v1`):

- Hard-decision rules for information bits and coded bits (eqs. (32), (33), (35)).
- Sum-product algorithm (SPA) check-to-variable and variable-to-check updates on binary parity-check
  matrices and BCJR forward-backward extrinsic message passing on the 4-state convolutional
  interference trellis $\mathcal{T}$ (Fig. 3, Fig. 7).
- Iterative decoding Algorithms 2–6 (`algGaussianDecode`, `algBPSKDecode`, `algBCJROnceDecode`,
  `algBCJRRepeatDecode`, `algWholeStructureDecode`) with zero-syndrome codeword soundness,
  iteration-budget monotonicity, structural reduction theorems, and non-vacuous decoding witnesses.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_1310_1536

section IterativeDecodingAlgorithms

/-- Hard-decision rule selecting `0` iff $P^{(\text{in})}(0)P^{(\text{ext})}(0) >
P^{(\text{in})}(1)P^{(\text{ext})}(1)$ and `1` otherwise (Section IV.B.2, IV.B.4,
eqs. (32), (33), (35),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1050-1072,1200-1210`). -/
def hardDecisionBit (pIn pExt : ZMod 2 → ℝ) : ZMod 2 :=
  if pIn 0 * pExt 0 > pIn 1 * pExt 1 then 0 else 1

/-- Definitional unfolding of `hardDecisionBit`. -/
lemma hardDecisionBit_def (pIn pExt : ZMod 2 → ℝ) :
    hardDecisionBit pIn pExt = if pIn 0 * pExt 0 > pIn 1 * pExt 1 then 0 else 1 := by rfl

/-- `hardDecisionBit` maximizes the product posterior $P^{(\text{in})}(z) P^{(\text{ext})}(z)$
over $z \in \mathbb{F}_2$. -/
theorem le_posterior_hardDecisionBit (pIn pExt : ZMod 2 → ℝ) (z : ZMod 2) :
    pIn z * pExt z ≤ pIn (hardDecisionBit pIn pExt) * pExt (hardDecisionBit pIn pExt) := by
  fin_cases z
  · change pIn 0 * pExt 0 ≤ pIn (hardDecisionBit pIn pExt) * pExt (hardDecisionBit pIn pExt)
    unfold hardDecisionBit
    split_ifs <;> linarith
  · change pIn 1 * pExt 1 ≤ pIn (hardDecisionBit pIn pExt) * pExt (hardDecisionBit pIn pExt)
    unfold hardDecisionBit
    split_ifs <;> linarith

/-- Single-parity-check extrinsic likelihood on row `r` of parity-check matrix `H` along
variable `j` given variable-to-check messages `q : Fin N → ZMod 2 → ℝ`. -/
def spcCheckToVar {R N : ℕ} (H : Matrix (Fin R) (Fin N) (ZMod 2))
    (q : Fin N → ZMod 2 → ℝ) (r : Fin R) (j : Fin N) (c : ZMod 2) : ℝ :=
  if H r j = 0 then 1 / 2
  else extrinsicLikelihood {w : Fin N → ZMod 2 | ∑ j' : Fin N, H r j' * w j' = 0} q j c

/-- Variable-to-check message in the sum-product algorithm (SPA) over `H`. -/
def spaVarToCheck {R N : ℕ} (pCh : Fin N → ZMod 2 → ℝ)
    (mu : Fin R → Fin N → ZMod 2 → ℝ) (j : Fin N) (r : Fin R) (c : ZMod 2) : ℝ :=
  pCh j c * ∏ r' ∈ Finset.univ.erase r, mu r' j c

/-- Normalized extrinsic variable PMF $P_{C_j}^{(K \to \text{ext})}(c) \propto \prod_r
\mu_{r \to j}(c)$ produced by SPA over `H` (Section IV.B.1). -/
def spaExtrinsicVar {R N : ℕ} (mu : Fin R → Fin N → ZMod 2 → ℝ)
    (j : Fin N) (c : ZMod 2) : ℝ :=
  let w0 := ∏ r : Fin R, mu r j 0
  let w1 := ∏ r : Fin R, mu r j 1
  if w0 + w1 = 0 then 1 / 2 else (∏ r : Fin R, mu r j c) / (w0 + w1)

/-- When a parity-check matrix has `0` rows (`R = 0`), `spaExtrinsicVar` equals the uniform
PMF `1 / 2`. -/
@[simp] theorem spaExtrinsicVar_zero_rows {N : ℕ}
    (mu : Fin 0 → Fin N → ZMod 2 → ℝ) (j : Fin N) (c : ZMod 2) :
    spaExtrinsicVar mu j c = 1 / 2 := by
  simp only [spaExtrinsicVar, Finset.univ_eq_empty, Finset.prod_empty]
  norm_num

/-- One full SPA message-passing update on parity-check matrix `H` with channel/prior messages
`pCh` and current check-to-variable messages `mu`, returning updated check-to-variable messages
and extrinsic variable messages. -/
def spaIterationStep {R N : ℕ} (H : Matrix (Fin R) (Fin N) (ZMod 2))
    (pCh : Fin N → ZMod 2 → ℝ) (mu : Fin R → Fin N → ZMod 2 → ℝ) :
    (Fin R → Fin N → ZMod 2 → ℝ) × (Fin N → ZMod 2 → ℝ) :=
  let mu' : Fin R → Fin N → ZMod 2 → ℝ := fun r j c ↦
    spcCheckToVar H (fun j' ↦ spaVarToCheck pCh mu j' r) r j c
  (mu', spaExtrinsicVar mu')

/-- Extrinsic information-bit message $P_{U_i}^{(K_1 \to |)}(u)$ from systematic Kite code $K_1$
along systematic coordinate map `sysIdx : Fin L₁ → Fin N`. -/
def spaExtrinsicInfo {L₁ N : ℕ} (sysIdx : Fin L₁ → Fin N)
    (pCh pExtC : Fin N → ZMod 2 → ℝ) (i : Fin L₁) (u : ZMod 2) : ℝ :=
  pCh (sysIdx i) u * pExtC (sysIdx i) u

/-- Branch transition likelihood on section `k` of the 4-state convolutional interference trellis
$\mathcal{T}$ (Fig. 3, Section IV.B.4–5) for left state `s⁻`, Sender 2 input `v₂`, and Sender 1
coded bit pair `(c₁₀, c₁₁)`. -/
def bcjrTrellisBranchLik {N' : ℕ} (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ)
    (k : Fin N') (sMinus : ZMod 2 × ZMod 2) (v₂ c₁₀ c₁₁ : ZMod 2) : ℝ :=
  let c₂ := (ccGeneratorStep sMinus v₂).1
  gaussianPDFReal 0 1
      (y₁ ⟨2 * k.1, by omega⟩ - bpskMod P₁ c₁₀ - Real.sqrt a * bpskMod P₂ c₂.1) *
    gaussianPDFReal 0 1
      (y₁ ⟨2 * k.1 + 1, by omega⟩ - bpskMod P₁ c₁₁ - Real.sqrt a * bpskMod P₂ c₂.2)

/-- Forward state metric recursion $\alpha_k(s)$ on the 4-state trellis $\mathcal{T}$ starting
from $\alpha_0((0, 0)) = 1$. -/
def bcjrForwardAlpha {N' : ℕ} (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ)
    (pC₁ : Fin (2 * N') → ZMod 2 → ℝ) (pV₂ : Fin N' → ZMod 2 → ℝ) :
    (k : ℕ) → k ≤ N' → (ZMod 2 × ZMod 2) → ℝ
  | 0, _, s => if s = (0, 0) then 1 else 0
  | k + 1, hk, sPlus =>
    let kFin : Fin N' := ⟨k, by omega⟩
    ∑ sMinus : ZMod 2 × ZMod 2, ∑ v₂ : ZMod 2, ∑ c₁₀ : ZMod 2, ∑ c₁₁ : ZMod 2,
      if (v₂, sMinus.1) = sPlus then
        bcjrForwardAlpha P₁ P₂ a y₁ pC₁ pV₂ k (by omega) sMinus *
          bcjrTrellisBranchLik P₁ P₂ a y₁ kFin sMinus v₂ c₁₀ c₁₁ *
          pV₂ kFin v₂ * pC₁ ⟨2 * k, by omega⟩ c₁₀ * pC₁ ⟨2 * k + 1, by omega⟩ c₁₁
      else 0

/-- Backward state metric recursion $\beta_{N' - m}(s)$ on the 4-state trellis $\mathcal{T}$
starting from $\beta_{N'}(s) = 1$. -/
def bcjrBackwardBetaAux {N' : ℕ} (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ)
    (pC₁ : Fin (2 * N') → ZMod 2 → ℝ) (pV₂ : Fin N' → ZMod 2 → ℝ) :
    (rem : ℕ) → rem ≤ N' → (ZMod 2 × ZMod 2) → ℝ
  | 0, _, _ => 1
  | rem + 1, hrem, sMinus =>
    let k : ℕ := N' - (rem + 1)
    let kFin : Fin N' := ⟨k, by omega⟩
    ∑ v₂ : ZMod 2, ∑ c₁₀ : ZMod 2, ∑ c₁₁ : ZMod 2,
      bcjrTrellisBranchLik P₁ P₂ a y₁ kFin sMinus v₂ c₁₀ c₁₁ *
        pV₂ kFin v₂ * pC₁ ⟨2 * k, by omega⟩ c₁₀ * pC₁ ⟨2 * k + 1, by omega⟩ c₁₁ *
        bcjrBackwardBetaAux P₁ P₂ a y₁ pC₁ pV₂ rem (by omega) (v₂, sMinus.1)

/-- Backward state metric $\beta_k(s)$ at section boundary `k ≤ N'`. -/
def bcjrBackwardBeta {N' : ℕ} (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ)
    (pC₁ : Fin (2 * N') → ZMod 2 → ℝ) (pV₂ : Fin N' → ZMod 2 → ℝ)
    (k : ℕ) (hk : k ≤ N') (s : ZMod 2 × ZMod 2) : ℝ :=
  bcjrBackwardBetaAux P₁ P₂ a y₁ pC₁ pV₂ (N' - k) (by omega) s

/-- Extrinsic BCJR message processor on trellis vertex $T_1$ (Section IV.B.4–5, Algorithms 4–6),
returning $(P_{C_1}^{(T_1 \to K_1)}, P_{V_2}^{(T_1 \to K_2)})$. -/
def bcjrTrellisExtrinsic {N' : ℕ} (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ)
    (pC₁ : Fin (2 * N') → ZMod 2 → ℝ) (pV₂ : Fin N' → ZMod 2 → ℝ) :
    (Fin (2 * N') → ZMod 2 → ℝ) × (Fin N' → ZMod 2 → ℝ) :=
  let alpha := bcjrForwardAlpha P₁ P₂ a y₁ pC₁ pV₂
  let beta := bcjrBackwardBeta P₁ P₂ a y₁ pC₁ pV₂
  let pC₁Out : Fin (2 * N') → ZMod 2 → ℝ := fun j c ↦
    let k : ℕ := j.1 / 2
    have hk : k < N' := by omega
    let kFin : Fin N' := ⟨k, hk⟩
    if j.1 % 2 = 0 then
      ∑ sMinus : ZMod 2 × ZMod 2, ∑ v₂ : ZMod 2, ∑ c₁₁ : ZMod 2,
        alpha k (by omega) sMinus *
          bcjrTrellisBranchLik P₁ P₂ a y₁ kFin sMinus v₂ c c₁₁ *
          pV₂ kFin v₂ * pC₁ ⟨2 * k + 1, by omega⟩ c₁₁ *
          beta (k + 1) (by omega) (v₂, sMinus.1)
    else
      ∑ sMinus : ZMod 2 × ZMod 2, ∑ v₂ : ZMod 2, ∑ c₁₀ : ZMod 2,
        alpha k (by omega) sMinus *
          bcjrTrellisBranchLik P₁ P₂ a y₁ kFin sMinus v₂ c₁₀ c *
          pV₂ kFin v₂ * pC₁ ⟨2 * k, by omega⟩ c₁₀ *
          beta (k + 1) (by omega) (v₂, sMinus.1)
  let pV₂Out : Fin N' → ZMod 2 → ℝ := fun kFin v ↦
    ∑ sMinus : ZMod 2 × ZMod 2, ∑ c₁₀ : ZMod 2, ∑ c₁₁ : ZMod 2,
      alpha kFin.1 (by omega) sMinus *
        bcjrTrellisBranchLik P₁ P₂ a y₁ kFin sMinus v c₁₀ c₁₁ *
        pC₁ ⟨2 * kFin.1, by omega⟩ c₁₀ * pC₁ ⟨2 * kFin.1 + 1, by omega⟩ c₁₁ *
        beta (kFin.1 + 1) (by omega) (v, sMinus.1)
  (pC₁Out, pV₂Out)

private def iterDecodeLoop {State : Type*} {L₁ N R₁ : ℕ}
    (step : State → State × (Fin L₁ → ZMod 2) × (Fin N → ZMod 2))
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) :
    ℕ → State → Option ((Fin L₁ → ZMod 2) × (Fin N → ZMod 2))
  | 0, _ => none
  | J + 1, st =>
    let res := step st
    if syndrome H₁ res.2.2 = 0 then some res.2 else iterDecodeLoop step H₁ J res.1

private theorem iterDecodeLoop_sound {State : Type*} {L₁ N R₁ : ℕ}
    (step : State → State × (Fin L₁ → ZMod 2) × (Fin N → ZMod 2))
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2))
    (J : ℕ) (st : State) {uHat : Fin L₁ → ZMod 2} {cHat : Fin N → ZMod 2}
    (h : iterDecodeLoop step H₁ J st = some (uHat, cHat)) :
    syndrome H₁ cHat = 0 := by
  induction J generalizing st with
  | zero => simp [iterDecodeLoop] at h
  | succ J ih =>
    simp only [iterDecodeLoop] at h
    rcases hst : step st with ⟨st', uHat', cHat'⟩
    rw [hst] at h
    dsimp only at h
    split_ifs at h with hsyn
    · cases h
      exact hsyn
    · exact ih st' h

private theorem iterDecodeLoop_mono {State : Type*} {L₁ N R₁ : ℕ}
    (step : State → State × (Fin L₁ → ZMod 2) × (Fin N → ZMod 2))
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2))
    {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) (st : State)
    {out : (Fin L₁ → ZMod 2) × (Fin N → ZMod 2)}
    (h : iterDecodeLoop step H₁ J₁ st = some out) :
    iterDecodeLoop step H₁ J₂ st = some out := by
  induction J₁ generalizing J₂ st with
  | zero => simp [iterDecodeLoop] at h
  | succ J₁ ih =>
    cases J₂ with
    | zero => omega
    | succ J₂ =>
      simp only [iterDecodeLoop] at h ⊢
      rcases hst : step st with ⟨st', uHat', cHat'⟩
      rw [hst] at h
      dsimp only at h ⊢
      split_ifs at h ⊢ with hsyn
      · exact h
      · exact ih (Nat.le_of_succ_le_succ hJ) st' h

private def spaHardDecisionStep {L₁ R₁ N : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) (sysIdx : Fin L₁ → Fin N)
    (pU₁Init : Fin L₁ → ZMod 2 → ℝ) (pC₁Ch : Fin N → ZMod 2 → ℝ)
    (mu₁ : Fin R₁ → Fin N → ZMod 2 → ℝ) :
    (Fin R₁ → Fin N → ZMod 2 → ℝ) × (Fin N → ZMod 2 → ℝ) ×
      (Fin L₁ → ZMod 2) × (Fin N → ZMod 2) :=
  let spaRes := spaIterationStep H₁ pC₁Ch mu₁
  let pU₁Ext := spaExtrinsicInfo sysIdx pC₁Ch spaRes.2
  let uHat : Fin L₁ → ZMod 2 := fun i ↦ hardDecisionBit (pU₁Init i) (pU₁Ext i)
  let cHat : Fin N → ZMod 2 := fun j ↦ hardDecisionBit (pC₁Ch j) (spaRes.2 j)
  (spaRes.1, spaRes.2, uHat, cHat)

/-- **Algorithm 2** (`"knowing only the power of the interference"`, Section IV.B.2,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1089-1121`):
SPA iterative decoder initialized with Gaussian interference approximation
messages `gaussianApproxInitMsg` (eq. (31)). Returns `some (uHat₁, cHat₁)` upon achieving zero
syndrome within `J` iterations, and `none` on decoding failure. -/
def algGaussianDecode {L₁ R₁ N : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) (sysIdx : Fin L₁ → Fin N)
    (P₁ P₂ a : ℝ) (y₁ : Fin N → ℝ) (J : ℕ) :
    Option ((Fin L₁ → ZMod 2) × (Fin N → ZMod 2)) :=
  let pU₁Init : Fin L₁ → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let pC₁Init : Fin N → ZMod 2 → ℝ := fun j c ↦ gaussianApproxInitMsg P₁ P₂ a (y₁ j) c
  let mu₀ : Fin R₁ → Fin N → ZMod 2 → ℝ := fun _ _ _ ↦ 1 / 2
  iterDecodeLoop
    (fun mu ↦
      let r := spaHardDecisionStep H₁ sysIdx pU₁Init pC₁Init mu
      (r.1, r.2.2.1, r.2.2.2))
    H₁ J mu₀

/-- **Algorithm 3** (`"knowing the signaling of the interference"`, Section IV.B.3,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1141-1172`):
SPA iterative decoder initialized with BPSK mixture messages
`bpskMixtureInitMsg` (eq. (34)). -/
def algBPSKDecode {L₁ R₁ N : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) (sysIdx : Fin L₁ → Fin N)
    (P₁ P₂ a : ℝ) (y₁ : Fin N → ℝ) (J : ℕ) :
    Option ((Fin L₁ → ZMod 2) × (Fin N → ZMod 2)) :=
  let pU₁Init : Fin L₁ → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let pC₁Init : Fin N → ZMod 2 → ℝ := fun j c ↦ bpskMixtureInitMsg P₁ P₂ a (y₁ j) c
  let mu₀ : Fin R₁ → Fin N → ZMod 2 → ℝ := fun _ _ _ ↦ 1 / 2
  iterDecodeLoop
    (fun mu ↦
      let r := spaHardDecisionStep H₁ sysIdx pU₁Init pC₁Init mu
      (r.1, r.2.2.1, r.2.2.2))
    H₁ J mu₀

/-- **Algorithm 4** (`"BCJR-once"`, Section IV.B.4,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1214-1250`):
runs BCJR once on the 4-state convolutional interference trellis $\mathcal{T}$ with uniform
priors, followed by `J` SPA iterations on $K_1$. -/
def algBCJROnceDecode {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)) (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) (J : ℕ) :
    Option ((Fin L₁ → ZMod 2) × (Fin (2 * N') → ZMod 2)) :=
  let pU₁Init : Fin L₁ → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let unifC : Fin (2 * N') → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let unifV : Fin N' → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let pC₁T₁ := (bcjrTrellisExtrinsic P₁ P₂ a y₁ unifC unifV).1
  let mu₀ : Fin R₁ → Fin (2 * N') → ZMod 2 → ℝ := fun _ _ _ ↦ 1 / 2
  iterDecodeLoop
    (fun mu ↦
      let r := spaHardDecisionStep H₁ sysIdx pU₁Init pC₁T₁ mu
      (r.1, r.2.2.1, r.2.2.2))
    H₁ J mu₀

/-- **Algorithm 5** (`"BCJR-repeat"`, Section IV.B.4,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1252-1289`):
alternates BCJR updates on $\mathcal{T}$ (with uniform $V_2$ prior) and SPA updates on $K_1$ at
every iteration. -/
def algBCJRRepeatDecode {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)) (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) (J : ℕ) :
    Option ((Fin L₁ → ZMod 2) × (Fin (2 * N') → ZMod 2)) :=
  let pU₁Init : Fin L₁ → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let unifV : Fin N' → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let st₀ : (Fin R₁ → Fin (2 * N') → ZMod 2 → ℝ) × (Fin (2 * N') → ZMod 2 → ℝ) :=
    (fun _ _ _ ↦ 1 / 2, fun _ _ ↦ 1 / 2)
  iterDecodeLoop
    (fun st ↦
      let pC₁T₁ := (bcjrTrellisExtrinsic P₁ P₂ a y₁ st.2 unifV).1
      let r := spaHardDecisionStep H₁ sysIdx pU₁Init pC₁T₁ st.1
      ((r.1, r.2.1), r.2.2.1, r.2.2.2))
    H₁ J st₀

/-- **Algorithm 6** (`"knowing the whole structure"`, Section IV.B.5,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1302-1345`):
jointly iterates BCJR on $\mathcal{T}$, SPA on $K_1$, and SPA on $K_2$ (with parity-check matrix
$\mathbf{H}_2$). -/
def algWholeStructureDecode {L₁ R₁ R₂ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2))
    (H₂ : Matrix (Fin R₂) (Fin N') (ZMod 2))
    (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) (J : ℕ) :
    Option ((Fin L₁ → ZMod 2) × (Fin (2 * N') → ZMod 2)) :=
  let pU₁Init : Fin L₁ → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let st₀ : (Fin R₁ → Fin (2 * N') → ZMod 2 → ℝ) ×
      (Fin R₂ → Fin N' → ZMod 2 → ℝ) ×
      (Fin (2 * N') → ZMod 2 → ℝ) ×
      (Fin N' → ZMod 2 → ℝ) :=
    (fun _ _ _ ↦ 1 / 2, fun _ _ _ ↦ 1 / 2, fun _ _ ↦ 1 / 2, fun _ _ ↦ 1 / 2)
  iterDecodeLoop
    (fun st ↦
      let bcjrRes := bcjrTrellisExtrinsic P₁ P₂ a y₁ st.2.2.1 st.2.2.2
      let r₁ := spaHardDecisionStep H₁ sysIdx pU₁Init bcjrRes.1 st.1
      let r₂ := spaIterationStep H₂ bcjrRes.2 st.2.1
      ((r₁.1, r₂.1, r₁.2.1, r₂.2), r₁.2.2.1, r₁.2.2.2))
    H₁ J st₀

/-- **Zero-syndrome codeword soundness for Algorithm 2 (`algGaussianDecode`)**: any successful
output `some (uHat₁, cHat₁)` satisfies $\hat{\mathbf{c}}_1 \mathbf{H}_1^T = \mathbf{0}$ and
hence belongs to `parityCheckCode H₁ : TauCeti.LinearCode (ZMod 2) (Fin N)`. -/
theorem algGaussianDecode_sound {L₁ R₁ N : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) (sysIdx : Fin L₁ → Fin N)
    (P₁ P₂ a : ℝ) (y₁ : Fin N → ℝ) (J : ℕ)
    {uHat₁ : Fin L₁ → ZMod 2} {cHat₁ : Fin N → ZMod 2}
    (h : algGaussianDecode H₁ sysIdx P₁ P₂ a y₁ J = some (uHat₁, cHat₁)) :
    syndrome H₁ cHat₁ = 0 ∧ cHat₁ ∈ parityCheckCode H₁ := by
  have hs := iterDecodeLoop_sound _ H₁ J _ h
  exact ⟨hs, (mem_parityCheckCode_iff H₁ cHat₁).mpr hs⟩

/-- Zero-syndrome codeword soundness for Algorithm 3 (`algBPSKDecode`). -/
theorem algBPSKDecode_sound {L₁ R₁ N : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) (sysIdx : Fin L₁ → Fin N)
    (P₁ P₂ a : ℝ) (y₁ : Fin N → ℝ) (J : ℕ)
    {uHat₁ : Fin L₁ → ZMod 2} {cHat₁ : Fin N → ZMod 2}
    (h : algBPSKDecode H₁ sysIdx P₁ P₂ a y₁ J = some (uHat₁, cHat₁)) :
    syndrome H₁ cHat₁ = 0 ∧ cHat₁ ∈ parityCheckCode H₁ := by
  have hs := iterDecodeLoop_sound _ H₁ J _ h
  exact ⟨hs, (mem_parityCheckCode_iff H₁ cHat₁).mpr hs⟩

/-- Zero-syndrome codeword soundness for Algorithm 4 (`algBCJROnceDecode`). -/
theorem algBCJROnceDecode_sound {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)) (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) (J : ℕ)
    {uHat₁ : Fin L₁ → ZMod 2} {cHat₁ : Fin (2 * N') → ZMod 2}
    (h : algBCJROnceDecode H₁ sysIdx P₁ P₂ a y₁ J = some (uHat₁, cHat₁)) :
    syndrome H₁ cHat₁ = 0 ∧ cHat₁ ∈ parityCheckCode H₁ := by
  have hs := iterDecodeLoop_sound _ H₁ J _ h
  exact ⟨hs, (mem_parityCheckCode_iff H₁ cHat₁).mpr hs⟩

/-- Zero-syndrome codeword soundness for Algorithm 5 (`algBCJRRepeatDecode`). -/
theorem algBCJRRepeatDecode_sound {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)) (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) (J : ℕ)
    {uHat₁ : Fin L₁ → ZMod 2} {cHat₁ : Fin (2 * N') → ZMod 2}
    (h : algBCJRRepeatDecode H₁ sysIdx P₁ P₂ a y₁ J = some (uHat₁, cHat₁)) :
    syndrome H₁ cHat₁ = 0 ∧ cHat₁ ∈ parityCheckCode H₁ := by
  have hs := iterDecodeLoop_sound _ H₁ J _ h
  exact ⟨hs, (mem_parityCheckCode_iff H₁ cHat₁).mpr hs⟩

/-- Zero-syndrome codeword soundness for Algorithm 6 (`algWholeStructureDecode`). -/
theorem algWholeStructureDecode_sound {L₁ R₁ R₂ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2))
    (H₂ : Matrix (Fin R₂) (Fin N') (ZMod 2))
    (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) (J : ℕ)
    {uHat₁ : Fin L₁ → ZMod 2} {cHat₁ : Fin (2 * N') → ZMod 2}
    (h : algWholeStructureDecode H₁ H₂ sysIdx P₁ P₂ a y₁ J = some (uHat₁, cHat₁)) :
    syndrome H₁ cHat₁ = 0 ∧ cHat₁ ∈ parityCheckCode H₁ := by
  have hs := iterDecodeLoop_sound _ H₁ J _ h
  exact ⟨hs, (mem_parityCheckCode_iff H₁ cHat₁).mpr hs⟩

/-- Iteration budget monotonicity across Algorithms 2–6: increasing `J₁ ≤ J₂` preserves any
decoded output. -/
theorem algGaussianDecode_mono {L₁ R₁ N : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) (sysIdx : Fin L₁ → Fin N)
    (P₁ P₂ a : ℝ) (y₁ : Fin N → ℝ) {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂)
    {out : (Fin L₁ → ZMod 2) × (Fin N → ZMod 2)}
    (h : algGaussianDecode H₁ sysIdx P₁ P₂ a y₁ J₁ = some out) :
    algGaussianDecode H₁ sysIdx P₁ P₂ a y₁ J₂ = some out :=
  iterDecodeLoop_mono _ H₁ hJ _ h

/-- Iteration budget monotonicity for Algorithm 3 (`algBPSKDecode`). -/
theorem algBPSKDecode_mono {L₁ R₁ N : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) (sysIdx : Fin L₁ → Fin N)
    (P₁ P₂ a : ℝ) (y₁ : Fin N → ℝ) {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂)
    {out : (Fin L₁ → ZMod 2) × (Fin N → ZMod 2)}
    (h : algBPSKDecode H₁ sysIdx P₁ P₂ a y₁ J₁ = some out) :
    algBPSKDecode H₁ sysIdx P₁ P₂ a y₁ J₂ = some out :=
  iterDecodeLoop_mono _ H₁ hJ _ h

/-- Iteration budget monotonicity for Algorithm 4 (`algBCJROnceDecode`). -/
theorem algBCJROnceDecode_mono {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)) (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂)
    {out : (Fin L₁ → ZMod 2) × (Fin (2 * N') → ZMod 2)}
    (h : algBCJROnceDecode H₁ sysIdx P₁ P₂ a y₁ J₁ = some out) :
    algBCJROnceDecode H₁ sysIdx P₁ P₂ a y₁ J₂ = some out :=
  iterDecodeLoop_mono _ H₁ hJ _ h

/-- Iteration budget monotonicity for Algorithm 5 (`algBCJRRepeatDecode`). -/
theorem algBCJRRepeatDecode_mono {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)) (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂)
    {out : (Fin L₁ → ZMod 2) × (Fin (2 * N') → ZMod 2)}
    (h : algBCJRRepeatDecode H₁ sysIdx P₁ P₂ a y₁ J₁ = some out) :
    algBCJRRepeatDecode H₁ sysIdx P₁ P₂ a y₁ J₂ = some out :=
  iterDecodeLoop_mono _ H₁ hJ _ h

/-- Iteration budget monotonicity for Algorithm 6 (`algWholeStructureDecode`). -/
theorem algWholeStructureDecode_mono {L₁ R₁ R₂ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2))
    (H₂ : Matrix (Fin R₂) (Fin N') (ZMod 2))
    (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂)
    {out : (Fin L₁ → ZMod 2) × (Fin (2 * N') → ZMod 2)}
    (h : algWholeStructureDecode H₁ H₂ sysIdx P₁ P₂ a y₁ J₁ = some out) :
    algWholeStructureDecode H₁ H₂ sysIdx P₁ P₂ a y₁ J₂ = some out :=
  iterDecodeLoop_mono _ H₁ hJ _ h

/-- At `J = 0` (`j = 1 > J`), Algorithm 2 immediately returns `none`. -/
@[simp] theorem algGaussianDecode_zero {L₁ R₁ N : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) (sysIdx : Fin L₁ → Fin N)
    (P₁ P₂ a : ℝ) (y₁ : Fin N → ℝ) :
    algGaussianDecode H₁ sysIdx P₁ P₂ a y₁ 0 = none := by
  simp [algGaussianDecode, iterDecodeLoop]

/-- At `J = 0` (`j = 1 > J`), Algorithm 3 immediately returns `none`. -/
@[simp] theorem algBPSKDecode_zero {L₁ R₁ N : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin N) (ZMod 2)) (sysIdx : Fin L₁ → Fin N)
    (P₁ P₂ a : ℝ) (y₁ : Fin N → ℝ) :
    algBPSKDecode H₁ sysIdx P₁ P₂ a y₁ 0 = none := by
  simp [algBPSKDecode, iterDecodeLoop]

/-- At `J = 0` (`j = 1 > J`), Algorithm 4 immediately returns `none`. -/
@[simp] theorem algBCJROnceDecode_zero {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)) (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) :
    algBCJROnceDecode H₁ sysIdx P₁ P₂ a y₁ 0 = none := by
  simp [algBCJROnceDecode, iterDecodeLoop]

/-- At `J = 0` (`j = 1 > J`), Algorithm 5 immediately returns `none`. -/
@[simp] theorem algBCJRRepeatDecode_zero {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)) (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) :
    algBCJRRepeatDecode H₁ sysIdx P₁ P₂ a y₁ 0 = none := by
  simp [algBCJRRepeatDecode, iterDecodeLoop]

/-- At `J = 0` (`j = 1 > J`), Algorithm 6 immediately returns `none`. -/
@[simp] theorem algWholeStructureDecode_zero {L₁ R₁ R₂ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2))
    (H₂ : Matrix (Fin R₂) (Fin N') (ZMod 2))
    (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) :
    algWholeStructureDecode H₁ H₂ sysIdx P₁ P₂ a y₁ 0 = none := by
  simp [algWholeStructureDecode, iterDecodeLoop]

/-- At `J = 1`, `BCJR-once` (Algorithm 4) and `BCJR-repeat` (Algorithm 5) coincide identically. -/
theorem algBCJROnceDecode_eq_algBCJRRepeatDecode_one {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2)) (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) :
    algBCJROnceDecode H₁ sysIdx P₁ P₂ a y₁ 1 =
      algBCJRRepeatDecode H₁ sysIdx P₁ P₂ a y₁ 1 := by
  simp [algBCJROnceDecode, algBCJRRepeatDecode, iterDecodeLoop]

/-- When Sender 2's outer code $K_2$ has no active parity checks (`R₂ = 0`),
`algWholeStructureDecode` (Algorithm 6) reduces identically to `algBCJRRepeatDecode`
(Algorithm 5) for every `J : ℕ`. -/
theorem algWholeStructureDecode_eq_algBCJRRepeatDecode_of_zero_checks {L₁ R₁ N' : ℕ}
    (H₁ : Matrix (Fin R₁) (Fin (2 * N')) (ZMod 2))
    (H₂ : Matrix (Fin 0) (Fin N') (ZMod 2))
    (sysIdx : Fin L₁ → Fin (2 * N'))
    (P₁ P₂ a : ℝ) (y₁ : Fin (2 * N') → ℝ) (J : ℕ) :
    algWholeStructureDecode H₁ H₂ sysIdx P₁ P₂ a y₁ J =
      algBCJRRepeatDecode H₁ sysIdx P₁ P₂ a y₁ J := by
  have hgen : ∀ (m : ℕ)
      (mu₁ : Fin R₁ → Fin (2 * N') → ZMod 2 → ℝ)
      (mu₂ : Fin 0 → Fin N' → ZMod 2 → ℝ)
      (pC₁ : Fin (2 * N') → ZMod 2 → ℝ),
      iterDecodeLoop
        (fun st ↦
          let bcjrRes := bcjrTrellisExtrinsic P₁ P₂ a y₁ st.2.2.1 st.2.2.2
          let r₁ := spaHardDecisionStep H₁ sysIdx (fun _ _ ↦ 1 / 2) bcjrRes.1 st.1
          let r₂ := spaIterationStep H₂ bcjrRes.2 st.2.1
          ((r₁.1, r₂.1, r₁.2.1, r₂.2), r₁.2.2.1, r₁.2.2.2))
        H₁ m (mu₁, mu₂, pC₁, fun _ _ ↦ 1 / 2) =
      iterDecodeLoop
        (fun st ↦
          let pC₁T₁ := (bcjrTrellisExtrinsic P₁ P₂ a y₁ st.2 (fun _ _ ↦ 1 / 2)).1
          let r := spaHardDecisionStep H₁ sysIdx (fun _ _ ↦ 1 / 2) pC₁T₁ st.1
          ((r.1, r.2.1), r.2.2.1, r.2.2.2))
        H₁ m (mu₁, pC₁) := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro mu₁ mu₂ pC₁
      have hpV₂ : (spaIterationStep H₂
          (bcjrTrellisExtrinsic P₁ P₂ a y₁ pC₁ (fun _ _ ↦ 1 / 2)).2 mu₂).2 =
          fun _ _ ↦ 1 / 2 := by
        ext k v
        simp [spaIterationStep]
      simp only [iterDecodeLoop]
      rw [hpV₂]
      split_ifs with hsyn
      · rfl
      · exact ih _ _ _
  exact hgen J _ _ _

/-- Non-vacuity witness instantiating `StructuredGIFCCodingScheme` with a nontrivial
rate-$1/2$ repetition outer code $H_1 = [1\;\; 1]$ for Sender 1 concatenated with Sender 2's
rate-$1/2$ convolutional encoder $G(D) = [1 + D + D^2,\; 1 + D^2]$. -/
theorem exists_nonempty_structuredGIFCCodingScheme :
    Nonempty (StructuredGIFCCodingScheme 1 1 1 0 1) := by
  let H₁ : Matrix (Fin 1) (Fin 2) (ZMod 2) := fun _ _ ↦ 1
  let H₂ : Matrix (Fin 0) (Fin 1) (ZMod 2) := fun r ↦ Fin.elim0 r
  let enc₁ : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun u _ ↦ u 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨⟨H₁, H₂, enc₁, LinearMap.id, ?_, ?_⟩⟩
  · intro u₁
    rw [mem_parityCheckCode_iff, syndrome_eq_mulVec]
    ext r
    simp only [Matrix.mulVec, dotProduct, H₁, enc₁,
      LinearMap.coe_mk, AddHom.coe_mk, one_mul, Pi.zero_apply]
    generalize u₁ 0 = x
    fin_cases x <;> decide
  · intro u₂
    rw [mem_parityCheckCode_iff]
    ext r
    exact Fin.elim0 r

/-- Nontrivial witness instantiating `StructuredGIFCCodingScheme 2 1 1 1 2` with nonzero
parity-check matrices $\mathbf{H}_1 = [1\;\; 1\;\; 1\;\; 1]$ and
$\mathbf{H}_2 = [1\;\; 1]$ and injective systematic encoders for both users. -/
theorem nonvacuity_structuredGIFCCodingScheme_nontrivial :
    ∃ S : StructuredGIFCCodingScheme 2 1 1 1 2,
      S.H₁ ≠ 0 ∧ S.H₂ ≠ 0 ∧
      Function.Injective S.encode₁ ∧ Function.Injective S.encode₂ := by
  let H₁ : Matrix (Fin 1) (Fin 4) (ZMod 2) := fun _ _ ↦ 1
  let H₂ : Matrix (Fin 1) (Fin 2) (ZMod 2) := fun _ _ ↦ 1
  let enc₁ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun u j ↦ if hj : j.1 < 2 then u ⟨j.1, hj⟩ else u ⟨j.1 - 2, by omega⟩
      map_add' := fun u v ↦ by
        ext j
        by_cases hj : j.1 < 2 <;> simp only [hj, ↓reduceDIte, Pi.add_apply]
      map_smul' := fun a u ↦ by
        ext j
        by_cases hj : j.1 < 2 <;>
          simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  let enc₂ : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun u _ ↦ u 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let S : StructuredGIFCCodingScheme 2 1 1 1 2 :=
    { H₁ := H₁
      H₂ := H₂
      encKite₁ := enc₁
      encKite₂ := enc₂
      encKite₁_mem_code := fun u₁ ↦ by
        rw [mem_parityCheckCode_iff, syndrome_eq_mulVec]
        ext r
        change (H₁.mulVec (enc₁ u₁)) r = 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, H₁, enc₁,
          LinearMap.coe_mk, AddHom.coe_mk]
        have h2 : ¬ ((2 : Fin 4).1 < 2) := by decide
        have h3 : ¬ ((3 : Fin 4).1 < 2) := by decide
        have h0 : (0 : ℕ) < 2 := by decide
        have h1 : (1 : ℕ) < 2 := by decide
        have h20 : (⟨(2 : Fin 4).1 - 2, by omega⟩ : Fin 2) = 0 := rfl
        have h31 : (⟨(3 : Fin 4).1 - 2, by omega⟩ : Fin 2) = 1 := rfl
        simp only [h2, h3, ↓reduceDIte, h20, h31, Fin.val_zero, Fin.val_one, h0, h1,
          Fin.mk_zero, Fin.mk_one, one_mul]
        generalize u₁ 0 = a
        generalize u₁ 1 = b
        fin_cases a <;> fin_cases b <;> decide
      encKite₂_mem_code := fun u₂ ↦ by
        rw [mem_parityCheckCode_iff, syndrome_eq_mulVec]
        ext r
        change (H₂.mulVec (enc₂ u₂)) r = 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H₂, enc₂,
          LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        generalize u₂ 0 = a
        fin_cases a <;> decide }
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [S, H₁] at h0
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [S, H₂] at h0
  · intro u v huv
    ext i
    fin_cases i
    · simpa [S, enc₁] using congrFun huv 0
    · simpa [S, enc₁] using congrFun huv 1
  · intro u v huv
    ext i
    fin_cases i
    have h0 := congrFun huv 0
    simp_rw [StructuredGIFCCodingScheme.encode₂_def, ccEncode_def] at h0
    have h10 : ¬ (1 ≤ 0) := by decide
    have h20 : ¬ (2 ≤ 0) := by decide
    simp only [S, enc₂, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, Nat.zero_div,
      h10, h20, ↓reduceIte, Nat.zero_mod, add_zero] at h0
    exact h0

private lemma spaHardDecisionStep_rep2_zero_of_lt
    (pC₁Ch : Fin 2 → ZMod 2 → ℝ)
    (hlt : ∀ j : Fin 2, 0 < pC₁Ch j 1 ∧ pC₁Ch j 1 < pC₁Ch j 0) :
    let H₁ : Matrix (Fin 1) (Fin 2) (ZMod 2) := fun _ _ ↦ 1
    let sysIdx : Fin 1 → Fin 2 := fun _ ↦ 0
    let pU₁Init : Fin 1 → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
    let mu : Fin 1 → Fin 2 → ZMod 2 → ℝ := fun _ _ _ ↦ 1 / 2
    (spaHardDecisionStep H₁ sysIdx pU₁Init pC₁Ch mu).2.2 = (0, 0) := by
  intro H₁ sysIdx pU₁Init mu
  let q : Fin 2 → ZMod 2 → ℝ := fun j' c' ↦ spaVarToCheck pC₁Ch mu j' 0 c'
  have hq_eq : ∀ j' c', q j' c' = pC₁Ch j' c' := fun j' c' ↦ by
    simp [q, spaVarToCheck]
  have hspc0 : ∀ c : ZMod 2, spcCheckToVar H₁ q 0 0 c = pC₁Ch 1 c := by
    intro c
    rw [spcCheckToVar]
    have hne : H₁ 0 0 ≠ 0 := by decide
    simp only [hne, ↓reduceIte, extrinsicLikelihood_eq_sum_filter]
    rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ c)]
    · have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [herase, Finset.prod_singleton, hq_eq]
    · intro w hw hne_w
      exfalso
      apply hne_w
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and,
        Fin.sum_univ_two, H₁, one_mul] at hw
      ext i
      fin_cases i
      · exact hw.2
      · have hc2 : c + c = 0 := by fin_cases c <;> decide
        calc w 1 = 0 + w 1 := (zero_add (w 1)).symm
          _ = (c + c) + w 1 := by rw [hc2]
          _ = (w 0 + w 1) + c := by rw [← hw.2]; abel
          _ = 0 + c := by rw [hw.1]
          _ = c := zero_add c
    · intro hmem
      exfalso
      apply hmem
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and,
        Fin.sum_univ_two, H₁, one_mul]
      refine ⟨?_, trivial⟩
      fin_cases c <;> decide
  have hspc1 : ∀ c : ZMod 2, spcCheckToVar H₁ q 0 1 c = pC₁Ch 0 c := by
    intro c
    rw [spcCheckToVar]
    have hne : H₁ 0 1 ≠ 0 := by decide
    simp only [hne, ↓reduceIte, extrinsicLikelihood_eq_sum_filter]
    rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ c)]
    · have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [herase, Finset.prod_singleton, hq_eq]
    · intro w hw hne_w
      exfalso
      apply hne_w
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and,
        Fin.sum_univ_two, H₁, one_mul] at hw
      ext i
      fin_cases i
      · have hc2 : c + c = 0 := by fin_cases c <;> decide
        calc w 0 = w 0 + 0 := (add_zero (w 0)).symm
          _ = w 0 + (c + c) := by rw [hc2]
          _ = (w 0 + w 1) + c := by rw [← hw.2]; abel
          _ = 0 + c := by rw [hw.1]
          _ = c := zero_add c
      · exact hw.2
    · intro hmem
      exfalso
      apply hmem
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and,
        Fin.sum_univ_two, H₁, one_mul]
      refine ⟨?_, trivial⟩
      fin_cases c <;> decide
  let mu' : Fin 1 → Fin 2 → ZMod 2 → ℝ := fun r j c ↦
    spcCheckToVar H₁ (fun j' ↦ spaVarToCheck pC₁Ch mu j' r) r j c
  have hext0 : spaExtrinsicVar mu' 0 1 < spaExtrinsicVar mu' 0 0 ∧
      0 < spaExtrinsicVar mu' 0 1 := by
    have h0 : spaExtrinsicVar mu' 0 0 = pC₁Ch 1 0 / (pC₁Ch 1 0 + pC₁Ch 1 1) := by
      simp [spaExtrinsicVar, mu', show ∀ c, spcCheckToVar H₁ (fun j' ↦
        spaVarToCheck pC₁Ch mu j' 0) 0 0 c = pC₁Ch 1 c from hspc0,
        ne_of_gt (add_pos ((hlt 1).1.trans (hlt 1).2) (hlt 1).1)]
    have h1 : spaExtrinsicVar mu' 0 1 = pC₁Ch 1 1 / (pC₁Ch 1 0 + pC₁Ch 1 1) := by
      simp [spaExtrinsicVar, mu', show ∀ c, spcCheckToVar H₁ (fun j' ↦
        spaVarToCheck pC₁Ch mu j' 0) 0 0 c = pC₁Ch 1 c from hspc0,
        ne_of_gt (add_pos ((hlt 1).1.trans (hlt 1).2) (hlt 1).1)]
    have hden : 0 < pC₁Ch 1 0 + pC₁Ch 1 1 := add_pos ((hlt 1).1.trans (hlt 1).2) (hlt 1).1
    rw [h0, h1]
    exact ⟨div_lt_div_of_pos_right (hlt 1).2 hden, div_pos (hlt 1).1 hden⟩
  have hext1 : spaExtrinsicVar mu' 1 1 < spaExtrinsicVar mu' 1 0 ∧
      0 < spaExtrinsicVar mu' 1 1 := by
    have h0 : spaExtrinsicVar mu' 1 0 = pC₁Ch 0 0 / (pC₁Ch 0 0 + pC₁Ch 0 1) := by
      simp [spaExtrinsicVar, mu', show ∀ c, spcCheckToVar H₁ (fun j' ↦
        spaVarToCheck pC₁Ch mu j' 0) 0 1 c = pC₁Ch 0 c from hspc1,
        ne_of_gt (add_pos ((hlt 0).1.trans (hlt 0).2) (hlt 0).1)]
    have h1 : spaExtrinsicVar mu' 1 1 = pC₁Ch 0 1 / (pC₁Ch 0 0 + pC₁Ch 0 1) := by
      simp [spaExtrinsicVar, mu', show ∀ c, spcCheckToVar H₁ (fun j' ↦
        spaVarToCheck pC₁Ch mu j' 0) 0 1 c = pC₁Ch 0 c from hspc1,
        ne_of_gt (add_pos ((hlt 0).1.trans (hlt 0).2) (hlt 0).1)]
    have hden : 0 < pC₁Ch 0 0 + pC₁Ch 0 1 := add_pos ((hlt 0).1.trans (hlt 0).2) (hlt 0).1
    rw [h0, h1]
    exact ⟨div_lt_div_of_pos_right (hlt 0).2 hden, div_pos (hlt 0).1 hden⟩
  have hcHat : (fun j : Fin 2 ↦ hardDecisionBit (pC₁Ch j) (spaExtrinsicVar mu' j)) = 0 := by
    ext j
    fin_cases j
    · have hmul : pC₁Ch 0 1 * spaExtrinsicVar mu' 0 1 < pC₁Ch 0 0 * spaExtrinsicVar mu' 0 0 :=
        mul_lt_mul'' (hlt 0).2 hext0.1 (hlt 0).1.le hext0.2.le
      simp [hardDecisionBit, hmul]
    · have hmul : pC₁Ch 1 1 * spaExtrinsicVar mu' 1 1 < pC₁Ch 1 0 * spaExtrinsicVar mu' 1 0 :=
        mul_lt_mul'' (hlt 1).2 hext1.1 (hlt 1).1.le hext1.2.le
      simp [hardDecisionBit, hmul]
  have huHat : (fun i : Fin 1 ↦ hardDecisionBit (pU₁Init i)
      (spaExtrinsicInfo sysIdx pC₁Ch (spaExtrinsicVar mu') i)) = 0 := by
    ext i
    fin_cases i
    have hmul0 : pC₁Ch 0 1 * spaExtrinsicVar mu' 0 1 < pC₁Ch 0 0 * spaExtrinsicVar mu' 0 0 :=
      mul_lt_mul'' (hlt 0).2 hext0.1 (hlt 0).1.le hext0.2.le
    have hmul : pU₁Init 0 1 * spaExtrinsicInfo sysIdx pC₁Ch (spaExtrinsicVar mu') 0 1 <
        pU₁Init 0 0 * spaExtrinsicInfo sysIdx pC₁Ch (spaExtrinsicVar mu') 0 0 := by
      simp only [pU₁Init, spaExtrinsicInfo, sysIdx]
      linarith
    simp [hardDecisionBit, hmul]
  change (mu', spaExtrinsicVar mu',
    fun i : Fin 1 ↦ hardDecisionBit (pU₁Init i)
      (spaExtrinsicInfo sysIdx pC₁Ch (spaExtrinsicVar mu') i),
    fun j : Fin 2 ↦ hardDecisionBit (pC₁Ch j) (spaExtrinsicVar mu' j)).2.2 = (0, 0)
  exact Prod.ext huHat hcHat

/-- **Non-vacuity witness for iterative decoding Algorithms 2–6**: on a nontrivial
`1 × 2` repetition parity-check matrix $\mathbf{H}_1 = [1\;\; 1]$ and `1 × 1` outer check
$\mathbf{H}_2 = [1]$ with channel observation $\mathbf{y}_1 = (1, 1)$ at $P_1 = P_2 = 1$,
$a = 1/2$, and $J = 1$, all five decoding algorithms (`algGaussianDecode`, `algBPSKDecode`,
`algBCJROnceDecode`, `algBCJRRepeatDecode`, and `algWholeStructureDecode`) succeed and return
`some (0, 0)`. -/
theorem nonvacuity_decodingAlgorithms_some :
    let H₁ : Matrix (Fin 1) (Fin 2) (ZMod 2) := fun _ _ ↦ 1
    let H₂ : Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ _ ↦ 1
    let sysIdx : Fin 1 → Fin 2 := fun _ ↦ 0
    let y₁ : Fin 2 → ℝ := fun _ ↦ 1
    H₁ ≠ 0 ∧ H₂ ≠ 0 ∧
    algGaussianDecode H₁ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) ∧
    algBPSKDecode H₁ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) ∧
    algBCJROnceDecode (N' := 1) H₁ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) ∧
    algBCJRRepeatDecode (N' := 1) H₁ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) ∧
    algWholeStructureDecode (N' := 1) H₁ H₂ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) := by
  intro H₁ H₂ sysIdx y₁
  have hsyn0 : syndrome H₁ (0 : Fin 2 → ZMod 2) = 0 := by
    ext r
    simp [syndrome_def]
  have hH₁ : H₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [H₁] at h0
  have hH₂ : H₂ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [H₂] at h0
  have hGauss_lt : ∀ j : Fin 2,
      0 < gaussianApproxInitMsg 1 1 (1 / 2) (y₁ j) 1 ∧
      gaussianApproxInitMsg 1 1 (1 / 2) (y₁ j) 1 <
        gaussianApproxInitMsg 1 1 (1 / 2) (y₁ j) 0 := by
    intro j
    refine ⟨gaussianApproxInitMsg_pos (by norm_num) (by norm_num) 1 (y₁ j) 1, ?_⟩
    rw [gaussianApproxInitMsg_def, gaussianApproxInitMsg_def]
    have hpre : 0 < 1 / √(2 * π * (1 + 1 / 2 * 1)) := by positivity
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hpre
    simp [y₁, bpskMod_zero, bpskMod_one]
    norm_num
  have hBPSK_lt : ∀ j : Fin 2,
      0 < bpskMixtureInitMsg 1 1 (1 / 2) (y₁ j) 1 ∧
      bpskMixtureInitMsg 1 1 (1 / 2) (y₁ j) 1 <
        bpskMixtureInitMsg 1 1 (1 / 2) (y₁ j) 0 := by
    intro j
    refine ⟨bpskMixtureInitMsg_pos 1 1 (1 / 2) (y₁ j) 1, ?_⟩
    rw [bpskMixtureInitMsg_def, bpskMixtureInitMsg_def]
    have hs_lt : √(1 / 2 * 1) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      norm_num
    have hs_nn : 0 ≤ √(1 / 2 * 1) := Real.sqrt_nonneg _
    have hsq : √(1 / 2 * 1 : ℝ) ^ 2 = 1 / 2 := by rw [mul_one]; exact Real.sq_sqrt (by norm_num)
    have hpre : 0 < (1 / 2 : ℝ) * (1 / √(2 * π)) := by positivity
    have h1 : Real.exp (-(y₁ j - bpskMod 1 1 - √(1 / 2 * 1)) ^ 2 / 2) <
        Real.exp (-(y₁ j - bpskMod 1 0 - √(1 / 2 * 1)) ^ 2 / 2) := by
      refine Real.exp_lt_exp.mpr ?_
      simp only [y₁, bpskMod_zero, bpskMod_one, Real.sqrt_one]
      nlinarith
    have h2 : Real.exp (-(y₁ j - bpskMod 1 1 + √(1 / 2 * 1)) ^ 2 / 2) <
        Real.exp (-(y₁ j - bpskMod 1 0 + √(1 / 2 * 1)) ^ 2 / 2) := by
      refine Real.exp_lt_exp.mpr ?_
      simp only [y₁, bpskMod_zero, bpskMod_one, Real.sqrt_one]
      nlinarith
    linarith [mul_lt_mul_of_pos_left h1 hpre, mul_lt_mul_of_pos_left h2 hpre]
  let unifC : Fin 2 → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let unifV : Fin 1 → ZMod 2 → ℝ := fun _ _ ↦ 1 / 2
  let pC₁T₁ := (bcjrTrellisExtrinsic 1 1 (1 / 2) y₁ unifC unifV).1
  have hBCJR_lt : ∀ j : Fin 2, 0 < pC₁T₁ j 1 ∧ pC₁T₁ j 1 < pC₁T₁ j 0 := by
    have hs_lt : √(1 / 2 : ℝ) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      norm_num
    have hs_nn : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
    have hlik_lt : ∀ (i : Fin 2) (v₂ : ZMod 2),
        0 < gaussianPDFReal 0 1 (y₁ i - bpskMod 1 1 - √(1 / 2) * bpskMod 1 v₂) ∧
        gaussianPDFReal 0 1 (y₁ i - bpskMod 1 1 - √(1 / 2) * bpskMod 1 v₂) <
          gaussianPDFReal 0 1 (y₁ i - bpskMod 1 0 - √(1 / 2) * bpskMod 1 v₂) := by
      intro i v₂
      refine ⟨gaussianPDFReal_pos _ _ _ one_ne_zero, ?_⟩
      dsimp only [gaussianPDFReal]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
      have hsq : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      rw [bpskMod_zero, bpskMod_one]
      fin_cases v₂
      · change -(y₁ i - -√1 - √(1 / 2) * bpskMod 1 0) ^ 2 / 2 <
          -(y₁ i - √1 - √(1 / 2) * bpskMod 1 0) ^ 2 / 2
        rw [bpskMod_zero]
        simp only [y₁, Real.sqrt_one]
        nlinarith
      · change -(y₁ i - -√1 - √(1 / 2) * bpskMod 1 1) ^ 2 / 2 <
          -(y₁ i - √1 - √(1 / 2) * bpskMod 1 1) ^ 2 / 2
        rw [bpskMod_one]
        simp only [y₁, Real.sqrt_one]
        nlinarith
    have h0 : 0 < pC₁T₁ 0 1 ∧ pC₁T₁ 0 1 < pC₁T₁ 0 0 := by
      have hsimp : ∀ c : ZMod 2, pC₁T₁ 0 c =
          (1 / 2) * (1 / 2) * ∑ v₂ : ZMod 2, ∑ c₁₁ : ZMod 2,
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c c₁₁ := by
        intro c
        change (∑ sMinus : ZMod 2 × ZMod 2, ∑ v₂ : ZMod 2, ∑ c₁₁ : ZMod 2,
          bcjrForwardAlpha 1 1 (1 / 2) y₁ unifC unifV 0 (by omega) sMinus *
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 sMinus v₂ c c₁₁ *
            unifV 0 v₂ * unifC 1 c₁₁ *
            bcjrBackwardBetaAux 1 1 (1 / 2) y₁ unifC unifV 0 (by omega) (v₂, sMinus.1)) =
          1 / 2 * (1 / 2) * ∑ v₂ : ZMod 2, ∑ c₁₁ : ZMod 2,
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c c₁₁
        simp_rw [bcjrForwardAlpha.eq_1, bcjrBackwardBetaAux.eq_1, unifC, unifV]
        rw [Finset.sum_eq_single (0, 0)]
        · simp only [↓reduceIte, one_mul, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ ↦ Finset.sum_congr rfl fun c₁₁ _ ↦ ?_
          ring
        · intro s _ hs
          simp [hs]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      rw [hsimp 1, hsimp 0]
      have hterm : ∀ v₂ c₁₁ : ZMod 2,
          0 < bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ 1 c₁₁ ∧
          bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ 1 c₁₁ <
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ 0 c₁₁ := by
        intro v₂ c₁₁
        simp_rw [bcjrTrellisBranchLik, ccGeneratorStep_def]
        have hi0 : (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin (2 * 1)) = 0 := rfl
        have hi1 : (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin (2 * 1)) = 1 := rfl
        rw [hi0, hi1]
        have ha1 := (hlik_lt 0 (v₂ + 0 + 0)).1
        have ha2 := (hlik_lt 0 (v₂ + 0 + 0)).2
        have hb1 := gaussianPDFReal_pos 0 1
          (y₁ 1 - bpskMod 1 c₁₁ - √(1 / 2) * bpskMod 1 (v₂ + 0)) one_ne_zero
        exact ⟨mul_pos ha1 hb1, mul_lt_mul_of_pos_right ha2 hb1⟩
      have hsum_pos : 0 < ∑ v₂ : ZMod 2, ∑ c₁₁ : ZMod 2,
          bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ 1 c₁₁ :=
        Finset.sum_pos (fun v₂ _ ↦ Finset.sum_pos (fun c₁₁ _ ↦ (hterm v₂ c₁₁).1)
          Finset.univ_nonempty) Finset.univ_nonempty
      have hsum_lt : (∑ v₂ : ZMod 2, ∑ c₁₁ : ZMod 2,
          bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ 1 c₁₁) <
          ∑ v₂ : ZMod 2, ∑ c₁₁ : ZMod 2,
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ 0 c₁₁ :=
        Finset.sum_lt_sum (fun v₂ _ ↦ (Finset.sum_lt_sum (fun c₁₁ _ ↦ (hterm v₂ c₁₁).2.le)
          ⟨0, Finset.mem_univ 0, (hterm v₂ 0).2⟩).le)
          ⟨0, Finset.mem_univ 0, Finset.sum_lt_sum (fun c₁₁ _ ↦ (hterm 0 c₁₁).2.le)
            ⟨0, Finset.mem_univ 0, (hterm 0 0).2⟩⟩
      exact ⟨mul_pos (by norm_num) hsum_pos, mul_lt_mul_of_pos_left hsum_lt (by norm_num)⟩
    have h1 : 0 < pC₁T₁ 1 1 ∧ pC₁T₁ 1 1 < pC₁T₁ 1 0 := by
      have hsimp : ∀ c : ZMod 2, pC₁T₁ 1 c =
          (1 / 2) * (1 / 2) * ∑ v₂ : ZMod 2, ∑ c₁₀ : ZMod 2,
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c₁₀ c := by
        intro c
        change (∑ sMinus : ZMod 2 × ZMod 2, ∑ v₂ : ZMod 2, ∑ c₁₀ : ZMod 2,
          bcjrForwardAlpha 1 1 (1 / 2) y₁ unifC unifV 0 (by omega) sMinus *
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 sMinus v₂ c₁₀ c *
            unifV 0 v₂ * unifC 0 c₁₀ *
            bcjrBackwardBetaAux 1 1 (1 / 2) y₁ unifC unifV 0 (by omega) (v₂, sMinus.1)) =
          1 / 2 * (1 / 2) * ∑ v₂ : ZMod 2, ∑ c₁₀ : ZMod 2,
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c₁₀ c
        simp_rw [bcjrForwardAlpha.eq_1, bcjrBackwardBetaAux.eq_1, unifC, unifV]
        rw [Finset.sum_eq_single (0, 0)]
        · simp only [↓reduceIte, one_mul, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ ↦ Finset.sum_congr rfl fun c₁₀ _ ↦ ?_
          ring
        · intro s _ hs
          simp [hs]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
      rw [hsimp 1, hsimp 0]
      have hterm : ∀ v₂ c₁₀ : ZMod 2,
          0 < bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c₁₀ 1 ∧
          bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c₁₀ 1 <
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c₁₀ 0 := by
        intro v₂ c₁₀
        simp_rw [bcjrTrellisBranchLik, ccGeneratorStep_def]
        have hi0 : (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin (2 * 1)) = 0 := rfl
        have hi1 : (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin (2 * 1)) = 1 := rfl
        rw [hi0, hi1]
        have ha1 := gaussianPDFReal_pos 0 1
          (y₁ 0 - bpskMod 1 c₁₀ - √(1 / 2) * bpskMod 1 (v₂ + 0 + 0)) one_ne_zero
        have hb1 := (hlik_lt 1 (v₂ + 0)).1
        have hb2 := (hlik_lt 1 (v₂ + 0)).2
        exact ⟨mul_pos ha1 hb1, mul_lt_mul_of_pos_left hb2 ha1⟩
      have hsum_pos : 0 < ∑ v₂ : ZMod 2, ∑ c₁₀ : ZMod 2,
          bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c₁₀ 1 :=
        Finset.sum_pos (fun v₂ _ ↦ Finset.sum_pos (fun c₁₀ _ ↦ (hterm v₂ c₁₀).1)
          Finset.univ_nonempty) Finset.univ_nonempty
      have hsum_lt : (∑ v₂ : ZMod 2, ∑ c₁₀ : ZMod 2,
          bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c₁₀ 1) <
          ∑ v₂ : ZMod 2, ∑ c₁₀ : ZMod 2,
            bcjrTrellisBranchLik (N' := 1) 1 1 (1 / 2) y₁ 0 (0, 0) v₂ c₁₀ 0 :=
        Finset.sum_lt_sum (fun v₂ _ ↦ (Finset.sum_lt_sum (fun c₁₀ _ ↦ (hterm v₂ c₁₀).2.le)
          ⟨0, Finset.mem_univ 0, (hterm v₂ 0).2⟩).le)
          ⟨0, Finset.mem_univ 0, Finset.sum_lt_sum (fun c₁₀ _ ↦ (hterm 0 c₁₀).2.le)
            ⟨0, Finset.mem_univ 0, (hterm 0 0).2⟩⟩
      exact ⟨mul_pos (by norm_num) hsum_pos, mul_lt_mul_of_pos_left hsum_lt (by norm_num)⟩
    intro j
    fin_cases j
    · exact h0
    · exact h1
  have hAlg2 : algGaussianDecode H₁ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) := by
    have hstep := spaHardDecisionStep_rep2_zero_of_lt
      (fun j c ↦ gaussianApproxInitMsg 1 1 (1 / 2) (y₁ j) c) hGauss_lt
    simp only [algGaussianDecode, iterDecodeLoop]
    have hpair : (spaHardDecisionStep H₁ sysIdx (fun _ _ ↦ 1 / 2)
        (fun j c ↦ gaussianApproxInitMsg 1 1 (1 / 2) (y₁ j) c)
        (fun _ _ _ ↦ 1 / 2)).2.2 = (0, 0) := hstep
    rw [Prod.ext_iff] at hpair
    simp only [one_div] at hpair
    simp [hpair.1, hpair.2, hsyn0]
  have hAlg3 : algBPSKDecode H₁ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) := by
    have hstep := spaHardDecisionStep_rep2_zero_of_lt
      (fun j c ↦ bpskMixtureInitMsg 1 1 (1 / 2) (y₁ j) c) hBPSK_lt
    simp only [algBPSKDecode, iterDecodeLoop]
    have hpair : (spaHardDecisionStep H₁ sysIdx (fun _ _ ↦ 1 / 2)
        (fun j c ↦ bpskMixtureInitMsg 1 1 (1 / 2) (y₁ j) c)
        (fun _ _ _ ↦ 1 / 2)).2.2 = (0, 0) := hstep
    rw [Prod.ext_iff] at hpair
    simp only [one_div] at hpair
    simp [hpair.1, hpair.2, hsyn0]
  have hAlg4 : algBCJROnceDecode (N' := 1) H₁ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) := by
    have hstep := spaHardDecisionStep_rep2_zero_of_lt pC₁T₁ hBCJR_lt
    simp only [algBCJROnceDecode, iterDecodeLoop]
    have hpair : (spaHardDecisionStep H₁ sysIdx (fun _ _ ↦ 1 / 2)
        pC₁T₁ (fun _ _ _ ↦ 1 / 2)).2.2 = (0, 0) := hstep
    rw [Prod.ext_iff] at hpair
    simp only [pC₁T₁, unifC, unifV, one_div] at hpair
    simp [hpair.1, hpair.2, hsyn0]
  have hAlg5 : algBCJRRepeatDecode (N' := 1) H₁ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) := by
    rw [← algBCJROnceDecode_eq_algBCJRRepeatDecode_one (N' := 1)]
    exact hAlg4
  have hAlg6 :
      algWholeStructureDecode (N' := 1) H₁ H₂ sysIdx 1 1 (1 / 2) y₁ 1 = some (0, 0) := by
    have hstep := spaHardDecisionStep_rep2_zero_of_lt pC₁T₁ hBCJR_lt
    simp only [algWholeStructureDecode, iterDecodeLoop]
    have hpair : (spaHardDecisionStep H₁ sysIdx (fun _ _ ↦ 1 / 2)
        pC₁T₁ (fun _ _ _ ↦ 1 / 2)).2.2 = (0, 0) := hstep
    rw [Prod.ext_iff] at hpair
    simp only [pC₁T₁, unifC, unifV, one_div] at hpair
    simp [hpair.1, hpair.2, hsyn0]
  exact ⟨hH₁, hH₂, hAlg2, hAlg3, hAlg4, hAlg5, hAlg6⟩

end IterativeDecodingAlgorithms

end Papers.arxiv_1310_1536
