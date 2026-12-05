module

public import Papers.arxiv_1302_6082.InextensibleFlow

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Time Evolution of the Moving Frenet Frame and Curvature PDE System

Time evolution of the moving Frenet frame along arclength-parametrized inextensible non-null curve
flows and the resulting partial differential equation system governing the Frenet curvatures in
Minkowski $n$-space $E_1^n$ (`Fin n → ℝ` with signature $(-, +, \dots, +)$), completing the
formalization of Section 3 of Önder Gökmen Yıldız and Murat Tosun,
*A Note on Inextensible Flows of Curves in $E_1^n$*, `arXiv:1302.6082v1`:

1. **Time evolution of the moving Frenet frame**: general pseudo-orthonormal expansion
   `Papers.arxiv_1302_6082.deriv_t_frenet_eq_sum_frenetPsi` via the connection coefficients
   $\Psi_{ab} = \langle \partial_t V_b, V_a \rangle$, explicit formulas for $\Psi_{i, 1}$ and
   $\Psi_{1, i}$ (`Papers.arxiv_1302_6082.frenetPsi_interior_zero`,
   `Papers.arxiv_1302_6082.frenetPsi_last_zero`,
   `Papers.arxiv_1302_6082.frenetPsi_zero_interior`,
   `Papers.arxiv_1302_6082.frenetPsi_zero_last`), time evolution of the tangent vector
   $\partial_t V_1$ (`Papers.arxiv_1302_6082.deriv_t_frenet_zero`), and repaired time-evolution
   equations for interior and terminal normal vectors $\partial_t V_j$ and $\partial_t V_n$
   (`Papers.arxiv_1302_6082.deriv_t_frenet_interior`,
   `Papers.arxiv_1302_6082.deriv_t_frenet_last`) together with their literal timelike
   specializations (`Papers.arxiv_1302_6082.deriv_t_frenet_interior_of_timelike`,
   `Papers.arxiv_1302_6082.deriv_t_frenet_last_of_timelike`).
2. **Spatial differentiation of $\Psi$ and curvature evolution PDE system**: mixed-partial
   compatibility identity `Papers.arxiv_1302_6082.deriv_s_frenetPsi_eq` from Schwarz commutation,
   general connection form of $\partial_t k_1$ (`Papers.arxiv_1302_6082.deriv_t_curv_zero_via_psi`),
   explicit evolution of the first curvature $k_1$ in dimension $n \ge 4$
   (`Papers.arxiv_1302_6082.deriv_t_curv_zero`) as well as dimensions $2$ and $3$
   (`Papers.arxiv_1302_6082.deriv_t_curv_zero_dim2`,
   `Papers.arxiv_1302_6082.deriv_t_curv_zero_dim3`), repaired evolution equations for higher
   curvatures (`Papers.arxiv_1302_6082.deriv_t_curv_pred`,
   `Papers.arxiv_1302_6082.deriv_t_curv_interior`, `Papers.arxiv_1302_6082.deriv_t_curv_last`,
   `Papers.arxiv_1302_6082.deriv_t_curv_last_of_timelike`), the bundled four-equation PDE system
   `Papers.arxiv_1302_6082.inextensible_curvature_pde_system`, and an explicit four-dimensional
   inextensible unit-speed helix flow witness
   `Papers.arxiv_1302_6082.exists_inextensible_fin4_deriv_t_curv_zero_ne`.

## Main declarations

- `Papers.arxiv_1302_6082.deriv_t_frenet_eq_sum_frenetPsi`,
  `Papers.arxiv_1302_6082.frenetPsi_interior_zero`, `Papers.arxiv_1302_6082.frenetPsi_last_zero`,
  `Papers.arxiv_1302_6082.frenetPsi_zero_interior`, `Papers.arxiv_1302_6082.frenetPsi_zero_last`
- `Papers.arxiv_1302_6082.deriv_t_frenet_zero`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_interior`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_interior_of_timelike`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_last`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_last_of_timelike`
- `Papers.arxiv_1302_6082.deriv_s_frenetPsi_eq`,
  `Papers.arxiv_1302_6082.deriv_t_curv_zero_via_psi`,
  `Papers.arxiv_1302_6082.deriv_t_curv_zero`, `Papers.arxiv_1302_6082.deriv_t_curv_zero_dim2`,
  `Papers.arxiv_1302_6082.deriv_t_curv_zero_dim3`
- `Papers.arxiv_1302_6082.deriv_t_curv_pred`, `Papers.arxiv_1302_6082.deriv_t_curv_interior`,
  `Papers.arxiv_1302_6082.deriv_t_curv_last`,
  `Papers.arxiv_1302_6082.deriv_t_curv_last_of_timelike`
- `Papers.arxiv_1302_6082.inextensible_curvature_pde_system`,
  `Papers.arxiv_1302_6082.exists_inextensible_fin4_deriv_t_curv_zero_ne`

## Source correspondence

- `arXiv:1302.6082v1`, Section 3 (`main.tex`, Lemma 3.5 and Equation `(3.5)`, lines 331–441):
  `Papers.arxiv_1302_6082.deriv_t_frenet_eq_sum_frenetPsi`,
  `Papers.arxiv_1302_6082.frenetPsi_interior_zero`, `Papers.arxiv_1302_6082.frenetPsi_last_zero`,
  `Papers.arxiv_1302_6082.frenetPsi_zero_interior`, `Papers.arxiv_1302_6082.frenetPsi_zero_last`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_zero`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_interior`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_interior_of_timelike`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_last`,
  `Papers.arxiv_1302_6082.deriv_t_frenet_last_of_timelike`.
- `arXiv:1302.6082v1`, Section 3 (`main.tex`, Theorem 3.6 and Equations `(3.6)`–`(3.7)`,
  lines 443–582):
  `Papers.arxiv_1302_6082.deriv_s_frenetPsi_eq`,
  `Papers.arxiv_1302_6082.deriv_t_curv_zero_via_psi`,
  `Papers.arxiv_1302_6082.deriv_t_curv_zero`, `Papers.arxiv_1302_6082.deriv_t_curv_zero_dim2`,
  `Papers.arxiv_1302_6082.deriv_t_curv_zero_dim3`, `Papers.arxiv_1302_6082.deriv_t_curv_pred`,
  `Papers.arxiv_1302_6082.deriv_t_curv_interior`, `Papers.arxiv_1302_6082.deriv_t_curv_last`,
  `Papers.arxiv_1302_6082.deriv_t_curv_last_of_timelike`,
  `Papers.arxiv_1302_6082.inextensible_curvature_pde_system`.

## Formalization notes

1. **Causal-sign weights in normal expansions of $\partial V_j / \partial t$ and
   $\partial V_n / \partial t$** (`arXiv:1302.6082v1`, Section 3, lines 348–363 and 421–439):
   expanding any vector $W \in E_1^n$ in a pseudo-orthonormal frame $\{V_1, \dots, V_n\}$ with
   $\langle V_k, V_k \rangle = \varepsilon_{k-1} = \pm 1$ requires the reciprocal causal weights
   $W = \sum_{k=1}^n \varepsilon_{k-1} \langle W, V_k \rangle V_k$. In lines 355 and 362 of
   `main.tex`, the normal sums are written without $\varepsilon_{k-1}$ as
   $\sum_{k \neq j} \Psi_{kj} V_k$ and $\sum_{k=2}^{n-1} \Psi_{kn} V_k$. For timelike curves
   ($\varepsilon_0 = -1$), every normal frame leg is spacelike ($\varepsilon_{k-1} = 1$ for
   $k \ge 2$), so the printed expressions hold verbatim
   (`Papers.arxiv_1302_6082.deriv_t_frenet_interior_of_timelike`,
   `Papers.arxiv_1302_6082.deriv_t_frenet_last_of_timelike`); for general non-null curves (including
   spacelike curves, where one normal leg is timelike), each normal summand carries the weight
   $\varepsilon_{k-1}$ (`Papers.arxiv_1302_6082.deriv_t_frenet_interior`,
   `Papers.arxiv_1302_6082.deriv_t_frenet_last`).
2. **Sign of the trailing $\varepsilon_1 \varepsilon_3 f_4 k_2 k_3$ term in
   $\partial k_1 / \partial t$** (`arXiv:1302.6082v1`, Section 3, lines 452–457 and 518–523): in
   line 503 of `main.tex`, the $i = 3$ summand
   $(f_2 k_2 + \partial_s f_3 - \varepsilon_2 \varepsilon_3 f_4 k_3) \partial_s V_3$ with
   $\partial_s V_3 = -\varepsilon_1 \varepsilon_2 k_2 V_2 + k_3 V_4$ contributes
   $(-\varepsilon_2 \varepsilon_3 f_4 k_3)(-\varepsilon_1 \varepsilon_2 k_2) =
   +\varepsilon_1 \varepsilon_3 f_4 k_2 k_3$ (since $\varepsilon_2^2 = 1$) to the $V_2$ component
   of $\partial_s \partial_t V_1$, rather than the printed
   $-\varepsilon_1 \varepsilon_3 f_4 k_2 k_3$ (`deriv_t_curv_zero`). The witness
   `Papers.arxiv_1302_6082.exists_inextensible_fin4_deriv_t_curv_zero_ne` constructs a smooth
   inextensible unit-speed flow in $E_1^4$ on which the printed expression differs from
   $\partial_t k_1$.
3. **Causal weights and off-diagonal coupling terms in higher curvature equations**
   (`arXiv:1302.6082v1`, Section 3, lines 458–466 and 553–580): retaining the frame causal signs
   $\varepsilon_{k-1}$ in $\partial_t V_i$ and accounting on lines 558–560 of `main.tex` for both
   the $V_{i-1}$ component of $k_i \partial_t V_{i+1}$ and the $V_{i+1}$ component of
   $-\varepsilon_{i-2}\varepsilon_{i-1} k_{i-1} \partial_t V_{i-1}$ yields the repaired equations
   `Papers.arxiv_1302_6082.deriv_t_curv_pred`, `Papers.arxiv_1302_6082.deriv_t_curv_interior`, and
   `Papers.arxiv_1302_6082.deriv_t_curv_last`. With both off-diagonal coupling terms included, the
   two interior representations of $\partial_t k_{j+2}$ agree via skew-symmetry
   $\Psi_{ab} = -\Psi_{ba}$; moreover, for timelike curves in dimension $n \ge 4$,
   $\varepsilon_{n-3} = \varepsilon_{n-2} = \varepsilon_{n-1} = 1$, so the printed terminal
   equation holds verbatim (`Papers.arxiv_1302_6082.deriv_t_curv_last_of_timelike`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1302_6082

open PseudoEuclidean

/-! ### 1. Calculus and Frame-Pairing Helpers on $[0, l] \times [0, w)$ -/

section Helpers

private lemma deriv_eq_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → E} {l s : ℝ} (hl : 0 < l) (hs : s ∈ Set.Icc 0 l)
    (hg₁ : DifferentiableAt ℝ g₁ s) (hg₂ : DifferentiableAt ℝ g₂ s)
    (heq : ∀ ξ ∈ Set.Icc 0 l, g₁ ξ = g₂ ξ) :
    deriv g₁ s = deriv g₂ s :=
  (uniqueDiffOn_Icc hl s hs).eq_deriv (Set.Icc 0 l) hg₁.hasDerivAt.hasDerivWithinAt
    (hg₂.hasDerivAt.hasDerivWithinAt.congr (fun ξ hξ ↦ heq ξ hξ) (heq s hs))

private lemma deriv_eq_of_eqOn_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → E} {w t : ℝ} (ht : t ∈ Set.Ico 0 w)
    (hg₁ : DifferentiableAt ℝ g₁ t) (hg₂ : DifferentiableAt ℝ g₂ t)
    (heq : ∀ τ ∈ Set.Ico 0 w, g₁ τ = g₂ τ) :
    deriv g₁ t = deriv g₂ t :=
  (uniqueDiffOn_Ico 0 w t ht).eq_deriv (Set.Ico 0 w) hg₁.hasDerivAt.hasDerivWithinAt
    (hg₂.hasDerivAt.hasDerivWithinAt.congr (fun τ hτ ↦ heq τ hτ) (heq t ht))

private lemma sign_mul_cancel {n : ℕ} {ε : Fin n → ℝ} (hε : IsCausalSignVec ε)
    (i : Fin n) (x : ℝ) : ε i * (ε i * x) = x := by
  rw [← mul_assoc, hε.mul_self i, one_mul]

section FlowHelpers
variable {m : ℕ} {ε : Fin (m + 2) → ℝ} {α : ℝ → ℝ → Fin (m + 2) → ℝ}
  {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {k : Fin (m + 1) → ℝ → ℝ → ℝ}
  {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w s t : ℝ}

private lemma minkowski1Inner_deriv_curve_t_frame (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (a : Fin (m + 2)) :
    minkowski1Inner (deriv (fun t' ↦ α s t') t) (V s t a) = ε a * f a s t := by
  rw [hflow.scalarSpeed_eq hs ht a, sign_mul_cancel (hflow.isCausalSignVec hs ht) a]

private lemma hasUnitFrenetFrameAt_of_flowSpeed_eq_one (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (hv : flowSpeed α s t = 1) :
    HasUnitFrenetFrameAt ε (fun s' ↦ α s' t) (fun s' ↦ V s' t) (fun j s' ↦ k j s' t) s :=
  (hasFrenetFrameAt_iff_hasUnitFrenetFrameAt (by rw [← flowSpeed_def]; exact hv)).mp
    (hflow.hasFrenetFrameAt hs ht)

private lemma deriv_s_speed_zero_of_flowSpeed_eq_one (hl : 0 < l)
    (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun s' ↦ f 0 s' t) s = ε 0 * ε 1 * f 1 s t * k 0 s t := by
  have hinext : IsInextensibleFlowOn α l w :=
    isInextensibleFlowOn_of_flowSpeed_eq_one
      (fun s' hs' t' ht' ↦ hflow.differentiableAt_flowSpeed_t hs' ht') hv
  have harc := (isInextensibleFlowOn_iff_arcDerivScalar_eq hl hflow).mp hinext s hs t ht
  rwa [arcDerivScalar_of_flowSpeed_eq_one (f 0) (hv s hs t ht)] at harc

private lemma frenetPsi_zero_right_add_inner_eq (hl : 0 < l)
    (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (a : Fin (m + 2)) :
    frenetPsi V s t a 0 +
        minkowski1Inner (deriv (fun t' ↦ α s t') t) (deriv (fun s' ↦ V s' t a) s) =
      ε a * deriv (fun s' ↦ f a s' t) s := by
  have hd_t_V0 : deriv (fun t' ↦ V s t' 0) t =
      deriv (fun s' ↦ deriv (fun t' ↦ α s' t') t) s := by
    have h1 : deriv (fun t' ↦ V s t' 0) t =
        deriv (fun t' ↦ deriv (fun s' ↦ α s' t') s) t :=
      deriv_eq_of_eqOn_Ico ht (hflow.differentiableAt_frame_t hs ht 0)
        (differentiableAt_t_of_contDiffAt (contDiffAt_deriv_u (hflow.contDiffAt_curve hs ht)))
        fun τ hτ ↦
          (hasUnitFrenetFrameAt_of_flowSpeed_eq_one hflow hs hτ (hv s hs τ hτ)).deriv_curve.symm
    exact h1.trans (deriv_u_deriv_t_eq_vec (hflow.contDiffAt_curve hs ht)).symm
  have hdt_u : DifferentiableAt ℝ (fun s' ↦ deriv (fun t' ↦ α s' t') t) s :=
    differentiableAt_u_of_contDiffAt (contDiffAt_deriv_t (hflow.contDiffAt_curve hs ht))
  have hlhs := hasDerivAt_minkowski1Inner hdt_u.hasDerivAt
    (hflow.differentiableAt_frame_u hs ht a).hasDerivAt
  have hrhs := ((hflow.differentiableAt_speed_u hs ht a).hasDerivAt.const_mul (ε a))
  have heq := deriv_eq_of_eqOn_Icc hl hs hlhs.differentiableAt hrhs.differentiableAt
    fun ξ hξ ↦ minkowski1Inner_deriv_curve_t_frame hflow hξ ht a
  rw [hlhs.deriv, hrhs.deriv, ← hd_t_V0, ← frenetPsi_def] at heq
  exact heq

private lemma inner_deriv_t_smul_frame (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g t) (a c : Fin (m + 2)) :
    minkowski1Inner (deriv (fun t' ↦ g t' • V s t' c) t) (V s t a) =
      (if c = a then ε a * deriv g t else 0) + g t * frenetPsi V s t a c := by
  have hd : deriv (fun t' ↦ g t' • V s t' c) t =
      g t • deriv (fun t' ↦ V s t' c) t + deriv g t • V s t c :=
    (hg.hasDerivAt.smul (hflow.differentiableAt_frame_t hs ht c).hasDerivAt).deriv
  rw [hd, minkowski1Inner_add_left, minkowski1Inner_smul_left, minkowski1Inner_smul_left,
    ← frenetPsi_def, minkowski1Inner_def, (hflow.isPseudoOrthonormalFrame hs ht).signedInner_eq c a]
  by_cases hca : c = a
  · subst hca; simp; ring
  · simp [hca]

private lemma inner_deriv_t_one_smul_frame (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    {W : ℝ → Fin (m + 2) → ℝ} (hW : DifferentiableAt ℝ W t)
    {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g t) (a c : Fin (m + 2))
    (heq : ∀ τ ∈ Set.Ico 0 w, W τ = g τ • V s τ c) :
    minkowski1Inner (deriv W t) (V s t a) =
      (if c = a then ε a * deriv g t else 0) + g t * frenetPsi V s t a c := by
  have hdW : deriv W t = deriv (fun t' ↦ g t' • V s t' c) t :=
    deriv_eq_of_eqOn_Ico ht hW
      (hg.hasDerivAt.fun_smul (hflow.differentiableAt_frame_t hs ht c).hasDerivAt).differentiableAt
      heq
  rw [hdW, inner_deriv_t_smul_frame hflow hs ht hg a c]

private lemma inner_deriv_t_two_smul_frame (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w)
    {W : ℝ → Fin (m + 2) → ℝ} (hW : DifferentiableAt ℝ W t)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : DifferentiableAt ℝ g₁ t) (hg₂ : DifferentiableAt ℝ g₂ t)
    (a c₁ c₂ : Fin (m + 2))
    (heq : ∀ τ ∈ Set.Ico 0 w, W τ = g₁ τ • V s τ c₁ + g₂ τ • V s τ c₂) :
    minkowski1Inner (deriv W t) (V s t a) =
      (if c₁ = a then ε a * deriv g₁ t else 0) + g₁ t * frenetPsi V s t a c₁ +
        ((if c₂ = a then ε a * deriv g₂ t else 0) + g₂ t * frenetPsi V s t a c₂) := by
  have hd₁ := hg₁.hasDerivAt.fun_smul (hflow.differentiableAt_frame_t hs ht c₁).hasDerivAt
  have hd₂ := hg₂.hasDerivAt.fun_smul (hflow.differentiableAt_frame_t hs ht c₂).hasDerivAt
  have hdW : deriv W t = deriv (fun t' ↦ g₁ t' • V s t' c₁) t +
      deriv (fun t' ↦ g₂ t' • V s t' c₂) t := by
    rw [deriv_eq_of_eqOn_Ico ht hW (hd₁.add hd₂).differentiableAt heq,
      (hd₁.add hd₂).deriv, ← hd₁.deriv, ← hd₂.deriv]
  rw [hdW, minkowski1Inner_add_left, inner_deriv_t_smul_frame hflow hs ht hg₁ a c₁,
    inner_deriv_t_smul_frame hflow hs ht hg₂ a c₂]

private lemma differentiableAt_s_deriv_speed (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (i : Fin (m + 2)) :
    DifferentiableAt ℝ (fun s' ↦ deriv (fun s'' ↦ f i s'' t) s') s :=
  differentiableAt_u_of_contDiffAt (g := fun s' t' ↦ deriv (fun s'' ↦ f i s'' t') s')
    (contDiffAt_deriv_u (hflow.contDiffAt_speed hs ht i))

private lemma differentiableAt_s_frenetPsi (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (a b : Fin (m + 2)) :
    DifferentiableAt ℝ (fun s' ↦ frenetPsi V s' t a b) s :=
  ((hasDerivAt_minkowski1Inner
    (differentiableAt_u_of_contDiffAt
      (contDiffAt_deriv_t (hflow.contDiffAt_frame hs ht b))).hasDerivAt
    (hflow.differentiableAt_frame_u hs ht a).hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s' ↦ frenetPsi_def V s' t a b)).differentiableAt

end FlowHelpers
end Helpers

/-! ### 2. Time Evolution of the Moving Frenet Frame -/

section FrameTimeEvolution
variable {m : ℕ} {ε : Fin (m + 2) → ℝ} {α : ℝ → ℝ → Fin (m + 2) → ℝ}
  {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {k : Fin (m + 1) → ℝ → ℝ → ℝ}
  {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w s t : ℝ}

/-- Universal pseudo-orthonormal expansion of the time derivative of any Frenet frame leg `V s t b`
along a smooth moving-Frenet curve flow in $E_1^{m+2}$:
`deriv (fun t' ↦ V s t' b) t = ∑ a, (ε a * frenetPsi V s t a b) • V s t a`. -/
theorem deriv_t_frenet_eq_sum_frenetPsi (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (b : Fin (m + 2)) :
    deriv (fun t' ↦ V s t' b) t = ∑ a : Fin (m + 2), (ε a * frenetPsi V s t a b) • V s t a := by
  have hfr := hflow.isPseudoOrthonormalFrame hs ht
  conv_lhs =>
    rw [eq_sum_dualOneForm_smul (isCausalSignVec_singleTimelikeSign 0) hfr
      (deriv (fun t' ↦ V s t' b) t)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dualOneForm_apply, ← minkowski1Inner_def, ← frenetPsi_def]

/-- Explicit formula for the interior connection entry `frenetPsi V s t r.castSucc.succ 0`
(`⟨∂V₁/∂t, V_j⟩` for `1 < j < n`) along a unit-speed smooth Frenet curve flow on
`[0, l] × [0, w)`. -/
theorem frenetPsi_interior_zero (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (r : Fin m) :
    frenetPsi V s t r.castSucc.succ 0 =
      ε r.castSucc.succ * f r.castSucc.castSucc s t * k r.castSucc s t +
        ε r.castSucc.succ * deriv (fun s' ↦ f r.castSucc.succ s' t) s -
        ε r.succ.succ * f r.succ.succ s t * k r.succ s t := by
  have hrel := frenetPsi_zero_right_add_inner_eq hl hflow hv hs ht r.castSucc.succ
  have huf := hasUnitFrenetFrameAt_of_flowSpeed_eq_one hflow hs ht (hv s hs t ht)
  rw [huf.deriv_interior r, minkowski1Inner_add_right, minkowski1Inner_smul_right,
    minkowski1Inner_smul_right, minkowski1Inner_deriv_curve_t_frame hflow hs ht,
    minkowski1Inner_deriv_curve_t_frame hflow hs ht] at hrel
  linear_combination hrel +
    (ε r.castSucc.succ * k r.castSucc s t * f r.castSucc.castSucc s t) *
      (hflow.isCausalSignVec hs ht).mul_self r.castSucc.castSucc

/-- Explicit formula for the terminal connection entry `frenetPsi V s t (Fin.last (m + 1)) 0`
(`⟨∂V₁/∂t, V_n⟩`) along a unit-speed smooth Frenet curve flow on `[0, l] × [0, w)`. -/
theorem frenetPsi_last_zero (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    frenetPsi V s t (Fin.last (m + 1)) 0 =
      ε (Fin.last (m + 1)) * (f (Fin.last m).castSucc s t * k (Fin.last m) s t +
        deriv (fun s' ↦ f (Fin.last (m + 1)) s' t) s) := by
  have hrel := frenetPsi_zero_right_add_inner_eq hl hflow hv hs ht (Fin.last (m + 1))
  have huf := hasUnitFrenetFrameAt_of_flowSpeed_eq_one hflow hs ht (hv s hs t ht)
  rw [huf.deriv_last, minkowski1Inner_smul_right,
    minkowski1Inner_deriv_curve_t_frame hflow hs ht] at hrel
  linear_combination hrel +
    (ε (Fin.last (m + 1)) * k (Fin.last m) s t * f (Fin.last m).castSucc s t) *
      (hflow.isCausalSignVec hs ht).mul_self (Fin.last m).castSucc

/-- Explicit formula for `frenetPsi V s t 0 j.castSucc.succ` (`⟨∂V_j/∂t, V₁⟩` for `1 < j < n`)
along a unit-speed smooth Frenet curve flow on `[0, l] × [0, w)`. -/
theorem frenetPsi_zero_interior (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (j : Fin m) :
    frenetPsi V s t 0 j.castSucc.succ =
      -(ε j.castSucc.succ * f j.castSucc.castSucc s t * k j.castSucc s t +
          ε j.castSucc.succ * deriv (fun s' ↦ f j.castSucc.succ s' t) s -
          ε j.succ.succ * f j.succ.succ s t * k j.succ s t) := by
  rw [hflow.frenetPsi_swap hs ht j.castSucc.succ 0, frenetPsi_interior_zero hl hflow hv hs ht j]

/-- Explicit formula for `frenetPsi V s t 0 (Fin.last (m + 1))` (`⟨∂V_n/∂t, V₁⟩`) along a
unit-speed smooth Frenet curve flow on `[0, l] × [0, w)`. -/
theorem frenetPsi_zero_last (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    frenetPsi V s t 0 (Fin.last (m + 1)) =
      -(ε (Fin.last (m + 1)) * (f (Fin.last m).castSucc s t * k (Fin.last m) s t +
          deriv (fun s' ↦ f (Fin.last (m + 1)) s' t) s)) := by
  rw [hflow.frenetPsi_swap hs ht (Fin.last (m + 1)) 0, frenetPsi_last_zero hl hflow hv hs ht]

/-- Time derivative of the initial (tangent) Frenet frame vector `V s t 0` along a unit-speed
smooth Frenet curve flow on `[0, l] × [0, w)` in $E_1^{m+2}$; its tangential component vanishes
by the inextensibility condition `∂f₁/∂s = ε₀ ε₁ f₂ k₁`. -/
theorem deriv_t_frenet_zero (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ V s t' 0) t =
      (∑ r : Fin m, (f r.castSucc.castSucc s t * k r.castSucc s t +
            deriv (fun s' ↦ f r.castSucc.succ s' t) s -
            ε r.castSucc.succ * ε r.succ.succ * f r.succ.succ s t * k r.succ s t) •
          V s t r.castSucc.succ) +
        (f (Fin.last m).castSucc s t * k (Fin.last m) s t +
          deriv (fun s' ↦ f (Fin.last (m + 1)) s' t) s) • V s t (Fin.last (m + 1)) := by
  rw [deriv_t_frenet_eq_sum_frenetPsi hflow hs ht 0, Fin.sum_univ_succ,
    hflow.frenetPsi_self_eq_zero hs ht 0, mul_zero, zero_smul, zero_add,
    Fin.sum_univ_castSucc, Fin.succ_last]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; rw [frenetPsi_interior_zero hl hflow hv hs ht r]
    linear_combination (f r.castSucc.castSucc s t * k r.castSucc s t +
      deriv (fun s' ↦ f r.castSucc.succ s' t) s) *
        (hflow.isCausalSignVec hs ht).mul_self r.castSucc.succ
  · congr 1; rw [frenetPsi_last_zero hl hflow hv hs ht]
    linear_combination (f (Fin.last m).castSucc s t * k (Fin.last m) s t +
      deriv (fun s' ↦ f (Fin.last (m + 1)) s' t) s) *
        (hflow.isCausalSignVec hs ht).mul_self (Fin.last (m + 1))

/-- Time derivative of an interior Frenet frame vector `V s t j.castSucc.succ` (`j : Fin m`,
corresponding to `1 < j < n`) along a unit-speed smooth Frenet curve flow on `[0, l] × [0, w)`
in $E_1^{m+2}$, including the normal causal-sign weights `ε r.succ`. -/
theorem deriv_t_frenet_interior (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (j : Fin m) :
    deriv (fun t' ↦ V s t' j.castSucc.succ) t =
      -(ε 0 * (ε j.castSucc.succ * f j.castSucc.castSucc s t * k j.castSucc s t +
          ε j.castSucc.succ * deriv (fun s' ↦ f j.castSucc.succ s' t) s -
          ε j.succ.succ * f j.succ.succ s t * k j.succ s t)) • V s t 0 +
        ∑ r ∈ Finset.univ.erase j.castSucc,
          (ε r.succ * frenetPsi V s t r.succ j.castSucc.succ) • V s t r.succ := by
  rw [deriv_t_frenet_eq_sum_frenetPsi hflow hs ht j.castSucc.succ, Fin.sum_univ_succ,
    frenetPsi_zero_interior hl hflow hv hs ht j, mul_neg]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j.castSucc),
    hflow.frenetPsi_self_eq_zero hs ht j.castSucc.succ, mul_zero, zero_smul, zero_add]

/-- Timelike specialization (`ε 0 = -1`) of `deriv_t_frenet_interior`: every normal frame leg is
spacelike (`ε r.succ = 1`), so the unweighted normal sum holds verbatim. -/
theorem deriv_t_frenet_interior_of_timelike (hl : 0 < l)
    (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (htime : ε 0 = -1) (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (j : Fin m) :
    deriv (fun t' ↦ V s t' j.castSucc.succ) t =
      -(ε 0 * (ε j.castSucc.succ * f j.castSucc.castSucc s t * k j.castSucc s t +
          ε j.castSucc.succ * deriv (fun s' ↦ f j.castSucc.succ s' t) s -
          ε j.succ.succ * f j.succ.succ s t * k j.succ s t)) • V s t 0 +
        ∑ r ∈ Finset.univ.erase j.castSucc,
          frenetPsi V s t r.succ j.castSucc.succ • V s t r.succ := by
  rw [deriv_t_frenet_interior hl hflow hv hs ht j]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [normal_sign_eq_one_of_timelike (hflow.isPseudoOrthonormalFrame hs ht) htime r, one_mul]

/-- Time derivative of the terminal Frenet frame vector `V s t (Fin.last (m + 1))` along a
unit-speed smooth Frenet curve flow on `[0, l] × [0, w)` in $E_1^{m+2}$, including the normal
causal-sign weights `ε r.castSucc.succ`. -/
theorem deriv_t_frenet_last (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ V s t' (Fin.last (m + 1))) t =
      -(ε 0 * ε (Fin.last (m + 1)) * (f (Fin.last m).castSucc s t * k (Fin.last m) s t +
          deriv (fun s' ↦ f (Fin.last (m + 1)) s' t) s)) • V s t 0 +
        ∑ r : Fin m, (ε r.castSucc.succ * frenetPsi V s t r.castSucc.succ (Fin.last (m + 1))) •
          V s t r.castSucc.succ := by
  rw [deriv_t_frenet_eq_sum_frenetPsi hflow hs ht (Fin.last (m + 1)), Fin.sum_univ_succ,
    frenetPsi_zero_last hl hflow hv hs ht, Fin.sum_univ_castSucc, Fin.succ_last,
    hflow.frenetPsi_self_eq_zero hs ht (Fin.last (m + 1)), mul_zero, zero_smul, add_zero]
  congr 2; ring

/-- Timelike specialization (`ε 0 = -1`) of `deriv_t_frenet_last`: every normal frame leg is
spacelike (`ε r.castSucc.succ = 1`), so the unweighted normal sum holds verbatim. -/
theorem deriv_t_frenet_last_of_timelike (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1)
    (htime : ε 0 = -1) (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ V s t' (Fin.last (m + 1))) t =
      -(ε 0 * ε (Fin.last (m + 1)) * (f (Fin.last m).castSucc s t * k (Fin.last m) s t +
          deriv (fun s' ↦ f (Fin.last (m + 1)) s' t) s)) • V s t 0 +
        ∑ r : Fin m,
          frenetPsi V s t r.castSucc.succ (Fin.last (m + 1)) • V s t r.castSucc.succ := by
  rw [deriv_t_frenet_last hl hflow hv hs ht]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [normal_sign_eq_one_of_timelike (hflow.isPseudoOrthonormalFrame hs ht) htime r.castSucc,
      one_mul]

end FrameTimeEvolution

/-! ### 3. Spatial Derivative of $\Psi$ and Curvature Evolution PDE System -/

section CurvaturePDESystem

/-- Spatial derivative of the time-evolution connection coefficient `frenetPsi V s' t a b` along a
smooth moving-Frenet curve flow in $E_1^{m+2}$, obtained by differentiating
`⟨∂_t V_b, V_a⟩` in `s'` and commuting mixed partial derivatives of `V_b` via Schwarz's theorem. -/
theorem deriv_s_frenetPsi_eq {m : ℕ} {ε : Fin (m + 2) → ℝ}
    {α : ℝ → ℝ → Fin (m + 2) → ℝ} {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ}
    {k : Fin (m + 1) → ℝ → ℝ → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w s t : ℝ}
    (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (a b : Fin (m + 2)) :
    deriv (fun s' ↦ frenetPsi V s' t a b) s =
      minkowski1Inner (deriv (fun t' ↦ deriv (fun s' ↦ V s' t' b) s) t) (V s t a) +
        minkowski1Inner (deriv (fun t' ↦ V s t' b) t) (deriv (fun s' ↦ V s' t a) s) := by
  have hd_Vb : DifferentiableAt ℝ (fun s' ↦ deriv (fun t' ↦ V s' t' b) t) s :=
    differentiableAt_u_of_contDiffAt (contDiffAt_deriv_t (hflow.contDiffAt_frame hs ht b))
  have hd_Va : DifferentiableAt ℝ (fun s' ↦ V s' t a) s := hflow.differentiableAt_frame_u hs ht a
  have hfn : (fun s' ↦ frenetPsi V s' t a b) =
      fun s' ↦ minkowski1Inner (deriv (fun t' ↦ V s' t' b) t) (V s' t a) :=
    funext fun s' ↦ frenetPsi_def V s' t a b
  rw [hfn, (hasDerivAt_minkowski1Inner hd_Vb.hasDerivAt hd_Va.hasDerivAt).deriv,
    deriv_u_deriv_t_eq_vec (hflow.contDiffAt_frame hs ht b)]

/-- Evolution equation for the first curvature `k 0` in terms of `frenetPsi` along an inextensible
smooth Frenet flow with unit initial speed in $E_1^{m+3}$ (`n ≥ 3`). -/
theorem deriv_t_curv_zero_via_psi {m : ℕ} {ε : Fin (m + 3) → ℝ}
    {α : ℝ → ℝ → Fin (m + 3) → ℝ} {V : ℝ → ℝ → Fin (m + 3) → Fin (m + 3) → ℝ}
    {k : Fin (m + 2) → ℝ → ℝ → ℝ} {f : Fin (m + 3) → ℝ → ℝ → ℝ} {l w s t : ℝ}
    (hflow : IsSmoothFrenetFlowOn ε α V k f l w) (hinext : IsInextensibleFlowOn α l w)
    (hunit : ∀ s' ∈ Set.Icc 0 l, flowSpeed α s' 0 = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ k 0 s t') t =
      -ε 1 * deriv (fun s' ↦ frenetPsi V s' t 0 1) s +
        ε 1 * frenetPsi V s t 0 2 * k 1 s t := by
  have hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1 :=
    (hflow.isInextensibleFlowOn_iff_flowSpeed_eq_one hunit).mp hinext
  have hε := hflow.isCausalSignVec hs ht
  have hpsi := deriv_s_frenetPsi_eq hflow hs ht 0 1
  have hW : DifferentiableAt ℝ (fun t' ↦ deriv (fun s' ↦ V s' t' 1) s) t :=
    differentiableAt_t_of_contDiffAt (contDiffAt_deriv_u (hflow.contDiffAt_frame hs ht 1))
  have hg₁ : DifferentiableAt ℝ (fun t' ↦ (-ε 0 * ε 1) * k 0 s t') t :=
    (hflow.differentiableAt_curv_t hs ht 0).const_mul (-ε 0 * ε 1)
  have hg₂ : DifferentiableAt ℝ (fun t' ↦ k 1 s t') t := hflow.differentiableAt_curv_t hs ht 1
  have hterm1 : minkowski1Inner (deriv (fun t' ↦ deriv (fun s' ↦ V s' t' 1) s) t) (V s t 0) =
      -(ε 1 * deriv (fun t' ↦ k 0 s t') t) + k 1 s t * frenetPsi V s t 0 2 := by
    rw [inner_deriv_t_two_smul_frame hflow hs ht hW hg₁ hg₂ 0 0 2 fun τ hτ ↦ by
      have hi := (hasUnitFrenetFrameAt_of_flowSpeed_eq_one hflow hs hτ
        (hv s hs τ hτ)).deriv_interior (0 : Fin (m + 1))
      simpa [neg_mul] using hi]
    have h20 : (2 : Fin (m + 3)) ≠ 0 := by
      intro h; have hv2 := congr_arg Fin.val h
      dsimp at hv2; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
    simp only [↓reduceIte, h20, deriv_const_mul_field, hflow.frenetPsi_self_eq_zero hs ht 0]
    rcases isCausalSignVec_iff_eq_one_or_neg_one.mp hε 0 with h0 | h0 <;> rw [h0] <;> ring
  have huf := hasUnitFrenetFrameAt_of_flowSpeed_eq_one hflow hs ht (hv s hs t ht)
  have hterm2 :
      minkowski1Inner (deriv (fun t' ↦ V s t' 1) t) (deriv (fun s' ↦ V s' t 0) s) = 0 := by
    rw [huf.deriv_zero, minkowski1Inner_smul_right, ← frenetPsi_def,
      hflow.frenetPsi_self_eq_zero hs ht 1, mul_zero]
  rw [hterm1, hterm2, add_zero] at hpsi
  rcases isCausalSignVec_iff_eq_one_or_neg_one.mp hε 1 with h1 | h1 <;>
    rw [h1] at hpsi ⊢ <;> linarith

/-- Explicit evolution PDE for the curvature `k 0` along an inextensible smooth Frenet flow with
unit initial speed in the Minkowski plane $E_1^2$. -/
theorem deriv_t_curv_zero_dim2 {ε : Fin 2 → ℝ} {α : ℝ → ℝ → Fin 2 → ℝ}
    {V : ℝ → ℝ → Fin 2 → Fin 2 → ℝ} {k : Fin 1 → ℝ → ℝ → ℝ}
    {f : Fin 2 → ℝ → ℝ → ℝ} {l w s t : ℝ}
    (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hinext : IsInextensibleFlowOn α l w) (hunit : ∀ s' ∈ Set.Icc 0 l, flowSpeed α s' 0 = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ k 0 s t') t =
      ε 0 * ε 1 * f 1 s t * k 0 s t ^ 2 + f 0 s t * deriv (fun s' ↦ k 0 s' t) s +
        deriv (fun s' ↦ deriv (fun s'' ↦ f 1 s'' t) s') s := by
  have hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1 :=
    (hflow.isInextensibleFlowOn_iff_flowSpeed_eq_one hunit).mp hinext
  have hpsi := deriv_s_frenetPsi_eq hflow hs ht 1 0
  have hW : DifferentiableAt ℝ (fun t' ↦ deriv (fun s' ↦ V s' t' 0) s) t :=
    differentiableAt_t_of_contDiffAt (contDiffAt_deriv_u (hflow.contDiffAt_frame hs ht 0))
  have hterm1 : minkowski1Inner (deriv (fun t' ↦ deriv (fun s' ↦ V s' t' 0) s) t) (V s t 1) =
      ε 1 * deriv (fun t' ↦ k 0 s t') t := by
    rw [inner_deriv_t_one_smul_frame hflow hs ht hW (hflow.differentiableAt_curv_t hs ht 0) 1 1
      fun τ hτ ↦ (hasUnitFrenetFrameAt_of_flowSpeed_eq_one hflow hs hτ (hv s hs τ hτ)).deriv_zero]
    simp only [↓reduceIte, hflow.frenetPsi_self_eq_zero hs ht 1, mul_zero, add_zero]
  have huf := hasUnitFrenetFrameAt_of_flowSpeed_eq_one hflow hs ht (hv s hs t ht)
  have hterm2 :
      minkowski1Inner (deriv (fun t' ↦ V s t' 0) t) (deriv (fun s' ↦ V s' t 1) s) = 0 := by
    have h1last : (1 : Fin 2) = Fin.last 1 := rfl
    have h0cast : (Fin.last 0).castSucc = (0 : Fin 2) := rfl
    rw [h1last, huf.deriv_last, h0cast, minkowski1Inner_smul_right, ← frenetPsi_def,
      hflow.frenetPsi_self_eq_zero hs ht 0, mul_zero]
  rw [hterm1, hterm2, add_zero] at hpsi
  have hdf1_u := differentiableAt_s_deriv_speed hflow hs ht 1
  have hrhs_hd := (((hflow.differentiableAt_speed_u hs ht 0).hasDerivAt.mul
    (hflow.differentiableAt_curv_u hs ht 0).hasDerivAt).add hdf1_u.hasDerivAt).const_mul (ε 1)
  have hd_psi : deriv (fun s' ↦ frenetPsi V s' t 1 0) s =
      ε 1 * ((deriv (fun s' ↦ f 0 s' t) s * k 0 s t + f 0 s t * deriv (fun s' ↦ k 0 s' t) s) +
        deriv (fun s' ↦ deriv (fun s'' ↦ f 1 s'' t) s') s) := by
    rw [← hrhs_hd.deriv]
    refine deriv_eq_of_eqOn_Icc hl hs (differentiableAt_s_frenetPsi hflow hs ht 1 0)
      hrhs_hd.differentiableAt fun ξ hξ ↦ ?_
    simpa using frenetPsi_last_zero hl hflow hv hξ ht
  rw [hd_psi, deriv_s_speed_zero_of_flowSpeed_eq_one hl hflow hv hs ht] at hpsi
  rcases isCausalSignVec_iff_eq_one_or_neg_one.mp (hflow.isCausalSignVec hs ht) 1 with h1 | h1
  · rw [h1] at hpsi ⊢; linear_combination -hpsi
  · rw [h1] at hpsi ⊢; linear_combination hpsi

/-- Explicit evolution PDE for the first curvature `k 0` along an inextensible smooth Frenet flow
with unit initial speed in three-dimensional Minkowski space $E_1^3$. -/
theorem deriv_t_curv_zero_dim3 {ε : Fin 3 → ℝ} {α : ℝ → ℝ → Fin 3 → ℝ}
    {V : ℝ → ℝ → Fin 3 → Fin 3 → ℝ} {k : Fin 2 → ℝ → ℝ → ℝ}
    {f : Fin 3 → ℝ → ℝ → ℝ} {l w s t : ℝ}
    (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hinext : IsInextensibleFlowOn α l w) (hunit : ∀ s' ∈ Set.Icc 0 l, flowSpeed α s' 0 = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ k 0 s t') t =
      ε 0 * ε 1 * f 1 s t * k 0 s t ^ 2 + f 0 s t * deriv (fun s' ↦ k 0 s' t) s +
        deriv (fun s' ↦ deriv (fun s'' ↦ f 1 s'' t) s') s -
        2 * ε 1 * ε 2 * deriv (fun s' ↦ f 2 s' t) s * k 1 s t -
        ε 1 * ε 2 * f 2 s t * deriv (fun s' ↦ k 1 s' t) s -
        ε 1 * ε 2 * f 1 s t * k 1 s t ^ 2 := by
  have hv : ∀ s' ∈ Set.Icc 0 l, ∀ t' ∈ Set.Ico 0 w, flowSpeed α s' t' = 1 :=
    (hflow.isInextensibleFlowOn_iff_flowSpeed_eq_one hunit).mp hinext
  have hbase := deriv_t_curv_zero_via_psi (m := 0) hflow hinext hunit hs ht
  have hdf1_u := differentiableAt_s_deriv_speed hflow hs ht 1
  have hg_hd := (((((hflow.differentiableAt_speed_u hs ht 0).hasDerivAt.mul
    (hflow.differentiableAt_curv_u hs ht 0).hasDerivAt).const_mul (ε 1)).add
    (hdf1_u.hasDerivAt.const_mul (ε 1))).sub
    (((hflow.differentiableAt_speed_u hs ht 2).hasDerivAt.mul
      (hflow.differentiableAt_curv_u hs ht 1).hasDerivAt).const_mul (ε 2))).neg
  have hd_psi01 : deriv (fun s' ↦ frenetPsi V s' t 0 1) s =
      -((ε 1 * (deriv (fun s' ↦ f 0 s' t) s * k 0 s t + f 0 s t * deriv (fun s' ↦ k 0 s' t) s) +
          ε 1 * deriv (fun s' ↦ deriv (fun s'' ↦ f 1 s'' t) s') s) -
          ε 2 * (deriv (fun s' ↦ f 2 s' t) s * k 1 s t +
            f 2 s t * deriv (fun s' ↦ k 1 s' t) s)) := by
    rw [← hg_hd.deriv]
    refine deriv_eq_of_eqOn_Icc hl hs (differentiableAt_s_frenetPsi hflow hs ht 0 1)
      hg_hd.differentiableAt fun ξ hξ ↦ ?_
    have hi := frenetPsi_zero_interior hl hflow hv hξ ht (0 : Fin 1)
    simpa [mul_assoc] using hi
  have hpsi02 : frenetPsi V s t 0 2 =
      -(ε 2 * (f 1 s t * k 1 s t + deriv (fun s' ↦ f 2 s' t) s)) := by
    simpa using frenetPsi_zero_last hl hflow hv hs ht
  rw [hbase, hd_psi01, hpsi02, deriv_s_speed_zero_of_flowSpeed_eq_one hl hflow hv hs ht]
  rcases isCausalSignVec_iff_eq_one_or_neg_one.mp (hflow.isCausalSignVec hs ht) 1 with h1 | h1 <;>
    rw [h1] <;> ring

/-- Terminal curvature evolution PDE for `k (Fin.last (m + 1))` ($\partial k_{n-1}/\partial t$)
along an inextensible smooth Frenet flow with unit initial speed in $E_1^{m+3}$ (`n ≥ 3`). -/
theorem deriv_t_curv_last {m : ℕ} {ε : Fin (m + 3) → ℝ}
    {α : ℝ → ℝ → Fin (m + 3) → ℝ} {V : ℝ → ℝ → Fin (m + 3) → Fin (m + 3) → ℝ}
    {k : Fin (m + 2) → ℝ → ℝ → ℝ} {f : Fin (m + 3) → ℝ → ℝ → ℝ} {l w s t : ℝ}
    (hflow : IsSmoothFrenetFlowOn ε α V k f l w) (hinext : IsInextensibleFlowOn α l w)
    (hunit : ∀ s' ∈ Set.Icc 0 l, flowSpeed α s' 0 = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ k (Fin.last (m + 1)) s t') t =
      -ε (Fin.last (m + 2)) *
          deriv (fun s' ↦ frenetPsi V s' t (Fin.last m).castSucc.succ (Fin.last (m + 2))) s -
        ε (Fin.last m).castSucc.castSucc * ε (Fin.last m).castSucc.succ * ε (Fin.last (m + 2)) *
          frenetPsi V s t (Fin.last m).castSucc.castSucc (Fin.last (m + 2)) *
          k (Fin.last m).castSucc s t := by
  have hv := (hflow.isInextensibleFlowOn_iff_flowSpeed_eq_one hunit).mp hinext
  have hε := hflow.isCausalSignVec hs ht
  let a : Fin (m + 3) := (Fin.last m).castSucc.succ
  let b : Fin (m + 3) := Fin.last (m + 2)
  have ha_eq : (Fin.last (m + 1)).castSucc = a := Fin.ext (by simp [a])
  have hpsi := deriv_s_frenetPsi_eq (m := m + 1) hflow hs ht a b
  have hW : DifferentiableAt ℝ (fun t' ↦ deriv (fun s' ↦ V s' t' b) s) t :=
    differentiableAt_t_of_contDiffAt (contDiffAt_deriv_u (hflow.contDiffAt_frame hs ht b))
  have hg : DifferentiableAt ℝ (fun t' ↦ (-ε a * ε b) * k (Fin.last (m + 1)) s t') t :=
    (hflow.differentiableAt_curv_t hs ht (Fin.last (m + 1))).const_mul (-ε a * ε b)
  have hterm1 : minkowski1Inner (deriv (fun t' ↦ deriv (fun s' ↦ V s' t' b) s) t) (V s t a) =
      -(ε b * deriv (fun t' ↦ k (Fin.last (m + 1)) s t') t) := by
    rw [inner_deriv_t_one_smul_frame (m := m + 1) hflow hs ht hW hg a a fun τ hτ ↦ by
      simpa [b, ha_eq, neg_mul] using
        (hasUnitFrenetFrameAt_of_flowSpeed_eq_one (m := m + 1) hflow hs hτ
          (hv s hs τ hτ)).deriv_last]
    simp only [↓reduceIte, deriv_const_mul_field, hflow.frenetPsi_self_eq_zero hs ht a]
    rcases isCausalSignVec_iff_eq_one_or_neg_one.mp hε a with ha | ha <;> rw [ha] <;> ring
  have huf := hasUnitFrenetFrameAt_of_flowSpeed_eq_one (m := m + 1) hflow hs ht (hv s hs t ht)
  have hterm2 : minkowski1Inner (deriv (fun t' ↦ V s t' b) t) (deriv (fun s' ↦ V s' t a) s) =
      -(ε (Fin.last m).castSucc.castSucc * ε a * k (Fin.last m).castSucc s t) *
        frenetPsi V s t (Fin.last m).castSucc.castSucc b := by
    have hda := huf.deriv_interior (Fin.last m)
    rw [Fin.succ_last m, Fin.succ_last (m + 1)] at hda
    rw [hda, minkowski1Inner_add_right, minkowski1Inner_smul_right, minkowski1Inner_smul_right,
      ← frenetPsi_def, ← frenetPsi_def, hflow.frenetPsi_self_eq_zero hs ht b, mul_zero, add_zero]
  rw [hterm1, hterm2] at hpsi
  dsimp only [a, b] at hpsi
  rcases isCausalSignVec_iff_eq_one_or_neg_one.mp hε (Fin.last (m + 2)) with hb | hb <;>
    rw [hb] at hpsi ⊢ <;> linarith

section Dim4Curvature
variable {m : ℕ} {ε : Fin (m + 4) → ℝ} {α : ℝ → ℝ → Fin (m + 4) → ℝ}
  {V : ℝ → ℝ → Fin (m + 4) → Fin (m + 4) → ℝ} {k : Fin (m + 3) → ℝ → ℝ → ℝ}
  {f : Fin (m + 4) → ℝ → ℝ → ℝ} {l w s t : ℝ}

/-- Explicit evolution PDE for the first curvature `k 0` along an inextensible smooth Frenet flow
with unit initial speed in $E_1^{m+4}$ (`n ≥ 4`), featuring the trailing coupling term
`+ ε 1 * ε 3 * f 3 s t * k 1 s t * k 2 s t`. -/
theorem deriv_t_curv_zero (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hinext : IsInextensibleFlowOn α l w) (hunit : ∀ s' ∈ Set.Icc 0 l, flowSpeed α s' 0 = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ k 0 s t') t =
      ε 0 * ε 1 * f 1 s t * k 0 s t ^ 2 + f 0 s t * deriv (fun s' ↦ k 0 s' t) s +
        deriv (fun s' ↦ deriv (fun s'' ↦ f 1 s'' t) s') s -
        2 * ε 1 * ε 2 * deriv (fun s' ↦ f 2 s' t) s * k 1 s t -
        ε 1 * ε 2 * f 2 s t * deriv (fun s' ↦ k 1 s' t) s -
        ε 1 * ε 2 * f 1 s t * k 1 s t ^ 2 +
        ε 1 * ε 3 * f 3 s t * k 1 s t * k 2 s t := by
  have hv := (hflow.isInextensibleFlowOn_iff_flowSpeed_eq_one hunit).mp hinext
  have hbase := deriv_t_curv_zero_via_psi (m := m + 1) hflow hinext hunit hs ht
  have hdf1_u := differentiableAt_s_deriv_speed (m := m + 2) hflow hs ht 1
  have hg_hd := (((((hflow.differentiableAt_speed_u hs ht 0).hasDerivAt.mul
    (hflow.differentiableAt_curv_u hs ht 0).hasDerivAt).const_mul (ε 1)).add
    (hdf1_u.hasDerivAt.const_mul (ε 1))).sub
    (((hflow.differentiableAt_speed_u hs ht 2).hasDerivAt.mul
      (hflow.differentiableAt_curv_u hs ht 1).hasDerivAt).const_mul (ε 2))).neg
  have hd_psi01 : deriv (fun s' ↦ frenetPsi V s' t 0 1) s =
      -((ε 1 * (deriv (fun s' ↦ f 0 s' t) s * k 0 s t + f 0 s t * deriv (fun s' ↦ k 0 s' t) s) +
          ε 1 * deriv (fun s' ↦ deriv (fun s'' ↦ f 1 s'' t) s') s) -
          ε 2 * (deriv (fun s' ↦ f 2 s' t) s * k 1 s t +
            f 2 s t * deriv (fun s' ↦ k 1 s' t) s)) := by
    rw [← hg_hd.deriv]
    refine deriv_eq_of_eqOn_Icc hl hs (differentiableAt_s_frenetPsi (m := m + 2) hflow hs ht 0 1)
      hg_hd.differentiableAt fun ξ hξ ↦ ?_
    let r₀ : Fin (m + 2) := ⟨0, by omega⟩
    have hi := frenetPsi_zero_interior (m := m + 2) hl hflow hv hξ ht r₀
    rw [show r₀.castSucc.castSucc = (0 : Fin (m + 4)) from rfl,
      show r₀.castSucc.succ = (1 : Fin (m + 4)) from rfl,
      show r₀.succ.succ = (2 : Fin (m + 4)) from rfl,
      show r₀.castSucc = (0 : Fin (m + 3)) from rfl,
      show r₀.succ = (1 : Fin (m + 3)) from rfl] at hi
    exact hi.trans (by dsimp; ring)
  have hpsi02 : frenetPsi V s t 0 2 =
      -(ε 2 * f 1 s t * k 1 s t + ε 2 * deriv (fun s' ↦ f 2 s' t) s -
          ε 3 * f 3 s t * k 2 s t) := by
    let r₁ : Fin (m + 2) := ⟨1, by omega⟩
    have hi := frenetPsi_zero_interior (m := m + 2) hl hflow hv hs ht r₁
    have h1ss : r₁.succ.succ = (3 : Fin (m + 4)) :=
      Fin.ext (by dsimp [r₁]; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
    rw [show r₁.castSucc.castSucc = (1 : Fin (m + 4)) from rfl,
      show r₁.castSucc.succ = (2 : Fin (m + 4)) from rfl, h1ss,
      show r₁.castSucc = (1 : Fin (m + 3)) from rfl,
      show r₁.succ = (2 : Fin (m + 3)) from rfl] at hi
    exact hi
  have hdf0 := deriv_s_speed_zero_of_flowSpeed_eq_one (m := m + 2) hl hflow hv hs ht
  change deriv (fun t' ↦ k 0 s t') t =
    -ε 1 * deriv (fun s' ↦ frenetPsi V s' t 0 1) s +
      ε 1 * frenetPsi V s t 0 2 * k 1 s t at hbase
  rw [hbase, hd_psi01, hpsi02, hdf0]
  rcases isCausalSignVec_iff_eq_one_or_neg_one.mp (hflow.isCausalSignVec hs ht) 1 with h1 | h1 <;>
    rw [h1] <;> ring

/-- Predecessor-leg evolution PDE for higher curvatures `k j.castSucc.succ` (`j : Fin (m + 1)`,
representing $\partial k_{i-1}/\partial t$ for $3 \le i \le n - 1$) along an inextensible smooth
Frenet flow with unit initial speed in $E_1^{m+4}$. -/
theorem deriv_t_curv_pred (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hinext : IsInextensibleFlowOn α l w) (hunit : ∀ s' ∈ Set.Icc 0 l, flowSpeed α s' 0 = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (j : Fin (m + 1)) :
    deriv (fun t' ↦ k j.castSucc.succ s t') t =
      -ε j.castSucc.succ.succ *
          deriv (fun s' ↦ frenetPsi V s' t j.castSucc.castSucc.succ j.castSucc.succ.succ) s -
        ε j.castSucc.castSucc.castSucc * ε j.castSucc.castSucc.succ * ε j.castSucc.succ.succ *
          frenetPsi V s t j.castSucc.castSucc.castSucc j.castSucc.succ.succ *
          k j.castSucc.castSucc s t +
        ε j.castSucc.succ.succ *
          frenetPsi V s t j.castSucc.castSucc.succ j.succ.succ.succ * k j.succ.succ s t := by
  have hv := (hflow.isInextensibleFlowOn_iff_flowSpeed_eq_one hunit).mp hinext
  have hε := hflow.isCausalSignVec hs ht
  let a : Fin (m + 4) := j.castSucc.castSucc.succ
  let b : Fin (m + 4) := j.castSucc.succ.succ
  have hpsi := deriv_s_frenetPsi_eq (m := m + 2) hflow hs ht a b
  have hW : DifferentiableAt ℝ (fun t' ↦ deriv (fun s' ↦ V s' t' b) s) t :=
    differentiableAt_t_of_contDiffAt (contDiffAt_deriv_u (hflow.contDiffAt_frame hs ht b))
  have hg₁ : DifferentiableAt ℝ (fun t' ↦ (-ε a * ε b) * k j.castSucc.succ s t') t :=
    (hflow.differentiableAt_curv_t hs ht j.castSucc.succ).const_mul (-ε a * ε b)
  have hg₂ : DifferentiableAt ℝ (fun t' ↦ k j.succ.succ s t') t :=
    hflow.differentiableAt_curv_t hs ht j.succ.succ
  have hne_next : j.succ.succ.succ ≠ a := by
    intro h; have hvj := congr_arg Fin.val h; simp [a] at hvj; omega
  have hterm1 : minkowski1Inner (deriv (fun t' ↦ deriv (fun s' ↦ V s' t' b) s) t) (V s t a) =
      -(ε b * deriv (fun t' ↦ k j.castSucc.succ s t') t) +
        k j.succ.succ s t * frenetPsi V s t a j.succ.succ.succ := by
    rw [inner_deriv_t_two_smul_frame (m := m + 2) hflow hs ht hW hg₁ hg₂ a a j.succ.succ.succ
      fun τ hτ ↦ by
        simpa [a, b, neg_mul] using
          (hasUnitFrenetFrameAt_of_flowSpeed_eq_one (m := m + 2) hflow hs hτ
            (hv s hs τ hτ)).deriv_interior j.succ]
    simp only [↓reduceIte, hne_next, deriv_const_mul_field, hflow.frenetPsi_self_eq_zero hs ht a]
    rcases isCausalSignVec_iff_eq_one_or_neg_one.mp hε a with ha | ha <;> rw [ha] <;> ring
  have huf := hasUnitFrenetFrameAt_of_flowSpeed_eq_one (m := m + 2) hflow hs ht (hv s hs t ht)
  have hterm2 : minkowski1Inner (deriv (fun t' ↦ V s t' b) t) (deriv (fun s' ↦ V s' t a) s) =
      -(ε j.castSucc.castSucc.castSucc * ε a * k j.castSucc.castSucc s t) *
        frenetPsi V s t j.castSucc.castSucc.castSucc b := by
    rw [huf.deriv_interior j.castSucc, minkowski1Inner_add_right, minkowski1Inner_smul_right,
      minkowski1Inner_smul_right, ← frenetPsi_def, ← frenetPsi_def,
      hflow.frenetPsi_self_eq_zero hs ht b, mul_zero, add_zero]
  rw [hterm1, hterm2] at hpsi
  dsimp only [a, b] at hpsi
  rcases isCausalSignVec_iff_eq_one_or_neg_one.mp hε j.castSucc.succ.succ with hb | hb <;>
    rw [hb] at hpsi ⊢ <;> linarith

/-- Successor-leg evolution PDE for higher curvatures `k j.castSucc.succ` (`j : Fin (m + 1)`,
representing $\partial k_i/\partial t$ for $2 \le i \le n - 2$) along an inextensible smooth Frenet
flow with unit initial speed in $E_1^{m+4}$. -/
theorem deriv_t_curv_interior (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hinext : IsInextensibleFlowOn α l w) (hunit : ∀ s' ∈ Set.Icc 0 l, flowSpeed α s' 0 = 1)
    (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (j : Fin (m + 1)) :
    deriv (fun t' ↦ k j.castSucc.succ s t') t =
      ε j.castSucc.succ.succ *
          deriv (fun s' ↦ frenetPsi V s' t j.castSucc.succ.succ j.castSucc.castSucc.succ) s -
        ε j.castSucc.succ.succ *
          frenetPsi V s t j.succ.succ.succ j.castSucc.castSucc.succ * k j.succ.succ s t +
        ε j.castSucc.castSucc.castSucc * ε j.castSucc.castSucc.succ * ε j.castSucc.succ.succ *
          frenetPsi V s t j.castSucc.succ.succ j.castSucc.castSucc.castSucc *
          k j.castSucc.castSucc s t := by
  have hv := (hflow.isInextensibleFlowOn_iff_flowSpeed_eq_one hunit).mp hinext
  let a : Fin (m + 4) := j.castSucc.succ.succ
  let b : Fin (m + 4) := j.castSucc.castSucc.succ
  have hpsi := deriv_s_frenetPsi_eq (m := m + 2) hflow hs ht a b
  have hW : DifferentiableAt ℝ (fun t' ↦ deriv (fun s' ↦ V s' t' b) s) t :=
    differentiableAt_t_of_contDiffAt (contDiffAt_deriv_u (hflow.contDiffAt_frame hs ht b))
  have hg₁ : DifferentiableAt ℝ
      (fun t' ↦ -(ε j.castSucc.castSucc.castSucc * ε b * k j.castSucc.castSucc s t')) t :=
    ((hflow.differentiableAt_curv_t hs ht j.castSucc.castSucc).const_mul
      (ε j.castSucc.castSucc.castSucc * ε b)).neg
  have hg₂ : DifferentiableAt ℝ (fun t' ↦ k j.castSucc.succ s t') t :=
    hflow.differentiableAt_curv_t hs ht j.castSucc.succ
  have hne_prev : j.castSucc.castSucc.castSucc ≠ a := by
    intro h; have hvj := congr_arg Fin.val h; simp [a] at hvj; omega
  have hterm1 : minkowski1Inner (deriv (fun t' ↦ deriv (fun s' ↦ V s' t' b) s) t) (V s t a) =
      -(ε j.castSucc.castSucc.castSucc * ε b * k j.castSucc.castSucc s t) *
        frenetPsi V s t a j.castSucc.castSucc.castSucc +
        ε a * deriv (fun t' ↦ k j.castSucc.succ s t') t := by
    rw [inner_deriv_t_two_smul_frame (m := m + 2) hflow hs ht hW hg₁ hg₂ a
      j.castSucc.castSucc.castSucc a fun τ hτ ↦
      (hasUnitFrenetFrameAt_of_flowSpeed_eq_one (m := m + 2) hflow hs hτ
        (hv s hs τ hτ)).deriv_interior j.castSucc]
    simp only [↓reduceIte, hne_prev, hflow.frenetPsi_self_eq_zero hs ht a]; ring
  have huf := hasUnitFrenetFrameAt_of_flowSpeed_eq_one (m := m + 2) hflow hs ht (hv s hs t ht)
  have hterm2 : minkowski1Inner (deriv (fun t' ↦ V s t' b) t) (deriv (fun s' ↦ V s' t a) s) =
      k j.succ.succ s t * frenetPsi V s t j.succ.succ.succ b := by
    have hda : deriv (fun s' ↦ V s' t a) s = -(ε b * ε a * k j.castSucc.succ s t) • V s t b +
        k j.succ.succ s t • V s t j.succ.succ.succ := huf.deriv_interior j.succ
    rw [hda, minkowski1Inner_add_right, minkowski1Inner_smul_right, minkowski1Inner_smul_right,
      ← frenetPsi_def, ← frenetPsi_def, hflow.frenetPsi_self_eq_zero hs ht b, mul_zero, zero_add]
  rw [hterm1, hterm2] at hpsi
  dsimp only [a, b] at hpsi
  rcases isCausalSignVec_iff_eq_one_or_neg_one.mp (hflow.isCausalSignVec hs ht)
      j.castSucc.succ.succ with ha | ha <;>
    rw [ha] at hpsi ⊢ <;> linarith

/-- Timelike specialization (`ε 0 = -1`) of the terminal curvature evolution PDE in $E_1^{m+4}$
(`n ≥ 4`): all three normal causal signs `ε_{n-3}`, `ε_{n-2}`, `ε_{n-1}` equal `1`, so the
two-sign prefactor `-ε_{n-2} ε_{n-1}` holds verbatim. -/
theorem deriv_t_curv_last_of_timelike (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hinext : IsInextensibleFlowOn α l w) (hunit : ∀ s' ∈ Set.Icc 0 l, flowSpeed α s' 0 = 1)
    (htime : ε 0 = -1) (hs : s ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ k (Fin.last (m + 2)) s t') t =
      -(ε (Fin.last (m + 1)).castSucc.succ * ε (Fin.last (m + 3))) *
          deriv (fun s' ↦ frenetPsi V s' t (Fin.last (m + 1)).castSucc.succ (Fin.last (m + 3))) s -
        ε (Fin.last (m + 1)).castSucc.succ * ε (Fin.last (m + 3)) *
          frenetPsi V s t (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 3)) *
          k (Fin.last (m + 1)).castSucc s t := by
  rw [deriv_t_curv_last (m := m + 1) hflow hinext hunit hs ht]
  have hfr := hflow.isPseudoOrthonormalFrame (m := m + 2) hs ht
  have hp_eq : (Fin.last (m + 1)).castSucc.castSucc = (Fin.last m).castSucc.castSucc.succ :=
    Fin.ext (by simp)
  have hεp : ε (Fin.last (m + 1)).castSucc.castSucc = 1 :=
    hp_eq ▸ normal_sign_eq_one_of_timelike hfr htime (Fin.last m).castSucc.castSucc
  have hεa : ε (Fin.last (m + 1)).castSucc.succ = 1 :=
    normal_sign_eq_one_of_timelike hfr htime (Fin.last (m + 1)).castSucc
  rw [hεp, hεa]; ring

/-- Complete four-equation partial differential equation system governing the Frenet curvatures
along any smooth inextensible non-null curve flow with unit initial speed in Minkowski space
$E_1^{m+4}$ (`n ≥ 4`). -/
theorem inextensible_curvature_pde_system (hl : 0 < l)
    (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hinext : IsInextensibleFlowOn α l w) (hunit : ∀ s ∈ Set.Icc 0 l, flowSpeed α s 0 = 1) :
    ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
      (deriv (fun t' ↦ k 0 s t') t =
          ε 0 * ε 1 * f 1 s t * k 0 s t ^ 2 + f 0 s t * deriv (fun s' ↦ k 0 s' t) s +
            deriv (fun s' ↦ deriv (fun s'' ↦ f 1 s'' t) s') s -
            2 * ε 1 * ε 2 * deriv (fun s' ↦ f 2 s' t) s * k 1 s t -
            ε 1 * ε 2 * f 2 s t * deriv (fun s' ↦ k 1 s' t) s -
            ε 1 * ε 2 * f 1 s t * k 1 s t ^ 2 +
            ε 1 * ε 3 * f 3 s t * k 1 s t * k 2 s t) ∧
        (∀ j : Fin (m + 1),
          deriv (fun t' ↦ k j.castSucc.succ s t') t =
            -ε j.castSucc.succ.succ *
                deriv (fun s' ↦
                  frenetPsi V s' t j.castSucc.castSucc.succ j.castSucc.succ.succ) s -
              ε j.castSucc.castSucc.castSucc * ε j.castSucc.castSucc.succ *
                ε j.castSucc.succ.succ *
                frenetPsi V s t j.castSucc.castSucc.castSucc j.castSucc.succ.succ *
                k j.castSucc.castSucc s t +
              ε j.castSucc.succ.succ *
                frenetPsi V s t j.castSucc.castSucc.succ j.succ.succ.succ * k j.succ.succ s t) ∧
        (∀ j : Fin (m + 1),
          deriv (fun t' ↦ k j.castSucc.succ s t') t =
            ε j.castSucc.succ.succ *
                deriv (fun s' ↦
                  frenetPsi V s' t j.castSucc.succ.succ j.castSucc.castSucc.succ) s -
              ε j.castSucc.succ.succ *
                frenetPsi V s t j.succ.succ.succ j.castSucc.castSucc.succ * k j.succ.succ s t +
              ε j.castSucc.castSucc.castSucc * ε j.castSucc.castSucc.succ *
                ε j.castSucc.succ.succ *
                frenetPsi V s t j.castSucc.succ.succ j.castSucc.castSucc.castSucc *
                k j.castSucc.castSucc s t) ∧
        (deriv (fun t' ↦ k (Fin.last (m + 2)) s t') t =
          -ε (Fin.last (m + 3)) *
              deriv (fun s' ↦
                frenetPsi V s' t (Fin.last (m + 1)).castSucc.succ (Fin.last (m + 3))) s -
            ε (Fin.last (m + 1)).castSucc.castSucc * ε (Fin.last (m + 1)).castSucc.succ *
              ε (Fin.last (m + 3)) *
              frenetPsi V s t (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 3)) *
              k (Fin.last (m + 1)).castSucc s t) :=
  fun _ hs _ ht ↦
    ⟨deriv_t_curv_zero hl hflow hinext hunit hs ht,
      deriv_t_curv_pred hflow hinext hunit hs ht,
      deriv_t_curv_interior hflow hinext hunit hs ht,
      deriv_t_curv_last (m := m + 1) hflow hinext hunit hs ht⟩

end Dim4Curvature
end CurvaturePDESystem

/-! ### 4. Four-Dimensional Non-Vacuity & Sign-Separation Witness -/

section FourDimWitness

private lemma hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x)
    (h₂ : HasDerivAt f₂ d₂ x) (h₃ : HasDerivAt f₃ d₃ x) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s, f₃ s]) ![d₀, d₁, d₂, d₃] x := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁, h₂, h₃]

private lemma contDiff_vec4 {f₀ f₁ f₂ f₃ : ℝ × ℝ → ℝ}
    (h₀ : ContDiff ℝ ⊤ f₀) (h₁ : ContDiff ℝ ⊤ f₁)
    (h₂ : ContDiff ℝ ⊤ f₂) (h₃ : ContDiff ℝ ⊤ f₃) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ![f₀ p, f₁ p, f₂ p, f₃ p]) := by
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i; exacts [h₀, h₁, h₂, h₃]

/-- Non-vacuity and trailing-sign separation witness in four-dimensional Minkowski space $E_1^4$:
a unit-speed timelike helix (`k 0 = 13`, `k 1 = 200 / 13`, `k 2 = 27 / 13`) translating in the
initial binormal direction `V 0 0 3` satisfies all hypotheses of
`inextensible_curvature_pde_system` on `[0, 1] × [0, 1)`, while at `(0, 0)` its time derivative
`deriv (fun t' ↦ k 0 0 t') 0 = 0` differs from the expression with `- ε 1 * ε 3 * f 3 * k 1 * k 2`
in place of `+ ε 1 * ε 3 * f 3 * k 1 * k 2`. -/
theorem exists_inextensible_fin4_deriv_t_curv_zero_ne :
    ∃ (ε : Fin 4 → ℝ) (α : ℝ → ℝ → Fin 4 → ℝ) (V : ℝ → ℝ → Fin 4 → Fin 4 → ℝ)
      (k : Fin 3 → ℝ → ℝ → ℝ) (f : Fin 4 → ℝ → ℝ → ℝ),
      IsSmoothFrenetFlowOn ε α V k f 1 1 ∧ IsInextensibleFlowOn α 1 1 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, flowSpeed α s 0 = 1) ∧
        k 0 0 0 > 0 ∧ k 1 0 0 > 0 ∧ k 2 0 0 > 0 ∧
        deriv (fun t' ↦ k 0 0 t') 0 ≠
          ε 0 * ε 1 * f 1 0 0 * k 0 0 0 ^ 2 + f 0 0 0 * deriv (fun s' ↦ k 0 s' 0) 0 +
            deriv (fun s' ↦ deriv (fun s'' ↦ f 1 s'' 0) s') 0 -
            2 * ε 1 * ε 2 * deriv (fun s' ↦ f 2 s' 0) 0 * k 1 0 0 -
            ε 1 * ε 2 * f 2 0 0 * deriv (fun s' ↦ k 1 s' 0) 0 -
            ε 1 * ε 2 * f 1 0 0 * k 1 0 0 ^ 2 -
            ε 1 * ε 3 * f 3 0 0 * k 1 0 0 * k 2 0 0 := by
  let ε : Fin 4 → ℝ := singleTimelikeSign 0
  let c : Fin 4 → ℝ := ![0, 12 / 13, 5 / 13, 0]
  let α : ℝ → ℝ → Fin 4 → ℝ := fun s t ↦
    ![5 / 9 * Real.sinh (3 * s), 5 / 9 * Real.cosh (3 * s) + 12 / 13 * t,
      4 / 27 * Real.cos (9 * s) + 5 / 13 * t, 4 / 27 * Real.sin (9 * s)]
  let V : ℝ → ℝ → Fin 4 → Fin 4 → ℝ := fun s _ ↦
    ![![5 / 3 * Real.cosh (3 * s), 5 / 3 * Real.sinh (3 * s),
        -(4 / 3 * Real.sin (9 * s)), 4 / 3 * Real.cos (9 * s)],
      ![5 / 13 * Real.sinh (3 * s), 5 / 13 * Real.cosh (3 * s),
        -(12 / 13 * Real.cos (9 * s)), -(12 / 13 * Real.sin (9 * s))],
      ![-(4 / 3 * Real.cosh (3 * s)), -(4 / 3 * Real.sinh (3 * s)),
        5 / 3 * Real.sin (9 * s), -(5 / 3 * Real.cos (9 * s))],
      ![12 / 13 * Real.sinh (3 * s), 12 / 13 * Real.cosh (3 * s),
        5 / 13 * Real.cos (9 * s), 5 / 13 * Real.sin (9 * s)]]
  let k : Fin 3 → ℝ → ℝ → ℝ := fun j _ _ ↦ ![13, 200 / 13, 27 / 13] j
  let f : Fin 4 → ℝ → ℝ → ℝ := fun i s t ↦ ε i * minkowski1Inner c (V s t i)
  have hsh : ∀ s, HasDerivAt (fun x ↦ Real.sinh (3 * x)) (3 * Real.cosh (3 * s)) s := fun s ↦
    ((Real.hasDerivAt_sinh (3 * s)).comp s ((hasDerivAt_id s).const_mul 3)).congr_deriv (by ring)
  have hch : ∀ s, HasDerivAt (fun x ↦ Real.cosh (3 * x)) (3 * Real.sinh (3 * s)) s := fun s ↦
    ((Real.hasDerivAt_cosh (3 * s)).comp s ((hasDerivAt_id s).const_mul 3)).congr_deriv (by ring)
  have hsn : ∀ s, HasDerivAt (fun x ↦ Real.sin (9 * x)) (9 * Real.cos (9 * s)) s := fun s ↦
    ((Real.hasDerivAt_sin (9 * s)).comp s ((hasDerivAt_id s).const_mul 9)).congr_deriv (by ring)
  have hcs : ∀ s, HasDerivAt (fun x ↦ Real.cos (9 * x)) (-(9 * Real.sin (9 * s))) s := fun s ↦
    ((Real.hasDerivAt_cos (9 * s)).comp s ((hasDerivAt_id s).const_mul 9)).congr_deriv (by ring)
  have hframe : ∀ s t, IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V s t) := fun s _ ↦ by
    refine ⟨isCausalSignVec_singleTimelikeSign 0, fun a b ↦ ?_⟩
    have hyp := Real.cosh_sq_sub_sinh_sq (3 * s)
    have htr := Real.sin_sq_add_cos_sq (9 * s)
    fin_cases a <;> fin_cases b <;>
      simp only [V, ε, signedInner_apply, Fin.sum_univ_four, singleTimelikeSign_apply] <;>
      norm_num <;> nlinarith
  have huf : ∀ s t, HasUnitFrenetFrameAt ε (fun s' ↦ α s' t) (fun s' ↦ V s' t)
      (fun j s' ↦ k j s' t) s := fun s t ↦ by
    refine ⟨hframe s t, ?_, ?_, ?_, ?_⟩
    · refine (hasDerivAt_vec4 ((hsh s).const_mul (5 / 9))
        (((hch s).const_mul (5 / 9)).add (hasDerivAt_const s (12 / 13 * t)))
        (((hcs s).const_mul (4 / 27)).add (hasDerivAt_const s (5 / 13 * t)))
        ((hsn s).const_mul (4 / 27))).congr_deriv ?_
      ext i; fin_cases i <;> simp [V] <;> ring
    · refine (hasDerivAt_vec4 ((hch s).const_mul (5 / 3)) ((hsh s).const_mul (5 / 3))
        (((hsn s).const_mul (4 / 3)).neg) ((hcs s).const_mul (4 / 3))).congr_deriv ?_
      ext i; fin_cases i <;> simp [V, k] <;> ring
    · intro j; fin_cases j
      · refine (hasDerivAt_vec4 ((hsh s).const_mul (5 / 13)) ((hch s).const_mul (5 / 13))
          (((hcs s).const_mul (12 / 13)).neg)
          (((hsn s).const_mul (12 / 13)).neg)).congr_deriv ?_
        ext i; fin_cases i <;> simp [V, ε, k] <;> ring
      · refine (hasDerivAt_vec4 (((hch s).const_mul (4 / 3)).neg) (((hsh s).const_mul (4 / 3)).neg)
          ((hsn s).const_mul (5 / 3)) (((hcs s).const_mul (5 / 3)).neg)).congr_deriv ?_
        ext i; fin_cases i <;> simp [V, ε, k] <;> ring
    · refine (hasDerivAt_vec4 ((hsh s).const_mul (12 / 13)) ((hch s).const_mul (12 / 13))
        ((hcs s).const_mul (5 / 13)) ((hsn s).const_mul (5 / 13))).congr_deriv ?_
      ext i; fin_cases i <;> simp [V, ε, k, Fin.last] <;> ring
  have hspeed : ∀ s t, flowSpeed α s t = 1 := fun s t ↦ (huf s t).minkowski1Norm_deriv_eq_one
  have hs3 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sinh (3 * p.1)) :=
    Real.contDiff_sinh.comp (contDiff_const.mul contDiff_fst)
  have hc3 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cosh (3 * p.1)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)
  have hsn9 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sin (9 * p.1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)
  have hcs9 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cos (9 * p.1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have hV_cd : ∀ a : Fin 4, ContDiff ℝ ⊤ (Function.uncurry fun s' t' ↦ V s' t' a) := fun a ↦ by
    fin_cases a
    · exact contDiff_vec4 (contDiff_const.mul hc3) (contDiff_const.mul hs3)
        (contDiff_const.mul hsn9).neg (contDiff_const.mul hcs9)
    · exact contDiff_vec4 (contDiff_const.mul hs3) (contDiff_const.mul hc3)
        (contDiff_const.mul hcs9).neg (contDiff_const.mul hsn9).neg
    · exact contDiff_vec4 (contDiff_const.mul hc3).neg (contDiff_const.mul hs3).neg
        (contDiff_const.mul hsn9) (contDiff_const.mul hcs9).neg
    · exact contDiff_vec4 (contDiff_const.mul hs3) (contDiff_const.mul hc3)
        (contDiff_const.mul hcs9) (contDiff_const.mul hsn9)
  have hflow : IsSmoothFrenetFlowOn ε α V k f 1 1 := by
    refine ⟨fun t _ s _ ↦ (huf s t).hasFrenetFrameAt, fun s _ t _ ↦ ?_, fun s _ t _ ↦ ?_⟩
    · refine (hasDerivAt_vec4 (hasDerivAt_const t _)
        ((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul (12 / 13)))
        ((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul (5 / 13)))
        (hasDerivAt_const t _)).congr_deriv ?_
      rw [show (0 : ℝ) + 12 / 13 * 1 = 12 / 13 by ring, show (0 : ℝ) + 5 / 13 * 1 = 5 / 13 by ring]
      change c = ∑ i : Fin 4, f i s t • V s t i
      conv_lhs =>
        rw [eq_sum_dualOneForm_smul (isCausalSignVec_singleTimelikeSign 0) (hframe s t) c]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [dualOneForm_apply, ← minkowski1Inner_def]
    · refine ⟨(contDiff_vec4 (contDiff_const.mul hs3)
        ((contDiff_const.mul hc3).add (contDiff_const.mul contDiff_snd))
        ((contDiff_const.mul hcs9).add (contDiff_const.mul contDiff_snd))
        (contDiff_const.mul hsn9)).contDiffAt,
        fun i ↦ (hV_cd i).contDiffAt, fun _ ↦ contDiffAt_const, fun i ↦ ?_⟩
      have hsum : ContDiff ℝ ⊤
          (fun p : ℝ × ℝ ↦ ε i * ∑ r : Fin 4, singleTimelikeSign 0 r * c r * V p.1 p.2 i r) :=
        contDiff_const.mul (ContDiff.sum fun r _ ↦
          contDiff_const.mul ((contDiff_pi.mp (hV_cd i)) r))
      refine hsum.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
      change f i p.1 p.2 = _; dsimp only [f]; rw [minkowski1Inner_def, signedInner_apply]
  have hinext : IsInextensibleFlowOn α 1 1 :=
    isInextensibleFlowOn_of_flowSpeed_eq_one
      (fun s hs t ht ↦ hflow.differentiableAt_flowSpeed_t hs ht)
      fun s _ t _ ↦ hspeed s t
  have hunit : ∀ s ∈ Set.Icc (0 : ℝ) 1, flowSpeed α s 0 = 1 := fun s _ ↦ hspeed s 0
  refine ⟨ε, α, V, k, f, hflow, hinext, hunit,
    by norm_num [k], by norm_num [k], by norm_num [k], fun hbad ↦ ?_⟩
  have heq := deriv_t_curv_zero (m := 0) zero_lt_one hflow hinext hunit
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Set.Ico 0 1)
  have hdiff : 2 * ε 1 * ε 3 * f 3 0 0 * k 1 0 0 * k 2 0 0 = 0 := by linarith
  have hf3 : f 3 0 0 = 1 := by simp [f, ε, c, V, minkowski1Inner_succ, Fin.sum_univ_three]; norm_num
  rw [hf3, show ε 1 = 1 by simp [ε], show ε 3 = 1 by simp [ε]] at hdiff; norm_num [k] at hdiff
end FourDimWitness
end Papers.arxiv_1302_6082
