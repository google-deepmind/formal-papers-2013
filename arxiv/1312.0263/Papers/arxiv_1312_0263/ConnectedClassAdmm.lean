module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. C. Mota, "Communication-Efficient
   Algorithms For Distributed Optimization", arXiv:1312.0263 (v1), https://arxiv.org/abs/1312.0263.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.HanYuanAdmm
public import Papers.arxiv_1312_0263.GraphSetup

import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Connected-Class Distributed ADMM (`arXiv:1312.0263v1`)

Formalization of Chapters 4.1 & 4.3.1 of João F. C. Mota (`arXiv:1312.0263v1`, Public Domain):
connected-variable edgewise reformulation, color-block multi-block ADMM, node-parallel decoupling,
Algorithm 5 (`Alg:Conn`), global-variable specialization, convergence under standard Lean axioms,
counterexamples, and non-global witnesses.

## Main declarations
- **Reformulation (`Eq:PartialManip1`)**: `PartialNodeCopies`, `PartialNodeObjs`,
  `IsPartialConsensus`, `partialCopy`, `isPartialConsensus_iff_exists_global`, `partialCopyObj`,
  `isMinOn_primalObjective_iff_isMinOn_partialCopyObj`.
- **Color blocks (`Eq:PartialManip2`, `Eq:PartialStructureMatrices`)**: `ConnColorBlock`,
  `ConnEdgeSpace`, `connColorPackEquiv`, `connBlockObj`, `connBlockLinMap`,
  `sum_connBlockLinMap_apply`, `isMultiBlockFeasible_connBlockLinMap_iff`,
  `norm_sq_connBlockLinMap`, `inner_connBlockLinMap_of_ne`, `connBlockLinMap_injective`,
  `colorMaxVarDegree`, `opNorm_connBlockLinMap_sq_le`.
- **Decoupling (`Lem:EquivalenceNodesC1`) & `Alg:Conn`**: `signedEdgeDual`, `aggEdgeDual`,
  `cadmmVec`, `cadmmNodeSubObj`, `IsCadmmNodeMin`, `cadmmGammaUpdate`, `IsCadmmSeq`, `cadmmSweep`,
  `cadmmStep`, `cadmmIter`, `isCadmmSeq_cadmmIter`, `eq_cadmmIter_of_isCadmmSeq`,
  `connBlockSubObj_eq_sum_nodeSubObj`, `lemma_equivalenceNodesC1`,
  `isMultiBlockSubMin_connBlock_iff`, `isCadmmSeq_iff_exists_multiBlockAdmmSeq`,
  `cadmmNodeSubObj_of_isGlobalVariable`, `cadmmGammaUpdate_of_isGlobalVariable`.
- **Convergence (`Teo:ConnectedConvergence`), counterexamples & witnesses**: `IsConnectedClassKKT`,
  `exists_isMultiBlockKKT_of_isConnectedClassKKT`, `connBlockObj_isProper`,
  `connBlockObj_lowerSemicontinuous`, `connBlockObj_convex_epigraph`,
  `connBlockObj_isStrongConvexEReal`, `exists_isCadmmSeq_of_injective`,
  `exists_isCadmmSeq_of_strongConvex`, `cadmm_connected_convergence_twoColor`,
  `cadmm_connected_convergence_strongConvex`, `cadmm_connected_convergence`,
  `connBlockObj_strongConvex_sum_counterexample`, `connBlockLinMap_not_injective_of_card_one`,
  `path3_connected_twoColor_witness`, `star4_connected_threeColor_witness`.

## Source correspondence and formalization notes
`02-MainMatter/partialClass.tex`: lines 7–35 (Section 4.1) and 896–1230 (Section 4.3, Lemma 4.6,
Algorithm 5, Theorem 4.7). Formalization notes: Theorem 4.7(b) (Eq. (4.41), lines 1199–1202, 1215)
states $\sum_{p \in \mathcal{C}_c} \mu_p$ instead of the sharp product-norm modulus
$\min_{p \in \mathcal{C}_c} \mu_p$ (`connBlockObj_strongConvex_sum_counterexample`; repaired in
`cadmm_connected_convergence`), and both parts (a) and (b) inherit the primal KKT qualification
`IsConnectedClassKKT`. `connBlockLinMap_not_injective_of_card_one` verifies Footnote 1 (line 1213):
$|\mathcal{V}_l| = 1$ yields $D_{p,l} = 0$ and non-injective $\bar{A}^c$.
-/
@[expose] public section
namespace Papers.arxiv_1312_0263
open Filter Finset Matrix Optimization SimpleGraph Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace
/-- Node-indexed local Euclidean copy family `p ↦ x_{S_p}^{(p)}`. -/
abbrev PartialNodeCopies {V ι : Type*} (S : V → Finset ι) := ∀ p : V, EuclideanSpace ℝ (S p)
/-- Node-indexed local objective family `p ↦ f_p`. -/
abbrev PartialNodeObjs {V ι : Type*} (S : V → Finset ι) := ∀ p : V, EuclideanSpace ℝ (S p) → EReal
/-! ### Private Helpers -/
section PrivateHelpers
private lemma coe_finset_sum_ereal {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ i ∈ s, (g i : EReal)) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih, EReal.coe_add]
private lemma sum_ne_bot_of_forall {α : Type*} (s : Finset α) (g : α → EReal)
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ :=
  Finset.sum_induction g (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) (by simp) hg
private lemma sum_ne_top_of_forall {α : Type*} (s : Finset α) (g : α → EReal)
    (hg : ∀ i ∈ s, g i ≠ ⊤) : ∑ i ∈ s, g i ≠ ⊤ :=
  Finset.sum_induction g (· ≠ ⊤) (fun _ _ ha hb ↦ EReal.add_ne_top ha hb) (by simp) hg
private lemma ereal_add_le_add_const_iff {c : EReal} (hcb : c ≠ ⊥) (hct : c ≠ ⊤) {a b : EReal} :
    a + c ≤ b + c ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
  rcases eq_or_ne b ⊤ with rfl | hbt; · exact le_top
  rcases eq_or_ne a ⊤ with rfl | hat
  · rw [EReal.top_add_of_ne_bot hcb, top_le_iff] at h; exact absurd h (EReal.add_ne_top hbt hct)
  rcases eq_or_ne a ⊥ with rfl | hab; · exact bot_le
  rcases eq_or_ne b ⊥ with rfl | hbb
  · rw [EReal.bot_add, le_bot_iff, EReal.add_eq_bot_iff] at h
    exact (hab (h.resolve_right hcb)).elim
  lift a to ℝ using ⟨hat, hab⟩; lift b to ℝ using ⟨hbt, hbb⟩; lift c to ℝ using ⟨hct, hcb⟩
  exact_mod_cast le_of_add_le_add_right (a := c) (by exact_mod_cast h)
private lemma sum_ereal_toReal {α : Type*} (s : Finset α) (g : α → EReal)
    (hbot : ∀ i ∈ s, g i ≠ ⊥) (htop : ∀ i ∈ s, g i ≠ ⊤) :
    (∑ i ∈ s, g i).toReal = ∑ i ∈ s, (g i).toReal := by
  rw [show (∑ i ∈ s, g i) = ((∑ i ∈ s, (g i).toReal : ℝ) : EReal) by
    rw [← coe_finset_sum_ereal]
    exact sum_congr rfl fun i hi ↦ (EReal.coe_toReal (htop i hi) (hbot i hi)).symm]
  exact EReal.toReal_coe _
private lemma sum_ereal_eq_top_of_mem {α : Type*} (s : Finset α) (g : α → EReal)
    (hbot : ∀ i ∈ s, g i ≠ ⊥) {i : α} (hi : i ∈ s) (htop : g i = ⊤) : ∑ j ∈ s, g j = ⊤ := by
  classical
  rw [← add_sum_erase s g hi, htop, EReal.top_add_of_ne_bot]
  exact sum_ne_bot_of_forall _ _ fun j hj ↦ hbot j (mem_of_mem_erase hj)
private lemma isMinOn_sum_ereal_iff_pi {α : Type*} [Fintype α] {E : α → Type*}
    (g : ∀ i : α, E i → EReal) (hbot : ∀ i y, g i y ≠ ⊥) (htop : ∀ i, ∃ y, g i y ≠ ⊤)
    (u : ∀ i : α, E i) : (∀ u' : ∀ i : α, E i, ∑ i : α, g i (u i) ≤ ∑ i : α, g i (u' i)) ↔
      ∀ i : α, ∀ v : E i, g i (u i) ≤ g i v := by
  classical
  refine ⟨fun hu ↦ ?_, fun hu u' ↦ sum_le_sum fun i _ ↦ hu i (u' i)⟩
  choose u₀ hu₀ using htop
  have hst := ne_top_of_le_ne_top (sum_ne_top_of_forall univ _ fun i _ ↦ hu₀ i) (hu u₀)
  have hut : ∀ i : α, g i (u i) ≠ ⊤ := fun i hi ↦
    hst (sum_ereal_eq_top_of_mem univ (fun j ↦ g j (u j)) (fun j _ ↦ hbot j _) (mem_univ i) hi)
  intro i v; have hle := hu (Function.update u i v)
  have hupd : ∑ j ∈ univ.erase i, g j (Function.update u i v j) = ∑ j ∈ univ.erase i, g j (u j) :=
    sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [← add_sum_erase univ (fun j ↦ g j (u j)) (mem_univ i),
    ← add_sum_erase univ (fun j ↦ g j (Function.update u i v j)) (mem_univ i),
    Function.update_self, hupd] at hle
  exact (ereal_add_le_add_const_iff (sum_ne_bot_of_forall _ _ fun j _ ↦ hbot j (u j))
    (sum_ne_top_of_forall _ _ fun j _ ↦ hut j)).mp hle
private lemma norm_sq_piLp2_eq_sum {α : Type*} [Fintype α] {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] (x : PiLp 2 E) :
    ‖x‖ ^ 2 = ∑ i : α, ‖x i‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp
private lemma real_inner_euclidean_eq_sum {α : Type*} [Fintype α] (x y : EuclideanSpace ℝ α) :
    ⟪x, y⟫_ℝ = ∑ i : α, x i * y i := by rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]
private lemma norm_sq_euclidean_eq_sum {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) :
    ‖x‖ ^ 2 = ∑ i : α, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_euclidean_eq_sum]; simp [sq]
private lemma sum_varColorClass_eq_sum_colorClass {V ι : Type*} [Fintype V] [DecidableEq ι]
    {G : SimpleGraph V} {C : ℕ} {S : V → Finset ι} {col : G.Coloring (Fin C)} {l : ι} {c : Fin C}
    (g : ∀ p : colorClass col c, l ∈ S p.1 → ℝ) :
    (∑ q : varColorClass S col l c,
        g ⟨q.1.1, mem_colorClass.mpr (mem_varColorClass.mp q.2)⟩ (mem_varNodes.mp q.1.2)) =
      ∑ p : colorClass col c, if hl : l ∈ S p.1 then g p hl else 0 :=
  sum_bij_ne_zero (fun q _ _ ↦ ⟨q.1.1, mem_colorClass.mpr (mem_varColorClass.mp q.2)⟩)
    (fun _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
    (fun p _ hp ↦ have hlp : l ∈ S p.1 := by by_contra hn; exact hp (by simp [hn])
      ⟨⟨⟨p.1, mem_varNodes.mpr hlp⟩, mem_varColorClass.mpr (mem_colorClass.mp p.2)⟩,
        mem_univ _, by simpa [hlp] using hp, rfl⟩) (fun q _ _ ↦ by simp [mem_varNodes.mp q.1.2])
private lemma sum_univ_dite_mem_eq_sum_coe {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (g : ∀ l : ι, l ∈ s → ℝ) : (∑ l : ι, if hl : l ∈ s then g l hl else 0) = ∑ l : s, g l.1 l.2 :=
  (sum_bij_ne_zero (fun l _ _ ↦ l.1) (fun _ _ _ ↦ mem_univ _) (fun _ _ _ _ _ _ h ↦ Subtype.ext h)
    (fun l _ hl ↦ have hls : l ∈ s := by by_contra hn; exact hl (by simp [hn])
      ⟨⟨l, hls⟩, mem_univ _, by simpa [hls] using hl, rfl⟩) (fun l _ _ ↦ by simp [l.2])).symm
end PrivateHelpers

/-! ### 1. Connected-Variable Edge Reformulation (`Eq:PartialManip1`) -/
section ConnectedReformulation
variable {V ι : Type*}
/-- Edgewise partial consensus (`Eq:PartialManip1`): adjacent nodes sharing `l` agree on `x_l`. -/
def IsPartialConsensus (G : SimpleGraph V) (S : V → Finset ι) (x : PartialNodeCopies S) : Prop :=
  ∀ (l : ι) (i j : V) (hi : l ∈ S i) (hj : l ∈ S j), G.Adj i j → x i ⟨l, hi⟩ = x j ⟨l, hj⟩
@[simp, grind =] lemma isPartialConsensus_iff {G : SimpleGraph V} {S : V → Finset ι}
    {x : PartialNodeCopies S} : IsPartialConsensus G S x ↔
      ∀ (l : ι) (i j : V) (hi : l ∈ S i) (hj : l ∈ S j), G.Adj i j → x i ⟨l, hi⟩ = x j ⟨l, hj⟩ :=
  Iff.rfl
/-- Local replicated copy `p ↦ (l ↦ z l)` in `EuclideanSpace ℝ (S p)` for `z : ι → ℝ`. -/
noncomputable def partialCopy (S : V → Finset ι) (z : ι → ℝ) (p : V) : EuclideanSpace ℝ (S p) :=
  WithLp.toLp 2 (fun l : S p ↦ z l.1)
@[simp, grind =] lemma partialCopy_apply (S : V → Finset ι) (z : ι → ℝ) (p : V) (l : S p) :
    partialCopy S z p l = z l.1 := rfl
lemma isPartialConsensus_partialCopy (G : SimpleGraph V) (S : V → Finset ι) (z : ι → ℝ) :
    IsPartialConsensus G S (partialCopy S z) := fun _ _ _ _ _ _ ↦ rfl
/-- Under `IsConnectedVariable G S`, edgewise partial consensus iff `x` comes from global `z`. -/
theorem isPartialConsensus_iff_exists_global [Fintype V] {G : SimpleGraph V} {S : V → Finset ι}
    (hS : IsConnectedVariable G S) (x : PartialNodeCopies S) :
    IsPartialConsensus G S x ↔ ∃ z : ι → ℝ, ∀ (p : V) (l : S p), x p l = z l.1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ l i j hi hj _ ↦ (hz i ⟨l, hi⟩).trans (hz j ⟨l, hj⟩).symm⟩
  choose p₀ hp₀ using hS.isWellFormulated
  have hwalk : ∀ (l : ι) (u v : varNodes S l), (varSubgraph G S l).Walk u v →
      x u.1 ⟨l, mem_varNodes.mp u.2⟩ = x v.1 ⟨l, mem_varNodes.mp v.2⟩ := fun l u v w ↦ by
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih => exact (hx l a.1 b.1 (mem_varNodes.mp a.2) (mem_varNodes.mp b.2)
        ((varSubgraph_adj G S l a b).mp hadj)).trans ih
  refine ⟨fun l ↦ x (p₀ l) ⟨l, hp₀ l⟩, fun p ⟨l, hlp⟩ ↦ ?_⟩
  obtain ⟨w⟩ := (isConnectedComponent_iff G S l).mp (hS l)
    ⟨p, mem_varNodes.mpr hlp⟩ ⟨p₀ l, mem_varNodes.mpr (hp₀ l)⟩
  exact hwalk l _ _ w
/-- Sum-of-node-costs objective on local Euclidean copies (`Eq:PartialManip1`). -/
noncomputable def partialCopyObj [Fintype V] (S : V → Finset ι) (f : PartialNodeObjs S)
    (x : PartialNodeCopies S) : EReal := ∑ p : V, f p (x p)
lemma partialCopyObj_def [Fintype V] (S : V → Finset ι) (f : PartialNodeObjs S)
    (x : PartialNodeCopies S) : partialCopyObj S f x = ∑ p : V, f p (x p) := rfl
@[simp] theorem partialCopyObj_partialCopy [Fintype V] (S : V → Finset ι) (f : PartialNodeObjs S)
    (z : ι → ℝ) : partialCopyObj S f (partialCopy S z) =
      primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u)) z := rfl
/-- Equivalence of global minimizers between `(P)` and `Eq:PartialManip1`. -/
theorem isMinOn_primalObjective_iff_isMinOn_partialCopyObj [Fintype V] {G : SimpleGraph V}
    {S : V → Finset ι} (hS : IsConnectedVariable G S) (f : PartialNodeObjs S) (z : ι → ℝ) :
    IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ z ↔
      IsMinOn (partialCopyObj S f) { x | IsPartialConsensus G S x } (partialCopy S z) := by
  refine ⟨fun hz x hx ↦ ?_, fun hx z' _ ↦ ?_⟩
  · obtain ⟨z', hz'⟩ := (isPartialConsensus_iff_exists_global hS x).mp hx
    change partialCopyObj S f (partialCopy S z) ≤ partialCopyObj S f x
    rw [show x = partialCopy S z' from funext fun p ↦ by ext l; exact hz' p l,
      partialCopyObj_partialCopy, partialCopyObj_partialCopy]; exact hz (Set.mem_univ z')
  · change primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u)) z ≤ _
    rw [← partialCopyObj_partialCopy, ← partialCopyObj_partialCopy]
    exact hx (isPartialConsensus_partialCopy G S z')
end ConnectedReformulation

/-! ### 2. Color-Block Partitioned Formulation and Incidence Operators -/
section ColorBlockFormulation
variable {V ι : Type*} [Fintype V]
/-- Product Hilbert space for color block `c`: local copies held by `colorClass col c`. -/
abbrev ConnColorBlock {G : SimpleGraph V} {C : ℕ} (S : V → Finset ι)
    (col : G.Coloring (Fin C)) (c : Fin C) : Type _ :=
  PiLp 2 (fun p : colorClass col c ↦ EuclideanSpace ℝ (S p.1))
/-- Product Hilbert space of oriented component-subgraph edges. -/
abbrev ConnEdgeSpace [LinearOrder V] (G : SimpleGraph V) (S : V → Finset ι) : Type _ :=
  PiLp 2 (fun l : ι ↦ EuclideanSpace ℝ (OrientedEdge (varSubgraph G S l)))
section BlockPacking
variable {G : SimpleGraph V} {C : ℕ} (S : V → Finset ι) (col : G.Coloring (Fin C))
/-- Pack/unpack bijection between node-indexed local copies and color-block vectors. -/
noncomputable def connColorPackEquiv :
    PartialNodeCopies S ≃ ∀ c : Fin C, ConnColorBlock S col c where
  toFun x c := WithLp.toLp 2 (fun p : colorClass col c ↦ x p.1)
  invFun y p := y (col p) ⟨p, mem_colorClass.mpr rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext c; ext ⟨p, hp⟩ l
    have haux : ∀ (c' : Fin C) (h' : col p = c') (hc' : c' = c),
        (y c' ⟨p, mem_colorClass.mpr h'⟩).ofLp l =
          (y c ⟨p, mem_colorClass.mpr (h'.trans hc')⟩).ofLp l := by rintro c' h' rfl; rfl
    exact haux (col p) rfl (mem_colorClass.mp hp)
@[simp, grind =] lemma connColorPackEquiv_apply (x : PartialNodeCopies S) (c : Fin C)
    (p : colorClass col c) : connColorPackEquiv S col x c p = x p.1 := rfl
@[simp, grind =] lemma connColorPackEquiv_symm_apply (y : ∀ c : Fin C, ConnColorBlock S col c)
    (p : V) : (connColorPackEquiv S col).symm y p = y (col p) ⟨p, mem_colorClass.mpr rfl⟩ := rfl
/-- Separable color-block objective $\sum_{p \in \mathcal{C}_c} f_p(x_{S_p}^{(p)})$. -/
noncomputable def connBlockObj (f : PartialNodeObjs S) (c : Fin C)
    (xc : ConnColorBlock S col c) : EReal := ∑ p : colorClass col c, f p.1 (xc p)
lemma connBlockObj_def (f : PartialNodeObjs S) (c : Fin C) (xc : ConnColorBlock S col c) :
    connBlockObj S col f c xc = ∑ p : colorClass col c, f p.1 (xc p) := rfl
/-- Summing `connBlockObj` over all colors `c : Fin C` recovers `partialCopyObj`. -/
theorem multiBlockObj_connBlockObj_eq_partialCopyObj (f : PartialNodeObjs S)
    (x : PartialNodeCopies S) :
    multiBlockObj (connBlockObj S col f) (connColorPackEquiv S col x) = partialCopyObj S f x := by
  rw [multiBlockObj_def, partialCopyObj_def]; simp_rw [connBlockObj_def, connColorPackEquiv_apply]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := col) (fun _ _ ↦ mem_univ _)
    (fun p : V ↦ f p (x p))]
  exact sum_congr rfl fun c _ ↦ by
    rw [sum_coe_sort (colorClass col c) (fun p ↦ f p (x p)), colorClass_def]
/-- Componentwise extraction of color-`c` coordinates for component `l`. -/
noncomputable def connBlockCompVec (l : ι) (c : Fin C) (xc : ConnColorBlock S col c) :
    varColorClass S col l c → ℝ :=
  fun q ↦ xc ⟨q.1.1, mem_colorClass.mpr (mem_varColorClass.mp q.2)⟩ ⟨l, mem_varNodes.mp q.1.2⟩
end BlockPacking
/-- Maximum induced degree $\max_{p \in \mathcal{C}_c,\, l \in S_p} D_{p,l}$ for color `c`. -/
noncomputable def colorMaxVarDegree (G : SimpleGraph V) (S : V → Finset ι) {C : ℕ}
    (col : G.Coloring (Fin C)) (c : Fin C) : ℕ :=
  (colorClass col c).sup (fun p ↦ (S p).sup (fun l ↦ varDegree G S p l))
lemma colorMaxVarDegree_def (G : SimpleGraph V) (S : V → Finset ι) {C : ℕ}
    (col : G.Coloring (Fin C)) (c : Fin C) : colorMaxVarDegree G S col c =
      (colorClass col c).sup (fun p ↦ (S p).sup (fun l ↦ varDegree G S p l)) := rfl
/-- Under `IsConnectedVariable G S` and `∀ l, 2 ≤ (varNodes S l).card`, `0 < varDegree G S p l`. -/
lemma varDegree_pos_of_isConnectedVariable {G : SimpleGraph V} {S : V → Finset ι}
    (hS : IsConnectedVariable G S) (hcard : ∀ l : ι, 2 ≤ (varNodes S l).card)
    {p : V} {l : ι} (hlp : l ∈ S p) : 0 < varDegree G S p l := by
  classical
  have : Nontrivial (varNodes S l) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]; exact one_lt_two.trans_le (hcard l)
  have hdeg := ((isConnectedComponent_iff G S l).mp (hS l)).preconnected.degree_pos_of_nontrivial
    ⟨p, mem_varNodes.mpr hlp⟩
  rwa [degree_varSubgraph_eq_varDegree G S l ⟨p, mem_varNodes.mpr hlp⟩] at hdeg
section IncidenceOperators
variable [LinearOrder V] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
  {C : ℕ} (col : G.Coloring (Fin C))
/-- Continuous linear map $\bar{A}^c = \mathrm{diag}(\bar{A}_1^c, \dots, \bar{A}_n^c)$. -/
noncomputable def connBlockLinMap (c : Fin C) : ConnColorBlock S col c →L[ℝ] ConnEdgeSpace G S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun xc ↦ WithLp.toLp 2 fun l : ι ↦ WithLp.toLp 2
        ((varColorIncidence G S col l c) *ᵥ connBlockCompVec S col l c xc)
      map_add' := fun x y ↦ by
        ext l e; change ((varColorIncidence G S col l c) *ᵥ (connBlockCompVec S col l c x +
          connBlockCompVec S col l c y)) e = _; rw [Matrix.mulVec_add, Pi.add_apply]; rfl
      map_smul' := fun r x ↦ by
        ext l e; change ((varColorIncidence G S col l c) *ᵥ (r • connBlockCompVec S col l c x)) e
          = _; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; rfl }
@[simp] theorem connBlockLinMap_apply (c : Fin C) (xc : ConnColorBlock S col c) (l : ι)
    (e : OrientedEdge (varSubgraph G S l)) : connBlockLinMap G S col c xc l e =
      ((varColorIncidence G S col l c) *ᵥ connBlockCompVec S col l c xc) e := rfl
/-- Explicit single-edge entry formula for `connBlockLinMap`. -/
theorem connBlockLinMap_apply_eq_ite (c : Fin C) (xc : ConnColorBlock S col c) (l : ι)
    (e : OrientedEdge (varSubgraph G S l)) :
    connBlockLinMap G S col c xc l e =
      (if h1 : col e.1.1.1 = c then
        xc ⟨e.1.1.1, mem_colorClass.mpr h1⟩ ⟨l, mem_varNodes.mp e.1.1.2⟩ else 0) -
      (if h2 : col e.1.2.1 = c then
        xc ⟨e.1.2.1, mem_colorClass.mpr h2⟩ ⟨l, mem_varNodes.mp e.1.2.2⟩ else 0) := by
  rw [connBlockLinMap_apply, Matrix.mulVec, dotProduct]
  have ht : ∀ q : varColorClass S col l c,
      varColorIncidence G S col l c e q * connBlockCompVec S col l c xc q =
        (if q.1 = e.1.1 then connBlockCompVec S col l c xc q else 0) -
        (if q.1 = e.1.2 then connBlockCompVec S col l c xc q else 0) := fun q ↦ by
    rw [varColorIncidence_apply, incidenceMatrix_apply]
    by_cases h1 : q.1 = e.1.1; · simp [h1, e.ne]
    by_cases h2 : q.1 = e.1.2 <;> simp [h1, h2, e.ne.symm]
  have hend : ∀ u : varNodes S l,
      (∑ q : varColorClass S col l c, if q.1 = u then connBlockCompVec S col l c xc q else 0) =
        if hu : col u.1 = c then xc ⟨u.1, mem_colorClass.mpr hu⟩ ⟨l, mem_varNodes.mp u.2⟩
        else 0 := fun u ↦ by
    by_cases hu : col u.1 = c
    · rw [sum_eq_single (⟨u, mem_varColorClass.mpr hu⟩ : varColorClass S col l c)
        (fun q _ hne ↦ by simp [show q.1 ≠ u from fun h ↦ hne (Subtype.ext h)])
        (fun hm ↦ absurd (mem_univ _) hm)]; simp [hu, connBlockCompVec]
    · rw [dite_eq_right hu]; exact sum_eq_zero fun q _ ↦ by
        simp [show q.1 ≠ u from fun h ↦ hu (h ▸ mem_varColorClass.mp q.2)]
  simp_rw [ht, sum_sub_distrib, hend]
/-- Summing `connBlockLinMap` over all colors yields the edgewise difference. -/
theorem sum_connBlockLinMap_apply (x : PartialNodeCopies S) (l : ι)
    (e : OrientedEdge (varSubgraph G S l)) :
    (∑ c : Fin C, connBlockLinMap G S col c (connColorPackEquiv S col x c)) l e =
      x e.1.1.1 ⟨l, mem_varNodes.mp e.1.1.2⟩ - x e.1.2.1 ⟨l, mem_varNodes.mp e.1.2.2⟩ := by
  have heval : ∀ (s : Finset (Fin C)) (g : Fin C → ConnEdgeSpace G S),
      (∑ c ∈ s, g c) l e = ∑ c ∈ s, g c l e := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact congrArg (_ + ·) ih
  rw [heval]; simp_rw [connBlockLinMap_apply_eq_ite, connColorPackEquiv_apply, sum_sub_distrib]
  congr 1 <;> [rw [sum_eq_single (col e.1.1.1) (fun _ _ hc ↦ by simp [hc.symm])
      (fun hm ↦ absurd (mem_univ _) hm)];
    rw [sum_eq_single (col e.1.2.1) (fun _ _ hc ↦ by simp [hc.symm])
      (fun hm ↦ absurd (mem_univ _) hm)]] <;> simp
/-- Multi-block linear feasibility `∑ c, A_c x_c = 0` is equivalent to `IsPartialConsensus`. -/
theorem isMultiBlockFeasible_connBlockLinMap_iff (x : PartialNodeCopies S) :
    IsMultiBlockFeasible (connBlockLinMap G S col) 0 (connColorPackEquiv S col x) ↔
      IsPartialConsensus G S x := by
  rw [isMultiBlockFeasible_def, isPartialConsensus_iff]
  refine ⟨fun hfeas l i j hi hj hadj ↦ ?_, fun hcons ↦ ?_⟩
  · rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
    · have he := congrArg (fun z : ConnEdgeSpace G S ↦
        z l ⟨(⟨i, mem_varNodes.mpr hi⟩, ⟨j, mem_varNodes.mpr hj⟩), hlt, hadj⟩) hfeas
      rw [sum_connBlockLinMap_apply] at he; exact sub_eq_zero.mp he
    · have he := congrArg (fun z : ConnEdgeSpace G S ↦
        z l ⟨(⟨j, mem_varNodes.mpr hj⟩, ⟨i, mem_varNodes.mpr hi⟩), hlt, hadj.symm⟩) hfeas
      rw [sum_connBlockLinMap_apply] at he; exact (sub_eq_zero.mp he).symm
  · ext l e; rw [sum_connBlockLinMap_apply]
    exact sub_eq_zero.mpr (hcons l e.1.1.1 e.1.2.1
      (mem_varNodes.mp e.1.1.2) (mem_varNodes.mp e.1.2.2) e.adj)
/-- Squared-norm identity (`Eq:AppSecondTerm_2`–`Eq:AppSecondTerm_4`). -/
theorem norm_sq_connBlockLinMap (c : Fin C) (xc : ConnColorBlock S col c) :
    ‖connBlockLinMap G S col c xc‖ ^ 2 =
      ∑ p : colorClass col c, ∑ l : S p.1, (varDegree G S p.1 l.1 : ℝ) * (xc p l) ^ 2 := by
  classical
  rw [norm_sq_piLp2_eq_sum]
  simp_rw [show ∀ l : ι, ‖connBlockLinMap G S col c xc l‖ ^ 2 = ∑ p : colorClass col c,
      if hl : l ∈ S p.1 then (varDegree G S p.1 l : ℝ) * (xc p ⟨l, hl⟩) ^ 2 else 0 from fun l ↦ by
    rw [norm_sq_euclidean_eq_sum]; set B := varColorIncidence G S col l c
    set v := connBlockCompVec S col l c xc; simp_rw [connBlockLinMap_apply]
    rw [show (∑ e, (B *ᵥ v) e ^ 2) = v ⬝ᵥ ((Bᵀ * B) *ᵥ v) by
        rw [show (∑ e, (B *ᵥ v) e ^ 2) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) by simp only [dotProduct, sq],
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
          Matrix.mulVec_mulVec], varColorIncidence_transpose_mul_self G S col l c]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [sum_congr rfl fun _ _ ↦ show _ = (varDegree G S _ l : ℝ) * _ ^ 2 by ring]
    exact sum_varColorClass_eq_sum_colorClass (fun p hl ↦
      (varDegree G S p.1 l : ℝ) * (xc p ⟨l, hl⟩) ^ 2)]
  rw [sum_comm]; exact sum_congr rfl fun p _ ↦ sum_univ_dite_mem_eq_sum_coe (S p.1) _
/-- Cross-color inner-product identity (`Eq:AppSecondTerm_5`–`Eq:AppSecondTerm_8`). -/
theorem inner_connBlockLinMap_of_ne [DecidableEq ι] {c₁ c₂ : Fin C} (hc : c₁ ≠ c₂)
    (xc₁ : ConnColorBlock S col c₁) (xc₂ : ConnColorBlock S col c₂) :
    ⟪connBlockLinMap G S col c₁ xc₁, connBlockLinMap G S col c₂ xc₂⟫_ℝ =
      -∑ p : colorClass col c₁, ∑ l : S p.1, ∑ q : colorClass col c₂,
        if h : G.Adj p.1 q.1 ∧ l.1 ∈ S q.1 then xc₁ p l * xc₂ q ⟨l.1, h.2⟩ else 0 := by
  rw [PiLp.inner_apply]
  have hcomp : ∀ l : ι, ⟪connBlockLinMap G S col c₁ xc₁ l, connBlockLinMap G S col c₂ xc₂ l⟫_ℝ =
      -∑ p : colorClass col c₁, if hlp : l ∈ S p.1 then ∑ q : colorClass col c₂,
        if h : G.Adj p.1 q.1 ∧ l ∈ S q.1 then xc₁ p ⟨l, hlp⟩ * xc₂ q ⟨l, h.2⟩ else 0
      else 0 := fun l ↦ by
    rw [real_inner_euclidean_eq_sum]
    set B₁ := varColorIncidence G S col l c₁; set B₂ := varColorIncidence G S col l c₂
    set v₁ := connBlockCompVec S col l c₁ xc₁; set v₂ := connBlockCompVec S col l c₂ xc₂
    simp_rw [connBlockLinMap_apply]
    rw [show (∑ e, (B₁ *ᵥ v₁) e * (B₂ *ᵥ v₂) e) = v₁ ⬝ᵥ ((B₁ᵀ * B₂) *ᵥ v₂) by
        rw [show (∑ e, (B₁ *ᵥ v₁) e * (B₂ *ᵥ v₂) e) = (B₂ *ᵥ v₂) ⬝ᵥ (B₁ *ᵥ v₁) from
          dotProduct_comm _ _, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          dotProduct_comm, Matrix.mulVec_mulVec],
      show v₁ ⬝ᵥ ((B₁ᵀ * B₂) *ᵥ v₂) = -∑ q₁ : varColorClass S col l c₁,
          ∑ q₂ : varColorClass S col l c₂, if G.Adj q₁.1.1 q₂.1.1 then v₁ q₁ * v₂ q₂ else 0 by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun q₁ _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun q₂ _ ↦ ?_; change v₁ q₁ * ((B₁ᵀ * B₂) q₁ q₂ * v₂ q₂) = _
        rw [varColorIncidence_transpose_mul_of_ne G S col l hc q₁ q₂]; split_ifs <;> ring]
    congr 1
    refine (sum_varColorClass_eq_sum_colorClass (G := G) (S := S) (col := col) (l := l) (c := c₁)
      (fun p hlp ↦ ∑ q₂ : varColorClass S col l c₂,
        if G.Adj p.1 q₂.1.1 then xc₁ p ⟨l, hlp⟩ * v₂ q₂ else 0)).trans (sum_congr rfl fun p _ ↦ ?_)
    by_cases hlp : l ∈ S p.1
    · rw [dite_eq_left hlp, dite_eq_left hlp]
      refine (sum_varColorClass_eq_sum_colorClass (G := G) (S := S) (col := col) (l := l) (c := c₂)
        (fun q hlq ↦ if G.Adj p.1 q.1 then xc₁ p ⟨l, hlp⟩ * xc₂ q ⟨l, hlq⟩ else 0)).trans
        (sum_congr rfl fun q _ ↦ by
          by_cases hlq : l ∈ S q.1
          · by_cases ha : G.Adj p.1 q.1 <;> simp [hlq, ha]
          · simp [hlq])
    · rw [dite_eq_right hlp, dite_eq_right hlp]
  simp_rw [hcomp, sum_neg_distrib]; congr 1; rw [sum_comm]
  exact sum_congr rfl fun p _ ↦ sum_univ_dite_mem_eq_sum_coe (S p.1) _
/-- Full column rank of `connBlockLinMap` under `IsConnectedVariable G S` and
`∀ l, 2 ≤ (varNodes S l).card`. -/
theorem connBlockLinMap_injective (hS : IsConnectedVariable G S)
    (hcard : ∀ l : ι, 2 ≤ (varNodes S l).card) (c : Fin C) :
    Function.Injective (connBlockLinMap G S col c) := by
  intro x y hxy; refine sub_eq_zero.mp ?_
  have hnorm : ‖connBlockLinMap G S col c (x - y)‖ ^ 2 = 0 := by
    rw [map_sub, hxy, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_connBlockLinMap] at hnorm
  have hp0 := (sum_eq_zero_iff_of_nonneg fun p _ ↦
    sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).mp hnorm
  ext p l
  have hl0 := (sum_eq_zero_iff_of_nonneg fun l' _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).mp (hp0 p (mem_univ p)) l (mem_univ l)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hl0).resolve_left
    (Nat.cast_pos.mpr (varDegree_pos_of_isConnectedVariable hS hcard l.2)).ne')
/-- Squared operator norm bound (`partialClass.tex` lines 1217–1226). -/
theorem opNorm_connBlockLinMap_sq_le (c : Fin C) :
    ‖connBlockLinMap G S col c‖ ^ 2 ≤ (colorMaxVarDegree G S col c : ℝ) := by
  set M : ℝ := (colorMaxVarDegree G S col c : ℝ); have hM : 0 ≤ M := Nat.cast_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _
      (Real.sqrt_nonneg M) fun xc ↦ ?_) 2).trans_eq (Real.sq_sqrt hM)
  have hsq : ‖connBlockLinMap G S col c xc‖ ^ 2 ≤ (√M * ‖xc‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM, norm_sq_connBlockLinMap, norm_sq_piLp2_eq_sum]
    simp_rw [norm_sq_euclidean_eq_sum, mul_sum]
    refine sum_le_sum fun p _ ↦ sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((le_sup l.2).trans
        (le_sup (f := fun q ↦ (S q).sup (fun l' ↦ varDegree G S q l')) p.2))) (sq_nonneg _)
  nlinarith [norm_nonneg (connBlockLinMap G S col c xc),
    mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg xc)]
end IncidenceOperators
end ColorBlockFormulation

/-! ### 3. Node-Parallel Decoupling (`Lem:EquivalenceNodesC1`) and Algorithm 5 (`Alg:Conn`) -/
section Algorithm42
variable {V ι : Type*} [Fintype V]
section EdgeDuals
variable [LinearOrder V] (G : SimpleGraph V) (S : V → Finset ι)
/-- Signed edge dual $\mathrm{sign}(j - p)\,\lambda_l^{pj}$ (`partialClass.tex` lines 1052–1065). -/
noncomputable def signedEdgeDual (lam : ConnEdgeSpace G S) (l : ι) (p j : V) : ℝ := by
  classical
  exact if h : G.Adj p j ∧ l ∈ S p ∧ l ∈ S j then
    if hlt : p < j then
      lam l ⟨(⟨p, mem_varNodes.mpr h.2.1⟩, ⟨j, mem_varNodes.mpr h.2.2⟩), hlt, h.1⟩
    else -lam l ⟨(⟨j, mem_varNodes.mpr h.2.2⟩, ⟨p, mem_varNodes.mpr h.2.1⟩),
      lt_of_le_of_ne (not_lt.mp hlt) (Subtype.coe_ne_coe.mp h.1.ne.symm), h.1.symm⟩
  else 0
lemma signedEdgeDual_of_lt (lam : ConnEdgeSpace G S) {l : ι} {p j : V} (hadj : G.Adj p j)
    (hp : l ∈ S p) (hj : l ∈ S j) (hlt : p < j) : signedEdgeDual G S lam l p j =
      lam l ⟨(⟨p, mem_varNodes.mpr hp⟩, ⟨j, mem_varNodes.mpr hj⟩), hlt, hadj⟩ := by
  classical simp [signedEdgeDual, hadj, hp, hj, hlt]
lemma signedEdgeDual_of_gt (lam : ConnEdgeSpace G S) {l : ι} {p j : V} (hadj : G.Adj p j)
    (hp : l ∈ S p) (hj : l ∈ S j) (hgt : j < p) : signedEdgeDual G S lam l p j =
      -lam l ⟨(⟨j, mem_varNodes.mpr hj⟩, ⟨p, mem_varNodes.mpr hp⟩), hgt, hadj.symm⟩ := by
  classical simp [signedEdgeDual, hadj, hp, hj, not_lt.mpr hgt.le]
/-- Aggregated node-component dual variable $\gamma_l^{(p)}$ (`partialClass.tex` line 1177). -/
noncomputable def aggEdgeDual (lam : ConnEdgeSpace G S) (p : V) : EuclideanSpace ℝ (S p) :=
  WithLp.toLp 2 fun l : S p ↦ ∑ j ∈ varNeighbors G S p l.1, signedEdgeDual G S lam l.1 p j
@[simp, grind =] lemma aggEdgeDual_apply (lam : ConnEdgeSpace G S) (p : V) (l : S p) :
    aggEdgeDual G S lam p l = ∑ j ∈ varNeighbors G S p l.1, signedEdgeDual G S lam l.1 p j := rfl
private lemma sum_incidence_mul_eq_aggEdgeDual [DecidableRel G.Adj] (lam : ConnEdgeSpace G S)
    (l : ι) (q : varNodes S l) :
    (∑ e : OrientedEdge (varSubgraph G S l), incidenceMatrix (varSubgraph G S l) q e * lam l e) =
      ∑ j ∈ varNeighbors G S q.1 l, signedEdgeDual G S lam l q.1 j := by
  classical
  rw [show (∑ e : OrientedEdge (varSubgraph G S l),
      incidenceMatrix (varSubgraph G S l) q e * lam l e) =
    ∑ e ∈ univ.filter (fun e : OrientedEdge (varSubgraph G S l) ↦ q = e.1.1 ∨ q = e.1.2),
      incidenceMatrix (varSubgraph G S l) q e * lam l e by
    rw [sum_filter]; refine sum_congr rfl fun e _ ↦ ?_; rw [incidenceMatrix_apply]
    by_cases h1 : q = e.1.1; · simp [h1]
    by_cases h2 : q = e.1.2 <;> simp [h1, h2]]
  refine sum_bij (fun e _ ↦ if e.1.1 = q then e.1.2.1 else e.1.1.1) (fun e he ↦ ?_)
    (fun e₁ he₁ e₂ he₂ hval ↦ ?_) (fun j hj ↦ ?_) (fun e he ↦ ?_)
  · have hm := (mem_filter.mp he).2; rw [mem_varNeighbors]; split_ifs with h
    · rw [← h]; exact ⟨(varSubgraph_adj _ _ _ _ _).mp e.adj, mem_varNodes.mp e.1.2.2⟩
    · rw [hm.resolve_left (Ne.symm h)]
      exact ⟨(varSubgraph_adj _ _ _ _ _).mp e.adj.symm, mem_varNodes.mp e.1.1.2⟩
  · have hsym : ∀ e : OrientedEdge (varSubgraph G S l), q = e.1.1 ∨ q = e.1.2 →
        s(e.1.1.1, e.1.2.1) = s(q.1, if e.1.1 = q then e.1.2.1 else e.1.1.1) := fun e he ↦ by
      rcases he with h | h; · rw [← h]; simp
      have hne : e.1.1 ≠ q := h ▸ e.ne; rw [← h]; simp [hne, Sym2.eq_swap]
    have hs : s(e₁.1.1.1, e₁.1.2.1) = s(e₂.1.1.1, e₂.1.2.1) := by
      rw [hsym e₁ (mem_filter.mp he₁).2, hsym e₂ (mem_filter.mp he₂).2, hval]
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    · exact False.elim (lt_irrefl e₁.1.1.1
        ((show e₁.1.1.1 < e₁.1.2.1 from e₁.lt).trans_eq h2 |>.trans e₂.lt |>.trans_eq h1.symm))
  · rw [mem_varNeighbors] at hj; rcases lt_or_gt_of_ne hj.1.ne with hlt | hlt
    · exact ⟨⟨(q, ⟨j, mem_varNodes.mpr hj.2⟩), hlt, hj.1⟩,
        mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, by simp⟩
    · exact ⟨⟨(⟨j, mem_varNodes.mpr hj.2⟩, q), hlt, hj.1.symm⟩,
        mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩,
        by simp [show (⟨j, mem_varNodes.mpr hj.2⟩ : varNodes S l) ≠ q from
          fun h ↦ hlt.ne (congrArg Subtype.val h)]⟩
  · have hm := (mem_filter.mp he).2; split_ifs with h
    · rw [h.symm, incidenceMatrix_apply_fst, one_mul,
        signedEdgeDual_of_lt G S lam ((varSubgraph_adj _ _ _ _ _).mp e.adj)
          (mem_varNodes.mp e.1.1.2) (mem_varNodes.mp e.1.2.2) e.lt]
    · rw [hm.resolve_left (Ne.symm h), incidenceMatrix_apply_snd, neg_one_mul,
        signedEdgeDual_of_gt G S lam ((varSubgraph_adj _ _ _ _ _).mp e.adj.symm)
          (mem_varNodes.mp e.1.2.2) (mem_varNodes.mp e.1.1.2) e.lt]
/-- Adjoint evaluation identity (`Eq:AppFirstTerm_1`). -/
theorem inner_lam_connBlockLinMap [Fintype ι] [DecidableRel G.Adj] {C : ℕ}
    (col : G.Coloring (Fin C)) (c : Fin C) (lam : ConnEdgeSpace G S) (xc : ConnColorBlock S col c) :
    ⟪lam, connBlockLinMap G S col c xc⟫_ℝ =
      ∑ p : colorClass col c, ∑ l : S p.1, aggEdgeDual G S lam p.1 l * xc p l := by
  classical
  rw [PiLp.inner_apply]
  simp_rw [show ∀ l : ι, ⟪lam l, connBlockLinMap G S col c xc l⟫_ℝ = ∑ p : colorClass col c,
      if hl : l ∈ S p.1 then
        (∑ j ∈ varNeighbors G S p.1 l, signedEdgeDual G S lam l p.1 j) * xc p ⟨l, hl⟩ else 0 from
    fun l ↦ by
      rw [real_inner_euclidean_eq_sum]
      simp_rw [connBlockLinMap_apply, Matrix.mulVec, dotProduct, mul_sum]; rw [sum_comm]
      simp_rw [show ∀ q : varColorClass S col l c,
          (∑ e, lam l e * (varColorIncidence G S col l c e q * connBlockCompVec S col l c xc q)) =
          (∑ j ∈ varNeighbors G S q.1.1 l, signedEdgeDual G S lam l q.1.1 j) *
            connBlockCompVec S col l c xc q from fun q ↦ by
        rw [← sum_incidence_mul_eq_aggEdgeDual G S lam l q.1, sum_mul]
        exact sum_congr rfl fun e _ ↦ by rw [varColorIncidence_apply]; ring]
      exact sum_varColorClass_eq_sum_colorClass (fun p hl ↦
        (∑ j ∈ varNeighbors G S p.1 l, signedEdgeDual G S lam l p.1 j) * xc p ⟨l, hl⟩)]
  rw [sum_comm]; exact sum_congr rfl fun p _ ↦ sum_univ_dite_mem_eq_sum_coe (S p.1) _
end EdgeDuals
section CadmmDefs
variable (G : SimpleGraph V) (S : V → Finset ι)
/-- Linear coefficient vector $v_l^{(p),k}$ of Algorithm 5 (`Alg:Conn`, `SubAlg:Conn_Vec`). -/
noncomputable def cadmmVec {C : ℕ} (col : G.Coloring (Fin C)) (ρ : ℝ)
    (xOld xNew γ : PartialNodeCopies S) (p : V) : EuclideanSpace ℝ (S p) := by
  classical
  exact WithLp.toLp 2 fun l : S p ↦ γ p l -
    ρ * (∑ j ∈ (varNeighbors G S p l.1).filter (fun j ↦ col j < col p),
      if hj : l.1 ∈ S j then xNew j ⟨l.1, hj⟩ else 0) -
    ρ * (∑ j ∈ (varNeighbors G S p l.1).filter (fun j ↦ col p < col j),
      if hj : l.1 ∈ S j then xOld j ⟨l.1, hj⟩ else 0)
lemma cadmmVec_apply [DecidableEq ι] {C : ℕ} (col : G.Coloring (Fin C)) (ρ : ℝ)
    (xOld xNew γ : PartialNodeCopies S) (p : V) (l : S p) : cadmmVec G S col ρ xOld xNew γ p l =
      γ p l - ρ * (∑ j ∈ varNeighbors G S p l.1,
        if col j < col p then (if hj : l.1 ∈ S j then xNew j ⟨l.1, hj⟩ else 0) else 0) -
      ρ * (∑ j ∈ varNeighbors G S p l.1,
        if col p < col j then (if hj : l.1 ∈ S j then xOld j ⟨l.1, hj⟩ else 0) else 0) := by
  classical change (WithLp.toLp 2 _ : EuclideanSpace ℝ (S p)) l = _; simp only [sum_filter]
/-- Node-level ADMM subproblem objective (`SubAlg:Conn_Prob`, line 1154 of `partialClass.tex`). -/
noncomputable def cadmmNodeSubObj (ρ : ℝ) (f : PartialNodeObjs S) (p : V)
    (v xp : EuclideanSpace ℝ (S p)) : EReal :=
  f p xp + ((∑ l : S p, (v l * xp l + (ρ / 2) * (varDegree G S p l.1 : ℝ) * (xp l) ^ 2) : ℝ) :
    EReal)
lemma cadmmNodeSubObj_def (ρ : ℝ) (f : PartialNodeObjs S) (p : V) (v xp : EuclideanSpace ℝ (S p)) :
    cadmmNodeSubObj G S ρ f p v xp = f p xp +
      ((∑ l : S p, (v l * xp l + (ρ / 2) * (varDegree G S p l.1 : ℝ) * (xp l) ^ 2) : ℝ) : EReal) :=
  rfl
/-- Minimality predicate for the decoupled node-`p` subproblem (`SubAlg:Conn_Prob`). -/
def IsCadmmNodeMin (ρ : ℝ) (f : PartialNodeObjs S) (p : V) (v xp : EuclideanSpace ℝ (S p)) : Prop :=
  ∀ u : EuclideanSpace ℝ (S p), cadmmNodeSubObj G S ρ f p v xp ≤ cadmmNodeSubObj G S ρ f p v u
@[simp, grind =] lemma isCadmmNodeMin_iff {G : SimpleGraph V} {S : V → Finset ι} {ρ : ℝ}
    {f : PartialNodeObjs S} {p : V} {v xp : EuclideanSpace ℝ (S p)} :
    IsCadmmNodeMin G S ρ f p v xp ↔
      ∀ u, cadmmNodeSubObj G S ρ f p v xp ≤ cadmmNodeSubObj G S ρ f p v u := Iff.rfl
/-- Node-wise dual variable update (`SubAlg:Conn_DualVar`, line 1168 of `partialClass.tex`). -/
noncomputable def cadmmGammaUpdate (ρ : ℝ) (xNew γ : PartialNodeCopies S) (p : V) :
    EuclideanSpace ℝ (S p) := by
  classical
  exact WithLp.toLp 2 fun l : S p ↦ γ p l + ρ * ∑ j ∈ varNeighbors G S p l.1,
    (xNew p l - if hj : l.1 ∈ S j then xNew j ⟨l.1, hj⟩ else 0)
@[simp, grind =] lemma cadmmGammaUpdate_apply [DecidableEq ι] (ρ : ℝ)
    (xNew γ : PartialNodeCopies S) (p : V) (l : S p) : cadmmGammaUpdate G S ρ xNew γ p l =
      γ p l + ρ * ∑ j ∈ varNeighbors G S p l.1,
        (xNew p l - if hj : l.1 ∈ S j then xNew j ⟨l.1, hj⟩ else 0) := by
  classical
  change γ p l + ρ * ∑ j ∈ varNeighbors G S p l.1, _ = _
  congr 2; exact sum_congr rfl fun j _ ↦ by by_cases hj : l.1 ∈ S j <;> simp [hj]
/-- Sequence predicate for Algorithm 5 (`Alg:Conn`, lines 1119–1175 of `partialClass.tex`). -/
def IsCadmmSeq {C : ℕ} (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (x γ : ℕ → PartialNodeCopies S) : Prop :=
  x 0 = 0 ∧ γ 0 = 0 ∧ ∀ k : ℕ,
    (∀ p : V, IsCadmmNodeMin G S ρ f p (cadmmVec G S col ρ (x k) (x (k + 1)) (γ k) p)
      (x (k + 1) p)) ∧
    (∀ p : V, γ (k + 1) p = cadmmGammaUpdate G S ρ (x (k + 1)) (γ k) p)
lemma isCadmmSeq_def {C : ℕ} (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (x γ : ℕ → PartialNodeCopies S) : IsCadmmSeq G S col f ρ x γ ↔
      x 0 = 0 ∧ γ 0 = 0 ∧ ∀ k : ℕ,
        (∀ p : V, IsCadmmNodeMin G S ρ f p (cadmmVec G S col ρ (x k) (x (k + 1)) (γ k) p)
          (x (k + 1) p)) ∧
        (∀ p : V, γ (k + 1) p = cadmmGammaUpdate G S ρ (x (k + 1)) (γ k) p) := Iff.rfl
/-- Sequential color-by-color primal sweep updating colors `0, …, m - 1` (`Alg:Conn`). -/
noncomputable def cadmmSweep {C : ℕ} (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (xOld γ : PartialNodeCopies S) : ℕ → PartialNodeCopies S
  | 0 => xOld
  | m + 1 => by
    classical
    let xCur := cadmmSweep col f ρ xOld γ m
    exact fun p ↦ if (col p).val = m then
      let v := cadmmVec G S col ρ xOld xCur γ p
      if h : ∃ u, IsCadmmNodeMin G S ρ f p v u then h.choose else xCur p
    else xCur p
/-- Single Algorithm 5 step: full color sweep followed by `cadmmGammaUpdate`. -/
noncomputable def cadmmStep {C : ℕ} (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (s : PartialNodeCopies S × PartialNodeCopies S) : PartialNodeCopies S × PartialNodeCopies S :=
  let xNew := cadmmSweep G S col f ρ s.1 s.2 C; (xNew, cadmmGammaUpdate G S ρ xNew s.2)
/-- Explicit Algorithm 5 iterator starting from `(x⁰, γ⁰) = (0, 0)`. -/
noncomputable def cadmmIter {C : ℕ} (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (k : ℕ) : PartialNodeCopies S × PartialNodeCopies S := (cadmmStep G S col f ρ)^[k] (0, 0)
@[simp, grind =] lemma cadmmIter_zero {C : ℕ} (col : G.Coloring (Fin C)) (f : PartialNodeObjs S)
    (ρ : ℝ) : cadmmIter G S col f ρ 0 = (0, 0) := rfl
@[simp, grind =] lemma cadmmIter_succ {C : ℕ} (col : G.Coloring (Fin C)) (f : PartialNodeObjs S)
    (ρ : ℝ) (k : ℕ) : cadmmIter G S col f ρ (k + 1) =
      cadmmStep G S col f ρ (cadmmIter G S col f ρ k) := Function.iterate_succ_apply' _ k (0, 0)
end CadmmDefs
private lemma cadmmSweep_eq_of_lt {G : SimpleGraph V} {S : V → Finset ι} {C : ℕ}
    {col : G.Coloring (Fin C)} {f : PartialNodeObjs S} {ρ : ℝ} {xOld γ : PartialNodeCopies S}
    {m n : ℕ} (hmn : m ≤ n) {p : V} (hp : (col p).val < m) :
    cadmmSweep G S col f ρ xOld γ n p = cadmmSweep G S col f ρ xOld γ m p := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt; · rfl
    rw [← ih (Nat.lt_succ_iff.mp hlt)]; dsimp only [cadmmSweep]; rw [ite_eq_right (by omega)]
private lemma cadmmVec_congr_xNew {G : SimpleGraph V} {S : V → Finset ι} {C : ℕ}
    {col : G.Coloring (Fin C)} {ρ : ℝ} {xOld x₁ x₂ γ : PartialNodeCopies S} {p : V}
    (h : ∀ j : V, col j < col p → x₁ j = x₂ j) :
    cadmmVec G S col ρ xOld x₁ γ p = cadmmVec G S col ρ xOld x₂ γ p := by
  classical
  ext l; rw [cadmmVec_apply, cadmmVec_apply]; congr 2; congr 1
  exact sum_congr rfl fun j _ ↦ by by_cases hjc : col j < col p <;> simp [hjc, h j]
/-- Whenever every node subproblem admits a minimizer, `cadmmIter` satisfies `IsCadmmSeq`. -/
theorem isCadmmSeq_cadmmIter {G : SimpleGraph V} {S : V → Finset ι} {C : ℕ}
    (col : G.Coloring (Fin C)) (f : PartialNodeObjs S) (ρ : ℝ)
    (hex : ∀ (p : V) (v : EuclideanSpace ℝ (S p)), ∃ u, IsCadmmNodeMin G S ρ f p v u) :
    IsCadmmSeq G S col f ρ (fun k ↦ (cadmmIter G S col f ρ k).1)
      (fun k ↦ (cadmmIter G S col f ρ k).2) := by
  classical
  refine ⟨rfl, rfl, fun k ↦ ⟨fun p ↦ ?_, fun _ ↦ by dsimp only; rw [cadmmIter_succ]; rfl⟩⟩
  dsimp only; rw [cadmmIter_succ]; dsimp only [cadmmStep]
  set xO := (cadmmIter G S col f ρ k).1; set γO := (cadmmIter G S col f ρ k).2
  rw [cadmmVec_congr_xNew fun j hj ↦ cadmmSweep_eq_of_lt (Nat.le_of_lt (col p).isLt) hj,
    cadmmSweep_eq_of_lt (G := G) (S := S) (col := col) (f := f) (ρ := ρ) (xOld := xO) (γ := γO)
      (m := (col p).val + 1) (n := C) (col p).isLt (p := p) (Nat.lt_succ_self _)]
  dsimp only [cadmmSweep]; rw [ite_eq_left rfl, dite_eq_left (hex p _)]; exact (hex p _).choose_spec
/-- When every node subproblem has a unique minimizer, `cadmmIter` is the unique `IsCadmmSeq`. -/
theorem eq_cadmmIter_of_isCadmmSeq {G : SimpleGraph V} {S : V → Finset ι} {C : ℕ}
    {col : G.Coloring (Fin C)} {f : PartialNodeObjs S} {ρ : ℝ}
    (huniq : ∀ (p : V) (v : EuclideanSpace ℝ (S p)), ∃! u, IsCadmmNodeMin G S ρ f p v u)
    {x γ : ℕ → PartialNodeCopies S} (hseq : IsCadmmSeq G S col f ρ x γ) (k : ℕ) :
    (x k, γ k) = cadmmIter G S col f ρ k := by
  classical
  induction k with
  | zero => exact Prod.ext hseq.1 hseq.2.1
  | succ n ih =>
    rw [cadmmIter_succ, ← ih]; dsimp only [cadmmStep]
    have hsw : ∀ m : ℕ, ∀ p : V, (col p).val < m →
        x (n + 1) p = cadmmSweep G S col f ρ (x n) (γ n) m p := fun m ↦ by
      induction m with
      | zero => intro _ hp; omega
      | succ m ihm =>
        intro p hp; dsimp only [cadmmSweep]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
        · rw [ite_eq_right (by omega)]; exact ihm p hlt
        · rw [ite_eq_left heq]; have hmin := (hseq.2.2 n).1 p
          rw [cadmmVec_congr_xNew fun j hj ↦ ihm j (heq ▸ hj)] at hmin
          have hex : ∃ u, IsCadmmNodeMin G S ρ f p _ u := ⟨x (n + 1) p, hmin⟩
          rw [dite_eq_left hex]; exact (huniq p _).unique hmin hex.choose_spec
    have hx : x (n + 1) = cadmmSweep G S col f ρ (x n) (γ n) C :=
      funext fun p ↦ hsw C p (col p).isLt
    exact Prod.ext hx (funext fun p ↦ by dsimp only; rw [(hseq.2.2 n).2 p, hx])
/-- Global-variable specialization of `varNeighbors` and `varDegree` (`partialClass.tex` 1183). -/
theorem varDegree_of_isGlobalVariable (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : V → Finset ι} (hglob : IsGlobalVariable S) (p : V) (l : ι) :
    varNeighbors G S p l = G.neighborFinset p ∧ varDegree G S p l = G.degree p := by
  have hnb : varNeighbors G S p l = G.neighborFinset p := by
    ext j; simp [mem_varNeighbors, hglob l j]
  exact ⟨hnb, by rw [varDegree_def, hnb, SimpleGraph.card_neighborFinset_eq_degree]⟩
/-- Global-variable specialization of `cadmmNodeSubObj` (`partialClass.tex` line 1183). -/
theorem cadmmNodeSubObj_of_isGlobalVariable (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : V → Finset ι} (hglob : IsGlobalVariable S) (ρ : ℝ) (f : PartialNodeObjs S) (p : V)
    (v xp : EuclideanSpace ℝ (S p)) : cadmmNodeSubObj G S ρ f p v xp =
      f p xp + ((⟪v, xp⟫_ℝ + (ρ / 2) * (G.degree p : ℝ) * ‖xp‖ ^ 2 : ℝ) : EReal) := by
  rw [cadmmNodeSubObj_def, real_inner_euclidean_eq_sum, norm_sq_euclidean_eq_sum, mul_sum,
    ← sum_add_distrib]
  congr 2; exact sum_congr rfl fun l _ ↦ by rw [(varDegree_of_isGlobalVariable G hglob p l.1).2]
/-- Global-variable specialization of `cadmmGammaUpdate` (`partialClass.tex` line 1183). -/
theorem cadmmGammaUpdate_of_isGlobalVariable (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : V → Finset ι} (hglob : IsGlobalVariable S) (ρ : ℝ) (xNew γ : PartialNodeCopies S) (p : V)
    (l : S p) : cadmmGammaUpdate G S ρ xNew γ p l =
      γ p l + ρ * ∑ j ∈ G.neighborFinset p, (xNew p l - xNew j ⟨l.1, hglob l.1 j⟩) := by
  classical
  rw [cadmmGammaUpdate_apply, (varDegree_of_isGlobalVariable G hglob p l.1).1]
  congr 2; exact sum_congr rfl fun j _ ↦ by rw [dite_eq_left (hglob l.1 j)]
section Decoupling
variable [LinearOrder V] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Finset ι)
  {C : ℕ} (col : G.Coloring (Fin C))
/-- **General color-`c` decoupling identity (generalizing Lemma 4.6 `Lem:EquivalenceNodesC1`)**. -/
theorem connBlockSubObj_eq_sum_nodeSubObj (f : PartialNodeObjs S) (ρ : ℝ)
    (xOld xNew : PartialNodeCopies S) (lam : ConnEdgeSpace G S) (c : Fin C)
    (xc : ConnColorBlock S col c) :
    let r_other := multiBlockPartialResidual (connBlockLinMap G S col) 0
      (connColorPackEquiv S col xOld) (connColorPackEquiv S col xNew) c
    multiBlockSubObj (connBlockObj S col f) (connBlockLinMap G S col) ρ r_other lam c xc =
      (∑ p : colorClass col c,
        cadmmNodeSubObj G S ρ f p.1 (cadmmVec G S col ρ xOld xNew (aggEdgeDual G S lam) p.1)
          (xc p)) +
      ((⟪lam, r_other⟫_ℝ + (ρ / 2) * ‖r_other‖ ^ 2 : ℝ) : EReal) := by
  classical
  intro r_other; rw [multiBlockSubObj_def, connBlockObj_def]
  let nbrSum : ∀ (p : colorClass col c) (l : S p.1), ℝ := fun p l ↦
    (∑ j ∈ varNeighbors G S p.1 l.1,
        if col j < c then (if hj : l.1 ∈ S j then xNew j ⟨l.1, hj⟩ else 0) else 0) +
    (∑ j ∈ varNeighbors G S p.1 l.1,
        if c < col j then (if hj : l.1 ∈ S j then xOld j ⟨l.1, hj⟩ else 0) else 0)
  have hcross : ⟪connBlockLinMap G S col c xc, r_other⟫_ℝ =
      -∑ p : colorClass col c, ∑ l : S p.1, nbrSum p l * xc p l := by
    dsimp only [r_other]; rw [multiBlockPartialResidual_def, sub_zero, inner_sum]
    have hj : ∀ j : Fin C, ⟪connBlockLinMap G S col c xc,
          if j < c then connBlockLinMap G S col j (connColorPackEquiv S col xNew j)
          else if c < j then connBlockLinMap G S col j (connColorPackEquiv S col xOld j)
          else 0⟫_ℝ =
        -∑ p : colorClass col c, ∑ l : S p.1, ∑ q : colorClass col j,
          if h : G.Adj p.1 q.1 ∧ l.1 ∈ S q.1 then
            (if j < c then xNew q.1 ⟨l.1, h.2⟩
             else if c < j then xOld q.1 ⟨l.1, h.2⟩ else 0) * xc p l else 0 := fun j ↦ by
      rcases lt_trichotomy j c with hlt | rfl | hgt
      · rw [ite_eq_left hlt, inner_connBlockLinMap_of_ne G S col hlt.ne']; congr 1
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun q _ ↦ ?_
        by_cases h : G.Adj p.1 q.1 ∧ l.1 ∈ S q.1 <;> simp [h, hlt, mul_comm]
      · simp
      · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt,
          inner_connBlockLinMap_of_ne G S col hgt.ne]; congr 1
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun q _ ↦ ?_
        by_cases h : G.Adj p.1 q.1 ∧ l.1 ∈ S q.1 <;> simp [h, not_lt.mpr hgt.le, hgt, mul_comm]
    simp_rw [hj, sum_neg_distrib]; congr 1; rw [sum_comm]; refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun l _ ↦ ?_
    rw [show (∑ j : Fin C, ∑ q : colorClass col j,
          if h : G.Adj p.1 q.1 ∧ l.1 ∈ S q.1 then
            (if j < c then xNew q.1 ⟨l.1, h.2⟩
             else if c < j then xOld q.1 ⟨l.1, h.2⟩ else 0) * xc p l else 0) =
        ∑ q : V, if h : G.Adj p.1 q ∧ l.1 ∈ S q then
          (if col q < c then xNew q ⟨l.1, h.2⟩
           else if c < col q then xOld q ⟨l.1, h.2⟩ else 0) * xc p l else 0 by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := col) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← colorClass_def col j, ← sum_coe_sort (colorClass col j)]
      exact sum_congr rfl fun q _ ↦ by simp only [mem_colorClass.mp q.2]]
    dsimp only [nbrSum]
    rw [← sum_add_distrib, sum_mul, ← sum_subset (subset_univ (varNeighbors G S p.1 l.1))
      fun q _ hq ↦ dite_eq_right fun h ↦ hq (mem_varNeighbors.mpr h)]
    refine sum_congr rfl fun q hq ↦ ?_; have hm := mem_varNeighbors.mp hq
    rw [dite_eq_left hm, dite_eq_left hm.2, dite_eq_left hm.2]
    rcases lt_trichotomy (col q) c with hlt | heq | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [heq]
    · simp [hgt, not_lt.mpr hgt.le]
  rw [show ⟪lam, connBlockLinMap G S col c xc + r_other⟫_ℝ +
        (ρ / 2) * ‖connBlockLinMap G S col c xc + r_other‖ ^ 2 =
      (∑ p : colorClass col c, ∑ l : S p.1,
        (cadmmVec G S col ρ xOld xNew (aggEdgeDual G S lam) p.1 l * xc p l +
          (ρ / 2) * (varDegree G S p.1 l.1 : ℝ) * (xc p l) ^ 2)) +
      (⟪lam, r_other⟫_ℝ + (ρ / 2) * ‖r_other‖ ^ 2) by
    rw [inner_add_right, norm_add_sq_real, inner_lam_connBlockLinMap, norm_sq_connBlockLinMap,
      hcross]
    have hcomb : (∑ p : colorClass col c, ∑ l : S p.1, aggEdgeDual G S lam p.1 l * xc p l) +
        (ρ / 2) * (∑ p : colorClass col c, ∑ l : S p.1,
          (varDegree G S p.1 l.1 : ℝ) * (xc p l) ^ 2) +
        ρ * (-∑ p : colorClass col c, ∑ l : S p.1, nbrSum p l * xc p l) =
        ∑ p : colorClass col c, ∑ l : S p.1,
          (cadmmVec G S col ρ xOld xNew (aggEdgeDual G S lam) p.1 l * xc p l +
            (ρ / 2) * (varDegree G S p.1 l.1 : ℝ) * (xc p l) ^ 2) := by
      rw [mul_neg, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by
        rw [cadmmVec_apply, mem_colorClass.mp p.2]; dsimp only [nbrSum]; ring
    linarith, EReal.coe_add, ← add_assoc, ← coe_finset_sum_ereal, ← sum_add_distrib]; rfl
/-- **Lemma 4.6 (`Lem:EquivalenceNodesC1`, `Eq:PartialC1_1`–`Eq:PartialC1_2`)**:
for color `0` under color-ordered numbering (`col p = 0 → G.Adj p j → p < j`), all edge duals
enter with `+` signs. -/
theorem lemma_equivalenceNodesC1 [DecidableEq ι] (hC : 0 < C)
    (hord : ∀ p j : V, col p = ⟨0, hC⟩ → G.Adj p j → p < j) (f : PartialNodeObjs S) (ρ : ℝ)
    (xOld xNew : PartialNodeCopies S) (lam : ConnEdgeSpace G S)
    (xc : ConnColorBlock S col ⟨0, hC⟩) :
    let c₀ : Fin C := ⟨0, hC⟩
    let r_other := multiBlockPartialResidual (connBlockLinMap G S col) 0
      (connColorPackEquiv S col xOld) (connColorPackEquiv S col xNew) c₀
    multiBlockSubObj (connBlockObj S col f) (connBlockLinMap G S col) ρ r_other lam c₀ xc =
      (∑ p : colorClass col c₀, (f p.1 (xc p) +
        ((∑ l : S p.1, ((∑ j ∈ varNeighbors G S p.1 l.1,
            if h : G.Adj p.1 j ∧ l.1 ∈ S j then
              (lam l.1 ⟨(⟨p.1, mem_varNodes.mpr l.2⟩, ⟨j, mem_varNodes.mpr h.2⟩),
                hord p.1 j (mem_colorClass.mp p.2) h.1, h.1⟩ - ρ * xOld j ⟨l.1, h.2⟩)
            else 0) * xc p l +
          (ρ / 2) * (varDegree G S p.1 l.1 : ℝ) * (xc p l) ^ 2) : ℝ) : EReal))) +
      ((⟪lam, r_other⟫_ℝ + (ρ / 2) * ‖r_other‖ ^ 2 : ℝ) : EReal) := by
  intro c₀ r_other; rw [connBlockSubObj_eq_sum_nodeSubObj]
  congr 1; refine sum_congr rfl fun p _ ↦ ?_; rw [cadmmNodeSubObj_def]
  congr 2; refine sum_congr rfl fun l _ ↦ ?_; congr 2
  rw [cadmmVec_apply, aggEdgeDual_apply]; have hcp : col p.1 = c₀ := mem_colorClass.mp p.2
  rw [sum_eq_zero (fun j _ ↦ ite_eq_right (by rw [hcp]; exact Nat.not_lt_zero (col j).val)),
    mul_zero, sub_zero, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_; have hm := mem_varNeighbors.mp hj
  have hgt : col p.1 < col j := by
    have hne : (col p.1).val ≠ (col j).val := fun h ↦ col.valid hm.1 (Fin.ext h)
    rw [hcp] at hne ⊢; exact Nat.pos_of_ne_zero (Ne.symm hne)
  rw [ite_eq_left hgt, dite_eq_left hm.2, dite_eq_left hm,
    signedEdgeDual_of_lt G S lam hm.1 l.2 hm.2 (hord p.1 j hcp hm.1)]
/-- Node-parallel decoupling equivalence (`Eq:PartialProbSolvedAtEachNodeC1`, every color `c`). -/
theorem isMultiBlockSubMin_connBlock_iff (f : PartialNodeObjs S)
    (hprop : ∀ p : V, TauCeti.IsProper (f p)) (ρ : ℝ) (xOld xNew : PartialNodeCopies S)
    (lam : ConnEdgeSpace G S) (c : Fin C) (xc : ConnColorBlock S col c) :
    IsMultiBlockSubMin (connBlockObj S col f) (connBlockLinMap G S col) ρ
        (multiBlockPartialResidual (connBlockLinMap G S col) 0
          (connColorPackEquiv S col xOld) (connColorPackEquiv S col xNew) c) lam c xc ↔
      ∀ p : colorClass col c, IsCadmmNodeMin G S ρ f p.1
        (cadmmVec G S col ρ xOld xNew (aggEdgeDual G S lam) p.1) (xc p) := by
  rw [isMultiBlockSubMin_def]
  simp_rw [connBlockSubObj_eq_sum_nodeSubObj,
    ereal_add_le_add_const_iff (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  exact (⟨fun h u' ↦ h (WithLp.toLp 2 u'), fun h u' ↦ h u'.ofLp⟩ :
      (∀ u' : ConnColorBlock S col c, _) ↔
      (∀ u' : ∀ p : colorClass col c, EuclideanSpace ℝ (S p.1), _)).trans
    (isMinOn_sum_ereal_iff_pi (E := fun p : colorClass col c ↦ EuclideanSpace ℝ (S p.1))
      (fun p u ↦ cadmmNodeSubObj G S ρ f p.1
        (cadmmVec G S col ρ xOld xNew (aggEdgeDual G S lam) p.1) u)
      (fun p u ↦ EReal.add_ne_bot_iff.mpr ⟨(hprop p.1).ne_bot u, EReal.coe_ne_bot _⟩)
      (fun p ↦ let ⟨u₀, hu₀⟩ := (hprop p.1).exists_ne_top
        ⟨u₀, EReal.add_ne_top hu₀ (EReal.coe_ne_top _)⟩) (fun p ↦ xc p))
/-- Aggregated edge dual update (`Eq:PartialDualVariableUpdate`, `SubAlg:Conn_DualVar`). -/
theorem aggEdgeDual_update (ρ : ℝ) (x : PartialNodeCopies S) (lam : ConnEdgeSpace G S) (p : V) :
    aggEdgeDual G S
        (lam + ρ • multiBlockResidual (connBlockLinMap G S col) 0 (connColorPackEquiv S col x)) p =
      cadmmGammaUpdate G S ρ x (aggEdgeDual G S lam) p := by
  classical
  set r := multiBlockResidual (connBlockLinMap G S col) 0 (connColorPackEquiv S col x)
  ext l; rw [aggEdgeDual_apply, cadmmGammaUpdate_apply, aggEdgeDual_apply, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_; have hm := mem_varNeighbors.mp hj
  have hr : ∀ e : OrientedEdge (varSubgraph G S l.1), r l.1 e =
      x e.1.1.1 ⟨l.1, mem_varNodes.mp e.1.1.2⟩ - x e.1.2.1 ⟨l.1, mem_varNodes.mp e.1.2.2⟩ :=
    fun e ↦ by dsimp only [r]; rw [multiBlockResidual_def, sub_zero, sum_connBlockLinMap_apply]
  rcases lt_or_gt_of_ne hm.1.ne with hlt | hgt
  · rw [signedEdgeDual_of_lt G S _ hm.1 l.2 hm.2 hlt, signedEdgeDual_of_lt G S _ hm.1 l.2 hm.2 hlt,
      dite_eq_left hm.2]; change lam l.1 _ + ρ * r l.1 _ = _; rw [hr]
  · rw [signedEdgeDual_of_gt G S _ hm.1 l.2 hm.2 hgt, signedEdgeDual_of_gt G S _ hm.1 l.2 hm.2 hgt,
      dite_eq_left hm.2]; change -(lam l.1 _ + ρ * r l.1 _) = _; rw [hr]; ring
/-- **Exact equivalence between Algorithm 5 (`Alg:Conn`) and multi-block ADMM**. -/
theorem isCadmmSeq_iff_exists_multiBlockAdmmSeq (f : PartialNodeObjs S)
    (hprop : ∀ p : V, TauCeti.IsProper (f p)) (ρ : ℝ) (x γ : ℕ → PartialNodeCopies S) :
    IsCadmmSeq G S col f ρ x γ ↔
      x 0 = 0 ∧ ∃ lam : ℕ → ConnEdgeSpace G S, lam 0 = 0 ∧
        (∀ k p, γ k p = aggEdgeDual G S (lam k) p) ∧
        IsMultiBlockAdmmSeq (connBlockObj S col f) (connBlockLinMap G S col) 0 ρ
          (fun k ↦ connColorPackEquiv S col (x k)) lam := by
  constructor
  · rintro ⟨hx0, hγ0, hstep⟩
    let lam : ℕ → ConnEdgeSpace G S := fun k ↦ Nat.rec 0
      (fun n prev ↦ prev + ρ • multiBlockResidual (connBlockLinMap G S col) 0
        (connColorPackEquiv S col (x (n + 1)))) k
    have hγ_eq : ∀ k p, γ k p = aggEdgeDual G S (lam k) p := fun k ↦ by
      induction k with
      | zero => intro p; rw [hγ0]; ext l; simp [lam, aggEdgeDual_apply, signedEdgeDual]
      | succ n ih => intro p; rw [(hstep n).2 p, funext ih, ← aggEdgeDual_update G S col]
    refine ⟨hx0, lam, rfl, hγ_eq, fun k ↦ ⟨fun c ↦ ?_, rfl⟩⟩
    rw [isMultiBlockSubMin_connBlock_iff G S col f hprop]
    intro p; rw [show aggEdgeDual G S (lam k) = γ k from (funext (hγ_eq k)).symm,
      connColorPackEquiv_apply]; exact (hstep k).1 p.1
  · rintro ⟨hx0, lam, hlam0, hγ_eq, hseq⟩
    refine ⟨hx0, funext fun p ↦ by rw [hγ_eq 0 p, hlam0]; ext l; simp [aggEdgeDual, signedEdgeDual],
      fun k ↦ ⟨fun p ↦ ?_, fun p ↦ ?_⟩⟩
    · have hsub := (isMultiBlockSubMin_connBlock_iff G S col f hprop ρ (x k) (x (k + 1)) (lam k)
        (col p) (connColorPackEquiv S col (x (k + 1)) (col p))).mp ((hseq k).1 (col p))
        ⟨p, mem_colorClass.mpr rfl⟩
      rwa [show aggEdgeDual G S (lam k) = γ k from (funext (hγ_eq k)).symm,
        connColorPackEquiv_apply] at hsub
    · rw [hγ_eq (k + 1) p, (hseq k).2, aggEdgeDual_update G S col ρ (x (k + 1)) (lam k) p,
        show aggEdgeDual G S (lam k) = γ k from (funext (hγ_eq k)).symm]
end Decoupling
end Algorithm42

/-! ### 4. KKT Bridge, Block Convexity Properties, and Theorem 4.7 (`Teo:ConnectedConvergence`) -/
section ConvergenceTheory
variable {V ι : Type*} [Fintype V]
/-- Primal KKT condition for `(P)`: local subgradients `g p ∈ ∂f_p(xStar|_{S_p})` summing to `0`
on each component `l`. -/
def IsConnectedClassKKT [DecidableEq ι] (S : V → Finset ι) (f : PartialNodeObjs S)
    (xStar : ι → ℝ) : Prop :=
  ∃ g : PartialNodeCopies S,
    (∀ p : V, g p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (S p)))
      (f p) (partialCopy S xStar p)) ∧
    ∀ l : ι, ∑ p ∈ varNodes S l, (if hl : l ∈ S p then g p ⟨l, hl⟩ else 0) = 0
lemma isConnectedClassKKT_def [DecidableEq ι] (S : V → Finset ι) (f : PartialNodeObjs S)
    (xStar : ι → ℝ) : IsConnectedClassKKT S f xStar ↔
      ∃ g : PartialNodeCopies S,
        (∀ p : V, g p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (S p)))
          (f p) (partialCopy S xStar p)) ∧
        ∀ l : ι, ∑ p ∈ varNodes S l, (if hl : l ∈ S p then g p ⟨l, hl⟩ else 0) = 0 := Iff.rfl
private lemma exists_incidenceMatrix_mulVec_eq {W : Type*} [Fintype W] [LinearOrder W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.Connected) {b : W → ℝ}
    (hb : ∑ w : W, b w = 0) : ∃ y : OrientedEdge H → ℝ, incidenceMatrix H *ᵥ y = b := by
  by_contra hnot
  obtain ⟨φ, hφb, hφM⟩ := Submodule.exists_le_ker_of_notMem
    (show b ∉ LinearMap.range (Matrix.mulVecLin (incidenceMatrix H)) from fun h ↦ hnot h)
  let z : W → ℝ := fun w ↦ φ (Pi.single w 1)
  have hφ_eq : ∀ u : W → ℝ, φ u = z ⬝ᵥ u := fun u ↦ by
    conv_lhs => rw [show u = ∑ w : W, u w • Pi.single w (1 : ℝ) by ext w; simp [Pi.single_apply],
      map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, z]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hconst := (incidenceMatrix_transpose_mulVec_eq_zero_iff hH z).mp (by
    ext e; have h0 : φ (incidenceMatrix H *ᵥ Pi.single e 1) = 0 := hφM ⟨Pi.single e 1, rfl⟩
    rw [hφ_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h0
    simpa only [dotProduct_single, mul_one, Pi.zero_apply] using h0)
  obtain ⟨w₀⟩ := hH.nonempty
  exact hφb (by
    rw [hφ_eq, show z ⬝ᵥ b = z w₀ * ∑ w : W, b w by
      rw [mul_sum]; exact sum_congr rfl fun w _ ↦ by rw [hconst w w₀], hb, mul_zero])
/-- **KKT bridge from connected-class subgradient balance to multi-block ADMM KKT**. -/
theorem exists_isMultiBlockKKT_of_isConnectedClassKKT [LinearOrder V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : V → Finset ι}
    (hS : IsConnectedVariable G S) {C : ℕ} (col : G.Coloring (Fin C))
    {f : PartialNodeObjs S} {xStar : ι → ℝ} (hkkt : IsConnectedClassKKT S f xStar) :
    ∃ lam₀ : ConnEdgeSpace G S, IsMultiBlockKKT (connBlockObj S col f) (connBlockLinMap G S col) 0
      (connColorPackEquiv S col (partialCopy S xStar)) lam₀ := by
  obtain ⟨g, hg_sub, hg_sum⟩ := hkkt
  choose y hy using fun l : ι ↦
    exists_incidenceMatrix_mulVec_eq ((isConnectedComponent_iff G S l).mp (hS l))
      (b := fun u : varNodes S l ↦ -g u.1 ⟨l, mem_varNodes.mp u.2⟩) (by
        rw [sum_neg_distrib, neg_eq_zero, ← hg_sum l, ← sum_coe_sort (varNodes S l)]
        exact sum_congr rfl fun u _ ↦ by rw [dite_eq_left (mem_varNodes.mp u.2)])
  let lam₀ : ConnEdgeSpace G S := WithLp.toLp 2 fun l : ι ↦ WithLp.toLp 2 (y l)
  refine ⟨lam₀, (isMultiBlockFeasible_connBlockLinMap_iff G S col _).mpr
    (isPartialConsensus_partialCopy G S xStar), fun c ↦ (TauCeti.mem_subdifferential_iff ..).mpr
    ⟨sum_ne_bot_of_forall _ _ fun p _ ↦
        TauCeti.ne_bot_of_mem_subdifferential (innerₗ _) (hg_sub p.1),
      sum_ne_top_of_forall _ _ fun p _ ↦
        TauCeti.ne_top_of_mem_subdifferential (innerₗ _) (hg_sub p.1), fun y' ↦ ?_⟩⟩
  rw [innerₗ_apply_apply, show ⟪y' - connColorPackEquiv S col (partialCopy S xStar) c,
        -(connBlockLinMap G S col c).adjoint lam₀⟫_ℝ =
      ∑ p : colorClass col c, ⟪(y' - connColorPackEquiv S col (partialCopy S xStar) c) p,
        g p.1⟫_ℝ by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
      inner_lam_connBlockLinMap]
    simp_rw [show ∀ (p : V) (l : S p), aggEdgeDual G S lam₀ p l = -g p l from fun p l ↦ by
      rw [aggEdgeDual_apply, ← sum_incidence_mul_eq_aggEdgeDual G S lam₀ l.1
        ⟨p, mem_varNodes.mpr l.2⟩]; exact congrFun (hy l.1) ⟨p, mem_varNodes.mpr l.2⟩,
      neg_mul, sum_neg_distrib, neg_neg]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [real_inner_euclidean_eq_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _,
    connBlockObj_def, connBlockObj_def, ← coe_finset_sum_ereal, ← sum_add_distrib]
  exact sum_le_sum fun p _ ↦ by
    simpa only [innerₗ_apply_apply, PiLp.sub_apply, connColorPackEquiv_apply] using
      TauCeti.add_le_of_mem_subdifferential (innerₗ _) (hg_sub p.1) (y' p)
section BlockProperties
variable {G : SimpleGraph V} {C : ℕ} (S : V → Finset ι) (col : G.Coloring (Fin C))
/-- Properness of `connBlockObj S col f c`. -/
theorem connBlockObj_isProper {f : PartialNodeObjs S} (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (c : Fin C) : TauCeti.IsProper (connBlockObj S col f c) := by
  choose x₀ hx₀ using fun p : V ↦ (hprop p).exists_ne_top
  exact TauCeti.isProper_iff.mpr ⟨fun xc ↦ sum_ne_bot_of_forall _ _ fun p _ ↦ (hprop p.1).ne_bot _,
    ⟨WithLp.toLp 2 (fun p : colorClass col c ↦ x₀ p.1), sum_ne_top_of_forall _ _ fun p _ ↦ hx₀ _⟩⟩
/-- Lower semicontinuity of `connBlockObj S col f c`. -/
theorem connBlockObj_lowerSemicontinuous {f : PartialNodeObjs S}
    (hprop : ∀ p : V, TauCeti.IsProper (f p)) (hlsc : ∀ p : V, LowerSemicontinuous (f p))
    (c : Fin C) : LowerSemicontinuous (connBlockObj S col f c) := by
  classical
  suffices ∀ s : Finset (colorClass col c),
      LowerSemicontinuous (fun xc : ConnColorBlock S col c ↦ ∑ p ∈ s, f p.1 (xc p)) from this univ
  intro s; induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact lowerSemicontinuous_const
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact ((hlsc a.1).comp (PiLp.continuous_apply 2 _ a)).add' ih fun x ↦ EReal.continuousAt_add
      (Or.inr (sum_ne_bot_of_forall s (fun p ↦ f p.1 (x p)) fun p _ ↦ (hprop p.1).ne_bot _))
      (Or.inl ((hprop a.1).ne_bot _))
/-- Convexity of the epigraph of `connBlockObj S col f c`. -/
theorem connBlockObj_convex_epigraph {f : PartialNodeObjs S}
    (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : EuclideanSpace ℝ (S p) × ℝ | f p q.1 ≤ q.2}) (c : Fin C) :
    Convex ℝ {q : ConnColorBlock S col c × ℝ | connBlockObj S col f c q.1 ≤ q.2} := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, connBlockObj_def] at hu hv ⊢
  have htop : ∀ (w : ConnColorBlock S col c × ℝ), (∑ p : colorClass col c, f p.1 (w.1 p)) ≤
      (w.2 : EReal) → ∀ p : colorClass col c, f p.1 (w.1 p) ≠ ⊤ := fun w hw p hp ↦
    not_top_lt ((EReal.coe_lt_top w.2).trans_le' <| by
      rwa [sum_ereal_eq_top_of_mem univ (fun q ↦ f q.1 (w.1 q))
        (fun q _ ↦ (hprop q.1).ne_bot _) (mem_univ p) hp] at hw)
  have hreal : ∀ (w : ConnColorBlock S col c × ℝ), (∑ p : colorClass col c, f p.1 (w.1 p)) ≤
      (w.2 : EReal) → ∑ p : colorClass col c, (f p.1 (w.1 p)).toReal ≤ w.2 := fun w hw ↦ by
    rw [← sum_ereal_toReal univ _ (fun p _ ↦ (hprop p.1).ne_bot _) (fun p _ ↦ htop w hw p)]
    rwa [← EReal.coe_toReal (sum_ne_top_of_forall _ _ fun p _ ↦ htop w hw p)
      (sum_ne_bot_of_forall _ _ fun p _ ↦ (hprop p.1).ne_bot _), EReal.coe_le_coe_iff] at hw
  refine (sum_le_sum fun p _ ↦
    TauCeti.le_coe_of_convex_epigraph (hconv p.1) (htop u hu p) (htop v hv p) ha hb hab).trans ?_
  rw [coe_finset_sum_ereal, EReal.coe_le_coe_iff, sum_add_distrib, ← mul_sum, ← mul_sum]
  nlinarith [hreal u hu, hreal v hv]
/-- Strong convexity of `connBlockObj S col f c` with sharp modulus `m ≤ min_{p ∈ C_c} μ_p`. -/
theorem connBlockObj_isStrongConvexEReal {f : PartialNodeObjs S} {μ : V → ℝ}
    (hstrong : ∀ p : V, TauCeti.IsStrongConvexEReal (μ p) (f p)) (c : Fin C) {m : ℝ}
    (hm : ∀ p ∈ colorClass col c, m ≤ μ p) :
    TauCeti.IsStrongConvexEReal m (connBlockObj S col f c) := by
  have hct : ∀ (w : ConnColorBlock S col c), connBlockObj S col f c w ≠ ⊤ →
      ∀ p : colorClass col c, f p.1 (w p) ≠ ⊤ := fun w hw p hp ↦ hw <|
    (connBlockObj_def S col f c w).trans <| sum_ereal_eq_top_of_mem univ (fun q ↦ f q.1 (w q))
      (fun q _ ↦ (hstrong q.1).1 _) (mem_univ p) hp
  refine ⟨fun xc ↦ sum_ne_bot_of_forall _ _ fun p _ ↦ (hstrong p.1).1 (xc p),
    fun u hu v hv a b ha hb hab ↦ sum_ne_top_of_forall univ _ fun p _ ↦
      (hstrong p.1).2.1 (hct u hu p) (hct v hv p) ha hb hab,
    fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hcomb : ∀ p : colorClass col c, f p.1 ((a • u + b • v) p) ≠ ⊤ := fun p ↦
    (hstrong p.1).2.1 (hct u hu p) (hct v hv p) ha hb hab
  simp only [connBlockObj_def, smul_eq_mul]
  rw [sum_ereal_toReal univ _ (fun p _ ↦ (hstrong p.1).1 _) (fun p _ ↦ hcomb p),
      sum_ereal_toReal univ _ (fun p _ ↦ (hstrong p.1).1 _) (fun p _ ↦ hct u hu p),
      sum_ereal_toReal univ _ (fun p _ ↦ (hstrong p.1).1 _) (fun p _ ↦ hct v hv p),
      norm_sq_piLp2_eq_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
  exact sum_le_sum fun p _ ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using
      ((hstrong p.1).mono (hm p.1 p.2)).2.2 (hct u hu p) (hct v hv p) ha hb hab
private lemma exists_colorMinStrongConvex {f : PartialNodeObjs S} {μ : V → ℝ}
    (hμ : ∀ p : V, 0 < μ p) (hstrong : ∀ p : V, TauCeti.IsStrongConvexEReal (μ p) (f p)) :
    ∃ μB : Fin C → ℝ, (∀ c, 0 < μB c) ∧
      (∀ c, TauCeti.IsStrongConvexEReal (μB c) (connBlockObj S col f c)) ∧
      (∀ (c : Fin C) (hne : (colorClass col c).Nonempty), μB c = (colorClass col c).inf' hne μ) :=
  ⟨fun c ↦ if hne : (colorClass col c).Nonempty then (colorClass col c).inf' hne μ else 1,
    fun c ↦ by
      dsimp only; split_ifs with hne; exacts [(lt_inf'_iff hne).mpr fun p _ ↦ hμ p, one_pos],
    fun c ↦ connBlockObj_isStrongConvexEReal S col hstrong c fun p hp ↦ by
      dsimp only; rw [dite_eq_left ⟨p, hp⟩]; exact inf'_le μ hp,
    fun c hne ↦ by dsimp only; exact dite_eq_left hne⟩
end BlockProperties
private lemma exists_isCadmmSeq_of_blockUnique [LinearOrder V] [Fintype ι] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : V → Finset ι} {C : ℕ} (col : G.Coloring (Fin C))
    {f : PartialNodeObjs S} (hprop : ∀ p : V, TauCeti.IsProper (f p)) {ρ : ℝ}
    (huniq : ∀ (c : Fin C) (r lam : ConnEdgeSpace G S),
      ∃! u : ConnColorBlock S col c,
        IsMultiBlockSubMin (connBlockObj S col f) (connBlockLinMap G S col) ρ r lam c u) :
    ∃ x γ : ℕ → PartialNodeCopies S, IsCadmmSeq G S col f ρ x γ := by
  obtain ⟨y, lam, hy0, hlam0, hadmm⟩ := exists_isMultiBlockAdmmSeq (b := 0) huniq 0 0
  refine ⟨fun k ↦ (connColorPackEquiv S col).symm (y k), fun k ↦ aggEdgeDual G S (lam k), ?_⟩
  rw [isCadmmSeq_iff_exists_multiBlockAdmmSeq G S col f hprop]
  exact ⟨funext fun p ↦ by rw [connColorPackEquiv_symm_apply, hy0]; rfl, lam, hlam0,
    fun _ _ ↦ rfl, by simpa only [Equiv.apply_symm_apply] using hadmm⟩
/-- Existence of an Algorithm 5 sequence under `IsConnectedVariable G S` and
`∀ l, 2 ≤ (varNodes S l).card`. -/
theorem exists_isCadmmSeq_of_injective [LinearOrder V] [Finite ι] {G : SimpleGraph V}
    {S : V → Finset ι} (hS : IsConnectedVariable G S) (hcard : ∀ l : ι, 2 ≤ (varNodes S l).card)
    {C : ℕ} (col : G.Coloring (Fin C)) {f : PartialNodeObjs S}
    (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : EuclideanSpace ℝ (S p) × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ x γ : ℕ → PartialNodeCopies S, IsCadmmSeq G S col f ρ x γ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  exact exists_isCadmmSeq_of_blockUnique col hprop fun c r lam ↦
    existsUnique_isMultiBlockSubMin_of_injective (connBlockObj_isProper S col hprop c)
      (connBlockObj_convex_epigraph S col hprop hconv c)
      (connBlockObj_lowerSemicontinuous S col hprop hlsc c) hρ
      (connBlockLinMap_injective G S col hS hcard c) r lam
/-- Existence of an Algorithm 5 sequence when every node objective is `μ p`-strongly convex. -/
theorem exists_isCadmmSeq_of_strongConvex [LinearOrder V] [Finite ι] {G : SimpleGraph V}
    {S : V → Finset ι} {C : ℕ} (col : G.Coloring (Fin C)) {f : PartialNodeObjs S} {μ : V → ℝ}
    (hprop : ∀ p : V, TauCeti.IsProper (f p)) (hlsc : ∀ p : V, LowerSemicontinuous (f p))
    (hμ : ∀ p : V, 0 < μ p) (hstrong : ∀ p : V, TauCeti.IsStrongConvexEReal (μ p) (f p))
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ x γ : ℕ → PartialNodeCopies S, IsCadmmSeq G S col f ρ x γ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨μB, hμB, hscB, _⟩ := exists_colorMinStrongConvex S col hμ hstrong
  exact exists_isCadmmSeq_of_blockUnique col hprop fun c r lam ↦
    existsUnique_isMultiBlockSubMin_of_strongConvex (connBlockObj_isProper S col hprop c)
      (connBlockObj_lowerSemicontinuous S col hprop hlsc c) (hμB c) (hscB c) hρ r lam
private lemma isMinOn_primalObjective_of_isMultiBlockMin [LinearOrder V] [Fintype ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : V → Finset ι} {C : ℕ} (col : G.Coloring (Fin C))
    {f : PartialNodeObjs S} {zStar : ι → ℝ} (hmin : IsMultiBlockMin (connBlockObj S col f)
      (connBlockLinMap G S col) 0 (connColorPackEquiv S col (partialCopy S zStar))) :
    IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ zStar := fun z _ ↦ by
  change primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u)) zStar ≤ _
  rw [← partialCopyObj_partialCopy, ← partialCopyObj_partialCopy,
    ← multiBlockObj_connBlockObj_eq_partialCopyObj S col,
    ← multiBlockObj_connBlockObj_eq_partialCopyObj S col]
  exact hmin.2 (connColorPackEquiv S col (partialCopy S z))
    ((isMultiBlockFeasible_connBlockLinMap_iff G S col _).mpr
      (isPartialConsensus_partialCopy G S z))
private lemma tendsto_node_of_tendsto_pack {G : SimpleGraph V} {S : V → Finset ι} {C : ℕ}
    {col : G.Coloring (Fin C)} {x : ℕ → PartialNodeCopies S} {zStar : ι → ℝ}
    (hy : Tendsto (fun k ↦ connColorPackEquiv S col (x k)) atTop
      (𝓝 (connColorPackEquiv S col (partialCopy S zStar)))) (p : V) :
    Tendsto (fun k ↦ x k p) atTop (𝓝 (partialCopy S zStar p)) := by
  simpa only [Function.comp_def, connColorPackEquiv_apply] using
    ((PiLp.continuous_apply 2 _ ⟨p, mem_colorClass.mpr rfl⟩).tendsto
      (connColorPackEquiv S col (partialCopy S zStar) (col p))).comp
      ((tendsto_pi_nhds.mp hy) (col p))
/-- **Theorem 4.7, part (a) (`Teo:ConnectedConvergence`)**: 2-color convergence of Algorithm 5
for a connected variable with `∀ l, 2 ≤ (varNodes S l).card`. -/
theorem cadmm_connected_convergence_twoColor [LinearOrder V] [Finite ι] [DecidableEq ι]
    {G : SimpleGraph V} {S : V → Finset ι} (hS : IsConnectedVariable G S)
    (hcard : ∀ l : ι, 2 ≤ (varNodes S l).card) (col : G.Coloring (Fin 2)) {f : PartialNodeObjs S}
    (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : EuclideanSpace ℝ (S p) × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p)) {ρ : ℝ} (hρ : 0 < ρ) {xStar : ι → ℝ}
    (hkkt : IsConnectedClassKKT S f xStar) {x γ : ℕ → PartialNodeCopies S}
    (hseq : IsCadmmSeq G S col f ρ x γ) :
    ∃ zStar : ι → ℝ,
      IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ zStar ∧
      ∀ p : V, Tendsto (fun k ↦ x k p) atTop (𝓝 (partialCopy S zStar p)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨_, lam, _, _, hadmm⟩ :=
    (isCadmmSeq_iff_exists_multiBlockAdmmSeq G S col f hprop ρ x γ).mp hseq
  obtain ⟨lam₀, hkkt₀⟩ := exists_isMultiBlockKKT_of_isConnectedClassKKT hS col hkkt
  obtain ⟨yLim, _, _, hmin, _, hy_conv, _⟩ := tendsto_of_isMultiBlockAdmmSeq_two
    (fun c ↦ connBlockObj_isProper S col hprop c)
    (fun c ↦ connBlockObj_convex_epigraph S col hprop hconv c)
    (fun c ↦ connBlockObj_lowerSemicontinuous S col hprop hlsc c)
    (fun c ↦ connBlockLinMap_injective G S col hS hcard c) hρ
    ⟨connColorPackEquiv S col (partialCopy S xStar), lam₀, hkkt₀⟩ hadmm
  let xLim := (connColorPackEquiv S col).symm yLim
  have hpack : connColorPackEquiv S col xLim = yLim := (connColorPackEquiv S col).apply_symm_apply _
  obtain ⟨zStar, hzStar⟩ := (isPartialConsensus_iff_exists_global hS xLim).mp
    ((isMultiBlockFeasible_connBlockLinMap_iff G S col xLim).mp (hpack ▸ hmin.1))
  have hyEq : yLim = connColorPackEquiv S col (partialCopy S zStar) := by
    rw [← hpack, show xLim = partialCopy S zStar from funext fun p ↦ by ext l; exact hzStar p l]
  exact ⟨zStar, isMinOn_primalObjective_of_isMultiBlockMin col (hyEq ▸ hmin),
    tendsto_node_of_tendsto_pack (hyEq ▸ hy_conv)⟩
/-- **Theorem 4.7, part (b) (`Teo:ConnectedConvergence`, repaired with `min_{p ∈ C_c} μ_p`)**:
multi-color strongly convex convergence to the unique global minimizer `xStar`. -/
theorem cadmm_connected_convergence_strongConvex [LinearOrder V] [Finite ι] [DecidableEq ι]
    {G : SimpleGraph V} {S : V → Finset ι} (hS : IsConnectedVariable G S) {C : ℕ} (hC : 2 ≤ C)
    (col : G.Coloring (Fin C)) {f : PartialNodeObjs S} {μ : V → ℝ}
    (hprop : ∀ p : V, TauCeti.IsProper (f p)) (hlsc : ∀ p : V, LowerSemicontinuous (f p))
    (hμ : ∀ p : V, 0 < μ p) (hstrong : ∀ p : V, TauCeti.IsStrongConvexEReal (μ p) (f p))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hbound : ∀ (c : Fin C) (hne : (colorClass col c).Nonempty),
      3 * ((C : ℝ) - 1) * ρ * (colorMaxVarDegree G S col c : ℝ) <
        2 * (colorClass col c).inf' hne μ)
    {xStar : ι → ℝ} (hkkt : IsConnectedClassKKT S f xStar) {x γ : ℕ → PartialNodeCopies S}
    (hseq : IsCadmmSeq G S col f ρ x γ) :
    IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ xStar ∧
    (∀ z : ι → ℝ,
      IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ z → z = xStar) ∧
    ∀ p : V, Tendsto (fun k ↦ x k p) atTop (𝓝 (partialCopy S xStar p)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨_, lam, _, _, hadmm⟩ :=
    (isCadmmSeq_iff_exists_multiBlockAdmmSeq G S col f hprop ρ x γ).mp hseq
  obtain ⟨lam₀, hkkt₀⟩ := exists_isMultiBlockKKT_of_isConnectedClassKKT hS col hkkt
  obtain ⟨μB, hμB, hscB, hμBeq⟩ := exists_colorMinStrongConvex S col hμ hstrong
  obtain ⟨_, hkktStar, hmin, _, hy_conv, _⟩ := tendsto_of_isMultiBlockAdmmSeq_hanYuan hC
    (fun c ↦ connBlockObj_isProper S col hprop c)
    (fun c ↦ connBlockObj_lowerSemicontinuous S col hprop hlsc c) hμB hscB hρ (fun c ↦ by
      have hC1 : (0 : ℝ) ≤ 3 * ((C : ℝ) - 1) * ρ := by
        have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
        nlinarith
      by_cases hne : (colorClass col c).Nonempty
      · rw [hμBeq c hne]
        exact (mul_le_mul_of_nonneg_left (opNorm_connBlockLinMap_sq_le G S col c) hC1).trans_lt
          (hbound c hne)
      · have hdeg0 : colorMaxVarDegree G S col c = 0 := by
          rw [colorMaxVarDegree_def, not_nonempty_iff_eq_empty.mp hne]; simp
        linarith [mul_nonpos_of_nonneg_of_nonpos hC1
          ((opNorm_connBlockLinMap_sq_le G S col c).trans_eq (by simp [hdeg0])), hμB c])
    ⟨lam₀, hkkt₀⟩ hadmm
  refine ⟨isMinOn_primalObjective_of_isMultiBlockMin col hmin, fun z hz ↦ ?_,
    tendsto_node_of_tendsto_pack hy_conv⟩
  have heq := eq_of_isMultiBlockMin_of_strongConvex hμB hscB hkktStar
    ⟨(isMultiBlockFeasible_connBlockLinMap_iff G S col _).mpr
        (isPartialConsensus_partialCopy G S z), fun y hy ↦ by
      let x' := (connColorPackEquiv S col).symm y
      have hy_eq : connColorPackEquiv S col x' = y := (connColorPackEquiv S col).apply_symm_apply _
      obtain ⟨z', hz'⟩ := (isPartialConsensus_iff_exists_global hS x').mp
        ((isMultiBlockFeasible_connBlockLinMap_iff G S col x').mp (hy_eq ▸ hy))
      rw [← hy_eq, show x' = partialCopy S z' from funext fun p ↦ by ext l; exact hz' p l,
        multiBlockObj_connBlockObj_eq_partialCopyObj, multiBlockObj_connBlockObj_eq_partialCopyObj,
        partialCopyObj_partialCopy, partialCopyObj_partialCopy]; exact hz (Set.mem_univ z')⟩
  funext l; obtain ⟨p, hlp⟩ := hS.isWellFormulated l
  simpa only [connColorPackEquiv_apply, partialCopy_apply] using congrArg
    (fun y : ∀ c, ConnColorBlock S col c ↦ y (col p) ⟨p, mem_colorClass.mpr rfl⟩ ⟨l, hlp⟩) heq
/-- **Theorem 4.7 (`Teo:ConnectedConvergence`, combined disjunction)**. -/
theorem cadmm_connected_convergence [LinearOrder V] [Finite ι] [DecidableEq ι]
    {G : SimpleGraph V} {S : V → Finset ι} (hS : IsConnectedVariable G S) {C : ℕ}
    (col : G.Coloring (Fin C)) {f : PartialNodeObjs S} (hprop : ∀ p : V, TauCeti.IsProper (f p))
    (hconv : ∀ p : V, Convex ℝ {q : EuclideanSpace ℝ (S p) × ℝ | f p q.1 ≤ q.2})
    (hlsc : ∀ p : V, LowerSemicontinuous (f p)) {ρ : ℝ} (hρ : 0 < ρ) {xStar : ι → ℝ}
    (hkkt : IsConnectedClassKKT S f xStar) {x γ : ℕ → PartialNodeCopies S}
    (hseq : IsCadmmSeq G S col f ρ x γ)
    (hcase : (C = 2 ∧ ∀ l : ι, 2 ≤ (varNodes S l).card) ∨
      (2 ≤ C ∧ ∃ μ : V → ℝ, (∀ p : V, 0 < μ p) ∧
        (∀ p : V, TauCeti.IsStrongConvexEReal (μ p) (f p)) ∧
        ∀ (c : Fin C) (hne : (colorClass col c).Nonempty),
          3 * ((C : ℝ) - 1) * ρ * (colorMaxVarDegree G S col c : ℝ) <
            2 * (colorClass col c).inf' hne μ)) :
    ∃ zStar : ι → ℝ,
      IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ zStar ∧
      ∀ p : V, Tendsto (fun k ↦ x k p) atTop (𝓝 (partialCopy S zStar p)) := by
  rcases hcase with ⟨rfl, hcard⟩ | ⟨hC, μ, hμ, hstrong, hbound⟩
  · exact cadmm_connected_convergence_twoColor hS hcard col hprop hconv hlsc hρ hkkt hseq
  · obtain ⟨hmin, _, hconv_seq⟩ := cadmm_connected_convergence_strongConvex hS hC col hprop hlsc hμ
      hstrong hρ hbound hkkt hseq
    exact ⟨xStar, hmin, hconv_seq⟩
end ConvergenceTheory

/-! ### 5. Counterexamples and Intended-Domain Witnesses -/
section CounterexamplesAndWitnesses
private lemma shifted_half_norm_sq_props {α : Type*} [Fintype α] (a : EuclideanSpace ℝ α) :
    let φ : EuclideanSpace ℝ α → EReal := fun u ↦ ((‖u - a‖ ^ 2 / 2 : ℝ) : EReal)
    TauCeti.IsProper φ ∧ LowerSemicontinuous φ ∧ TauCeti.IsStrongConvexEReal (1 : ℝ) φ ∧
      Convex ℝ {q : EuclideanSpace ℝ α × ℝ | φ q.1 ≤ q.2} ∧
      ∀ u, u - a ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ α)) φ u := by
  intro φ
  have hsc : TauCeti.IsStrongConvexEReal (1 : ℝ) φ := by
    refine TauCeti.isStrongConvexEReal_coe (strongConvexOn_iff_convex.mpr ?_)
    rw [show (fun u : EuclideanSpace ℝ α ↦ ‖u - a‖ ^ 2 / 2 - 1 / 2 * ‖u‖ ^ 2) =
        fun u ↦ -⟪u, a⟫_ℝ + ‖a‖ ^ 2 / 2 by ext u; rw [norm_sub_sq_real]; ring]
    exact ⟨convex_univ, fun u _ v _ s t _ _ hst ↦ by
      simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]; nlinarith⟩
  refine ⟨TauCeti.isProper_coe _,
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous, hsc,
    fun p hp q hq s t hs ht hst ↦ ?_, fun u ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    have hpt : φ p.1 ≠ ⊤ := fun h ↦ by simp [h] at hp
    have hqt : φ q.1 ≠ ⊤ := fun h ↦ by simp [h] at hq
    rw [← EReal.coe_toReal hpt (hsc.1 p.1), EReal.coe_le_coe_iff] at hp
    rw [← EReal.coe_toReal hqt (hsc.1 q.1), EReal.coe_le_coe_iff] at hq
    have h := hsc.2.2 hpt hqt hs ht hst; simp only [smul_eq_mul] at h
    rw [← EReal.coe_toReal (hsc.2.1 hpt hqt hs ht hst) (hsc.1 _), EReal.coe_le_coe_iff]
    nlinarith [show 0 ≤ (1 : ℝ) / 2 * s * t * ‖p.1 - q.1‖ ^ 2 by positivity]
  · rw [TauCeti.mem_subdifferential_coe_iff]; intro z; rw [innerₗ_apply_apply]
    rw [show z - a = (u - a) + (z - u) by abel, norm_add_sq_real, real_inner_comm (u - a) (z - u)]
    linarith [sq_nonneg ‖z - u‖]
private lemma path3_dep_connected :
    IsConnectedVariable (pathGraph 3) ![({0} : Finset (Fin 2)), {0, 1}, {1}] := fun l ↦ by
  rw [isConnectedComponent_iff]; fin_cases l <;>
    refine SimpleGraph.Connected.of_isUniversal (v := ⟨1, mem_varNodes.mpr (by decide)⟩)
      fun ⟨v, hv⟩ hne ↦ by
      have hm := mem_varNodes.mp hv
      fin_cases v <;> first | exact absurd rfl hne | (simp at hm; done) |
        exact (varSubgraph_adj _ _ _ _ _).mpr (by simp [pathGraph_adj])
/-- **Counterexample (Theorem 4.7(b), Eq. (4.41))**: on `P_3` with
non-global `S = [{0}, {0, 1}, {1}]`, `|C_0| = 2`, `connBlockObj` is `1`- but not `2`-strongly
convex. -/
theorem connBlockObj_strongConvex_sum_counterexample :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let S : Fin 3 → Finset (Fin 2) := ![({0} : Finset (Fin 2)), {0, 1}, {1}]
    let col : G.Coloring (Fin 2) := SimpleGraph.Coloring.mk ![0, 1, 0] fun {u v} hadj ↦ by
      fin_cases u <;> fin_cases v <;> simp [G, pathGraph_adj] at hadj <;> decide
    let f : PartialNodeObjs S := fun _ u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal)
    let μ : Fin 3 → ℝ := fun _ ↦ 1
    G.Connected ∧ IsConnectedVariable G S ∧ ¬ IsGlobalVariable S ∧ (colorClass col 0).card = 2 ∧
      (∀ p : Fin 3, TauCeti.IsStrongConvexEReal (μ p) (f p)) ∧
      TauCeti.IsStrongConvexEReal 1 (connBlockObj S col f 0) ∧
      ¬ TauCeti.IsStrongConvexEReal (∑ p ∈ colorClass col 0, μ p) (connBlockObj S col f 0) := by
  intro G S col f μ
  have hC0 : colorClass col 0 = {0, 2} := by
    ext p; fin_cases p <;> simp only [mem_colorClass, mem_insert, mem_singleton] <;> decide
  have hcard : (colorClass col 0).card = 2 := by rw [hC0]; decide
  have hsc : ∀ p : Fin 3, TauCeti.IsStrongConvexEReal (μ p) (f p) := fun _ ↦ by
    simpa only [f, μ, sub_zero] using (shifted_half_norm_sq_props (0 : EuclideanSpace ℝ _)).2.2.1
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by decide), path3_dep_connected,
    fun h ↦ by have h02 := h 0 2; simp [S] at h02, hcard, hsc,
    connBlockObj_isStrongConvexEReal S col hsc 0 (fun _ _ ↦ le_rfl), fun hbad ↦ ?_⟩
  rw [show ∑ p ∈ colorClass col 0, μ p = 2 by rw [sum_const, hcard]; norm_num [μ]] at hbad
  let v : ConnColorBlock S col 0 := WithLp.toLp 2 fun p : colorClass col 0 ↦
    if p.1 = 0 then WithLp.toLp 2 (fun _ : S p.1 ↦ (2 : ℝ)) else 0
  have hu0 : connBlockObj S col f 0 (0 : ConnColorBlock S col 0) ≠ ⊤ :=
    sum_ne_top_of_forall _ _ fun _ _ ↦ EReal.coe_ne_top _
  have hv0 : connBlockObj S col f 0 v ≠ ⊤ := sum_ne_top_of_forall _ _ fun _ _ ↦ EReal.coe_ne_top _
  have hineq := hbad.2.2 hu0 hv0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hval : ∀ w : ConnColorBlock S col 0, (connBlockObj S col f 0 w).toReal = ‖w‖ ^ 2 / 2 :=
    fun w ↦ by
      rw [connBlockObj_def, sum_ereal_toReal univ _ (fun _ _ ↦ EReal.coe_ne_bot _)
        (fun _ _ ↦ EReal.coe_ne_top _), norm_sq_piLp2_eq_sum, sum_div]
      exact sum_congr rfl fun _ _ ↦ by simp
  have hnorm_v : ‖v‖ ^ 2 = 4 := by
    rw [norm_sq_piLp2_eq_sum, sum_eq_single (⟨0, by rw [hC0]; simp⟩ : colorClass col 0)
      (fun p _ hne ↦ by simp [v, show p.1 ≠ 0 from fun h ↦ hne (Subtype.ext h)])
      (fun hm ↦ absurd (mem_univ _) hm), norm_sq_euclidean_eq_sum]
    simp [v, show (S 0).card = 1 by decide]; norm_num
  simp only [smul_zero, zero_add, hval, smul_eq_mul, zero_sub, norm_neg, norm_zero, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, hnorm_v] at hineq
  norm_num at hineq
/-- **Footnote 1 sharpness counterexample (`partialClass.tex` 1213)**: `K_2`, `S = [{0}, ∅]`. -/
theorem connBlockLinMap_not_injective_of_card_one :
    let G : SimpleGraph (Fin 2) := ⊤
    let S : Fin 2 → Finset (Fin 1) := ![({0} : Finset (Fin 1)), ∅]
    let col : G.Coloring (Fin 2) := SimpleGraph.Coloring.mk id fun h ↦ h
    G.Connected ∧ IsConnectedVariable G S ∧ (varNodes S 0).card = 1 ∧
      varDegree G S 0 0 = 0 ∧ ¬ Function.Injective (connBlockLinMap G S col 0) := by
  intro G S col
  have hV0 : varNodes S 0 = {0} := by ext p; fin_cases p <;> simp [mem_varNodes, S]
  have hdeg0 : varDegree G S 0 0 = 0 := by
    rw [varDegree_def, card_eq_zero, eq_empty_iff_forall_notMem]
    intro j hj; have hj' := (mem_varNeighbors.mp hj).2
    fin_cases j <;> [exact (mem_varNeighbors.mp hj).1.ne rfl; simp [S] at hj']
  refine ⟨SimpleGraph.connected_top, fun l ↦ by
      obtain rfl : l = 0 := Fin.eq_zero l; rw [isConnectedComponent_iff]
      exact SimpleGraph.Connected.of_isUniversal (v := ⟨0, by rw [hV0]; simp⟩) fun ⟨v, hv⟩ hne ↦
        absurd (Subtype.ext (by rw [hV0, mem_singleton] at hv; exact hv.symm)) hne,
    by rw [hV0]; decide, hdeg0, fun hinj ↦ ?_⟩
  let u : ConnColorBlock S col 0 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hmap0 : connBlockLinMap G S col 0 u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
    rw [norm_sq_connBlockLinMap]; refine sum_eq_zero fun p _ ↦ sum_eq_zero fun l _ ↦ ?_
    rw [show varDegree G S p.1 l.1 = 0 by
      rw [Fin.eq_zero l.1]
      exact (congrArg (varDegree G S · 0) (mem_colorClass.mp p.2)).trans hdeg0]; simp)
  have he := congrArg (fun w : ConnColorBlock S col 0 ↦
    w ⟨0, mem_colorClass.mpr rfl⟩ ⟨0, by decide⟩) (hinj (hmap0.trans (map_zero _).symm))
  norm_num [u] at he
/-- **2-color witness (`C = 2`, strictly non-global connected variable)** on `P_3`. -/
theorem path3_connected_twoColor_witness :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let S : Fin 3 → Finset (Fin 2) := ![({0} : Finset (Fin 2)), {0, 1}, {1}]
    let col : G.Coloring (Fin 2) := SimpleGraph.Coloring.mk ![0, 1, 0] fun {u v} hadj ↦ by
      fin_cases u <;> fin_cases v <;> simp [G, pathGraph_adj] at hadj <;> decide
    let a : PartialNodeCopies S := fun p ↦ WithLp.toLp 2 fun _ ↦ if p = 1 then (0 : ℝ) else 2
    let f : PartialNodeObjs S := fun p u ↦ ((‖u - a p‖ ^ 2 / 2 : ℝ) : EReal)
    G.Connected ∧ IsConnectedVariable G S ∧ ¬ IsGlobalVariable S ∧
      ∃ (x γ : ℕ → PartialNodeCopies S) (zStar : Fin 2 → ℝ), IsCadmmSeq G S col f 1 x γ ∧
        IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ zStar ∧
        ∀ p : Fin 3, Tendsto (fun k ↦ x k p) atTop (𝓝 (partialCopy S zStar p)) := by
  intro G S col a f
  have hV0 : varNodes S 0 = {0, 1} := by ext p; fin_cases p <;> simp [mem_varNodes, S]
  have hV1 : varNodes S 1 = {1, 2} := by ext p; fin_cases p <;> simp [mem_varNodes, S]
  have hcard : ∀ l : Fin 2, 2 ≤ (varNodes S l).card := fun l ↦ by
    fin_cases l <;> [change 2 ≤ (varNodes S 0).card; change 2 ≤ (varNodes S 1).card] <;>
      [rw [hV0]; rw [hV1]] <;> decide
  have hkkt : IsConnectedClassKKT S f (fun _ ↦ 1) := by
    refine ⟨fun p ↦ partialCopy S (fun _ ↦ 1) p - a p,
      fun p ↦ (shifted_half_norm_sq_props (a p)).2.2.2.2 _, fun l ↦ ?_⟩
    fin_cases l <;> [change ∑ p ∈ varNodes S 0, (if hl : 0 ∈ S p then _ else 0) = 0;
      change ∑ p ∈ varNodes S 1, (if hl : 1 ∈ S p then _ else 0) = 0]
    · rw [hV0, sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp only [dite_eq_left (by decide : (0 : Fin 2) ∈ S 0),
        dite_eq_left (by decide : (0 : Fin 2) ∈ S 1), PiLp.sub_apply, partialCopy_apply]
      norm_num [a]
    · rw [hV1, sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp only [dite_eq_left (by decide : (1 : Fin 2) ∈ S 1),
        dite_eq_left (by decide : (1 : Fin 2) ∈ S 2), PiLp.sub_apply, partialCopy_apply]
      norm_num [a]
  have hp := fun p ↦ shifted_half_norm_sq_props (a p)
  obtain ⟨x, γ, hseq⟩ := exists_isCadmmSeq_of_injective path3_dep_connected hcard col
    (fun p ↦ (hp p).1) (fun p ↦ (hp p).2.2.2.1) (fun p ↦ (hp p).2.1) one_pos
  obtain ⟨zStar, hmin, hconv_seq⟩ := cadmm_connected_convergence_twoColor path3_dep_connected hcard
    col (fun p ↦ (hp p).1) (fun p ↦ (hp p).2.2.2.1) (fun p ↦ (hp p).2.1) one_pos hkkt hseq
  exact ⟨SimpleGraph.connected_pathGraph.mpr (by decide), path3_dep_connected,
    fun h ↦ by have h02 := h 0 2; simp [S] at h02, x, γ, zStar, hseq, hmin, hconv_seq⟩
/-- **3-color strongly convex witness (`C = 3`, non-global connected variable)** on `Fin 4`. -/
theorem star4_connected_threeColor_witness :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun u v : Fin 4 ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3)
    let S : Fin 4 → Finset (Fin 2) := ![({0} : Finset (Fin 2)), {0}, {0, 1}, {1}]
    let col : G.Coloring (Fin 3) := SimpleGraph.Coloring.mk ![0, 1, 2, 0] fun {u v} hadj ↦ by
      fin_cases u <;> fin_cases v <;> simp [G] at hadj <;> decide
    let f : PartialNodeObjs S := fun _ u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal)
    let ρ : ℝ := 1 / 10
    G.Connected ∧ IsConnectedVariable G S ∧ ¬ IsGlobalVariable S ∧
      ∃ x γ : ℕ → PartialNodeCopies S, IsCadmmSeq G S col f ρ x γ ∧
        IsMinOn (primalObjective S (fun p u ↦ f p (WithLp.toLp 2 u))) Set.univ (0 : Fin 2 → ℝ) ∧
        ∀ p : Fin 4, Tendsto (fun k ↦ x k p) atTop (𝓝 (partialCopy S 0 p)) := by
  classical
  intro G S col f ρ
  have hS : IsConnectedVariable G S := fun l ↦ by
    rw [isConnectedComponent_iff]; fin_cases l <;>
      refine SimpleGraph.Connected.of_isUniversal (v := ⟨2, mem_varNodes.mpr (by decide)⟩)
        fun ⟨v, hv⟩ hne ↦ by
        have hv' := mem_varNodes.mp hv
        fin_cases v <;> first | exact absurd rfl hne | (simp [S] at hv'; done) |
          exact (varSubgraph_adj _ _ _ _ _).mpr (by simp [G])
  have hsc : ∀ p : Fin 4, TauCeti.IsStrongConvexEReal 1 (f p) := fun _ ↦ by
    simpa only [f, sub_zero] using (shifted_half_norm_sq_props (0 : EuclideanSpace ℝ _)).2.2.1
  have hprop : ∀ p : Fin 4, TauCeti.IsProper (f p) := fun _ ↦ TauCeti.isProper_coe _
  have hlsc : ∀ p : Fin 4, LowerSemicontinuous (f p) :=
    fun _ ↦ (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  have hρ : 0 < ρ := by norm_num [ρ]
  have hbound : ∀ (c : Fin 3) (hne : (colorClass col c).Nonempty),
      3 * ((3 : ℝ) - 1) * ρ * (colorMaxVarDegree G S col c : ℝ) <
        2 * (colorClass col c).inf' hne (fun _ ↦ (1 : ℝ)) := fun c hne ↦ by
    have hinf : (colorClass col c).inf' hne (fun _ ↦ (1 : ℝ)) = 1 :=
      le_antisymm (let ⟨p, hp⟩ := hne; inf'_le _ hp) ((le_inf'_iff hne _).mpr fun _ _ ↦ le_rfl)
    have hmax : (colorMaxVarDegree G S col c : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.sup_le fun p _ ↦ Finset.sup_le fun l _ ↦ by
        rw [varDegree_def, show varNeighbors G S p l =
          univ.filter (fun j : Fin 4 ↦ G.Adj p j ∧ l ∈ S j) by ext j; simp [mem_varNeighbors]]
        fin_cases p <;> fin_cases l <;> decide : colorMaxVarDegree G S col c ≤ 2)
    rw [hinf]; dsimp only [ρ]; nlinarith
  have hkkt : IsConnectedClassKKT S f (0 : Fin 2 → ℝ) := ⟨fun _ ↦ 0, fun p ↦ by
    rw [show partialCopy S (0 : Fin 2 → ℝ) p = 0 by ext l; rfl]
    have hsub := (shifted_half_norm_sq_props (0 : EuclideanSpace ℝ (S p))).2.2.2.2 0
    simpa only [f, sub_zero] using hsub, fun _ ↦ sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl⟩
  obtain ⟨x, γ, hseq⟩ := exists_isCadmmSeq_of_strongConvex col hprop hlsc (fun _ ↦ one_pos) hsc hρ
  obtain ⟨hmin, _, hconv_seq⟩ := cadmm_connected_convergence_strongConvex hS (by decide : 2 ≤ 3)
    col hprop hlsc (fun _ ↦ one_pos) hsc hρ hbound hkkt hseq
  exact ⟨SimpleGraph.Connected.of_isUniversal (v := (2 : Fin 4)) fun v hv ↦ by
      fin_cases v <;> [simp [G]; simp [G]; exact absurd rfl hv; simp [G]],
    hS, fun h ↦ by have h03 := h 0 3; simp [S] at h03, x, γ, hseq, hmin, hconv_seq⟩
end CounterexamplesAndWitnesses
end Papers.arxiv_1312_0263
