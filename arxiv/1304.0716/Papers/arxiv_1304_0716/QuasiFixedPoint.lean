module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Fixed point theorems for
   nonconvex valued correspondences and applications in game theory", arXiv:1304.0716,
   https://arxiv.org/abs/1304.0716. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1304_0716.Defs
public import Mathlib.Topology.Semicontinuity.Michael
public import Mathlib.Topology.UrysohnsLemma

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Kim's Quasi Fixed-Point Theorem and Equilibrium Existence for Generalized Quasi-Games

This module formalizes Section 4 (Kim's quasi fixed-point theorem and equilibrium existence
theorems for generalized quasi-games) of Monica Patriche, *Fixed point theorems for nonconvex
valued correspondences and applications in game theory* (`arXiv:1304.0716v1`):

- Theorem 9 (`main.tex:555-580`): Kim's quasi fixed-point theorem
  (`exists_quasi_fixedPt_kim`), proved via the Fan–Glicksberg fixed-point theorem.
- Upper semicontinuity of the pointwise closure correspondence into a compact Hausdorff space
  (`isUpperSemicontinuousOn_closure_of_isCompact`).
- Theorem 10 (`main.tex:705-737`): Kim's equilibrium existence theorem for generalized
  quasi-games (`exists_equilibrium_kim`).
- Theorem 11 (`main.tex:742-771`): Equilibrium existence for generalized quasi-games under weak
  natural quasiconvexity (`exists_equilibrium_of_wnq`), proved via a finite-polytope continuous
  selection lemma for WNQ correspondences and homothetic simplex covers.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1304_0716

open Set Filter Topology
open scoped Pointwise

/-! ## Theorem 9: Kim's Quasi Fixed-Point Theorem (`main.tex:555-580`) -/

/-- Theorem 9 (`main.tex:555-580`, Kim's quasi fixed-point theorem): Let $X_i \subseteq E_i$
($i \in I$) and $Y_j \subseteq F_j$ ($j \in J$) be nonempty compact convex subsets of Hausdorff
locally convex topological vector spaces, and set $Z = \prod_i X_i \times \prod_j Y_j$. If each
$\Phi_i$ has an open active domain $W_i = \{z \in Z \mid \Phi_i(z) \ne \emptyset\}$ in $Z$ and
admits a continuous selection $f_i : W_i \to X_i$, while each $\Psi_j$ is upper semicontinuous
on $Z$ with nonempty closed convex values in $Y_j$, then there exists $z^* = (x^*, y^*) \in Z$
such that for every $i \in I$, either $\Phi_i(z^*) = \emptyset$ or $x^*_i \in \Phi_i(z^*)$, and
for every $j \in J$, $y^*_j \in \Psi_j(z^*)$. -/
theorem exists_quasi_fixedPt_kim {I J : Type*} {E : I → Type*} {F : J → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)] [∀ j, TopologicalSpace (F j)]
    [∀ j, IsTopologicalAddGroup (F j)] [∀ j, ContinuousSMul ℝ (F j)]
    [∀ j, LocallyConvexSpace ℝ (F j)] [∀ j, T2Space (F j)]
    {X : ∀ i, Set (E i)} {Y : ∀ j, Set (F j)}
    (hX_ne : ∀ i, (X i).Nonempty) (hX_cpt : ∀ i, IsCompact (X i))
    (hX_conv : ∀ i, Convex ℝ (X i))
    (hY_ne : ∀ j, (Y j).Nonempty) (hY_cpt : ∀ j, IsCompact (Y j))
    (hY_conv : ∀ j, Convex ℝ (Y j))
    {Φ : ∀ i, ((∀ i, E i) × (∀ j, F j)) → Set (E i)}
    {Ψ : ∀ j, ((∀ i, E i) × (∀ j, F j)) → Set (F j)}
    (hW_open : ∀ i, IsOpen
      ((Subtype.val : ((univ.pi X) ×ˢ (univ.pi Y)) → _) ⁻¹'
        {z ∈ (univ.pi X) ×ˢ (univ.pi Y) | (Φ i z).Nonempty}))
    (hΦ_sel : ∀ i, ∃ f : ((∀ i, E i) × (∀ j, F j)) → E i,
      ContinuousOn f {z ∈ (univ.pi X) ×ˢ (univ.pi Y) | (Φ i z).Nonempty} ∧
      ∀ z ∈ (univ.pi X) ×ˢ (univ.pi Y), (Φ i z).Nonempty → f z ∈ Φ i z ∧ f z ∈ X i)
    (hΨ_usc : ∀ j, IsUpperSemicontinuousOn ((univ.pi X) ×ˢ (univ.pi Y)) (Ψ j))
    (hΨ_ne : ∀ j, ∀ z ∈ (univ.pi X) ×ˢ (univ.pi Y), (Ψ j z).Nonempty)
    (hΨ_closed : ∀ j, ∀ z ∈ (univ.pi X) ×ˢ (univ.pi Y), IsClosed (Ψ j z))
    (hΨ_conv : ∀ j, ∀ z ∈ (univ.pi X) ×ˢ (univ.pi Y), Convex ℝ (Ψ j z))
    (hΨ_sub : ∀ j, ∀ z ∈ (univ.pi X) ×ˢ (univ.pi Y), Ψ j z ⊆ Y j) :
    ∃ zStar ∈ (univ.pi X) ×ˢ (univ.pi Y),
      (∀ i : I, Φ i zStar = ∅ ∨ zStar.1 i ∈ Φ i zStar) ∧
      ∀ j : J, zStar.2 j ∈ Ψ j zStar := by
  classical
  let Z : Set ((∀ i, E i) × (∀ j, F j)) := (univ.pi X) ×ˢ (univ.pi Y)
  let W : I → Set ((∀ i, E i) × (∀ j, F j)) := fun i ↦ {z ∈ Z | (Φ i z).Nonempty}
  choose f hf_cont hf_mem using hΦ_sel
  let Φ' : ∀ i, ((∀ i, E i) × (∀ j, F j)) → Set (E i) :=
    fun i z ↦ if z ∈ W i then {f i z} else X i
  let Φ_prod : ((∀ i, E i) × (∀ j, F j)) → Set ((∀ i, E i) × (∀ j, F j)) :=
    fun z ↦ (univ.pi fun i ↦ Φ' i z) ×ˢ (univ.pi fun j ↦ Ψ j z)
  have hZ_ne : Z.Nonempty :=
    (univ_pi_nonempty_iff.mpr hX_ne).prod (univ_pi_nonempty_iff.mpr hY_ne)
  have hZ_cpt : IsCompact Z :=
    (isCompact_univ_pi hX_cpt).prod (isCompact_univ_pi hY_cpt)
  have hZ_conv : Convex ℝ Z :=
    (convex_pi fun i _ ↦ hX_conv i).prod (convex_pi fun j _ ↦ hY_conv j)
  have hΦ'_ne : ∀ i, ∀ z ∈ Z, (Φ' i z).Nonempty := by
    intro i z _
    dsimp [Φ']
    split_ifs
    · exact singleton_nonempty _
    · exact hX_ne i
  have hΦ'_sub : ∀ i, ∀ z ∈ Z, Φ' i z ⊆ X i := by
    intro i z hz
    dsimp [Φ']
    split_ifs with hW
    · exact singleton_subset_iff.mpr (hf_mem i z hz hW.2).2
    · exact Subset.rfl
  have hΦ'_conv : ∀ i, ∀ z ∈ Z, Convex ℝ (Φ' i z) := by
    intro i z _
    dsimp [Φ']
    split_ifs
    · exact convex_singleton _
    · exact hX_conv i
  have hΦ'_graph : ∀ i, IsClosed {p : Z × X i | p.2.1 ∈ Φ' i p.1.1} := by
    intro i
    rw [← isOpen_compl_iff]
    have hcompl :
        {p : Z × X i | p.2.1 ∈ Φ' i p.1.1}ᶜ =
          {p : Z × X i | p.1.1 ∈ W i ∧ p.2.1 ≠ f i p.1.1} := by
      ext ⟨z, x⟩
      simp only [mem_compl_iff, mem_ofPred_eq, Φ']
      split_ifs with hW
      · simp [hW]
      · simp [hW, x.2]
    rw [hcompl, isOpen_iff_mem_nhds]
    rintro ⟨z₀, x₀⟩ ⟨hz₀W, hne⟩
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hx₀U₁, hfU₂, hdisj⟩ := t2_separation hne
    have hf_sub : ContinuousOn (fun z : Z ↦ f i z.1) ((Subtype.val : Z → _) ⁻¹' W i) :=
      (hf_cont i).comp continuous_subtype_val.continuousOn (mapsTo_preimage _ _)
    have hcontAt : ContinuousAt (fun z : Z ↦ f i z.1) z₀ :=
      hf_sub.continuousAt ((hW_open i).mem_nhds hz₀W)
    have hpre_nhds : (fun z : Z ↦ f i z.1) ⁻¹' U₂ ∈ 𝓝 z₀ :=
      hcontAt.preimage_mem_nhds (hU₂o.mem_nhds hfU₂)
    have hV_nhds : ((Subtype.val : Z → _) ⁻¹' W i) ∩ ((fun z : Z ↦ f i z.1) ⁻¹' U₂) ∈ 𝓝 z₀ :=
      inter_mem ((hW_open i).mem_nhds hz₀W) hpre_nhds
    have hU_nhds : ((Subtype.val : X i → E i) ⁻¹' U₁) ∈ 𝓝 x₀ :=
      (hU₁o.preimage continuous_subtype_val).mem_nhds hx₀U₁
    refine Filter.mem_of_superset (prod_mem_nhds hV_nhds hU_nhds) ?_
    rintro ⟨z, x⟩ ⟨⟨hzW, hfzU₂⟩, hxU₁⟩
    refine ⟨hzW, fun heq ↦ ?_⟩
    simp only [mem_preimage] at hxU₁ hfzU₂
    dsimp only at heq
    rw [heq] at hxU₁
    exact disjoint_left.mp hdisj hxU₁ hfzU₂
  have hΨ_graph : ∀ j, IsClosed {p : Z × Y j | (p.2 : F j) ∈ Ψ j (p.1 : _)} := by
    intro j
    apply isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact
    · exact isUpperSemicontinuousOn_iff_upperHemicontinuousOn.mp (hΨ_usc j)
    · intro z hz
      exact (hY_cpt j).of_isClosed_subset (hΨ_closed j z hz) (hΨ_sub j z hz)
  have hclosed_prod : HasClosedGraphOn Z Φ_prod := by
    rw [hasClosedGraphOn_iff]
    have hgraph_eq :
        correspondenceSubspaceGraph Z Φ_prod =
          (⋂ i : I, (fun p : Z × Z ↦ (p.1, (⟨p.2.1.1 i, p.2.2.1 i (mem_univ i)⟩ : X i))) ⁻¹'
            {q : Z × X i | q.2.1 ∈ Φ' i q.1.1}) ∩
          (⋂ j : J, (fun p : Z × Z ↦ (p.1, (⟨p.2.1.2 j, p.2.2.2 j (mem_univ j)⟩ : Y j))) ⁻¹'
            {q : Z × Y j | (q.2 : F j) ∈ Ψ j (q.1 : _)}) := by
      ext ⟨z₁, z₂⟩
      simp [mem_correspondenceSubspaceGraph_iff, Φ_prod]
    rw [hgraph_eq]
    refine IsClosed.inter (isClosed_iInter fun i ↦ (hΦ'_graph i).preimage ?_)
      (isClosed_iInter fun j ↦ (hΨ_graph j).preimage ?_)
    · exact continuous_fst.prodMk
        (((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).comp
          continuous_snd |>.subtype_mk _)
    · exact continuous_fst.prodMk
        (((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)).comp
          continuous_snd |>.subtype_mk _)
  have hfixed := exists_isKakutaniFixedPtOn_of_locallyConvexSpace
    (K := Z) (Φ := Φ_prod) hZ_ne hZ_cpt hZ_conv hclosed_prod
    (fun z hz ↦ (univ_pi_nonempty_iff.mpr fun i ↦ hΦ'_ne i z hz).prod
      (univ_pi_nonempty_iff.mpr fun j ↦ hΨ_ne j z hz))
    (fun z hz ↦ (convex_pi fun i _ ↦ hΦ'_conv i z hz).prod
      (convex_pi fun j _ ↦ hΨ_conv j z hz))
    (fun z hz ↦ Set.prod_mono (pi_mono fun i _ ↦ hΦ'_sub i z hz)
      (pi_mono fun j _ ↦ hΨ_sub j z hz))
  rcases hfixed with ⟨zStar, hzStar⟩
  have hzStarZ : zStar ∈ Z := hzStar.mem
  have hzStar_mem : zStar ∈ Φ_prod zStar := hzStar.mem_apply
  refine ⟨zStar, hzStarZ, fun i ↦ ?_, fun j ↦ hzStar_mem.2 j (mem_univ j)⟩
  by_cases hne : (Φ i zStar).Nonempty
  · right
    have hmem : zStar.1 i ∈ Φ' i zStar := hzStar_mem.1 i (mem_univ i)
    have hW : zStar ∈ W i := ⟨hzStarZ, hne⟩
    simp only [Φ', hW, ite_true, mem_singleton_iff] at hmem
    rw [hmem]
    exact (hf_mem i zStar hzStarZ hne).1
  · left
    exact not_nonempty_iff_eq_empty.mp hne

/-! ## Upper Semicontinuity of Closure Correspondences -/

/-- If $T : X \to 2^F$ is upper semicontinuous on $A \subseteq X$ with values contained in a
compact subset $Y$ of a Hausdorff space $F$, then the pointwise closure correspondence
$x \mapsto \mathrm{cl}(T(x))$ is also upper semicontinuous on $A$. -/
theorem isUpperSemicontinuousOn_closure_of_isCompact {X F : Type*}
    [TopologicalSpace X] [TopologicalSpace F] [T2Space F]
    {A : Set X} {Y : Set F} {T : X → Set F}
    (hY : IsCompact Y) (hTY : ∀ x ∈ A, T x ⊆ Y) (hT : IsUpperSemicontinuousOn A T) :
    IsUpperSemicontinuousOn A (fun x ↦ closure (T x)) := by
  rw [isUpperSemicontinuousOn_iff] at hT ⊢
  intro x hx V hVo hsub
  have hY_cl : IsClosed Y := hY.isClosed
  have hcl_sub_Y : ∀ y ∈ A, closure (T y) ⊆ Y :=
    fun y hy ↦ closure_minimal (hTY y hy) hY_cl
  have hK₁ : IsCompact (closure (T x)) :=
    hY.of_isClosed_subset isClosed_closure (hcl_sub_Y x hx)
  have hK₂ : IsCompact (Y \ V) := hY.diff hVo
  have hdisj_nhds : Disjoint (𝓝ˢ (closure (T x))) (𝓝ˢ (Y \ V)) := by
    rw [hK₁.disjoint_nhdsSet_left]
    intro a ha
    have ha_not : a ∉ Y \ V := fun h ↦ h.2 (hsub ha)
    exact (hK₂.disjoint_nhdsSet_nhds ha_not).symm
  rw [Filter.disjoint_iff] at hdisj_nhds
  rcases hdisj_nhds with ⟨S₁, hS₁, S₂, hS₂, hSdisj⟩
  rw [mem_nhdsSet_iff_exists] at hS₁ hS₂
  rcases hS₁ with ⟨U₁, hU₁o, hclU₁, hU₁S₁⟩
  rcases hS₂ with ⟨U₂, hU₂o, hdiffU₂, hU₂S₂⟩
  have hUdisj : Disjoint U₁ U₂ := hSdisj.mono hU₁S₁ hU₂S₂
  obtain ⟨W, hWo, hxW, hWsub⟩ :=
    hT x hx U₁ hU₁o (subset_closure.trans hclU₁)
  refine ⟨W, hWo, hxW, fun y hy hyW ↦ ?_⟩
  have hcl_U₁ : closure (T y) ⊆ closure U₁ := closure_mono (hWsub y hy hyW)
  have hcl_disj : Disjoint (closure U₁) U₂ := hUdisj.closure_left hU₂o
  intro z hz
  by_contra hzV
  have hzU₂ : z ∈ U₂ := hdiffU₂ ⟨hcl_sub_Y y hy hz, hzV⟩
  exact disjoint_left.mp hcl_disj (hcl_U₁ hz) hzU₂

/-! ## Shared Closedness Helper for Feasible Strategy Graphs -/

/-- For a family of upper semicontinuous correspondences $B_i$ with compact values in compact
Hausdorff strategy sets $X_i$, the set of states $(x, y) \in Z$ satisfying $y_i \in B_i(x, y)$
for all $i \in I$ is closed in $Z$. -/
private lemma isClosed_feasible_set {I : Type*} {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)]
    {Γ : GeneralizedQuasiGame I E}
    (hX_cpt : ∀ i, IsCompact (Γ.X i))
    {C : ∀ i, ((∀ j, E j) × (∀ j, E j)) → Set (E i)}
    (hC_usc : ∀ i, IsUpperSemicontinuousOn Γ.stateSpace (C i))
    (hC_closed : ∀ i, ∀ z ∈ Γ.stateSpace, IsClosed (C i z))
    (hC_sub : ∀ i, ∀ z ∈ Γ.stateSpace, C i z ⊆ Γ.X i) :
    IsClosed ((Subtype.val : Γ.stateSpace → _) ⁻¹'
      {z ∈ Γ.stateSpace | ∀ i, z.2 i ∈ C i z}) := by
  have heq :
      ((Subtype.val : Γ.stateSpace → _) ⁻¹' {z ∈ Γ.stateSpace | ∀ i, z.2 i ∈ C i z}) =
        ⋂ i : I, (fun z : Γ.stateSpace ↦
          (z, (⟨z.1.2 i, (Γ.mem_stateSpace_iff.mp z.2).2 i⟩ : Γ.X i))) ⁻¹'
          {p : Γ.stateSpace × Γ.X i | (p.2 : E i) ∈ C i p.1.1} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, mem_iInter]
    exact and_iff_right z.2
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hgr : IsClosed {p : Γ.stateSpace × Γ.X i | (p.2 : E i) ∈ C i p.1.1} := by
    apply isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact
    · exact isUpperSemicontinuousOn_iff_upperHemicontinuousOn.mp (hC_usc i)
    · intro z hz
      exact (hX_cpt i).of_isClosed_subset (hC_closed i z hz) (hC_sub i z hz)
  exact hgr.preimage <| continuous_id.prodMk <|
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-! ## Theorem 10: Kim's Equilibrium Existence Theorem (`main.tex:705-737`) -/

/-- Theorem 10 (`main.tex:705-737`, Kim [11]/[13]): Let $\Gamma = (X_i, A_i, B_i, P_i)_{i \in I}$
be a generalized quasi-game on Hausdorff locally convex spaces $E_i$ where for each $i \in I$:
(1) $X_i$ is nonempty, compact, and convex;
(2) $A_i$ is upper semicontinuous on $Z = X \times X$ with nonempty convex values in $X_i$;
(4) for each $v \in X_i$, $\{z \in Z \mid v \in A_i(z) \cap P_i(z)\}$ is open in $Z$;
(6) for each $z \in W_i = \{z \in Z \mid (A_i \cap P_i)(z) \ne \emptyset\}$,
$z_1(i) \notin \mathrm{co}(P_i(z))$.
Then there exists $z^* \in Z$ such that for all $i \in I$,
$z^*_2(i) \in \mathrm{cl}(A_i(z^*))$ and $A_i(z^*) \cap P_i(z^*) = \emptyset$.

Our proof via compactness of the feasible graph and Urysohn's lemma on the compact Hausdorff
state space establishes Theorem 10 without requiring Kim's auxiliary hypotheses (3) and (5),
hence implies the compiled statement a fortiori. -/
theorem exists_equilibrium_kim {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    (Γ : GeneralizedQuasiGame I E)
    (hX_ne : ∀ i, (Γ.X i).Nonempty)
    (hX_cpt : ∀ i, IsCompact (Γ.X i))
    (hX_conv : ∀ i, Convex ℝ (Γ.X i))
    (hA_usc : ∀ i, IsUpperSemicontinuousOn Γ.stateSpace (Γ.A i))
    (hA_ne : ∀ i, ∀ z ∈ Γ.stateSpace, (Γ.A i z).Nonempty)
    (hA_conv : ∀ i, ∀ z ∈ Γ.stateSpace, Convex ℝ (Γ.A i z))
    (hA_sub : ∀ i, ∀ z ∈ Γ.stateSpace, Γ.A i z ⊆ Γ.X i)
    (hAP_open : ∀ i, ∀ v ∈ Γ.X i,
      IsOpen ((Subtype.val : Γ.stateSpace → _) ⁻¹'
        {z ∈ Γ.stateSpace | v ∈ Γ.A i z ∩ Γ.P i z}))
    (hP_irrefl : ∀ i, ∀ z ∈ Γ.activeSet i, z.1 i ∉ convexHull ℝ (Γ.P i z)) :
    ∃ zStar ∈ Γ.stateSpace,
      ∀ i : I, zStar.2 i ∈ closure (Γ.A i zStar) ∧ Γ.A i zStar ∩ Γ.P i zStar = ∅ := by
  classical
  by_contra hno
  push Not at hno
  let Z := Γ.stateSpace
  have hZ_eq : Γ.stateSpace = (univ.pi Γ.X) ×ˢ (univ.pi Γ.X) := by
    rw [Γ.stateSpace_def, Γ.strategyProfiles_def]
  have hZ_cpt : IsCompact Z := by
    change IsCompact Γ.stateSpace
    rw [hZ_eq]
    exact (isCompact_univ_pi hX_cpt).prod (isCompact_univ_pi hX_cpt)
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_cpt
  have hclA_usc : ∀ i, IsUpperSemicontinuousOn Z (fun z ↦ closure (Γ.A i z)) :=
    fun i ↦ isUpperSemicontinuousOn_closure_of_isCompact (hX_cpt i) (hA_sub i) (hA_usc i)
  have hclA_sub : ∀ i, ∀ z ∈ Z, closure (Γ.A i z) ⊆ Γ.X i :=
    fun i z hz ↦ closure_minimal (hA_sub i z hz) (hX_cpt i).isClosed
  let G : Set ((∀ i, E i) × (∀ i, E i)) := {z ∈ Z | ∀ i, z.2 i ∈ closure (Γ.A i z)}
  let Gsub : Set Z := (Subtype.val : Z → _) ⁻¹' G
  have hGsub_closed : IsClosed Gsub :=
    isClosed_feasible_set hX_cpt hclA_usc (fun _ _ _ ↦ isClosed_closure) hclA_sub
  have hGsub_cpt : IsCompact Gsub := hGsub_closed.isCompact
  have hcov_pt : ∀ z ∈ Gsub,
      ∃ (i : I) (v : Γ.X i) (O : Set Z),
        IsOpen O ∧ z ∈ O ∧
        closure O ⊆ (Subtype.val : Z → _) ⁻¹' {w ∈ Z | v.1 ∈ Γ.A i w ∩ Γ.P i w} := by
    intro z hzG
    rcases hno z.1 z.2 with ⟨i, hi⟩
    have hne : (Γ.A i z.1 ∩ Γ.P i z.1).Nonempty := hi (hzG.2 i)
    rcases hne with ⟨v, hvA, hvP⟩
    have hvX : v ∈ Γ.X i := hA_sub i z.1 z.2 hvA
    have hUo : IsOpen ((Subtype.val : Z → _) ⁻¹' {w ∈ Z | v ∈ Γ.A i w ∩ Γ.P i w}) :=
      hAP_open i v hvX
    have hzU : z ∈ (Subtype.val : Z → _) ⁻¹' {w ∈ Z | v ∈ Γ.A i w ∩ Γ.P i w} :=
      ⟨z.2, hvA, hvP⟩
    obtain ⟨O, hOo, hzO_sub, hOcl⟩ :=
      (isCompact_singleton (x := z)).exists_isOpen_closure_subset
        (by rw [nhdsSet_singleton]; exact hUo.mem_nhds hzU)
    exact ⟨i, ⟨v, hvX⟩, O, hOo, hzO_sub rfl, hOcl⟩
  choose idx val O hOo hzO hOcl using fun z : Gsub ↦ hcov_pt z.1 z.2
  have hGcov : Gsub ⊆ ⋃ z : Gsub, O z := fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzO ⟨z, hz⟩⟩
  obtain ⟨S, hScov⟩ := hGsub_cpt.elim_finite_subcover O hOo hGcov
  have hury : ∀ k : Gsub, ∃ φ : C(Z, ℝ),
      EqOn φ 0 ((Subtype.val : Z → _) ⁻¹'
        {w ∈ Z | (val k).1 ∈ Γ.A (idx k) w ∩ Γ.P (idx k) w})ᶜ ∧
      EqOn φ 1 (closure (O k)) ∧
      ∀ z : Z, φ z ∈ Icc (0 : ℝ) 1 := by
    intro k
    refine exists_continuous_zero_one_of_isClosed ?_ isClosed_closure ?_
    · exact (hAP_open (idx k) (val k).1 (val k).2).isClosed_compl
    · exact disjoint_compl_left_iff_subset.mpr (hOcl k)
  choose φ hφ_zero hφ_one hφ_Icc using hury
  let denom : I → Z → ℝ :=
    fun i z ↦ ∑ k ∈ S, if idx k = i then φ k z else 0
  let num : ∀ i, Z → E i :=
    fun i z ↦ ∑ k ∈ S, if h : idx k = i then φ k z • (h ▸ (val k).1) else 0
  have hdenom_cont : ∀ i, Continuous (denom i) := by
    intro i
    refine continuous_finsetSum S fun k _ ↦ ?_
    by_cases h : idx k = i
    · simpa [h] using (φ k).continuous
    · simpa [h] using continuous_const
  have hnum_cont : ∀ i, Continuous (num i) := by
    intro i
    refine continuous_finsetSum S fun k _ ↦ ?_
    by_cases h : idx k = i
    · simp only [h, ↓reduceDIte]
      exact (φ k).continuous.smul continuous_const
    · simp only [h, ↓reduceDIte]
      exact continuous_const
  let W' : I → Set ((∀ j, E j) × (∀ j, E j)) :=
    fun i ↦ {z | ∃ hz : z ∈ Z, 0 < denom i ⟨z, hz⟩}
  let f : ∀ i, ((∀ j, E j) × (∀ j, E j)) → E i :=
    fun i z ↦ if hz : z ∈ Z then (denom i ⟨z, hz⟩)⁻¹ • num i ⟨z, hz⟩ else 0
  let Φ : ∀ i, ((∀ j, E j) × (∀ j, E j)) → Set (E i) :=
    fun i z ↦ if z ∈ W' i then {f i z} else ∅
  have hW'_sub_Z : ∀ i, W' i ⊆ Z := fun i z hz ↦ hz.1
  have hΦ_dom : ∀ i, {z ∈ Z | (Φ i z).Nonempty} = W' i := by
    intro i
    ext z
    simp only [mem_ofPred_eq, Φ]
    by_cases h : z ∈ W' i
    · simp [h, h.1]
    · simp [h]
  have hW'_open : ∀ i, IsOpen ((Subtype.val : Z → _) ⁻¹' W' i) := by
    intro i
    have hpre : ((Subtype.val : Z → _) ⁻¹' W' i) = {z : Z | 0 < denom i z} := by
      ext z
      simp [W']
    rw [hpre]
    exact isOpen_lt continuous_const (hdenom_cont i)
  have hf_cont : ∀ i, ContinuousOn (f i) (W' i) := by
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    let g : W' i → Z := fun z ↦ ⟨z.1, z.2.1⟩
    have hg_cont : Continuous g := continuous_subtype_val.subtype_mk _
    have hval : (W' i).domRestrict (f i) =
        fun z : W' i ↦ (denom i (g z))⁻¹ • num i (g z) := by
      ext z
      simp [Set.domRestrict, f, g, z.2.1]
    rw [hval]
    refine (((hdenom_cont i).comp hg_cont).inv₀ fun z ↦ ne_of_gt z.2.2).smul
      ((hnum_cont i).comp hg_cont)
  have hf_mem : ∀ i, ∀ z ∈ W' i,
      f i z ∈ convexHull ℝ (Γ.P i z) ∧ f i z ∈ Γ.X i ∧ z ∈ Γ.activeSet i := by
    intro i z ⟨hzZ, hpos⟩
    let S_i : Finset Gsub := S.filter fun k ↦ idx k = i ∧ 0 < φ k ⟨z, hzZ⟩
    have hsum_eq : denom i ⟨z, hzZ⟩ = ∑ k ∈ S_i, φ k ⟨z, hzZ⟩ := by
      dsimp [denom, S_i]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : idx k = i
      · simp only [h1, ↓reduceIte]
        by_cases h2 : 0 < φ k ⟨z, hzZ⟩
        · simp [h2]
        · have h0 : φ k ⟨z, hzZ⟩ = 0 :=
            le_antisymm (not_lt.mp h2) (hφ_Icc k ⟨z, hzZ⟩).1
          simp [h0]
      · simp [h1]
    have hnum_eq :
        num i ⟨z, hzZ⟩ =
          ∑ k ∈ S_i, φ k ⟨z, hzZ⟩ • (if h : idx k = i then h ▸ (val k).1 else 0) := by
      dsimp [num, S_i]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : idx k = i
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : 0 < φ k ⟨z, hzZ⟩
        · simp [h2]
        · have h0 : φ k ⟨z, hzZ⟩ = 0 :=
            le_antisymm (not_lt.mp h2) (hφ_Icc k ⟨z, hzZ⟩).1
          simp [h0]
      · simp [h1]
    let w : Gsub → ℝ := fun k ↦ (denom i ⟨z, hzZ⟩)⁻¹ * φ k ⟨z, hzZ⟩
    let pts : Gsub → E i := fun k ↦ if h : idx k = i then h ▸ (val k).1 else 0
    have hw_nonneg : ∀ k ∈ S_i, 0 ≤ w k := fun k _ ↦
      mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (hφ_Icc k ⟨z, hzZ⟩).1
    have hw_sum : ∑ k ∈ S_i, w k = 1 := by
      simp only [w, ← Finset.mul_sum, ← hsum_eq]
      exact inv_mul_cancel₀ (ne_of_gt hpos)
    have hf_eq : f i z = ∑ k ∈ S_i, w k • pts k := by
      simp only [f, hzZ, ↓reduceDIte, hnum_eq, Finset.smul_sum, w, pts, mul_smul]
    have hpts_mem : ∀ k ∈ S_i, pts k ∈ Γ.A i z ∩ Γ.P i z ∧ pts k ∈ Γ.X i := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hidx, hφpos⟩
      have hzU : ⟨z, hzZ⟩ ∈ (Subtype.val : Z → _) ⁻¹'
          {u ∈ Z | (val k).1 ∈ Γ.A (idx k) u ∩ Γ.P (idx k) u} := by
        by_contra hnot
        have hzero : φ k ⟨z, hzZ⟩ = 0 := hφ_zero k hnot
        linarith
      simp only [pts, hidx, ↓reduceDIte]
      cases hidx
      exact ⟨hzU.2, (val k).2⟩
    have hS_i_ne : S_i.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_eq
      linarith
    rcases hS_i_ne with ⟨k₀, hk₀⟩
    refine ⟨?_, ?_, Γ.mem_activeSet_iff.mpr ⟨hzZ, ⟨pts k₀, (hpts_mem k₀ hk₀).1⟩⟩⟩
    · rw [hf_eq]
      exact (convex_convexHull ℝ (Γ.P i z)).sum_mem hw_nonneg hw_sum fun k hk ↦
        subset_convexHull ℝ (Γ.P i z) (hpts_mem k hk).1.2
    · rw [hf_eq]
      exact (hX_conv i).sum_mem hw_nonneg hw_sum fun k hk ↦ (hpts_mem k hk).2
  have hfixed := exists_quasi_fixedPt_kim
    (X := Γ.X) (Y := Γ.X) hX_ne hX_cpt hX_conv hX_ne hX_cpt hX_conv
    (Φ := Φ) (Ψ := fun i z ↦ closure (Γ.A i z))
    (fun i ↦ by rw [← hZ_eq]; exact (hΦ_dom i).symm ▸ hW'_open i)
    (fun i ↦ ⟨f i, by rw [← hZ_eq]; exact (hΦ_dom i).symm ▸ hf_cont i, fun z hz hne ↦ by
      rw [← hZ_eq] at hz
      have hzW : z ∈ W' i := by
        rw [← hΦ_dom i]
        exact ⟨hz, hne⟩
      refine ⟨?_, (hf_mem i z hzW).2.1⟩
      simp [Φ, hzW]⟩)
    (hZ_eq ▸ hclA_usc)
    (fun i z hz ↦ (hA_ne i z (hZ_eq.symm ▸ hz)).closure)
    (fun _ _ _ ↦ isClosed_closure)
    (fun i z hz ↦ (hA_conv i z (hZ_eq.symm ▸ hz)).closure)
    (hZ_eq ▸ hclA_sub)
  rcases hfixed with ⟨zStar, hzStarZ', hzStar_Φ, hzStar_clA⟩
  have hzStarZ : zStar ∈ Z := by change zStar ∈ Γ.stateSpace; rwa [hZ_eq]
  have hzStarG : ⟨zStar, hzStarZ⟩ ∈ Gsub := ⟨hzStarZ, hzStar_clA⟩
  have hzStar_cov := hScov hzStarG
  simp only [mem_iUnion, exists_prop] at hzStar_cov
  rcases hzStar_cov with ⟨k, hkS, hkO⟩
  let i := idx k
  have hφ_k : φ k ⟨zStar, hzStarZ⟩ = 1 := hφ_one k (subset_closure hkO)
  have hdenom_pos : 0 < denom i ⟨zStar, hzStarZ⟩ := by
    have hle : (if idx k = i then φ k ⟨zStar, hzStarZ⟩ else 0) ≤
        denom i ⟨zStar, hzStarZ⟩ := by
      dsimp only [denom]
      refine Finset.single_le_sum
        (f := fun j ↦ if idx j = i then φ j ⟨zStar, hzStarZ⟩ else 0)
        (fun j _ ↦ ?_) hkS
      split_ifs
      · exact (hφ_Icc j ⟨zStar, hzStarZ⟩).1
      · exact le_rfl
    have hterm : (if idx k = i then φ k ⟨zStar, hzStarZ⟩ else 0) = 1 := by
      simp [i, hφ_k]
    linarith
  have hzStarW : zStar ∈ W' i := ⟨hzStarZ, hdenom_pos⟩
  have hΦ_ne : Φ i zStar ≠ ∅ := by simp [Φ, hzStarW]
  have hzStar_in : zStar.1 i ∈ Φ i zStar := (hzStar_Φ i).resolve_left hΦ_ne
  simp only [Φ, hzStarW, ite_true, mem_singleton_iff] at hzStar_in
  have ⟨hfP, _, hact⟩ := hf_mem i zStar hzStarW
  rw [← hzStar_in] at hfP
  exact hP_irrefl i zStar hact hfP

/-! ## Finite-Polytope Continuous Selection for WNQ Correspondences -/

/-- Carathéodory's theorem for finitely generated convex cones: any nonnegative linear combination
of finitely many vectors can be rewritten as a nonnegative linear combination of a linearly
independent subfamily. -/
private lemma caratheodory_cone {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) {x : E}
    (hx : ∃ (s : Finset (Fin n)) (c : Fin n → ℝ),
      (∀ k ∈ s, 0 ≤ c k) ∧ ∑ k ∈ s, c k • b k = x) :
    ∃ (B : Finset (Fin n)) (c : Fin n → ℝ),
      LinearIndependent ℝ (fun k : B ↦ b k.1) ∧
      (∀ k ∈ B, 0 ≤ c k) ∧
      ∑ k ∈ B, c k • b k = x := by
  classical
  suffices h : ∀ m : ℕ, ∀ (s : Finset (Fin n)) (c : Fin n → ℝ),
      s.card ≤ m → (∀ k ∈ s, 0 ≤ c k) → ∑ k ∈ s, c k • b k = x →
      ∃ (B : Finset (Fin n)) (c' : Fin n → ℝ),
        LinearIndependent ℝ (fun k : B ↦ b k.1) ∧
        (∀ k ∈ B, 0 ≤ c' k) ∧
        ∑ k ∈ B, c' k • b k = x by
    rcases hx with ⟨s, c, hc, hsum⟩
    exact h s.card s c le_rfl hc hsum
  intro m
  induction m with
  | zero =>
    intro s c hcard _ hsum
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨∅, c, ?_, by simp, by simpa [hs] using hsum⟩
    exact linearIndependent_empty_type
  | succ m ih =>
    intro s c hcard hc hsum
    by_cases hzero : ∃ k ∈ s, c k = 0
    · rcases hzero with ⟨k, hks, hck⟩
      have hcard' : (s.erase k).card ≤ m := by
        have hlt : (s.erase k).card < s.card := Finset.card_erase_lt_of_mem hks
        omega
      refine ih (s.erase k) c hcard' (fun j hj ↦ hc j (Finset.mem_of_mem_erase hj)) ?_
      rw [← Finset.sum_erase_add _ _ hks, hck, zero_smul, add_zero] at hsum
      exact hsum
    · push Not at hzero
      have hc_pos : ∀ k ∈ s, 0 < c k := fun k hk ↦ lt_of_le_of_ne (hc k hk) (Ne.symm (hzero k hk))
      by_cases hli : LinearIndependent ℝ (fun k : s ↦ b k.1)
      · exact ⟨s, c, hli, hc, hsum⟩
      · rw [Fintype.not_linearIndependent_iff] at hli
        rcases hli with ⟨g, hg_sum, k₀, hk₀⟩
        have hex_pos : ∃ g' : s → ℝ, (∑ k : s, g' k • b k.1 = 0) ∧ ∃ k₁ : s, 0 < g' k₁ := by
          rcases lt_or_gt_of_ne hk₀ with hneg | hpos
          · refine ⟨fun k ↦ -g k, ?_, k₀, neg_pos.mpr hneg⟩
            simp only [neg_smul, Finset.sum_neg_distrib, hg_sum, neg_zero]
          · exact ⟨g, hg_sum, k₀, hpos⟩
        rcases hex_pos with ⟨g', hg'_sum, k₁, hk₁⟩
        let P : Finset s := Finset.univ.filter fun k : s ↦ 0 < g' k
        have hP_ne : P.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁⟩⟩
        obtain ⟨kStar, hkStarP, hkStar_min⟩ :=
          Finset.exists_min_image P (fun k : s ↦ c k.1 / g' k) hP_ne
        have hgStar_pos : 0 < g' kStar := (Finset.mem_filter.mp hkStarP).2
        let t : ℝ := c kStar.1 / g' kStar
        have ht_pos : 0 < t := div_pos (hc_pos kStar.1 kStar.2) hgStar_pos
        let c' : Fin n → ℝ := fun k ↦ if hk : k ∈ s then c k - t * g' ⟨k, hk⟩ else 0
        have hc'_nonneg : ∀ k ∈ s, 0 ≤ c' k := by
          intro k hk
          simp only [c', hk, ↓reduceDIte]
          by_cases hgk : 0 < g' ⟨k, hk⟩
          · have hkP : ⟨k, hk⟩ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩
            have hle : t ≤ c k / g' ⟨k, hk⟩ := hkStar_min ⟨k, hk⟩ hkP
            have hmul : t * g' ⟨k, hk⟩ ≤ c k := (le_div_iff₀ hgk).mp hle
            linarith
          · have hle : t * g' ⟨k, hk⟩ ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (not_lt.mp hgk)
            linarith [hc k hk]
        have hc'_zero : c' kStar.1 = 0 := by
          simp only [c', kStar.2, ↓reduceDIte, t]
          rw [div_mul_cancel₀ _ (ne_of_gt hgStar_pos), sub_self]
        have hsum' : ∑ k ∈ s.erase kStar.1, c' k • b k = x := by
          have h1 : ∑ k ∈ s.erase kStar.1, c' k • b k = ∑ k ∈ s, c' k • b k := by
            rw [← Finset.sum_erase_add _ _ kStar.2, hc'_zero, zero_smul, add_zero]
          rw [h1]
          have h2 : ∑ k ∈ s, c' k • b k = ∑ k : s, (c k.1 - t * g' k) • b k.1 := by
            rw [← Finset.sum_attach s (fun k ↦ c' k • b k)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [c', k.2]
          rw [h2]
          simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hg'_sum,
            smul_zero, sub_zero]
          rw [Finset.univ_eq_attach, Finset.sum_attach s (fun k ↦ c k • b k)]
          exact hsum
        have hcard' : (s.erase kStar.1).card ≤ m := by
          have hlt : (s.erase kStar.1).card < s.card := Finset.card_erase_lt_of_mem kStar.2
          omega
        exact ih (s.erase kStar.1) c' hcard'
          (fun j hj ↦ hc'_nonneg j (Finset.mem_of_mem_erase hj)) hsum'

/-- Every linearly independent family in a finite-dimensional coordinate space satisfies a uniform
$\ell^1$ coefficient bound in terms of the norm of the linear combination. -/
private lemma exists_l1_bound_of_linearIndependent {n d : ℕ} (b : Fin n → (Fin d → ℝ))
    (B : Finset (Fin n)) (hB : LinearIndependent ℝ (fun k : B ↦ b k.1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : Fin n → ℝ, (∀ k ∈ B, 0 ≤ c k) →
      ∑ k ∈ B, c k ≤ C * ‖∑ k ∈ B, c k • b k‖ := by
  classical
  by_cases hBne : B.Nonempty
  · let L : (B → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun u ↦ ∑ k : B, u k • b k.1
        map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by simp [mul_smul, Finset.smul_sum] }
    have hL_cont : Continuous L := L.continuous_of_finiteDimensional
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      exact funext (Fintype.linearIndependent_iff.mp hB u hu)
    have : Nonempty B := hBne.to_subtype
    have hS_ne : (Metric.sphere (0 : B → ℝ) 1).Nonempty := by
      rcases hBne with ⟨k₀, hk₀⟩
      refine ⟨Pi.single ⟨k₀, hk₀⟩ (1 : ℝ), ?_⟩
      simp [Pi.norm_single]
    have hS_cpt : IsCompact (Metric.sphere (0 : B → ℝ) 1) := isCompact_sphere 0 1
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      hS_cpt.exists_isMinOn hS_ne (continuous_norm.comp hL_cont).continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [h0] at hu₀S
      simp at hu₀S
    have hm_pos : 0 < ‖L u₀‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ hu₀_ne ?_
      exact hL_inj (h0.trans (map_zero L).symm)
    refine ⟨(B.card : ℝ) * ‖L u₀‖⁻¹, by positivity, fun c hc ↦ ?_⟩
    let u : B → ℝ := fun k ↦ c k.1
    have hsum_eq : ∑ k ∈ B, c k • b k = L u := by
      dsimp [L, u]
      exact (Finset.sum_attach B (fun k ↦ c k • b k)).symm
    have hnorm_le : ‖L u₀‖ * ‖u‖ ≤ ‖L u‖ := by
      by_cases hu : u = 0
      · simp [hu]
      · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : B → ℝ) 1 := by
          simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
        have hmin : ‖L u₀‖ ≤ ‖L (‖u‖⁻¹ • u)‖ := hu₀_min hmem
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)] at hmin
        have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt hpos)
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
    have hnorm_u : ‖u‖ ≤ ‖L u₀‖⁻¹ * ‖L u‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]
      exact hnorm_le
    have hsum_c : ∑ k ∈ B, c k ≤ (B.card : ℝ) * ‖u‖ := by
      calc ∑ k ∈ B, c k
          = ∑ k : B, c k.1 := (Finset.sum_attach B c).symm
        _ ≤ ∑ _k : B, ‖u‖ := Finset.sum_le_sum fun k _ ↦ by
            have hle : |u k| ≤ ‖u‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm u k
            exact (le_abs_self (u k)).trans hle
        _ = (B.card : ℝ) * ‖u‖ := by simp
    rw [hsum_eq]
    calc ∑ k ∈ B, c k
        ≤ (B.card : ℝ) * ‖u‖ := hsum_c
      _ ≤ (B.card : ℝ) * (‖L u₀‖⁻¹ * ‖L u‖) :=
          mul_le_mul_of_nonneg_left hnorm_u (Nat.cast_nonneg _)
      _ = (B.card : ℝ) * ‖L u₀‖⁻¹ * ‖L u‖ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    exact ⟨0, le_rfl, fun _ _ ↦ by simp [hBne]⟩

/-- Lower hemicontinuity of the barycentric fiber correspondence on a finite polytope in
$\mathbb{R}^d$, proved via Carathéodory's theorem for cones. -/
private lemma lowerHemicontinuous_barycentricFiber {r d : ℕ} (a : Fin (r + 1) → (Fin d → ℝ)) :
    let Q : Set (Fin d → ℝ) := convexHull ℝ (range a)
    LowerHemicontinuous (fun q : Q ↦ {u ∈ kkmSimplex (Fin (r + 1)) | ∑ k, u k • a k = q.1}) := by
  classical
  intro Q
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hUo
  rw [isOpen_iff_mem_nhds]
  rintro q₀ ⟨u₀, ⟨hu₀_simp, hu₀_sum⟩, hu₀U⟩
  rcases Metric.isOpen_iff.mp hUo u₀ hu₀U with ⟨ε, hε, hball⟩
  let b : Fin (r + 1) → (Fin d → ℝ) := fun k ↦ a k - q₀.1
  have hC_ex : ∀ B : Finset (Fin (r + 1)),
      ∃ C : ℝ, 0 ≤ C ∧
        (LinearIndependent ℝ (fun k : B ↦ b k.1) →
          ∀ c : Fin (r + 1) → ℝ, (∀ k ∈ B, 0 ≤ c k) →
            ∑ k ∈ B, c k ≤ C * ‖∑ k ∈ B, c k • b k‖) := by
    intro B
    by_cases hB : LinearIndependent ℝ (fun k : B ↦ b k.1)
    · rcases exists_l1_bound_of_linearIndependent b B hB with ⟨C, hC0, hC⟩
      exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hB⟩
  choose C_fun hC_nonneg hC_bound using hC_ex
  let C : ℝ := ∑ B : Finset (Fin (r + 1)), C_fun B
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun B _ ↦ hC_nonneg B
  let δ : ℝ := min (1 / (2 * (C + 1))) (ε / (4 * (C + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hnhds : {q : Q | ‖q.1 - q₀.1‖ < δ} ∈ 𝓝 q₀ := by
    have hopen : IsOpen {q : Q | ‖q.1 - q₀.1‖ < δ} :=
      isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
    exact hopen.mem_nhds (by simpa using hδ)
  refine Filter.mem_of_superset hnhds fun q hq_dist ↦ ?_
  have hq_mem : q.1 ∈ convexHull ℝ (range a) := q.2
  rw [convexHull_range_eq_exists_affineCombination] at hq_mem
  rcases hq_mem with ⟨s, μ, hμ0, hμ1, hμ_eq⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ1] at hμ_eq
  have hdiff : ∑ k ∈ s, μ k • b k = q.1 - q₀.1 := by
    calc ∑ k ∈ s, μ k • (a k - q₀.1)
        = (∑ k ∈ s, μ k • a k) - ∑ k ∈ s, μ k • q₀.1 := by
          simp [smul_sub, Finset.sum_sub_distrib]
      _ = q.1 - (∑ k ∈ s, μ k) • q₀.1 := by rw [hμ_eq, Finset.sum_smul]
      _ = q.1 - q₀.1 := by rw [hμ1, one_smul]
  rcases caratheodory_cone b ⟨s, μ, hμ0, hdiff⟩ with ⟨B, c, hBli, hc0, hBsum⟩
  let t : ℝ := ∑ k ∈ B, c k
  have ht_nonneg : 0 ≤ t := Finset.sum_nonneg hc0
  have hCB_le : C_fun B ≤ C :=
    Finset.single_le_sum (fun B' _ ↦ hC_nonneg B') (Finset.mem_univ B)
  have ht_le_C : t ≤ C * ‖q.1 - q₀.1‖ := by
    calc t ≤ C_fun B * ‖∑ k ∈ B, c k • b k‖ := hC_bound B hBli c hc0
      _ = C_fun B * ‖q.1 - q₀.1‖ := by rw [hBsum]
      _ ≤ C * ‖q.1 - q₀.1‖ := mul_le_mul_of_nonneg_right hCB_le (norm_nonneg _)
  have ht_half : t ≤ 1 / 2 := by
    have hδ1 : δ ≤ 1 / (2 * (C + 1)) := min_le_left _ _
    have h1 : C * ‖q.1 - q₀.1‖ ≤ (C + 1) * (1 / (2 * (C + 1))) := by
      calc C * ‖q.1 - q₀.1‖ ≤ C * δ := mul_le_mul_of_nonneg_left (le_of_lt hq_dist) hC0
        _ ≤ (C + 1) * (1 / (2 * (C + 1))) := by
          exact mul_le_mul (by linarith) hδ1 (le_of_lt hδ) (by linarith)
    have h2 : (C + 1) * (1 / (2 * (C + 1))) = 1 / 2 := by field_simp
    linarith
  have ht_eps : 2 * t < ε := by
    have hδ2 : δ ≤ ε / (4 * (C + 1)) := min_le_right _ _
    have h1 : C * ‖q.1 - q₀.1‖ ≤ (C + 1) * (ε / (4 * (C + 1))) := by
      calc C * ‖q.1 - q₀.1‖ ≤ C * δ := mul_le_mul_of_nonneg_left (le_of_lt hq_dist) hC0
        _ ≤ (C + 1) * (ε / (4 * (C + 1))) := by
          exact mul_le_mul (by linarith) hδ2 (le_of_lt hδ) (by linarith)
    have h2 : (C + 1) * (ε / (4 * (C + 1))) = ε / 4 := by field_simp
    linarith
  let u : Fin (r + 1) → ℝ := fun k ↦ (1 - t) * u₀ k + if k ∈ B then c k else 0
  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k
    have h1 : 0 ≤ (1 - t) * u₀ k := mul_nonneg (by linarith) (hu₀_simp.1 k)
    have h2 : 0 ≤ if k ∈ B then c k else 0 := by
      split_ifs with hk
      · exact hc0 k hk
      · exact le_rfl
    linarith
  have hu_sum1 : ∑ k, u k = 1 := by
    simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hu₀_simp.2, mul_one,
      Finset.sum_ite_mem, Finset.univ_inter]
    change 1 - t + t = 1
    ring
  have hu_bary : ∑ k, u k • a k = q.1 := by
    have h1 : ∑ k, u k • a k =
        (1 - t) • (∑ k, u₀ k • a k) + ∑ k ∈ B, c k • a k := by
      simp only [u, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      congr 1
      simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ k ∈ B, c k • a k = (q.1 - q₀.1) + t • q₀.1 := by
      have ha_eq : ∀ k ∈ B, c k • a k = c k • b k + c k • q₀.1 := by
        intro k _
        simp [b, smul_sub]
      rw [Finset.sum_congr rfl ha_eq, Finset.sum_add_distrib, hBsum, ← Finset.sum_smul]
    rw [h1, hu₀_sum, h2]
    rw [sub_smul, one_smul]
    abel
  have hu_ball : u ∈ Metric.ball u₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro k
    have hdiff_k : (u - u₀) k = (if k ∈ B then c k else 0) - t * u₀ k := by
      simp [u]
      ring
    rw [hdiff_k, Real.norm_eq_abs]
    have hck_le : (if k ∈ B then c k else 0) ≤ t := by
      split_ifs with hk
      · exact Finset.single_le_sum hc0 hk
      · exact ht_nonneg
    have hck_nonneg : 0 ≤ if k ∈ B then c k else 0 := by
      split_ifs with hk
      · exact hc0 k hk
      · exact le_rfl
    have hu0_le : u₀ k ≤ 1 := by
      rw [← hu₀_simp.2]
      exact Finset.single_le_sum (fun j _ ↦ hu₀_simp.1 j) (Finset.mem_univ k)
    have htu0_nonneg : 0 ≤ t * u₀ k := mul_nonneg ht_nonneg (hu₀_simp.1 k)
    have htu0_le : t * u₀ k ≤ t := by nlinarith
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨u, ⟨⟨hu_nonneg, hu_sum1⟩, hu_bary⟩, hball hu_ball⟩

/-- Continuous barycentric coordinate selection on the convex hull of a finite tuple of points in
a Hausdorff topological vector space over $\mathbb{R}$. -/
private lemma exists_continuous_barycentric_coords {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V]
    {r : ℕ} (v : Fin (r + 1) → V) :
    ∃ w : (convexHull ℝ (range v)) → (Fin (r + 1) → ℝ),
      Continuous w ∧
      ∀ z : convexHull ℝ (range v),
        w z ∈ kkmSimplex (Fin (r + 1)) ∧ ∑ k, w z k • v k = z.1 := by
  classical
  let M : Submodule ℝ V := Submodule.span ℝ (range fun k ↦ v k - v 0)
  have : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (finite_range _)
  let d := Module.finrank ℝ M
  let bM : Module.Basis (Fin d) ℝ M := Module.finBasis ℝ M
  let e : M ≃ₗ[ℝ] (Fin d → ℝ) := bM.equivFun
  let a : Fin (r + 1) → (Fin d → ℝ) :=
    fun k ↦ e ⟨v k - v 0, Submodule.subset_span ⟨k, rfl⟩⟩
  let Q : Set (Fin d → ℝ) := convexHull ℝ (range a)
  let P : Set V := convexHull ℝ (range v)
  let ι : (Fin d → ℝ) → V := fun x ↦ v 0 + (e.symm x : V)
  have hι_cont : Continuous ι := by
    have he_eq : ∀ x : Fin d → ℝ, (e.symm x : V) = ∑ j : Fin d, x j • (bM j : V) := by
      intro x
      have h1 : e.symm x = ∑ j : Fin d, x j • bM j := by
        simp [e]
      rw [h1, Submodule.coe_sum]
      simp
    have hsymm_cont : Continuous (fun x : Fin d → ℝ ↦ (e.symm x : V)) := by
      simp_rw [he_eq]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply j).smul continuous_const
    exact continuous_const.add hsymm_cont
  have hι_inj : Function.Injective ι := by
    intro x₁ x₂ h
    have h1 : (e.symm x₁ : V) = (e.symm x₂ : V) := add_left_cancel h
    exact e.symm.injective (Subtype.ext h1)
  have hι_bary : ∀ u ∈ kkmSimplex (Fin (r + 1)),
      ι (∑ k, u k • a k) = ∑ k, u k • v k := by
    intro u hu
    have h1 : e.symm (∑ k, u k • a k) =
        ∑ k, u k • (⟨v k - v 0, Submodule.subset_span ⟨k, rfl⟩⟩ : M) := by
      simp [a, map_sum, map_smul]
    simp only [ι, h1, Submodule.coe_sum, Submodule.coe_smul, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hu.2, one_smul]
    abel
  have hQ_eq : Q = (fun u : Fin (r + 1) → ℝ ↦ ∑ k, u k • a k) '' kkmSimplex (Fin (r + 1)) := by
    ext x
    dsimp only [Q]
    rw [mem_image, convexHull_range_eq_exists_affineCombination]
    constructor
    · rintro ⟨s, μ, hμ0, hμ1, rfl⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ1]
      let u : Fin (r + 1) → ℝ := fun k ↦ if k ∈ s then μ k else 0
      have hu0 : ∀ k, 0 ≤ u k := fun k ↦ by
        dsimp [u]
        split_ifs with hk
        · exact hμ0 k hk
        · exact le_rfl
      refine ⟨u, ⟨hu0, ?_⟩, ?_⟩
      · simpa [u, Finset.sum_ite_mem, Finset.univ_inter] using hμ1
      · simp [u, Finset.sum_ite_mem]
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨Finset.univ, u, fun k _ ↦ hu0 k, hu1, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1]
  have hP_eq : P = (fun u : Fin (r + 1) → ℝ ↦ ∑ k, u k • v k) '' kkmSimplex (Fin (r + 1)) := by
    ext z
    dsimp only [P]
    rw [mem_image, convexHull_range_eq_exists_affineCombination]
    constructor
    · rintro ⟨s, μ, hμ0, hμ1, rfl⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ1]
      let u : Fin (r + 1) → ℝ := fun k ↦ if k ∈ s then μ k else 0
      have hu0 : ∀ k, 0 ≤ u k := fun k ↦ by
        dsimp [u]
        split_ifs with hk
        · exact hμ0 k hk
        · exact le_rfl
      refine ⟨u, ⟨hu0, ?_⟩, ?_⟩
      · simpa [u, Finset.sum_ite_mem, Finset.univ_inter] using hμ1
      · simp [u, Finset.sum_ite_mem]
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨Finset.univ, u, fun k _ ↦ hu0 k, hu1, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu1]
  have hQ_cpt : IsCompact Q := by
    rw [hQ_eq]
    refine (isCompact_kkmSimplex (Fin (r + 1))).image ?_
    exact continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).smul continuous_const
  have hι_img : ι '' Q = P := by
    rw [hQ_eq, hP_eq, ← image_comp]
    refine Set.image_congr fun u hu ↦ hι_bary u hu
  have hι_mem : ∀ q : Q, ι q.1 ∈ P := fun q ↦ by
    rw [← hι_img]
    exact ⟨q.1, q.2, rfl⟩
  let φ : Q → P := fun q ↦ ⟨ι q.1, hι_mem q⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ h
      exact Subtype.ext (hι_inj (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← hι_img] at hz
      rcases hz with ⟨q, hqQ, rfl⟩
      exact ⟨⟨q, hqQ⟩, rfl⟩
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ_cpt
  let hQP : Q ≃ₜ P :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij)
      (hι_cont.comp continuous_subtype_val |>.subtype_mk _)
  let Ψ : Q → Set (Fin (r + 1) → ℝ) :=
    fun q ↦ {u ∈ kkmSimplex (Fin (r + 1)) | ∑ k, u k • a k = q.1}
  have hΨ_lhc : LowerHemicontinuous Ψ := lowerHemicontinuous_barycentricFiber a
  have hΨ_ne : ∀ q : Q, (Ψ q).Nonempty := by
    intro q
    have hq : q.1 ∈ (fun u : Fin (r + 1) → ℝ ↦ ∑ k, u k • a k) '' kkmSimplex (Fin (r + 1)) :=
      hQ_eq ▸ q.2
    rcases hq with ⟨u, hu, hu_eq⟩
    exact ⟨u, hu, hu_eq⟩
  have hΨ_conv : ∀ q : Q, Convex ℝ (Ψ q) := by
    intro q u₁ hu₁ u₂ hu₂ s t hs ht hst
    refine ⟨convex_kkmSimplex (Fin (r + 1)) hu₁.1 hu₂.1 hs ht hst, ?_⟩
    calc ∑ k, (s • u₁ + t • u₂) k • a k
        = s • (∑ k, u₁ k • a k) + t • (∑ k, u₂ k • a k) := by
          simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
      _ = s • q.1 + t • q.1 := by rw [hu₁.2, hu₂.2]
      _ = q.1 := by rw [← add_smul, hst, one_smul]
  have hΨ_closed : ∀ q : Q, IsClosed (Ψ q) := by
    intro q
    have hsimp_cl : IsClosed (kkmSimplex (Fin (r + 1))) :=
      (isCompact_kkmSimplex (Fin (r + 1))).isClosed
    have hcont_bary : Continuous (fun u : Fin (r + 1) → ℝ ↦ ∑ k, u k • a k) :=
      continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).smul continuous_const
    exact hsimp_cl.inter (isClosed_eq hcont_bary continuous_const)
  obtain ⟨w₀, hw₀_cont, hw₀_mem⟩ :=
    hΨ_lhc.exists_continuous_selection hΨ_ne hΨ_conv hΨ_closed
  refine ⟨fun z ↦ w₀ (hQP.symm z), hw₀_cont.comp hQP.symm.continuous, fun z ↦ ?_⟩
  have hmem := hw₀_mem (hQP.symm z)
  refine ⟨hmem.1, ?_⟩
  have h1 : ι (∑ k, w₀ (hQP.symm z) k • a k) = ∑ k, w₀ (hQP.symm z) k • v k :=
    hι_bary _ hmem.1
  rw [← h1, hmem.2]
  have h2 : (hQP (hQP.symm z)).1 = z.1 := congrArg Subtype.val (hQP.apply_symm_apply z)
  exact h2

/-- A weakly naturally quasiconvex correspondence admits a continuous selection on the convex hull
of any finite tuple of points in its domain. -/
private lemma exists_continuousOn_selection_convexHull_finset_of_wnq {V E' : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V]
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] [IsTopologicalAddGroup E']
    [ContinuousSMul ℝ E']
    {W : Set V} {Y : Set E'} {T : V → Set E'}
    (hY_conv : Convex ℝ Y)
    (hT : IsWeaklyNaturallyQuasiconvexOn W Y T)
    {r : ℕ} (v : Fin (r + 1) → V) (hv : ∀ k, v k ∈ W) :
    ∃ f : V → E', ContinuousOn f (convexHull ℝ (range v)) ∧
      ∀ z ∈ convexHull ℝ (range v), f z ∈ T z ∧ f z ∈ Y := by
  classical
  rcases isWeaklyNaturallyQuasiconvexOn_iff.mp hT v hv with ⟨y, g, hy, hg, hcomb⟩
  obtain ⟨w, hw_cont, hw_prop⟩ := exists_continuous_barycentric_coords v
  let P : Set V := convexHull ℝ (range v)
  let f : V → E' := fun z ↦ if hz : z ∈ P then ∑ k, g k (w ⟨z, hz⟩ k) • y k else 0
  refine ⟨f, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hval : P.domRestrict f = fun z : P ↦ ∑ k, g k (w z k) • y k := by
      ext z
      simp [Set.domRestrict, f, z.2]
    rw [hval]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      ((hg.continuous_comp k).comp ((continuous_apply k).comp hw_cont)).smul continuous_const
  · intro z hz
    have hzP : z ∈ P := hz
    simp only [f, hzP, ↓reduceDIte]
    rcases hw_prop ⟨z, hz⟩ with ⟨hw_simp, hw_eq⟩
    dsimp only at hw_eq
    refine ⟨?_, ?_⟩
    · have hmem := hcomb (w ⟨z, hz⟩) hw_simp
      rwa [hw_eq] at hmem
    · have hgw : (fun k ↦ g k (w ⟨z, hz⟩ k)) ∈ kkmSimplex (Fin (r + 1)) :=
        hg.mapsTo_stdSimplex hw_simp
      exact hY_conv.sum_mem (fun k _ ↦ hgw.1 k) hgw.2 fun k _ ↦ (hy k).2

/-! ## Homothetic Simplex Cover Helper for Theorem 11 -/

/-- Given a compact subset $C$ of an open subset $W$ of a closed set $Z$ whose closure is the
closed simplex $s$, there exist an open subset $W'$ of $Z$ and a finite tuple of points in $W$
such that $C \subseteq W' \subseteq \mathrm{conv}(\mathrm{range}\,v)$ and $W' \subseteq W$. -/
private lemma exists_open_cover_subset_polytope_of_simplex {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V]
    {Z W C : Set V}
    (hZ_closed : IsClosed Z)
    (hW_sub : W ⊆ Z)
    (hW_open : IsOpen ((Subtype.val : Z → V) ⁻¹' W))
    (hC_cpt : IsCompact C) (hC_ne : C.Nonempty) (hC_sub : C ⊆ W)
    {m : ℕ} (s : Affine.Simplex ℝ V m) (hclW : closure W = s.closedInterior) :
    ∃ (W' : Set V) (r : ℕ) (v : Fin (r + 1) → V),
      W' ⊆ W ∧
      C ⊆ W' ∧
      IsOpen ((Subtype.val : Z → V) ⁻¹' W') ∧
      (∀ k, v k ∈ W) ∧
      W' ⊆ convexHull ℝ (range v) := by
  classical
  have hs_eq : s.closedInterior = convexHull ℝ (range s.points) :=
    s.convexHull_eq_closedInterior.symm
  have hs_conv : Convex ℝ s.closedInterior := by
    rw [hs_eq]
    exact convex_convexHull ℝ _
  have hs_sub_Z : s.closedInterior ⊆ Z := by
    rw [← hclW]
    exact closure_minimal hW_sub hZ_closed
  have hW_sub_s : W ⊆ s.closedInterior := by
    rw [← hclW]
    exact subset_closure
  rw [isOpen_induced_iff] at hW_open
  rcases hW_open with ⟨O, hOo, hO_eq⟩
  have hWO : W = Z ∩ O := by
    ext x
    constructor
    · intro hxW
      have hxZ : x ∈ Z := hW_sub hxW
      have h1 : (⟨x, hxZ⟩ : Z) ∈ (Subtype.val : Z → V) ⁻¹' W := hxW
      rw [← hO_eq] at h1
      exact ⟨hxZ, h1⟩
    · rintro ⟨hxZ, hxO⟩
      have h1 : (⟨x, hxZ⟩ : Z) ∈ (Subtype.val : Z → V) ⁻¹' O := hxO
      rw [hO_eq] at h1
      exact h1
  have hWsO : W = s.closedInterior ∩ O := by
    ext x
    constructor
    · intro hxW
      exact ⟨hW_sub_s hxW, (hWO ▸ hxW).2⟩
    · rintro ⟨hxs, hxO⟩
      rw [hWO]
      exact ⟨hs_sub_Z hxs, hxO⟩
  have hs_eq_img :
      s.closedInterior =
        (fun w : Fin (m + 1) → ℝ ↦ ∑ k, w k • s.points k) '' kkmSimplex (Fin (m + 1)) := by
    rw [hs_eq]
    ext z
    rw [mem_image, convexHull_range_eq_exists_affineCombination]
    constructor
    · rintro ⟨t, μ, hμ0, hμ1, rfl⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ1]
      let w : Fin (m + 1) → ℝ := fun k ↦ if k ∈ t then μ k else 0
      have hw0 : ∀ k, 0 ≤ w k := fun k ↦ by
        dsimp [w]
        split_ifs with hk
        · exact hμ0 k hk
        · exact le_rfl
      refine ⟨w, ⟨hw0, ?_⟩, ?_⟩
      · simpa [w, Finset.sum_ite_mem, Finset.univ_inter] using hμ1
      · simp [w, Finset.sum_ite_mem]
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      refine ⟨Finset.univ, w, fun k _ ↦ hw0 k, hw1, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  have hs_cpt : IsCompact s.closedInterior := by
    rw [hs_eq_img]
    exact (isCompact_kkmSimplex (Fin (m + 1))).image
      (continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).smul continuous_const)
  let φ : kkmSimplex (Fin (m + 1)) → s.closedInterior :=
    fun w ↦ ⟨∑ k, w.1 k • s.points k, by rw [hs_eq_img]; exact ⟨w.1, w.2, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro w₁ w₂ h
      have heq : ∑ k, w₁.1 k • s.points k = ∑ k, w₂.1 k • s.points k := congrArg Subtype.val h
      have haff : Finset.univ.affineCombination ℝ s.points w₁.1 =
          Finset.univ.affineCombination ℝ s.points w₂.1 := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ w₁.2.2,
          Finset.affineCombination_eq_linear_combination _ _ _ w₂.2.2, heq]
      have hw_eq :=
        (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).mp
          s.independent w₁.1 w₂.1 w₁.2.2 w₂.2.2 haff
      exact Subtype.ext hw_eq
    · rintro ⟨z, hz⟩
      rw [hs_eq_img] at hz
      rcases hz with ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have : CompactSpace (kkmSimplex (Fin (m + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (m + 1)))
  let e_s : kkmSimplex (Fin (m + 1)) ≃ₜ s.closedInterior :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij)
      ((continuous_finsetSum Finset.univ fun k _ ↦
        ((continuous_apply k).comp continuous_subtype_val).smul continuous_const).subtype_mk _)
  have hlocal : ∀ p : C,
      ∃ (ε : ℝ) (U_p : Set V),
        0 < ε ∧ ε < 1 ∧
        (∀ q ∈ s.closedInterior, (1 - ε) • p.1 + ε • q ∈ W) ∧
        IsOpen ((Subtype.val : Z → V) ⁻¹' U_p) ∧
        p.1 ∈ U_p ∧
        U_p ⊆ convexHull ℝ (range fun k : Fin (m + 1) ↦ (1 - ε) • p.1 + ε • s.points k) ∧
        U_p ⊆ W := by
    intro p
    have hpW : p.1 ∈ W := hC_sub p.2
    have hps : p.1 ∈ s.closedInterior := hW_sub_s hpW
    have hpO : p.1 ∈ O := (hWO ▸ hpW).2
    let h : ℝ × V → V := fun x ↦ (1 - x.1) • p.1 + x.1 • x.2
    have hh_cont : Continuous h :=
      ((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul continuous_snd)
    have htube_sub : ({(0 : ℝ)} ×ˢ s.closedInterior) ⊆ h ⁻¹' O := by
      rintro ⟨ε, q⟩ ⟨hε0, _⟩
      simp only [mem_singleton_iff] at hε0
      simp [h, hε0, hpO]
    obtain ⟨U₁, U₂, hU₁o, _, h0U₁, hsU₂, hprod⟩ :=
      generalized_tube_lemma isCompact_singleton hs_cpt (hOo.preimage hh_cont) htube_sub
    rcases Metric.isOpen_iff.mp hU₁o 0 (h0U₁ rfl) with ⟨δ, hδ, hδ_ball⟩
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hεU₁ : ε ∈ U₁ := by
      apply hδ_ball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hhom_W : ∀ q ∈ s.closedInterior, (1 - ε) • p.1 + ε • q ∈ W := by
      intro q hq
      rw [hWsO]
      refine ⟨hs_conv hps hq (by linarith) (le_of_lt hε0) (by ring), ?_⟩
      exact hprod (mk_mem_prod hεU₁ (hsU₂ hq))
    let α : Fin (m + 1) → ℝ := (e_s.symm ⟨p.1, hps⟩).1
    have hα_simp : α ∈ kkmSimplex (Fin (m + 1)) := (e_s.symm ⟨p.1, hps⟩).2
    have hα_sum : ∑ k, α k • s.points k = p.1 :=
      congrArg Subtype.val (e_s.apply_symm_apply ⟨p.1, hps⟩)
    let Usub : Set s.closedInterior :=
      {q | ∀ k : Fin (m + 1), 0 < α k → (1 - ε) * α k < (e_s.symm q).1 k}
    have hUsub_open : IsOpen Usub := by
      have heq : Usub = ⋂ k : Fin (m + 1),
          if 0 < α k then {q : s.closedInterior | (1 - ε) * α k < (e_s.symm q).1 k} else univ := by
        ext q
        simp only [Usub, mem_ofPred_eq, mem_iInter]
        refine forall_congr' fun k ↦ ?_
        split_ifs with hpos
        · simp [hpos]
        · simp [hpos]
      rw [heq]
      refine isOpen_iInter_of_finite fun k ↦ ?_
      split_ifs
      · exact isOpen_lt continuous_const
          ((continuous_apply k).comp (continuous_subtype_val.comp e_s.symm.continuous))
      · exact isOpen_univ
    rw [isOpen_induced_iff] at hUsub_open
    rcases hUsub_open with ⟨U', hU'o, hU'_eq⟩
    let U_p : Set V := Subtype.val '' Usub
    have hUp_eq : U_p = s.closedInterior ∩ U' := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        have h1 : q ∈ (Subtype.val : s.closedInterior → V) ⁻¹' U' := by rwa [hU'_eq]
        exact ⟨q.2, h1⟩
      · rintro ⟨hxs, hxU'⟩
        have h1 : (⟨x, hxs⟩ : s.closedInterior) ∈ Usub := by rw [← hU'_eq]; exact hxU'
        exact ⟨⟨x, hxs⟩, h1, rfl⟩
    have hp_mem : p.1 ∈ U_p := by
      refine ⟨⟨p.1, hps⟩, fun k hpos ↦ ?_, rfl⟩
      change (1 - ε) * α k < α k
      nlinarith
    have hUp_sub_poly :
        U_p ⊆ convexHull ℝ (range fun k : Fin (m + 1) ↦ (1 - ε) • p.1 + ε • s.points k) ∧
        U_p ⊆ W := by
      have hboth : ∀ x ∈ U_p,
          x ∈ convexHull ℝ (range fun k : Fin (m + 1) ↦ (1 - ε) • p.1 + ε • s.points k) ∧
          x ∈ W := by
        rintro x ⟨q, hq, rfl⟩
        let β : Fin (m + 1) → ℝ := (e_s.symm q).1
        have hβ_simp : β ∈ kkmSimplex (Fin (m + 1)) := (e_s.symm q).2
        have hβ_sum : ∑ k, β k • s.points k = q.1 :=
          congrArg Subtype.val (e_s.apply_symm_apply q)
        let γ : Fin (m + 1) → ℝ := fun k ↦ (β k - (1 - ε) * α k) / ε
        have hγ0 : ∀ k, 0 ≤ γ k := by
          intro k
          dsimp [γ]
          by_cases hpos : 0 < α k
          · exact div_nonneg (by linarith [hq k hpos]) (le_of_lt hε0)
          · have hα0 : α k = 0 := le_antisymm (not_lt.mp hpos) (hα_simp.1 k)
            rw [hα0, mul_zero, sub_zero]
            exact div_nonneg (hβ_simp.1 k) (le_of_lt hε0)
        have hγ1 : ∑ k, γ k = 1 := by
          dsimp [γ]
          rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hβ_simp.2, hα_simp.2]
          field_simp
          ring
        have hr_mem : ∑ k, γ k • s.points k ∈ s.closedInterior := by
          rw [hs_eq_img]
          exact ⟨γ, ⟨hγ0, hγ1⟩, rfl⟩
        have hq_eq : (1 - ε) • p.1 + ε • (∑ k, γ k • s.points k) = q.1 := by
          rw [← hα_sum, ← hβ_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul, smul_smul, ← add_smul]
          congr 1
          dsimp [γ]
          field_simp
          ring
        have hq_eq2 : q.1 = ∑ k, γ k • ((1 - ε) • p.1 + ε • s.points k) := by
          rw [← hq_eq]
          simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hγ1, one_smul]
          congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul, smul_smul, mul_comm]
        refine ⟨?_, by rw [← hq_eq]; exact hhom_W _ hr_mem⟩
        rw [hq_eq2]
        exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hγ0 k) hγ1 fun k _ ↦
          subset_convexHull ℝ _ ⟨k, rfl⟩
      exact ⟨fun x hx ↦ (hboth x hx).1, fun x hx ↦ (hboth x hx).2⟩
    have hUp_open : IsOpen ((Subtype.val : Z → V) ⁻¹' U_p) := by
      have hUp_ZO : U_p = Z ∩ (O ∩ U') := by
        ext x
        constructor
        · intro hx
          have hxW : x ∈ W := hUp_sub_poly.2 hx
          have hxU' : x ∈ U' := (hUp_eq ▸ hx).2
          exact ⟨hW_sub hxW, (hWO ▸ hxW).2, hxU'⟩
        · rintro ⟨hxZ, hxO, hxU'⟩
          have hxW : x ∈ W := by rw [hWO]; exact ⟨hxZ, hxO⟩
          rw [hUp_eq]
          exact ⟨hW_sub_s hxW, hxU'⟩
      have hpre : ((Subtype.val : Z → V) ⁻¹' U_p) = (Subtype.val : Z → V) ⁻¹' (O ∩ U') := by
        ext z
        simp [hUp_ZO]
      rw [hpre]
      exact (hOo.inter hU'o).preimage continuous_subtype_val
    exact ⟨ε, U_p, hε0, hε1, hhom_W, hUp_open, hp_mem, hUp_sub_poly.1, hUp_sub_poly.2⟩
  choose ε U_p hε0 hε1 hhom_W hUp_open hp_mem hUp_poly hUp_W using hlocal
  have hC_sub_cov : (Subtype.val : Z → V) ⁻¹' C ⊆ ⋃ p : C, (Subtype.val : Z → V) ⁻¹' U_p p := by
    intro z hzC
    exact mem_iUnion.mpr ⟨⟨z.1, hzC⟩, hp_mem ⟨z.1, hzC⟩⟩
  have hCsub_cpt : IsCompact ((Subtype.val : Z → V) ⁻¹' C) := by
    have himg : (Subtype.val : Z → V) '' ((Subtype.val : Z → V) ⁻¹' C) = C :=
      image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hC_sub.trans hW_sub)
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, himg]
    exact hC_cpt
  obtain ⟨F_C, hF_C_cov⟩ := hCsub_cpt.elim_finite_subcover
    (fun p : C ↦ (Subtype.val : Z → V) ⁻¹' U_p p) hUp_open hC_sub_cov
  have hF_C_ne : F_C.Nonempty := by
    rcases hC_ne with ⟨p₀, hp₀⟩
    have hz : (⟨p₀, hW_sub (hC_sub hp₀)⟩ : Z) ∈ ⋃ p ∈ F_C, (Subtype.val : Z → V) ⁻¹' U_p p :=
      hF_C_cov hp₀
    simp only [mem_iUnion, exists_prop] at hz
    rcases hz with ⟨p, hpF, _⟩
    exact ⟨p, hpF⟩
  let L := F_C.card
  have hL_pos : 0 < L := Finset.card_pos.mpr hF_C_ne
  let eF : Fin L ≃ F_C := (Fintype.equivFinOfCardEq (Fintype.card_coe F_C)).symm
  let r : ℕ := L * (m + 1) - 1
  have hr_eq : r + 1 = L * (m + 1) := by
    have hpos : 0 < L * (m + 1) := Nat.mul_pos hL_pos (Nat.succ_pos m)
    omega
  let eProd : Fin (r + 1) ≃ Fin L × Fin (m + 1) :=
    (finCongr hr_eq).trans finProdFinEquiv.symm
  let v : Fin (r + 1) → V := fun idx ↦
    let pair := eProd idx
    let p : C := (eF pair.1).1
    (1 - ε p) • p.1 + ε p • s.points pair.2
  let W' : Set V := ⋃ p ∈ F_C, U_p p
  refine ⟨W', r, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [W', mem_iUnion, exists_prop] at hx
    rcases hx with ⟨p, _, hxp⟩
    exact hUp_W p hxp
  · intro x hxC
    have hz := hF_C_cov (show (⟨x, hW_sub (hC_sub hxC)⟩ : Z) ∈ (Subtype.val : Z → V) ⁻¹' C from hxC)
    simp only [mem_iUnion, exists_prop, mem_preimage] at hz
    rcases hz with ⟨p, hpF, hxp⟩
    exact mem_iUnion₂.mpr ⟨p, hpF, hxp⟩
  · have hpre : ((Subtype.val : Z → V) ⁻¹' W') =
        ⋃ p ∈ F_C, (Subtype.val : Z → V) ⁻¹' U_p p := by
      ext z
      simp [W']
    rw [hpre]
    exact isOpen_biUnion fun p _ ↦ hUp_open p
  · intro idx
    dsimp [v]
    exact hhom_W _ _ (by rw [hs_eq]; exact subset_convexHull ℝ _ ⟨_, rfl⟩)
  · intro x hx
    simp only [W', mem_iUnion, exists_prop] at hx
    rcases hx with ⟨p, hpF, hxp⟩
    have hpoly := hUp_poly p hxp
    refine convexHull_mono ?_ hpoly
    rintro _ ⟨k, rfl⟩
    let j : Fin L := eF.symm ⟨p, hpF⟩
    refine ⟨eProd.symm (j, k), ?_⟩
    simp [v, j]

/-! ## Theorem 11: Equilibrium Existence under WNQ (`main.tex:742-771`) -/

/-- Theorem 11 (`main.tex:742-771`): Let $\Gamma = (X_i, A_i, B_i, P_i)_{i \in I}$ be a
generalized quasi-game on Hausdorff locally convex spaces $E_i$ where for each $i \in I$:
(1) $X_i$ is nonempty, compact, and convex;
(2) $B_i$ has nonempty convex values contained in $X_i$, and $\mathrm{cl}\,B_i$ is upper
semicontinuous on $Z = X \times X$;
(3) $A_i \cap P_i$ is weakly naturally quasiconvex on $W_i$ into $X_i$;
(4) $W_i = \{z \in Z \mid (A_i \cap P_i)(z) \ne \emptyset\}$ is open in $Z$ and $\mathrm{cl}\,W_i$
is a finite-dimensional simplex;
(5) for each $z \in W_i$, $z_1(i) \notin P_i(z)$.
Then $\Gamma$ has an equilibrium $z^* \in Z$, i.e., for every $i \in I$,
$z^*_2(i) \in \mathrm{cl}\,B_i(z^*)$ and $A_i(z^*) \cap P_i(z^*) = \emptyset$.

The inclusion $A_i \subseteq B_i$ stated in the source paper is not needed by the proof, so
omitting it yields a strictly stronger theorem. -/
theorem exists_equilibrium_of_wnq {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    (Γ : GeneralizedQuasiGame I E)
    (hX_ne : ∀ i, (Γ.X i).Nonempty)
    (hX_cpt : ∀ i, IsCompact (Γ.X i))
    (hX_conv : ∀ i, Convex ℝ (Γ.X i))
    (hB_ne : ∀ i, ∀ z ∈ Γ.stateSpace, (Γ.B i z).Nonempty)
    (hB_conv : ∀ i, ∀ z ∈ Γ.stateSpace, Convex ℝ (Γ.B i z))
    (hB_sub : ∀ i, ∀ z ∈ Γ.stateSpace, Γ.B i z ⊆ Γ.X i)
    (hclB_usc : ∀ i, IsUpperSemicontinuousOn Γ.stateSpace (fun z ↦ closure (Γ.B i z)))
    (hWNQ : ∀ i, IsWeaklyNaturallyQuasiconvexOn (Γ.activeSet i) (Γ.X i)
      (correspondenceInter (Γ.A i) (Γ.P i)))
    (hW_open : ∀ i, IsOpen ((Subtype.val : Γ.stateSpace → _) ⁻¹' Γ.activeSet i))
    (hW_simplex : ∀ i, ∃ (m : ℕ) (s : Affine.Simplex ℝ ((∀ j, E j) × (∀ j, E j)) m),
      closure (Γ.activeSet i) = s.closedInterior)
    (hP_irrefl : ∀ i, ∀ z ∈ Γ.activeSet i, z.1 i ∉ Γ.P i z) :
    ∃ zStar, Γ.IsEquilibrium zStar := by
  classical
  by_contra hno
  push Not at hno
  let Z := Γ.stateSpace
  have hZ_eq : Γ.stateSpace = (univ.pi Γ.X) ×ˢ (univ.pi Γ.X) := by
    rw [Γ.stateSpace_def, Γ.strategyProfiles_def]
  have hZ_cpt : IsCompact Z := by
    change IsCompact Γ.stateSpace
    rw [hZ_eq]
    exact (isCompact_univ_pi hX_cpt).prod (isCompact_univ_pi hX_cpt)
  have hZ_closed : IsClosed Z := hZ_cpt.isClosed
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_cpt
  have hclB_sub : ∀ i, ∀ z ∈ Z, closure (Γ.B i z) ⊆ Γ.X i :=
    fun i z hz ↦ closure_minimal (hB_sub i z hz) (hX_cpt i).isClosed
  let G : Set ((∀ i, E i) × (∀ i, E i)) := {z ∈ Z | ∀ i, z.2 i ∈ closure (Γ.B i z)}
  let Gsub : Set Z := (Subtype.val : Z → _) ⁻¹' G
  have hGsub_closed : IsClosed Gsub :=
    isClosed_feasible_set hX_cpt hclB_usc (fun _ _ _ ↦ isClosed_closure) hclB_sub
  have hGsub_cpt : IsCompact Gsub := hGsub_closed.isCompact
  have hcov_pt : ∀ z ∈ Gsub,
      ∃ (i : I) (O : Set Z),
        IsOpen O ∧ z ∈ O ∧ closure O ⊆ (Subtype.val : Z → _) ⁻¹' Γ.activeSet i := by
    intro z hzG
    have hnot_eq : ¬ Γ.IsEquilibrium z.1 := hno z.1
    rw [Γ.isEquilibrium_iff] at hnot_eq
    push Not at hnot_eq
    rcases hnot_eq z.2 with ⟨i, hi⟩
    have hne : (Γ.A i z.1 ∩ Γ.P i z.1).Nonempty := hi (hzG.2 i)
    have hzW : z ∈ (Subtype.val : Z → _) ⁻¹' Γ.activeSet i :=
      Γ.mem_activeSet_iff.mpr ⟨z.2, hne⟩
    obtain ⟨O, hOo, hzO_sub, hOcl⟩ :=
      (isCompact_singleton (x := z)).exists_isOpen_closure_subset
        (by rw [nhdsSet_singleton]; exact (hW_open i).mem_nhds hzW)
    exact ⟨i, O, hOo, hzO_sub rfl, hOcl⟩
  choose idx O hOo hzO hOcl using fun z : Gsub ↦ hcov_pt z.1 z.2
  have hGcov : Gsub ⊆ ⋃ z : Gsub, O z := fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzO ⟨z, hz⟩⟩
  obtain ⟨S, hScov⟩ := hGsub_cpt.elim_finite_subcover O hOo hGcov
  let Csub : I → Set Z := fun i ↦ ⋃ k ∈ S.filter (fun k ↦ idx k = i), closure (O k)
  let C : I → Set ((∀ j, E j) × (∀ j, E j)) := fun i ↦ (Subtype.val : Z → _) '' Csub i
  have hC_cpt : ∀ i, IsCompact (C i) := by
    intro i
    have hclosed : IsClosed (Csub i) :=
      isClosed_biUnion_finset fun k _ ↦ isClosed_closure
    exact hclosed.isCompact.image continuous_subtype_val
  have hC_sub_W : ∀ i, C i ⊆ Γ.activeSet i := by
    rintro i _ ⟨z, hz, rfl⟩
    simp only [Csub, mem_iUnion, exists_prop, Finset.mem_filter] at hz
    rcases hz with ⟨k, ⟨_, hidx⟩, hzk⟩
    have hmem := hOcl k hzk
    rwa [hidx] at hmem
  have hsel_i : ∀ i : I,
      ∃ (W' : Set ((∀ j, E j) × (∀ j, E j))) (f : ((∀ j, E j) × (∀ j, E j)) → E i),
        W' ⊆ Γ.activeSet i ∧
        C i ⊆ W' ∧
        IsOpen ((Subtype.val : Z → _) ⁻¹' W') ∧
        ContinuousOn f W' ∧
        ∀ z ∈ W', f z ∈ Γ.A i z ∩ Γ.P i z ∧ f z ∈ Γ.X i := by
    intro i
    by_cases hCne : (C i).Nonempty
    · rcases hW_simplex i with ⟨m, s, hclW⟩
      obtain ⟨W', r, v, hW'_W, hC_W', hW'_open, hv_W, hW'_poly⟩ :=
        exists_open_cover_subset_polytope_of_simplex hZ_closed
          (fun _ hz ↦ (Γ.mem_activeSet_iff.mp hz).1)
          (hW_open i) (hC_cpt i) hCne (hC_sub_W i) s hclW
      obtain ⟨f, hf_cont, hf_mem⟩ :=
        exists_continuousOn_selection_convexHull_finset_of_wnq (hX_conv i) (hWNQ i) v hv_W
      exact ⟨W', f, hW'_W, hC_W', hW'_open, hf_cont.mono hW'_poly,
        fun z hz ↦ by simpa only [correspondenceInter_apply] using hf_mem z (hW'_poly hz)⟩
    · rw [not_nonempty_iff_eq_empty] at hCne
      exact ⟨∅, fun _ ↦ 0, empty_subset _, by rw [hCne], by simp, continuousOn_empty _,
        fun _ h ↦ h.elim⟩
  choose W' f hW'_W hC_W' hW'_open hf_cont hf_mem using hsel_i
  let Φ : ∀ i, ((∀ j, E j) × (∀ j, E j)) → Set (E i) :=
    fun i z ↦ if z ∈ W' i then {f i z} else ∅
  have hΦ_dom : ∀ i, {z ∈ Z | (Φ i z).Nonempty} = W' i := by
    intro i
    ext z
    simp only [mem_ofPred_eq, Φ]
    by_cases h : z ∈ W' i
    · simp only [h, ↓reduceIte, singleton_nonempty, and_true, iff_true]
      exact (Γ.mem_activeSet_iff.mp (hW'_W i h)).1
    · simp [h]
  have hfixed := exists_quasi_fixedPt_kim
    (X := Γ.X) (Y := Γ.X) hX_ne hX_cpt hX_conv hX_ne hX_cpt hX_conv
    (Φ := Φ) (Ψ := fun i z ↦ closure (Γ.B i z))
    (fun i ↦ by rw [← hZ_eq]; exact (hΦ_dom i).symm ▸ hW'_open i)
    (fun i ↦ ⟨f i, by rw [← hZ_eq]; exact (hΦ_dom i).symm ▸ hf_cont i, fun z hz hne ↦ by
      rw [← hZ_eq] at hz
      have hzW : z ∈ W' i := by
        rw [← hΦ_dom i]
        exact ⟨hz, hne⟩
      refine ⟨?_, (hf_mem i z hzW).2⟩
      simp [Φ, hzW]⟩)
    (hZ_eq ▸ hclB_usc)
    (fun i z hz ↦ (hB_ne i z (hZ_eq.symm ▸ hz)).closure)
    (fun _ _ _ ↦ isClosed_closure)
    (fun i z hz ↦ (hB_conv i z (hZ_eq.symm ▸ hz)).closure)
    (hZ_eq ▸ hclB_sub)
  rcases hfixed with ⟨zStar, hzStarZ', hzStar_Φ, hzStar_clB⟩
  have hzStarZ : zStar ∈ Z := by change zStar ∈ Γ.stateSpace; rwa [hZ_eq]
  have hzStarG : ⟨zStar, hzStarZ⟩ ∈ Gsub := ⟨hzStarZ, hzStar_clB⟩
  have hzStar_cov := hScov hzStarG
  simp only [mem_iUnion, exists_prop] at hzStar_cov
  rcases hzStar_cov with ⟨k, hkS, hkO⟩
  let i := idx k
  have hzStarC : zStar ∈ C i := by
    refine ⟨⟨zStar, hzStarZ⟩, ?_, rfl⟩
    simp only [Csub, mem_iUnion, exists_prop, Finset.mem_filter]
    exact ⟨k, ⟨hkS, rfl⟩, subset_closure hkO⟩
  have hzStarW' : zStar ∈ W' i := hC_W' i hzStarC
  have hΦ_ne : Φ i zStar ≠ ∅ := by simp [Φ, hzStarW']
  have hzStar_in : zStar.1 i ∈ Φ i zStar := (hzStar_Φ i).resolve_left hΦ_ne
  simp only [Φ, hzStarW', ite_true, mem_singleton_iff] at hzStar_in
  have hzStarP : zStar.1 i ∈ Γ.P i zStar := by
    rw [hzStar_in]
    exact (hf_mem i zStar hzStarW').1.2
  exact hP_irrefl i zStar (hW'_W i hzStarW') hzStarP

end Papers.arxiv_1304_0716
