module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. C. Mota, "Communication-Efficient
   Algorithms For Distributed Optimization", arXiv:1312.0263 (v1), https://arxiv.org/abs/1312.0263.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1312_0263.GraphSetup

/-!
# Cut-Based 0–1 Steiner Tree Integer Linear Program (`arXiv:1312.0263v1`)

Formalization of the cut-based 0–1 integer linear programming (ILP) formulation of the Steiner tree
problem, its equivalence with terminal connectivity and minimum-cost Steiner trees, and the
$\alpha$-approximation ratio interface from Chapter 4 of João F. C. Mota's thesis
*Communication-Efficient Algorithms For Distributed Optimization* (`arXiv:1312.0263v1`, Public
Domain), proved under standard Lean axioms.

## Main declarations

- **Separating cuts and 0–1 Steiner ILP (`Eq:SteinerProb`)**:
  - `IsSteinerCut`,
    `isSteinerCut_iff_exists_mem_notMem`
  - `edgeCrossesCut`, `steinerCutSum`,
    `steinerCutSum_eq_sum_cut_neighbors`
  - `IsSteinerIlpFeasible`, `steinerIlpCost`,
    `IsSteinerIlpOpt`,
    `exists_isSteinerIlpOpt_of_feasible`.
- **Selected subgraphs and cut-feasibility / reachability equivalence**:
  - `steinerSelectedSubgraph`,
    `steinerSupportSubgraph`,
    `steinerSupportSubgraph_coe_reachable_iff`
  - `isSteinerIlpFeasible_iff_terminals_reachable`,
    `isSteinerIlpFeasible_iff_support_reachable`.
- **Equivalence between optimal ILP solutions and optimal Steiner trees**:
  - `steinerTreeIndicator`, `steinerTreeCost`,
    `isSteinerIlpFeasible_steinerTreeIndicator`,
    `exists_isSteinerIlpOpt_of_connected`
  - `exists_isSteinerTree_indicator_le_of_isSteinerIlpFeasible`,
    `exists_isSteinerTree_cost_le_of_isSteinerIlpFeasible`,
    `isSteinerIlpOpt_steinerTreeIndicator_of_isMinOn`
  - `isSteinerTree_supportSubgraph_of_isSteinerIlpOpt`,
    `steinerTreeIndicator_supportSubgraph_of_isSteinerIlpOpt`,
    `steinerTreeCost_supportSubgraph_of_isSteinerIlpOpt`,
    `isMinOn_steinerTreeCost_supportSubgraph_of_isSteinerIlpOpt`,
    `exists_isSteinerTree_opt_eq_ilpOpt_of_connected`.
- **Approximation guarantees and sharpness witnesses**:
  - `HasSteinerApproxRatio`,
    `hasSteinerApproxRatio_one_iff_isSteinerIlpOpt`,
    `HasSteinerApproxRatio.mono`,
    `HasSteinerApproxRatio.exists_isSteinerTree_approx`
  - `steinerIlp_path3_unique_opt_witness`,
    `steinerIlp_top3_zeroCost_cycle_witness`,
    `steinerIlp_empty_terminals_not_isSteinerTree`.

## Source correspondence

- `02-MainMatter/partialClass.tex`: Subsection `SubSec:DerivationNonConnected` ("Steiner tree
  problem", lines 1326–1340), Figure `Fig:SteinerTree`, cut-based 0–1 integer linear program
  `Eq:SteinerProb`, edge-cost objective $h(z)$, $\alpha$-approximation ratio guarantee, and
  Algorithm `Alg:NonConn` preprocessing step.

## Formalization notes

The cut-based 0–1 Steiner tree ILP (Eq. (4.42)) and equivalence results are formalized verbatim;
see `Papers/arxiv-1312.0263/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1312_0263

open Finset SimpleGraph

/-! ### 1. Separating Cuts and Cut-Based 0–1 Steiner ILP -/

section SteinerCuts

variable {V : Type*}

/-- A finite vertex subset `U` is a *Steiner separating cut* for terminal set `R` if `U` contains
at least one terminal in `R` and omits at least one terminal in `R`, i.e.,
`0 < (U ∩ R).card ∧ (U ∩ R).card < R.card`. -/
def IsSteinerCut (R U : Finset V) : Prop := by
  classical
  exact 0 < (U ∩ R).card ∧ (U ∩ R).card < R.card

/-- Definitional expansion of `IsSteinerCut` under decidable vertex
equality. -/
lemma isSteinerCut_def [DecidableEq V] (R U : Finset V) :
    IsSteinerCut R U ↔ 0 < (U ∩ R).card ∧ (U ∩ R).card < R.card := by
  unfold IsSteinerCut
  congr!

@[simp, grind =]
lemma isSteinerCut_iff [DecidableEq V] (R U : Finset V) :
    IsSteinerCut R U ↔ 0 < (U ∩ R).card ∧ (U ∩ R).card < R.card :=
  isSteinerCut_def R U

/-- Decidability of `IsSteinerCut` under decidable vertex equality. -/
instance instDecidableIsSteinerCut [DecidableEq V] (R U : Finset V) :
    Decidable (IsSteinerCut R U) :=
  decidable_of_iff' _ (isSteinerCut_def R U)

/-- A vertex subset `U` is a Steiner separating cut for `R` if and only if `R` contains both a
vertex in `U` and a vertex outside `U`. -/
theorem isSteinerCut_iff_exists_mem_notMem (R U : Finset V) :
    IsSteinerCut R U ↔ (∃ u ∈ R, u ∈ U) ∧ (∃ v ∈ R, v ∉ U) := by
  classical
  rw [isSteinerCut_def, Finset.card_pos]
  constructor
  · rintro ⟨⟨u, hu⟩, hlt⟩
    rw [Finset.mem_inter] at hu
    refine ⟨⟨u, hu.2, hu.1⟩, ?_⟩
    by_contra! hall
    have heq : U ∩ R = R := by
      ext x; simp only [Finset.mem_inter, and_iff_right_iff_imp]; exact hall x
    exact lt_irrefl _ (heq ▸ hlt)
  · rintro ⟨⟨u, huR, huU⟩, ⟨v, hvR, hvU⟩⟩
    refine ⟨⟨u, Finset.mem_inter.mpr ⟨huU, huR⟩⟩, Finset.card_lt_card ?_⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_right, fun heq ↦ hvU ?_⟩
    rw [← heq] at hvR
    exact (Finset.mem_inter.mp hvR).1

@[simp]
lemma not_isSteinerCut_empty_left (U : Finset V) : ¬ IsSteinerCut (∅ : Finset V) U := by
  rw [isSteinerCut_iff_exists_mem_notMem]; simp

@[simp]
lemma not_isSteinerCut_empty_right (R : Finset V) : ¬ IsSteinerCut R (∅ : Finset V) := by
  rw [isSteinerCut_iff_exists_mem_notMem]; simp

/-- If `R ⊆ U`, then `U` does not separate any pair of terminals in `R`. -/
lemma not_isSteinerCut_of_subset {R U : Finset V} (hRU : R ⊆ U) : ¬ IsSteinerCut R U := by
  rw [isSteinerCut_iff_exists_mem_notMem]
  rintro ⟨_, v, hvR, hvU⟩
  exact hvU (hRU hvR)

/-- On a finite vertex type, taking the complement `Finset.univ \ U` preserves `IsSteinerCut`. -/
lemma isSteinerCut_sdiff_univ [Fintype V] [DecidableEq V] (R U : Finset V) :
    IsSteinerCut R (Finset.univ \ U) ↔ IsSteinerCut R U := by
  simp only [isSteinerCut_iff_exists_mem_notMem, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Classical.not_not]
  exact and_comm

end SteinerCuts

section SteinerIlpDefs

variable {V : Type*} [LinearOrder V]

/-- An oriented edge `e = (i, j)` of `G` crosses the cut `(U, V \ U)` when exactly one of its
endpoints belongs to `U`. -/
def edgeCrossesCut {G : SimpleGraph V} (U : Finset V) (e : OrientedEdge G) : Prop :=
  (e.1.1 ∈ U ∧ e.1.2 ∉ U) ∨ (e.1.1 ∉ U ∧ e.1.2 ∈ U)

/-- Definitional expansion of `edgeCrossesCut`. -/
lemma edgeCrossesCut_def {G : SimpleGraph V} (U : Finset V) (e : OrientedEdge G) :
    edgeCrossesCut U e ↔ (e.1.1 ∈ U ∧ e.1.2 ∉ U) ∨ (e.1.1 ∉ U ∧ e.1.2 ∈ U) := Iff.rfl

@[simp, grind =]
lemma edgeCrossesCut_iff {G : SimpleGraph V} (U : Finset V) (e : OrientedEdge G) :
    edgeCrossesCut U e ↔ (e.1.1 ∈ U ∧ e.1.2 ∉ U) ∨ (e.1.1 ∉ U ∧ e.1.2 ∈ U) := Iff.rfl

/-- Decidability of `edgeCrossesCut` on linearly ordered vertices. -/
instance instDecidablePredEdgeCrossesCut {G : SimpleGraph V} (U : Finset V) :
    DecidablePred (edgeCrossesCut (G := G) U) :=
  fun e ↦ inferInstanceAs (Decidable ((e.1.1 ∈ U ∧ e.1.2 ∉ U) ∨ (e.1.1 ∉ U ∧ e.1.2 ∈ U)))

/-- An oriented edge crosses `U` if and only if membership in `U` differs across its endpoints. -/
lemma edgeCrossesCut_iff_not_iff {G : SimpleGraph V} (U : Finset V) (e : OrientedEdge G) :
    edgeCrossesCut U e ↔ ¬ (e.1.1 ∈ U ↔ e.1.2 ∈ U) := by
  rw [edgeCrossesCut_def]; tauto

/-- Complementing `U` inside `Finset.univ` preserves `edgeCrossesCut`. -/
lemma edgeCrossesCut_sdiff_univ [Fintype V] {G : SimpleGraph V} (U : Finset V)
    (e : OrientedEdge G) :
    edgeCrossesCut (Finset.univ \ U) e ↔ edgeCrossesCut U e := by
  simp only [edgeCrossesCut_def, Finset.mem_sdiff, Finset.mem_univ, true_and, Classical.not_not]
  tauto

private lemma orientedEdge_eq_of_sym2_eq {G : SimpleGraph V} {e₁ e₂ : OrientedEdge G}
    (h : s(e₁.1.1, e₁.1.2) = s(e₂.1.1, e₂.1.2)) : e₁ = e₂ := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · exact False.elim (lt_irrefl e₁.1.1 ((e₁.lt.trans_eq h2).trans (e₂.lt.trans_eq h1.symm)))

end SteinerIlpDefs

section SteinerIlpProgram

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Total weight of `z : OrientedEdge G → ℝ` across the cut `(U, V \ U)`, summing `z e` over all
oriented edges `e` of `G` that cross `U`. -/
noncomputable def steinerCutSum (G : SimpleGraph V) (U : Finset V)
    (z : OrientedEdge G → ℝ) : ℝ := by
  classical
  exact ∑ e ∈ Finset.univ.filter (edgeCrossesCut U), z e

/-- Definitional expansion of `steinerCutSum` under decidable
adjacency. -/
lemma steinerCutSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (z : OrientedEdge G → ℝ) :
    steinerCutSum G U z = ∑ e ∈ Finset.univ.filter (edgeCrossesCut U), z e := by
  unfold steinerCutSum; congr 1; ext e; simp

/-- Expansion of `steinerCutSum` as an `ite`-weighted sum over all
oriented edges. -/
lemma steinerCutSum_eq_sum_ite (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (z : OrientedEdge G → ℝ) :
    steinerCutSum G U z = ∑ e : OrientedEdge G, if edgeCrossesCut U e then z e else 0 := by
  rw [steinerCutSum_def, Finset.sum_filter]

@[simp]
lemma steinerCutSum_zero (G : SimpleGraph V) (U : Finset V) :
    steinerCutSum G U (0 : OrientedEdge G → ℝ) = 0 := by
  classical simp [steinerCutSum]

/-- Nonnegativity of `steinerCutSum` for nonnegative edge weights `z`. -/
lemma steinerCutSum_nonneg {G : SimpleGraph V} {U : Finset V} {z : OrientedEdge G → ℝ}
    (hz : ∀ e : OrientedEdge G, 0 ≤ z e) : 0 ≤ steinerCutSum G U z := by
  classical exact Finset.sum_nonneg fun e _ ↦ hz e

/-- Complement symmetry of `steinerCutSum` under `Finset.univ \ U`. -/
lemma steinerCutSum_sdiff_univ (G : SimpleGraph V) (U : Finset V) (z : OrientedEdge G → ℝ) :
    steinerCutSum G (Finset.univ \ U) z = steinerCutSum G U z := by
  classical
  unfold steinerCutSum
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact edgeCrossesCut_sdiff_univ U e

/-- For any symmetric edge-weight function `w : V → V → ℝ` agreeing with `z` on `OrientedEdge G`,
`steinerCutSum G U z` equals the directed cut sum
`∑ i ∈ U, ∑ j ∈ G.neighborFinset i \ U, w i j`. -/
theorem steinerCutSum_eq_sum_cut_neighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (z : OrientedEdge G → ℝ) (w : V → V → ℝ)
    (hw : ∀ e : OrientedEdge G, w e.1.1 e.1.2 = z e)
    (hsym : ∀ i j : V, G.Adj i j → w i j = w j i) :
    steinerCutSum G U z = ∑ i ∈ U, ∑ j ∈ G.neighborFinset i \ U, w i j := by
  rw [steinerCutSum_def, Finset.sum_sigma']
  refine Finset.sum_bij (fun e _ ↦ if e.1.1 ∈ U then ⟨e.1.1, e.1.2⟩ else ⟨e.1.2, e.1.1⟩)
    ?_ ?_ ?_ ?_
  · intro e he
    have hcross := (edgeCrossesCut_def U e).mp (Finset.mem_filter.mp he).2
    split_ifs with h1
    · simp [h1, (hcross.resolve_right fun h ↦ h.1 h1).2, e.adj]
    · simp [h1, (hcross.resolve_left fun h ↦ h1 h.1).2, e.adj.symm]
  · intro e₁ _ e₂ _ hpair
    refine orientedEdge_eq_of_sym2_eq ?_
    split_ifs at hpair with h1 h2 <;> injection hpair with ha hb
    · exact congrArg₂ (fun x y ↦ s(x, y)) ha hb
    · rw [ha, hb, Sym2.eq_swap]
    · rw [ha, hb, Sym2.eq_swap]
    · exact congrArg₂ (fun x y ↦ s(x, y)) hb ha
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_sigma, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hij
    rcases hij with ⟨hiU, hjAdj, hjU⟩
    rcases lt_or_gt_of_ne hjAdj.ne with hlt | hlt
    · exact ⟨⟨(i, j), hlt, hjAdj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hiU, hjU⟩⟩, by simp [hiU]⟩
    · exact ⟨⟨(j, i), hlt, hjAdj.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hjU, hiU⟩⟩, by simp [hjU]⟩
  · intro e _
    split_ifs with h1
    · exact (hw e).symm
    · exact (hw e).symm.trans (hsym e.1.1 e.1.2 e.adj)

/-- Feasibility predicate for the cut-based 0–1 Steiner tree integer linear program: every edge
variable `z e` lies in `{0, 1}` and every Steiner separating cut `U` for `R` has cut sum at least
`1`. -/
def IsSteinerIlpFeasible (G : SimpleGraph V) (R : Finset V) (z : OrientedEdge G → ℝ) : Prop :=
  (∀ e : OrientedEdge G, z e = 0 ∨ z e = 1) ∧
    ∀ U : Finset V, IsSteinerCut R U → 1 ≤ steinerCutSum G U z

/-- Definitional expansion of `IsSteinerIlpFeasible`. -/
lemma isSteinerIlpFeasible_def (G : SimpleGraph V) (R : Finset V) (z : OrientedEdge G → ℝ) :
    IsSteinerIlpFeasible G R z ↔
      (∀ e : OrientedEdge G, z e = 0 ∨ z e = 1) ∧
        ∀ U : Finset V, IsSteinerCut R U → 1 ≤ steinerCutSum G U z := Iff.rfl

@[simp, grind =]
lemma isSteinerIlpFeasible_iff (G : SimpleGraph V) (R : Finset V) (z : OrientedEdge G → ℝ) :
    IsSteinerIlpFeasible G R z ↔
      (∀ e : OrientedEdge G, z e = 0 ∨ z e = 1) ∧
        ∀ U : Finset V, IsSteinerCut R U → 1 ≤ steinerCutSum G U z := Iff.rfl

/-- Every feasible Steiner ILP vector takes values in `{0, 1}`. -/
lemma IsSteinerIlpFeasible.binary {G : SimpleGraph V} {R : Finset V} {z : OrientedEdge G → ℝ}
    (hz : IsSteinerIlpFeasible G R z) (e : OrientedEdge G) : z e = 0 ∨ z e = 1 := hz.1 e

/-- Every feasible Steiner ILP vector satisfies all separating-cut inequalities. -/
lemma IsSteinerIlpFeasible.one_le_steinerCutSum {G : SimpleGraph V} {R U : Finset V}
    {z : OrientedEdge G → ℝ} (hz : IsSteinerIlpFeasible G R z) (hU : IsSteinerCut R U) :
    1 ≤ steinerCutSum G U z := hz.2 U hU

/-- Every coordinate of a feasible Steiner ILP vector is nonnegative. -/
lemma IsSteinerIlpFeasible.nonneg {G : SimpleGraph V} {R : Finset V} {z : OrientedEdge G → ℝ}
    (hz : IsSteinerIlpFeasible G R z) (e : OrientedEdge G) : 0 ≤ z e := by
  rcases hz.binary e with h | h <;> simp [h]

/-- Every coordinate of a feasible Steiner ILP vector is at most `1`. -/
lemma IsSteinerIlpFeasible.le_one {G : SimpleGraph V} {R : Finset V} {z : OrientedEdge G → ℝ}
    (hz : IsSteinerIlpFeasible G R z) (e : OrientedEdge G) : z e ≤ 1 := by
  rcases hz.binary e with h | h <;> simp [h]

/-- On a finite vertex set, the feasible region of the 0–1 Steiner ILP is finite. -/
theorem finite_setOf_isSteinerIlpFeasible (G : SimpleGraph V) (R : Finset V) :
    {z : OrientedEdge G → ℝ | IsSteinerIlpFeasible G R z}.Finite := by
  classical
  refine (Set.finite_range
    (fun (b : OrientedEdge G → Bool) (e : OrientedEdge G) ↦ if b e then (1 : ℝ) else 0)).subset ?_
  intro z hz
  refine ⟨fun e ↦ decide (z e = 1), funext fun e ↦ ?_⟩
  rcases hz.binary e with h | h <;> simp [h]

/-- Linear edge-cost objective $h(z) = \sum_{(i, j) \in \mathcal{E}} c_{ij} z_{ij}$ of the Steiner
tree integer linear program. -/
noncomputable def steinerIlpCost (G : SimpleGraph V) (c z : OrientedEdge G → ℝ) : ℝ := by
  classical
  exact ∑ e : OrientedEdge G, c e * z e

/-- Definitional expansion of `steinerIlpCost` under decidable
adjacency. -/
lemma steinerIlpCost_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (c z : OrientedEdge G → ℝ) :
    steinerIlpCost G c z = ∑ e : OrientedEdge G, c e * z e := by
  unfold steinerIlpCost; congr!

@[simp]
lemma steinerIlpCost_zero_right (G : SimpleGraph V) (c : OrientedEdge G → ℝ) :
    steinerIlpCost G c 0 = 0 := by
  classical simp [steinerIlpCost]

@[simp]
lemma steinerIlpCost_zero_left (G : SimpleGraph V) (z : OrientedEdge G → ℝ) :
    steinerIlpCost G 0 z = 0 := by
  classical simp [steinerIlpCost]

/-- Nonnegativity of `steinerIlpCost` when both `c` and `z` are componentwise nonnegative. -/
lemma steinerIlpCost_nonneg {G : SimpleGraph V} {c z : OrientedEdge G → ℝ}
    (hc : ∀ e : OrientedEdge G, 0 ≤ c e) (hz : ∀ e : OrientedEdge G, 0 ≤ z e) :
    0 ≤ steinerIlpCost G c z := by
  classical exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hc e) (hz e)

/-- Monotonicity of `steinerIlpCost` in `z` for nonnegative edge costs `c`. -/
lemma steinerIlpCost_mono_of_nonneg {G : SimpleGraph V} {c z₁ z₂ : OrientedEdge G → ℝ}
    (hc : ∀ e : OrientedEdge G, 0 ≤ c e) (hz : ∀ e : OrientedEdge G, z₁ e ≤ z₂ e) :
    steinerIlpCost G c z₁ ≤ steinerIlpCost G c z₂ := by
  classical exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hz e) (hc e)

/-- Optimality predicate for the cut-based 0–1 Steiner ILP: `zStar` is feasible and minimizes
`steinerIlpCost G c` over `{z | IsSteinerIlpFeasible G R z}`. -/
def IsSteinerIlpOpt (G : SimpleGraph V) (R : Finset V) (c zStar : OrientedEdge G → ℝ) : Prop :=
  IsSteinerIlpFeasible G R zStar ∧
    IsMinOn (steinerIlpCost G c) {z | IsSteinerIlpFeasible G R z} zStar

/-- Definitional expansion of `IsSteinerIlpOpt`. -/
lemma isSteinerIlpOpt_def (G : SimpleGraph V) (R : Finset V) (c zStar : OrientedEdge G → ℝ) :
    IsSteinerIlpOpt G R c zStar ↔
      IsSteinerIlpFeasible G R zStar ∧
        IsMinOn (steinerIlpCost G c) {z | IsSteinerIlpFeasible G R z} zStar := Iff.rfl

@[simp, grind =]
lemma isSteinerIlpOpt_iff (G : SimpleGraph V) (R : Finset V) (c zStar : OrientedEdge G → ℝ) :
    IsSteinerIlpOpt G R c zStar ↔
      IsSteinerIlpFeasible G R zStar ∧
        ∀ z : OrientedEdge G → ℝ, IsSteinerIlpFeasible G R z →
          steinerIlpCost G c zStar ≤ steinerIlpCost G c z := Iff.rfl

/-- Feasibility projection from `IsSteinerIlpOpt`. -/
lemma IsSteinerIlpOpt.feasible {G : SimpleGraph V} {R : Finset V} {c zStar : OrientedEdge G → ℝ}
    (h : IsSteinerIlpOpt G R c zStar) : IsSteinerIlpFeasible G R zStar := h.1

/-- `IsMinOn` projection from `IsSteinerIlpOpt`. -/
lemma IsSteinerIlpOpt.isMinOn {G : SimpleGraph V} {R : Finset V} {c zStar : OrientedEdge G → ℝ}
    (h : IsSteinerIlpOpt G R c zStar) :
    IsMinOn (steinerIlpCost G c) {z | IsSteinerIlpFeasible G R z} zStar := h.2

/-- An optimal Steiner ILP vector achieves cost at most that of any feasible vector. -/
lemma IsSteinerIlpOpt.cost_le {G : SimpleGraph V} {R : Finset V} {c zStar z : OrientedEdge G → ℝ}
    (hOpt : IsSteinerIlpOpt G R c zStar) (hz : IsSteinerIlpFeasible G R z) :
    steinerIlpCost G c zStar ≤ steinerIlpCost G c z := hOpt.2 hz

/-- Any two optimal solutions of the same Steiner ILP instance have equal objective value. -/
lemma IsSteinerIlpOpt.cost_eq {G : SimpleGraph V} {R : Finset V}
    {c z₁ z₂ : OrientedEdge G → ℝ}
    (h₁ : IsSteinerIlpOpt G R c z₁) (h₂ : IsSteinerIlpOpt G R c z₂) :
    steinerIlpCost G c z₁ = steinerIlpCost G c z₂ :=
  le_antisymm (h₁.cost_le h₂.feasible) (h₂.cost_le h₁.feasible)

/-- Whenever the 0–1 Steiner ILP has at least one feasible solution, it admits a global optimal
solution `zStar`. -/
theorem exists_isSteinerIlpOpt_of_feasible {G : SimpleGraph V} {R : Finset V}
    (c : OrientedEdge G → ℝ) (hfeas : ∃ z : OrientedEdge G → ℝ, IsSteinerIlpFeasible G R z) :
    ∃ zStar : OrientedEdge G → ℝ, IsSteinerIlpOpt G R c zStar := by
  obtain ⟨zStar, hzStar, hmin⟩ := Set.exists_min_image
    {z : OrientedEdge G → ℝ | IsSteinerIlpFeasible G R z}
    (steinerIlpCost G c) (finite_setOf_isSteinerIlpFeasible G R) hfeas
  exact ⟨zStar, hzStar, hmin⟩

end SteinerIlpProgram

/-! ### 2. Selected Subgraphs and Equivalence Between Cut Feasibility and Terminal Reachability -/

section SubgraphsAndReachability

variable {V : Type*} [LinearOrder V]

/-- Spanning subgraph of `G` whose edges are the oriented edges `e` selected with `z e = 1`. -/
def steinerSelectedSubgraph (G : SimpleGraph V) (z : OrientedEdge G → ℝ) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ e : OrientedEdge G, z e = 1 ∧ s(e.1.1, e.1.2) = s(u, v)
  adj_sub := by rintro u v ⟨e, _, hs⟩; rw [← G.mem_edgeSet, ← hs]; exact e.adj
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ ⟨e, hz, hs⟩ ↦ ⟨e, hz, hs.trans Sym2.eq_swap⟩⟩

@[simp]
lemma steinerSelectedSubgraph_verts (G : SimpleGraph V) (z : OrientedEdge G → ℝ) :
    (steinerSelectedSubgraph G z).verts = Set.univ := rfl

/-- Adjacency formula for `steinerSelectedSubgraph`. -/
@[grind =]
lemma steinerSelectedSubgraph_adj (G : SimpleGraph V) (z : OrientedEdge G → ℝ) (u v : V) :
    (steinerSelectedSubgraph G z).Adj u v ↔
      ∃ e : OrientedEdge G, z e = 1 ∧ s(e.1.1, e.1.2) = s(u, v) := Iff.rfl

/-- `steinerSelectedSubgraph G z` is always a spanning subgraph of `G`. -/
lemma steinerSelectedSubgraph_isSpanning (G : SimpleGraph V) (z : OrientedEdge G → ℝ) :
    (steinerSelectedSubgraph G z).IsSpanning := fun _ ↦ Set.mem_univ _

/-- An oriented edge `e` of `G` belongs to `steinerSelectedSubgraph G z` if and only if
`z e = 1`. -/
@[simp, grind =]
lemma steinerSelectedSubgraph_adj_orientedEdge (G : SimpleGraph V) (z : OrientedEdge G → ℝ)
    (e : OrientedEdge G) :
    (steinerSelectedSubgraph G z).Adj e.1.1 e.1.2 ↔ z e = 1 := by
  rw [steinerSelectedSubgraph_adj]
  exact ⟨fun ⟨e', hz', hs⟩ ↦ orientedEdge_eq_of_sym2_eq hs ▸ hz', fun hz ↦ ⟨e, hz, rfl⟩⟩

/-- Trimmed support subgraph of `G` associated to terminal set `R` and edge vector `z`: its
vertices consist of `R` together with the endpoints of all edges having `z e = 1`, and its edges
are the edges having `z e = 1`. -/
def steinerSupportSubgraph (G : SimpleGraph V) (R : Finset V)
    (z : OrientedEdge G → ℝ) : G.Subgraph where
  verts := {v : V | v ∈ R ∨ ∃ e : OrientedEdge G, z e = 1 ∧ v ∈ s(e.1.1, e.1.2)}
  Adj u v := ∃ e : OrientedEdge G, z e = 1 ∧ s(e.1.1, e.1.2) = s(u, v)
  adj_sub := (steinerSelectedSubgraph G z).adj_sub
  edge_vert := by rintro u v ⟨e, hz, hs⟩; exact Or.inr ⟨e, hz, hs ▸ Sym2.mem_mk_left u v⟩
  symm := (steinerSelectedSubgraph G z).symm

/-- Vertex set formula for `steinerSupportSubgraph`. -/
lemma steinerSupportSubgraph_verts (G : SimpleGraph V) (R : Finset V)
    (z : OrientedEdge G → ℝ) :
    (steinerSupportSubgraph G R z).verts =
      {v : V | v ∈ R ∨ ∃ e : OrientedEdge G, z e = 1 ∧ v ∈ s(e.1.1, e.1.2)} := rfl

@[simp, grind =]
lemma mem_steinerSupportSubgraph_verts {G : SimpleGraph V} {R : Finset V}
    {z : OrientedEdge G → ℝ} {v : V} :
    v ∈ (steinerSupportSubgraph G R z).verts ↔
      v ∈ R ∨ ∃ e : OrientedEdge G, z e = 1 ∧ v ∈ s(e.1.1, e.1.2) := Iff.rfl

/-- Adjacency formula for `steinerSupportSubgraph`. -/
@[grind =]
lemma steinerSupportSubgraph_adj (G : SimpleGraph V) (R : Finset V)
    (z : OrientedEdge G → ℝ) (u v : V) :
    (steinerSupportSubgraph G R z).Adj u v ↔
      ∃ e : OrientedEdge G, z e = 1 ∧ s(e.1.1, e.1.2) = s(u, v) := Iff.rfl

/-- An oriented edge `e` belongs to `steinerSupportSubgraph G R z` if and only if `z e = 1`. -/
@[simp, grind =]
lemma steinerSupportSubgraph_adj_orientedEdge (G : SimpleGraph V) (R : Finset V)
    (z : OrientedEdge G → ℝ) (e : OrientedEdge G) :
    (steinerSupportSubgraph G R z).Adj e.1.1 e.1.2 ↔ z e = 1 :=
  steinerSelectedSubgraph_adj_orientedEdge G z e

/-- `steinerSupportSubgraph` and `steinerSelectedSubgraph` induce identical spanning coercions on
`V`. -/
@[simp]
lemma steinerSupportSubgraph_spanningCoe (G : SimpleGraph V) (R : Finset V)
    (z : OrientedEdge G → ℝ) :
    (steinerSupportSubgraph G R z).spanningCoe = (steinerSelectedSubgraph G z).spanningCoe := rfl

/-- Every terminal vertex in `R` belongs to `(steinerSupportSubgraph G R z).verts`. -/
lemma subset_steinerSupportSubgraph_verts (G : SimpleGraph V) (R : Finset V)
    (z : OrientedEdge G → ℝ) :
    (R : Set V) ⊆ (steinerSupportSubgraph G R z).verts := fun _ hv ↦ Or.inl hv

/-- `steinerSupportSubgraph G R z` is a subgraph of `steinerSelectedSubgraph G z`. -/
lemma steinerSupportSubgraph_le_selectedSubgraph (G : SimpleGraph V) (R : Finset V)
    (z : OrientedEdge G → ℝ) :
    steinerSupportSubgraph G R z ≤ steinerSelectedSubgraph G z :=
  ⟨fun _ _ ↦ Set.mem_univ _, fun _ _ h ↦ h⟩

private lemma steinerSupportSubgraph_coe_reachable_of_walk {G : SimpleGraph V} {R : Finset V}
    {z : OrientedEdge G → ℝ} {x y : V}
    (w : (steinerSelectedSubgraph G z).spanningCoe.Walk x y)
    (hx : x ∈ (steinerSupportSubgraph G R z).verts)
    (hy : y ∈ (steinerSupportSubgraph G R z).verts) :
    (steinerSupportSubgraph G R z).coe.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction w with
  | nil => exact .rfl
  | cons hadj _ ih => exact (Subgraph.Adj.coe hadj).reachable.trans (ih hadj.snd_mem hy)

/-- Two vertices of `steinerSupportSubgraph G R z` are reachable inside
`(steinerSupportSubgraph G R z).coe` if and only if they are reachable in
`(steinerSelectedSubgraph G z).spanningCoe`. -/
theorem steinerSupportSubgraph_coe_reachable_iff (G : SimpleGraph V) (R : Finset V)
    (z : OrientedEdge G → ℝ) (u v : (steinerSupportSubgraph G R z).verts) :
    (steinerSupportSubgraph G R z).coe.Reachable u v ↔
      (steinerSelectedSubgraph G z).spanningCoe.Reachable u.1 v.1 :=
  ⟨fun hr ↦ hr.map (steinerSupportSubgraph G R z).coeEmbeddingSpanningCoe.toHom,
    fun ⟨w⟩ ↦ steinerSupportSubgraph_coe_reachable_of_walk w u.2 v.2⟩

private lemma exists_edgeCrossesCut_of_walk {G : SimpleGraph V} {z : OrientedEdge G → ℝ}
    {U : Finset V} {u v : V}
    (w : (steinerSelectedSubgraph G z).spanningCoe.Walk u v) (hu : u ∈ U) (hv : v ∉ U) :
    ∃ e : OrientedEdge G, z e = 1 ∧ edgeCrossesCut U e := by
  induction w with
  | nil => exact False.elim (hv hu)
  | @cons x m y hadj _ ih =>
    by_cases hm : m ∈ U
    · exact ih hm hv
    · obtain ⟨e, hz, hs⟩ := hadj
      refine ⟨e, hz, (edgeCrossesCut_def U e).mpr ?_⟩
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ hu, h2 ▸ hm⟩
      · exact Or.inr ⟨h1 ▸ hm, h2 ▸ hu⟩

/-- Cut-feasibility / terminal-reachability equivalence for the 0–1 Steiner ILP: a vector
`z : OrientedEdge G → ℝ` is feasible if and only if it is `{0, 1}`-valued and every pair of
terminals in `R` is connected by a walk of selected edges (`z e = 1`). -/
theorem isSteinerIlpFeasible_iff_terminals_reachable [Fintype V]
    (G : SimpleGraph V) (R : Finset V) (z : OrientedEdge G → ℝ) :
    IsSteinerIlpFeasible G R z ↔
      (∀ e : OrientedEdge G, z e = 0 ∨ z e = 1) ∧
        ∀ u ∈ R, ∀ v ∈ R, (steinerSelectedSubgraph G z).spanningCoe.Reachable u v := by
  classical
  constructor
  · rintro ⟨hbin, hcut⟩
    refine ⟨hbin, fun u huR v hvR ↦ ?_⟩
    let H := (steinerSelectedSubgraph G z).spanningCoe
    let U : Finset V := Finset.univ.filter (fun w ↦ H.Reachable u w)
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
    by_contra hvNotReach
    have hvU : v ∉ U := fun hv ↦ hvNotReach (Finset.mem_filter.mp hv).2
    have hSteiner : IsSteinerCut R U :=
      (isSteinerCut_iff_exists_mem_notMem R U).mpr ⟨⟨u, huR, huU⟩, ⟨v, hvR, hvU⟩⟩
    have hsum : 1 ≤ steinerCutSum G U z := hcut U hSteiner
    have hex : ∃ e ∈ Finset.univ.filter (edgeCrossesCut U), z e = 1 := by
      by_contra! hall
      have hzero : steinerCutSum G U z = 0 := by
        unfold steinerCutSum
        exact Finset.sum_eq_zero fun e he ↦ (hbin e).resolve_right (hall e he)
      linarith
    obtain ⟨e, he, hz1⟩ := hex
    have hadj : H.Adj e.1.1 e.1.2 := (steinerSelectedSubgraph_adj_orientedEdge G z e).mpr hz1
    rcases (edgeCrossesCut_def U e).mp (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.trans hadj.reachable⟩)
    · exact h1 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2.trans hadj.symm.reachable⟩)
  · rintro ⟨hbin, hreach⟩
    refine ⟨hbin, fun U hU ↦ ?_⟩
    obtain ⟨⟨u, huR, huU⟩, ⟨v, hvR, hvU⟩⟩ := (isSteinerCut_iff_exists_mem_notMem R U).mp hU
    obtain ⟨w⟩ := hreach u huR v hvR
    obtain ⟨e, hz1, hcross⟩ := exists_edgeCrossesCut_of_walk w huU hvU
    unfold steinerCutSum
    have hnonneg : ∀ e' ∈ Finset.univ.filter (edgeCrossesCut U), 0 ≤ z e' := fun e' _ ↦ by
      rcases hbin e' with h | h <;> simp [h]
    exact hz1.symm.trans_le
      (Finset.single_le_sum hnonneg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross⟩))

/-- Reformulation of `isSteinerIlpFeasible_iff_terminals_reachable` inside the trimmed subgraph
`(steinerSupportSubgraph G R z).coe`. -/
theorem isSteinerIlpFeasible_iff_support_reachable [Fintype V]
    (G : SimpleGraph V) (R : Finset V) (z : OrientedEdge G → ℝ) :
    IsSteinerIlpFeasible G R z ↔
      (∀ e : OrientedEdge G, z e = 0 ∨ z e = 1) ∧
        ∀ (u : V) (hu : u ∈ R) (v : V) (hv : v ∈ R),
          (steinerSupportSubgraph G R z).coe.Reachable
            ⟨u, subset_steinerSupportSubgraph_verts G R z hu⟩
            ⟨v, subset_steinerSupportSubgraph_verts G R z hv⟩ := by
  rw [isSteinerIlpFeasible_iff_terminals_reachable]
  refine and_congr_right' (forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ ?_)
  exact (steinerSupportSubgraph_coe_reachable_iff G R z
    ⟨u, subset_steinerSupportSubgraph_verts G R z hu⟩
    ⟨v, subset_steinerSupportSubgraph_verts G R z hv⟩).symm

end SubgraphsAndReachability

/-! ### 3. Equivalence Between Optimal 0–1 Steiner ILP Solutions and Optimal Steiner Trees -/

section SteinerTreeIndicator

variable {V : Type*} [LinearOrder V]

/-- 0–1 edge indicator vector `OrientedEdge G → ℝ` of a subgraph `T : G.Subgraph`, taking value `1`
on edges of `T` and `0` elsewhere. -/
noncomputable def steinerTreeIndicator (G : SimpleGraph V) (T : G.Subgraph)
    (e : OrientedEdge G) : ℝ := by
  classical exact if T.Adj e.1.1 e.1.2 then 1 else 0

/-- Definitional expansion of `steinerTreeIndicator` under decidable
subgraph adjacency. -/
lemma steinerTreeIndicator_def (G : SimpleGraph V) (T : G.Subgraph) [DecidableRel T.Adj] :
    steinerTreeIndicator G T = fun e ↦ if T.Adj e.1.1 e.1.2 then 1 else 0 := by
  funext e; unfold steinerTreeIndicator; convert rfl

@[simp, grind =]
lemma steinerTreeIndicator_eq_one_iff {G : SimpleGraph V} {T : G.Subgraph} {e : OrientedEdge G} :
    steinerTreeIndicator G T e = 1 ↔ T.Adj e.1.1 e.1.2 := by
  classical simp [steinerTreeIndicator]

@[simp, grind =]
lemma steinerTreeIndicator_eq_zero_iff {G : SimpleGraph V} {T : G.Subgraph} {e : OrientedEdge G} :
    steinerTreeIndicator G T e = 0 ↔ ¬ T.Adj e.1.1 e.1.2 := by
  classical simp [steinerTreeIndicator]

/-- Evaluation of `steinerTreeIndicator` on an edge belonging to `T`. -/
lemma steinerTreeIndicator_of_adj {G : SimpleGraph V} {T : G.Subgraph} {e : OrientedEdge G}
    (h : T.Adj e.1.1 e.1.2) : steinerTreeIndicator G T e = 1 :=
  steinerTreeIndicator_eq_one_iff.mpr h

/-- Evaluation of `steinerTreeIndicator` on an edge outside `T`. -/
lemma steinerTreeIndicator_of_not_adj {G : SimpleGraph V} {T : G.Subgraph} {e : OrientedEdge G}
    (h : ¬ T.Adj e.1.1 e.1.2) : steinerTreeIndicator G T e = 0 :=
  steinerTreeIndicator_eq_zero_iff.mpr h

/-- `steinerTreeIndicator` takes values in `{0, 1}`. -/
lemma steinerTreeIndicator_binary (G : SimpleGraph V) (T : G.Subgraph) (e : OrientedEdge G) :
    steinerTreeIndicator G T e = 0 ∨ steinerTreeIndicator G T e = 1 := by
  by_cases h : T.Adj e.1.1 e.1.2
  · exact Or.inr (steinerTreeIndicator_of_adj h)
  · exact Or.inl (steinerTreeIndicator_of_not_adj h)

/-- `steinerTreeIndicator` is componentwise nonnegative. -/
lemma steinerTreeIndicator_nonneg (G : SimpleGraph V) (T : G.Subgraph) (e : OrientedEdge G) :
    0 ≤ steinerTreeIndicator G T e := by
  rcases steinerTreeIndicator_binary G T e with h | h <;> simp [h]

/-- Adjacency in `steinerSelectedSubgraph G (steinerTreeIndicator G T)` coincides with `T.Adj`. -/
@[simp, grind =]
lemma steinerSelectedSubgraph_steinerTreeIndicator_adj (G : SimpleGraph V) (T : G.Subgraph)
    (u v : V) :
    (steinerSelectedSubgraph G (steinerTreeIndicator G T)).Adj u v ↔ T.Adj u v := by
  rw [steinerSelectedSubgraph_adj]
  refine ⟨fun ⟨e, hz, hs⟩ ↦ T.adj_congr_of_sym2 hs |>.mp (steinerTreeIndicator_eq_one_iff.mp hz),
    fun hT ↦ ?_⟩
  rcases lt_or_gt_of_ne hT.adj_sub.ne with hlt | hlt
  · exact ⟨⟨(u, v), hlt, hT.adj_sub⟩, steinerTreeIndicator_of_adj hT, rfl⟩
  · exact ⟨⟨(v, u), hlt, hT.adj_sub.symm⟩, steinerTreeIndicator_of_adj hT.symm, Sym2.eq_swap⟩

/-- Spanning coercion of `steinerSelectedSubgraph G (steinerTreeIndicator G T)` equals
`T.spanningCoe`. -/
@[simp]
lemma steinerSelectedSubgraph_steinerTreeIndicator_spanningCoe (G : SimpleGraph V)
    (T : G.Subgraph) :
    (steinerSelectedSubgraph G (steinerTreeIndicator G T)).spanningCoe = T.spanningCoe := by
  ext u v; exact steinerSelectedSubgraph_steinerTreeIndicator_adj G T u v

/-- The indicator vector of `steinerSupportSubgraph G R z` recovers any `{0, 1}`-valued vector `z`
identically. -/
theorem steinerTreeIndicator_supportSubgraph_of_binary
    {G : SimpleGraph V} (R : Finset V) {z : OrientedEdge G → ℝ}
    (hbin : ∀ e : OrientedEdge G, z e = 0 ∨ z e = 1) :
    steinerTreeIndicator G (steinerSupportSubgraph G R z) = z := by
  funext e
  rcases hbin e with h0 | h1
  · rw [h0, steinerTreeIndicator_eq_zero_iff, steinerSupportSubgraph_adj_orientedEdge, h0]; norm_num
  · rw [h1, steinerTreeIndicator_eq_one_iff, steinerSupportSubgraph_adj_orientedEdge]; exact h1

end SteinerTreeIndicator

section SteinerTreeEquivalence

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Edge cost of a subgraph `T : G.Subgraph` evaluated via its 0–1 indicator vector. -/
noncomputable def steinerTreeCost (G : SimpleGraph V) (c : OrientedEdge G → ℝ)
    (T : G.Subgraph) : ℝ :=
  steinerIlpCost G c (steinerTreeIndicator G T)

/-- Definitional expansion of `steinerTreeCost`. -/
lemma steinerTreeCost_def (G : SimpleGraph V) (c : OrientedEdge G → ℝ) (T : G.Subgraph) :
    steinerTreeCost G c T = steinerIlpCost G c (steinerTreeIndicator G T) := rfl

/-- Nonnegativity of `steinerTreeCost` for nonnegative edge costs `c`. -/
lemma steinerTreeCost_nonneg {G : SimpleGraph V} {c : OrientedEdge G → ℝ}
    (hc : ∀ e : OrientedEdge G, 0 ≤ c e) (T : G.Subgraph) :
    0 ≤ steinerTreeCost G c T :=
  steinerIlpCost_nonneg hc (steinerTreeIndicator_nonneg G T)

/-- Every Steiner tree `T` for terminal set `R` yields a feasible 0–1 solution
`steinerTreeIndicator G T` of the cut-based Steiner ILP. -/
theorem isSteinerIlpFeasible_steinerTreeIndicator {G : SimpleGraph V} {R : Finset V}
    {T : G.Subgraph} (hT : IsSteinerTree G R T) :
    IsSteinerIlpFeasible G R (steinerTreeIndicator G T) := by
  rw [isSteinerTree_def] at hT
  rw [isSteinerIlpFeasible_iff_terminals_reachable]
  refine ⟨steinerTreeIndicator_binary G T, fun u hu v hv ↦ ?_⟩
  rw [steinerSelectedSubgraph_steinerTreeIndicator_spanningCoe]
  exact (hT.2.connected ⟨u, hT.1 u hu⟩ ⟨v, hT.1 v hv⟩).map T.coeEmbeddingSpanningCoe.toHom

/-- On a connected communication graph `G`, the cut-based 0–1 Steiner ILP admits a global optimal
solution `zStar` for every terminal set `R` and edge-cost vector `c`. -/
theorem exists_isSteinerIlpOpt_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (R : Finset V) (c : OrientedEdge G → ℝ) :
    ∃ zStar : OrientedEdge G → ℝ, IsSteinerIlpOpt G R c zStar := by
  obtain ⟨T, hT⟩ := exists_isSteinerTree_of_connected hG R
  exact exists_isSteinerIlpOpt_of_feasible c
    ⟨steinerTreeIndicator G T, isSteinerIlpFeasible_steinerTreeIndicator hT⟩

/-- Every feasible 0–1 Steiner ILP solution `z` for a nonempty terminal set `R` contains a Steiner
tree `T ≤ steinerSupportSubgraph G R z` whose indicator satisfies
`steinerTreeIndicator G T e ≤ z e` on every edge `e`. -/
theorem exists_isSteinerTree_indicator_le_of_isSteinerIlpFeasible
    {G : SimpleGraph V} {R : Finset V} {z : OrientedEdge G → ℝ}
    (hR : R.Nonempty) (hz : IsSteinerIlpFeasible G R z) :
    ∃ T : G.Subgraph, IsSteinerTree G R T ∧ T ≤ steinerSupportSubgraph G R z ∧
      ∀ e : OrientedEdge G, steinerTreeIndicator G T e ≤ z e := by
  obtain ⟨r₀, hr₀⟩ := hR
  obtain ⟨hbin, hreach⟩ := (isSteinerIlpFeasible_iff_terminals_reachable G R z).mp hz
  let Hspan := (steinerSelectedSubgraph G z).spanningCoe
  let H₀ : G.Subgraph :=
    { verts := {v : V | Hspan.Reachable r₀ v}
      Adj := fun u v ↦ Hspan.Reachable r₀ u ∧ Hspan.Reachable r₀ v ∧ Hspan.Adj u v
      adj_sub := fun h ↦ (steinerSelectedSubgraph G z).adj_sub h.2.2
      edge_vert := fun h ↦ h.1
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩ }
  have hH₀_le : H₀ ≤ steinerSupportSubgraph G R z := by
    refine ⟨fun v ⟨w⟩ ↦ ?_, fun _ _ hadj ↦ hadj.2.2⟩
    rcases eq_or_ne v r₀ with rfl | hne
    · exact Or.inl hr₀
    · obtain ⟨e, hz1, hs⟩ := w.adj_penultimate (Walk.not_nil_of_ne hne.symm)
      exact Or.inr ⟨e, hz1, hs ▸ Sym2.mem_mk_right _ v⟩
  have hwalk_coe : ∀ {x y : V} (w : Hspan.Walk x y) (hx : x ∈ H₀.verts),
      ∃ hy : y ∈ H₀.verts, H₀.coe.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y w
    induction w with
    | nil => intro hx; exact ⟨hx, .rfl⟩
    | @cons a b c hadj _ ih =>
      intro ha
      have hb : b ∈ H₀.verts := ha.trans hadj.reachable
      have hadj₀ : H₀.Adj a b := ⟨ha, hb, hadj⟩
      obtain ⟨hc, hbc⟩ := ih hb
      exact ⟨hc, (Subgraph.Adj.coe hadj₀).reachable.trans hbc⟩
  have hr₀_mem : r₀ ∈ H₀.verts := Reachable.rfl
  have : Nonempty H₀.verts := ⟨⟨r₀, hr₀_mem⟩⟩
  have hH₀_conn : H₀.coe.Connected :=
    SimpleGraph.Connected.mk fun ⟨_, ⟨w₁⟩⟩ ⟨_, ⟨w₂⟩⟩ ↦
      (hwalk_coe w₁ hr₀_mem).2.symm.trans (hwalk_coe w₂ hr₀_mem).2
  obtain ⟨T₀, hT₀le, hT₀tree⟩ := hH₀_conn.exists_isTree_le
  let T : G.Subgraph :=
    { verts := H₀.verts
      Adj := fun u v ↦ ∃ (hu : u ∈ H₀.verts) (hv : v ∈ H₀.verts), T₀.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨_, _, h⟩ ↦ H₀.adj_sub (hT₀le h)
      edge_vert := fun ⟨hu, _, _⟩ ↦ hu
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩ }
  have hT_coe : T.coe = T₀ := by ext u v; exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨u.2, v.2, h⟩⟩
  have hT_le_H₀ : T ≤ H₀ := ⟨subset_rfl, fun _ _ ⟨_, _, h⟩ ↦ hT₀le h⟩
  refine ⟨T, ?_, hT_le_H₀.trans hH₀_le, fun e ↦ ?_⟩
  · exact (isSteinerTree_def G R T).mpr ⟨fun v hv ↦ hreach r₀ hr₀ v hv, hT_coe ▸ hT₀tree⟩
  · by_cases hTe : T.Adj e.1.1 e.1.2
    · rw [steinerTreeIndicator_of_adj hTe,
        (steinerSupportSubgraph_adj_orientedEdge G R z e).mp ((hT_le_H₀.trans hH₀_le).2 hTe)]
    · rw [steinerTreeIndicator_of_not_adj hTe]
      rcases hbin e with h | h <;> simp [h]

/-- Under nonnegative edge costs and a nonempty terminal set `R`, every feasible 0–1 Steiner ILP
vector `z` prunes to a Steiner tree `T` of cost at most `steinerIlpCost G c z`. -/
theorem exists_isSteinerTree_cost_le_of_isSteinerIlpFeasible
    {G : SimpleGraph V} {R : Finset V} {c z : OrientedEdge G → ℝ}
    (hR : R.Nonempty) (hc : ∀ e : OrientedEdge G, 0 ≤ c e)
    (hz : IsSteinerIlpFeasible G R z) :
    ∃ T : G.Subgraph, IsSteinerTree G R T ∧ steinerTreeCost G c T ≤ steinerIlpCost G c z := by
  obtain ⟨T, hT, _, hle⟩ := exists_isSteinerTree_indicator_le_of_isSteinerIlpFeasible hR hz
  exact ⟨T, hT, steinerIlpCost_mono_of_nonneg hc hle⟩

/-- Under nonnegative edge costs and a nonempty terminal set `R`, the indicator vector of any
minimum-cost Steiner tree `T` is an optimal solution of the 0–1 Steiner ILP. -/
theorem isSteinerIlpOpt_steinerTreeIndicator_of_isMinOn
    {G : SimpleGraph V} {R : Finset V} {c : OrientedEdge G → ℝ} {T : G.Subgraph}
    (hR : R.Nonempty) (hc : ∀ e : OrientedEdge G, 0 ≤ c e)
    (hT : IsSteinerTree G R T)
    (hMin : IsMinOn (steinerTreeCost G c) {T' : G.Subgraph | IsSteinerTree G R T'} T) :
    IsSteinerIlpOpt G R c (steinerTreeIndicator G T) := by
  refine ⟨isSteinerIlpFeasible_steinerTreeIndicator hT, fun z hz ↦ ?_⟩
  obtain ⟨T', hT', hcost⟩ := exists_isSteinerTree_cost_le_of_isSteinerIlpFeasible hR hc hz
  exact (hMin hT').trans hcost

/-- For strictly positive edge costs and a nonempty terminal set `R`, the trimmed support subgraph
`steinerSupportSubgraph G R zStar` of every optimal 0–1 Steiner ILP solution `zStar` is a genuine
Steiner tree (both connected on its support and acyclic, with no redundant edges). -/
theorem isSteinerTree_supportSubgraph_of_isSteinerIlpOpt
    {G : SimpleGraph V} {R : Finset V} {c zStar : OrientedEdge G → ℝ}
    (hR : R.Nonempty) (hc : ∀ e : OrientedEdge G, 0 < c e)
    (hOpt : IsSteinerIlpOpt G R c zStar) :
    IsSteinerTree G R (steinerSupportSubgraph G R zStar) := by
  classical
  obtain ⟨T, hT, hTle, hind_le⟩ :=
    exists_isSteinerTree_indicator_le_of_isSteinerIlpFeasible hR hOpt.feasible
  have hind_eq : steinerTreeIndicator G T = zStar := by
    by_contra hne
    have hex : ∃ e : OrientedEdge G, steinerTreeIndicator G T e < zStar e := by
      by_contra! hge
      exact hne (funext fun e ↦ le_antisymm (hind_le e) (hge e))
    obtain ⟨e₀, he₀⟩ := hex
    have hlt : steinerIlpCost G c (steinerTreeIndicator G T) < steinerIlpCost G c zStar := by
      unfold steinerIlpCost
      exact Finset.sum_lt_sum
        (fun e _ ↦ mul_le_mul_of_nonneg_left (hind_le e) (le_of_lt (hc e)))
        ⟨e₀, Finset.mem_univ _, mul_lt_mul_of_pos_left he₀ (hc e₀)⟩
    exact not_le_of_gt hlt (hOpt.cost_le (isSteinerIlpFeasible_steinerTreeIndicator hT))
  have hTeq : T = steinerSupportSubgraph G R zStar := by
    ext v w
    · refine ⟨fun hv ↦ hTle.1 hv, fun hv ↦ ?_⟩
      rcases mem_steinerSupportSubgraph_verts.mp hv with hvR | ⟨e, hz1, hmem⟩
      · exact (isSteinerTree_def G R T).mp hT |>.1 v hvR
      · have hTadj : T.Adj e.1.1 e.1.2 :=
          steinerTreeIndicator_eq_one_iff.mp (hind_eq.symm ▸ hz1)
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact hTadj.fst_mem
        · exact hTadj.snd_mem
    · rw [steinerSupportSubgraph_adj, ← hind_eq, ← steinerSelectedSubgraph_adj,
        steinerSelectedSubgraph_steinerTreeIndicator_adj]
  exact hTeq ▸ hT

/-- For any optimal 0–1 Steiner ILP solution `zStar`, the indicator of its support subgraph equals
`zStar`. -/
theorem steinerTreeIndicator_supportSubgraph_of_isSteinerIlpOpt
    {G : SimpleGraph V} {R : Finset V} {c zStar : OrientedEdge G → ℝ}
    (hOpt : IsSteinerIlpOpt G R c zStar) :
    steinerTreeIndicator G (steinerSupportSubgraph G R zStar) = zStar :=
  steinerTreeIndicator_supportSubgraph_of_binary R hOpt.feasible.binary

/-- The Steiner-tree cost of `steinerSupportSubgraph G R zStar` equals the ILP objective value
`steinerIlpCost G c zStar` for every optimal 0–1 solution `zStar`. -/
theorem steinerTreeCost_supportSubgraph_of_isSteinerIlpOpt
    {G : SimpleGraph V} {R : Finset V} {c zStar : OrientedEdge G → ℝ}
    (hOpt : IsSteinerIlpOpt G R c zStar) :
    steinerTreeCost G c (steinerSupportSubgraph G R zStar) = steinerIlpCost G c zStar := by
  rw [steinerTreeCost_def, steinerTreeIndicator_supportSubgraph_of_isSteinerIlpOpt hOpt]

/-- For every optimal 0–1 Steiner ILP solution `zStar`, `steinerSupportSubgraph G R zStar`
minimizes `steinerTreeCost G c` over all Steiner trees for `R`. -/
theorem isMinOn_steinerTreeCost_supportSubgraph_of_isSteinerIlpOpt
    {G : SimpleGraph V} {R : Finset V} {c zStar : OrientedEdge G → ℝ}
    (hOpt : IsSteinerIlpOpt G R c zStar) :
    IsMinOn (steinerTreeCost G c) {T : G.Subgraph | IsSteinerTree G R T}
      (steinerSupportSubgraph G R zStar) := by
  intro T hT
  change steinerTreeCost G c (steinerSupportSubgraph G R zStar) ≤ steinerTreeCost G c T
  rw [steinerTreeCost_supportSubgraph_of_isSteinerIlpOpt hOpt, steinerTreeCost_def]
  exact hOpt.cost_le (isSteinerIlpFeasible_steinerTreeIndicator hT)

/-- On any connected graph with a nonempty terminal set `R` and nonnegative edge costs `c`, there
exist both an optimal 0–1 Steiner ILP solution `zStar` and a minimum-cost Steiner tree `TStar`
attaining the exact same optimal objective value. -/
theorem exists_isSteinerTree_opt_eq_ilpOpt_of_connected
    {G : SimpleGraph V} {R : Finset V} {c : OrientedEdge G → ℝ}
    (hG : G.Connected) (hR : R.Nonempty) (hc : ∀ e : OrientedEdge G, 0 ≤ c e) :
    ∃ (zStar : OrientedEdge G → ℝ) (TStar : G.Subgraph),
      IsSteinerIlpOpt G R c zStar ∧
      IsSteinerTree G R TStar ∧
      IsMinOn (steinerTreeCost G c) {T : G.Subgraph | IsSteinerTree G R T} TStar ∧
      steinerTreeCost G c TStar = steinerIlpCost G c zStar := by
  obtain ⟨zStar, hOpt⟩ := exists_isSteinerIlpOpt_of_connected hG R c
  obtain ⟨TStar, hTStar, hle⟩ :=
    exists_isSteinerTree_cost_le_of_isSteinerIlpFeasible hR hc hOpt.feasible
  have heq : steinerTreeCost G c TStar = steinerIlpCost G c zStar :=
    le_antisymm hle (hOpt.cost_le (isSteinerIlpFeasible_steinerTreeIndicator hTStar))
  refine ⟨zStar, TStar, hOpt, hTStar, fun T hT ↦ ?_, heq⟩
  change steinerTreeCost G c TStar ≤ steinerTreeCost G c T
  exact heq.trans_le (hOpt.cost_le (isSteinerIlpFeasible_steinerTreeIndicator hT))

end SteinerTreeEquivalence

/-! ### 4. Approximation Ratio Guarantees -/

section SteinerApproximation

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A vector `zBar : OrientedEdge G → ℝ` achieves an *approximation ratio* `α` for the 0–1 Steiner
ILP if `1 ≤ α`, `zBar` is feasible, and `steinerIlpCost G c zBar ≤ α * steinerIlpCost G c zStar`
holds for every optimal solution `zStar`. -/
def HasSteinerApproxRatio (G : SimpleGraph V) (R : Finset V) (c : OrientedEdge G → ℝ)
    (α : ℝ) (zBar : OrientedEdge G → ℝ) : Prop :=
  1 ≤ α ∧ IsSteinerIlpFeasible G R zBar ∧
    ∀ zStar : OrientedEdge G → ℝ, IsSteinerIlpOpt G R c zStar →
      steinerIlpCost G c zBar ≤ α * steinerIlpCost G c zStar

/-- Definitional expansion of `HasSteinerApproxRatio`. -/
lemma hasSteinerApproxRatio_def (G : SimpleGraph V) (R : Finset V) (c : OrientedEdge G → ℝ)
    (α : ℝ) (zBar : OrientedEdge G → ℝ) :
    HasSteinerApproxRatio G R c α zBar ↔
      1 ≤ α ∧ IsSteinerIlpFeasible G R zBar ∧
        ∀ zStar : OrientedEdge G → ℝ, IsSteinerIlpOpt G R c zStar →
          steinerIlpCost G c zBar ≤ α * steinerIlpCost G c zStar := Iff.rfl

@[simp, grind =]
lemma hasSteinerApproxRatio_iff (G : SimpleGraph V) (R : Finset V) (c : OrientedEdge G → ℝ)
    (α : ℝ) (zBar : OrientedEdge G → ℝ) :
    HasSteinerApproxRatio G R c α zBar ↔
      1 ≤ α ∧ IsSteinerIlpFeasible G R zBar ∧
        ∀ zStar : OrientedEdge G → ℝ, IsSteinerIlpOpt G R c zStar →
          steinerIlpCost G c zBar ≤ α * steinerIlpCost G c zStar := Iff.rfl

/-- Having approximation ratio `1` is equivalent to exact global optimality in the 0–1 Steiner
ILP. -/
theorem hasSteinerApproxRatio_one_iff_isSteinerIlpOpt
    (G : SimpleGraph V) (R : Finset V) (c zBar : OrientedEdge G → ℝ) :
    HasSteinerApproxRatio G R c 1 zBar ↔ IsSteinerIlpOpt G R c zBar := by
  constructor
  · rintro ⟨_, hfeas, hbound⟩
    obtain ⟨zStar, hOpt⟩ := exists_isSteinerIlpOpt_of_feasible c ⟨zBar, hfeas⟩
    have hle : steinerIlpCost G c zBar ≤ steinerIlpCost G c zStar := by
      simpa using hbound zStar hOpt
    exact ⟨hfeas, fun z hz ↦ hle.trans (hOpt.cost_le hz)⟩
  · intro hOpt
    refine ⟨le_rfl, hOpt.feasible, fun zStar hzStar ↦ ?_⟩
    simpa [one_mul] using hOpt.cost_le hzStar.feasible

/-- Under nonnegative edge costs, `HasSteinerApproxRatio` is monotone in the approximation factor
`α`. -/
theorem HasSteinerApproxRatio.mono {G : SimpleGraph V} {R : Finset V} {c : OrientedEdge G → ℝ}
    {α β : ℝ} {zBar : OrientedEdge G → ℝ}
    (hc : ∀ e : OrientedEdge G, 0 ≤ c e) (hαβ : α ≤ β)
    (h : HasSteinerApproxRatio G R c α zBar) :
    HasSteinerApproxRatio G R c β zBar := by
  rcases h with ⟨h1, hfeas, hbound⟩
  refine ⟨h1.trans hαβ, hfeas, fun zStar hOpt ↦ (hbound zStar hOpt).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hαβ (steinerIlpCost_nonneg hc hOpt.feasible.nonneg)

/-- For nonnegative edge costs and a nonempty terminal set `R`, any `α`-approximate 0–1 Steiner ILP
solution `zBar` prunes to a genuine Steiner tree `T` that is `α`-approximate against all Steiner
trees for `R`. -/
theorem HasSteinerApproxRatio.exists_isSteinerTree_approx
    {G : SimpleGraph V} {R : Finset V} {c : OrientedEdge G → ℝ} {α : ℝ}
    {zBar : OrientedEdge G → ℝ} (hR : R.Nonempty) (hc : ∀ e : OrientedEdge G, 0 ≤ c e)
    (hApprox : HasSteinerApproxRatio G R c α zBar) :
    ∃ T : G.Subgraph, IsSteinerTree G R T ∧
      HasSteinerApproxRatio G R c α (steinerTreeIndicator G T) ∧
      ∀ TStar : G.Subgraph, IsSteinerTree G R TStar →
        steinerTreeCost G c T ≤ α * steinerTreeCost G c TStar := by
  rcases hApprox with ⟨h1, hfeas, hbound⟩
  obtain ⟨T, hT, hcost⟩ := exists_isSteinerTree_cost_le_of_isSteinerIlpFeasible hR hc hfeas
  have hApproxT : HasSteinerApproxRatio G R c α (steinerTreeIndicator G T) :=
    ⟨h1, isSteinerIlpFeasible_steinerTreeIndicator hT,
      fun zStar hOpt ↦ hcost.trans (hbound zStar hOpt)⟩
  refine ⟨T, hT, hApproxT, fun TStar hTStar ↦ ?_⟩
  obtain ⟨zStar, hOpt⟩ := exists_isSteinerIlpOpt_of_feasible c ⟨zBar, hfeas⟩
  calc steinerTreeCost G c T
      ≤ steinerIlpCost G c zBar := hcost
    _ ≤ α * steinerIlpCost G c zStar := hbound zStar hOpt
    _ ≤ α * steinerTreeCost G c TStar :=
      mul_le_mul_of_nonneg_left
        (hOpt.cost_le (isSteinerIlpFeasible_steinerTreeIndicator hTStar)) (zero_le_one.trans h1)

end SteinerApproximation

/-! ### 5. Concrete Intended-Domain and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- On the 3-vertex path graph `0 - 1 - 2` with terminal set `R = {0, 2}` and unit edge costs
`c = 1`, cuts `{0}` and `{2}` are separating Steiner cuts, `zStar = 1` is the unique feasible and
unique optimal 0–1 Steiner ILP solution with cost `2`, and its support subgraph is a genuine
Steiner tree using intermediate Steiner vertex `1 ∉ R`. -/
theorem steinerIlp_path3_unique_opt_witness :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let R : Finset (Fin 3) := {0, 2}
    let c : OrientedEdge G → ℝ := fun _ ↦ 1
    let zStar : OrientedEdge G → ℝ := fun _ ↦ 1
    IsSteinerCut R {0} ∧
      IsSteinerCut R {2} ∧
      (∀ z : OrientedEdge G → ℝ, IsSteinerIlpFeasible G R z ↔ z = zStar) ∧
      (∀ z : OrientedEdge G → ℝ, IsSteinerIlpOpt G R c z ↔ z = zStar) ∧
      steinerIlpCost G c zStar = 2 ∧
      IsSteinerTree G R (steinerSupportSubgraph G R zStar) ∧
      (1 : Fin 3) ∈ (steinerSupportSubgraph G R zStar).verts ∧
      (1 : Fin 3) ∉ R := by
  intro G R c zStar
  let e₀₁ : OrientedEdge G := ⟨(0, 1), by decide, by decide⟩
  let e₁₂ : OrientedEdge G := ⟨(1, 2), by decide, by decide⟩
  have horient : ∀ e : OrientedEdge G, e = e₀₁ ∨ e = e₁₂ := by
    rintro ⟨⟨i, j⟩, hlt, hadj⟩
    fin_cases i <;> fin_cases j <;> simp [G, pathGraph_adj] at hlt hadj
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcut0 : IsSteinerCut R {0} := by decide
  have hcut2 : IsSteinerCut R {2} := by decide
  have hTspan : IsSteinerTree G R (G.toSubgraph G le_rfl) :=
    ⟨fun _ _ ↦ Set.mem_univ _,
      (Subgraph.spanningCoeEquivCoeOfSpanning (G.toSubgraph G le_rfl)
        (SimpleGraph.toSubgraph.isSpanning G le_rfl)).symm.isTree_iff.mpr
        (isTree_pathGraph.mpr (by decide))⟩
  have hzStar_feas : IsSteinerIlpFeasible G R zStar := by
    have heq : steinerTreeIndicator G (G.toSubgraph G le_rfl) = zStar :=
      funext fun e ↦ steinerTreeIndicator_of_adj e.adj
    exact heq ▸ isSteinerIlpFeasible_steinerTreeIndicator hTspan
  have hfeas_iff : ∀ z : OrientedEdge G → ℝ, IsSteinerIlpFeasible G R z ↔ z = zStar := by
    intro z
    refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hzStar_feas⟩
    have hsum0 : 1 ≤ steinerCutSum G {0} z := hz.one_le_steinerCutSum hcut0
    have hsum2 : 1 ≤ steinerCutSum G {2} z := hz.one_le_steinerCutSum hcut2
    have hfilt0 : Finset.univ.filter (edgeCrossesCut (G := G) {0}) = {e₀₁} := by
      ext e; rcases horient e with rfl | rfl <;> simp [e₀₁, e₁₂, edgeCrossesCut_def]
    have hfilt2 : Finset.univ.filter (edgeCrossesCut (G := G) {2}) = {e₁₂} := by
      ext e; rcases horient e with rfl | rfl <;> simp [e₀₁, e₁₂, edgeCrossesCut_def]
    rw [steinerCutSum_def, hfilt0, Finset.sum_singleton] at hsum0
    rw [steinerCutSum_def, hfilt2, Finset.sum_singleton] at hsum2
    have he₀₁ : z e₀₁ = 1 := (hz.binary e₀₁).resolve_left (by linarith)
    have he₁₂ : z e₁₂ = 1 := (hz.binary e₁₂).resolve_left (by linarith)
    funext e; rcases horient e with rfl | rfl <;> assumption
  have hopt_iff : ∀ z : OrientedEdge G → ℝ, IsSteinerIlpOpt G R c z ↔ z = zStar := by
    intro z; rw [isSteinerIlpOpt_iff, hfeas_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun z' hz' ↦ by rw [h, (hfeas_iff z').mp hz']⟩⟩
  have hcost : steinerIlpCost G c zStar = 2 := by
    have huniv : (Finset.univ : Finset (OrientedEdge G)) = {e₀₁, e₁₂} := by
      ext e; simp [horient e]
    rw [steinerIlpCost_def, huniv, Finset.sum_pair (by decide : e₀₁ ≠ e₁₂)]
    norm_num [c, zStar]
  refine ⟨hcut0, hcut2, hfeas_iff, hopt_iff, hcost,
    isSteinerTree_supportSubgraph_of_isSteinerIlpOpt ⟨0, by decide⟩ (fun _ ↦ zero_lt_one)
      ((hopt_iff zStar).mpr rfl),
    mem_steinerSupportSubgraph_verts.mpr (Or.inr ⟨e₀₁, rfl, Sym2.mem_mk_right 0 1⟩), by decide⟩

/-- Sharpness of strict edge-cost positivity (`0 < c e`) in
`isSteinerTree_supportSubgraph_of_isSteinerIlpOpt`: on the complete graph `⊤ : SimpleGraph (Fin 3)`
with `R = {0, 1, 2}` and zero edge costs `c = 0`, the all-ones vector `zStar = 1` is an optimal
0–1 Steiner ILP solution of cost `0`, yet `steinerSupportSubgraph G R zStar` contains a 3-cycle and
is therefore not a Steiner tree. -/
theorem steinerIlp_top3_zeroCost_cycle_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let R : Finset (Fin 3) := {0, 1, 2}
    let c : OrientedEdge G → ℝ := 0
    let zStar : OrientedEdge G → ℝ := fun _ ↦ 1
    G.Connected ∧
      R.Nonempty ∧
      (∀ e : OrientedEdge G, 0 ≤ c e) ∧
      IsSteinerIlpOpt G R c zStar ∧
      steinerIlpCost G c zStar = 0 ∧
      ¬ (steinerSupportSubgraph G R zStar).coe.IsAcyclic ∧
      ¬ IsSteinerTree G R (steinerSupportSubgraph G R zStar) := by
  intro G R c zStar
  have hfeas : IsSteinerIlpFeasible G R zStar := by
    rw [isSteinerIlpFeasible_iff_terminals_reachable]
    refine ⟨fun _ ↦ Or.inr rfl, fun u _ v _ ↦ ?_⟩
    rcases eq_or_ne u v with rfl | hne
    · exact .rfl
    · refine Adj.reachable ?_
      rw [Subgraph.spanningCoe_adj, steinerSelectedSubgraph_adj]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨⟨(u, v), hlt, hlt.ne⟩, rfl, rfl⟩
      · exact ⟨⟨(v, u), hlt, hlt.ne⟩, rfl, Sym2.eq_swap⟩
  have hOpt : IsSteinerIlpOpt G R c zStar := ⟨hfeas, fun z _ ↦ by
    change steinerIlpCost G 0 zStar ≤ steinerIlpCost G 0 z; simp⟩
  have hiso : (steinerSupportSubgraph G R zStar).coe ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := Subtype.val
      invFun := fun v ↦
        ⟨v, subset_steinerSupportSubgraph_verts G R zStar (by fin_cases v <;> decide)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        change a.1 ≠ b.1 ↔ (steinerSupportSubgraph G R zStar).Adj a.1 b.1
        rw [steinerSupportSubgraph_adj]
        constructor
        · intro hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact ⟨⟨(a.1, b.1), hlt, hlt.ne⟩, rfl, rfl⟩
          · exact ⟨⟨(b.1, a.1), hlt, hlt.ne⟩, rfl, Sym2.eq_swap⟩
        · rintro ⟨e, _, hs⟩ heq
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact e.ne (h1.trans (heq.trans h2.symm))
          · exact e.ne (h1.trans (heq.symm.trans h2.symm)) }
  have hnotAcyc : ¬ (steinerSupportSubgraph G R zStar).coe.IsAcyclic := fun hacyc ↦
    (hiso.isAcyclic_iff.mp hacyc).cliqueFree_three Finset.univ
      ⟨by simp [SimpleGraph.IsClique, Set.Pairwise], by simp⟩
  have hnotTree : ¬ IsSteinerTree G R (steinerSupportSubgraph G R zStar) := by
    rw [isSteinerTree_def]; exact fun ⟨_, htree⟩ ↦ hnotAcyc htree.isAcyclic
  exact ⟨SimpleGraph.connected_top, ⟨0, by decide⟩, fun _ ↦ le_rfl, hOpt,
    steinerIlpCost_zero_left G zStar, hnotAcyc, hnotTree⟩

/-- Sharpness of `R.Nonempty` in `isSteinerTree_supportSubgraph_of_isSteinerIlpOpt`: on
`⊤ : SimpleGraph (Fin 2)` with `R = ∅` and strictly positive unit costs `c = 1`, `zStar = 0` is an
optimal 0–1 Steiner ILP solution, yet `steinerSupportSubgraph G ∅ 0` has empty vertex set and is
not a tree. -/
theorem steinerIlp_empty_terminals_not_isSteinerTree :
    let G : SimpleGraph (Fin 2) := ⊤
    let R : Finset (Fin 2) := ∅
    let c : OrientedEdge G → ℝ := fun _ ↦ 1
    let zStar : OrientedEdge G → ℝ := 0
    G.Connected ∧
      (∀ e : OrientedEdge G, 0 < c e) ∧
      IsSteinerIlpOpt G R c zStar ∧
      ¬ IsSteinerTree G R (steinerSupportSubgraph G R zStar) := by
  intro G R c zStar
  have hfeas : IsSteinerIlpFeasible G R zStar :=
    (isSteinerIlpFeasible_iff G R zStar).mpr
      ⟨fun _ ↦ Or.inl rfl, fun U hU ↦ False.elim (not_isSteinerCut_empty_left U hU)⟩
  have hOpt : IsSteinerIlpOpt G R c zStar := ⟨hfeas, fun z hz ↦ by
    change steinerIlpCost G c 0 ≤ steinerIlpCost G c z
    rw [steinerIlpCost_zero_right]
    exact steinerIlpCost_nonneg (fun _ ↦ zero_le_one) hz.nonneg⟩
  have hnotTree : ¬ IsSteinerTree G R (steinerSupportSubgraph G R zStar) := by
    rw [isSteinerTree_def]
    rintro ⟨_, htree⟩
    obtain ⟨⟨v, hv⟩⟩ := htree.connected.nonempty
    simp [R, zStar] at hv
  exact ⟨SimpleGraph.connected_top, fun _ ↦ zero_lt_one, hOpt, hnotTree⟩

end Witnesses

end Papers.arxiv_1312_0263
