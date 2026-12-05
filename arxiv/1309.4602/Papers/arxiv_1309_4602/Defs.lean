module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Parinya Chalermsook,
   Kurt Mehlhorn, Adrian Neumann, "New Approximability Results for the Robust k-Median Problem",
   arXiv:1309.4602, https://arxiv.org/abs/1309.4602. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Robust k-Median Approximability (`arXiv:1309.4602`)

This module formalizes the core mathematical objects and encoded optimization problems from
S. Bhattacharya, P. Chalermsook, K. Mehlhorn, and A. Neumann, *"New Approximability Results for
the Robust k-Median Problem"* (`arXiv:1309.4602`), strictly under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1309_4602.RobustKMedianInstance`: abstract finite metric-space instance of
  Robust `k`-Median (Definition 1, `def:mainproblem`), with uniform and line metric predicates.
* `Papers.arxiv_1309_4602.HypergraphLabelCover`: `r`-Hypergraph Label Cover instance
  (Definition 2, `def:labelcover`), strong/weak satisfaction, and regularity.
* `Papers.arxiv_1309_4602.PartitionSystem`: `(r, C)`-partition systems (Definition 4,
  `def:partition`), with partition and `r`-intersecting axioms.
* `Papers.arxiv_1309_4602.MCSPInstance`: Minimum Congestion Set Packing (Definition 6,
  `def:newproblem`), element congestion, and solution congestion.
* `Papers.arxiv_1309_4602.MCSPInst`, `Papers.arxiv_1309_4602.RobustKMedianInst`: executable
  encoded optimization instances with Turing-machine encodings (`encMCSPInst`,
  `encRobustKMedianInst`), induced `MetricSpace` realization, and `Cslib.Complexity.MinOptProblem`
  interfaces (`minMCSP`, `minRobustKMedian`, `minRobustKMedianUniform`, `minRobustKMedianLine`).
-/

public section

namespace Papers.arxiv_1309_4602

open Finset Turing.MultiTapeTM Cslib.Complexity

/-! ### Definition 1: Robust k-Median (abstract metric-space formulation) -/

/-- An abstract instance `(V, S, d, k)` of the **Robust `k`-Median** problem (`def:mainproblem`):
a finite metric space `V` of locations, a finite family `clientSets : ι → Finset V` of `m = |ι|`
client sets, and a number `k` of facilities to open (`1 ≤ k ≤ |V|`). -/
@[ext]
structure RobustKMedianInstance (V ι : Type*) [Fintype V] [MetricSpace V] [Fintype ι] where
  /-- The family of client sets `S₁, …, Sₘ ⊆ V`. -/
  clientSets : ι → Finset V
  /-- The number `k` of facilities to open. -/
  k : ℕ
  /-- At least one facility must be opened so `d(v, F) = min_{u ∈ F} d(u, v)` is defined. -/
  hk_pos : 0 < k
  /-- At most `|V|` facilities can be opened. -/
  hk_le : k ≤ Fintype.card V

namespace RobustKMedianInstance

section ClientDist

variable {V : Type*} [MetricSpace V]

/-- Distance `d(v, F) = min_{u ∈ F} d(u, v)` from a client `v` to a nonempty facility set `F`. -/
noncomputable def clientDist (v : V) (F : Finset V) (hF : F.Nonempty) : ℝ :=
  (F.image (fun u => dist v u)).min' (hF.image _)

/-- `clientDist v F hF` is nonnegative. -/
theorem clientDist_nonneg (v : V) (F : Finset V) (hF : F.Nonempty) :
    0 ≤ clientDist v F hF := by
  unfold clientDist
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp
    (Finset.min'_mem (F.image (fun u => dist v u)) (hF.image _))
  rw [← hu]
  exact dist_nonneg

/-- `clientDist v F hF` is at most `dist v u` for every `u ∈ F`. -/
theorem clientDist_le {v u : V} {F : Finset V} (hF : F.Nonempty) (hu : u ∈ F) :
    clientDist v F hF ≤ dist v u :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)

/-- `c ≤ clientDist v F hF` iff `c ≤ dist v u` for every `u ∈ F`. -/
theorem le_clientDist_iff {c : ℝ} {v : V} {F : Finset V} (hF : F.Nonempty) :
    c ≤ clientDist v F hF ↔ ∀ u ∈ F, c ≤ dist v u := by
  simp only [clientDist, Finset.le_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- If `v ∈ F`, then `clientDist v F hF = 0`. -/
theorem clientDist_eq_zero_of_mem {v : V} {F : Finset V} (hF : F.Nonempty) (hv : v ∈ F) :
    clientDist v F hF = 0 := by
  refine le_antisymm ?_ (clientDist_nonneg v F hF)
  calc clientDist v F hF ≤ dist v v := clientDist_le hF hv
    _ = 0 := dist_self v

/-- There exists a nearest facility `u ∈ F` achieving `clientDist v F hF`. -/
theorem exists_mem_dist_eq_clientDist (v : V) (F : Finset V) (hF : F.Nonempty) :
    ∃ u ∈ F, dist v u = clientDist v F hF := by
  obtain ⟨u, hu, hdist⟩ := Finset.mem_image.mp
    (Finset.min'_mem (F.image (fun u => dist v u)) (hF.image _))
  exact ⟨u, hu, hdist⟩

end ClientDist

section Objective

variable {V ι : Type*} [Fintype V] [MetricSpace V] [Fintype ι]

/-- Connection cost `∑ v ∈ S_i, d(v, F)` of a single client set `S_i` to facility set `F`. -/
noncomputable def clientSetCost (I : RobustKMedianInstance V ι) (F : Finset V)
    (hF : F.Nonempty) (i : ι) : ℝ :=
  ∑ v ∈ I.clientSets i, clientDist v F hF

/-- Formula for `clientSetCost` as a finite sum over `I.clientSets i`. -/
theorem clientSetCost_eq_sum (I : RobustKMedianInstance V ι) (F : Finset V)
    (hF : F.Nonempty) (i : ι) :
    I.clientSetCost F hF i = ∑ v ∈ I.clientSets i, clientDist v F hF := by rfl

/-- Every client set incurs nonnegative connection cost. -/
theorem clientSetCost_nonneg (I : RobustKMedianInstance V ι) (F : Finset V)
    (hF : F.Nonempty) (i : ι) :
    0 ≤ I.clientSetCost F hF i :=
  Finset.sum_nonneg fun v _ => clientDist_nonneg v F hF

/-- The Robust `k`-Median objective `max_{i ∈ ι} ∑_{v ∈ S_i} d(v, F)` (or `0` if `ι` is empty). -/
noncomputable def objective (I : RobustKMedianInstance V ι) (F : Finset V)
    (hF : F.Nonempty) : ℝ :=
  if hι : (Finset.univ : Finset ι).Nonempty then
    ((Finset.univ : Finset ι).image (I.clientSetCost F hF)).max' (hι.image _)
  else 0

/-- When `ι` is nonempty, `objective` equals the maximum client-set cost over `ι`. -/
theorem objective_eq_max' (I : RobustKMedianInstance V ι) (F : Finset V) (hF : F.Nonempty)
    (hι : (Finset.univ : Finset ι).Nonempty) :
    I.objective F hF =
      ((Finset.univ : Finset ι).image (I.clientSetCost F hF)).max' (hι.image _) := by
  unfold objective
  exact dite_eq_left hι

/-- When `ι` is empty, `objective` equals `0`. -/
theorem objective_eq_zero_of_isEmpty (I : RobustKMedianInstance V ι) (F : Finset V)
    (hF : F.Nonempty) (hι : ¬ (Finset.univ : Finset ι).Nonempty) :
    I.objective F hF = 0 := by
  unfold objective
  exact dite_eq_right hι

/-- The objective is nonnegative. -/
theorem objective_nonneg (I : RobustKMedianInstance V ι) (F : Finset V) (hF : F.Nonempty) :
    0 ≤ I.objective F hF := by
  unfold objective
  split_ifs with hι
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
      (Finset.max'_mem ((Finset.univ : Finset ι).image (I.clientSetCost F hF)) (hι.image _))
    rw [← hi]
    exact I.clientSetCost_nonneg F hF i
  · exact le_rfl

/-- Every client set's cost is bounded above by the Robust `k`-Median objective. -/
theorem clientSetCost_le_objective (I : RobustKMedianInstance V ι) (F : Finset V)
    (hF : F.Nonempty) (i : ι) :
    I.clientSetCost F hF i ≤ I.objective F hF := by
  unfold objective
  have hι : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dite_eq_left hι]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Upper bound criterion for the Robust `k`-Median objective. -/
theorem objective_le_iff {I : RobustKMedianInstance V ι} {F : Finset V} {hF : F.Nonempty}
    {c : ℝ} (hc : 0 ≤ c) :
    I.objective F hF ≤ c ↔ ∀ i : ι, I.clientSetCost F hF i ≤ c := by
  unfold objective
  split_ifs with hι
  · simp only [Finset.max'_le_iff, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
  · refine ⟨fun _ i => absurd ⟨i, Finset.mem_univ i⟩ hι, fun _ => hc⟩

/-- The finite nonempty family of feasible facility sets `F ⊆ V` of size `k`. -/
noncomputable def feasibleSets (I : RobustKMedianInstance V ι) : Finset (Finset V) :=
  (Finset.univ : Finset V).powersetCard I.k

/-- Every feasible facility set is nonempty because `0 < I.k`. -/
theorem nonempty_of_mem_feasibleSets {I : RobustKMedianInstance V ι} {F : Finset V}
    (hF : F ∈ I.feasibleSets) : F.Nonempty :=
  Finset.card_pos.mp ((Finset.mem_powersetCard.mp hF).2 ▸ I.hk_pos)

/-- Every valid instance has at least one feasible facility set. -/
theorem feasibleSets_nonempty (I : RobustKMedianInstance V ι) :
    I.feasibleSets.Nonempty := by
  obtain ⟨F, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using I.hk_le)
  exact ⟨F, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, hcard⟩⟩

/-- Objective extended to arbitrary `F : Finset V` (returning `0` on `∅`). -/
private noncomputable def objOrZero (I : RobustKMedianInstance V ι) (F : Finset V) : ℝ :=
  if hF : F.Nonempty then I.objective F hF else 0

/-- The optimal Robust `k`-Median objective value `min_{|F| = k} objective I F`. -/
noncomputable def optCost (I : RobustKMedianInstance V ι) : ℝ :=
  (I.feasibleSets.image I.objOrZero).min' (I.feasibleSets_nonempty.image _)

/-- The optimal cost is at most the objective of any feasible facility set `F`. -/
theorem optCost_le (I : RobustKMedianInstance V ι) {F : Finset V}
    (hcard : F.card = I.k) :
    I.optCost ≤ I.objective F (Finset.card_pos.mp (hcard ▸ I.hk_pos)) := by
  have hmem : F ∈ I.feasibleSets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, hcard⟩
  have hne : F.Nonempty := Finset.card_pos.mp (hcard ▸ I.hk_pos)
  have hle := Finset.min'_le (I.feasibleSets.image I.objOrZero) (I.objOrZero F)
    (Finset.mem_image_of_mem _ hmem)
  simpa [optCost, objOrZero, dite_eq_left hne] using hle

/-- Some feasible facility set attains `optCost`. -/
theorem exists_opt (I : RobustKMedianInstance V ι) :
    ∃ (F : Finset V) (hcard : F.card = I.k),
      I.objective F (Finset.card_pos.mp (hcard ▸ I.hk_pos)) = I.optCost := by
  obtain ⟨F, hF, heq⟩ := Finset.mem_image.mp
    (Finset.min'_mem (I.feasibleSets.image I.objOrZero) (I.feasibleSets_nonempty.image _))
  have hcard : F.card = I.k := (Finset.mem_powersetCard.mp hF).2
  have hne : F.Nonempty := Finset.card_pos.mp (hcard ▸ I.hk_pos)
  refine ⟨F, hcard, ?_⟩
  simpa [optCost, objOrZero, dite_eq_left hne] using heq

end Objective

end RobustKMedianInstance

/-- A metric space `V` carries a **uniform metric** (`main.tex` §2, L193) iff
`dist u v ∈ {0, 1}` for all `u, v ∈ V`. -/
def IsUniformMetric (V : Type*) [MetricSpace V] : Prop :=
  ∀ u v : V, dist u v = 0 ∨ dist u v = 1

/-- Equivalent characterization of a uniform metric: `dist u v = if u = v then 0 else 1`. -/
theorem isUniformMetric_iff (V : Type*) [MetricSpace V] [DecidableEq V] :
    IsUniformMetric V ↔ ∀ u v : V, dist u v = if u = v then 0 else 1 := by
  constructor
  · intro h u v
    split_ifs with huv
    · rw [huv, dist_self]
    · rcases h u v with h0 | h1
      · exact absurd (dist_eq_zero.mp h0) huv
      · exact h1
  · intro h u v
    rw [h u v]
    split_ifs <;> simp

/-- A metric space `V` carries a **line metric** (`main.tex` §2, L193) iff `V` embeds
isometrically into the real line `ℝ`. -/
def IsLineMetric (V : Type*) [MetricSpace V] : Prop :=
  ∃ φ : V → ℝ, ∀ u v : V, dist u v = |φ u - φ v|

/-- The discrete `0-1` metric wrapper on any type `V`. -/
structure UniformMetric (V : Type*) where
  /-- Underlying point in `V`. -/
  val : V
  deriving DecidableEq

/-- Equivalence between `UniformMetric V` and `V`. -/
def UniformMetric.equiv (V : Type*) : UniformMetric V ≃ V where
  toFun := UniformMetric.val
  invFun := UniformMetric.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance UniformMetric.instFintype {V : Type*} [Fintype V] : Fintype (UniformMetric V) :=
  Fintype.ofEquiv V (UniformMetric.equiv V).symm

/-- Canonical uniform `0-1` `MetricSpace` structure on `UniformMetric V`. -/
noncomputable instance UniformMetric.instMetricSpace {V : Type*} :
    MetricSpace (UniformMetric V) := by
  classical
  exact
    { dist := fun u v => if u = v then (0 : ℝ) else 1
      dist_self := fun x => by simp
      dist_comm := fun x y => by split_ifs with h1 h2 <;> simp_all [eq_comm]
      dist_triangle := fun x y z => by
        by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;>
          simp_all
      eq_of_dist_eq_zero := fun {x y} h => by
        by_contra hne
        simp [hne] at h }

/-- Exact formula for distance in `UniformMetric V`. -/
theorem UniformMetric.dist_eq {V : Type*} [DecidableEq V] (u v : UniformMetric V) :
    dist u v = if u = v then (0 : ℝ) else 1 := by
  dsimp only [dist, UniformMetric.instMetricSpace]
  split_ifs <;> rfl

/-- `UniformMetric V` satisfies `IsUniformMetric`. -/
theorem UniformMetric.isUniformMetric (V : Type*) : IsUniformMetric (UniformMetric V) := by
  classical
  intro u v
  rw [UniformMetric.dist_eq]
  split_ifs <;> simp

/-- Metric space on `V` induced by an injective embedding `φ : V → ℝ` into the real line. -/
structure LineMetric {V : Type*} (φ : V → ℝ) (hφ : Function.Injective φ) where
  /-- Underlying point in `V`. -/
  val : V

/-- Equivalence between `LineMetric φ hφ` and `V`. -/
def LineMetric.equiv {V : Type*} (φ : V → ℝ) (hφ : Function.Injective φ) :
    LineMetric φ hφ ≃ V where
  toFun := LineMetric.val
  invFun := LineMetric.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance LineMetric.instFintype {V : Type*} [Fintype V]
    (φ : V → ℝ) (hφ : Function.Injective φ) : Fintype (LineMetric φ hφ) :=
  Fintype.ofEquiv V (LineMetric.equiv φ hφ).symm

instance LineMetric.instDecidableEq {V : Type*} [DecidableEq V]
    (φ : V → ℝ) (hφ : Function.Injective φ) : DecidableEq (LineMetric φ hφ) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨fun h => by cases a; cases b; simpa using h,
    fun h => congrArg LineMetric.val h⟩

/-- Canonical `MetricSpace` structure on `LineMetric φ hφ` pulled back from `ℝ`. -/
noncomputable instance LineMetric.instMetricSpace {V : Type*}
    (φ : V → ℝ) (hφ : Function.Injective φ) : MetricSpace (LineMetric φ hφ) :=
  MetricSpace.induced (fun x : LineMetric φ hφ => φ x.val) (fun a b h => by
    cases a; cases b; congr; exact hφ h) inferInstance

/-- Exact distance formula in `LineMetric φ hφ`. -/
theorem LineMetric.dist_eq {V : Type*} {φ : V → ℝ} {hφ : Function.Injective φ}
    (u v : LineMetric φ hφ) :
    dist u v = |φ u.val - φ v.val| :=
  Real.dist_eq (φ u.val) (φ v.val)

/-- `LineMetric φ hφ` satisfies `IsLineMetric`. -/
theorem LineMetric.isLineMetric {V : Type*} (φ : V → ℝ) (hφ : Function.Injective φ) :
    IsLineMetric (LineMetric φ hφ) :=
  ⟨fun x => φ x.val, fun u v => LineMetric.dist_eq u v⟩

/-! ### Definition 2: r-Hypergraph Label Cover -/

/-- An instance `(G, π, r)` of **`r`-Hypergraph Label Cover** (`def:labelcover`):
an `r`-partite hypergraph with vertex parts `V j` (`j : Fin r`), edge index type `E`,
incidences `edgeVertex h j ∈ V j` (one vertex per part), label sets `L j`, a common color set `C`,
and projections `proj h j : L j → C`. -/
structure HypergraphLabelCover (r : ℕ) where
  /-- Vertex set of part `j ∈ Fin r`. -/
  V : Fin r → Type*
  /-- Finiteness of each vertex part. -/
  [finV : ∀ j, Fintype (V j)]
  /-- Decidable equality on each vertex part. -/
  [decV : ∀ j, DecidableEq (V j)]
  /-- Hyperedge index type. -/
  E : Type*
  /-- Finiteness of the hyperedge set. -/
  [finE : Fintype E]
  /-- Decidable equality on hyperedges. -/
  [decE : DecidableEq E]
  /-- The unique vertex of hyperedge `h` in part `j`. -/
  edgeVertex : E → ∀ j : Fin r, V j
  /-- Label set `L_j` associated with part `j`. -/
  L : Fin r → Type*
  /-- Finiteness of each label set. -/
  [finL : ∀ j, Fintype (L j)]
  /-- Decidable equality on each label set. -/
  [decL : ∀ j, DecidableEq (L j)]
  /-- Common color set `C`. -/
  C : Type*
  /-- Finiteness of the color set. -/
  [finC : Fintype C]
  /-- Decidable equality on colors. -/
  [decC : DecidableEq C]
  /-- Projection map `π_h^j : L_j → C`. -/
  proj : E → ∀ j : Fin r, L j → C

namespace HypergraphLabelCover

variable {r : ℕ} (H : HypergraphLabelCover r)

instance instFintypeV (j : Fin r) : Fintype (H.V j) := H.finV j
instance instDecidableEqV (j : Fin r) : DecidableEq (H.V j) := H.decV j
instance instFintypeE : Fintype H.E := H.finE
instance instDecidableEqE : DecidableEq H.E := H.decE
instance instFintypeL (j : Fin r) : Fintype (H.L j) := H.finL j
instance instDecidableEqL (j : Fin r) : DecidableEq (H.L j) := H.decL j
instance instFintypeC : Fintype H.C := H.finC
instance instDecidableEqC : DecidableEq H.C := H.decC

/-- Total vertex type `V = ⨆ j, V_j` of an `r`-Hypergraph Label Cover instance. -/
abbrev Vertex : Type _ := Σ j : Fin r, H.V j

/-- A labeling `σ` assigns a label `σ j v ∈ L_j` to every vertex `v ∈ V_j`. -/
abbrev Labeling : Type _ := ∀ j : Fin r, H.V j → H.L j

/-- An edge `h` is **strongly satisfied** under `σ` iff all `r` vertices of `h` project to the
same color in `C`. -/
def StronglySatisfies (σ : H.Labeling) (h : H.E) : Prop :=
  ∀ j j' : Fin r, H.proj h j (σ j (H.edgeVertex h j)) = H.proj h j' (σ j' (H.edgeVertex h j'))

/-- Characterization of `StronglySatisfies`. -/
theorem stronglySatisfies_iff (σ : H.Labeling) (h : H.E) :
    H.StronglySatisfies σ h ↔
      ∀ j j' : Fin r,
        H.proj h j (σ j (H.edgeVertex h j)) = H.proj h j' (σ j' (H.edgeVertex h j')) := by
  rfl

/-- An edge `h` is **weakly satisfied** under `σ` iff some pair of distinct parts `j ≠ j'`
project to the same color in `C`. -/
def WeaklySatisfies (σ : H.Labeling) (h : H.E) : Prop :=
  ∃ j j' : Fin r, j ≠ j' ∧
    H.proj h j (σ j (H.edgeVertex h j)) = H.proj h j' (σ j' (H.edgeVertex h j'))

/-- Characterization of `WeaklySatisfies`. -/
theorem weaklySatisfies_iff (σ : H.Labeling) (h : H.E) :
    H.WeaklySatisfies σ h ↔
      ∃ j j' : Fin r, j ≠ j' ∧
        H.proj h j (σ j (H.edgeVertex h j)) = H.proj h j' (σ j' (H.edgeVertex h j')) := by
  rfl

/-- A labeling strongly satisfies the entire instance if it strongly satisfies every hyperedge. -/
def StronglySatisfiesAll (σ : H.Labeling) : Prop :=
  ∀ h : H.E, H.StronglySatisfies σ h

/-- Characterization of `StronglySatisfiesAll`. -/
theorem stronglySatisfiesAll_iff (σ : H.Labeling) :
    H.StronglySatisfiesAll σ ↔ ∀ h : H.E, H.StronglySatisfies σ h := by
  rfl

/-- Number of hyperedges weakly satisfied by a labeling `σ`. -/
noncomputable def weaklySatisfiedCount (σ : H.Labeling) : ℕ := by
  classical
  exact (Finset.univ.filter (fun h : H.E => H.WeaklySatisfies σ h)).card

/-- Formula for `weaklySatisfiedCount` as filtered cardinality. -/
theorem weaklySatisfiedCount_eq (σ : H.Labeling) [DecidablePred (H.WeaklySatisfies σ)] :
    H.weaklySatisfiedCount σ =
      (Finset.univ.filter (fun h : H.E => H.WeaklySatisfies σ h)).card := by
  classical
  unfold weaklySatisfiedCount
  congr 1
  ext h
  simp

/-- Fraction of hyperedges weakly satisfied by a labeling `σ`. -/
noncomputable def weaklySatisfiedFrac (σ : H.Labeling) : ℝ :=
  (H.weaklySatisfiedCount σ : ℝ) / (Fintype.card H.E : ℝ)

/-- Formula for `weaklySatisfiedFrac`. -/
theorem weaklySatisfiedFrac_eq (σ : H.Labeling) :
    H.weaklySatisfiedFrac σ = (H.weaklySatisfiedCount σ : ℝ) / (Fintype.card H.E : ℝ) := by
  rfl

/-- Degree of vertex `(j, v)` in the hypergraph: number of hyperedges `h` with
`edgeVertex h j = v`. -/
def vertexDegree (v : H.Vertex) : ℕ :=
  (Finset.univ.filter (fun h : H.E => H.edgeVertex h v.1 = v.2)).card

/-- Formula for `vertexDegree`. -/
theorem vertexDegree_eq (v : H.Vertex) :
    H.vertexDegree v = (Finset.univ.filter (fun h : H.E => H.edgeVertex h v.1 = v.2)).card := by
  rfl

/-- Regularity conditions of Theorem 3 (`th:labelcover`): all parts have equal size and all
vertices share a common degree `d₀`. -/
structure IsRegular (d₀ : ℕ) : Prop where
  /-- All vertex parts have equal cardinality. -/
  part_card_eq : ∀ j j' : Fin r, Fintype.card (H.V j) = Fintype.card (H.V j')
  /-- Every vertex has degree exactly `d₀`. -/
  degree_eq : ∀ v : H.Vertex, H.vertexDegree v = d₀

/-- Sum of vertex degrees across all vertices equals `r * |E|`. -/
theorem sum_vertexDegree : ∑ v : H.Vertex, H.vertexDegree v = r * Fintype.card H.E := by
  unfold vertexDegree
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hedge : ∀ h : H.E,
      (∑ v : H.Vertex, if H.edgeVertex h v.1 = v.2 then 1 else 0) = r := by
    intro h
    rw [Fintype.sum_sigma]
    have hpart : ∀ j : Fin r,
        (∑ u : H.V j, if H.edgeVertex h j = u then (1 : ℕ) else 0) = 1 := by
      intro j
      simp
    simp [hpart]
  simp [hedge, Nat.mul_comm]

/-- In a `d₀`-regular `r`-Hypergraph Label Cover instance, `|V| * d₀ = r * |E|`. -/
theorem card_vertex_mul_degree_of_isRegular {d₀ : ℕ} (hreg : H.IsRegular d₀) :
    Fintype.card H.Vertex * d₀ = r * Fintype.card H.E := by
  have hsum := H.sum_vertexDegree
  have hconst : ∑ v : H.Vertex, H.vertexDegree v = Fintype.card H.Vertex * d₀ := by
    rw [Finset.sum_congr rfl fun v _ => hreg.degree_eq v, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  omega

end HypergraphLabelCover

/-! ### Definition 4: Partition System -/

/-- An **`(r, C)`-partition system** (`def:partition`) on ground set `Z`:
for each color `c ∈ C`, a partition `p_c = (A_c^1, …, A_c^r)` of `Z` encoded by `part z c : Fin r`,
satisfying the `r`-intersecting property that every choice of `≤ r` distinct colors and target
part indices has a common element in `Z`. -/
@[ext]
structure PartitionSystem (r : ℕ) (C Z : Type*) where
  /-- Assignment of each ground element `z ∈ Z` to its part `j ∈ Fin r` in partition `p_c`. -/
  part : Z → C → Fin r
  /-- Every `S ⊆ C` of size at most `r` and target parts `j : C → Fin r` have a common element
  in `⋂_{c ∈ S} A_c^{j c}`. -/
  rIntersecting : ∀ (S : Finset C) (_hS : S.card ≤ r) (j : C → Fin r),
    ∃ z : Z, ∀ c ∈ S, part z c = j c

namespace PartitionSystem

variable {r : ℕ} {C Z : Type*}

/-- The `j`-th subset `A_c^j = {z ∈ Z | part z c = j}` of partition `p_c`. -/
def block (P : PartitionSystem r C Z) (c : C) (j : Fin r) : Set Z :=
  {z : Z | P.part z c = j}

/-- Membership characterization of `block`. -/
@[simp]
theorem mem_block_iff (P : PartitionSystem r C Z) (c : C) (j : Fin r) (z : Z) :
    z ∈ P.block c j ↔ P.part z c = j := Iff.rfl

/-- Partition property (1a): `⋃_{j : Fin r} A_c^j = Set.univ`. -/
theorem iUnion_block (P : PartitionSystem r C Z) (c : C) :
    ⋃ j : Fin r, P.block c j = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, mem_block_iff, Set.mem_univ, iff_true]
  exact ⟨P.part z c, rfl⟩

/-- Partition property (1b): `A_c^j ∩ A_c^{j'} = ∅` for `j ≠ j'`. -/
theorem disjoint_block (P : PartitionSystem r C Z) (c : C) {j j' : Fin r} (h : j ≠ j') :
    Disjoint (P.block c j) (P.block c j') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  exact h (hz.symm.trans hz')

/-- In particular, every block `A_c^j` is nonempty whenever `1 ≤ r` (`main.tex` L226). -/
theorem block_nonempty (P : PartitionSystem r C Z) (hr : 1 ≤ r) (c : C) (j : Fin r) :
    (P.block c j).Nonempty := by
  obtain ⟨z, hz⟩ := P.rIntersecting {c} (by simpa using hr) (fun _ => j)
  exact ⟨z, hz c (Finset.mem_singleton_self c)⟩

/-- Equivalence between exact-size-`r` intersecting and at-most-size-`r` intersecting when
`r ≤ |C|`. -/
theorem rIntersecting_iff_card_eq [Fintype C] (hrC : r ≤ Fintype.card C)
    (part : Z → C → Fin r) :
    (∀ (S : Finset C), S.card ≤ r → ∀ (j : C → Fin r), ∃ z : Z, ∀ c ∈ S, part z c = j c) ↔
      (∀ (S : Finset C), S.card = r → ∀ (j : C → Fin r), ∃ z : Z, ∀ c ∈ S, part z c = j c) := by
  classical
  refine ⟨fun h S hS j => h S hS.le j, fun h S hS j => ?_⟩
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS hrC
  obtain ⟨z, hz⟩ := h T hTcard j
  exact ⟨z, fun c hc => hz c (hST hc)⟩

end PartitionSystem

/-! ### Definition 6: Minimum Congestion Set Packing (MCSP) -/

/-- An abstract instance `(U, X, t)` of **Minimum Congestion Set Packing (MCSP)**
(`def:newproblem`): a finite universe `U`, an indexed finite family `sets : ι → Finset U` of
subsets of `U`, and a target count `t ≤ |ι|`. -/
@[ext]
structure MCSPInstance (U ι : Type*) [Fintype U] [Fintype ι] where
  /-- The collection `X` of subsets of `U`, indexed by `ι`. -/
  sets : ι → Finset U
  /-- Target number `t` of sets to choose. -/
  t : ℕ
  /-- Feasibility bound `t ≤ |X|`. -/
  ht : t ≤ Fintype.card ι

namespace MCSPInstance

variable {U ι : Type*} [Fintype U] [Fintype ι]

/-- Covering condition `⋃_{X ∈ X} X = U` from Definition 6 (`def:newproblem`). -/
def IsCovering (M : MCSPInstance U ι) : Prop :=
  ∀ e : U, ∃ i : ι, e ∈ M.sets i

/-- Characterization of `IsCovering`. -/
theorem isCovering_iff (M : MCSPInstance U ι) :
    M.IsCovering ↔ ∀ e : U, ∃ i : ι, e ∈ M.sets i := Iff.rfl

/-- Congestion `Cong(e, X') = |{X ∈ X' : e ∈ X}|` of element `e ∈ U` under selection `X'`. -/
noncomputable def congestionAt (M : MCSPInstance U ι) (X' : Finset ι) (e : U) : ℕ := by
  classical
  exact (X'.filter (fun i => e ∈ M.sets i)).card

/-- Formula for `congestionAt` as filtered cardinality. -/
theorem congestionAt_eq_card_filter [DecidableEq U] (M : MCSPInstance U ι)
    (X' : Finset ι) (e : U) :
    M.congestionAt X' e = (X'.filter (fun i => e ∈ M.sets i)).card := by
  classical
  unfold congestionAt
  congr 1
  ext i
  simp

/-- Congestion `Cong(X') = max_{e ∈ U} Cong(e, X')` of a selection `X'`. -/
noncomputable def congestion (M : MCSPInstance U ι) (X' : Finset ι) : ℕ :=
  (Finset.univ : Finset U).sup (M.congestionAt X')

/-- Formula for `congestion` as `Finset.sup`. -/
theorem congestion_eq_sup (M : MCSPInstance U ι) (X' : Finset ι) :
    M.congestion X' = (Finset.univ : Finset U).sup (M.congestionAt X') := by rfl

/-- Congestion of each element is bounded above by the solution congestion. -/
theorem congestionAt_le_congestion (M : MCSPInstance U ι) (X' : Finset ι) (e : U) :
    M.congestionAt X' e ≤ M.congestion X' :=
  Finset.le_sup (f := M.congestionAt X') (Finset.mem_univ e)

/-- Characterization of `M.congestion X' ≤ c`. -/
theorem congestion_le_iff (M : MCSPInstance U ι) (X' : Finset ι) (c : ℕ) :
    M.congestion X' ≤ c ↔ ∀ e : U, M.congestionAt X' e ≤ c := by
  simp [congestion]

/-- Characterization of `c ≤ M.congestion X'` when `0 < c`. -/
theorem le_congestion_iff_exists {M : MCSPInstance U ι} {X' : Finset ι} {c : ℕ} (hc : 0 < c) :
    c ≤ M.congestion X' ↔ ∃ e : U, c ≤ M.congestionAt X' e := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hlt : M.congestion X' ≤ c - 1 :=
      (M.congestion_le_iff X' (c - 1)).mpr fun e => Nat.le_sub_one_of_lt (hnone e)
    omega
  · rintro ⟨e, he⟩
    exact he.trans (M.congestionAt_le_congestion X' e)

/-- The finite nonempty family of feasible selections `X' ⊆ ι` of size `t`. -/
noncomputable def feasibleSelections (M : MCSPInstance U ι) : Finset (Finset ι) :=
  (Finset.univ : Finset ι).powersetCard M.t

/-- Every MCSP instance admits at least one feasible selection. -/
theorem feasibleSelections_nonempty (M : MCSPInstance U ι) :
    M.feasibleSelections.Nonempty := by
  obtain ⟨X', _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (by simpa using M.ht)
  exact ⟨X', Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X', hcard⟩⟩

/-- Optimal congestion `min_{|X'| = t} Cong(X')`. -/
noncomputable def optCongestion (M : MCSPInstance U ι) : ℕ :=
  (M.feasibleSelections.image M.congestion).min' (M.feasibleSelections_nonempty.image _)

/-- `optCongestion` is at most the congestion of every feasible selection. -/
theorem optCongestion_le (M : MCSPInstance U ι) {X' : Finset ι} (hcard : X'.card = M.t) :
    M.optCongestion ≤ M.congestion X' :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X', hcard⟩))

/-- Some feasible selection attains `optCongestion`. -/
theorem exists_opt (M : MCSPInstance U ι) :
    ∃ X' : Finset ι, X'.card = M.t ∧ M.congestion X' = M.optCongestion := by
  obtain ⟨X', hX', heq⟩ := Finset.mem_image.mp
    (Finset.min'_mem (M.feasibleSelections.image M.congestion)
      (M.feasibleSelections_nonempty.image _))
  exact ⟨X', (Finset.mem_powersetCard.mp hX').2, heq⟩

end MCSPInstance

/-! ### Executable Encoded Optimization Instances and `MinOptProblem` Views -/

/-- Executable encoded **Minimum Congestion Set Packing** instance `(U, X, t)` with universe
`{0, …, univSize - 1}` and sets given as lists of natural numbers. -/
@[ext]
structure MCSPInst where
  /-- Size `m` of the universe `U = {0, …, m - 1}`. -/
  univSize : ℕ
  /-- Collection of subsets `X_i ⊆ U`. -/
  sets : List (List ℕ)
  /-- Target number `t` of sets to select. -/
  t : ℕ
  deriving DecidableEq

/-- Framed binary Turing-machine encoding of `MCSPInst`. -/
def encMCSPInst : MCSPInst ↪ List Bool where
  toFun M := encPair encNat (encPair (encList (encList encNat)) encNat) (M.univSize, M.sets, M.t)
  inj' a b h := by
    have h' := (encPair encNat (encPair (encList (encList encNat)) encNat)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    rfl

/-- Evaluation formula for `encMCSPInst`. -/
theorem encMCSPInst_apply (M : MCSPInst) :
    encMCSPInst M =
      encPair encNat (encPair (encList (encList encNat)) encNat) (M.univSize, M.sets, M.t) := by rfl

namespace MCSPInst

/-- Validity predicate for an encoded MCSP instance: `t ≤ |X|`, each set is duplicate-free with
elements in `{0, …, univSize - 1}`, and `⋃ X = U`. -/
structure IsValid (M : MCSPInst) : Prop where
  /-- Target selection count does not exceed the number of sets. -/
  ht : M.t ≤ M.sets.length
  /-- Every candidate set is duplicate-free. -/
  nodup : ∀ X ∈ M.sets, X.Nodup
  /-- Every element in every candidate set belongs to `{0, …, univSize - 1}`. -/
  mem_lt : ∀ X ∈ M.sets, ∀ e ∈ X, e < M.univSize
  /-- Covering property `⋃ X = U`. -/
  covering : ∀ e < M.univSize, ∃ X ∈ M.sets, e ∈ X

/-- A feasible solution is a duplicate-free list `I` of `t` distinct valid set indices. -/
structure Feasible (M : MCSPInst) (I : List ℕ) : Prop where
  /-- Selected indices are distinct. -/
  nodup : I.Nodup
  /-- Exactly `t` indices are selected. -/
  length_eq : I.length = M.t
  /-- Every selected index is in range `< sets.length`. -/
  mem_lt : ∀ i ∈ I, i < M.sets.length

/-- Congestion of element `e` under index list `I`. -/
def congestionAt (M : MCSPInst) (I : List ℕ) (e : ℕ) : ℕ :=
  I.countP (fun i => decide (e ∈ M.sets.getD i []))

/-- Formula for `MCSPInst.congestionAt`. -/
theorem congestionAt_eq_countP (M : MCSPInst) (I : List ℕ) (e : ℕ) :
    M.congestionAt I e = I.countP (fun i => decide (e ∈ M.sets.getD i [])) := by rfl

/-- Maximum congestion over `e ∈ {0, …, M.univSize - 1}`. -/
def congestion (M : MCSPInst) (I : List ℕ) : ℕ :=
  ((List.range M.univSize).map (M.congestionAt I)).foldl max 0

/-- Formula for `MCSPInst.congestion`. -/
theorem congestion_eq_foldl (M : MCSPInst) (I : List ℕ) :
    M.congestion I = ((List.range M.univSize).map (M.congestionAt I)).foldl max 0 := by rfl

/-- Helper: `foldl max init l` is `max init (sup l)`. -/
theorem foldl_max_eq (l : List ℕ) (init : ℕ) :
    l.foldl max init = max init (l.toFinset.sup id) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih, List.toFinset_cons, Finset.sup_insert, id_eq, max_assoc]

/-- Exact characterization of `M.congestion I` as a `Finset.sup` over `Fin M.univSize`. -/
theorem congestion_eq_sup (M : MCSPInst) (I : List ℕ) :
    M.congestion I =
      (Finset.univ : Finset (Fin M.univSize)).sup (fun e => M.congestionAt I e.1) := by
  unfold congestion
  rw [foldl_max_eq, Nat.zero_max]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun x hx => ?_
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact Finset.le_sup (f := fun e : Fin M.univSize => M.congestionAt I e.1)
      (Finset.mem_univ ⟨e, List.mem_range.mp he⟩)
  · refine Finset.sup_le fun e _ => ?_
    exact Finset.le_sup (f := id) (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨e.1, List.mem_range.mpr e.2, rfl⟩))

/-- Convert a valid `MCSPInst` to an abstract `MCSPInstance`. -/
def toAbstract (M : MCSPInst) (hM : M.t ≤ M.sets.length) :
    MCSPInstance (Fin M.univSize) (Fin M.sets.length) where
  sets i := Finset.univ.filter fun e : Fin M.univSize => e.1 ∈ M.sets[i.1]
  t := M.t
  ht := by simpa using hM

/-- The target parameter `t` of `M.toAbstract hM` equals `M.t`. -/
@[simp]
theorem toAbstract_t (M : MCSPInst) (hM : M.t ≤ M.sets.length) :
    (M.toAbstract hM).t = M.t := by
  rfl

/-- Convert a feasible index list `I` to a `Finset (Fin M.sets.length)` of the same cardinality. -/
def toFinsetSel (M : MCSPInst) (I : List ℕ) : Finset (Fin M.sets.length) :=
  Finset.univ.filter fun i : Fin M.sets.length => i.1 ∈ I

/-- Cardinality of `toFinsetSel` equals `I.length` for feasible `I`. -/
theorem card_toFinsetSel {M : MCSPInst} {I : List ℕ} (hI : M.Feasible I) :
    (M.toFinsetSel I).card = M.t := by
  have hmap : (M.toFinsetSel I).image Fin.val = I.toFinset := by
    ext x
    simp only [toFinsetSel, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨⟨x, hI.mem_lt x hx⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hmap,
    List.toFinset_card_of_nodup hI.nodup, hI.length_eq]

/-- Element congestion matches between `MCSPInst` and its abstract `MCSPInstance`. -/
theorem congestionAt_eq_abstract {M : MCSPInst} (hM : M.t ≤ M.sets.length) {I : List ℕ}
    (hI : M.Feasible I) (e : Fin M.univSize) :
    M.congestionAt I e.1 = (M.toAbstract hM).congestionAt (M.toFinsetSel I) e := by
  classical
  unfold congestionAt MCSPInstance.congestionAt toAbstract toFinsetSel
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hI.nodup.filter _)]
  have hmap : ((Finset.univ.filter fun i : Fin M.sets.length => i.1 ∈ I).filter
      fun i => e ∈ Finset.univ.filter fun e' : Fin M.univSize => e'.1 ∈ M.sets[i.1]).image
      Fin.val = (I.filter fun i => decide (e.1 ∈ M.sets.getD i [])).toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨hmem, he⟩, rfl⟩
      exact ⟨hmem, by rwa [List.getD_eq_getElem _ _ hi]⟩
    · rintro ⟨hmem, he⟩
      have hx : x < M.sets.length := hI.mem_lt x hmem
      refine ⟨⟨x, hx⟩, ⟨hmem, ?_⟩, rfl⟩
      rwa [List.getD_eq_getElem _ _ hx] at he
  rw [← hmap, Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext i
  simp

/-- Solution congestion matches between `MCSPInst` and its abstract `MCSPInstance`. -/
theorem congestion_eq_abstract {M : MCSPInst} (hM : M.t ≤ M.sets.length) {I : List ℕ}
    (hI : M.Feasible I) :
    M.congestion I = (M.toAbstract hM).congestion (M.toFinsetSel I) := by
  rw [congestion_eq_sup, MCSPInstance.congestion]
  exact Finset.sup_congr rfl fun e _ => congestionAt_eq_abstract hM hI e

/-- Optimal congestion of an encoded `MCSPInst` (or `0` if invalid). -/
noncomputable def opt (M : MCSPInst) : ℕ :=
  if hM : M.t ≤ M.sets.length then (M.toAbstract hM).optCongestion else 0

/-- Every feasible index list has congestion at least `M.opt`. -/
theorem opt_le {M : MCSPInst} (hM : M.t ≤ M.sets.length) {I : List ℕ} (hI : M.Feasible I) :
    M.opt ≤ M.congestion I := by
  rw [opt, dite_eq_left hM, congestion_eq_abstract hM hI]
  exact (M.toAbstract hM).optCongestion_le (card_toFinsetSel hI)

/-- Every valid `MCSPInst` admits a feasible index list achieving `M.opt`. -/
theorem exists_opt {M : MCSPInst} (hM : M.t ≤ M.sets.length) :
    ∃ I : List ℕ, M.Feasible I ∧ M.congestion I = M.opt := by
  obtain ⟨X', hcard, hcong⟩ := (M.toAbstract hM).exists_opt
  let I := (X'.image Fin.val).toList
  have hI : M.Feasible I := by
    refine ⟨Finset.nodup_toList _, ?_, ?_⟩
    · rw [Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective, hcard,
        toAbstract_t]
    · intro i hi
      rw [Finset.mem_toList] at hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      exact j.isLt
  have hsel : M.toFinsetSel I = X' := by
    ext j
    simp only [toFinsetSel, Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_toList,
      Finset.mem_image]
    exact ⟨fun ⟨k, hk, hkj⟩ => (Fin.ext hkj) ▸ hk, fun hj => ⟨j, hj, rfl⟩⟩
  refine ⟨I, hI, ?_⟩
  rw [congestion_eq_abstract hM hI, hsel, hcong, opt, dite_eq_left hM]

end MCSPInst

/-- `MinOptProblem` view of encoded Minimum Congestion Set Packing (`def:newproblem`). -/
@[expose] noncomputable def minMCSP : MinOptProblem MCSPInst (List ℕ) where
  IsValid := MCSPInst.IsValid
  Feasible := MCSPInst.Feasible
  cost M I := (M.congestion I : ℝ)
  opt M := (M.opt : ℝ)
  opt_le M I hM hI := by exact_mod_cast M.opt_le hM.ht hI
  exists_opt M hM := by
    obtain ⟨I, hI, hopt⟩ := M.exists_opt hM.ht
    exact ⟨I, hI, by exact_mod_cast hopt⟩

/-- Executable encoded **Robust `k`-Median** instance `(V, S, d, k)` over a finite rational metric
space on `{0, …, numLocs - 1}`. -/
@[ext]
structure RobustKMedianInst where
  /-- Number of locations `|V|`. -/
  numLocs : ℕ
  /-- Client sets `S₁, …, Sₘ`, each a duplicate-free list of location indices `< numLocs`. -/
  clientSets : List (List ℕ)
  /-- Rational distance matrix `dist[u][v]`. -/
  dist : List (List ℚ)
  /-- Number `k` of facilities to open. -/
  k : ℕ
  deriving DecidableEq

/-- Framed binary Turing-machine encoding of `RobustKMedianInst`. -/
def encRobustKMedianInst : RobustKMedianInst ↪ List Bool where
  toFun I := encPair encNat
    (encPair (encList (encList encNat)) (encPair (encList (encList encRat)) encNat))
    (I.numLocs, I.clientSets, I.dist, I.k)
  inj' a b h := by
    have h' := (encPair encNat (encPair (encList (encList encNat))
      (encPair (encList (encList encRat)) encNat))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    rfl

/-- Evaluation formula for `encRobustKMedianInst`. -/
theorem encRobustKMedianInst_apply (I : RobustKMedianInst) :
    encRobustKMedianInst I = encPair encNat
      (encPair (encList (encList encNat)) (encPair (encList (encList encRat)) encNat))
      (I.numLocs, I.clientSets, I.dist, I.k) := by rfl

namespace RobustKMedianInst

/-- Lookup distance `dist[u][v]` (defaulting to `0` out of bounds). -/
def distAt (I : RobustKMedianInst) (u v : ℕ) : ℚ :=
  (I.dist.getD u []).getD v 0

/-- Formula for `RobustKMedianInst.distAt`. -/
theorem distAt_eq (I : RobustKMedianInst) (u v : ℕ) :
    I.distAt u v = (I.dist.getD u []).getD v 0 := by rfl

/-- Full metric-space and structural validity of an encoded Robust `k`-Median instance. -/
structure IsValidMetric (I : RobustKMedianInst) : Prop where
  /-- Location set is nonempty. -/
  numLocs_pos : 0 < I.numLocs
  /-- At least one facility is opened. -/
  k_pos : 0 < I.k
  /-- At most `|V|` facilities are opened. -/
  k_le : I.k ≤ I.numLocs
  /-- Distance matrix has `numLocs` rows. -/
  dist_length : I.dist.length = I.numLocs
  /-- Every row of `dist` has length `numLocs`. -/
  row_length : ∀ u < I.numLocs, (I.dist.getD u []).length = I.numLocs
  /-- Zero self-distance. -/
  dist_self : ∀ u < I.numLocs, I.distAt u u = 0
  /-- Indiscernibles identity. -/
  eq_of_dist_zero : ∀ u < I.numLocs, ∀ v < I.numLocs, I.distAt u v = 0 → u = v
  /-- Symmetry. -/
  dist_comm : ∀ u < I.numLocs, ∀ v < I.numLocs, I.distAt u v = I.distAt v u
  /-- Nonnegativity. -/
  dist_nonneg : ∀ u < I.numLocs, ∀ v < I.numLocs, 0 ≤ I.distAt u v
  /-- Triangle inequality. -/
  dist_triangle : ∀ u < I.numLocs, ∀ v < I.numLocs, ∀ w < I.numLocs,
    I.distAt u w ≤ I.distAt u v + I.distAt v w
  /-- Every client set is duplicate-free. -/
  client_nodup : ∀ S ∈ I.clientSets, S.Nodup
  /-- Every client in every client set is a valid location index `< numLocs`. -/
  client_lt : ∀ S ∈ I.clientSets, ∀ v ∈ S, v < I.numLocs

/-- Validity predicate for a **uniform-metric** encoded Robust `k`-Median instance. -/
structure IsUniformInst (I : RobustKMedianInst) : Prop where
  /-- Valid finite rational metric space. -/
  valid : I.IsValidMetric
  /-- Distance is `0` on the diagonal and `1` off the diagonal. -/
  uniform : ∀ u < I.numLocs, ∀ v < I.numLocs, I.distAt u v = if u = v then 0 else 1

/-- Validity predicate for a **line-metric** encoded Robust `k`-Median instance:
the metric embeds isometrically into `ℝ`. -/
structure IsLineInst (I : RobustKMedianInst) : Prop where
  /-- Valid finite rational metric space. -/
  valid : I.IsValidMetric
  /-- Isometric embedding into the real line `ℝ`. -/
  embeds : ∃ φ : Fin I.numLocs → ℝ,
    ∀ u v : Fin I.numLocs, (I.distAt u.1 v.1 : ℝ) = |φ u - φ v|

/-- Genuine Mathlib `MetricSpace` induced on `Fin I.numLocs` by a valid encoded distance matrix. -/
@[instance_reducible]
noncomputable def toMetricSpace {I : RobustKMedianInst} (hI : I.IsValidMetric) :
    MetricSpace (Fin I.numLocs) where
  dist u v := (I.distAt u.1 v.1 : ℝ)
  dist_self u := by exact_mod_cast hI.dist_self u.1 u.2
  dist_comm u v := by exact_mod_cast hI.dist_comm u.1 u.2 v.1 v.2
  dist_triangle u v w := by exact_mod_cast hI.dist_triangle u.1 u.2 v.1 v.2 w.1 w.2
  eq_of_dist_eq_zero {u v} h := Fin.ext (hI.eq_of_dist_zero u.1 u.2 v.1 v.2 (by exact_mod_cast h))

/-- A feasible facility set is a duplicate-free list of `k` distinct locations `< numLocs`. -/
structure Feasible (I : RobustKMedianInst) (F : List ℕ) : Prop where
  /-- Selected facilities are distinct. -/
  nodup : F.Nodup
  /-- Exactly `k` facilities are opened. -/
  length_eq : F.length = I.k
  /-- Every facility is a valid location index `< numLocs`. -/
  mem_lt : ∀ u ∈ F, u < I.numLocs

/-- Distance from client `v` to facility list `F` (minimum over `u ∈ F`, or `0` if `F = []`). -/
def clientDist (I : RobustKMedianInst) (F : List ℕ) (v : ℕ) : ℚ :=
  match F with
  | [] => 0
  | u :: rest => rest.foldl (fun acc w => min acc (I.distAt v w)) (I.distAt v u)

/-- Helper: `foldl min` over a list bounds `init` and all mapped elements. -/
theorem foldl_min_le {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ) :
    l.foldl (fun acc w => min acc (f w)) init ≤ init ∧
      ∀ w ∈ l, l.foldl (fun acc x => min acc (f x)) init ≤ f w := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih (min init (f a))
    refine ⟨h1.trans (min_le_left _ _), fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h1.trans (min_le_right _ _)
    · exact h2 w hw

/-- Helper: lower bound on `foldl min`. -/
theorem le_foldl_min {α : Type*} (f : α → ℚ) (l : List α) (init c : ℚ)
    (hinit : c ≤ init) (hl : ∀ w ∈ l, c ≤ f w) :
    c ≤ l.foldl (fun acc w => min acc (f w)) init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    exact ih (min init (f a)) (le_min hinit (hl a (List.mem_cons_self ..)))
      (fun w hw => hl w (List.mem_cons_of_mem _ hw))

/-- Helper: `foldl min` attains its value at `init` or some element of `l`. -/
theorem foldl_min_eq_or_exists {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ) :
    l.foldl (fun acc w => min acc (f w)) init = init ∨
      ∃ w ∈ l, l.foldl (fun acc x => min acc (f x)) init = f w := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    rcases ih (min init (f a)) with h | ⟨w, hw, h⟩
    · rw [List.foldl_cons, h]
      rcases min_choice init (f a) with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨a, List.mem_cons_self .., hm⟩
    · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩

/-- For nonempty `F`, `I.clientDist F v ≤ I.distAt v u` for every `u ∈ F`. -/
theorem clientDist_le {I : RobustKMedianInst} {F : List ℕ} {v u : ℕ} (hu : u ∈ F) :
    I.clientDist F v ≤ I.distAt v u := by
  cases F with
  | nil => simp at hu
  | cons a rest =>
    unfold clientDist
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (foldl_min_le (I.distAt v) rest (I.distAt v u)).1
    · exact (foldl_min_le (I.distAt v) rest (I.distAt v a)).2 u hu

/-- Lower bound characterization of `I.clientDist F v` for nonempty `F`. -/
theorem le_clientDist_iff {I : RobustKMedianInst} {F : List ℕ} (hF : F ≠ []) {v : ℕ} {c : ℚ} :
    c ≤ I.clientDist F v ↔ ∀ u ∈ F, c ≤ I.distAt v u := by
  cases F with
  | nil => exact absurd rfl hF
  | cons a rest =>
    refine ⟨fun hc u hu => hc.trans (clientDist_le hu), fun h => ?_⟩
    exact le_foldl_min (I.distAt v) rest (I.distAt v a) c
      (h a (List.mem_cons_self ..)) (fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- For nonempty `F`, `I.clientDist F v` is attained at some `u ∈ F`. -/
theorem exists_mem_distAt_eq_clientDist {I : RobustKMedianInst} {F : List ℕ}
    (hF : F ≠ []) (v : ℕ) :
    ∃ u ∈ F, I.distAt v u = I.clientDist F v := by
  cases F with
  | nil => exact absurd rfl hF
  | cons a rest =>
    rcases foldl_min_eq_or_exists (I.distAt v) rest (I.distAt v a) with h | ⟨w, hw, h⟩
    · exact ⟨a, List.mem_cons_self .., h.symm⟩
    · exact ⟨w, List.mem_cons_of_mem _ hw, h.symm⟩

/-- Connection cost of client set `S` to facility list `F`. -/
def clientSetCost (I : RobustKMedianInst) (F : List ℕ) (S : List ℕ) : ℚ :=
  (S.map (I.clientDist F)).sum

/-- Formula for `RobustKMedianInst.clientSetCost`. -/
theorem clientSetCost_eq_sum (I : RobustKMedianInst) (F : List ℕ) (S : List ℕ) :
    I.clientSetCost F S = (S.map (I.clientDist F)).sum := by rfl

/-- Robust `k`-Median objective value `max_{S ∈ clientSets} clientSetCost F S` as a rational. -/
def objRat (I : RobustKMedianInst) (F : List ℕ) : ℚ :=
  (I.clientSets.map (I.clientSetCost F)).foldl max 0

/-- Formula for `RobustKMedianInst.objRat`. -/
theorem objRat_eq_foldl (I : RobustKMedianInst) (F : List ℕ) :
    I.objRat F = (I.clientSets.map (I.clientSetCost F)).foldl max 0 := by rfl

/-- Helper: `foldl max init l` on `ℚ` bounds `init` and every element of `l`. -/
theorem le_foldl_max_rat (l : List ℚ) (init : ℚ) :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih (max init a)
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

/-- Helper: upper bound on `foldl max` on `ℚ`. -/
theorem foldl_max_rat_le (l : List ℚ) (init c : ℚ)
    (hinit : init ≤ c) (hl : ∀ x ∈ l, x ≤ c) :
    l.foldl max init ≤ c := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    exact ih (max init a) (max_le hinit (hl a (List.mem_cons_self ..)))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

/-- Helper: `foldl max` attains either `init` or some list element. -/
theorem foldl_max_rat_eq_or_exists (l : List ℚ) (init : ℚ) :
    l.foldl max init = init ∨ ∃ x ∈ l, l.foldl max init = x := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    rcases ih (max init a) with h | ⟨x, hx, h⟩
    · rw [List.foldl_cons, h]
      rcases max_choice init a with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨a, List.mem_cons_self .., hm⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- Every client set's cost is at most `I.objRat F`. -/
theorem clientSetCost_le_objRat (I : RobustKMedianInst) (F : List ℕ) {S : List ℕ}
    (hS : S ∈ I.clientSets) :
    I.clientSetCost F S ≤ I.objRat F :=
  (le_foldl_max_rat _ 0).2 _ (List.mem_map.mpr ⟨S, hS, rfl⟩)

/-- Upper bound criterion for `I.objRat F`. -/
theorem objRat_le_iff {I : RobustKMedianInst} {F : List ℕ} {c : ℚ} (hc : 0 ≤ c) :
    I.objRat F ≤ c ↔ ∀ S ∈ I.clientSets, I.clientSetCost F S ≤ c := by
  refine ⟨fun h S hS => (I.clientSetCost_le_objRat F hS).trans h, fun h => ?_⟩
  exact foldl_max_rat_le _ 0 c hc fun x hx => by
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
    exact h S hS

/-- Bridge: convert a valid `RobustKMedianInst` to an abstract `RobustKMedianInstance` on
`Fin I.numLocs` equipped with `I.toMetricSpace hI`. -/
noncomputable def toAbstract (I : RobustKMedianInst) (hI : I.IsValidMetric) :
    @RobustKMedianInstance (Fin I.numLocs) (Fin I.clientSets.length)
      inferInstance (I.toMetricSpace hI) inferInstance :=
  @RobustKMedianInstance.mk (Fin I.numLocs) (Fin I.clientSets.length)
    inferInstance (I.toMetricSpace hI) inferInstance
    (fun i => Finset.univ.filter fun v : Fin I.numLocs => v.1 ∈ I.clientSets[i.1])
    I.k hI.k_pos (by simpa using hI.k_le)

/-- The parameter `k` of `I.toAbstract hI` equals `I.k`. -/
@[simp]
theorem toAbstract_k (I : RobustKMedianInst) (hI : I.IsValidMetric) :
    let _ : MetricSpace (Fin I.numLocs) := I.toMetricSpace hI
    (I.toAbstract hI).k = I.k := by
  rfl

/-- Convert a feasible facility list `F` to a `Finset (Fin I.numLocs)`. -/
def toFinsetFac (I : RobustKMedianInst) (F : List ℕ) : Finset (Fin I.numLocs) :=
  Finset.univ.filter fun u : Fin I.numLocs => u.1 ∈ F

/-- Cardinality of `toFinsetFac` equals `I.k` for feasible `F`. -/
theorem card_toFinsetFac {I : RobustKMedianInst} {F : List ℕ} (hF : I.Feasible F) :
    (I.toFinsetFac F).card = I.k := by
  have hmap : (I.toFinsetFac F).image Fin.val = F.toFinset := by
    ext x
    simp only [toFinsetFac, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ hu, fun hx => ⟨⟨x, hF.mem_lt x hx⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hmap,
    List.toFinset_card_of_nodup hF.nodup, hF.length_eq]

/-- Real objective `(I.objRat F : ℝ)` agrees with the abstract `MetricSpace` objective on
`I.toAbstract hI`. -/
theorem objRat_eq_abstract {I : RobustKMedianInst} (hI : I.IsValidMetric) {F : List ℕ}
    (hF : I.Feasible F) :
    let _ : MetricSpace (Fin I.numLocs) := I.toMetricSpace hI
    (I.objRat F : ℝ) = (I.toAbstract hI).objective (I.toFinsetFac F)
      (Finset.card_pos.mp ((I.card_toFinsetFac hF) ▸ hI.k_pos)) := by
  let _ : MetricSpace (Fin I.numLocs) := I.toMetricSpace hI
  have hFne : F ≠ [] := by
    intro hnil
    have hlen := hF.length_eq
    have hk := hI.k_pos
    rw [hnil, List.length_nil] at hlen
    omega
  have hFfin : (I.toFinsetFac F).Nonempty :=
    Finset.card_pos.mp ((I.card_toFinsetFac hF) ▸ hI.k_pos)
  have hcdist : ∀ v : Fin I.numLocs,
      (I.clientDist F v.1 : ℝ) = RobustKMedianInstance.clientDist v (I.toFinsetFac F) hFfin := by
    intro v
    refine le_antisymm ?_ ?_
    · obtain ⟨u, hu, hdu⟩ := RobustKMedianInstance.exists_mem_dist_eq_clientDist v
        (I.toFinsetFac F) hFfin
      rw [← hdu]
      change (I.clientDist F v.1 : ℝ) ≤ (I.distAt v.1 u.1 : ℝ)
      exact_mod_cast I.clientDist_le (Finset.mem_filter.mp hu).2
    · obtain ⟨u, huF, hdu⟩ := I.exists_mem_distAt_eq_clientDist hFne v.1
      have humin : (⟨u, hF.mem_lt u huF⟩ : Fin I.numLocs) ∈ I.toFinsetFac F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huF⟩
      calc RobustKMedianInstance.clientDist v (I.toFinsetFac F) hFfin
          ≤ Dist.dist v ⟨u, hF.mem_lt u huF⟩ := RobustKMedianInstance.clientDist_le hFfin humin
        _ = (I.distAt v.1 u : ℝ) := rfl
        _ = (I.clientDist F v.1 : ℝ) := by exact_mod_cast hdu
  have hcset : ∀ i : Fin I.clientSets.length,
      (I.clientSetCost F I.clientSets[i.1] : ℝ) =
        (I.toAbstract hI).clientSetCost (I.toFinsetFac F) hFfin i := by
    intro i
    have hnodup := hI.client_nodup I.clientSets[i.1] (List.getElem_mem i.2)
    have hlt := hI.client_lt I.clientSets[i.1] (List.getElem_mem i.2)
    unfold clientSetCost RobustKMedianInstance.clientSetCost toAbstract
    simp only [Rat.cast_list_sum, List.map_map]
    rw [← List.sum_toFinset _ hnodup]
    have hmap : (Finset.univ.filter fun v : Fin I.numLocs => v.1 ∈ I.clientSets[i.1]).image
        Fin.val = I.clientSets[i.1].toFinset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨fun ⟨v, hv, hvx⟩ => hvx ▸ hv, fun hx => ⟨⟨x, hlt x hx⟩, hx, rfl⟩⟩
    rw [← hmap, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.sum_congr rfl fun v _ => hcdist v
  have hobj_nonneg : (0 : ℝ) ≤ (I.objRat F : ℝ) := by
    exact_mod_cast (le_foldl_max_rat _ 0).1
  refine le_antisymm ?_ ?_
  · have hle : ∀ S ∈ I.clientSets,
        (I.clientSetCost F S : ℝ) ≤ (I.toAbstract hI).objective (I.toFinsetFac F) hFfin := by
      intro S hS
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
      rw [hcset ⟨i, hi⟩]
      exact (I.toAbstract hI).clientSetCost_le_objective (I.toFinsetFac F) hFfin ⟨i, hi⟩
    unfold objRat
    rcases foldl_max_rat_eq_or_exists (I.clientSets.map (I.clientSetCost F)) 0 with h0 | ⟨x, hx, h⟩
    · rw [h0, Rat.cast_zero]
      exact (I.toAbstract hI).objective_nonneg _ _
    · rw [h]
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
      exact hle S hS
  · rw [RobustKMedianInstance.objective_le_iff hobj_nonneg]
    intro i
    rw [← hcset i]
    exact_mod_cast I.clientSetCost_le_objRat F (List.getElem_mem i.2)

/-- Optimal Robust `k`-Median cost of an encoded `RobustKMedianInst` (or `0` if invalid). -/
noncomputable def opt (I : RobustKMedianInst) : ℝ := by
  classical
  exact if hI : I.IsValidMetric then
    let _ : MetricSpace (Fin I.numLocs) := I.toMetricSpace hI
    (I.toAbstract hI).optCost
  else 0

/-- Every feasible facility list has cost at least `I.opt`. -/
theorem opt_le {I : RobustKMedianInst} (hI : I.IsValidMetric) {F : List ℕ} (hF : I.Feasible F) :
    I.opt ≤ (I.objRat F : ℝ) := by
  classical
  let _ : MetricSpace (Fin I.numLocs) := I.toMetricSpace hI
  rw [opt, dite_eq_left hI, objRat_eq_abstract hI hF]
  exact (I.toAbstract hI).optCost_le (I.card_toFinsetFac hF)

/-- Every valid `RobustKMedianInst` admits a feasible facility list attaining `I.opt`. -/
theorem exists_opt {I : RobustKMedianInst} (hI : I.IsValidMetric) :
    ∃ F : List ℕ, I.Feasible F ∧ (I.objRat F : ℝ) = I.opt := by
  classical
  let _ : MetricSpace (Fin I.numLocs) := I.toMetricSpace hI
  obtain ⟨Ffin, hcard, hobj⟩ := (I.toAbstract hI).exists_opt
  let F := (Ffin.image Fin.val).toList
  have hF : I.Feasible F := by
    refine ⟨Finset.nodup_toList _, ?_, ?_⟩
    · rw [Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective, hcard,
        toAbstract_k]
    · intro u hu
      rw [Finset.mem_toList] at hu
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu
      exact v.isLt
  have hsel : I.toFinsetFac F = Ffin := by
    ext v
    simp only [toFinsetFac, Finset.mem_filter, Finset.mem_univ, true_and, F, Finset.mem_toList,
      Finset.mem_image]
    exact ⟨fun ⟨w, hw, hwv⟩ => (Fin.ext hwv) ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  refine ⟨F, hF, ?_⟩
  rw [objRat_eq_abstract hI hF, opt, dite_eq_left hI]
  convert hobj using 2

/-- For a uniform-metric `RobustKMedianInst`, `toMetricSpace` satisfies `IsUniformMetric`. -/
theorem isUniformMetric_toMetricSpace {I : RobustKMedianInst} (hI : I.IsUniformInst) :
    @IsUniformMetric (Fin I.numLocs) (I.toMetricSpace hI.valid) := by
  let _ : MetricSpace (Fin I.numLocs) := I.toMetricSpace hI.valid
  intro u v
  change (I.distAt u.1 v.1 : ℝ) = 0 ∨ (I.distAt u.1 v.1 : ℝ) = 1
  rw [hI.uniform u.1 u.2 v.1 v.2]
  split_ifs <;> simp

/-- For a line-metric `RobustKMedianInst`, `toMetricSpace` satisfies `IsLineMetric`. -/
theorem isLineMetric_toMetricSpace {I : RobustKMedianInst} (hI : I.IsLineInst) :
    @IsLineMetric (Fin I.numLocs) (I.toMetricSpace hI.valid) :=
  hI.embeds

end RobustKMedianInst

/-- `MinOptProblem` view of general Robust `k`-Median on finite rational metrics. -/
@[expose] noncomputable def minRobustKMedian : MinOptProblem RobustKMedianInst (List ℕ) where
  IsValid := RobustKMedianInst.IsValidMetric
  Feasible := RobustKMedianInst.Feasible
  cost I F := (I.objRat F : ℝ)
  opt := RobustKMedianInst.opt
  opt_le _ _ hI hF := RobustKMedianInst.opt_le hI hF
  exists_opt _ hI := RobustKMedianInst.exists_opt hI

/-- `MinOptProblem` view of Robust `k`-Median restricted to **uniform metrics**
(`subsec:hard:uniform`). -/
@[expose] noncomputable def minRobustKMedianUniform : MinOptProblem RobustKMedianInst (List ℕ) where
  IsValid := RobustKMedianInst.IsUniformInst
  Feasible := RobustKMedianInst.Feasible
  cost I F := (I.objRat F : ℝ)
  opt := RobustKMedianInst.opt
  opt_le _ _ hI hF := RobustKMedianInst.opt_le hI.valid hF
  exists_opt _ hI := RobustKMedianInst.exists_opt hI.valid

/-- `MinOptProblem` view of Robust `k`-Median restricted to **line metrics**
(`subsec:hard:line`). -/
@[expose] noncomputable def minRobustKMedianLine : MinOptProblem RobustKMedianInst (List ℕ) where
  IsValid := RobustKMedianInst.IsLineInst
  Feasible := RobustKMedianInst.Feasible
  cost I F := (I.objRat F : ℝ)
  opt := RobustKMedianInst.opt
  opt_le _ _ hI hF := RobustKMedianInst.opt_le hI.valid hF
  exists_opt _ hI := RobustKMedianInst.exists_opt hI.valid

end Papers.arxiv_1309_4602
