module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Gonzalez, Laszlo B. Kish, Robert
   Balog, Prasad Enjeti, "Information theoretically secure, enhanced Johnson noise based key
   distribution over the smart grid with switched filters", arXiv:1303.3262,
   https://arxiv.org/abs/1303.3262, DOI: https://doi.org/10.1371/journal.pone.0070206. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Switched Filter Boxes and Non-Overlapping KLJN Loops on a 1D Smart Grid

Formalizes Section 2.1 (`paper.md`, Figures 2–6 and Tables 1–4) of Gonzalez–Kish–Balog–Enjeti
(`arXiv:1303.3262`): the switched-filter box truth tables for inactive (`State 1`) and active
(`State 2`) hosts, the filter-box circuit graph and full 1D chain smart grid over
`SimpleGraph.pathGraph (N + 1)`, continuous power delivery to all hosts regardless of switching,
isolation of inactive hosts and power outputs from the KLJN band, and the exact characterization
of realized KLJN loops as non-overlapping peer-to-peer single loops between consecutive active
hosts.

## Main definitions

- `Papers.arxiv_1303_3262.Band`: frequency bands `kljn` (`B_kljn`) and `power` (`f_p`).
- `Papers.arxiv_1303_3262.HostState`: host switching modes `state1` (inactive) and `state2`
  (active).
- `Papers.arxiv_1303_3262.FilterId`: the five switched filters `A, B, C, D, E` in a filter box.
- `Papers.arxiv_1303_3262.filterAllows`: exact pass/reject truth table of Tables 1–4.
- `Papers.arxiv_1303_3262.BoxNode`, `Papers.arxiv_1303_3262.filterBoxGraph`: internal terminal
  graph of a filter box at a given state and frequency band.
- `Papers.arxiv_1303_3262.chainGridGraph`: full 1D chain smart grid of size `N` (`N + 1` hosts).

## Main results

- `Papers.arxiv_1303_3262.power_connected_between_hosts`: for every network size `N` and every
  switching configuration `cfg`, power (`f_p`) connects all `N + 1` hosts uninterrupted.
- `Papers.arxiv_1303_3262.inactive_leftKLJN_isolated`,
  `Papers.arxiv_1303_3262.inactive_rightKLJN_isolated`: hosts in `State 1` are completely
  isolated from the KLJN band (`Requirement (i)`).
- `Papers.arxiv_1303_3262.kljn_right_left_reachable_iff`: `(i, rightKLJN)` and `(j, leftKLJN)`
  are connected in the KLJN band iff `i < j`, both `i` and `j` are in `State 2`, and every
  intermediate host `i < k < j` is in `State 1`.
- `Papers.arxiv_1303_3262.kljn_active_loops_nonoverlapping`: distinct KLJN loops realized by any
  switching configuration are pairwise non-overlapping.
- `Papers.arxiv_1303_3262.allActive_kljn_loops`,
  `Papers.arxiv_1303_3262.endpointsOnly_kljn_loops`: exact specializations to Figure 7
  (nearest neighbors) and Figure 13 (endpoint-to-endpoint loop).
-/

public section

namespace Papers.arxiv_1303_3262

open SimpleGraph

/-- Frequency bands switched by the smart-grid filter boxes (`paper.md`, Section 2.1):
the KLJN noise band `B_kljn` and the AC power frequency `f_p` (`50 Hz` or `60 Hz`). -/
inductive Band where
  /-- The KLJN noise frequency band `B_kljn`. -/
  | kljn
  /-- The electrical power frequency `f_p`. -/
  | power
  deriving DecidableEq, Repr

/-- Operating state of a host's filter box (`paper.md`, Section 2.1). -/
inductive HostState where
  /-- State 1 (inactive): `B_kljn` is blocked from the host and passed straight through. -/
  | state1
  /-- State 2 (active): `B_kljn` is routed into the host's separated left/right KLJN units. -/
  | state2
  deriving DecidableEq, Repr

/-- Switched filter identifiers inside each filter box (`paper.md`, Tables 1–4, Figures 5–6). -/
inductive FilterId where
  /-- KLJN series pass-through filter `A` (left and right KLJN filter blocks). -/
  | A
  /-- KLJN host-tap filter `B` (left and right KLJN filter blocks). -/
  | B
  /-- Power-filter KLJN bypass bridge `C`. -/
  | C
  /-- Power-filter left power tap `D`. -/
  | D
  /-- Power-filter right power tap `E`. -/
  | E
  deriving DecidableEq, Repr

/-- Exact frequency pass/reject truth table of the switched filters (`paper.md`, Tables 1–4). -/
def filterAllows : HostState → FilterId → Band → Bool
  | .state1, .A, .kljn  => true
  | .state1, .A, .power => true
  | .state1, .B, .kljn  => false
  | .state1, .B, .power => false
  | .state1, .C, .kljn  => true
  | .state1, .C, .power => false
  | .state1, .D, .kljn  => false
  | .state1, .D, .power => true
  | .state1, .E, .kljn  => false
  | .state1, .E, .power => true
  | .state2, .A, .kljn  => false
  | .state2, .A, .power => true
  | .state2, .B, .kljn  => true
  | .state2, .B, .power => false
  | .state2, .C, .kljn  => false
  | .state2, .C, .power => false
  | .state2, .D, .kljn  => false
  | .state2, .D, .power => true
  | .state2, .E, .kljn  => false
  | .state2, .E, .power => true

/-- A filter acts as a short when it passes both `B_kljn` and `f_p` (`paper.md`, Section 2). -/
def filterIsShort (s : HostState) (f : FilterId) : Prop :=
  filterAllows s f .kljn = true ∧ filterAllows s f .power = true

/-- A filter acts as a break when it rejects both `B_kljn` and `f_p` (`paper.md`, Section 2). -/
def filterIsBreak (s : HostState) (f : FilterId) : Prop :=
  filterAllows s f .kljn = false ∧ filterAllows s f .power = false

/-- Verification of Table 1 and Figure 5: in `State 1`, Filter `A` is a short and Filter `B` is
a break. -/
theorem table1_state1_kljn_filters :
    filterIsShort .state1 .A ∧ filterIsBreak .state1 .B := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Verification of Table 2 and Figure 5: in `State 1`, Filter `C` passes `B_kljn` only, while
Filters `D` and `E` pass `f_p` only. -/
theorem table2_state1_power_filter :
    (filterAllows .state1 .C .kljn = true ∧ filterAllows .state1 .C .power = false) ∧
      (filterAllows .state1 .D .kljn = false ∧ filterAllows .state1 .D .power = true) ∧
      (filterAllows .state1 .E .kljn = false ∧ filterAllows .state1 .E .power = true) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Verification of Table 3 and Figure 6: in `State 2`, Filter `A` passes `f_p` only and Filter `B`
passes `B_kljn` only. -/
theorem table3_state2_kljn_filter :
    (filterAllows .state2 .A .kljn = false ∧ filterAllows .state2 .A .power = true) ∧
      (filterAllows .state2 .B .kljn = true ∧ filterAllows .state2 .B .power = false) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Verification of Table 4 and Figure 6: in `State 2`, Filter `C` is a break while Filters `D`
and `E` pass `f_p` only. -/
theorem table4_state2_power_filter :
    filterIsBreak .state2 .C ∧
      (filterAllows .state2 .D .kljn = false ∧ filterAllows .state2 .D .power = true) ∧
      (filterAllows .state2 .E .kljn = false ∧ filterAllows .state2 .E .power = true) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Internal terminals of a single host's filter box (`paper.md`, Figures 3, 5, and 6). -/
inductive BoxNode where
  /-- External line terminal on the left side of the filter box. -/
  | leftLine
  /-- External line terminal on the right side of the filter box. -/
  | rightLine
  /-- Internal junction between Left Filter `A` and Power Filters `C`, `D`. -/
  | leftPowerTap
  /-- Internal junction between Right Filter `A` and Power Filters `C`, `E`. -/
  | rightPowerTap
  /-- Output terminal to the host's Left KLJN unit. -/
  | leftKLJN
  /-- Output terminal to the host's Right KLJN unit. -/
  | rightKLJN
  /-- Output terminal supplying AC electrical power to the host. -/
  | hostPower
  deriving DecidableEq, Repr

/-- Adjacency relation inside a single filter box at state `s` and frequency band `b`,
directly wired by Filters `A, B, C, D, E` according to `filterAllows`. -/
def filterBoxAdj (s : HostState) (b : Band) : BoxNode → BoxNode → Prop
  | .leftLine, .leftKLJN | .leftKLJN, .leftLine => filterAllows s .B b = true
  | .leftLine, .leftPowerTap | .leftPowerTap, .leftLine => filterAllows s .A b = true
  | .leftPowerTap, .rightPowerTap | .rightPowerTap, .leftPowerTap =>
      filterAllows s .C b = true
  | .leftPowerTap, .hostPower | .hostPower, .leftPowerTap => filterAllows s .D b = true
  | .rightPowerTap, .hostPower | .hostPower, .rightPowerTap => filterAllows s .E b = true
  | .rightPowerTap, .rightLine | .rightLine, .rightPowerTap => filterAllows s .A b = true
  | .rightLine, .rightKLJN | .rightKLJN, .rightLine => filterAllows s .B b = true
  | _, _ => False

/-- The single-host filter-box circuit graph at state `s` and frequency band `b`. -/
def filterBoxGraph (s : HostState) (b : Band) : SimpleGraph BoxNode where
  Adj := filterBoxAdj s b
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- In `State 1`, the KLJN band passes straight through between `leftLine` and `rightLine`
(`paper.md`, Figure 5). -/
theorem filterBox_state1_kljn_passthrough :
    (filterBoxGraph .state1 .kljn).Reachable .leftLine .rightLine := by
  have h1 : (filterBoxGraph .state1 .kljn).Adj .leftLine .leftPowerTap := rfl
  have h2 : (filterBoxGraph .state1 .kljn).Adj .leftPowerTap .rightPowerTap := rfl
  have h3 : (filterBoxGraph .state1 .kljn).Adj .rightPowerTap .rightLine := rfl
  exact h1.reachable.trans (h2.reachable.trans h3.reachable)

/-- In `State 2`, the left KLJN unit connects to `leftLine` and the right KLJN unit connects to
`rightLine` (`paper.md`, Figure 6). -/
theorem filterBox_state2_kljn_taps :
    (filterBoxGraph .state2 .kljn).Reachable .leftLine .leftKLJN ∧
      (filterBoxGraph .state2 .kljn).Reachable .rightLine .rightKLJN := by
  have hL : (filterBoxGraph .state2 .kljn).Adj .leftLine .leftKLJN := rfl
  have hR : (filterBoxGraph .state2 .kljn).Adj .rightLine .rightKLJN := rfl
  exact ⟨hL.reachable, hR.reachable⟩

/-- In either state, the power frequency `f_p` connects `leftLine`, `hostPower`, and `rightLine`
(`paper.md`, Figures 5 and 6). -/
theorem filterBox_power_connected (s : HostState) :
    (filterBoxGraph s .power).Reachable .leftLine .hostPower ∧
      (filterBoxGraph s .power).Reachable .hostPower .rightLine := by
  cases s
  · have h1 : (filterBoxGraph .state1 .power).Adj .leftLine .leftPowerTap := rfl
    have h2 : (filterBoxGraph .state1 .power).Adj .leftPowerTap .hostPower := rfl
    have h3 : (filterBoxGraph .state1 .power).Adj .hostPower .rightPowerTap := rfl
    have h4 : (filterBoxGraph .state1 .power).Adj .rightPowerTap .rightLine := rfl
    exact ⟨h1.reachable.trans h2.reachable, h3.reachable.trans h4.reachable⟩
  · have h1 : (filterBoxGraph .state2 .power).Adj .leftLine .leftPowerTap := rfl
    have h2 : (filterBoxGraph .state2 .power).Adj .leftPowerTap .hostPower := rfl
    have h3 : (filterBoxGraph .state2 .power).Adj .hostPower .rightPowerTap := rfl
    have h4 : (filterBoxGraph .state2 .power).Adj .rightPowerTap .rightLine := rfl
    exact ⟨h1.reachable.trans h2.reachable, h3.reachable.trans h4.reachable⟩

/-- Full 1D chain smart grid of size `N` (`N + 1` hosts indexed by `Fin (N + 1)` along
`SimpleGraph.pathGraph (N + 1)`), with each host `i` configured in `cfg i` and operating on
frequency band `b` (`paper.md`, Figures 2 and 4). -/
def chainGridGraph (N : ℕ) (cfg : Fin (N + 1) → HostState) (b : Band) :
    SimpleGraph (Fin (N + 1) × BoxNode) where
  Adj x y :=
    (x.1 = y.1 ∧ (filterBoxGraph (cfg x.1) b).Adj x.2 y.2) ∨
      (x.1.val + 1 = y.1.val ∧ x.2 = .rightLine ∧ y.2 = .leftLine) ∨
      (y.1.val + 1 = x.1.val ∧ x.2 = .leftLine ∧ y.2 = .rightLine)
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, by rw [← h1]; exact (filterBoxGraph (cfg x.1) b).adj_symm h2⟩
    · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact (filterBoxGraph (cfg x.1) b).loopless.irrefl x.2 h2
    · omega
    · omega⟩

/-- Inter-host power-line connections in `chainGridGraph` correspond 1:1 to edges of
`SimpleGraph.pathGraph (N + 1)`. -/
theorem interHost_adj_iff_pathGraph (N : ℕ) (cfg : Fin (N + 1) → HostState) (b : Band)
    (i j : Fin (N + 1)) :
    ((chainGridGraph N cfg b).Adj (i, .rightLine) (j, .leftLine) ∨
        (chainGridGraph N cfg b).Adj (i, .leftLine) (j, .rightLine)) ↔
      (pathGraph (N + 1)).Adj i j := by
  rw [pathGraph_adj]
  constructor
  · rintro (h | h)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
      · cases h2
      · exact Or.inl h1
      · cases h2
    · rcases h with ⟨h1, h2⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
      · cases h2
      · cases h2
      · exact Or.inr h1
  · rintro (h | h)
    · exact Or.inl (Or.inr (Or.inl ⟨h, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, rfl, rfl⟩))

private theorem box_reachable_lift {N : ℕ} {cfg : Fin (N + 1) → HostState} {b : Band}
    {i : Fin (N + 1)} {u v : BoxNode} (h : (filterBoxGraph (cfg i) b).Reachable u v) :
    (chainGridGraph N cfg b).Reachable (i, u) (i, v) := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact Reachable.refl _
  | @cons a c d had _ ih =>
    have hstep : (chainGridGraph N cfg b).Adj (i, a) (i, c) := Or.inl ⟨rfl, had⟩
    exact hstep.reachable.trans ih

private theorem power_step_next {N : ℕ} (cfg : Fin (N + 1) → HostState) (k : ℕ) (hk : k < N) :
    (chainGridGraph N cfg .power).Reachable
      (⟨k, by omega⟩, .hostPower) (⟨k + 1, by omega⟩, .hostPower) := by
  have h1 : (chainGridGraph N cfg .power).Reachable
      (⟨k, by omega⟩, .hostPower) (⟨k, by omega⟩, .rightLine) :=
    box_reachable_lift (filterBox_power_connected (cfg ⟨k, by omega⟩)).2
  have h2 : (chainGridGraph N cfg .power).Adj
      (⟨k, by omega⟩, .rightLine) (⟨k + 1, by omega⟩, .leftLine) :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have h3 : (chainGridGraph N cfg .power).Reachable
      (⟨k + 1, by omega⟩, .leftLine) (⟨k + 1, by omega⟩, .hostPower) :=
    box_reachable_lift (filterBox_power_connected (cfg ⟨k + 1, by omega⟩)).1
  exact h1.trans (h2.reachable.trans h3)

private theorem power_reach_le {N : ℕ} (cfg : Fin (N + 1) → HostState)
    {i j : Fin (N + 1)} (hij : i.val ≤ j.val) :
    (chainGridGraph N cfg .power).Reachable (i, .hostPower) (j, .hostPower) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have hEq : i = j := Fin.ext (by omega)
    subst hEq
    exact Reachable.refl _
  | succ d ih =>
    have hjprev : i.val + d < N + 1 := by omega
    let prev : Fin (N + 1) := ⟨i.val + d, hjprev⟩
    have h1 := ih (j := prev) (by dsimp only [prev]; omega) rfl
    have hstep := power_step_next cfg (i.val + d) (by omega)
    have hEq : (⟨i.val + d + 1, by omega⟩ : Fin (N + 1)) = j := Fin.ext (by dsimp only; omega)
    rw [hEq] at hstep
    exact h1.trans hstep

/-- Requirement (ii) (`paper.md`, Section 2.1): for any network size `N` and any filter-box state
configuration `cfg`, electrical power (`f_p`) connects every host's power terminal across the
entire 1D chain. -/
theorem power_connected_between_hosts (N : ℕ) (cfg : Fin (N + 1) → HostState)
    (i j : Fin (N + 1)) :
    (chainGridGraph N cfg .power).Reachable (i, .hostPower) (j, .hostPower) := by
  rcases le_total i.val j.val with hij | hji
  · exact power_reach_le cfg hij
  · exact (power_reach_le cfg hji).symm

/-- At the power frequency `f_p`, every host's Left KLJN unit has no incident edges and is isolated
from the power line in both states. -/
theorem power_leftKLJN_isolated (N : ℕ) (cfg : Fin (N + 1) → HostState)
    (i : Fin (N + 1)) (y : Fin (N + 1) × BoxNode) :
    ¬ (chainGridGraph N cfg .power).Adj (i, .leftKLJN) y := by
  intro h
  rcases h with ⟨_, hbox⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
  · cases hci : cfg i <;> cases hy : y.2 <;>
      simp [filterBoxGraph, filterBoxAdj, filterAllows, hci, hy] at hbox
  · cases h2
  · cases h2

/-- At the power frequency `f_p`, every host's Right KLJN unit has no incident edges and is isolated
from the power line in both states. -/
theorem power_rightKLJN_isolated (N : ℕ) (cfg : Fin (N + 1) → HostState)
    (i : Fin (N + 1)) (y : Fin (N + 1) × BoxNode) :
    ¬ (chainGridGraph N cfg .power).Adj (i, .rightKLJN) y := by
  intro h
  rcases h with ⟨_, hbox⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
  · cases hci : cfg i <;> cases hy : y.2 <;>
      simp [filterBoxGraph, filterBoxAdj, filterAllows, hci, hy] at hbox
  · cases h2
  · cases h2

/-- In the KLJN band, every host's power terminal has no incident edges in either state
(the KLJN signal never leaks into host power supplies). -/
theorem kljn_hostPower_isolated (N : ℕ) (cfg : Fin (N + 1) → HostState)
    (i : Fin (N + 1)) (y : Fin (N + 1) × BoxNode) :
    ¬ (chainGridGraph N cfg .kljn).Adj (i, .hostPower) y := by
  intro h
  rcases h with ⟨_, hbox⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
  · cases hci : cfg i <;> cases hy : y.2 <;>
      simp [filterBoxGraph, filterBoxAdj, filterAllows, hci, hy] at hbox
  · cases h2
  · cases h2

/-- Requirement (i) (`paper.md`, Section 2.1): an inactive host (`State 1`) has its Left KLJN
unit completely isolated from the KLJN band. -/
theorem inactive_leftKLJN_isolated (N : ℕ) (cfg : Fin (N + 1) → HostState)
    {i : Fin (N + 1)} (hi : cfg i = .state1) (y : Fin (N + 1) × BoxNode) :
    ¬ (chainGridGraph N cfg .kljn).Adj (i, .leftKLJN) y := by
  intro h
  rcases h with ⟨_, hbox⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
  · cases hy : y.2 <;> simp [filterBoxGraph, filterBoxAdj, filterAllows, hi, hy] at hbox
  · cases h2
  · cases h2

/-- Requirement (i) (`paper.md`, Section 2.1): an inactive host (`State 1`) has its Right KLJN
unit completely isolated from the KLJN band. -/
theorem inactive_rightKLJN_isolated (N : ℕ) (cfg : Fin (N + 1) → HostState)
    {i : Fin (N + 1)} (hi : cfg i = .state1) (y : Fin (N + 1) × BoxNode) :
    ¬ (chainGridGraph N cfg .kljn).Adj (i, .rightKLJN) y := by
  intro h
  rcases h with ⟨_, hbox⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
  · cases hy : y.2 <;> simp [filterBoxGraph, filterBoxAdj, filterAllows, hi, hy] at hbox
  · cases h2
  · cases h2

private theorem eq_of_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {x y : V}
    (hiso : ∀ z, ¬ G.Adj x z) (hr : G.Reachable x y) : x = y := by
  rcases hr with ⟨w⟩
  cases w with
  | nil => rfl
  | cons hadj _ => exact False.elim (hiso _ hadj)

/-- Partition predicate separating terminals strictly to the left of an active (`State 2`) host
`k` (including `k`'s own left terminals) from terminals on its right side. -/
private def isLeftOf {N : ℕ} (k : Fin (N + 1)) (v : Fin (N + 1) × BoxNode) : Prop :=
  v.1 < k ∨ (v.1 = k ∧ (v.2 = .leftKLJN ∨ v.2 = .leftLine))

private theorem isLeftOf_iff_of_adj {N : ℕ} {cfg : Fin (N + 1) → HostState}
    {k : Fin (N + 1)} (hk : cfg k = .state2) {x y : Fin (N + 1) × BoxNode}
    (hadj : (chainGridGraph N cfg .kljn).Adj x y) :
    isLeftOf k x ↔ isLeftOf k y := by
  rcases hadj with ⟨hxy, hbox⟩ | ⟨hxy, hx, hy⟩ | ⟨hxy, hx, hy⟩
  · by_cases hxk : x.1 = k
    · have hyk : y.1 = k := hxy.symm.trans hxk
      rw [hxk] at hbox
      have hstate : (filterBoxGraph .state2 .kljn).Adj x.2 y.2 := by rwa [hk] at hbox
      have hiff : (x.2 = .leftKLJN ∨ x.2 = .leftLine) ↔ (y.2 = .leftKLJN ∨ y.2 = .leftLine) := by
        cases hx2 : x.2 <;> cases hy2 : y.2 <;>
          simp [filterBoxGraph, filterBoxAdj, filterAllows, hx2, hy2] at hstate ⊢
      simp only [isLeftOf, hxk, hyk, lt_self_iff_false, false_or, true_and]
      exact hiff
    · have hyk : y.1 ≠ k := by rwa [← hxy]
      simp only [isLeftOf, hxy, hyk, false_and, or_false]
  · simp only [isLeftOf, hx, hy]
    constructor
    · intro h
      rcases h with hlt | ⟨heq, hnode⟩
      · by_cases hsucc : y.1 = k
        · exact Or.inr ⟨hsucc, Or.inr trivial⟩
        · exact Or.inl (lt_of_le_of_ne (by change y.1.val ≤ k.val; omega) hsucc)
      · rcases hnode with h1 | h1 <;> cases h1
    · intro h
      rcases h with hlt | ⟨heq, _⟩
      · exact Or.inl (by change x.1.val < k.val; change y.1.val < k.val at hlt; omega)
      · exact Or.inl (by change x.1.val < k.val; rw [← heq]; omega)
  · simp only [isLeftOf, hx, hy]
    constructor
    · intro h
      rcases h with hlt | ⟨heq, _⟩
      · exact Or.inl (by change y.1.val < k.val; change x.1.val < k.val at hlt; omega)
      · exact Or.inl (by change y.1.val < k.val; rw [← heq]; omega)
    · intro h
      rcases h with hlt | ⟨heq, hnode⟩
      · by_cases hsucc : x.1 = k
        · exact Or.inr ⟨hsucc, Or.inr trivial⟩
        · exact Or.inl (lt_of_le_of_ne (by change x.1.val ≤ k.val; omega) hsucc)
      · rcases hnode with h1 | h1 <;> cases h1

private theorem isLeftOf_iff_of_reachable {N : ℕ} {cfg : Fin (N + 1) → HostState}
    {k : Fin (N + 1)} (hk : cfg k = .state2) {x y : Fin (N + 1) × BoxNode}
    (hr : (chainGridGraph N cfg .kljn).Reachable x y) :
    isLeftOf k x ↔ isLeftOf k y := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (isLeftOf_iff_of_adj hk hadj).trans ih

private theorem kljn_line_reach_of_inactive_between {N : ℕ} {cfg : Fin (N + 1) → HostState}
    {i j : Fin (N + 1)} (hij : i < j)
    (hmid : ∀ k : Fin (N + 1), i < k → k < j → cfg k = .state1) :
    (chainGridGraph N cfg .kljn).Reachable (i, .rightLine) (j, .leftLine) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.val + 1 ≤ j.val by exact hij)
  induction d generalizing j with
  | zero =>
    have hstep : (chainGridGraph N cfg .kljn).Adj (i, .rightLine) (j, .leftLine) :=
      Or.inr (Or.inl ⟨by dsimp only; omega, rfl, rfl⟩)
    exact hstep.reachable
  | succ d ih =>
    let mid : Fin (N + 1) := ⟨i.val + 1 + d, by omega⟩
    have hi_lt_mid : i < mid := by change i.val < i.val + 1 + d; omega
    have hmid_lt_j : mid < j := by change i.val + 1 + d < j.val; omega
    have h1 := ih (j := mid) hi_lt_mid
      (fun k hik hkm ↦ hmid k hik (lt_trans hkm hmid_lt_j)) rfl
    have hcfg_mid : cfg mid = .state1 := hmid mid hi_lt_mid hmid_lt_j
    have hpass : (chainGridGraph N cfg .kljn).Reachable (mid, .leftLine) (mid, .rightLine) := by
      have hbox : (filterBoxGraph (cfg mid) .kljn).Reachable .leftLine .rightLine := by
        rw [hcfg_mid]
        exact filterBox_state1_kljn_passthrough
      exact box_reachable_lift hbox
    have hstep : (chainGridGraph N cfg .kljn).Adj (mid, .rightLine) (j, .leftLine) :=
      Or.inr (Or.inl ⟨by change i.val + 1 + d + 1 = j.val; omega, rfl, rfl⟩)
    exact h1.trans (hpass.trans hstep.reachable)

/-- Exact characterization of KLJN loops realized by any filter-box configuration `cfg`
(`paper.md`, Section 2.1): `(i, rightKLJN)` connects to `(j, leftKLJN)` in the KLJN band iff
`i < j`, both hosts `i` and `j` are active (`State 2`), and every intermediate host `i < k < j`
is inactive (`State 1`). -/
theorem kljn_right_left_reachable_iff (N : ℕ) (cfg : Fin (N + 1) → HostState)
    (i j : Fin (N + 1)) :
    (chainGridGraph N cfg .kljn).Reachable (i, .rightKLJN) (j, .leftKLJN) ↔
      i < j ∧ cfg i = .state2 ∧ cfg j = .state2 ∧
        ∀ k : Fin (N + 1), i < k → k < j → cfg k = .state1 := by
  constructor
  · intro hr
    have hci : cfg i = .state2 := by
      cases h : cfg i
      · have hEq := eq_of_reachable_of_isolated (inactive_rightKLJN_isolated N cfg h) hr
        cases congrArg Prod.snd hEq
      · rfl
    have hcj : cfg j = .state2 := by
      cases h : cfg j
      · have hEq := eq_of_reachable_of_isolated (inactive_leftKLJN_isolated N cfg h) hr.symm
        cases congrArg Prod.snd hEq
      · rfl
    have hij : i < j := by
      by_contra hnot
      have hle : j ≤ i := not_lt.mp hnot
      have hiff := isLeftOf_iff_of_reachable hci hr
      have hright : ¬ isLeftOf i (i, .rightKLJN) := by
        rintro (hlt | ⟨_, hnode⟩)
        · exact lt_irrefl i hlt
        · rcases hnode with h1 | h1 <;> cases h1
      have hleft : isLeftOf i (j, .leftKLJN) := by
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, Or.inl rfl⟩
      exact hright (hiff.mpr hleft)
    refine ⟨hij, hci, hcj, ?_⟩
    intro k hik hkj
    cases hck : cfg k
    · rfl
    · have hiff := isLeftOf_iff_of_reachable hck hr
      have h1 : isLeftOf k (i, .rightKLJN) := Or.inl hik
      have h2 : ¬ isLeftOf k (j, .leftKLJN) := by
        rintro (hlt | ⟨heq, _⟩)
        · exact not_lt_of_gt hkj hlt
        · exact ne_of_gt hkj heq
      exact False.elim (h2 (hiff.mp h1))
  · rintro ⟨hij, hci, hcj, hmid⟩
    have hstart : (chainGridGraph N cfg .kljn).Reachable (i, .rightKLJN) (i, .rightLine) := by
      have hbox : (filterBoxGraph (cfg i) .kljn).Reachable .rightKLJN .rightLine := by
        rw [hci]
        exact filterBox_state2_kljn_taps.2.symm
      exact box_reachable_lift hbox
    have hwire := kljn_line_reach_of_inactive_between hij hmid
    have hend : (chainGridGraph N cfg .kljn).Reachable (j, .leftLine) (j, .leftKLJN) := by
      have hbox : (filterBoxGraph (cfg j) .kljn).Reachable .leftLine .leftKLJN := by
        rw [hcj]
        exact filterBox_state2_kljn_taps.1
      exact box_reachable_lift hbox
    exact hstart.trans (hwire.trans hend)

/-- Two distinct hosts can never connect their Left KLJN units to each other in the KLJN band. -/
theorem kljn_left_left_reachable_iff (N : ℕ) (cfg : Fin (N + 1) → HostState)
    (i j : Fin (N + 1)) :
    (chainGridGraph N cfg .kljn).Reachable (i, .leftKLJN) (j, .leftKLJN) ↔ i = j := by
  constructor
  · intro hr
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hr.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    cases hci : cfg i
    · have hEq := eq_of_reachable_of_isolated (inactive_leftKLJN_isolated N cfg hci) hr
      exact hne (congrArg Prod.fst hEq)
    · have hiff := isLeftOf_iff_of_reachable hci hr
      have h1 : isLeftOf i (i, .leftKLJN) := Or.inr ⟨rfl, Or.inl rfl⟩
      have h2 : ¬ isLeftOf i (j, .leftKLJN) := by
        rintro (h | ⟨heq, _⟩)
        · exact not_lt_of_gt hlt h
        · exact ne_of_gt hlt heq
      exact h2 (hiff.mp h1)
  · rintro rfl
    exact Reachable.refl _

/-- Two distinct hosts can never connect their Right KLJN units to each other in the KLJN band. -/
theorem kljn_right_right_reachable_iff (N : ℕ) (cfg : Fin (N + 1) → HostState)
    (i j : Fin (N + 1)) :
    (chainGridGraph N cfg .kljn).Reachable (i, .rightKLJN) (j, .rightKLJN) ↔ i = j := by
  constructor
  · intro hr
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hr.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    cases hcj : cfg j
    · have hEq := eq_of_reachable_of_isolated (inactive_rightKLJN_isolated N cfg hcj) hr.symm
      exact hne (congrArg Prod.fst hEq).symm
    · have hiff := isLeftOf_iff_of_reachable hcj hr
      have h1 : isLeftOf j (i, .rightKLJN) := Or.inl hlt
      have h2 : ¬ isLeftOf j (j, .rightKLJN) := by
        rintro (h | ⟨_, hnode⟩)
        · exact lt_irrefl j h
        · rcases hnode with h' | h' <;> cases h'
      exact h2 (hiff.mp h1)
  · rintro rfl
    exact Reachable.refl _

/-- Peer-to-peer uniqueness: each host's Right KLJN unit connects to at most one partner's Left KLJN
unit under any filter-box configuration `cfg`. -/
theorem kljn_rightKLJN_unique_partner {N : ℕ} {cfg : Fin (N + 1) → HostState}
    {i j₁ j₂ : Fin (N + 1)}
    (h1 : (chainGridGraph N cfg .kljn).Reachable (i, .rightKLJN) (j₁, .leftKLJN))
    (h2 : (chainGridGraph N cfg .kljn).Reachable (i, .rightKLJN) (j₂, .leftKLJN)) :
    j₁ = j₂ :=
  (kljn_left_left_reachable_iff N cfg j₁ j₂).mp (h1.symm.trans h2)

/-- Peer-to-peer uniqueness: each host's Left KLJN unit connects to at most one partner's Right KLJN
unit under any filter-box configuration `cfg`. -/
theorem kljn_leftKLJN_unique_partner {N : ℕ} {cfg : Fin (N + 1) → HostState}
    {i₁ i₂ j : Fin (N + 1)}
    (h1 : (chainGridGraph N cfg .kljn).Reachable (i₁, .rightKLJN) (j, .leftKLJN))
    (h2 : (chainGridGraph N cfg .kljn).Reachable (i₂, .rightKLJN) (j, .leftKLJN)) :
    i₁ = i₂ :=
  (kljn_right_right_reachable_iff N cfg i₁ i₂).mp (h1.trans h2.symm)

/-- Non-overlapping loops (`paper.md`, Section 2.1): any two distinct KLJN loops `(i₁, j₁)` and
`(i₂, j₂)` realized simultaneously by a switching configuration `cfg` are non-overlapping
(`j₁ ≤ i₂ ∨ j₂ ≤ i₁`). -/
theorem kljn_active_loops_nonoverlapping {N : ℕ} {cfg : Fin (N + 1) → HostState}
    {i₁ j₁ i₂ j₂ : Fin (N + 1)}
    (h1 : (chainGridGraph N cfg .kljn).Reachable (i₁, .rightKLJN) (j₁, .leftKLJN))
    (h2 : (chainGridGraph N cfg .kljn).Reachable (i₂, .rightKLJN) (j₂, .leftKLJN))
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    j₁ ≤ i₂ ∨ j₂ ≤ i₁ := by
  have ⟨hlt1, hi1, hj1, hmid1⟩ := (kljn_right_left_reachable_iff N cfg i₁ j₁).mp h1
  have ⟨hlt2, hi2, hj2, hmid2⟩ := (kljn_right_left_reachable_iff N cfg i₂ j₂).mp h2
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · left
    by_contra hnot
    have hi2_lt_j1 : i₂ < j₁ := not_le.mp hnot
    have hst : cfg i₂ = .state1 := hmid1 i₂ hlt hi2_lt_j1
    rw [hi2] at hst
    cases hst
  · exact False.elim (hne (Prod.ext rfl (kljn_rightKLJN_unique_partner h1 h2)))
  · right
    by_contra hnot
    have hi1_lt_j2 : i₁ < j₂ := not_le.mp hnot
    have hst : cfg i₁ = .state1 := hmid2 i₁ hgt hi1_lt_j2
    rw [hi1] at hst
    cases hst

/-- Figure 7 specialization (`paper.md`, Section 2.2.1): when every host is active (`State 2`),
the realized KLJN loops are precisely the `N` simultaneous nearest-neighbor pairs `(i, i + 1)`. -/
theorem allActive_kljn_loops (N : ℕ) (i j : Fin (N + 1)) :
    (chainGridGraph N (fun _ ↦ .state2) .kljn).Reachable (i, .rightKLJN) (j, .leftKLJN) ↔
      i.val + 1 = j.val := by
  rw [kljn_right_left_reachable_iff]
  constructor
  · rintro ⟨hij, _, _, hmid⟩
    by_contra hne
    have hlt : i.val + 1 < j.val := lt_of_le_of_ne hij hne
    let k : Fin (N + 1) := ⟨i.val + 1, by omega⟩
    have hbad : HostState.state2 = HostState.state1 := hmid k (by change i.val < i.val + 1; omega)
      (by change i.val + 1 < j.val; exact hlt)
    cases hbad
  · intro h
    refine ⟨by change i.val < j.val; omega, rfl, rfl, ?_⟩
    intro k hik hkj
    change i.val < k.val at hik
    change k.val < j.val at hkj
    omega

/-- Figure 13 specialization (`paper.md`, Sections 2.1 and 2.2.1): for `N ≥ 1`, setting only the
first host `0` and last host `N` to `State 2` and all intermediate hosts `1, …, N - 1` to `State 1`
realizes the single KLJN loop `(0, N)`. -/
theorem endpointsOnly_kljn_loops {N : ℕ} (hN : 1 ≤ N) (i j : Fin (N + 1)) :
    (chainGridGraph N (fun k ↦ if k.val = 0 ∨ k.val = N then .state2 else .state1) .kljn).Reachable
        (i, .rightKLJN) (j, .leftKLJN) ↔
      i.val = 0 ∧ j.val = N := by
  rw [kljn_right_left_reachable_iff]
  constructor
  · rintro ⟨hij, hci, hcj, _⟩
    change i.val < j.val at hij
    have hi : i.val = 0 ∨ i.val = N := by
      by_cases h : i.val = 0 ∨ i.val = N
      · exact h
      · simp only [h, ↓reduceIte] at hci; cases hci
    have hj : j.val = 0 ∨ j.val = N := by
      by_cases h : j.val = 0 ∨ j.val = N
      · exact h
      · simp only [h, ↓reduceIte] at hcj; cases hcj
    omega
  · rintro ⟨hi, hj⟩
    refine ⟨by change i.val < j.val; omega, ?_, ?_, ?_⟩
    · simp [hi]
    · simp [hj]
    · intro k hik hkj
      change i.val < k.val at hik
      change k.val < j.val at hkj
      have hk0 : k.val ≠ 0 := by omega
      have hkN : k.val ≠ N := by omega
      simp [hk0, hkN]

end Papers.arxiv_1303_3262
