module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K Befekadu, "On a connection
   between the reliability of multi-channel systems and the notion of controlled-invariance
   entropy", arXiv:1302.2386, https://arxiv.org/abs/1302.2386. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1302_2386.System
public import Papers.arxiv_1302_2386.GeometricControl

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Refutations and Non-Vacuity Witnesses for Corollary 1 and Theorem 2

Formal disproofs (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`)
of the false multi-channel controlled-invariance claims in Section 2.2 of *On a connection
between the reliability of multi-channel systems and the notion of controlled-invariance
entropy* (`arXiv:1302.2386`), paired with concrete non-vacuity witnesses showing that all standing
and local hypotheses are jointly satisfiable on genuine non-degenerate systems:

1. **Simultaneous feedback-friend obstruction and Corollary 1 refutation**:
   - `eq8_nonlinear_friend_implies_isAInvariant` and
     `eq8_simultaneous_friend_implies_isAInvariant` prove that any subspace admitting a single
     (nonlinear or linear) state-feedback map valid simultaneously across all fault modes must
     already be open-loop $(A)$-invariant.
   - `corollary1_standing_hypotheses_nonvacuous`, `corollary1_concrete_eq8_set_empty`,
     `corollary1_disproof`, and `corollary1_disproof_proper` exhibit $2$-state and strict-$3$-state
     $2$-channel systems with proper nontrivial $(A, B_{\neg j})$-invariant subspaces for every
     mode whose simultaneous feedback set is empty.
2. **Refutations of Theorem 2**:
   - `theorem2_standing_hypotheses_nonvacuous`: a $5$-state, $2$-channel system with proper
     nontrivial $3$-dimensional state constraint $\mathscr{X}$ where both channelwise supremal
     subspaces $\mathscr{V}_0^*, \mathscr{V}_1^*$ and their intersection are nonzero.
   - `theorem2_lattice_disproof`: $\{\mathscr{V}_0^*, \mathscr{V}_1^*\}$ is an antichain of
     size $2$ closed under neither $+$ nor $\cap$, so it does not form a lattice.
   - `theorem2_eq9_uniqueness_disproof` and `theorem2_eq9_uniqueness_disproof_fullSpace`: the
     intersection family $\tilde{\mathscr{V}}$ is not a singleton (even among nonzero subspaces).
   - `theorem2_range_and_formula_disproof`: $\mathrm{Im} B_0 \not\subseteq \mathscr{V}_0^*$,
     disproving both the range inclusion and the closed-loop characterization of
     $\mathscr{V}_j^*$.
   - `theorem2_gap_compactness_disproof`: an explicit sequence of $(A, B)$-invariant lines in
     $\mathbb{R}^2$ converging to a non-$(A, B)$-invariant limit line in the gap metric
     `euclideanSubspaceGap`, proving non-closedness and non-compactness.

## Main declarations

- `Papers.arxiv_1302_2386.eq8_nonlinear_friend_implies_isAInvariant`,
  `Papers.arxiv_1302_2386.eq8_simultaneous_friend_implies_isAInvariant`,
  `Papers.arxiv_1302_2386.corollary1_standing_hypotheses_nonvacuous`,
  `Papers.arxiv_1302_2386.corollary1_concrete_eq8_set_empty`,
  `Papers.arxiv_1302_2386.corollary1_disproof`,
  `Papers.arxiv_1302_2386.corollary1_disproof_proper`.
- `Papers.arxiv_1302_2386.theorem2_standing_hypotheses_nonvacuous`,
  `Papers.arxiv_1302_2386.theorem2_lattice_disproof`,
  `Papers.arxiv_1302_2386.channelInfSubspaceFamily`,
  `Papers.arxiv_1302_2386.theorem2_eq9_uniqueness_disproof`,
  `Papers.arxiv_1302_2386.theorem2_eq9_uniqueness_disproof_fullSpace`,
  `Papers.arxiv_1302_2386.theorem2_range_and_formula_disproof`,
  `Papers.arxiv_1302_2386.theorem2_gap_compactness_disproof`.

## Source correspondence

- `main.tex` (`\label{sec:Prelim}`, lines 208–239):
  - Corollary 1 (`\label{C1}`, Eq. (8), lines 208–213): refuted by
    `eq8_simultaneous_friend_implies_isAInvariant`, `eq8_nonlinear_friend_implies_isAInvariant`,
    `corollary1_concrete_eq8_set_empty`, `corollary1_disproof`, and `corollary1_disproof_proper`.
  - Theorem 2 (`\label{T2}`, Eqs. (9)–(12), lines 218–239): refuted by
    `theorem2_lattice_disproof`, `theorem2_eq9_uniqueness_disproof`,
    `theorem2_eq9_uniqueness_disproof_fullSpace`, `theorem2_range_and_formula_disproof`, and
    `theorem2_gap_compactness_disproof`.

## Formalization Notes

See `Papers/arxiv_1302_2386/README.md` (`## Refuted Key Results` and `## Formalization Notes`) for
full mathematical documentation of the refuted claims in Corollary 1 and Theorem 2.
-/

public section

namespace Papers.arxiv_1302_2386

open scoped Matrix

private lemma mem_span_apply_eq_zero {n : ℕ} {S : Set (Fin n → ℝ)} {i : Fin n}
    (hS : ∀ v ∈ S, v i = 0) {x : Fin n → ℝ} (hx : x ∈ Submodule.span ℝ S) : x i = 0 := by
  have hle : Submodule.span ℝ S ≤ LinearMap.ker (LinearMap.proj (R := ℝ) i) :=
    Submodule.span_le.mpr fun v hv ↦ hS v hv
  exact hle hx

/-! ### 1. Simultaneous feedback obstruction and Corollary 1 refutation -/

section Corollary1Refutation

/-- Any feedback map (possibly nonlinear) that keeps a subspace `V` closed-loop invariant under
every channel failure mode as well as the nominal mode forces `V` to be open-loop
$(A)$-invariant. -/
theorem eq8_nonlinear_friend_implies_isAInvariant {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {V : Submodule ℝ (Fin n → ℝ)}
    (hK : ∃ Kmap : (Fin n → ℝ) → (∀ i : Fin N, Fin (r i) → ℝ),
      ∀ j : Option (Fin N), ∀ v ∈ V,
        A *ᵥ v + ∑ i ∈ activeChannels N j, B i *ᵥ Kmap v i ∈ V) :
    IsAInvariant A V := by
  obtain ⟨Kmap, hKmap⟩ := hK
  rw [isAInvariant_iff_forall]
  intro v hv
  have hnone : A *ᵥ v + ∑ i : Fin N, B i *ᵥ Kmap v i ∈ V := by
    simpa [activeChannels_none] using hKmap none v hv
  have hterm : ∀ i₀ : Fin N, B i₀ *ᵥ Kmap v i₀ ∈ V := by
    intro i₀
    have hsome : A *ᵥ v + ∑ i ∈ Finset.univ.erase i₀, B i *ᵥ Kmap v i ∈ V := by
      simpa [activeChannels_some] using hKmap (some i₀) v hv
    have hsplit :
        (A *ᵥ v + ∑ i : Fin N, B i *ᵥ Kmap v i) -
          (A *ᵥ v + ∑ i ∈ Finset.univ.erase i₀, B i *ᵥ Kmap v i) = B i₀ *ᵥ Kmap v i₀ := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ B i *ᵥ Kmap v i) (Finset.mem_univ i₀)]
      abel
    rw [← hsplit]
    exact V.sub_mem hnone hsome
  have hsum : (∑ i : Fin N, B i *ᵥ Kmap v i) ∈ V := V.sum_mem fun i _ ↦ hterm i
  have hdiff :
      (A *ᵥ v + ∑ i : Fin N, B i *ᵥ Kmap v i) - ∑ i : Fin N, B i *ᵥ Kmap v i = A *ᵥ v := by
    abel
  rw [← hdiff]
  exact V.sub_mem hnone hsum

/-- Any single linear state-feedback tuple that is a channel friend for `V` simultaneously across
all fault modes and the nominal mode forces `V` to be open-loop $(A)$-invariant. -/
theorem eq8_simultaneous_friend_implies_isAInvariant {n N : ℕ} {r : Fin N → ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ}
    {V : Submodule ℝ (Fin n → ℝ)}
    (hK : ∃ K : ∀ i : Fin N, Matrix (Fin (r i)) (Fin n) ℝ,
      ∀ j : Option (Fin N), IsChannelFriend A B j V K) :
    IsAInvariant A V := by
  obtain ⟨K, hK⟩ := hK
  refine eq8_nonlinear_friend_implies_isAInvariant (B := B) ⟨fun v i ↦ K i *ᵥ v, fun j v hv ↦ ?_⟩
  have hj := isChannelFriend_iff_forall.mp (hK j) v hv
  simpa only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.mulVec_mulVec] using hj

/-- State matrix for the $2$-state, $2$-channel counterexample sending $e_0$ to $e_1$ and $e_1$
to $0$. -/
def cor1CounterexampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Defining formula for `cor1CounterexampleA`. -/
theorem cor1CounterexampleA_def :
    cor1CounterexampleA = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0 := by
  rw [cor1CounterexampleA]

/-- Entry evaluation for `cor1CounterexampleA`. -/
@[simp, grind =]
lemma cor1CounterexampleA_apply (i j : Fin 2) :
    cor1CounterexampleA i j = if i = 1 ∧ j = 0 then (1 : ℝ) else 0 := by
  rw [cor1CounterexampleA_def]; rfl

/-- Input matrices for the $2$-state, $2$-channel counterexample with identical input vector
$e_1$ in both channels. -/
def cor1CounterexampleB (_ : Fin 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Defining formula for `cor1CounterexampleB`. -/
theorem cor1CounterexampleB_def (k : Fin 2) :
    cor1CounterexampleB k = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
      if i = 1 then (1 : ℝ) else 0 := by
  rw [cor1CounterexampleB]

/-- Entry evaluation for `cor1CounterexampleB`. -/
@[simp, grind =]
lemma cor1CounterexampleB_apply (k i : Fin 2) (j : Fin 1) :
    cor1CounterexampleB k i j = if i = 1 then (1 : ℝ) else 0 := by
  rw [cor1CounterexampleB_def]; rfl

/-- Coordinate line spanned by $e_0$ in $\mathbb{R}^2$. -/
def cor1CounterexampleV : Submodule ℝ (Fin 2 → ℝ) :=
  Submodule.span ℝ {Pi.single (0 : Fin 2) (1 : ℝ)}

/-- Defining span formula for `cor1CounterexampleV`. -/
theorem cor1CounterexampleV_def :
    cor1CounterexampleV = Submodule.span ℝ {Pi.single (0 : Fin 2) (1 : ℝ)} := by
  rw [cor1CounterexampleV]

private lemma mem_cor1CounterexampleV_iff {x : Fin 2 → ℝ} :
    x ∈ cor1CounterexampleV ↔ x 1 = 0 := by
  rw [cor1CounterexampleV_def]
  constructor
  · intro hx
    refine mem_span_apply_eq_zero (fun v hv ↦ ?_) hx
    rcases Set.mem_singleton_iff.mp hv with rfl
    simp
  · intro hx1
    have hxeq : x = x 0 • Pi.single (0 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hx1]
    rw [hxeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma cor1CounterexampleA_mulVec_single0 :
    cor1CounterexampleA *ᵥ Pi.single (0 : Fin 2) (1 : ℝ) = Pi.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

private lemma cor1CounterexampleV_not_isAInvariant :
    ¬ IsAInvariant cor1CounterexampleA cor1CounterexampleV := by
  intro hA
  have hmem : Pi.single (0 : Fin 2) (1 : ℝ) ∈ cor1CounterexampleV := by
    rw [cor1CounterexampleV_def]
    exact Submodule.subset_span rfl
  have hAv := isAInvariant_iff_forall.mp hA _ hmem
  rw [cor1CounterexampleA_mulVec_single0, mem_cor1CounterexampleV_iff] at hAv
  simp at hAv

/-- Non-vacuity of the standing and local hypotheses of the simultaneous-feedback claim:
the $2$-state, $2$-channel counterexample has nonempty admissible controls, a proper nontrivial
subspace $V$ strictly between $\bot$ and $\top$, and $(A, B_{\neg j})$-invariance for every
mode $j$. -/
theorem corollary1_standing_hypotheses_nonvacuous :
    (AdmissibleControlSet (fun _ : Fin 2 ↦ (Set.univ : Set (Fin 1 → ℝ)))).Nonempty ∧
      ⊥ < cor1CounterexampleV ∧ cor1CounterexampleV < (⊤ : Submodule ℝ (Fin 2 → ℝ)) ∧
      ∀ j : Option (Fin 2),
        IsNegChannelInvariant cor1CounterexampleA cor1CounterexampleB j cor1CounterexampleV := by
  refine ⟨⟨0, zero_mem_admissibleControlSet fun _ ↦ Set.mem_univ _⟩, ?_, ?_, ?_⟩
  · refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
    have hmem : Pi.single (0 : Fin 2) (1 : ℝ) ∈ cor1CounterexampleV := by
      rw [cor1CounterexampleV_def]
      exact Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp at h0
  · refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hmem : Pi.single (1 : Fin 2) (1 : ℝ) ∈ cor1CounterexampleV := by
      rw [htop]
      exact Submodule.mem_top
    rw [mem_cor1CounterexampleV_iff] at hmem
    simp at hmem
  · intro j
    have hact : ∃ i₀ : Fin 2, i₀ ∈ activeChannels 2 j := by
      rcases j with _ | j
      · exact ⟨0, by simp⟩
      · fin_cases j
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
    obtain ⟨i₀, hi₀⟩ := hact
    rw [isNegChannelInvariant_iff_isControlledInvariant, isControlledInvariant_iff_forall]
    intro v hv
    have hv1 : v 1 = 0 := mem_cor1CounterexampleV_iff.mp hv
    have hAv : cor1CounterexampleA *ᵥ v = v 0 • Pi.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    let u : NegChannelIdx 2 (fun _ ↦ 1) j → ℝ := fun col ↦
      if col.1.1 = i₀ then -(v 0) else 0
    refine ⟨u, ?_⟩
    have hBu : negBlockMatrix cor1CounterexampleB j *ᵥ u =
        -(v 0) • Pi.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      have hsingle :
          (∑ p : { i : Fin 2 // i ∈ activeChannels 2 j },
              ∑ k : Fin 1, negBlockMatrix cor1CounterexampleB j i ⟨p, k⟩ * u ⟨p, k⟩) =
            negBlockMatrix cor1CounterexampleB j i ⟨⟨i₀, hi₀⟩, 0⟩ * u ⟨⟨i₀, hi₀⟩, 0⟩ := by
        rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
        · simp
        · intro p _ hp
          have hne : p.1 ≠ i₀ := fun h ↦ hp (Subtype.ext h)
          simp [u, hne]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      rw [hsingle, negBlockMatrix_apply]
      fin_cases i <;> simp [u]
    rw [hAv, hBu, ← add_smul, add_neg_cancel, zero_smul]
    exact cor1CounterexampleV.zero_mem

/-- No simultaneous channel feedback tuple exists on the $2$-state, $2$-channel counterexample. -/
theorem corollary1_concrete_eq8_set_empty :
    { K : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℝ |
      ∀ j : Option (Fin 2),
        IsChannelFriend cor1CounterexampleA cor1CounterexampleB j
          cor1CounterexampleV K } = ∅ := by
  ext K
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hK
  exact cor1CounterexampleV_not_isAInvariant
    (eq8_simultaneous_friend_implies_isAInvariant ⟨K, hK⟩)

/-- Literal disproof of the universal simultaneous-feedback claim under all standing
hypotheses. -/
theorem corollary1_disproof :
    ¬ (∀ (n N : ℕ), 0 < n → 0 < N → ∀ (r : Fin N → ℕ), (∀ i, 0 < r i) →
        ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
          (X : Submodule ℝ (Fin n → ℝ)), X ≠ ⊥ →
          ∀ (U : ∀ i : Fin N, Set (Fin (r i) → ℝ)), (∀ i, U i = Set.univ) →
            ∀ (V : Submodule ℝ (Fin n → ℝ)), V ≤ X →
              (∀ j : Option (Fin N), IsNegChannelInvariant A B j V) →
              ∃ Kset : Set (∀ i : Fin N, Matrix (Fin (r i)) (Fin n) ℝ),
                Kset.Nonempty ∧ ∀ K ∈ Kset, ∀ j : Option (Fin N), IsChannelFriend A B j V K) := by
  intro h
  have hstat := corollary1_standing_hypotheses_nonvacuous
  have hXne : (⊤ : Submodule ℝ (Fin 2 → ℝ)) ≠ ⊥ := by
    intro htop
    exact hstat.2.2.1.ne (le_antisymm le_top (htop ▸ bot_le))
  obtain ⟨Kset, ⟨K, hKmem⟩, hKall⟩ :=
    h 2 2 (by norm_num) (by norm_num) (fun _ ↦ 1) (fun _ ↦ by norm_num)
      cor1CounterexampleA cor1CounterexampleB ⊤ hXne (fun _ ↦ Set.univ) (fun _ ↦ rfl)
      cor1CounterexampleV le_top hstat.2.2.2
  have hmem : K ∈ { K : ∀ i : Fin 2, Matrix (Fin 1) (Fin 2) ℝ |
      ∀ j : Option (Fin 2),
        IsChannelFriend cor1CounterexampleA cor1CounterexampleB j cor1CounterexampleV K } :=
    hKall K hKmem
  rw [corollary1_concrete_eq8_set_empty] at hmem
  exact hmem

/-- Strengthened disproof of Corollary 1 enforcing strict proper subspace inclusions
`⊥ < V ∧ V < X ∧ X < ⊤` matching literal `⊂` notation on both `X ⊂ ℝ^n` and `V ⊂ X`. -/
theorem corollary1_disproof_proper :
    ¬ (∀ (n N : ℕ), 0 < n → 0 < N → ∀ (r : Fin N → ℕ), (∀ i, 0 < r i) →
        ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ)
          (X : Submodule ℝ (Fin n → ℝ)), ⊥ < X → X < ⊤ →
          ∀ (U : ∀ i : Fin N, Set (Fin (r i) → ℝ)), (∀ i, U i = Set.univ) →
            ∀ (V : Submodule ℝ (Fin n → ℝ)), ⊥ < V → V < X →
              (∀ j : Option (Fin N), IsNegChannelInvariant A B j V) →
              ∃ Kset : Set (∀ i : Fin N, Matrix (Fin (r i)) (Fin n) ℝ),
                Kset.Nonempty ∧ ∀ K ∈ Kset, ∀ j : Option (Fin N), IsChannelFriend A B j V K) := by
  intro h
  let A3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let B3 : Fin 2 → Matrix (Fin 3) (Fin 1) ℝ :=
    fun _ ↦ Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let X3 : Submodule ℝ (Fin 3 → ℝ) :=
    Submodule.span ℝ {Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1}
  let V3 : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {Pi.single (0 : Fin 3) (1 : ℝ)}
  have hmemX3 : ∀ x : Fin 3 → ℝ, x ∈ X3 ↔ x 2 = 0 := by
    intro x
    refine ⟨fun hx ↦ mem_span_apply_eq_zero (fun v hv ↦ ?_) hx, fun hx2 ↦ ?_⟩
    · rcases hv with rfl | rfl <;> simp
    · have hxeq : x =
          x 0 • Pi.single (0 : Fin 3) (1 : ℝ) + x 1 • Pi.single (1 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [hx2]
      rw [hxeq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hmemV3 : ∀ x : Fin 3 → ℝ, x ∈ V3 ↔ x 1 = 0 ∧ x 2 = 0 := by
    intro x
    refine ⟨fun hx ↦ ⟨mem_span_apply_eq_zero (fun v hv ↦ ?_) hx,
        mem_span_apply_eq_zero (fun v hv ↦ ?_) hx⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hv with rfl; simp
    · rcases Set.mem_singleton_iff.mp hv with rfl; simp
    · have hxeq : x = x 0 • Pi.single (0 : Fin 3) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [hx1, hx2]
      rw [hxeq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hbotV : ⊥ < V3 := by
    refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
    have h0 : Pi.single (0 : Fin 3) (1 : ℝ) ∈ V3 := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at h0
    simpa using congrFun h0 0
  have hVX : V3 < X3 := by
    refine lt_of_le_of_ne (fun x hx ↦ (hmemX3 x).mpr (hmemV3 x |>.mp hx).2) fun heq ↦ ?_
    have h1 : Pi.single (1 : Fin 3) (1 : ℝ) ∈ V3 := by
      rw [heq, hmemX3]; simp
    simpa using (hmemV3 _).mp h1 |>.1
  have hbotX : ⊥ < X3 := lt_trans hbotV hVX
  have hXtop : X3 < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have h2 : Pi.single (2 : Fin 3) (1 : ℝ) ∈ X3 := htop ▸ Submodule.mem_top
    simpa using (hmemX3 _).mp h2
  have hinv : ∀ j : Option (Fin 2), IsNegChannelInvariant A3 B3 j V3 := by
    intro j
    have hact : ∃ i₀ : Fin 2, i₀ ∈ activeChannels 2 j := by
      rcases j with _ | j
      · exact ⟨0, by simp⟩
      · fin_cases j
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
    obtain ⟨i₀, hi₀⟩ := hact
    rw [isNegChannelInvariant_iff_isControlledInvariant, isControlledInvariant_iff_forall]
    intro v hv
    have hAv : A3 *ᵥ v = v 0 • Pi.single (1 : Fin 3) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [A3, Matrix.mulVec, dotProduct]
    let u : NegChannelIdx 2 (fun _ ↦ 1) j → ℝ := fun col ↦
      if col.1.1 = i₀ then -(v 0) else 0
    refine ⟨u, ?_⟩
    have hBu : negBlockMatrix B3 j *ᵥ u = -(v 0) • Pi.single (1 : Fin 3) (1 : ℝ) := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      have hsingle :
          (∑ p : { i : Fin 2 // i ∈ activeChannels 2 j },
              ∑ k : Fin 1, negBlockMatrix B3 j i ⟨p, k⟩ * u ⟨p, k⟩) =
            negBlockMatrix B3 j i ⟨⟨i₀, hi₀⟩, 0⟩ * u ⟨⟨i₀, hi₀⟩, 0⟩ := by
        rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
        · simp
        · intro p _ hp
          have hne : p.1 ≠ i₀ := fun h ↦ hp (Subtype.ext h)
          simp [u, hne]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      rw [hsingle, negBlockMatrix_apply]
      fin_cases i <;> simp [u, B3]
    rw [hAv, hBu, ← add_smul, add_neg_cancel, zero_smul]
    exact V3.zero_mem
  obtain ⟨Kset, ⟨K, hKmem⟩, hKall⟩ :=
    h 3 2 (by norm_num) (by norm_num) (fun _ ↦ 1) (fun _ ↦ by norm_num)
      A3 B3 X3 hbotX hXtop (fun _ ↦ Set.univ) (fun _ ↦ rfl) V3 hbotV hVX hinv
  have hAinv : IsAInvariant A3 V3 :=
    eq8_simultaneous_friend_implies_isAInvariant ⟨K, hKall K hKmem⟩
  have hAe0 := isAInvariant_iff_forall.mp hAinv (Pi.single 0 1) (Submodule.subset_span rfl)
  have hAe0_eq : A3 *ᵥ Pi.single (0 : Fin 3) (1 : ℝ) = Pi.single (1 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [A3, Matrix.mulVec, dotProduct]
  rw [hAe0_eq, hmemV3] at hAe0
  simp at hAe0

end Corollary1Refutation

/-! ### 2. Refutations of Theorem 2 -/

section Theorem2Refutation

/-- State matrix for the $5$-state, $2$-channel counterexample sending $e_0 \mapsto e_3$,
$e_1 \mapsto e_4$, and $e_2, e_3, e_4 \mapsto 0$. -/
def thm2CounterexampleA : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun row col ↦ if (row = 3 ∧ col = 0) ∨ (row = 4 ∧ col = 1) then 1 else 0

/-- Defining formula for `thm2CounterexampleA`. -/
theorem thm2CounterexampleA_def :
    thm2CounterexampleA = Matrix.of fun row col : Fin 5 ↦
      if (row = 3 ∧ col = 0) ∨ (row = 4 ∧ col = 1) then (1 : ℝ) else 0 := by
  rw [thm2CounterexampleA]

/-- Entry evaluation for `thm2CounterexampleA`. -/
@[simp, grind =]
lemma thm2CounterexampleA_apply (row col : Fin 5) :
    thm2CounterexampleA row col =
      if (row = 3 ∧ col = 0) ∨ (row = 4 ∧ col = 1) then (1 : ℝ) else 0 := by
  rw [thm2CounterexampleA_def]; rfl

/-- Input matrices for the $5$-state, $2$-channel counterexample with $B_0 = e_3$ and
$B_1 = e_4$. -/
def thm2CounterexampleB (i : Fin 2) : Matrix (Fin 5) (Fin 1) ℝ :=
  if i = 0 then Matrix.of fun row _ ↦ if row = 3 then 1 else 0
  else Matrix.of fun row _ ↦ if row = 4 then 1 else 0

/-- Defining formula for `thm2CounterexampleB`. -/
theorem thm2CounterexampleB_def (i : Fin 2) :
    thm2CounterexampleB i =
      if i = 0 then Matrix.of fun (row : Fin 5) (_ : Fin 1) ↦ if row = 3 then (1 : ℝ) else 0
      else Matrix.of fun (row : Fin 5) (_ : Fin 1) ↦ if row = 4 then (1 : ℝ) else 0 := by
  rw [thm2CounterexampleB]

/-- Entry evaluation for `thm2CounterexampleB`. -/
@[simp, grind =]
lemma thm2CounterexampleB_apply (i : Fin 2) (row : Fin 5) (col : Fin 1) :
    thm2CounterexampleB i row col =
      if i = 0 then (if row = 3 then (1 : ℝ) else 0)
      else (if row = 4 then (1 : ℝ) else 0) := by
  rw [thm2CounterexampleB_def]
  by_cases hi : i = 0 <;> simp [hi]

/-- Proper $3$-dimensional state constraint subspace $\mathrm{span}\{e_0, e_1, e_2\}$ in
$\mathbb{R}^5$. -/
def thm2CounterexampleX : Submodule ℝ (Fin 5 → ℝ) :=
  Submodule.span ℝ {Pi.single (0 : Fin 5) (1 : ℝ), Pi.single 1 1, Pi.single 2 1}

/-- Defining span formula for `thm2CounterexampleX`. -/
theorem thm2CounterexampleX_def :
    thm2CounterexampleX =
      Submodule.span ℝ {Pi.single (0 : Fin 5) (1 : ℝ), Pi.single 1 1, Pi.single 2 1} := by
  rw [thm2CounterexampleX]

private lemma mem_thm2CounterexampleX_iff {x : Fin 5 → ℝ} :
    x ∈ thm2CounterexampleX ↔ x 3 = 0 ∧ x 4 = 0 := by
  rw [thm2CounterexampleX_def]
  constructor
  · intro hx
    refine ⟨mem_span_apply_eq_zero (fun v hv ↦ ?_) hx, mem_span_apply_eq_zero (fun v hv ↦ ?_) hx⟩
    · rcases hv with rfl | rfl | rfl <;> simp
    · rcases hv with rfl | rfl | rfl <;> simp
  · rintro ⟨hx3, hx4⟩
    have hxeq : x =
        x 0 • Pi.single (0 : Fin 5) (1 : ℝ) + x 1 • Pi.single (1 : Fin 5) (1 : ℝ) +
          x 2 • Pi.single (2 : Fin 5) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hx3, hx4]
    rw [hxeq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

private lemma mem_span_e1_e2_iff {x : Fin 5 → ℝ} :
    x ∈ Submodule.span ℝ {Pi.single (1 : Fin 5) (1 : ℝ), Pi.single 2 1} ↔
      x 0 = 0 ∧ x 3 = 0 ∧ x 4 = 0 := by
  constructor
  · intro hx
    refine ⟨mem_span_apply_eq_zero (fun v hv ↦ ?_) hx,
      mem_span_apply_eq_zero (fun v hv ↦ ?_) hx,
      mem_span_apply_eq_zero (fun v hv ↦ ?_) hx⟩
    · rcases hv with rfl | rfl <;> simp
    · rcases hv with rfl | rfl <;> simp
    · rcases hv with rfl | rfl <;> simp
  · rintro ⟨hx0, hx3, hx4⟩
    have hxeq : x =
        x 1 • Pi.single (1 : Fin 5) (1 : ℝ) + x 2 • Pi.single (2 : Fin 5) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hx0, hx3, hx4]
    rw [hxeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma mem_span_e0_e2_iff {x : Fin 5 → ℝ} :
    x ∈ Submodule.span ℝ {Pi.single (0 : Fin 5) (1 : ℝ), Pi.single 2 1} ↔
      x 1 = 0 ∧ x 3 = 0 ∧ x 4 = 0 := by
  constructor
  · intro hx
    refine ⟨mem_span_apply_eq_zero (fun v hv ↦ ?_) hx,
      mem_span_apply_eq_zero (fun v hv ↦ ?_) hx,
      mem_span_apply_eq_zero (fun v hv ↦ ?_) hx⟩
    · rcases hv with rfl | rfl <;> simp
    · rcases hv with rfl | rfl <;> simp
    · rcases hv with rfl | rfl <;> simp
  · rintro ⟨hx1, hx3, hx4⟩
    have hxeq : x =
        x 0 • Pi.single (0 : Fin 5) (1 : ℝ) + x 2 • Pi.single (2 : Fin 5) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hx1, hx3, hx4]
    rw [hxeq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma mem_span_e2_iff {x : Fin 5 → ℝ} :
    x ∈ Submodule.span ℝ {Pi.single (2 : Fin 5) (1 : ℝ)} ↔
      x 0 = 0 ∧ x 1 = 0 ∧ x 3 = 0 ∧ x 4 = 0 := by
  constructor
  · intro hx
    refine ⟨mem_span_apply_eq_zero (fun v hv ↦ ?_) hx,
      mem_span_apply_eq_zero (fun v hv ↦ ?_) hx,
      mem_span_apply_eq_zero (fun v hv ↦ ?_) hx,
      mem_span_apply_eq_zero (fun v hv ↦ ?_) hx⟩
    · rcases Set.mem_singleton_iff.mp hv with rfl; simp
    · rcases Set.mem_singleton_iff.mp hv with rfl; simp
    · rcases Set.mem_singleton_iff.mp hv with rfl; simp
    · rcases Set.mem_singleton_iff.mp hv with rfl; simp
  · rintro ⟨hx0, hx1, hx3, hx4⟩
    have hxeq : x = x 2 • Pi.single (2 : Fin 5) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hx0, hx1, hx3, hx4]
    rw [hxeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma thm2A_mulVec_apply_three (v : Fin 5 → ℝ) :
    (thm2CounterexampleA *ᵥ v) 3 = v 0 := by
  simp [Matrix.mulVec, dotProduct]

private lemma thm2A_mulVec_apply_four (v : Fin 5 → ℝ) :
    (thm2CounterexampleA *ᵥ v) 4 = v 1 := by
  simp [Matrix.mulVec, dotProduct]

private lemma negInputRange_thm2_zero :
    negInputRange thm2CounterexampleB (some 0) =
      LinearMap.range (thm2CounterexampleB 1).mulVecLin := by
  rw [negInputRange_def, activeChannels_some]
  have hset : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [hset]
  simp

private lemma negInputRange_thm2_one :
    negInputRange thm2CounterexampleB (some 1) =
      LinearMap.range (thm2CounterexampleB 0).mulVecLin := by
  rw [negInputRange_def, activeChannels_some]
  have hset : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [hset]
  simp

private lemma thm2Supremal_zero :
    supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
        thm2CounterexampleX =
      Submodule.span ℝ {Pi.single (1 : Fin 5) (1 : ℝ), Pi.single 2 1} := by
  let W₀ : Submodule ℝ (Fin 5 → ℝ) :=
    Submodule.span ℝ {Pi.single (1 : Fin 5) (1 : ℝ), Pi.single 2 1}
  have hW₀X : W₀ ≤ thm2CounterexampleX := by
    intro v hv
    rw [mem_span_e1_e2_iff] at hv
    rw [mem_thm2CounterexampleX_iff]
    exact ⟨hv.2.1, hv.2.2⟩
  have hW₀inv : IsNegChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0) W₀ := by
    rw [isNegChannelInvariant_iff, negInputRange_thm2_zero]
    intro y hy
    rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
    rw [mem_span_e1_e2_iff] at hv
    refine Submodule.mem_sup_right ?_
    refine ⟨fun _ ↦ v 1, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, hv.1]
  have hge : W₀ ≤ supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
      thm2CounterexampleX :=
    (isGreatest_supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
      thm2CounterexampleX).2 ⟨hW₀X, hW₀inv⟩
  have hle : supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
      thm2CounterexampleX ≤ W₀ := by
    have hspec := (isGreatest_supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB
      (some 0) thm2CounterexampleX).1
    intro v hv
    have hvX : v ∈ thm2CounterexampleX := hspec.1 hv
    have hAv : thm2CounterexampleA *ᵥ v ∈
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
          thm2CounterexampleX ⊔ negInputRange thm2CounterexampleB (some 0) :=
      isNegChannelInvariant_iff.mp hspec.2 (Submodule.mem_map_of_mem hv)
    rw [negInputRange_thm2_zero, Submodule.mem_sup] at hAv
    obtain ⟨w, hw, y, ⟨u, rfl⟩, hwy⟩ := hAv
    have hwX : w ∈ thm2CounterexampleX := hspec.1 hw
    have hw3 : w 3 = 0 := (mem_thm2CounterexampleX_iff.mp hwX).1
    have hy3 : ((thm2CounterexampleB 1).mulVecLin u) 3 = 0 := by
      simp [Matrix.mulVec, dotProduct]
    have hv0 : v 0 = 0 := by
      have h3 := congrFun hwy 3
      rw [Pi.add_apply, hw3, hy3, add_zero, thm2A_mulVec_apply_three] at h3
      exact h3.symm
    rw [mem_thm2CounterexampleX_iff] at hvX
    rw [mem_span_e1_e2_iff]
    exact ⟨hv0, hvX.1, hvX.2⟩
  exact le_antisymm hle hge

private lemma thm2Supremal_one :
    supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
        thm2CounterexampleX =
      Submodule.span ℝ {Pi.single (0 : Fin 5) (1 : ℝ), Pi.single 2 1} := by
  let W₁ : Submodule ℝ (Fin 5 → ℝ) :=
    Submodule.span ℝ {Pi.single (0 : Fin 5) (1 : ℝ), Pi.single 2 1}
  have hW₁X : W₁ ≤ thm2CounterexampleX := by
    intro v hv
    rw [mem_span_e0_e2_iff] at hv
    rw [mem_thm2CounterexampleX_iff]
    exact ⟨hv.2.1, hv.2.2⟩
  have hW₁inv : IsNegChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1) W₁ := by
    rw [isNegChannelInvariant_iff, negInputRange_thm2_one]
    intro y hy
    rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
    rw [mem_span_e0_e2_iff] at hv
    refine Submodule.mem_sup_right ?_
    refine ⟨fun _ ↦ v 0, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, hv.1]
  have hge : W₁ ≤ supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
      thm2CounterexampleX :=
    (isGreatest_supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
      thm2CounterexampleX).2 ⟨hW₁X, hW₁inv⟩
  have hle : supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
      thm2CounterexampleX ≤ W₁ := by
    have hspec := (isGreatest_supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB
      (some 1) thm2CounterexampleX).1
    intro v hv
    have hvX : v ∈ thm2CounterexampleX := hspec.1 hv
    have hAv : thm2CounterexampleA *ᵥ v ∈
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
          thm2CounterexampleX ⊔ negInputRange thm2CounterexampleB (some 1) :=
      isNegChannelInvariant_iff.mp hspec.2 (Submodule.mem_map_of_mem hv)
    rw [negInputRange_thm2_one, Submodule.mem_sup] at hAv
    obtain ⟨w, hw, y, ⟨u, rfl⟩, hwy⟩ := hAv
    have hwX : w ∈ thm2CounterexampleX := hspec.1 hw
    have hw4 : w 4 = 0 := (mem_thm2CounterexampleX_iff.mp hwX).2
    have hy4 : ((thm2CounterexampleB 0).mulVecLin u) 4 = 0 := by
      simp [Matrix.mulVec, dotProduct]
    have hv1 : v 1 = 0 := by
      have h4 := congrFun hwy 4
      rw [Pi.add_apply, hw4, hy4, add_zero, thm2A_mulVec_apply_four] at h4
      exact h4.symm
    rw [mem_thm2CounterexampleX_iff] at hvX
    rw [mem_span_e0_e2_iff]
    exact ⟨hv1, hvX.1, hvX.2⟩
  exact le_antisymm hle hge

private lemma thm2Supremal_inf_eq :
    supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
        thm2CounterexampleX ⊓
      supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
        thm2CounterexampleX = Submodule.span ℝ {Pi.single (2 : Fin 5) (1 : ℝ)} := by
  rw [thm2Supremal_zero, thm2Supremal_one]
  ext x
  rw [Submodule.mem_inf, mem_span_e1_e2_iff, mem_span_e0_e2_iff, mem_span_e2_iff]
  tauto

/-- Non-vacuity of the standing and local hypotheses on the $5$-state, $2$-channel system:
admissible controls are nonempty, $\mathscr{X}$ is proper and nontrivial, the supremal
channelwise subspaces equal $\mathrm{span}\{e_1, e_2\}$ and $\mathrm{span}\{e_0, e_2\}$, and
both supremal subspaces and their intersection $\mathrm{span}\{e_2\}$ are nonzero. -/
theorem theorem2_standing_hypotheses_nonvacuous :
    (AdmissibleControlSet (fun _ : Fin 2 ↦ (Set.univ : Set (Fin 1 → ℝ)))).Nonempty ∧
      thm2CounterexampleX ≠ ⊥ ∧ thm2CounterexampleX ≠ ⊤ ∧
      supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
        thm2CounterexampleX =
          Submodule.span ℝ {Pi.single (1 : Fin 5) (1 : ℝ), Pi.single 2 1} ∧
      supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
        thm2CounterexampleX =
          Submodule.span ℝ {Pi.single (0 : Fin 5) (1 : ℝ), Pi.single 2 1} ∧
      supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
        thm2CounterexampleX ≠ ⊥ ∧
      supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
        thm2CounterexampleX ≠ ⊥ ∧
      (supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
          thm2CounterexampleX ⊓
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
          thm2CounterexampleX) = Submodule.span ℝ {Pi.single (2 : Fin 5) (1 : ℝ)} ∧
      (supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
          thm2CounterexampleX ⊓
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
          thm2CounterexampleX) ≠ ⊥ := by
  have he0X : Pi.single (0 : Fin 5) (1 : ℝ) ∈ thm2CounterexampleX := by
    rw [mem_thm2CounterexampleX_iff]; simp
  have he3X : Pi.single (3 : Fin 5) (1 : ℝ) ∉ thm2CounterexampleX := by
    rw [mem_thm2CounterexampleX_iff]; simp
  have he1V0 : Pi.single (1 : Fin 5) (1 : ℝ) ∈
      supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
        thm2CounterexampleX := by
    rw [thm2Supremal_zero, mem_span_e1_e2_iff]; simp
  have he0V1 : Pi.single (0 : Fin 5) (1 : ℝ) ∈
      supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
        thm2CounterexampleX := by
    rw [thm2Supremal_one, mem_span_e0_e2_iff]; simp
  have he2Inf : Pi.single (2 : Fin 5) (1 : ℝ) ∈
      supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
        thm2CounterexampleX ⊓
      supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
        thm2CounterexampleX := by
    rw [thm2Supremal_inf_eq, mem_span_e2_iff]; simp
  refine ⟨⟨0, zero_mem_admissibleControlSet fun _ ↦ Set.mem_univ _⟩, ?_, ?_, thm2Supremal_zero,
    thm2Supremal_one, ?_, ?_, thm2Supremal_inf_eq, ?_⟩
  · intro hbot
    rw [hbot, Submodule.mem_bot] at he0X
    simpa using congrFun he0X 0
  · intro htop
    exact he3X (htop ▸ Submodule.mem_top)
  · intro hbot
    rw [hbot, Submodule.mem_bot] at he1V0
    simpa using congrFun he1V0 1
  · intro hbot
    rw [hbot, Submodule.mem_bot] at he0V1
    simpa using congrFun he0V1 0
  · intro hbot
    rw [hbot, Submodule.mem_bot] at he2Inf
    simpa using congrFun he2Inf 2

/-- Disproof 1: on the $5$-state, $2$-channel system, the family
$\{\mathscr{V}_0^*, \mathscr{V}_1^*\}$ is an incomparable antichain of size $2$ and is closed
under neither $+$ nor $\cap$, hence does not form a lattice. -/
theorem theorem2_lattice_disproof :
    let V₀ := supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
      thm2CounterexampleX
    let V₁ := supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
      thm2CounterexampleX
    let Vfam : Set (Submodule ℝ (Fin 5 → ℝ)) :=
      Set.range fun j : Fin 2 ↦
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some j)
          thm2CounterexampleX
    V₀ ⊔ V₁ ∉ Vfam ∧ V₀ ⊓ V₁ ∉ Vfam ∧ ¬ (V₀ ≤ V₁) ∧ ¬ (V₁ ≤ V₀) := by
  dsimp only
  have hnot01 :
      ¬ (supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
            thm2CounterexampleX ≤
          supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
            thm2CounterexampleX) := by
    intro hle
    have hmem : Pi.single (1 : Fin 5) (1 : ℝ) ∈
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
          thm2CounterexampleX := by
      rw [thm2Supremal_zero, mem_span_e1_e2_iff]; simp
    have h1 := hle hmem
    rw [thm2Supremal_one, mem_span_e0_e2_iff] at h1
    simpa using h1.1
  have hnot10 :
      ¬ (supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
            thm2CounterexampleX ≤
          supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
            thm2CounterexampleX) := by
    intro hle
    have hmem : Pi.single (0 : Fin 5) (1 : ℝ) ∈
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 1)
          thm2CounterexampleX := by
      rw [thm2Supremal_one, mem_span_e0_e2_iff]; simp
    have h0 := hle hmem
    rw [thm2Supremal_zero, mem_span_e1_e2_iff] at h0
    simpa using h0.1
  refine ⟨?_, ?_, hnot01, hnot10⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · dsimp only at hj
      exact hnot10 (le_sup_right.trans_eq hj.symm)
    · dsimp only at hj
      exact hnot01 (le_sup_left.trans_eq hj.symm)
  · rintro ⟨j, hj⟩
    fin_cases j
    · dsimp only at hj
      exact hnot01 (hj.le.trans inf_le_right)
    · dsimp only at hj
      exact hnot10 (hj.le.trans inf_le_left)

/-- Family $\tilde{\mathscr{V}}$ of channelwise intersections of subspaces bounded by the
channelwise supremal subspaces. -/
def channelInfSubspaceFamily {n N : ℕ} {r : Fin N → ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ) (X : Submodule ℝ (Fin n → ℝ)) :
    Set (Submodule ℝ (Fin n → ℝ)) :=
  { W | ∃ V : Fin N → Submodule ℝ (Fin n → ℝ),
      (∀ j, V j ≤ supremalChannelInvariant A B (some j) X) ∧ W = ⨅ j : Fin N, V j }

/-- Defining set-comprehension formula for `channelInfSubspaceFamily`. -/
theorem channelInfSubspaceFamily_def {n N : ℕ} {r : Fin N → ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ) (X : Submodule ℝ (Fin n → ℝ)) :
    channelInfSubspaceFamily A B X =
      { W | ∃ V : Fin N → Submodule ℝ (Fin n → ℝ),
          (∀ j, V j ≤ supremalChannelInvariant A B (some j) X) ∧ W = ⨅ j : Fin N, V j } := by
  rw [channelInfSubspaceFamily]

/-- Membership characterization for `channelInfSubspaceFamily`. -/
@[simp, grind =]
lemma mem_channelInfSubspaceFamily_iff {n N : ℕ} {r : Fin N → ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : ∀ i : Fin N, Matrix (Fin n) (Fin (r i)) ℝ} {X W : Submodule ℝ (Fin n → ℝ)} :
    W ∈ channelInfSubspaceFamily A B X ↔
      ∃ V : Fin N → Submodule ℝ (Fin n → ℝ),
        (∀ j, V j ≤ supremalChannelInvariant A B (some j) X) ∧ W = ⨅ j : Fin N, V j := by
  rw [channelInfSubspaceFamily_def]; rfl

/-- Disproof 2a: on the $5$-state, $2$-channel system with proper $3$-dimensional constraint
$\mathscr{X}$, the intersection family $\tilde{\mathscr{V}}$ contains at least two distinct
subspaces, namely $\bot$ and $\mathrm{span}\{e_2\}$. -/
theorem theorem2_eq9_uniqueness_disproof :
    (⊥ : Submodule ℝ (Fin 5 → ℝ)) ∈
        channelInfSubspaceFamily thm2CounterexampleA thm2CounterexampleB thm2CounterexampleX ∧
      Submodule.span ℝ {Pi.single (2 : Fin 5) (1 : ℝ)} ∈
        channelInfSubspaceFamily thm2CounterexampleA thm2CounterexampleB thm2CounterexampleX ∧
      (⊥ : Submodule ℝ (Fin 5 → ℝ)) ≠ Submodule.span ℝ {Pi.single (2 : Fin 5) (1 : ℝ)} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_channelInfSubspaceFamily_iff]
    refine ⟨fun _ ↦ ⊥, fun _ ↦ bot_le, ?_⟩
    simp
  · rw [mem_channelInfSubspaceFamily_iff]
    refine ⟨fun j ↦
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some j)
          thm2CounterexampleX,
      fun _ ↦ le_rfl, ?_⟩
    rw [← thm2Supremal_inf_eq]
    refine le_antisymm (le_iInf fun j ↦ ?_) (le_inf (iInf_le _ 0) (iInf_le _ 1))
    fin_cases j
    · exact inf_le_left
    · exact inf_le_right
  · have hne := theorem2_standing_hypotheses_nonvacuous.2.2.2.2.2.2.2.2
    rw [thm2Supremal_inf_eq] at hne
    exact hne.symm

/-- Disproof 2b: on the $2$-state, $2$-channel system with unconstrained ambient space
$\mathscr{X} = \mathbb{R}^2$, the intersection family $\tilde{\mathscr{V}}$ contains two
distinct nonzero subspaces: $\mathrm{span}\{e_0\}$ and $\mathbb{R}^2$. -/
theorem theorem2_eq9_uniqueness_disproof_fullSpace :
    Submodule.span ℝ {Pi.single (0 : Fin 2) (1 : ℝ)} ∈
        channelInfSubspaceFamily cor1CounterexampleA cor1CounterexampleB ⊤ ∧
      (⊤ : Submodule ℝ (Fin 2 → ℝ)) ∈
        channelInfSubspaceFamily cor1CounterexampleA cor1CounterexampleB ⊤ ∧
      (Submodule.span ℝ {Pi.single (0 : Fin 2) (1 : ℝ)} : Submodule ℝ (Fin 2 → ℝ)) ≠ ⊥ ∧
      (⊤ : Submodule ℝ (Fin 2 → ℝ)) ≠ ⊥ ∧
      Submodule.span ℝ {Pi.single (0 : Fin 2) (1 : ℝ)} ≠ (⊤ : Submodule ℝ (Fin 2 → ℝ)) := by
  have htop_sup : ∀ j : Fin 2,
      supremalChannelInvariant cor1CounterexampleA cor1CounterexampleB (some j) ⊤ = ⊤ := by
    intro j
    refine le_antisymm le_top ?_
    exact (isGreatest_supremalChannelInvariant cor1CounterexampleA cor1CounterexampleB (some j)
      ⊤).2 ⟨le_rfl, isNegChannelInvariant_iff.mpr (le_top.trans le_sup_left)⟩
  have hstat := corollary1_standing_hypotheses_nonvacuous
  have hVneBot :
      (Submodule.span ℝ {Pi.single (0 : Fin 2) (1 : ℝ)} : Submodule ℝ (Fin 2 → ℝ)) ≠ ⊥ := by
    rw [← cor1CounterexampleV_def]
    exact hstat.2.1.ne'
  have hVneTop : Submodule.span ℝ {Pi.single (0 : Fin 2) (1 : ℝ)} ≠
      (⊤ : Submodule ℝ (Fin 2 → ℝ)) := by
    rw [← cor1CounterexampleV_def]
    exact hstat.2.2.1.ne
  have hTopNeBot : (⊤ : Submodule ℝ (Fin 2 → ℝ)) ≠ ⊥ := by
    intro htop
    exact hVneTop (le_antisymm le_top (htop ▸ bot_le))
  refine ⟨?_, ?_, hVneBot, hTopNeBot, hVneTop⟩
  · rw [mem_channelInfSubspaceFamily_iff]
    refine ⟨fun _ ↦ Submodule.span ℝ {Pi.single (0 : Fin 2) (1 : ℝ)},
      fun j ↦ (htop_sup j).ge.trans' le_top, ?_⟩
    exact le_antisymm (le_iInf fun _ ↦ le_rfl) (iInf_le _ 0)
  · rw [mem_channelInfSubspaceFamily_iff]
    refine ⟨fun _ ↦ ⊤, fun j ↦ (htop_sup j).ge, ?_⟩
    exact le_antisymm (le_iInf fun _ ↦ le_rfl) (iInf_le _ 0)

/-- Disproof 3: on the $5$-state, $2$-channel system, $\mathrm{Im} B_0 \not\subseteq
\mathscr{V}_0^*$, and for every feedback tuple $K$, both the smallest $(A + B_1 K_1)$-invariant
subspace containing $\mathrm{Im} B_0$ and the supremal $(A + B_1 K_1, B_0)$-invariant subspace
inside $\mathrm{Im} B_0$ differ from $\mathscr{V}_0^*$. -/
theorem theorem2_range_and_formula_disproof :
    ¬ (LinearMap.range (thm2CounterexampleB 0).mulVecLin ≤
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
          thm2CounterexampleX) ∧
      (∀ K : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 5) ℝ,
        sInf { W : Submodule ℝ (Fin 5 → ℝ) |
          IsAInvariant (thm2CounterexampleA + thm2CounterexampleB 1 * K 1) W ∧
            LinearMap.range (thm2CounterexampleB 0).mulVecLin ≤ W } ≠
          supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
            thm2CounterexampleX) ∧
      (∀ K : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 5) ℝ,
        supremalControlledInvariant (thm2CounterexampleA + thm2CounterexampleB 1 * K 1)
            (thm2CounterexampleB 0) (LinearMap.range (thm2CounterexampleB 0).mulVecLin) ≠
          supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
            thm2CounterexampleX) := by
  have he3_range : Pi.single (3 : Fin 5) (1 : ℝ) ∈
      LinearMap.range (thm2CounterexampleB 0).mulVecLin := by
    refine ⟨fun _ ↦ 1, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have hnot_range :
      ¬ (LinearMap.range (thm2CounterexampleB 0).mulVecLin ≤
          supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
            thm2CounterexampleX) := by
    intro hle
    have hmem := hle he3_range
    rw [thm2Supremal_zero, mem_span_e1_e2_iff] at hmem
    simpa using hmem.2.1
  refine ⟨hnot_range, ?_, ?_⟩
  · intro K heq
    apply hnot_range
    rw [← heq]
    exact le_sInf fun W hW ↦ hW.2
  · intro K heq
    have he1_sup : Pi.single (1 : Fin 5) (1 : ℝ) ∈
        supremalChannelInvariant thm2CounterexampleA thm2CounterexampleB (some 0)
          thm2CounterexampleX := by
      rw [thm2Supremal_zero, mem_span_e1_e2_iff]; simp
    rw [← heq] at he1_sup
    have he1_range := supremalControlledInvariant_le
      (thm2CounterexampleA + thm2CounterexampleB 1 * K 1) (thm2CounterexampleB 0)
      (LinearMap.range (thm2CounterexampleB 0).mulVecLin) he1_sup
    rcases he1_range with ⟨u, hu⟩
    have h1 := congrFun hu 1
    simp [Matrix.mulVec, dotProduct] at h1

/-- State matrix for the $2$-state gap-compactness counterexample sending $e_1$ to $e_0$ and
$e_0$ to $0$. -/
def gapCounterexampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Defining formula for `gapCounterexampleA`. -/
theorem gapCounterexampleA_def :
    gapCounterexampleA = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by
  rw [gapCounterexampleA]

/-- Entry evaluation for `gapCounterexampleA`. -/
@[simp, grind =]
lemma gapCounterexampleA_apply (i j : Fin 2) :
    gapCounterexampleA i j = if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by
  rw [gapCounterexampleA_def]; rfl

/-- Input matrix for the $2$-state gap-compactness counterexample with input vector $e_1$. -/
def gapCounterexampleB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Defining formula for `gapCounterexampleB`. -/
theorem gapCounterexampleB_def :
    gapCounterexampleB =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0 := by
  rw [gapCounterexampleB]

/-- Entry evaluation for `gapCounterexampleB`. -/
@[simp, grind =]
lemma gapCounterexampleB_apply (i : Fin 2) (j : Fin 1) :
    gapCounterexampleB i j = if i = 1 then (1 : ℝ) else 0 := by
  rw [gapCounterexampleB_def]; rfl

/-- Sequence of generating vectors $(\frac{1}{k+1}, 1)$ in $\mathbb{R}^2$. -/
noncomputable def gapCounterexampleVec (k : ℕ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 / ((k : ℝ) + 1) else 1

/-- Defining formula for `gapCounterexampleVec`. -/
theorem gapCounterexampleVec_def (k : ℕ) :
    gapCounterexampleVec k = fun i : Fin 2 ↦ if i = 0 then 1 / ((k : ℝ) + 1) else 1 := by
  funext i
  rw [gapCounterexampleVec]

/-- Coordinate evaluation for `gapCounterexampleVec`. -/
@[simp, grind =]
lemma gapCounterexampleVec_apply (k : ℕ) (i : Fin 2) :
    gapCounterexampleVec k i = if i = 0 then 1 / ((k : ℝ) + 1) else 1 := by
  rw [gapCounterexampleVec_def]

/-- Sequence of $(A, B)$-invariant Euclidean lines spanned by `gapCounterexampleVec k`. -/
noncomputable def gapCounterexampleSeq (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {toEuclidean 2 (gapCounterexampleVec k)}

/-- Defining span formula for `gapCounterexampleSeq`. -/
theorem gapCounterexampleSeq_def (k : ℕ) :
    gapCounterexampleSeq k = Submodule.span ℝ {toEuclidean 2 (gapCounterexampleVec k)} := by
  rw [gapCounterexampleSeq]

/-- Limit Euclidean line spanned by $e_1$ in $\mathbb{R}^2$. -/
noncomputable def gapCounterexampleLim : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {toEuclidean 2 (Pi.single 1 (1 : ℝ))}

/-- Defining span formula for `gapCounterexampleLim`. -/
theorem gapCounterexampleLim_def :
    gapCounterexampleLim = Submodule.span ℝ {toEuclidean 2 (Pi.single 1 (1 : ℝ))} := by
  rw [gapCounterexampleLim]

open scoped InnerProductSpace in
private lemma norm_toEuclidean_single_zero (a : ℝ) :
    ‖toEuclidean 2 (Pi.single (0 : Fin 2) a)‖ = |a| := by
  have hvec : toEuclidean 2 (Pi.single (0 : Fin 2) a) =
      a • toEuclidean 2 (Pi.single (0 : Fin 2) (1 : ℝ)) := by
    rw [← map_smul]
    congr 1
    ext i
    fin_cases i <;> simp
  have hunit : ‖toEuclidean 2 (Pi.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
    rw [toEuclidean_apply, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  rw [hvec, norm_smul, Real.norm_eq_abs, hunit, mul_one]

open scoped InnerProductSpace in
/-- Disproof 4: the $(A, B)$-invariant subspaces do not form a closed (hence cannot form a
compact) subset in the gap metric: the $(A, B)$-invariant lines `gapCounterexampleSeq k`
converge in `euclideanSubspaceGap` to `gapCounterexampleLim`, which is not
$(A, B)$-invariant. -/
theorem theorem2_gap_compactness_disproof :
    (∀ k : ℕ, gapCounterexampleA.IsControlledInvariant gapCounterexampleB
      (ofEuclideanSubmodule (gapCounterexampleSeq k))) ∧
      Filter.Tendsto
        (fun k ↦ euclideanSubspaceGap (gapCounterexampleSeq k) gapCounterexampleLim)
        Filter.atTop (nhds 0) ∧
      ¬ gapCounterexampleA.IsControlledInvariant gapCounterexampleB
        (ofEuclideanSubmodule gapCounterexampleLim) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [isControlledInvariant_iff_forall]
    intro v hv
    rw [mem_ofEuclideanSubmodule_iff, gapCounterexampleSeq_def,
      Submodule.mem_span_singleton] at hv
    obtain ⟨c, hc⟩ := hv
    have hv_eq : v = c • gapCounterexampleVec k := by
      have h' := congrArg (ofEuclidean 2) hc
      rw [map_smul, ofEuclidean_toEuclidean, ofEuclidean_toEuclidean] at h'
      exact h'.symm
    refine ⟨fun _ ↦ c * ((k : ℝ) + 1), ?_⟩
    have hsum : gapCounterexampleA *ᵥ v + gapCounterexampleB *ᵥ (fun _ ↦ c * ((k : ℝ) + 1)) =
        (c * ((k : ℝ) + 1)) • gapCounterexampleVec k := by
      have hkne : (k : ℝ) + 1 ≠ 0 := by positivity
      ext i
      fin_cases i
      · simp [hv_eq, Matrix.mulVec, dotProduct, hkne]
      · simp [hv_eq, Matrix.mulVec, dotProduct]
    rw [hsum, mem_ofEuclideanSubmodule_iff, gapCounterexampleSeq_def, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · have hbound : ∀ k : ℕ,
        euclideanSubspaceGap (gapCounterexampleSeq k) gapCounterexampleLim ≤
          ((k : ℝ) + 1)⁻¹ := by
      intro k
      have hk_ne : toEuclidean 2 (gapCounterexampleVec k) ≠ 0 := by
        intro h0
        have h1 := congrFun (congrArg (ofEuclidean 2) h0) 1
        simp at h1
      have hlim_ne : toEuclidean 2 (Pi.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := by
        intro h0
        have h1 := congrFun (congrArg (ofEuclidean 2) h0) 1
        simp at h1
      have hfin : Module.finrank ℝ (gapCounterexampleSeq k) =
          Module.finrank ℝ gapCounterexampleLim := by
        rw [gapCounterexampleSeq_def, gapCounterexampleLim_def,
          finrank_span_singleton hk_ne, finrank_span_singleton hlim_ne]
      rw [euclideanSubspaceGap_def,
        Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hfin]
      refine (Submodule.directedProjectionGap_le_iff _ _ (by positivity)).mpr fun u hu ↦ ?_
      rw [gapCounterexampleSeq_def, Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      let e₁ : EuclideanSpace ℝ (Fin 2) := toEuclidean 2 (Pi.single (1 : Fin 2) (1 : ℝ))
      let w : EuclideanSpace ℝ (Fin 2) := c • e₁
      have hw : w ∈ gapCounterexampleLim := by
        rw [gapCounterexampleLim_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      let z : EuclideanSpace ℝ (Fin 2) := c • toEuclidean 2 (gapCounterexampleVec k)
      have horth :
          ⟪z - gapCounterexampleLim.starProjection z,
            gapCounterexampleLim.starProjection z - w⟫_ℝ = 0 :=
        gapCounterexampleLim.inner_left_of_mem_orthogonal
          (gapCounterexampleLim.sub_mem (gapCounterexampleLim.starProjection_apply_mem z) hw)
          (gapCounterexampleLim.sub_starProjection_mem_orthogonal z)
      have hsplit : z - w =
          (z - gapCounterexampleLim.starProjection z) +
            (gapCounterexampleLim.starProjection z - w) := by
        abel
      have hsq : ‖z - gapCounterexampleLim.starProjection z‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
        calc
          ‖z - gapCounterexampleLim.starProjection z‖ ^ 2
              ≤ ‖z - gapCounterexampleLim.starProjection z‖ ^ 2 +
                  ‖gapCounterexampleLim.starProjection z - w‖ ^ 2 :=
                le_add_of_nonneg_right (sq_nonneg _)
          _ = ‖z - w‖ ^ 2 := by
                rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
      have hproj_le : ‖gapCounterexampleLimᗮ.starProjection z‖ ≤ ‖z - w‖ := by
        rw [Submodule.starProjection_orthogonal_val]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
      have hdiff_eq : z - w = c • toEuclidean 2 (Pi.single (0 : Fin 2) ((k : ℝ) + 1)⁻¹) := by
        dsimp only [z, w, e₁]
        rw [← smul_sub, ← map_sub]
        congr 2
        ext i
        fin_cases i <;> simp [one_div]
      have hnorm_diff : ‖z - w‖ = |c| * ((k : ℝ) + 1)⁻¹ := by
        rw [hdiff_eq, norm_smul, Real.norm_eq_abs, norm_toEuclidean_single_zero,
          abs_of_pos (a := ((k : ℝ) + 1)⁻¹) (by positivity)]
      have hnorm_ge : 1 ≤ ‖toEuclidean 2 (gapCounterexampleVec k)‖ := by
        have h1 : ‖(toEuclidean 2 (gapCounterexampleVec k)) 1‖ ≤
            ‖toEuclidean 2 (gapCounterexampleVec k)‖ :=
          PiLp.norm_apply_le (toEuclidean 2 (gapCounterexampleVec k)) 1
        simpa [toEuclidean_apply] using h1
      have hnorm_z : |c| ≤ ‖z‖ := by
        dsimp only [z]
        rw [norm_smul, Real.norm_eq_abs]
        exact le_mul_of_one_le_right (abs_nonneg c) hnorm_ge
      calc
        ‖gapCounterexampleLimᗮ.starProjection z‖ ≤ ‖z - w‖ := hproj_le
        _ = |c| * ((k : ℝ) + 1)⁻¹ := hnorm_diff
        _ = ((k : ℝ) + 1)⁻¹ * |c| := mul_comm _ _
        _ ≤ ((k : ℝ) + 1)⁻¹ * ‖z‖ :=
            mul_le_mul_of_nonneg_left hnorm_z (by positivity)
    have htend : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun k ↦ euclideanSubspaceGap_nonneg _ _) hbound
  · intro hAB
    have he1 : Pi.single (1 : Fin 2) (1 : ℝ) ∈ ofEuclideanSubmodule gapCounterexampleLim := by
      rw [mem_ofEuclideanSubmodule_iff, gapCounterexampleLim_def]
      exact Submodule.subset_span rfl
    obtain ⟨u, hu⟩ := isControlledInvariant_iff_forall.mp hAB _ he1
    rw [mem_ofEuclideanSubmodule_iff, gapCounterexampleLim_def,
      Submodule.mem_span_singleton] at hu
    obtain ⟨c, hc⟩ := hu
    have h0 := congrFun (congrArg (ofEuclidean 2) hc) 0
    rw [map_smul, ofEuclidean_toEuclidean, ofEuclidean_toEuclidean] at h0
    simp [Matrix.mulVec, dotProduct] at h0

end Theorem2Refutation

end Papers.arxiv_1302_2386
