module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.PortNetPlug

/-!
# Categorical and Monoidal-Interchange Laws for Port-Graph Molecules

This module establishes the symmetric monoidal category and garbage-decoupling laws for sequential
composition (`comp`) and disjoint juxtaposition (`tensor`) on Chemical Concrete Machine molecules
(Definition 2.1, `arXiv:1309.6914v1`) under standard Lean axioms:

1. **Identity and permutation laws (`comp_id_left`, `comp_id_right`, `comp_permMol_left`,
   `comp_permMol_right`, `permMol_comp`, `comp_relabel_mid`)**:
   Left and right unit laws for `idMol` and sliding of wire permutations across `comp`.
2. **Sequential associativity and monoidal interchange (`comp_assoc`, `swapMiddleMol`,
   `tensor_four_interchange`, `tensor_comp`)**:
   Associativity `(M₁ ≫ M₂) ≫ M₃ ≈ M₁ ≫ (M₂ ≫ M₃)`, middle-four block exchange, and functorial
   interchange `(A₁ ≫ B₁) ⊗ (A₂ ≫ B₂) ≈ (A₁ ⊗ A₂) ≫ (B₁ ⊗ B₂)`.
3. **Closed `0 → 0` garbage decoupling (`comp_garb_left`, `comp_garb_right`)**:
   Disconnected `0 → 0` garbage molecules (`GARB`) factor out of both arguments of `comp`.

## Main declarations

- `Papers.«arxiv-1309.6914».comp_id_left`, `Papers.«arxiv-1309.6914».comp_id_right`,
  `Papers.«arxiv-1309.6914».comp_permMol_left`, `Papers.«arxiv-1309.6914».comp_permMol_right`,
  `Papers.«arxiv-1309.6914».comp_relabel_mid`: identity and wire-permutation composition laws.
- `Papers.«arxiv-1309.6914».comp_assoc`, `Papers.«arxiv-1309.6914».swapMiddleEquiv`,
  `Papers.«arxiv-1309.6914».swapMiddleMol`, `Papers.«arxiv-1309.6914».swapMiddleFour`,
  `Papers.«arxiv-1309.6914».tensor_four_interchange`, `Papers.«arxiv-1309.6914».tensor_comp`:
  sequential associativity and symmetric monoidal interchange laws.
- `Papers.«arxiv-1309.6914».comp_garb_left`, `Papers.«arxiv-1309.6914».comp_garb_right`:
  `0 → 0` garbage decoupling across sequential composition.

## Source correspondence

- `concrete_machine.tex` (Definition 2.1, Definition 2.2):
  gluing of free arrows, disconnected unions, and `GARB` side-products (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section IdentityAndPermutationLaws

/-- Expresses `permMol e` as input-boundary relabeling of `idMol n`. -/
theorem permMol_eq_relabel_idMol_left {α : Type u} {m n : ℕ} (e : Fin m ≃ Fin n) :
    relabelMol e.symm (Equiv.refl (Fin n)) (idMol (α := α) n) = permMol e := by
  refine mol_eq_of_parts rfl (fun x ↦ ?_)
  rcases x with i | p
  · rfl
  · exact Fin.elim0 p.1

/-- Expresses `permMol e` as output-boundary relabeling of `idMol m`. -/
theorem permMol_eq_relabel_idMol_right {α : Type u} {m n : ℕ} (e : Fin m ≃ Fin n) :
    relabelMol (Equiv.refl (Fin m)) e (idMol (α := α) m) = permMol e := by
  refine mol_eq_of_parts rfl (fun x ↦ ?_)
  rcases x with i | p
  · rfl
  · exact Fin.elim0 p.1

private lemma relabelLeft_refl_eq (k n : ℕ) :
    relabelLeft n (Equiv.refl (Fin k)) = Equiv.refl (Fin (k + n)) := by
  ext x
  simp only [relabelLeft_val, Equiv.refl_apply]
  split_ifs <;> omega

/-- Left boundary relabeling commutes with `comp`. -/
theorem comp_relabel_left {α : Type u} {m₁ m₂ n p : ℕ}
    (e : Fin m₁ ≃ Fin m₂) (M₁ : Mol α m₁ n) (M₂ : Mol α n p) :
    MolIso (comp (relabelMol e (Equiv.refl (Fin n)) M₁) M₂)
      (relabelMol e (Equiv.refl (Fin p)) (comp M₁ M₂)) := by
  have hten : tensor (relabelMol e (Equiv.refl (Fin n)) M₁) M₂ =
      relabelMol (relabelLeft n e) (Equiv.refl (Fin (n + p))) (tensor M₁ M₂) := by
    conv_lhs => rw [← relabelMol_refl_eq M₂]
    have h := tensor_relabelMol_eq e (Equiv.refl (Fin n)) (Equiv.refl (Fin n))
      (Equiv.refl (Fin p)) M₁ M₂
    have heOut : finSumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin p)) =
        Equiv.refl (Fin (n + p)) := by
      ext x
      simp only [finSumCongr_val, Equiv.refl_apply]
      split_ifs <;> omega
    rw [heOut] at h
    exact h
  have hrel : relabelMol (Equiv.refl (Fin (m₂ + n))) (finAddCommEquiv n p)
        (tensor (relabelMol e (Equiv.refl (Fin n)) M₁) M₂) =
      relabelMol (relabelLeft n e) (relabelLeft n (Equiv.refl (Fin p)))
        (relabelMol (Equiv.refl (Fin (m₁ + n))) (finAddCommEquiv n p) (tensor M₁ M₂)) := by
    rw [hten, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq]
    have he1 : (relabelLeft n e).trans (Equiv.refl (Fin (m₂ + n))) =
        (Equiv.refl (Fin (m₁ + n))).trans (relabelLeft n e) := rfl
    have he2 : (Equiv.refl (Fin (n + p))).trans (finAddCommEquiv n p) =
        (finAddCommEquiv n p).trans (relabelLeft n (Equiv.refl (Fin p))) := by
      rw [relabelLeft_refl_eq]
      rfl
    rw [he1, he2]
  dsimp only [comp]
  rw [hrel]
  exact trace_relabel_ext e (Equiv.refl (Fin p)) n _

/-- Right boundary relabeling commutes with `comp`. -/
theorem comp_relabel_right {α : Type u} {m n p₁ p₂ : ℕ}
    (M₁ : Mol α m n) (e : Fin p₁ ≃ Fin p₂) (M₂ : Mol α n p₁) :
    MolIso (comp M₁ (relabelMol (Equiv.refl (Fin n)) e M₂))
      (relabelMol (Equiv.refl (Fin m)) e (comp M₁ M₂)) := by
  have hten : tensor M₁ (relabelMol (Equiv.refl (Fin n)) e M₂) =
      relabelMol (Equiv.refl (Fin (m + n))) (relabelRight n e) (tensor M₁ M₂) := by
    conv_lhs => rw [← relabelMol_refl_eq M₁]
    have h := tensor_relabelMol_eq (Equiv.refl (Fin m)) (Equiv.refl (Fin n))
      (Equiv.refl (Fin n)) e M₁ M₂
    have heIn : finSumCongr (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) =
        Equiv.refl (Fin (m + n)) := by
      ext x
      simp only [finSumCongr_val, Equiv.refl_apply]
      split_ifs <;> omega
    rw [heIn] at h
    exact h
  have hrel : relabelMol (Equiv.refl (Fin (m + n))) (finAddCommEquiv n p₂)
        (tensor M₁ (relabelMol (Equiv.refl (Fin n)) e M₂)) =
      relabelMol (relabelLeft n (Equiv.refl (Fin m))) (relabelLeft n e)
        (relabelMol (Equiv.refl (Fin (m + n))) (finAddCommEquiv n p₁) (tensor M₁ M₂)) := by
    rw [hten, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq]
    have he1 : (Equiv.refl (Fin (m + n))).trans (Equiv.refl (Fin (m + n))) =
        (Equiv.refl (Fin (m + n))).trans (relabelLeft n (Equiv.refl (Fin m))) := by
      rw [relabelLeft_refl_eq]
    have he2 : (relabelRight n e).trans (finAddCommEquiv n p₂) =
        (finAddCommEquiv n p₁).trans (relabelLeft n e) := by
      apply Equiv.ext
      intro x
      obtain ⟨in_ | ip₁, rfl⟩ := finSumFinEquiv.surjective x
      · simp only [Equiv.trans_apply, relabelRight_inl, finAddCommEquiv_inl, relabelLeft_inr]
      · simp only [Equiv.trans_apply, relabelRight_inr, finAddCommEquiv_inr, relabelLeft_inl]
    rw [he1, he2]
  dsimp only [comp]
  rw [hrel]
  exact trace_relabel_ext (Equiv.refl (Fin m)) e n _

/-- Dinaturality of `comp` along a middle-port permutation `e : Fin n₁ ≃ Fin n₂`. -/
theorem comp_relabel_mid {α : Type u} {m n₁ n₂ p : ℕ}
    (e : Fin n₁ ≃ Fin n₂) (M₁ : Mol α m n₁) (M₂ : Mol α n₁ p) :
    MolIso (comp (relabelMol (Equiv.refl (Fin m)) e M₁)
        (relabelMol e (Equiv.refl (Fin p)) M₂))
      (comp M₁ M₂) := by
  have hten : tensor (relabelMol (Equiv.refl (Fin m)) e M₁)
        (relabelMol e (Equiv.refl (Fin p)) M₂) =
      relabelMol (relabelRight m e) (relabelLeft p e) (tensor M₁ M₂) :=
    tensor_relabelMol_eq (Equiv.refl (Fin m)) e e (Equiv.refl (Fin p)) M₁ M₂
  have hrel : relabelMol (Equiv.refl (Fin (m + n₂))) (finAddCommEquiv n₂ p)
        (tensor (relabelMol (Equiv.refl (Fin m)) e M₁) (relabelMol e (Equiv.refl (Fin p)) M₂)) =
      relabelMol (relabelRight m e) (relabelRight p e)
        (relabelMol (Equiv.refl (Fin (m + n₁))) (finAddCommEquiv n₁ p) (tensor M₁ M₂)) := by
    rw [hten, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq]
    have he1 : (relabelRight m e).trans (Equiv.refl (Fin (m + n₂))) =
        (Equiv.refl (Fin (m + n₁))).trans (relabelRight m e) := rfl
    have he2 : (relabelLeft p e).trans (finAddCommEquiv n₂ p) =
        (finAddCommEquiv n₁ p).trans (relabelRight p e) := by
      apply Equiv.ext
      intro x
      obtain ⟨in₁ | ip, rfl⟩ := finSumFinEquiv.surjective x
      · simp only [Equiv.trans_apply, relabelLeft_inl, finAddCommEquiv_inl, relabelRight_inr]
      · simp only [Equiv.trans_apply, relabelLeft_inr, finAddCommEquiv_inr, relabelRight_inl]
    rw [he1, he2]
  dsimp only [comp]
  rw [hrel]
  exact trace_relabel_feedback e _

/-- Left identity law for sequential composition: `comp (idMol m) M ≈ M`. -/
theorem comp_id_left {α : Type u} {m n : ℕ} (M : Mol α m n) :
    MolIso (comp (idMol m) M) M := by
  let N := relabelMol (Equiv.refl (Fin (m + m))) (finAddCommEquiv m n) (tensor (idMol m) M)
  let σ : Fin (0 + M.numNodes) ≃ Fin M.numNodes := finAddCommEquiv 0 M.numNodes
  have hσ : ∀ v : Fin M.numNodes, σ (finSumFinEquiv (.inr v)) = v := fun v ↦
    Fin.ext (by rw [finAddCommEquiv_inr]; rfl)
  have hnode : ∀ w : Fin (0 + M.numNodes), M.node (σ w) = (comp (idMol m) M).node w := by
    intro w
    obtain ⟨v₀ | v, rfl⟩ := finSumFinEquiv.surjective w
    · exact Fin.elim0 v₀
    · change M.node (σ (finSumFinEquiv (.inr v))) =
        tensorNode (idMol m) M (finSumFinEquiv (.inr v))
      rw [hσ v, tensorNode_inr]
  have hw_in : ∀ i : Fin m, traceRawWire m N (.inl (.inl i)) = .inr i := by
    intro i
    change tracePortEquiv n m
        (((finAddCommEquiv m n).sumCongr (Equiv.refl _))
          ((tensor (idMol m) M).wire (.inl (finSumFinEquiv (.inl i))))) = .inr i
    rw [tensor_wire_inl_inl]
    change tracePortEquiv n m (.inl (finAddCommEquiv m n (finSumFinEquiv (.inl i)))) = .inr i
    rw [finAddCommEquiv_inl]
    erw [tracePortEquiv_inl_inr]
  have hw_fb : ∀ l : Fin m,
      traceRawWire m N (.inr l) =
        match M.wire (.inl l) with
        | .inl o => .inl (.inl o)
        | .inr q => .inl (.inr (tensorInEquiv (idMol m) M (.inr q))) := by
    intro l
    change tracePortEquiv n m
        (((finAddCommEquiv m n).sumCongr (Equiv.refl _))
          ((tensor (idMol m) M).wire (.inl (finSumFinEquiv (.inr l))))) = _
    rw [tensor_wire_inl_inr]
    cases M.wire (.inl l) with
    | inl o =>
      change tracePortEquiv n m (.inl (finAddCommEquiv m n (finSumFinEquiv (.inr o)))) = _
      rw [finAddCommEquiv_inr]
      erw [tracePortEquiv_inl_inl]
      rfl
    | inr q => rfl
  have hw_out : ∀ p : NodeOutPort M.node,
      traceRawWire m N (.inl (.inr (tensorOutEquiv (idMol m) M (.inr p)))) =
        match M.wire (.inr p) with
        | .inl o => .inl (.inl o)
        | .inr q => .inl (.inr (tensorInEquiv (idMol m) M (.inr q))) := by
    intro p
    change tracePortEquiv n m
        (((finAddCommEquiv m n).sumCongr (Equiv.refl _))
          ((tensor (idMol m) M).wire (.inr (tensorOutEquiv (idMol m) M (.inr p))))) = _
    rw [tensor_wire_inr_inr]
    cases M.wire (.inr p) with
    | inl o =>
      change tracePortEquiv n m (.inl (finAddCommEquiv m n (finSumFinEquiv (.inr o)))) = _
      rw [finAddCommEquiv_inr]
      erw [tracePortEquiv_inl_inl]
      rfl
    | inr q => rfl
  have hloops : (comp (idMol m) M).loops = M.loops := by
    have hz : traceLoops (traceRawWire m N) = 0 := by
      rw [traceLoops_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _
      simp only [Bool.and_eq_true, not_and]
      intro hpure
      exfalso
      have h1 := hw_fb l
      cases hml : M.wire (.inl l) with
      | inl o =>
        rw [hml] at h1
        exact (inPureCycle_iff_not_tracePath (traceRawWire m N) l).mp hpure (.inl o)
          (TracePath.base h1)
      | inr q =>
        rw [hml] at h1
        exact (inPureCycle_iff_not_tracePath (traceRawWire m N) l).mp hpure
          (.inr (tensorInEquiv (idMol m) M (.inr q))) (TracePath.base h1)
    change 0 + M.loops + traceLoops (traceRawWire m N) = M.loops
    omega
  refine ⟨hloops, σ, hnode, fun x ↦ ?_⟩
  have hin : ∀ q : NodeInPort M.node,
      nodeInEquiv σ hnode (tensorInEquiv (idMol m) M (.inr q)) = q := by
    rintro ⟨v, k⟩
    exact sigma_fin_ext (hσ v) rfl
  rcases x with i | p₀
  · symm
    change M.wire (.inl i) = ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode))
      (traceEquiv (traceRawWire m N) (.inl i))
    have hp : TracePath (traceRawWire m N) (.inl (.inl i))
        (match M.wire (.inl i) with
        | .inl o => .inl o
        | .inr q => .inr (tensorInEquiv (idMol m) M (.inr q))) := by
      refine TracePath.step (hw_in i) ?_
      have h1 := hw_fb i
      cases hmi : M.wire (.inl i) with
      | inl o =>
        rw [hmi] at h1
        exact TracePath.base h1
      | inr q =>
        rw [hmi] at h1
        exact TracePath.base h1
    rw [(traceEquiv_apply_eq_iff (traceRawWire m N) (.inl i) _).mpr hp]
    cases M.wire (.inl i) with
    | inl o => rfl
    | inr q => exact congrArg Sum.inr (hin q).symm
  · obtain ⟨p_empty | p, rfl⟩ := (tensorOutEquiv (idMol m) M).surjective p₀
    · exact Fin.elim0 p_empty.1
    · have hout : nodeOutEquiv σ hnode (tensorOutEquiv (idMol m) M (.inr p)) = p := by
        rcases p with ⟨v, k⟩
        exact sigma_fin_ext (hσ v) rfl
      symm
      change M.wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv (idMol m) M (.inr p)))) =
        ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode))
          (traceEquiv (traceRawWire m N) (.inr (tensorOutEquiv (idMol m) M (.inr p))))
      rw [hout]
      have hp : TracePath (traceRawWire m N)
          (.inr (tensorOutEquiv (idMol m) M (.inr p)) |> Sum.inl)
          (match M.wire (.inr p) with
          | .inl o => .inl o
          | .inr q => .inr (tensorInEquiv (idMol m) M (.inr q))) := by
        have h1 := hw_out p
        cases hmp : M.wire (.inr p) with
        | inl o =>
          rw [hmp] at h1
          exact TracePath.base h1
        | inr q =>
          rw [hmp] at h1
          exact TracePath.base h1
      rw [(traceEquiv_apply_eq_iff (traceRawWire m N) _ _).mpr hp]
      cases M.wire (.inr p) with
      | inl o => rfl
      | inr q => exact congrArg Sum.inr (hin q).symm

/-- Right identity law for sequential composition: `comp M (idMol n) ≈ M`. -/
theorem comp_id_right {α : Type u} {m n : ℕ} (M : Mol α m n) :
    MolIso (comp M (idMol n)) M := by
  let N := relabelMol (Equiv.refl (Fin (m + n))) (finAddCommEquiv n n) (tensor M (idMol n))
  let σ : Fin (M.numNodes + 0) ≃ Fin M.numNodes := Equiv.refl (Fin M.numNodes)
  have hσ_inl : ∀ v : Fin M.numNodes,
      (finSumFinEquiv (.inl v : Fin M.numNodes ⊕ Fin 0) : Fin (M.numNodes + 0)) = v :=
    fun _ ↦ Fin.ext rfl
  have hnode : ∀ w : Fin (M.numNodes + 0), M.node (σ w) = (comp M (idMol n)).node w := by
    intro w
    change M.node w = tensorNode M (idMol n) w
    conv_rhs => rw [← hσ_inl w]
    exact (tensorNode_inl M (idMol n) w).symm
  have hw_fb : ∀ l : Fin n, traceRawWire n N (.inr l) = .inl (.inl l) := by
    intro l
    change tracePortEquiv n n
        (((finAddCommEquiv n n).sumCongr (Equiv.refl _))
          ((tensor M (idMol n)).wire (.inl (finSumFinEquiv (.inr l))))) = .inl (.inl l)
    rw [tensor_wire_inl_inr]
    change tracePortEquiv n n (.inl (finAddCommEquiv n n (finSumFinEquiv (.inr l)))) = .inl (.inl l)
    rw [finAddCommEquiv_inr]
    erw [tracePortEquiv_inl_inl]
  have hw_in : ∀ i : Fin m,
      traceRawWire n N (.inl (.inl i)) =
        match M.wire (.inl i) with
        | .inl o => .inr o
        | .inr q => .inl (.inr (tensorInEquiv M (idMol n) (.inl q))) := by
    intro i
    change tracePortEquiv n n
        (((finAddCommEquiv n n).sumCongr (Equiv.refl _))
          ((tensor M (idMol n)).wire (.inl (finSumFinEquiv (.inl i))))) = _
    rw [tensor_wire_inl_inl]
    cases M.wire (.inl i) with
    | inl o =>
      change tracePortEquiv n n (.inl (finAddCommEquiv n n (finSumFinEquiv (.inl o)))) = _
      rw [finAddCommEquiv_inl]
      erw [tracePortEquiv_inl_inr]
      rfl
    | inr q => rfl
  have hw_out : ∀ p : NodeOutPort M.node,
      traceRawWire n N (.inl (.inr (tensorOutEquiv M (idMol n) (.inl p)))) =
        match M.wire (.inr p) with
        | .inl o => .inr o
        | .inr q => .inl (.inr (tensorInEquiv M (idMol n) (.inl q))) := by
    intro p
    change tracePortEquiv n n
        (((finAddCommEquiv n n).sumCongr (Equiv.refl _))
          ((tensor M (idMol n)).wire (.inr (tensorOutEquiv M (idMol n) (.inl p))))) = _
    rw [tensor_wire_inr_inl]
    cases M.wire (.inr p) with
    | inl o =>
      change tracePortEquiv n n (.inl (finAddCommEquiv n n (finSumFinEquiv (.inl o)))) = _
      rw [finAddCommEquiv_inl]
      erw [tracePortEquiv_inl_inr]
      rfl
    | inr q => rfl
  have hloops : (comp M (idMol n)).loops = M.loops := by
    have hz : traceLoops (traceRawWire n N) = 0 := by
      rw [traceLoops_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _
      simp only [Bool.and_eq_true, not_and]
      intro hpure
      exact absurd (TracePath.base (hw_fb l))
        ((inPureCycle_iff_not_tracePath (traceRawWire n N) l).mp hpure (.inl l))
    change M.loops + 0 + traceLoops (traceRawWire n N) = M.loops
    omega
  refine ⟨hloops, σ, hnode, fun x ↦ ?_⟩
  have hin : ∀ q : NodeInPort M.node,
      nodeInEquiv σ hnode (tensorInEquiv M (idMol n) (.inl q)) = q := by
    rintro ⟨v, k⟩
    exact sigma_fin_ext (hσ_inl v) rfl
  rcases x with i | p₀
  · symm
    change M.wire (.inl i) = ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode))
      (traceEquiv (traceRawWire n N) (.inl i))
    have hp : TracePath (traceRawWire n N) (.inl (.inl i))
        (match M.wire (.inl i) with
        | .inl o => .inl o
        | .inr q => .inr (tensorInEquiv M (idMol n) (.inl q))) := by
      have h1 := hw_in i
      cases hmi : M.wire (.inl i) with
      | inl o =>
        rw [hmi] at h1
        exact TracePath.step h1 (TracePath.base (hw_fb o))
      | inr q =>
        rw [hmi] at h1
        exact TracePath.base h1
    rw [(traceEquiv_apply_eq_iff (traceRawWire n N) (.inl i) _).mpr hp]
    cases M.wire (.inl i) with
    | inl o => rfl
    | inr q => exact congrArg Sum.inr (hin q).symm
  · obtain ⟨p | p_empty, rfl⟩ := (tensorOutEquiv M (idMol n)).surjective p₀
    · have hout : nodeOutEquiv σ hnode (tensorOutEquiv M (idMol n) (.inl p)) = p := by
        rcases p with ⟨v, k⟩
        exact sigma_fin_ext (hσ_inl v) rfl
      symm
      change M.wire (.inr (nodeOutEquiv σ hnode (tensorOutEquiv M (idMol n) (.inl p)))) =
        ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode))
          (traceEquiv (traceRawWire n N) (.inr (tensorOutEquiv M (idMol n) (.inl p))))
      rw [hout]
      have hp : TracePath (traceRawWire n N)
          (.inl (.inr (tensorOutEquiv M (idMol n) (.inl p))))
          (match M.wire (.inr p) with
          | .inl o => .inl o
          | .inr q => .inr (tensorInEquiv M (idMol n) (.inl q))) := by
        have h1 := hw_out p
        cases hmp : M.wire (.inr p) with
        | inl o =>
          rw [hmp] at h1
          exact TracePath.step h1 (TracePath.base (hw_fb o))
        | inr q =>
          rw [hmp] at h1
          exact TracePath.base h1
      rw [(traceEquiv_apply_eq_iff (traceRawWire n N) _ _).mpr hp]
      cases M.wire (.inr p) with
      | inl o => rfl
      | inr q => exact congrArg Sum.inr (hin q).symm
    · exact Fin.elim0 p_empty.1

/-- Left composition with a wire-permutation molecule `permMol e` relabels the inputs of `M` by
`e.symm`. -/
theorem comp_permMol_left {α : Type u} {m n p : ℕ}
    (e : Fin m ≃ Fin n) (M : Mol α n p) :
    MolIso (comp (permMol e) M) (relabelMol e.symm (Equiv.refl (Fin p)) M) := by
  rw [← permMol_eq_relabel_idMol_left e]
  exact (comp_relabel_left e.symm (idMol n) M).trans
    (relabelMol_congr e.symm (Equiv.refl (Fin p)) (comp_id_left M))

/-- Right composition with a wire-permutation molecule `permMol e` relabels the outputs of `M` by
`e`. -/
theorem comp_permMol_right {α : Type u} {m n p : ℕ}
    (M : Mol α m n) (e : Fin n ≃ Fin p) :
    MolIso (comp M (permMol e)) (relabelMol (Equiv.refl (Fin m)) e M) := by
  rw [← permMol_eq_relabel_idMol_right e]
  exact (comp_relabel_right M e (idMol n)).trans
    (relabelMol_congr (Equiv.refl (Fin m)) e (comp_id_right M))

/-- Sequential composition of two wire-permutation molecules `permMol e₁` and `permMol e₂`. -/
theorem permMol_comp {α : Type u} {m n p : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin p) :
    MolIso (comp (permMol (α := α) e₁) (permMol e₂)) (permMol (e₁.trans e₂)) := by
  refine (comp_permMol_right (permMol e₁) e₂).trans ?_
  have heq : relabelMol (Equiv.refl (Fin m)) e₂ (permMol (α := α) e₁) =
      permMol (e₁.trans e₂) := by
    refine mol_eq_of_parts rfl (fun x ↦ ?_)
    rcases x with i | p₀
    · rfl
    · exact Fin.elim0 p₀.1
  rw [heq]
  exact MolIso.refl _

/-- Moves `relabelMol eIn eOut` from the right side of `MolIso` to `eIn.symm, eOut.symm` on the
left side. -/
theorem molIso_relabel_symm {α : Type u} {m₁ m₂ n₁ n₂ : ℕ}
    {M₁ : Mol α m₁ n₁} {M₂ : Mol α m₂ n₂}
    {eIn : Fin m₂ ≃ Fin m₁} {eOut : Fin n₂ ≃ Fin n₁}
    (h : MolIso M₁ (relabelMol eIn eOut M₂)) :
    MolIso (relabelMol eIn.symm eOut.symm M₁) M₂ := by
  have hr := relabelMol_congr eIn.symm eOut.symm h
  rw [relabelMol_relabelMol_eq] at hr
  have h1 : eIn.trans eIn.symm = Equiv.refl (Fin m₂) := by ext; simp
  have h2 : eOut.trans eOut.symm = Equiv.refl (Fin n₂) := by ext; simp
  rw [h1, h2, relabelMol_refl_eq] at hr
  exact hr

end IdentityAndPermutationLaws

section AssociativityAndInterchange

/-- Sequential composition is associative up to `MolIso`:
`(M₁ ≫ M₂) ≫ M₃ ≈ M₁ ≫ (M₂ ≫ M₃)`. -/
theorem comp_assoc {α : Type u} {m n p q : ℕ}
    (M₁ : Mol α m n) (M₂ : Mol α n p) (M₃ : Mol α p q) :
    MolIso (comp (comp M₁ M₂) M₃) (comp M₁ (comp M₂ M₃)) := by
  let A := relabelMol (Equiv.refl (Fin (m + n))) (finAddCommEquiv n p) (tensor M₁ M₂)
  let B := relabelMol (Equiv.refl (Fin (n + p))) (finAddCommEquiv p q) (tensor M₂ M₃)
  let X_lhs := relabelMol (relabelLeft n (Equiv.refl (Fin (m + p))))
    (relabelLeft n (finAddCommEquiv p q))
    (relabelMol (pullRightFeedbackEquiv m p n) (pullRightFeedbackEquiv p q n) (tensor A M₃))
  let X_rhs := relabelMol (relabelLeft p (Equiv.refl (Fin (m + n))))
    (relabelLeft p (finAddCommEquiv n q))
    (relabelMol (finAddAssocEquiv m n p).symm (finAddAssocEquiv n q p).symm (tensor M₁ B))
  have hlhs : MolIso (comp (comp M₁ M₂) M₃)
      (trace (n + p) (relabelMol (finAddAssocEquiv m n p) (finAddAssocEquiv q n p)
        (relabelMol (swapFeedbackEquiv m p n) (swapFeedbackEquiv q p n) X_lhs))) := by
    have h1 : MolIso (comp (trace n A) M₃) (trace p (trace n X_lhs)) :=
      (trace_congr p (relabelMol_congr _ _ (trace_tensor_right A M₃).symm)).trans
        (trace_congr p (trace_relabel_ext _ _ n _).symm)
    exact h1.trans ((trace_comm X_lhs).trans (trace_add _))
  have hrhs : MolIso (comp M₁ (comp M₂ M₃))
      (trace (n + p) (relabelMol (finAddAssocEquiv m n p) (finAddAssocEquiv q n p) X_rhs)) := by
    have h1 : MolIso (comp M₁ (trace p B)) (trace n (trace p X_rhs)) :=
      (trace_congr n (relabelMol_congr _ _ (trace_tensor_left M₁ B).symm)).trans
        (trace_congr n (trace_relabel_ext _ _ p _).symm)
    exact h1.trans (trace_add X_rhs)
  have heIn : (Equiv.refl (Fin ((m + n) + p))).trans
        ((pullRightFeedbackEquiv m p n).trans
          ((relabelLeft n (Equiv.refl (Fin (m + p)))).trans
            ((swapFeedbackEquiv m p n).trans (finAddAssocEquiv m n p)))) =
      (finAddAssocEquiv m n p).trans
        ((Equiv.refl (Fin (m + (n + p)))).trans
          ((finAddAssocEquiv m n p).symm.trans
            ((relabelLeft p (Equiv.refl (Fin (m + n)))).trans (finAddAssocEquiv m n p)))) := by
    rw [relabelLeft_refl_eq, relabelLeft_refl_eq]
    ext x
    simp only [Equiv.trans_apply, Equiv.refl_apply]
    set l₁ := pullRightFeedbackEquiv m p n x
    set l₂ := swapFeedbackEquiv m p n l₁
    have hl₁ : l₁.val = _ := pullRightFeedbackEquiv_val m p n x
    have hl₂ : l₂.val = _ := swapFeedbackEquiv_val m p n l₁
    rw [finAddAssocEquiv_val, finAddAssocEquiv_val, finAddAssocEquiv_symm_val,
      finAddAssocEquiv_val]
    split_ifs at hl₁ hl₂ <;> omega
  have heOut : (relabelLeft q (finAddCommEquiv n p)).trans
        ((pullRightFeedbackEquiv p q n).trans
          ((relabelLeft n (finAddCommEquiv p q)).trans
            ((swapFeedbackEquiv q p n).trans (finAddAssocEquiv q n p)))) =
      (finAddAssocEquiv n p q).trans
        ((relabelRight n (finAddCommEquiv p q)).trans
          ((finAddAssocEquiv n q p).symm.trans
            ((relabelLeft p (finAddCommEquiv n q)).trans (finAddAssocEquiv q n p)))) := by
    ext x
    simp only [Equiv.trans_apply]
    set l₁ := relabelLeft q (finAddCommEquiv n p) x
    set l₂ := pullRightFeedbackEquiv p q n l₁
    set l₃ := relabelLeft n (finAddCommEquiv p q) l₂
    set l₄ := swapFeedbackEquiv q p n l₃
    set l₅ := finAddAssocEquiv q n p l₄
    set r₁ := finAddAssocEquiv n p q x
    set r₂ := relabelRight n (finAddCommEquiv p q) r₁
    set r₃ := (finAddAssocEquiv n q p).symm r₂
    set r₄ := relabelLeft p (finAddCommEquiv n q) r₃
    set r₅ := finAddAssocEquiv q n p r₄
    have hl₁ : l₁.val = if x.val < n + p then
        (if x.val < n then p + x.val else x.val - n) else x.val := by
      rw [relabelLeft_val]
      split_ifs with hx
      · have h := finAddCommEquiv_val n p ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · have h := finAddCommEquiv_val n p ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · omega
    have hl₂ : l₂.val = _ := pullRightFeedbackEquiv_val p q n l₁
    have hl₃ : l₃.val = if l₂.val < p + q then
        (if l₂.val < p then q + l₂.val else l₂.val - p) else l₂.val := by
      rw [relabelLeft_val]
      split_ifs with hl
      · have h := finAddCommEquiv_val p q ⟨l₂.val, hl⟩; dsimp only at h; split_ifs at h; omega
      · have h := finAddCommEquiv_val p q ⟨l₂.val, hl⟩; dsimp only at h; split_ifs at h; omega
      · omega
    have hl₄ : l₄.val = _ := swapFeedbackEquiv_val q p n l₃
    have hl₅ : l₅.val = l₄.val := finAddAssocEquiv_val q n p l₄
    have hr₁ : r₁.val = x.val := finAddAssocEquiv_val n p q x
    have hr₂ : r₂.val = if r₁.val < n then r₁.val
        else n + (if r₁.val - n < p then q + (r₁.val - n) else (r₁.val - n) - p) := by
      rw [relabelRight_val]
      split_ifs with hr
      · rfl
      · have h := finAddCommEquiv_val p q ⟨r₁.val - n, by omega⟩
        dsimp only at h; split_ifs at h; omega
      · have h := finAddCommEquiv_val p q ⟨r₁.val - n, by omega⟩
        dsimp only at h; split_ifs at h; omega
    have hr₃ : r₃.val = r₂.val := finAddAssocEquiv_symm_val n q p r₂
    have hr₄ : r₄.val = if r₃.val < n + q then
        (if r₃.val < n then q + r₃.val else r₃.val - n) else r₃.val := by
      rw [relabelLeft_val]
      split_ifs with hr
      · have h := finAddCommEquiv_val n q ⟨r₃.val, hr⟩; dsimp only at h; split_ifs at h; omega
      · have h := finAddCommEquiv_val n q ⟨r₃.val, hr⟩; dsimp only at h; split_ifs at h; omega
      · omega
    have hr₅ : r₅.val = r₄.val := finAddAssocEquiv_val q n p r₄
    change l₅.val = r₅.val
    by_cases hx1 : x.val < n
    · have c1 : l₁.val = p + x.val := by split_ifs at hl₁ <;> omega
      have c2 : l₂.val = p + q + x.val := by split_ifs at hl₂ <;> omega
      have c3 : l₃.val = p + q + x.val := by split_ifs at hl₃ <;> omega
      have c4 : l₄.val = q + x.val := by split_ifs at hl₄ <;> omega
      have d2 : r₂.val = x.val := by split_ifs at hr₂ <;> omega
      have d4 : r₄.val = q + x.val := by split_ifs at hr₄ <;> omega
      omega
    · by_cases hx2 : x.val < n + p
      · have c1 : l₁.val = x.val - n := by split_ifs at hl₁; omega
        have c2 : l₂.val = x.val - n := by split_ifs at hl₂ <;> omega
        have c3 : l₃.val = q + (x.val - n) := by split_ifs at hl₃ <;> omega
        have c4 : l₄.val = q + n + (x.val - n) := by split_ifs at hl₄ <;> omega
        have d2 : r₂.val = n + q + (x.val - n) := by split_ifs at hr₂ <;> omega
        have d4 : r₄.val = n + q + (x.val - n) := by split_ifs at hr₄ <;> omega
        omega
      · have c1 : l₁.val = x.val := by split_ifs at hl₁; omega
        have c2 : l₂.val = p + (x.val - p - n) := by split_ifs at hl₂ <;> omega
        have c3 : l₃.val = x.val - p - n := by split_ifs at hl₃ <;> omega
        have c4 : l₄.val = x.val - p - n := by split_ifs at hl₄ <;> omega
        have d2 : r₂.val = n + (x.val - n - p) := by split_ifs at hr₂ <;> omega
        have d4 : r₄.val = x.val - n - p := by split_ifs at hr₄ <;> omega
        omega
  have htenA : tensor A M₃ =
      relabelMol (Equiv.refl (Fin ((m + n) + p))) (relabelLeft q (finAddCommEquiv n p))
        (tensor (tensor M₁ M₂) M₃) := by
    dsimp only [A]
    conv_lhs => rw [← relabelMol_refl_eq M₃]
    have h := tensor_relabelMol_eq (Equiv.refl (Fin (m + n))) (finAddCommEquiv n p)
      (Equiv.refl (Fin p)) (Equiv.refl (Fin q)) (tensor M₁ M₂) M₃
    have hId : finSumCongr (Equiv.refl (Fin (m + n))) (Equiv.refl (Fin p)) =
        Equiv.refl (Fin ((m + n) + p)) := by
      ext x; simp only [finSumCongr_val, Equiv.refl_apply]; split_ifs <;> omega
    rw [hId] at h
    exact h
  have htenB : tensor M₁ B =
      relabelMol (Equiv.refl (Fin (m + (n + p)))) (relabelRight n (finAddCommEquiv p q))
        (tensor M₁ (tensor M₂ M₃)) := by
    dsimp only [B]
    conv_lhs => rw [← relabelMol_refl_eq M₁]
    have h := tensor_relabelMol_eq (Equiv.refl (Fin m)) (Equiv.refl (Fin n))
      (Equiv.refl (Fin (n + p))) (finAddCommEquiv p q) M₁ (tensor M₂ M₃)
    have hId : finSumCongr (Equiv.refl (Fin m)) (Equiv.refl (Fin (n + p))) =
        Equiv.refl (Fin (m + (n + p))) := by
      ext x; simp only [finSumCongr_val, Equiv.refl_apply]; split_ifs <;> omega
    rw [hId] at h
    exact h
  have hcore : MolIso
      (relabelMol (finAddAssocEquiv m n p) (finAddAssocEquiv q n p)
        (relabelMol (swapFeedbackEquiv m p n) (swapFeedbackEquiv q p n) X_lhs))
      (relabelMol (finAddAssocEquiv m n p) (finAddAssocEquiv q n p) X_rhs) := by
    dsimp only [X_lhs, X_rhs]
    rw [htenA, htenB, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq,
      relabelMol_relabelMol_eq, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq,
      relabelMol_relabelMol_eq, relabelMol_relabelMol_eq, heIn, heOut]
    have hassoc := relabelMol_congr
      ((Equiv.refl (Fin (m + (n + p)))).trans
        ((finAddAssocEquiv m n p).symm.trans
          ((relabelLeft p (Equiv.refl (Fin (m + n)))).trans (finAddAssocEquiv m n p))))
      ((relabelRight n (finAddCommEquiv p q)).trans
        ((finAddAssocEquiv n q p).symm.trans
          ((relabelLeft p (finAddCommEquiv n q)).trans (finAddAssocEquiv q n p))))
      (tensor_assoc M₁ M₂ M₃)
    rw [relabelMol_relabelMol_eq] at hassoc
    exact hassoc
  exact hlhs.trans ((trace_congr (n + p) hcore).trans hrhs.symm)

/-- Middle-two-summand swap equivalence `Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d))`. -/
@[expose] def swapMiddleEquiv (a b c d : ℕ) :
    Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d)) :=
  (finAddAssocEquiv a b (c + d)).trans
    ((relabelRight a ((finAddAssocEquiv b c d).symm.trans
      ((relabelLeft d (finAddCommEquiv b c)).trans (finAddAssocEquiv c b d)))).trans
      (finAddAssocEquiv a c (b + d)).symm)

@[simp]
lemma swapMiddleEquiv_val (a b c d : ℕ) (x : Fin ((a + b) + (c + d))) :
    (swapMiddleEquiv a b c d x).val =
      if x.val < a then x.val
      else if x.val < a + b then a + c + (x.val - a)
      else if x.val < a + b + c then a + (x.val - (a + b))
      else x.val := by
  simp only [swapMiddleEquiv, Equiv.trans_apply]
  set y₁ := finAddAssocEquiv a b (c + d) x
  set y₂ := relabelRight a ((finAddAssocEquiv b c d).symm.trans
    ((relabelLeft d (finAddCommEquiv b c)).trans (finAddAssocEquiv c b d))) y₁
  set y₃ := (finAddAssocEquiv a c (b + d)).symm y₂
  have hy₁ : y₁.val = x.val := finAddAssocEquiv_val a b (c + d) x
  have hy₃ : y₃.val = y₂.val := finAddAssocEquiv_symm_val a c (b + d) y₂
  have hin : ∀ z : Fin (b + (c + d)),
      (((finAddAssocEquiv b c d).symm.trans
        ((relabelLeft d (finAddCommEquiv b c)).trans (finAddAssocEquiv c b d))) z).val =
        if z.val < b then c + z.val
        else if z.val < b + c then z.val - b
        else z.val := by
    intro z
    simp only [Equiv.trans_apply]
    set z₁ := (finAddAssocEquiv b c d).symm z
    set z₂ := relabelLeft d (finAddCommEquiv b c) z₁
    have hz₁ : z₁.val = z.val := finAddAssocEquiv_symm_val b c d z
    have hz₂ : z₂.val = if z₁.val < b + c then
        (if z₁.val < b then c + z₁.val else z₁.val - b) else z₁.val := by
      rw [relabelLeft_val]
      split_ifs with hz
      · have hc := finAddCommEquiv_val b c ⟨z₁.val, hz⟩; dsimp only at hc; split_ifs at hc; omega
      · have hc := finAddCommEquiv_val b c ⟨z₁.val, hz⟩; dsimp only at hc; split_ifs at hc; omega
      · omega
    rw [finAddAssocEquiv_val]
    split_ifs at hz₂ ⊢ <;> omega
  have hy₂ : y₂.val = if y₁.val < a then y₁.val
      else a + (if y₁.val - a < b then c + (y₁.val - a)
        else if y₁.val - a < b + c then (y₁.val - a) - b
        else y₁.val - a) := by
    rw [relabelRight_val]
    split_ifs with ha
    · rfl
    · have hz := hin ⟨y₁.val - a, by omega⟩; dsimp only at hz; split_ifs at hz; omega
    · have hz := hin ⟨y₁.val - a, by omega⟩; dsimp only at hz; split_ifs at hz; omega
    · have hz := hin ⟨y₁.val - a, by omega⟩; dsimp only at hz; split_ifs at hz; omega
  change y₃.val = _
  split_ifs at hy₂ ⊢ <;> omega

@[simp]
lemma swapMiddleEquiv_symm (a b c d : ℕ) :
    (swapMiddleEquiv a b c d).symm = swapMiddleEquiv a c b d := by
  ext x
  have h : swapMiddleEquiv a b c d (swapMiddleEquiv a c b d x) = x := by
    ext
    set y := swapMiddleEquiv a c b d x
    have hy : y.val = _ := swapMiddleEquiv_val a c b d x
    have hz : (swapMiddleEquiv a b c d y).val = _ := swapMiddleEquiv_val a b c d y
    split_ifs at hy hz <;> omega
  exact congrArg Fin.val ((Equiv.symm_apply_eq _).mpr h.symm)

/-- Pure wire-permutation molecule exchanging the middle two blocks of `(a + b) + (c + d)`. -/
@[expose] def swapMiddleMol {α : Type u} (a b c d : ℕ) :
    Mol α ((a + b) + (c + d)) ((a + c) + (b + d)) :=
  permMol (swapMiddleEquiv a b c d)

/-- Pure 4-wire crossing molecule exchanging the middle two arrows `(0, 1, 2, 3) ↦ (0, 2, 1, 3)`. -/
@[expose] def swapMiddleFour {α : Type u} : Mol α 4 4 :=
  swapMiddleMol 1 1 1 1

@[simp]
lemma swapMiddleMol_isPure {α : Type u} (a b c d : ℕ) :
    (swapMiddleMol (α := α) a b c d).IsPure :=
  permMol_isPure _

@[simp]
lemma swapMiddleFour_isPure {α : Type u} : (swapMiddleFour (α := α)).IsPure :=
  permMol_isPure _

/-- Fourfold `tensor` middle-block interchange up to `swapMiddleEquiv`. -/
theorem tensor_four_interchange {α : Type u} {m₁ m₂ m₃ m₄ n₁ n₂ n₃ n₄ : ℕ}
    (M₁ : Mol α m₁ n₁) (M₂ : Mol α m₂ n₂) (M₃ : Mol α m₃ n₃) (M₄ : Mol α m₄ n₄) :
    MolIso
      (relabelMol (swapMiddleEquiv m₁ m₂ m₃ m₄) (swapMiddleEquiv n₁ n₂ n₃ n₄)
        (tensor (tensor M₁ M₂) (tensor M₃ M₄)))
      (tensor (tensor M₁ M₃) (tensor M₂ M₄)) := by
  have h1 := tensor_assoc M₁ M₂ (tensor M₃ M₄)
  have h2 : MolIso
      (relabelMol (relabelRight m₁ (finAddAssocEquiv m₂ m₃ m₄).symm)
        (relabelRight n₁ (finAddAssocEquiv n₂ n₃ n₄).symm)
        (tensor M₁ (tensor M₂ (tensor M₃ M₄))))
      (tensor M₁ (tensor (tensor M₂ M₃) M₄)) := by
    have hr := tensor_congr (MolIso.refl M₁) (molIso_relabel_symm (tensor_assoc M₂ M₃ M₄).symm)
    have heq : tensor M₁ (relabelMol (finAddAssocEquiv m₂ m₃ m₄).symm
          (finAddAssocEquiv n₂ n₃ n₄).symm (tensor M₂ (tensor M₃ M₄))) =
        relabelMol (relabelRight m₁ (finAddAssocEquiv m₂ m₃ m₄).symm)
          (relabelRight n₁ (finAddAssocEquiv n₂ n₃ n₄).symm)
          (tensor M₁ (tensor M₂ (tensor M₃ M₄))) := by
      conv_lhs => rw [← relabelMol_refl_eq M₁]
      exact tensor_relabelMol_eq (Equiv.refl _) (Equiv.refl _) _ _ M₁ _
    rwa [heq] at hr
  have h3 : MolIso
      (relabelMol (relabelRight m₁ (relabelLeft m₄ (finAddCommEquiv m₂ m₃)))
        (relabelRight n₁ (relabelLeft n₄ (finAddCommEquiv n₂ n₃)))
        (tensor M₁ (tensor (tensor M₂ M₃) M₄)))
      (tensor M₁ (tensor (tensor M₃ M₂) M₄)) := by
    have hr := tensor_congr (MolIso.refl M₁)
      (tensor_congr (tensor_comm M₂ M₃) (MolIso.refl M₄))
    have heq1 : tensor (relabelMol (finAddCommEquiv m₂ m₃) (finAddCommEquiv n₂ n₃)
          (tensor M₂ M₃)) M₄ =
        relabelMol (relabelLeft m₄ (finAddCommEquiv m₂ m₃))
          (relabelLeft n₄ (finAddCommEquiv n₂ n₃)) (tensor (tensor M₂ M₃) M₄) := by
      conv_lhs => rw [← relabelMol_refl_eq M₄]
      exact tensor_relabelMol_eq _ _ (Equiv.refl _) (Equiv.refl _) _ M₄
    have heq2 : tensor M₁ (relabelMol (relabelLeft m₄ (finAddCommEquiv m₂ m₃))
          (relabelLeft n₄ (finAddCommEquiv n₂ n₃)) (tensor (tensor M₂ M₃) M₄)) =
        relabelMol (relabelRight m₁ (relabelLeft m₄ (finAddCommEquiv m₂ m₃)))
          (relabelRight n₁ (relabelLeft n₄ (finAddCommEquiv n₂ n₃)))
          (tensor M₁ (tensor (tensor M₂ M₃) M₄)) := by
      conv_lhs => rw [← relabelMol_refl_eq M₁]
      exact tensor_relabelMol_eq (Equiv.refl _) (Equiv.refl _) _ _ M₁ _
    rwa [heq1, heq2] at hr
  have h4 : MolIso
      (relabelMol (relabelRight m₁ (finAddAssocEquiv m₃ m₂ m₄))
        (relabelRight n₁ (finAddAssocEquiv n₃ n₂ n₄))
        (tensor M₁ (tensor (tensor M₃ M₂) M₄)))
      (tensor M₁ (tensor M₃ (tensor M₂ M₄))) := by
    have hr := tensor_congr (MolIso.refl M₁) (tensor_assoc M₃ M₂ M₄)
    have heq : tensor M₁ (relabelMol (finAddAssocEquiv m₃ m₂ m₄) (finAddAssocEquiv n₃ n₂ n₄)
          (tensor (tensor M₃ M₂) M₄)) =
        relabelMol (relabelRight m₁ (finAddAssocEquiv m₃ m₂ m₄))
          (relabelRight n₁ (finAddAssocEquiv n₃ n₂ n₄))
          (tensor M₁ (tensor (tensor M₃ M₂) M₄)) := by
      conv_lhs => rw [← relabelMol_refl_eq M₁]
      exact tensor_relabelMol_eq (Equiv.refl _) (Equiv.refl _) _ _ M₁ _
    rwa [heq] at hr
  have h5 := molIso_relabel_symm (tensor_assoc M₁ M₃ (tensor M₂ M₄)).symm
  have htot := (relabelMol_congr _ _
    (relabelMol_congr _ _ (relabelMol_congr _ _ (relabelMol_congr _ _ h1)))).trans
    ((relabelMol_congr _ _ (relabelMol_congr _ _ (relabelMol_congr _ _ h2))).trans
      ((relabelMol_congr _ _ (relabelMol_congr _ _ h3)).trans
        ((relabelMol_congr _ _ h4).trans h5)))
  rw [relabelMol_relabelMol_eq, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq,
    relabelMol_relabelMol_eq] at htot
  have he : ∀ a b c d : ℕ,
      (finAddAssocEquiv a b (c + d)).trans
        ((relabelRight a (finAddAssocEquiv b c d).symm).trans
          ((relabelRight a (relabelLeft d (finAddCommEquiv b c))).trans
            ((relabelRight a (finAddAssocEquiv c b d)).trans
              (finAddAssocEquiv a c (b + d)).symm))) = swapMiddleEquiv a b c d := by
    intro a b c d
    have hr_trans : ∀ {u₁ u₂ u₃ : ℕ} (f₁ : Fin u₁ ≃ Fin u₂) (f₂ : Fin u₂ ≃ Fin u₃),
        (relabelRight a f₁).trans (relabelRight a f₂) = relabelRight a (f₁.trans f₂) := by
      intro u₁ u₂ u₃ f₁ f₂
      apply Equiv.ext
      intro x
      obtain ⟨ia | iu, rfl⟩ := finSumFinEquiv.surjective x
      · simp only [Equiv.trans_apply, relabelRight_inl]
      · simp only [Equiv.trans_apply, relabelRight_inr]
    dsimp only [swapMiddleEquiv]
    rw [← hr_trans, ← hr_trans]
    rfl
  rw [he m₁ m₂ m₃ m₄, he n₁ n₂ n₃ n₄] at htot
  exact htot

/-- Symmetric monoidal interchange law for `tensor` and `comp`:
`tensor (comp A₁ B₁) (comp A₂ B₂) ≈ comp (tensor A₁ A₂) (tensor B₁ B₂)`. -/
theorem tensor_comp {α : Type u} {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ}
    (A₁ : Mol α m₁ n₁) (B₁ : Mol α n₁ p₁)
    (A₂ : Mol α m₂ n₂) (B₂ : Mol α n₂ p₂) :
    MolIso (tensor (comp A₁ B₁) (comp A₂ B₂))
      (comp (tensor A₁ A₂) (tensor B₁ B₂)) := by
  let X₁ := relabelMol (Equiv.refl (Fin (m₁ + n₁))) (finAddCommEquiv n₁ p₁) (tensor A₁ B₁)
  let X₂ := relabelMol (Equiv.refl (Fin (m₂ + n₂))) (finAddCommEquiv n₂ p₂) (tensor A₂ B₂)
  let Y₂ := relabelMol (relabelLeft n₂ (pullRightFeedbackEquiv m₁ m₂ n₁))
    (relabelLeft n₂ (pullRightFeedbackEquiv p₁ p₂ n₁))
    (relabelMol (finAddAssocEquiv (m₁ + n₁) m₂ n₂).symm (finAddAssocEquiv (p₁ + n₁) p₂ n₂).symm
      (tensor X₁ X₂))
  have hlhs1 : MolIso (tensor (trace n₁ X₁) (trace n₂ X₂)) (trace n₁ (trace n₂ Y₂)) :=
    (trace_tensor_right X₁ (trace n₂ X₂)).symm.trans
      (trace_congr n₁ ((relabelMol_congr _ _ (trace_tensor_left X₁ X₂).symm).trans
        (trace_relabel_ext _ _ n₂ _).symm))
  have hlhs2 : MolIso (trace n₁ (trace n₂ Y₂))
      (trace (n₁ + n₂) (relabelMol (finAddAssocEquiv (m₁ + m₂) n₁ n₂)
        (finAddAssocEquiv (p₁ + p₂) n₁ n₂) Y₂)) :=
    trace_add Y₂
  have heIn : (Equiv.refl (Fin ((m₁ + n₁) + (m₂ + n₂)))).trans
        ((finAddAssocEquiv (m₁ + n₁) m₂ n₂).symm.trans
          ((relabelLeft n₂ (pullRightFeedbackEquiv m₁ m₂ n₁)).trans
            (finAddAssocEquiv (m₁ + m₂) n₁ n₂))) =
      (swapMiddleEquiv m₁ n₁ m₂ n₂).trans (Equiv.refl (Fin ((m₁ + m₂) + (n₁ + n₂)))) := by
    ext x
    simp only [Equiv.trans_apply, Equiv.refl_apply]
    set z₁ := (finAddAssocEquiv (m₁ + n₁) m₂ n₂).symm x
    set z₂ := relabelLeft n₂ (pullRightFeedbackEquiv m₁ m₂ n₁) z₁
    have hz₁ : z₁.val = x.val := finAddAssocEquiv_symm_val (m₁ + n₁) m₂ n₂ x
    have hz₂ : z₂.val = if z₁.val < (m₁ + n₁) + m₂ then
        (if z₁.val < m₁ then z₁.val else if z₁.val < m₁ + n₁ then m₁ + m₂ + (z₁.val - m₁)
          else m₁ + (z₁.val - m₁ - n₁))
        else z₁.val := by
      rw [relabelLeft_val]
      split_ifs with hz
      · have hp := pullRightFeedbackEquiv_val m₁ m₂ n₁ ⟨z₁.val, hz⟩
        dsimp only at hp; split_ifs at hp; omega
      · have hp := pullRightFeedbackEquiv_val m₁ m₂ n₁ ⟨z₁.val, hz⟩
        dsimp only at hp; split_ifs at hp; omega
      · have hp := pullRightFeedbackEquiv_val m₁ m₂ n₁ ⟨z₁.val, hz⟩
        dsimp only at hp; split_ifs at hp; omega
      · omega
    have hr := swapMiddleEquiv_val m₁ n₁ m₂ n₂ x
    rw [finAddAssocEquiv_val]
    split_ifs at hz₂ hr <;> omega
  have heOut : (finSumCongr (finAddCommEquiv n₁ p₁) (finAddCommEquiv n₂ p₂)).trans
        ((finAddAssocEquiv (p₁ + n₁) p₂ n₂).symm.trans
          ((relabelLeft n₂ (pullRightFeedbackEquiv p₁ p₂ n₁)).trans
            (finAddAssocEquiv (p₁ + p₂) n₁ n₂))) =
      (swapMiddleEquiv n₁ p₁ n₂ p₂).trans (finAddCommEquiv (n₁ + n₂) (p₁ + p₂)) := by
    ext x
    simp only [Equiv.trans_apply]
    set l₁ := finSumCongr (finAddCommEquiv n₁ p₁) (finAddCommEquiv n₂ p₂) x
    set l₂ := (finAddAssocEquiv (p₁ + n₁) p₂ n₂).symm l₁
    set l₃ := relabelLeft n₂ (pullRightFeedbackEquiv p₁ p₂ n₁) l₂
    set l₄ := finAddAssocEquiv (p₁ + p₂) n₁ n₂ l₃
    set r₁ := swapMiddleEquiv n₁ p₁ n₂ p₂ x
    set r₂ := finAddCommEquiv (n₁ + n₂) (p₁ + p₂) r₁
    have hl₁ : l₁.val = if x.val < n₁ + p₁ then
        (if x.val < n₁ then p₁ + x.val else x.val - n₁)
        else (p₁ + n₁) + (if x.val - (n₁ + p₁) < n₂ then p₂ + (x.val - (n₁ + p₁))
          else (x.val - (n₁ + p₁)) - n₂) := by
      rw [finSumCongr_val]
      split_ifs with hx
      · have h := finAddCommEquiv_val n₁ p₁ ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · have h := finAddCommEquiv_val n₁ p₁ ⟨x.val, hx⟩; dsimp only at h; split_ifs at h; omega
      · have h := finAddCommEquiv_val n₂ p₂ ⟨x.val - (n₁ + p₁), by omega⟩
        dsimp only at h; split_ifs at h; omega
      · have h := finAddCommEquiv_val n₂ p₂ ⟨x.val - (n₁ + p₁), by omega⟩
        dsimp only at h; split_ifs at h; omega
    have hl₂ : l₂.val = l₁.val := finAddAssocEquiv_symm_val (p₁ + n₁) p₂ n₂ l₁
    have hl₃ : l₃.val = if l₂.val < (p₁ + n₁) + p₂ then
        (if l₂.val < p₁ then l₂.val else if l₂.val < p₁ + n₁ then p₁ + p₂ + (l₂.val - p₁)
          else p₁ + (l₂.val - p₁ - n₁))
        else l₂.val := by
      rw [relabelLeft_val]
      split_ifs with hl
      · have h := pullRightFeedbackEquiv_val p₁ p₂ n₁ ⟨l₂.val, hl⟩
        dsimp only at h; split_ifs at h; omega
      · have h := pullRightFeedbackEquiv_val p₁ p₂ n₁ ⟨l₂.val, hl⟩
        dsimp only at h; split_ifs at h; omega
      · have h := pullRightFeedbackEquiv_val p₁ p₂ n₁ ⟨l₂.val, hl⟩
        dsimp only at h; split_ifs at h; omega
      · omega
    have hl₄ : l₄.val = l₃.val := finAddAssocEquiv_val (p₁ + p₂) n₁ n₂ l₃
    have hr₁ : r₁.val = _ := swapMiddleEquiv_val n₁ p₁ n₂ p₂ x
    have hr₂ : r₂.val = _ := finAddCommEquiv_val (n₁ + n₂) (p₁ + p₂) r₁
    change l₄.val = r₂.val
    by_cases hx1 : x.val < n₁
    · have c1 : l₁.val = p₁ + x.val := by split_ifs at hl₁ <;> omega
      have c3 : l₃.val = p₁ + p₂ + x.val := by split_ifs at hl₃ <;> omega
      have d1 : r₁.val = x.val := by split_ifs at hr₁; omega
      have d2 : r₂.val = p₁ + p₂ + x.val := by split_ifs at hr₂ <;> omega
      omega
    · by_cases hx2 : x.val < n₁ + p₁
      · have c1 : l₁.val = x.val - n₁ := by split_ifs at hl₁; omega
        have c3 : l₃.val = x.val - n₁ := by split_ifs at hl₃ <;> omega
        have d1 : r₁.val = n₁ + n₂ + (x.val - n₁) := by split_ifs at hr₁; omega
        have d2 : r₂.val = x.val - n₁ := by split_ifs at hr₂ <;> omega
        omega
      · by_cases hx3 : x.val < n₁ + p₁ + n₂
        · have c1 : l₁.val = p₁ + n₁ + p₂ + (x.val - (n₁ + p₁)) := by split_ifs at hl₁ <;> omega
          have c3 : l₃.val = p₁ + n₁ + p₂ + (x.val - (n₁ + p₁)) := by split_ifs at hl₃ <;> omega
          have d1 : r₁.val = n₁ + (x.val - (n₁ + p₁)) := by split_ifs at hr₁; omega
          have d2 : r₂.val = p₁ + p₂ + n₁ + (x.val - (n₁ + p₁)) := by split_ifs at hr₂ <;> omega
          omega
        · have c1 : l₁.val = p₁ + n₁ + (x.val - (n₁ + p₁) - n₂) := by split_ifs at hl₁ <;> omega
          have c3 : l₃.val = p₁ + (x.val - (n₁ + p₁) - n₂) := by split_ifs at hl₃ <;> omega
          have d1 : r₁.val = x.val := by split_ifs at hr₁; omega
          have d2 : r₂.val = x.val - (n₁ + n₂) := by split_ifs at hr₂ <;> omega
          omega
  have htenX : tensor X₁ X₂ =
      relabelMol (Equiv.refl (Fin ((m₁ + n₁) + (m₂ + n₂))))
        (finSumCongr (finAddCommEquiv n₁ p₁) (finAddCommEquiv n₂ p₂))
        (tensor (tensor A₁ B₁) (tensor A₂ B₂)) := by
    have h := tensor_relabelMol_eq (Equiv.refl (Fin (m₁ + n₁))) (finAddCommEquiv n₁ p₁)
      (Equiv.refl (Fin (m₂ + n₂))) (finAddCommEquiv n₂ p₂) (tensor A₁ B₁) (tensor A₂ B₂)
    have hId : finSumCongr (Equiv.refl (Fin (m₁ + n₁))) (Equiv.refl (Fin (m₂ + n₂))) =
        Equiv.refl (Fin ((m₁ + n₁) + (m₂ + n₂))) := by
      ext x; simp only [finSumCongr_val, Equiv.refl_apply]; split_ifs <;> omega
    rw [hId] at h
    exact h
  have hcore : MolIso
      (relabelMol (finAddAssocEquiv (m₁ + m₂) n₁ n₂) (finAddAssocEquiv (p₁ + p₂) n₁ n₂) Y₂)
      (relabelMol (Equiv.refl (Fin ((m₁ + m₂) + (n₁ + n₂))))
        (finAddCommEquiv (n₁ + n₂) (p₁ + p₂))
        (tensor (tensor A₁ A₂) (tensor B₁ B₂))) := by
    dsimp only [Y₂]
    rw [htenX, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq, relabelMol_relabelMol_eq,
      heIn, heOut, ← relabelMol_relabelMol_eq]
    exact relabelMol_congr _ _ (tensor_four_interchange A₁ B₁ A₂ B₂)
  exact hlhs1.trans (hlhs2.trans (trace_congr (n₁ + n₂) hcore))

/-- Disconnected `0 → 0` garbage molecules factor out of the left argument of `comp`. -/
theorem comp_garb_left {α : Type u} {m n p : ℕ}
    (M₁ : Mol α m n) (G : Mol α 0 0) (M₂ : Mol α n p) :
    MolIso (comp (tensor M₁ G) M₂) (tensor (comp M₁ M₂) G) :=
  (comp_congr (MolIso.refl (tensor M₁ G)) (tensor_emptyMol_right M₂).symm).trans
    ((tensor_comp M₁ M₂ G emptyMol).symm.trans
      (tensor_congr (MolIso.refl (comp M₁ M₂)) (comp_id_right G)))

/-- Disconnected `0 → 0` garbage molecules factor out of the right argument of `comp`. -/
theorem comp_garb_right {α : Type u} {m n p : ℕ}
    (M₁ : Mol α m n) (M₂ : Mol α n p) (G : Mol α 0 0) :
    MolIso (comp M₁ (tensor M₂ G)) (tensor (comp M₁ M₂) G) :=
  (comp_congr (tensor_emptyMol_right M₁).symm (MolIso.refl (tensor M₂ G))).trans
    ((tensor_comp M₁ M₂ emptyMol G).symm.trans
      (tensor_congr (MolIso.refl (comp M₁ M₂)) (comp_id_left G)))

end AssociativityAndInterchange

end

end Papers.arxiv_1309_6914
