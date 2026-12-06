module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingqing Zhai, Huiqiu Lin, Shicai Gong, "Spectral conditions for the existence of specified paths
and cycles in graphs", arXiv:1309.6700 (v1, 2013-09-25), https://arxiv.org/abs/1309.6700.
Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1309_6700.BipartiteSpectral

/-!
# Main Spectral Extremal Theorems (Lemma 2.3 and Theorems 1.3–1.4) for `arXiv:1309.6700`

This module formalizes the general (not necessarily bipartite) spectral extremal characterizations
of Zhai--Lin--Gong (`arXiv:1309.6700v1`), together with intended-domain witnesses and compiling
counterexamples documenting every statement discrepancy in the compiled source (all under
`namespace Papers.arxiv_1309_6700`):

1. **Lemma 2.3 (`main.tex:412-416`)**:
   `Connected.exists_spanning_isBipartite_adjMinEigenvalue_le_iff_iso`.
2. **Theorem 1.3 (`main.tex:191-200`, `C_t`-free least eigenvalue bound)**:
   `adjMinEigenvalue_of_free_cycleGraph`.
3. **Theorem 1.4 (`main.tex:202-210`, `P_t`-free least eigenvalue bound)**:
   `adjMinEigenvalue_of_free_pathGraph`.
4. **Intended-domain witnesses**:
   `witness_cycleGraph_pathGraph_free_completeBipartite_two_four`,
   `witness_cycleGraph_pathGraph_free_completeBipartite_two_three`,
   `witness_pathGraph_five_free_k22_sum_k1`, and
   `witness_nonbipartite_disconnected_strict_ineq`.
5. **Compiling formalization-note counterexamples**:
   `erratum_lemma_one_one_equality_k_one`,
   `erratum_lemma_one_two_inequality_missing_card_hyps`,
   `erratum_lemma_one_two_equality_k_one`,
   `erratum_theorem_two_one_proof_path_through_center`,
   `erratum_theorems_two_two_and_one_four_t_three`, and
   `erratum_lemma_two_three_disconnected`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1309.6700v1`):
- Section 2 (Lemma 2.3, lines 412--416):
  `Connected.exists_spanning_isBipartite_adjMinEigenvalue_le_iff_iso`
  (building on `SimpleGraph.exists_spanning_isBipartite_adjMinEigenvalue_le` and
  `SimpleGraph.Connected.exists_spanning_isBipartite_adjMinEigenvalue_le`).
- Section 1 & Section 2 (Theorem 1.3, lines 191--200 and 418--419):
  `adjMinEigenvalue_of_free_cycleGraph`.
- Section 1 & Section 2 (Theorem 1.4, lines 202--210 and 418--419):
  `adjMinEigenvalue_of_free_pathGraph`.

## Formalization Notes

Six compiling counterexamples on genuine graph carriers formalize all statement and proof-step
discrepancies in `arXiv:1309.6700v1` (`main.tex`):
1. Lemma 1.1 (`main.tex`, lines 173--178) equality at `k = 1` without connectedness
   (`erratum_lemma_one_one_equality_k_one`: `K_2 ⊕ K_2`).
2. Lemma 1.2 (`main.tex`, lines 181--189) inequality without `|N(u)| ≥ k` and `|N^2(u)| ≥ k - 1`
   (`erratum_lemma_one_two_inequality_missing_card_hyps`: `P_3`, `u = 0`, `k = 3`).
3. Lemma 1.2 (`main.tex`, lines 181--189) equality at `k = 1`
   (`erratum_lemma_one_two_equality_k_one`: 6-vertex diameter-3 tree).
4. Proof of Theorem 2.1(ii) (`main.tex`, lines 342--343) claiming `G` avoids `P_{2k+1}` with
   both endpoints in `N(u)` rather than the `u`-avoiding induced subgraph `G[N(u) ∪ N^2(u)]`
   (`erratum_theorem_two_one_proof_path_through_center`).
5. Theorems 2.2(ii) (`main.tex`, lines 374--376) and 1.4(ii) (`main.tex`, lines 207--209)
   at `t = 3` (`erratum_theorems_two_two_and_one_four_t_three`: `K_2 ⊕ K_1`).
6. Lemma 2.3 (`main.tex`, lines 412--416) equality without connectedness
   (`erratum_lemma_two_three_disconnected`: `K_3 ⊕ K_{2,2}`).
-/

public section

namespace Papers.arxiv_1309_6700

open SimpleGraph Finset

/-! ### 1. Structural Helpers -/

section Helpers

private lemma iso_completeBipartiteGraph_zero_of_eq_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G = ⊥) {m : ℕ} (hm : Fintype.card V = m) :
    Nonempty (G ≃g _root_.completeBipartiteGraph (Fin 0) (Fin m)) := by
  let e : V ≃ Fin 0 ⊕ Fin m := Fintype.equivOfCardEq (by simp [hm])
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  rw [hG, bot_adj, iff_false]
  intro hadj
  rcases hea : e a with x | y <;> rcases heb : e b with x' | y'
  · exact x.elim0
  · exact x.elim0
  · exact x'.elim0
  · simp [hea, heb] at hadj

private lemma eq_bot_of_free_pathGraph_two {V : Type*} {G : SimpleGraph V}
    (hfree : (SimpleGraph.pathGraph 2).Free G) : G = ⊥ := by
  classical
  ext u v
  simp only [bot_adj, iff_false]
  intro hadj
  refine hfree ⟨{
    toHom := ⟨fun i ↦ if i = 0 then u else v, fun {a b} hab ↦ ?_⟩
    injective' := fun a b heq ↦ ?_ }⟩
  · fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] at hab
    · exact hadj
    · exact hadj.symm
  · fin_cases a <;> fin_cases b <;> simp_all [hadj.ne, hadj.ne.symm]

private lemma connected_completeBipartiteGraph_fin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (_root_.completeBipartiteGraph (Fin a) (Fin b)).Connected := by
  let a₀ : Fin a := ⟨0, ha⟩
  let b₀ : Fin b := ⟨0, hb⟩
  have : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl a₀⟩
  refine ⟨fun u v ↦ ?_⟩
  rcases u with x | y <;> rcases v with x' | y'
  · have h1 : (_root_.completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl x) (.inr b₀) := by simp
    have h2 : (_root_.completeBipartiteGraph (Fin a) (Fin b)).Adj (.inr b₀) (.inl x') := by simp
    exact h1.reachable.trans h2.reachable
  · exact (show (_root_.completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl x) (.inr y') by
      simp).reachable
  · exact (show (_root_.completeBipartiteGraph (Fin a) (Fin b)).Adj (.inr y) (.inl x') by
      simp).reachable
  · have h1 : (_root_.completeBipartiteGraph (Fin a) (Fin b)).Adj (.inr y) (.inl a₀) := by simp
    have h2 : (_root_.completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl a₀) (.inr y') := by simp
    exact h1.reachable.trans h2.reachable

private lemma eq_of_le_of_iso {V : Type*} [Finite V] {H G : SimpleGraph V}
    (hHG : H ≤ G) (φ : G ≃g H) : H = G := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono hHG he
  have hcard : G.edgeFinset.card ≤ H.edgeFinset.card := φ.symm.card_edgeFinset_eq.symm.le
  have heq : H.edgeFinset = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard
  ext u v
  rw [← mem_edgeSet, ← mem_edgeSet, ← mem_edgeFinset, ← mem_edgeFinset, heq]

private lemma adjMinEigenvalue_of_spanning_bipartite_bound {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hbound : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G → H.IsBipartite →
      H.adjSpectralRadius ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) ∧
        (H.adjSpectralRadius = Real.sqrt ((a : ℝ) * (b : ℝ)) →
          Nonempty (H ≃g _root_.completeBipartiteGraph (Fin a) (Fin b)))) :
    -Real.sqrt ((a : ℝ) * (b : ℝ)) ≤ G.adjMinEigenvalue ∧
      (G.adjMinEigenvalue = -Real.sqrt ((a : ℝ) * (b : ℝ)) ↔
        Nonempty (G ≃g _root_.completeBipartiteGraph (Fin a) (Fin b))) := by
  classical
  obtain ⟨H, hHG, hHbip, hHle⟩ := G.exists_spanning_isBipartite_adjMinEigenvalue_le
  have hH_spec := hbound H hHG hHbip
  have hH_neg : -Real.sqrt ((a : ℝ) * (b : ℝ)) ≤ H.adjMinEigenvalue := by
    rw [hHbip.adjMinEigenvalue_eq_neg_adjSpectralRadius]
    exact neg_le_neg hH_spec.1
  refine ⟨hH_neg.trans hHle, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩⟩
  · have hH_rho : H.adjSpectralRadius = Real.sqrt ((a : ℝ) * (b : ℝ)) := by
      have hmin_eq : H.adjMinEigenvalue = -Real.sqrt ((a : ℝ) * (b : ℝ)) :=
        le_antisymm (hHle.trans_eq heq) hH_neg
      rw [hHbip.adjMinEigenvalue_eq_neg_adjSpectralRadius] at hmin_eq
      linarith
    obtain ⟨φ⟩ := hH_spec.2 hH_rho
    have hH_conn : H.Connected :=
      φ.symm.connected_iff.mp (connected_completeBipartiteGraph_fin ha hb)
    have hG_conn : G.Connected := hH_conn.mono hHG
    obtain ⟨H', hH'G, hH'bip, hH'spec⟩ := hG_conn.exists_spanning_isBipartite_adjMinEigenvalue_le
    obtain ⟨hH'le, hH'eq⟩ := hH'spec
    have hH'_bound := hbound H' hH'G hH'bip
    have hH'_neg : -Real.sqrt ((a : ℝ) * (b : ℝ)) ≤ H'.adjMinEigenvalue := by
      rw [hH'bip.adjMinEigenvalue_eq_neg_adjSpectralRadius]
      exact neg_le_neg hH'_bound.1
    have hH'_min_eq : H'.adjMinEigenvalue = G.adjMinEigenvalue :=
      le_antisymm hH'le (heq ▸ hH'_neg)
    have hH'_eq_G : H' = G := hH'eq.mp hH'_min_eq
    have hH'_rho : H'.adjSpectralRadius = Real.sqrt ((a : ℝ) * (b : ℝ)) := by
      rw [hH'bip.adjMinEigenvalue_eq_neg_adjSpectralRadius] at hH'_min_eq
      linarith
    obtain ⟨ψ⟩ := hH'_bound.2 hH'_rho
    exact ⟨(hH'_eq_G ▸ ψ)⟩
  · rw [φ.adjMinEigenvalue_eq, adjMinEigenvalue_completeBipartiteGraph_fin]

private def copyPathFourCompleteBipartiteTwoTwo :
    (y : Fin 2 ⊕ Fin 2) →
      { f : Copy (SimpleGraph.pathGraph 4) (_root_.completeBipartiteGraph (Fin 2) (Fin 2)) //
        f 0 = y }
  | .inl a =>
    { val :=
        { toHom :=
            { toFun := ![Sum.inl a, Sum.inr 0, Sum.inl (a + 1), Sum.inr 1]
              map_rel' := fun {i j} hij ↦ by
                have ha : a + 1 ≠ a := by fin_cases a <;> decide
                fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] at hij <;> simp }
          injective' := fun i j hij ↦ by
            have ha : a + 1 ≠ a := by fin_cases a <;> decide
            fin_cases i <;> fin_cases j <;> simp_all }
      property := rfl }
  | .inr b =>
    { val :=
        { toHom :=
            { toFun := ![Sum.inr b, Sum.inl 0, Sum.inr (b + 1), Sum.inl 1]
              map_rel' := fun {i j} hij ↦ by
                have hb : b + 1 ≠ b := by fin_cases b <;> decide
                fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] at hij <;> simp }
          injective' := fun i j hij ↦ by
            have hb : b + 1 ≠ b := by fin_cases b <;> decide
            fin_cases i <;> fin_cases j <;> simp_all }
      property := rfl }

private lemma not_adj_isolated_of_iso_k22_sum_bot_one {V : Type*} {G H : SimpleGraph V}
    (hHG : H ≤ G) (hfree : (SimpleGraph.pathGraph 5).Free G)
    (φ : H ≃g _root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g (⊥ : SimpleGraph (Fin 1)))
    (w : V) : ¬ G.Adj (φ.symm (Sum.inr 0)) w := by
  let z := φ.symm (Sum.inr 0)
  intro hzw
  have hw_ne : w ≠ z := hzw.ne.symm
  cases hφw : φ w with
  | inr c =>
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    exact hw_ne (φ.injective (by simpa [z] using hφw))
  | inl y =>
    obtain ⟨f4, hf4⟩ := copyPathFourCompleteBipartiteTwoTwo y
    let emb : Copy (_root_.completeBipartiteGraph (Fin 2) (Fin 2)) G :=
      (Copy.ofLE H G hHG).comp (φ.symm.toCopy.comp Embedding.sumInl.toCopy)
    let g : Copy (SimpleGraph.pathGraph 4) G := emb.comp f4
    have hg0 : g 0 = w := by
      change φ.symm (Sum.inl (f4 0)) = w
      rw [hf4, ← hφw, φ.symm_apply_apply]
    have hg_ne : ∀ i : Fin 4, g i ≠ z := fun i heq ↦ by
      have hinj : (Sum.inl (f4 i) : (Fin 2 ⊕ Fin 2) ⊕ Fin 1) = Sum.inr 0 :=
        φ.symm.injective (by change φ.symm (Sum.inl (f4 i)) = z; exact heq)
      cases hinj
    let toFun5 : Fin 5 → V := fun i ↦ if hi : i.val = 0 then z else g ⟨i.val - 1, by omega⟩
    have hmap5 : ∀ {a b : Fin 5}, (SimpleGraph.pathGraph 5).Adj a b → G.Adj (toFun5 a) (toFun5 b) :=
      fun {a b} hab ↦ by
        rw [pathGraph_adj] at hab
        have hstep : ∀ {p q : Fin 5}, p.val + 1 = q.val → G.Adj (toFun5 p) (toFun5 q) := by
          intro p q hpq
          by_cases hp0 : p.val = 0
          · have hq0 : q.val ≠ 0 := by omega
            have hq1 : (⟨q.val - 1, by omega⟩ : Fin 4) = 0 :=
              Fin.ext (show q.val - 1 = 0 by omega)
            simp only [toFun5, hp0, ↓reduceDIte, hq0, hq1, hg0]
            exact hzw
          · have hq0 : q.val ≠ 0 := by omega
            simp only [toFun5, hp0, ↓reduceDIte, hq0]
            refine g.toHom.map_adj ?_
            rw [pathGraph_adj]
            left
            change (p.val - 1) + 1 = q.val - 1
            omega
        rcases hab with hpq | hqp
        · exact hstep hpq
        · exact (hstep hqp).symm
    have hinj5 : Function.Injective toFun5 := fun a b heq ↦ by
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (ha0.trans hb0.symm)
      · simp only [toFun5, ha0, ↓reduceDIte, hb0] at heq
        exact False.elim (hg_ne _ heq.symm)
      · simp only [toFun5, ha0, ↓reduceDIte, hb0] at heq
        exact False.elim (hg_ne _ heq)
      · simp only [toFun5, ha0, ↓reduceDIte, hb0] at heq
        have hin := Fin.mk.inj (g.injective heq)
        exact Fin.ext (by omega)
    exact hfree ⟨Copy.mk ⟨toFun5, hmap5⟩ hinj5⟩

private noncomputable def iso_induce_compl_sum_bot_one {V : Type*} (G : SimpleGraph V) (z : V)
    (hz : ∀ w : V, ¬ G.Adj z w) :
    G ≃g G.induce {v : V | v ≠ z} ⊕g (⊥ : SimpleGraph (Fin 1)) := by
  classical
  let S : Set V := {v : V | v ≠ z}
  let e : V ≃ S ⊕ Fin 1 :=
    { toFun := fun v ↦ if hv : v ≠ z then Sum.inl ⟨v, hv⟩ else Sum.inr 0
      invFun := Sum.elim Subtype.val (fun _ ↦ z)
      left_inv := fun v ↦ by
        by_cases hv : v ≠ z
        · simp [hv]
        · push Not at hv; simp [hv]
      right_inv := fun s ↦ by
        cases s with
        | inl x => have hx : x.1 ≠ z := x.2; simp [hx]
        | inr c => have hc : c = 0 := Subsingleton.elim c 0; subst hc; simp }
  refine { toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }
  change (G.induce S ⊕g (⊥ : SimpleGraph (Fin 1))).Adj (e u) (e v) ↔ G.Adj u v
  by_cases hu : u ≠ z <;> by_cases hv : v ≠ z
  · simp [e, hu, hv]
  · push Not at hv
    have heu : e u = Sum.inl ⟨u, hu⟩ := by
      dsimp only [e, Equiv.coe_fn_mk]
      exact dite_eq_left hu
    have hev : e v = Sum.inr 0 := by
      dsimp only [e, Equiv.coe_fn_mk]
      exact dite_eq_right (fun h ↦ h hv)
    rw [heu, hev, sum_adj]
    exact iff_of_false not_false fun hadj ↦ hz u (hv ▸ hadj.symm)
  · push Not at hu
    have heu : e u = Sum.inr 0 := by
      dsimp only [e, Equiv.coe_fn_mk]
      exact dite_eq_right (fun h ↦ h hu)
    have hev : e v = Sum.inl ⟨v, hv⟩ := by
      dsimp only [e, Equiv.coe_fn_mk]
      exact dite_eq_left hv
    rw [heu, hev, sum_adj]
    exact iff_of_false not_false fun hadj ↦ hz v (hu ▸ hadj)
  · push Not at hu hv
    have hez : e z = Sum.inr 0 := by
      dsimp only [e, Equiv.coe_fn_mk]
      exact dite_eq_right (fun h ↦ h rfl)
    rw [hu, hv, hez]
    simp only [sum_adj, bot_adj]
    exact iff_of_false not_false (G.loopless.irrefl z)

end Helpers

/-! ### 2. Lemma 2.3 (`main.tex:412-416`) -/

section LemmaTwoThree

/-- **Lemma 2.3** (`main.tex:412-416`, source label `le3`): every connected finite simple graph `G`
admits a spanning bipartite subgraph `H ≤ G` with `H.adjMinEigenvalue ≤ G.adjMinEigenvalue`, and
equality holds if and only if `G` is isomorphic to `H`. -/
theorem Connected.exists_spanning_isBipartite_adjMinEigenvalue_le_iff_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      ∀ [DecidableRel H.Adj],
        H.adjMinEigenvalue ≤ G.adjMinEigenvalue ∧
          (H.adjMinEigenvalue = G.adjMinEigenvalue ↔ Nonempty (G ≃g H)) := by
  obtain ⟨H, hHG, hHbip, hspec⟩ := hG.exists_spanning_isBipartite_adjMinEigenvalue_le
  refine ⟨H, hHG, hHbip, fun [DecidableRel H.Adj] ↦ ?_⟩
  obtain ⟨hle, heq⟩ := hspec
  refine ⟨hle, heq.trans ⟨fun hEq ↦ ⟨by subst hEq; exact Iso.refl⟩,
    fun ⟨φ⟩ ↦ eq_of_le_of_iso hHG φ⟩⟩

end LemmaTwoThree

/-! ### 3. Theorem 1.3 (`main.tex:191-200`): `C_t`-Free Least Eigenvalue Bound -/

section TheoremOneThree

/-- **Theorem 1.3** (`main.tex:191-200`, source label `th1`): for any finite `C_t`-free simple graph
`G` on `n` vertices:
(i) if `t` is odd or `n < t`, then `G.adjMinEigenvalue ≥ -√(⌊n / 2⌋ · ⌈n / 2⌉)`, with equality
if and only if `G ≃g K_{⌊n / 2⌋, ⌈n / 2⌉}`;
(ii) if `t = 2 * k + 2` and `t ≤ n`, then `G.adjMinEigenvalue ≥ -√(k · (n - k))`, with equality
if and only if `G ≃g K_{k, n - k}`. -/
theorem adjMinEigenvalue_of_free_cycleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (SimpleGraph.cycleGraph t).Free G) :
    ((Odd t ∨ Fintype.card V < t) →
      -Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ≤
          G.adjMinEigenvalue ∧
        (G.adjMinEigenvalue =
            -Real.sqrt
              (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ↔
          Nonempty (G ≃g _root_.completeBipartiteGraph (Fin (Fintype.card V / 2))
            (Fin ((Fintype.card V + 1) / 2))))) ∧
    (∀ {k : ℕ}, t = 2 * k + 2 → t ≤ Fintype.card V →
      -Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ≤ G.adjMinEigenvalue ∧
        (G.adjMinEigenvalue = -Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ↔
          Nonempty (G ≃g _root_.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k))))) := by
  refine ⟨fun hcase ↦ ?_, fun {k} ht hn ↦ ?_⟩
  · by_cases hcard0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
      have hbot : G = ⊥ := Subsingleton.elim G ⊥
      have h0 : Fintype.card V / 2 = 0 := by omega
      have h1 : (Fintype.card V + 1) / 2 = 0 := by omega
      rw [h0, h1]
      simp [adjMinEigenvalue_isEmpty, iso_completeBipartiteGraph_zero_of_eq_bot hbot hcard0]
    · by_cases hcard1 : Fintype.card V = 1
      · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
        have hbot : G = ⊥ := by
          ext u v; simp only [bot_adj, iff_false]; intro hadj
          exact hadj.ne (Subsingleton.elim u v)
        have h0 : Fintype.card V / 2 = 0 := by omega
        have h1 : (Fintype.card V + 1) / 2 = 1 := by omega
        rw [h0, h1]
        subst hbot
        simp [iso_completeBipartiteGraph_zero_of_eq_bot rfl hcard1]
      · have hn2 : 2 ≤ Fintype.card V := by omega
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        refine adjMinEigenvalue_of_spanning_bipartite_bound (by omega) (by omega)
          fun H _ hHG hHbip ↦ ?_
        have hHfree : (SimpleGraph.cycleGraph t).Free H := fun h ↦
          hfree (h.trans (IsContained.of_le hHG))
        obtain ⟨hle, heq⟩ :=
          (IsBipartite.adjSpectralRadius_of_free_cycleGraph hHbip hHfree).1 hcase
        exact ⟨hle, heq.mp⟩
  · subst ht
    by_cases hk0 : k = 0
    · subst hk0
      classical
      have hle2 : SimpleGraph.cycleGraph 2 ≤ SimpleGraph.pathGraph 2 := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj, cycleGraph_adj]
      have hfreeP2 : (SimpleGraph.pathGraph 2).Free G := fun ⟨f⟩ ↦
        hfree ⟨f.comp (Copy.ofLE _ _ hle2)⟩
      have hbot : G = ⊥ := eq_bot_of_free_pathGraph_two hfreeP2
      subst hbot
      simp [iso_completeBipartiteGraph_zero_of_eq_bot rfl rfl]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      refine adjMinEigenvalue_of_spanning_bipartite_bound hk1 (by omega)
        fun H _ hHG hHbip ↦ ?_
      have hHfree : (SimpleGraph.cycleGraph (2 * k + 2)).Free H := fun h ↦
        hfree (h.trans (IsContained.of_le hHG))
      obtain ⟨hle, heq⟩ :=
        (IsBipartite.adjSpectralRadius_of_free_cycleGraph hHbip hHfree).2 rfl hn
      exact ⟨hle, heq.mp⟩

end TheoremOneThree

/-! ### 4. Theorem 1.4 (`main.tex:202-210`): `P_t`-Free Least Eigenvalue Bound -/

section TheoremOneFour

private lemma adjMinEigenvalue_of_free_pathGraph_five_k22_sum_k1 {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] (hHG : H ≤ G)
    (hfree : (SimpleGraph.pathGraph 5).Free G) (hcard : Fintype.card V = 5)
    (hG_min : G.adjMinEigenvalue = -2)
    (φ : H ≃g _root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g (⊥ : SimpleGraph (Fin 1))) :
    Nonempty (G ≃g _root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  classical
  let z : V := φ.symm (Sum.inr 0)
  let S : Set V := {v : V | v ≠ z}
  have hz_iso : ∀ w : V, ¬ G.Adj z w := not_adj_isolated_of_iso_k22_sum_bot_one hHG hfree φ
  have hG_sum : Nonempty (G ≃g G.induce S ⊕g (⊥ : SimpleGraph (Fin 1))) :=
    ⟨iso_induce_compl_sum_bot_one G z hz_iso⟩
  obtain ⟨ψG⟩ := hG_sum
  have hS_min : (G.induce S).adjMinEigenvalue = -2 := by
    have hsum_eq := ψG.adjMinEigenvalue_eq
    rw [adjMinEigenvalue_sum, adjMinEigenvalue_bot] at hsum_eq
    have hle0 : (G.induce S).adjMinEigenvalue ≤ 0 := (G.induce S).adjMinEigenvalue_nonpos
    rw [min_eq_left hle0] at hsum_eq
    linarith
  have hHS_le : H.induce S ≤ G.induce S := fun _ _ h ↦ hHG h
  have hHS_iso : Nonempty (H.induce S ≃g _root_.completeBipartiteGraph (Fin 2) (Fin 2)) := by
    let eS : S ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := fun x ↦ match h : φ x.1 with
          | .inl y => y
          | .inr c => False.elim (x.2 (φ.injective (h.trans (by
              rw [Subsingleton.elim c 0]; exact (φ.apply_symm_apply _).symm))))
        invFun := fun y ↦ ⟨φ.symm (Sum.inl y), fun heq ↦ by
          have hinj : (Sum.inl y : (Fin 2 ⊕ Fin 2) ⊕ Fin 1) = Sum.inr 0 :=
            φ.symm.injective heq
          cases hinj⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          dsimp only
          split
          · rename_i y hφx
            ext; dsimp only; rw [← hφx, φ.symm_apply_apply]
          · rename_i c hφx
            exact False.elim (hx (φ.injective (hφx.trans (by
              rw [Subsingleton.elim c 0]; exact (φ.apply_symm_apply _).symm))))
        right_inv := fun y ↦ by
          dsimp only
          split
          · rename_i y' hφ
            have h' : (Sum.inl y : (Fin 2 ⊕ Fin 2) ⊕ Fin 1) = Sum.inl y' := by
              rw [← φ.apply_symm_apply (Sum.inl y), hφ]
            exact (Sum.inl.inj h').symm
          · rename_i c hφ
            have h' : (Sum.inl y : (Fin 2 ⊕ Fin 2) ⊕ Fin 1) = Sum.inr c := by
              rw [← φ.apply_symm_apply (Sum.inl y), hφ]
            cases h' }
    refine ⟨{ toEquiv := eS, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    change (_root_.completeBipartiteGraph (Fin 2) (Fin 2)).Adj (eS a) (eS b) ↔ H.Adj a.1 b.1
    have hinv : ∀ x : S, φ x.1 = Sum.inl (eS x) := fun x ↦ by
      dsimp only [eS, Equiv.coe_fn_mk]
      split
      · rename_i y hφ; exact hφ
      · rename_i c hφ
        exact False.elim (x.2 (φ.injective (hφ.trans (by
          rw [Subsingleton.elim c 0]; exact (φ.apply_symm_apply _).symm))))
    rw [← φ.map_rel_iff, hinv a, hinv b, sum_adj]
  obtain ⟨φS⟩ := hHS_iso
  have hS_card : Fintype.card S = 4 := by
    have hc := Fintype.card_congr ψG.toEquiv
    rw [Fintype.card_sum, Fintype.card_fin, hcard] at hc
    omega
  have hS_conn : (G.induce S).Connected :=
    (φS.symm.connected_iff.mp
      (connected_completeBipartiteGraph_fin (a := 2) (b := 2) (by decide) (by decide))).mono hHS_le
  obtain ⟨K, hKS, hKbip, hKspec⟩ := hS_conn.exists_spanning_isBipartite_adjMinEigenvalue_le
  obtain ⟨hKle, hKeq⟩ := hKspec
  have hK_rho_le : K.adjSpectralRadius ≤ 2 := by
    have hle := hKbip.adjSpectralRadius_le_sqrt_div_two_mul
    rw [hS_card] at hle
    norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num] at hle
    rwa [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hle
  have hK_min_ge : -2 ≤ K.adjMinEigenvalue := by
    rw [hKbip.adjMinEigenvalue_eq_neg_adjSpectralRadius]
    linarith
  have hK_min_eq : K.adjMinEigenvalue = (G.induce S).adjMinEigenvalue :=
    le_antisymm hKle (hS_min ▸ hK_min_ge)
  have hK_eq_S : K = G.induce S := hKeq.mp hK_min_eq
  have hK_rho_eq :
      K.adjSpectralRadius =
        Real.sqrt (((Fintype.card S / 2 : ℕ) : ℝ) * (((Fintype.card S + 1) / 2 : ℕ) : ℝ)) := by
    have hmin_eq : K.adjMinEigenvalue = -2 := hK_min_eq.trans hS_min
    rw [hKbip.adjMinEigenvalue_eq_neg_adjSpectralRadius] at hmin_eq
    rw [hS_card]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  obtain ⟨φK⟩ := (IsBipartite.adjSpectralRadius_eq_sqrt_div_two_mul_iff hKbip).mp hK_rho_eq
  have hS_iso_k22 :
      Nonempty (G.induce S ≃g _root_.completeBipartiteGraph (Fin 2) (Fin 2)) := by
    have h4a : Fintype.card S / 2 = 2 := by rw [hS_card]
    have h4b : (Fintype.card S + 1) / 2 = 2 := by rw [hS_card]
    exact ⟨(hK_eq_S ▸ φK).trans (completeBipartiteGraphCongr (finCongr h4a) (finCongr h4b))⟩
  obtain ⟨ψS⟩ := hS_iso_k22
  exact ⟨ψG.trans (Iso.sumCongr ψS Iso.refl)⟩

/-- **Theorem 1.4** (`main.tex:202-210`, source label `th2`): for any finite `P_t`-free simple graph
`G` on `n` vertices:
(i) if `n < t`, then `G.adjMinEigenvalue ≥ -√(⌊n / 2⌋ · ⌈n / 2⌉)`, with equality if and only if
`G ≃g K_{⌊n / 2⌋, ⌈n / 2⌉}`;
(ii) if `t ≠ 3` and `t ≤ n`, letting `k = (t - 2) / 2`, then
`G.adjMinEigenvalue ≥ -√(k · (n - k))`, with equality if and only if `G ≃g K_{k, n - k}` or
`(n = 5 ∧ t = 5 ∧ G ≃g K_{2,2} ⊕g K_1)`. -/
theorem adjMinEigenvalue_of_free_pathGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hfree : (SimpleGraph.pathGraph t).Free G) :
    (Fintype.card V < t →
      -Real.sqrt (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ≤
          G.adjMinEigenvalue ∧
        (G.adjMinEigenvalue =
            -Real.sqrt
              (((Fintype.card V / 2 : ℕ) : ℝ) * (((Fintype.card V + 1) / 2 : ℕ) : ℝ)) ↔
          Nonempty (G ≃g _root_.completeBipartiteGraph (Fin (Fintype.card V / 2))
            (Fin ((Fintype.card V + 1) / 2))))) ∧
    (t ≠ 3 → t ≤ Fintype.card V →
      -Real.sqrt ((((t - 2) / 2 : ℕ) : ℝ) * ((Fintype.card V - (t - 2) / 2 : ℕ) : ℝ)) ≤
          G.adjMinEigenvalue ∧
        (G.adjMinEigenvalue =
            -Real.sqrt ((((t - 2) / 2 : ℕ) : ℝ) * ((Fintype.card V - (t - 2) / 2 : ℕ) : ℝ)) ↔
          Nonempty (G ≃g _root_.completeBipartiteGraph (Fin ((t - 2) / 2))
            (Fin (Fintype.card V - (t - 2) / 2))) ∨
            (Fintype.card V = 5 ∧ t = 5 ∧
              Nonempty (G ≃g
                _root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g
                  (⊥ : SimpleGraph (Fin 1)))))) := by
  refine ⟨fun hnt ↦ ?_, fun ht3 htn ↦ ?_⟩
  · by_cases hcard0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
      have hbot : G = ⊥ := Subsingleton.elim G ⊥
      have h0 : Fintype.card V / 2 = 0 := by omega
      have h1 : (Fintype.card V + 1) / 2 = 0 := by omega
      rw [h0, h1]
      simp [adjMinEigenvalue_isEmpty, iso_completeBipartiteGraph_zero_of_eq_bot hbot hcard0]
    · by_cases hcard1 : Fintype.card V = 1
      · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
        have hbot : G = ⊥ := by
          ext u v; simp only [bot_adj, iff_false]; intro hadj
          exact hadj.ne (Subsingleton.elim u v)
        have h0 : Fintype.card V / 2 = 0 := by omega
        have h1 : (Fintype.card V + 1) / 2 = 1 := by omega
        rw [h0, h1]
        subst hbot
        simp [iso_completeBipartiteGraph_zero_of_eq_bot rfl hcard1]
      · have hn2 : 2 ≤ Fintype.card V := by omega
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        refine adjMinEigenvalue_of_spanning_bipartite_bound (by omega) (by omega)
          fun H _ hHG hHbip ↦ ?_
        have hHfree : (SimpleGraph.pathGraph t).Free H := fun h ↦
          hfree (h.trans (IsContained.of_le hHG))
        obtain ⟨hle, heq⟩ :=
          (IsBipartite.adjSpectralRadius_of_free_pathGraph hHbip hHfree).1 hnt
        exact ⟨hle, heq.mp⟩
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 4 ≤ t) with rfl | rfl | rfl | ht4
    · exact False.elim (hfree ⟨Copy.mk ⟨Fin.elim0, fun {a} ↦ a.elim0⟩ fun a ↦ a.elim0⟩)
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      exact False.elim (hfree ⟨Copy.mk
        ⟨fun _ ↦ v, fun {a b} h ↦ absurd (Subsingleton.elim a b) h.ne⟩
        fun a b _ ↦ Subsingleton.elim a b⟩)
    · classical
      have hbot : G = ⊥ := eq_bot_of_free_pathGraph_two hfree
      subst hbot
      simp [iso_completeBipartiteGraph_zero_of_eq_bot rfl rfl]
    · set k := (t - 2) / 2
      have hk : 1 ≤ k := by omega
      have hnk : 1 ≤ Fintype.card V - k := by omega
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      classical
      obtain ⟨H, hHG, hHbip, hHle⟩ := G.exists_spanning_isBipartite_adjMinEigenvalue_le
      have hHfree : (SimpleGraph.pathGraph t).Free H := fun h ↦
        hfree (h.trans (IsContained.of_le hHG))
      obtain ⟨hH_le, hH_eq⟩ :=
        (IsBipartite.adjSpectralRadius_of_free_pathGraph hHbip hHfree).2 ht3 htn
      have hH_neg : -Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ≤ H.adjMinEigenvalue := by
        rw [hHbip.adjMinEigenvalue_eq_neg_adjSpectralRadius]
        exact neg_le_neg hH_le
      refine ⟨hH_neg.trans hHle, ⟨fun heq ↦ ?_, ?_⟩⟩
      · have hH_rho :
            H.adjSpectralRadius = Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) := by
          have hmin_eq :
              H.adjMinEigenvalue = -Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) :=
            le_antisymm (hHle.trans_eq heq) hH_neg
          rw [hHbip.adjMinEigenvalue_eq_neg_adjSpectralRadius] at hmin_eq
          linarith
        rcases hH_eq.mp hH_rho with hiso | ⟨hn5, ht5, hiso⟩
        · obtain ⟨φ⟩ := hiso
          left
          have hH_conn : H.Connected :=
            φ.symm.connected_iff.mp (connected_completeBipartiteGraph_fin hk hnk)
          have hG_conn : G.Connected := hH_conn.mono hHG
          obtain ⟨H', hH'G, hH'bip, hH'spec⟩ :=
            hG_conn.exists_spanning_isBipartite_adjMinEigenvalue_le
          obtain ⟨hH'le, hH'eq⟩ := hH'spec
          have hH'free : (SimpleGraph.pathGraph t).Free H' := fun h ↦
            hfree (h.trans (IsContained.of_le hH'G))
          obtain ⟨hH'_le, hH'_eq⟩ :=
            (IsBipartite.adjSpectralRadius_of_free_pathGraph hH'bip hH'free).2 ht3 htn
          have hH'_neg :
              -Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) ≤ H'.adjMinEigenvalue := by
            rw [hH'bip.adjMinEigenvalue_eq_neg_adjSpectralRadius]
            exact neg_le_neg hH'_le
          have hH'_min_eq : H'.adjMinEigenvalue = G.adjMinEigenvalue :=
            le_antisymm hH'le (heq ▸ hH'_neg)
          have hH'_eq_G : H' = G := hH'eq.mp hH'_min_eq
          have hH'_rho :
              H'.adjSpectralRadius = Real.sqrt ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) := by
            rw [hH'bip.adjMinEigenvalue_eq_neg_adjSpectralRadius] at hH'_min_eq
            linarith
          rcases hH'_eq.mp hH'_rho with hiso' | ⟨_, _, hiso'⟩
          · obtain ⟨ψ⟩ := hiso'
            exact ⟨hH'_eq_G ▸ ψ⟩
          · exfalso
            obtain ⟨ψ⟩ := hiso'
            have hdisc : H'.Connected := hH'_eq_G ▸ hG_conn
            have hsum_conn :
                (_root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g
                  (⊥ : SimpleGraph (Fin 1))).Connected := ψ.connected_iff.mp hdisc
            exact not_reachable_sum_inl_inr (Sum.inl 0) (0 : Fin 1)
              (hsum_conn (Sum.inl (Sum.inl 0)) (Sum.inr 0))
        · obtain ⟨φ⟩ := hiso
          right
          refine ⟨hn5, ht5, ?_⟩
          have hk1 : k = 1 := by simp [k, ht5]
          have hG2 : G.adjMinEigenvalue = -2 := by
            rw [heq, hn5, hk1]
            rw [show ((1 : ℕ) : ℝ) * (((5 - 1 : ℕ) : ℝ)) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          exact adjMinEigenvalue_of_free_pathGraph_five_k22_sum_k1 hHG (ht5 ▸ hfree) hn5 hG2 φ
      · rintro (hiso | ⟨hn5, ht5, hiso⟩)
        · obtain ⟨φ⟩ := hiso
          rw [φ.adjMinEigenvalue_eq, adjMinEigenvalue_completeBipartiteGraph_fin]
        · obtain ⟨φ⟩ := hiso
          rw [hn5, show k = 1 by simp [k, ht5], φ.adjMinEigenvalue_eq, adjMinEigenvalue_sum,
            adjMinEigenvalue_completeBipartiteGraph_fin_two_two, adjMinEigenvalue_bot]
          rw [min_eq_left (by norm_num),
            show ((1 : ℕ) : ℝ) * (((5 - 1 : ℕ) : ℝ)) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]

end TheoremOneFour

/-! ### 5. Intended-Domain Joint Satisfiability & Extremal Witnesses -/

section Witnesses

/-- Joint non-vacuous witness for `C_6`-freeness and `P_6`-freeness on `6` vertices: `K_{2,4}` is
connected, `C_6`-free, and `P_6`-free, with `adjMinEigenvalue = -√8`. -/
theorem witness_cycleGraph_pathGraph_free_completeBipartite_two_four
    [DecidableRel (_root_.completeBipartiteGraph (Fin 2) (Fin 4)).Adj] :
    (_root_.completeBipartiteGraph (Fin 2) (Fin 4)).Connected ∧
      (SimpleGraph.cycleGraph 6).Free (_root_.completeBipartiteGraph (Fin 2) (Fin 4)) ∧
      (SimpleGraph.pathGraph 6).Free (_root_.completeBipartiteGraph (Fin 2) (Fin 4)) ∧
      (_root_.completeBipartiteGraph (Fin 2) (Fin 4)).adjMinEigenvalue = -Real.sqrt 8 := by
  refine ⟨connected_completeBipartiteGraph_fin (by decide) (by decide),
    free_cycleGraph_completeBipartiteGraph_fin_of_lt (by decide) (by decide),
    free_pathGraph_completeBipartiteGraph_fin (by decide), ?_⟩
  rw [adjMinEigenvalue_completeBipartiteGraph_fin]
  norm_num

/-- Joint non-vacuous witness for odd-cycle and longer-path regimes on `5` vertices: `K_{2,3}` is
connected, `C_5`-free, and `P_7`-free, attaining `adjMinEigenvalue = -√6`. -/
theorem witness_cycleGraph_pathGraph_free_completeBipartite_two_three
    [DecidableRel (_root_.completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    (_root_.completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
      (SimpleGraph.cycleGraph 5).Free (_root_.completeBipartiteGraph (Fin 2) (Fin 3)) ∧
      (SimpleGraph.pathGraph 7).Free (_root_.completeBipartiteGraph (Fin 2) (Fin 3)) ∧
      (_root_.completeBipartiteGraph (Fin 2) (Fin 3)).adjMinEigenvalue = -Real.sqrt 6 := by
  refine ⟨connected_completeBipartiteGraph_fin (by decide) (by decide),
    free_cycleGraph_odd_of_isBipartite (IsBipartite.completeBipartiteGraph (Fin 2) (Fin 3))
      (by decide) (by decide),
    free_of_card_lt (by decide), ?_⟩
  rw [adjMinEigenvalue_completeBipartiteGraph_fin]
  norm_num

/-- Disconnected extremal witness at `(n, t) = (5, 5)`: `K_{2,2} ⊕ K_1` is `P_5`-free with
`adjMinEigenvalue = -2`. -/
theorem witness_pathGraph_five_free_k22_sum_k1
    [DecidableRel
      (_root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g (⊥ : SimpleGraph (Fin 1))).Adj] :
    (SimpleGraph.pathGraph 5).Free
        (_root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g (⊥ : SimpleGraph (Fin 1))) ∧
      (_root_.completeBipartiteGraph (Fin 2) (Fin 2) ⊕g
        (⊥ : SimpleGraph (Fin 1))).adjMinEigenvalue = -2 := by
  classical
  let _ : DecidableRel (_root_.completeBipartiteGraph (Fin 2) (Fin 2)).Adj := Classical.decRel _
  refine ⟨free_pathGraph_five_completeBipartiteGraph_two_two_sum_bot_one, ?_⟩
  rw [adjMinEigenvalue_sum, adjMinEigenvalue_completeBipartiteGraph_fin_two_two,
    adjMinEigenvalue_bot]
  norm_num

/-- Non-bipartite, disconnected witness on `5` vertices: `K_3 ⊕ K_2` is both `C_4`-free and
`P_4`-free, non-bipartite, and has `adjMinEigenvalue = -1 > -2`. -/
theorem witness_nonbipartite_disconnected_strict_ineq :
    let G : SimpleGraph (Fin 3 ⊕ Fin 2) := completeGraph (Fin 3) ⊕g (⊤ : SimpleGraph (Fin 2))
    ¬ G.IsBipartite ∧ (SimpleGraph.cycleGraph 4).Free G ∧ (SimpleGraph.pathGraph 4).Free G ∧
      ∀ [DecidableRel G.Adj], -2 < G.adjMinEigenvalue ∧ G.adjMinEigenvalue = -1 := by
  classical
  intro G
  have hnbip : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    let c3 : (completeGraph (Fin 3)).Coloring (Fin 2) := c.comp Embedding.sumInl.toHom
    have h01 : c3 0 ≠ c3 1 := c3.valid (by decide)
    have h02 : c3 0 ≠ c3 2 := c3.valid (by decide)
    have h12 : c3 1 ≠ c3 2 := c3.valid (by decide)
    omega
  have hconnC4 : (SimpleGraph.cycleGraph 4).Connected := by
    have : Nonempty (Fin 4) := ⟨0⟩
    refine ⟨fun u v ↦ ?_⟩
    have ha : ∀ x : Fin 4, (SimpleGraph.cycleGraph 4).Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.refl 0
      · exact (show (SimpleGraph.cycleGraph 4).Adj 0 1 by decide).reachable
      · exact ((show (SimpleGraph.cycleGraph 4).Adj 0 1 by decide).reachable).trans
          ((show (SimpleGraph.cycleGraph 4).Adj 1 2 by decide).reachable)
      · exact (show (SimpleGraph.cycleGraph 4).Adj 0 3 by decide).reachable
    exact (ha u).symm.trans (ha v)
  have hC4 : (SimpleGraph.cycleGraph 4).Free G :=
    free_sum_of_connected hconnC4 (free_of_card_lt (by decide)) (free_of_card_lt (by decide))
  have hP4 : (SimpleGraph.pathGraph 4).Free G :=
    free_sum_of_connected (connected_pathGraph_add_one 3)
      (free_of_card_lt (by decide)) (free_of_card_lt (by decide))
  refine ⟨hnbip, hC4, hP4, fun [DecidableRel G.Adj] ↦ ?_⟩
  let he : (_root_.completeBipartiteGraph (Fin 1) (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv :=
        { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
          invFun := fun x ↦ if x = 0 then Sum.inl 0 else Sum.inr 0
          left_inv := by rintro (a | a) <;> fin_cases a <;> simp
          right_inv := fun x ↦ by fin_cases x <;> simp }
      map_rel_iff' := by rintro (a | b) (a' | b') <;> simp }
  have hK2 : (⊤ : SimpleGraph (Fin 2)).adjMinEigenvalue = -1 := by
    rw [← SimpleGraph.Iso.adjMinEigenvalue_eq he, adjMinEigenvalue_completeBipartiteGraph_fin]
    norm_num
  have hmin : G.adjMinEigenvalue = -1 := by
    rw [adjMinEigenvalue_sum, adjMinEigenvalue_completeGraph_fin_three, hK2]
    norm_num
  exact ⟨by linarith, hmin⟩

end Witnesses

/-! ### 6. Compiling Formalization-Note Counterexamples -/

section ErrataCounterexamples

/-- Counterexample to the unrestricted `k = 1` equality case in the bipartite `P_{2k+1}` edge
bound: the disconnected `4`-vertex bipartite graph `K_2 ⊕ K_2` satisfies `|X| = 2 ≥ 1`,
`|Y| = 2 ≥ 0`, has no `P_3` with both endpoints in `X`, and attains equality `e(G) = |Y| = 2`,
yet `G` is not isomorphic to `K_{|X|, |Y|} = K_{2,2}` and `|X| ≠ 1 ∧ |Y| ≠ 0`. -/
theorem erratum_lemma_one_one_equality_k_one :
    let G : SimpleGraph (Fin 2 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    let X : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0}
    let Y : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1, Sum.inr 1}
    G.IsBipartiteWith (X : Set (Fin 2 ⊕ Fin 2)) (Y : Set (Fin 2 ⊕ Fin 2)) ∧
      (∀ v : Fin 2 ⊕ Fin 2, v ∈ X ∨ v ∈ Y) ∧
      1 ≤ X.card ∧ 0 ≤ Y.card ∧ ¬ HasPathEndpointsIn G 3 (X : Set (Fin 2 ⊕ Fin 2)) ∧
      ∀ [DecidableRel G.Adj],
        G.edgeFinset.card = (1 - 1) * X.card + 1 * Y.card - 1 * (1 - 1) ∧
          IsEmpty (G ≃g _root_.completeBipartiteGraph (Fin X.card) (Fin Y.card)) ∧
          X.card ≠ 1 ∧ Y.card ≠ 0 := by
  classical
  intro G X Y
  have hdisj : Disjoint (X : Set (Fin 2 ⊕ Fin 2)) (Y : Set (Fin 2 ⊕ Fin 2)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro v hvX hvY
    rcases Finset.mem_insert.mp hvX with rfl | hvX'
    · simp [Y] at hvY
    · rw [Finset.mem_singleton] at hvX'; subst hvX'; simp [Y] at hvY
  have hXY : G.IsBipartiteWith (X : Set (Fin 2 ⊕ Fin 2)) (Y : Set (Fin 2 ⊕ Fin 2)) := by
    refine ⟨hdisj, fun {a b} hab ↦ ?_⟩
    rcases a with a | a <;> rcases b with b | b
    · simp only [G, sum_adj, top_adj] at hab
      fin_cases a <;> fin_cases b <;> simp_all [X, Y]
    · simp [G] at hab
    · simp [G] at hab
    · simp only [G, sum_adj, top_adj] at hab
      fin_cases a <;> fin_cases b <;> simp_all [X, Y]
  have hcov : ∀ v : Fin 2 ⊕ Fin 2, v ∈ X ∨ v ∈ Y := by
    rintro (a | a) <;> fin_cases a <;> simp [X, Y]
  have hX : X.card = 2 := by decide
  have hY : Y.card = 2 := by decide
  have hnoP3 : ¬ HasPathEndpointsIn G 3 (X : Set (Fin 2 ⊕ Fin 2)) := by
    intro hp
    obtain ⟨u, hu, v, hv, p, hpath, hlen⟩ :=
      (hasPathEndpointsIn_iff_exists_walk (by decide : 1 ≤ 3)).mp hp
    rcases p with _ | ⟨huw, q⟩
    · simp at hlen
    · rcases q with _ | ⟨hwv, r⟩
      · simp at hlen
      · rcases r with _ | ⟨_, _⟩
        · have hadj : ∀ x ∈ Y, ∀ y₁ y₂ : Fin 2 ⊕ Fin 2, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂ := by
            intro x hx y₁ y₂ hy₁ hy₂
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · rcases y₁ with a | b <;> rcases y₂ with a' | b' <;> simp [G] at hy₁ hy₂
              fin_cases a <;> fin_cases a' <;> simp_all
            · rw [Finset.mem_singleton] at hx'; subst hx'
              rcases y₁ with a | b <;> rcases y₂ with a' | b' <;> simp [G] at hy₁ hy₂
              fin_cases b <;> fin_cases b' <;> simp_all
          have hwY := hXY.mem_of_mem_adj hu huw
          have huv : u = v := hadj _ hwY u v huw.symm hwv
          subst huv
          have hnodup := hpath.support_nodup
          simp at hnodup
        · simp at hlen
  refine ⟨hXY, hcov, by omega, by omega, hnoP3, fun [DecidableRel G.Adj] ↦ ?_⟩
  have hE : G.edgeFinset.card = 2 := by
    have hE2 : G.edgeFinset = {s(Sum.inl 0, Sum.inl 1), s(Sum.inr 0, Sum.inr 1)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet]
        rcases a with a | a <;> rcases b with b | b <;>
          [fin_cases a <;> fin_cases b; fin_cases a <;> fin_cases b;
           fin_cases a <;> fin_cases b; fin_cases a <;> fin_cases b] <;>
          simp [G]
    rw [hE2, Finset.card_pair]
    decide
  refine ⟨by rw [hE, hY]; norm_num, ⟨fun φ ↦ ?_⟩, by omega, by omega⟩
  have hc := φ.card_edgeFinset_eq
  rw [hE, card_edgeFinset_completeBipartiteGraph_fin, hX, hY] at hc
  norm_num at hc

/-- Counterexample to the neighborhood-layer edge bound without `|N(u)| ≥ k` and
`|N^2(u)| ≥ k - 1`: on `P_3` (`u = 0`, `k = 3`), `G` is `P_9`-free bipartite with no `K_{4,4}`
component, yet `e(N(u), N^2(u)) = 1 > -1` (in `ℤ`) and `1 > 0` (in `ℕ`). -/
theorem erratum_lemma_one_two_inequality_missing_card_hyps :
    let G := SimpleGraph.pathGraph 3
    let u : Fin 3 := 0
    let k : ℕ := 3
    G.IsBipartite ∧ (SimpleGraph.pathGraph (2 * k + 3)).Free G ∧
      (∀ c : G.ConnectedComponent,
        IsEmpty (c.toSimpleGraph ≃g _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1)))) ∧
      ((k : ℤ) - 1) * (G.neighborFinset u).card +
          (k : ℤ) * (G.metricSphereFinset u 2).card - (k : ℤ) * ((k : ℤ) - 1) <
        (crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) : ℤ) ∧
      (k - 1) * (G.neighborFinset u).card +
          k * (G.metricSphereFinset u 2).card - k * (k - 1) <
        crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) := by
  classical
  intro G u k
  have hbip : G.IsBipartite := IsBipartite.pathGraph 3
  have hfree : (SimpleGraph.pathGraph (2 * k + 3)).Free G := free_of_card_lt (by decide)
  have hnoc : ∀ c : G.ConnectedComponent,
      IsEmpty (c.toSimpleGraph ≃g _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1))) :=
    fun c ↦ ⟨fun φ ↦ by
      have hc := Fintype.card_congr φ.toEquiv
      have hle : Fintype.card c.supp ≤ 3 := Fintype.card_subtype_le _
      change Fintype.card c.supp = _ at hc
      simp only [Fintype.card_sum, Fintype.card_fin] at hc
      omega⟩
  have hN1 : G.neighborFinset u = {1} := by
    ext v; fin_cases v <;> simp [G, u, mem_neighborFinset, pathGraph_adj]
  have hN2 : G.metricSphereFinset u 2 = {2} := by
    ext v
    rw [mem_metricSphereFinset_iff]
    fin_cases v
    · simp [u]
    · simp only [Fin.reduceFinMk, Finset.mem_singleton, Fin.reduceEq, iff_false]
      have hed1 : G.edist (0 : Fin 3) 1 = 1 :=
        edist_eq_one_iff_adj.mpr (by simp [G, pathGraph_adj])
      rw [hed1]; decide
    · simp only [Fin.reduceFinMk, Finset.mem_singleton, iff_true]
      refine le_antisymm ?_ ?_
      · have h01 : G.Adj (0 : Fin 3) 1 := by simp [G, pathGraph_adj]
        have h12 : G.Adj (1 : Fin 3) 2 := by simp [G, pathGraph_adj]
        simpa using (Walk.cons h01 (Walk.cons h12 .nil)).edist_le
      · by_contra! hlt
        have hed : G.edist (0 : Fin 3) 2 ≤ 1 := by
          cases h : G.edist (0 : Fin 3) 2 with
          | top => rw [h] at hlt; simp at hlt
          | coe s =>
            rw [h] at hlt
            have hs : s < 2 := by exact_mod_cast hlt
            exact_mod_cast (by omega : s ≤ 1)
        obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hed)
        have hplen : p.length ≤ 1 := by
          rw [← hp] at hed
          exact_mod_cast hed
        cases p with
        | @cons _ w _ h0w q =>
          cases q with
          | nil => simp [G, pathGraph_adj] at h0w
          | cons _ _ => simp [Walk.length_cons] at hplen
  have hcross : crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) = 1 := by
    have hdisj : Disjoint (G.neighborFinset u) (G.metricSphereFinset u 2) := by
      rw [hN1, hN2]; decide
    rw [crossEdgeCount_eq_sum_card_filter G hdisj, hN1, hN2, Finset.sum_singleton,
      Finset.filter_eq_self.mpr (fun y hy ↦ by
        simp only [Finset.mem_singleton] at hy
        subst hy
        simp [G, pathGraph_adj]),
      Finset.card_singleton]
  have hc1 : (G.neighborFinset u).card = 1 := by rw [hN1, Finset.card_singleton]
  have hc2 : (G.metricSphereFinset u 2).card = 1 := by rw [hN2, Finset.card_singleton]
  refine ⟨hbip, hfree, hnoc, ?_, ?_⟩ <;> rw [hc1, hc2, hcross] <;> norm_num [k]

/-- Counterexample to the `k = 1` equality characterization of the neighborhood-layer edge bound: on
the `6`-vertex diameter-`3` tree with edges `0-1, 0-2, 0-3, 1-4, 1-5`, `u = 0` satisfies
`|N(0)| ≥ 1`, `|N^2(0)| ≥ 0`, `P_5`-freeness, and no `K_{2,2}` component, attaining
`e(N(0), N^2(0)) = 2 = |N^2(0)|`, yet `G[N(0) ∪ N^2(0)]` is not isomorphic to `K_{3,2}`,
`almostCompleteBipartiteGraph 1 2`, or `K_{1,2} ⊕ K_1`. -/
theorem erratum_lemma_one_two_equality_k_one :
    let G : SimpleGraph (Fin 6) :=
      { Adj := fun a b ↦
          (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
          (a = 1 ∧ (b = 4 ∨ b = 5)) ∨ (b = 1 ∧ (a = 4 ∨ a = 5))
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun a h ↦ by fin_cases a <;> simp_all⟩ }
    let u : Fin 6 := 0
    let k : ℕ := 1
    G.IsBipartite ∧ (SimpleGraph.pathGraph (2 * k + 3)).Free G ∧
      (∀ c : G.ConnectedComponent,
        IsEmpty (c.toSimpleGraph ≃g _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1)))) ∧
      k ≤ (G.neighborFinset u).card ∧ k - 1 ≤ (G.metricSphereFinset u 2).card ∧
      crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) =
        (k - 1) * (G.neighborFinset u).card + k * (G.metricSphereFinset u 2).card -
          k * (k - 1) ∧
      let H :=
        G.induce ((G.neighborFinset u : Set (Fin 6)) ∪ (G.metricSphereFinset u 2 : Set (Fin 6)))
      IsEmpty (H ≃g _root_.completeBipartiteGraph (Fin (G.neighborFinset u).card)
          (Fin (G.metricSphereFinset u 2).card)) ∧
        IsEmpty (H ≃g almostCompleteBipartiteGraph k (G.metricSphereFinset u 2).card) ∧
        IsEmpty (H ≃g _root_.completeBipartiteGraph (Fin k) (Fin (G.metricSphereFinset u 2).card) ⊕g
            (⊥ : SimpleGraph (Fin 1))) := by
  classical
  intro G u k
  have hbip : G.IsBipartite := by
    refine ⟨Coloring.mk (fun v ↦ if v = 0 ∨ v = 4 ∨ v = 5 then (0 : Fin 2) else 1) ?_⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [G]
  have hfree : (SimpleGraph.pathGraph (2 * k + 3)).Free G := by
    rintro ⟨f⟩
    have hdeg2 : ∀ v a b : Fin 6, G.Adj v a → G.Adj v b → a ≠ b → v = 0 ∨ v = 1 := by
      intro v a b hva hvb hab
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
      · fin_cases a <;> fin_cases b <;> simp_all [G]
      · fin_cases a <;> fin_cases b <;> simp_all [G]
      · fin_cases a <;> fin_cases b <;> simp_all [G]
      · fin_cases a <;> fin_cases b <;> simp_all [G]
    have hmid : ∀ i : Fin 5, (0 : ℕ) < i.val → i.val < 4 → f i = 0 ∨ f i = 1 := by
      intro i hi0 hi4
      have h1 := f.toHom.map_adj
        (by rw [pathGraph_adj]; right; change (i.val - 1) + 1 = i.val; omega :
          (SimpleGraph.pathGraph 5).Adj i ⟨i.val - 1, by omega⟩)
      have h2 := f.toHom.map_adj (by rw [pathGraph_adj]; left; rfl :
        (SimpleGraph.pathGraph 5).Adj i ⟨i.val + 1, by omega⟩)
      have hne : f ⟨i.val - 1, by omega⟩ ≠ f ⟨i.val + 1, by omega⟩ := fun h ↦ by
        have := Fin.mk.inj (f.injective h); omega
      exact hdeg2 _ _ _ h1 h2 hne
    have hf1 := hmid 1 (by decide) (by decide)
    have hf2 := hmid 2 (by decide) (by decide)
    have hf3 := hmid 3 (by decide) (by decide)
    have h12 : f 1 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
    have h13 : f 1 ≠ f 3 := fun h ↦ absurd (f.injective h) (by decide)
    have h23 : f 2 ≠ f 3 := fun h ↦ absurd (f.injective h) (by decide)
    omega
  have hnoc : ∀ c : G.ConnectedComponent,
      IsEmpty (c.toSimpleGraph ≃g _root_.completeBipartiteGraph (Fin (k + 1)) (Fin (k + 1))) := by
    intro c
    refine ⟨fun φ ↦ ?_⟩
    have hreach0 : ∀ v : Fin 6, G.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.refl 0
      · exact (show G.Adj 0 1 by simp [G]).reachable
      · exact (show G.Adj 0 2 by simp [G]).reachable
      · exact (show G.Adj 0 3 by simp [G]).reachable
      · exact (show G.Adj 0 1 by simp [G]).reachable.trans (show G.Adj 1 4 by simp [G]).reachable
      · exact (show G.Adj 0 1 by simp [G]).reachable.trans (show G.Adj 1 5 by simp [G]).reachable
    have hconn : G.Connected := ⟨fun a b ↦ (hreach0 a).symm.trans (hreach0 b)⟩
    have hall : ∀ v : Fin 6, v ∈ c.supp := by
      obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
      exact fun v ↦ (c.mem_supp_iff v).mpr
        ((ConnectedComponent.sound (hconn v₀ v)).symm.trans ((c.mem_supp_iff v₀).mp hv₀))
    have hcard_c : Fintype.card c.supp = 6 := by
      have hc := Fintype.card_congr (Equiv.subtypeUnivEquiv hall)
      simpa using hc
    have hφ := Fintype.card_congr φ.toEquiv
    change Fintype.card c.supp = _ at hφ
    rw [hcard_c, Fintype.card_sum, Fintype.card_fin] at hφ
    omega
  have hN1 : G.neighborFinset u = {1, 2, 3} := by
    ext v; fin_cases v <;> simp [G, u, mem_neighborFinset]
  have hN2 : G.metricSphereFinset u 2 = {4, 5} := by
    have hnot1 : ∀ v : Fin 6, v = 4 ∨ v = 5 → ¬ G.edist 0 v ≤ 1 := by
      intro v hv hle
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hle)
      have hplen : p.length ≤ 1 := by
        rw [← hp] at hle
        exact_mod_cast hle
      cases p with
      | nil => rcases hv with h | h <;> cases h
      | @cons _ w _ h0w q =>
        cases q with
        | nil => rcases hv with rfl | rfl <;> simp [G] at h0w
        | cons _ _ => simp [Walk.length_cons] at hplen
    ext v
    rw [mem_metricSphereFinset_iff]
    fin_cases v
    · simp [u]
    · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        iff_false]
      rw [show G.edist u 1 = 1 from edist_eq_one_iff_adj.mpr (by simp [G, u])]; decide
    · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        iff_false]
      rw [show G.edist u 2 = 1 from edist_eq_one_iff_adj.mpr (by simp [G, u])]; decide
    · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        iff_false]
      rw [show G.edist u 3 = 1 from edist_eq_one_iff_adj.mpr (by simp [G, u])]; decide
    · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_false, iff_true]
      refine le_antisymm ?_ ?_
      · have h01 : G.Adj (0 : Fin 6) 1 := by simp [G]
        have h14 : G.Adj (1 : Fin 6) 4 := by simp [G]
        simpa [u] using (Walk.cons h01 (Walk.cons h14 .nil)).edist_le
      · by_contra! hlt
        exact hnot1 4 (Or.inl rfl) (by
          cases h : G.edist (0 : Fin 6) 4 with
          | top => rw [h] at hlt; simp at hlt
          | coe s =>
            rw [h] at hlt
            have : s < 2 := by exact_mod_cast hlt
            exact_mod_cast (by omega : s ≤ 1))
    · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        false_or, iff_true]
      refine le_antisymm ?_ ?_
      · have h01 : G.Adj (0 : Fin 6) 1 := by simp [G]
        have h15 : G.Adj (1 : Fin 6) 5 := by simp [G]
        simpa [u] using (Walk.cons h01 (Walk.cons h15 .nil)).edist_le
      · by_contra! hlt
        exact hnot1 5 (Or.inr rfl) (by
          cases h : G.edist (0 : Fin 6) 5 with
          | top => rw [h] at hlt; simp at hlt
          | coe s =>
            rw [h] at hlt
            have : s < 2 := by exact_mod_cast hlt
            exact_mod_cast (by omega : s ≤ 1))
  have hc1 : (G.neighborFinset u).card = 3 := by rw [hN1]; decide
  have hc2 : (G.metricSphereFinset u 2).card = 2 := by rw [hN2]; decide
  have hdisjN : Disjoint (G.neighborFinset u) (G.metricSphereFinset u 2) := by
    rw [hN1, hN2]; decide
  have hcross : crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) = 2 := by
    rw [crossEdgeCount_eq_sum_card_filter G hdisjN, hN1, hN2]
    have hf1 : ({4, 5} : Finset (Fin 6)).filter (G.Adj 1) = {4, 5} := by
      ext y; fin_cases y <;> simp [G]
    have hf2 : ({4, 5} : Finset (Fin 6)).filter (G.Adj 2) = ∅ := by
      ext y; fin_cases y <;> simp [G]
    have hf3 : ({4, 5} : Finset (Fin 6)).filter (G.Adj 3) = ∅ := by
      ext y; fin_cases y <;> simp [G]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hf1, hf2, hf3]
    decide
  refine ⟨hbip, hfree, hnoc, by omega, by omega, by rw [hcross, hc1, hc2]; norm_num [k], ?_⟩
  intro H
  have hV_card :
      Fintype.card ↥((G.neighborFinset u : Set (Fin 6)) ∪
        (G.metricSphereFinset u 2 : Set (Fin 6))) = 5 := by
    let eV : ↥((G.neighborFinset u : Set (Fin 6)) ∪ (G.metricSphereFinset u 2 : Set (Fin 6))) ≃
        ↥(G.neighborFinset u ∪ G.metricSphereFinset u 2) :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_union.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_union.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eV, Fintype.card_coe, Finset.card_union_of_disjoint hdisjN, hc1, hc2]
  have hE_card : H.edgeFinset.card = 2 := by
    let e : H ≃g G.induce ((G.neighborFinset u ∪ G.metricSphereFinset u 2 : Finset (Fin 6)) :
        Set (Fin 6)) :=
      { toEquiv := Set.equivOfEq (Finset.coe_union _ _).symm, map_rel_iff' := Iff.rfl }
    rw [e.card_edgeFinset_eq, card_edgeFinset_induce_union_eq_crossEdgeCount G hdisjN
      (by
        rw [← metricSphereFinset_one]
        exact isIndepSet_metricSphereFinset_of_isBipartite hbip u 1)
      (isIndepSet_metricSphereFinset_of_isBipartite hbip u 2), hcross]
  refine ⟨⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · have hφ := φ.card_edgeFinset_eq
    rw [hE_card, card_edgeFinset_completeBipartiteGraph_fin, hc1, hc2] at hφ
    norm_num at hφ
  · have hφ := Fintype.card_congr φ.toEquiv
    simp only [hV_card, Fintype.card_sum, Fintype.card_fin, hc2] at hφ
    norm_num [k] at hφ
  · have hφ := Fintype.card_congr φ.toEquiv
    simp only [hV_card, Fintype.card_sum, Fintype.card_fin, hc2] at hφ
    norm_num [k] at hφ

/-- Counterexample showing a `C_6`-free bipartite graph can contain a `P_5` with both endpoints in
`N(u)` when passing through `u`: the `5`-vertex `C_6`-free bipartite graph `K_{2,3} - e` contains a
`P_5` passing through `u = 0` with both endpoints in `N(0)` (whereas `G[N(0) ∪ N^2(0)]` does
not). -/
theorem erratum_theorem_two_one_proof_path_through_center :
    let G : SimpleGraph (Fin 5) :=
      { Adj := fun a b ↦
          (a = 0 ∧ (b = 2 ∨ b = 3 ∨ b = 4)) ∨ (b = 0 ∧ (a = 2 ∨ a = 3 ∨ a = 4)) ∨
          (a = 1 ∧ (b = 3 ∨ b = 4)) ∨ (b = 1 ∧ (a = 3 ∨ a = 4))
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun a h ↦ by fin_cases a <;> simp_all⟩ }
    G.IsBipartite ∧ (SimpleGraph.cycleGraph 6).Free G ∧
      HasPathEndpointsIn G 5 (G.neighborFinset (0 : Fin 5) : Set (Fin 5)) := by
  classical
  intro G
  have hbip : G.IsBipartite := by
    refine ⟨Coloring.mk (fun v ↦ if v = 0 ∨ v = 1 then (0 : Fin 2) else 1) ?_⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [G]
  have hfree : (SimpleGraph.cycleGraph 6).Free G := free_of_card_lt (by decide)
  let f : Copy (SimpleGraph.pathGraph 5) G :=
    { toHom :=
        { toFun := ![2, 0, 3, 1, 4]
          map_rel' := fun {a b} hab ↦ by
            fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] at hab <;> simp [G] }
      injective' := fun a b heq ↦ by fin_cases a <;> fin_cases b <;> simp_all }
  refine ⟨hbip, hfree, by decide, f, ?_, ?_⟩
  · simp only [Fin.isValue, coe_neighborFinset, Fin.zero_eta, mem_neighborSet]
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  · simp only [Fin.isValue, coe_neighborFinset, Nat.add_one_sub_one, Fin.reduceFinMk,
      mem_neighborSet]
    exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩

/-- Counterexample showing the `P_t`-free extremal bound fails at `t = 3` (`k = ⌊(3 - 2) / 2⌋ = 0`):
on `3` vertices, `K_2 ⊕ K_1` is bipartite and `P_3`-free, yet `ρ(G) = 1 > 0 = √(k · (n - k))` and
`λ_3(G) = -1 < 0`. -/
theorem erratum_theorems_two_two_and_one_four_t_three :
    let G : SimpleGraph (Fin 2 ⊕ Fin 1) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))
    G.IsBipartite ∧ (SimpleGraph.pathGraph 3).Free G ∧ 3 ≤ Fintype.card (Fin 2 ⊕ Fin 1) ∧
      ∀ [DecidableRel G.Adj],
        Real.sqrt ((((3 - 2) / 2 : ℕ) : ℝ) *
            ((Fintype.card (Fin 2 ⊕ Fin 1) - (3 - 2) / 2 : ℕ) : ℝ)) < G.adjSpectralRadius ∧
          G.adjMinEigenvalue <
            -Real.sqrt ((((3 - 2) / 2 : ℕ) : ℝ) *
              ((Fintype.card (Fin 2 ⊕ Fin 1) - (3 - 2) / 2 : ℕ) : ℝ)) := by
  classical
  intro G
  have hbip : G.IsBipartite := by
    refine ⟨Coloring.mk (Sum.elim (fun i ↦ i) (fun _ ↦ 0)) ?_⟩
    rintro (a | b) (a' | b') hab
    · simp only [G, sum_adj, top_adj] at hab
      simpa using hab
    · simp [G] at hab
    · simp [G] at hab
    · simp [G] at hab
  have hfree : (SimpleGraph.pathGraph 3).Free G :=
    free_sum_of_connected (connected_pathGraph_add_one 2)
      (free_of_card_lt (by decide)) (free_of_card_lt (by decide))
  refine ⟨hbip, hfree, by decide, fun [DecidableRel G.Adj] ↦ ?_⟩
  have hrho : G.adjSpectralRadius = 1 := by
    rw [adjSpectralRadius_sum, adjSpectralRadius_top_fin_two, adjSpectralRadius_bot]
    norm_num
  have hmin : G.adjMinEigenvalue = -1 := by
    rw [hbip.adjMinEigenvalue_eq_neg_adjSpectralRadius, hrho]
  rw [hrho, hmin]
  norm_num

/-- Counterexample to the equality direction of the spanning bipartite least-eigenvalue bound
without connectedness: `K_3 ⊕ K_{2,2}` is non-bipartite with `λ_7(G) = -2`, admits a spanning
bipartite subgraph `H ≤ G` with `λ_7(H) = λ_7(G)` and `IsEmpty (G ≃g H)`, and in fact admits no
spanning bipartite subgraph `H ≤ G` satisfying Lemma 2.3's inequality-plus-equality equivalence. -/
theorem erratum_lemma_two_three_disconnected :
    let G : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)) :=
      completeGraph (Fin 3) ⊕g _root_.completeBipartiteGraph (Fin 2) (Fin 2)
    (∃ H : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)),
      H ≤ G ∧ H.IsBipartite ∧
        ∀ [DecidableRel G.Adj] [DecidableRel H.Adj],
          H.adjMinEigenvalue = G.adjMinEigenvalue ∧ IsEmpty (G ≃g H)) ∧
      (∀ [DecidableRel G.Adj],
        ¬ ∃ H : SimpleGraph (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)),
          H ≤ G ∧ H.IsBipartite ∧
            ∀ [DecidableRel H.Adj],
              H.adjMinEigenvalue ≤ G.adjMinEigenvalue ∧
                (H.adjMinEigenvalue = G.adjMinEigenvalue ↔ Nonempty (G ≃g H))) := by
  classical
  intro G
  obtain ⟨_, hspec⟩ := exists_disconnected_caoHong_equality_not_bipartite
  let _ : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨_, hall, H, hHG, hHbip, hH⟩ := hspec
  refine ⟨⟨H, hHG, hHbip, fun [DecidableRel G.Adj] [DecidableRel H.Adj] ↦ ?_⟩, ?_⟩
  · obtain ⟨heq, _, hiso⟩ := hH
    exact ⟨heq.trans (adjMinEigenvalue_congr _ _), hiso⟩
  · intro _ ⟨H', hH'G, hH'bip, hH'⟩
    let _ : DecidableRel H'.Adj := Classical.decRel _
    obtain ⟨hge, _, hiso⟩ := hall H' hH'G hH'bip
    obtain ⟨hle, heq_iff⟩ := hH'
    have hle' : H'.adjMinEigenvalue ≤ G.adjMinEigenvalue :=
      hle.trans_eq (adjMinEigenvalue_congr _ _)
    have hge' : G.adjMinEigenvalue ≤ H'.adjMinEigenvalue :=
      (adjMinEigenvalue_congr _ _).trans_le hge
    obtain ⟨φ⟩ := heq_iff.mp (le_antisymm hle' hge')
    exact hiso.false φ

end ErrataCounterexamples

end Papers.arxiv_1309_6700
