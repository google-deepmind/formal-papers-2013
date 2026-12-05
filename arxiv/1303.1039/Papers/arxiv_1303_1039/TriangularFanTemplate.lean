module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1303_1039.TriangularFanGeom

/-!
# Triangular Fan Coloring Template and Base Cases ($TF_3$, $TF_5$)

Provides the symmetric edge-coloring template `fanSym2Color` and local interval verification
criterion `isIntervalEdgeColoring_of_fanTables` for `triangularFan n` (`3 ≤ n`), together with
the base-case interval colorings `fan_three_colorable` and `fan_five_colorable` from Figure 2
(`pic2.eps`) of Petros A. Petrosyan's *On interval edge-colorings of outerplanar graphs*
(`arXiv:1303.1039`, 2013-03-05).

## Main declarations

- `fanSym2Color`: symmetric edge coloring of `triangularFan n` from four index tables.
- `isIntervalEdgeColoring_of_fanTables`: local interval verification criterion for `fanSym2Color`.
- `fan_three_colorable`, `fan_five_colorable`: base colorings of `TF_3` and `TF_5` from Fig. 2.

## Source correspondence

- `article.tex` (Section 3, Figure 2 `pic2.eps`):
  `fan_three_colorable`, `fan_five_colorable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Symmetric Fan Coloring Template and Verification Helpers -/

section FanColoringTemplate

/-- Sym2-level edge coloring of `triangularFan n` specified by `spoke`, `spine`, `capL`, and
`capR` color tables. -/
def fanSym2Color {n : ℕ} (spoke spine capL capR : ℕ → ℕ) : Sym2 (FanVert n) → ℕ :=
  Sym2.lift ⟨fun a b ↦
    match a, b with
    | .u, .v i | .v i, .u => spoke i.1
    | .v i, .v j => spine (min i.1 j.1)
    | .v i, .w j | .w j, .v i => if i.1 = j.1 then capL j.1 else capR j.1
    | _, _ => 0,
    fun a b ↦ by cases a <;> cases b <;> simp [Nat.min_comm]⟩

@[simp]
private lemma fanSym2Color_u_v {n : ℕ} (spoke spine capL capR : ℕ → ℕ) (i : Fin (n - 1)) :
    fanSym2Color spoke spine capL capR s(.u, .v i) = spoke i.1 :=
  rfl

@[simp]
private lemma fanSym2Color_v_v {n : ℕ} (spoke spine capL capR : ℕ → ℕ) {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    fanSym2Color spoke spine capL capR s(.v i, .v j) = spine i.1 := by
  change spine (min i.1 j.1) = spine i.1
  rw [min_eq_left (by omega)]

@[simp]
private lemma fanSym2Color_v_w_left {n : ℕ} (spoke spine capL capR : ℕ → ℕ)
    {i : Fin (n - 1)} {j : Fin (n - 2)} (hij : i.1 = j.1) :
    fanSym2Color spoke spine capL capR s(.v i, .w j) = capL j.1 := by
  change (if i.1 = j.1 then capL j.1 else capR j.1) = capL j.1
  simp [hij]

@[simp]
private lemma fanSym2Color_v_w_right {n : ℕ} (spoke spine capL capR : ℕ → ℕ)
    {i : Fin (n - 1)} {j : Fin (n - 2)} (hij : i.1 = j.1 + 1) :
    fanSym2Color spoke spine capL capR s(.v i, .w j) = capR j.1 := by
  change (if i.1 = j.1 then capL j.1 else capR j.1) = capR j.1
  simp [show i.1 ≠ j.1 by omega]

private lemma fin3_inj_of_eq_Icc {x₀ x₁ x₂ a : ℕ}
    (h : ({x₀, x₁, x₂} : Finset ℕ) = {a, a + 1, a + 2}) :
    Function.Injective ![x₀, x₁, x₂] := by
  let c : Fin 3 → ℕ := ![x₀, x₁, x₂]
  have himg : Finset.univ.image c = {a, a + 1, a + 2} := by
    rw [← h]; ext z
    simp only [c, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      Fin.exists_fin_zero, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcard : (Finset.univ.image c).card = (Finset.univ : Finset (Fin 3)).card := by
    rw [himg, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by omega),
      Finset.card_fin]
  intro p q hpq
  exact Finset.card_image_iff.mp hcard (Finset.mem_univ p) (Finset.mem_univ q) hpq

private lemma fin5_inj_of_eq_Icc {x₀ x₁ x₂ x₃ x₄ a : ℕ}
    (h : ({x₀, x₁, x₂, x₃, x₄} : Finset ℕ) = {a, a + 1, a + 2, a + 3, a + 4}) :
    Function.Injective ![x₀, x₁, x₂, x₃, x₄] := by
  let c : Fin 5 → ℕ := ![x₀, x₁, x₂, x₃, x₄]
  have himg : Finset.univ.image c = {a, a + 1, a + 2, a + 3, a + 4} := by
    rw [← h]; ext z
    simp only [c, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      Fin.exists_fin_zero, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcard : (Finset.univ.image c).card = (Finset.univ : Finset (Fin 5)).card := by
    rw [himg, Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by omega), Finset.card_fin]
  intro p q hpq
  exact Finset.card_image_iff.mp hcard (Finset.mem_univ p) (Finset.mem_univ q) hpq

/-- Local vertex-interval and global-surjectivity criterion showing that `fanSym2Color` defines
an interval `t`-edge-coloring of `triangularFan n`. -/
lemma isIntervalEdgeColoring_of_fanTables {n t : ℕ} (hn : 3 ≤ n)
    (spoke spine capL capR : ℕ → ℕ)
    (hu : Set.InjOn (fun i : Fin (n - 1) ↦ spoke i.1) Set.univ ∧
      ∃ a b : ℕ, 1 ≤ a ∧ b ≤ t ∧
        (fun i : Fin (n - 1) ↦ spoke i.1) '' Set.univ = Set.Icc a b)
    (hw : ∀ j : Fin (n - 2), ∃ a : ℕ, 1 ≤ a ∧ a + 1 ≤ t ∧
      ((capL j.1 = a ∧ capR j.1 = a + 1) ∨ (capL j.1 = a + 1 ∧ capR j.1 = a)))
    (hv0 : ∃ a : ℕ, 1 ≤ a ∧ a + 2 ≤ t ∧
      {spoke 0, spine 0, capL 0} = ({a, a + 1, a + 2} : Finset ℕ))
    (hvL : ∃ a : ℕ, 1 ≤ a ∧ a + 2 ≤ t ∧
      {spoke (n - 2), spine (n - 3), capR (n - 3)} = ({a, a + 1, a + 2} : Finset ℕ))
    (hvm : ∀ i : Fin (n - 1), 0 < i.1 → i.1 + 1 < n - 1 →
      ∃ a : ℕ, 1 ≤ a ∧ a + 4 ≤ t ∧
        {spoke i.1, spine (i.1 - 1), spine i.1, capR (i.1 - 1), capL i.1} =
          ({a, a + 1, a + 2, a + 3, a + 4} : Finset ℕ))
    (hsurj_full : ∀ k ∈ Set.Icc 1 t,
      (∃ i : Fin (n - 1), spoke i.1 = k) ∨
      (∃ j : Fin (n - 2), spine j.1 = k ∨ capL j.1 = k ∨ capR j.1 = k)) :
    (triangularFan n).IsIntervalEdgeColoring t
      (EdgeLabeling.ofSym2 (triangularFan n) (fanSym2Color spoke spine capL capR)) := by
  let f : Sym2 (FanVert n) → ℕ := fanSym2Color spoke spine capL capR
  have hinc_u : ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ t ∧
      {k : ℕ | ∃ x : FanVert n, (triangularFan n).Adj .u x ∧ f s(.u, x) = k} = Set.Icc a b := by
    obtain ⟨a, b, ha1, hbt, himg⟩ := hu.2
    have hne : (Set.Icc a b).Nonempty := by
      rw [← himg]; exact ⟨spoke 0, ⟨0, by omega⟩, trivial, rfl⟩
    have hab : a ≤ b := by obtain ⟨z, hz⟩ := hne; exact hz.1.trans hz.2
    refine ⟨a, b, ha1, hab, hbt, ?_⟩
    rw [← himg]
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ let ⟨i, hi⟩ := triangularFan_adj_u_iff.mp hx
        ⟨i, by rw [hi] at hfx; exact hfx⟩,
      fun ⟨i, hi⟩ ↦ ⟨.v i, triangularFan_adj_u_iff.mpr ⟨i, rfl⟩, hi⟩⟩
  have hinc_w : ∀ j : Fin (n - 2), ∃ a : ℕ, 1 ≤ a ∧ a + 1 ≤ t ∧
      {k : ℕ | ∃ x : FanVert n, (triangularFan n).Adj (.w j) x ∧ f s(.w j, x) = k} =
        Set.Icc a (a + 1) := by
    intro j
    obtain ⟨a, ha1, hat, hpair⟩ := hw j
    refine ⟨a, ha1, hat, ?_⟩
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rcases triangularFan_adj_w_iff.mp hx with ⟨i, rfl, h | h⟩
      · dsimp [f]; rw [Sym2.eq_swap, fanSym2Color_v_w_left _ _ _ _ h]
        rcases hpair with ⟨hl, _⟩ | ⟨hl, _⟩ <;> [rw [hl]; rw [hl]] <;> omega
      · dsimp [f]; rw [Sym2.eq_swap, fanSym2Color_v_w_right _ _ _ _ h]
        rcases hpair with ⟨_, hr⟩ | ⟨_, hr⟩ <;> [rw [hr]; rw [hr]] <;> omega
    · intro hk
      rcases (show k = a ∨ k = a + 1 by omega) with rfl | rfl <;>
        rcases hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact ⟨.v ⟨j.1, by omega⟩, triangularFan_adj_w_iff.mpr ⟨_, rfl, Or.inl rfl⟩,
          by dsimp [f]; rw [Sym2.eq_swap, fanSym2Color_v_w_left _ _ _ _ rfl, hl]⟩
      · exact ⟨.v ⟨j.1 + 1, by omega⟩, triangularFan_adj_w_iff.mpr ⟨_, rfl, Or.inr rfl⟩,
          by dsimp [f]; rw [Sym2.eq_swap, fanSym2Color_v_w_right _ _ _ _ rfl, hr]⟩
      · exact ⟨.v ⟨j.1 + 1, by omega⟩, triangularFan_adj_w_iff.mpr ⟨_, rfl, Or.inr rfl⟩,
          by dsimp [f]; rw [Sym2.eq_swap, fanSym2Color_v_w_right _ _ _ _ rfl, hr]⟩
      · exact ⟨.v ⟨j.1, by omega⟩, triangularFan_adj_w_iff.mpr ⟨_, rfl, Or.inl rfl⟩,
          by dsimp [f]; rw [Sym2.eq_swap, fanSym2Color_v_w_left _ _ _ _ rfl, hl]⟩
  have hinc_v0 : ∃ a : ℕ, 1 ≤ a ∧ a + 2 ≤ t ∧
      {k : ℕ | ∃ x : FanVert n, (triangularFan n).Adj (.v ⟨0, by omega⟩) x ∧
        f s(.v ⟨0, by omega⟩, x) = k} = Set.Icc a (a + 2) := by
    obtain ⟨a, ha1, hat, hfin⟩ := hv0
    refine ⟨a, ha1, hat, ?_⟩
    have hset : ({spoke 0, spine 0, capL 0} : Set ℕ) = Set.Icc a (a + 2) := by
      have h' := congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) hfin
      ext z
      have hz' := Set.ext_iff.mp h' z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
      omega
    rw [← hset]; ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rcases triangularFan_adj_v_iff.mp hx with rfl | ⟨j, rfl, h | h⟩ | ⟨j, rfl, h | h⟩
      · left; rw [Sym2.eq_swap]; rfl
      · right; left; exact fanSym2Color_v_v _ _ _ _ h
      · dsimp at h; omega
      · right; right; dsimp [f]; rw [fanSym2Color_v_w_left _ _ _ _ h]
        congr 1; dsimp at h; omega
      · dsimp at h; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨.u, triangularFan_adj_v_iff.mpr (Or.inl rfl), by rw [Sym2.eq_swap]; rfl⟩
      · exact ⟨.v ⟨1, by omega⟩,
          triangularFan_adj_v_iff.mpr (Or.inr (Or.inl ⟨_, rfl, Or.inl rfl⟩)),
          fanSym2Color_v_v _ _ _ _ rfl⟩
      · exact ⟨.w ⟨0, by omega⟩,
          triangularFan_adj_v_iff.mpr (Or.inr (Or.inr ⟨_, rfl, Or.inl rfl⟩)),
          fanSym2Color_v_w_left _ _ _ _ rfl⟩
  have hinc_vL : ∃ a : ℕ, 1 ≤ a ∧ a + 2 ≤ t ∧
      {k : ℕ | ∃ x : FanVert n, (triangularFan n).Adj (.v ⟨n - 2, by omega⟩) x ∧
        f s(.v ⟨n - 2, by omega⟩, x) = k} = Set.Icc a (a + 2) := by
    obtain ⟨a, ha1, hat, hfin⟩ := hvL
    refine ⟨a, ha1, hat, ?_⟩
    have hset : ({spoke (n - 2), spine (n - 3), capR (n - 3)} : Set ℕ) = Set.Icc a (a + 2) := by
      have h' := congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) hfin
      ext z
      have hz' := Set.ext_iff.mp h' z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
      omega
    rw [← hset]; ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rcases triangularFan_adj_v_iff.mp hx with rfl | ⟨j, rfl, h | h⟩ | ⟨j, rfl, h | h⟩
      · left; rw [Sym2.eq_swap]; rfl
      · have hj := j.isLt; dsimp at h; omega
      · right; left; dsimp [f]; rw [Sym2.eq_swap, fanSym2Color_v_v _ _ _ _ h]
        congr 1; dsimp at h; omega
      · have hj := j.isLt; dsimp at h; omega
      · right; right; dsimp [f]; rw [fanSym2Color_v_w_right _ _ _ _ h]
        congr 1; dsimp at h; omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨.u, triangularFan_adj_v_iff.mpr (Or.inl rfl), by rw [Sym2.eq_swap]; rfl⟩
      · exact ⟨.v ⟨n - 3, by omega⟩,
          triangularFan_adj_v_iff.mpr (Or.inr (Or.inl ⟨_, rfl, Or.inr (by dsimp; omega)⟩)),
          by dsimp [f]; rw [Sym2.eq_swap]; exact fanSym2Color_v_v _ _ _ _ (by dsimp; omega)⟩
      · exact ⟨.w ⟨n - 3, by omega⟩,
          triangularFan_adj_v_iff.mpr (Or.inr (Or.inr ⟨_, rfl, Or.inr (by dsimp; omega)⟩)),
          fanSym2Color_v_w_right _ _ _ _ (by dsimp; omega)⟩
  have hinc_vm : ∀ i : Fin (n - 1), 0 < i.1 → i.1 + 1 < n - 1 →
      ∃ a : ℕ, 1 ≤ a ∧ a + 4 ≤ t ∧
        {k : ℕ | ∃ x : FanVert n, (triangularFan n).Adj (.v i) x ∧ f s(.v i, x) = k} =
          Set.Icc a (a + 4) := by
    intro i hi0 hiL
    obtain ⟨a, ha1, hat, hfin⟩ := hvm i hi0 hiL
    refine ⟨a, ha1, hat, ?_⟩
    have hset : ({spoke i.1, spine (i.1 - 1), spine i.1, capR (i.1 - 1), capL i.1} : Set ℕ) =
        Set.Icc a (a + 4) := by
      have h' := congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) hfin
      ext z
      have hz' := Set.ext_iff.mp h' z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
      omega
    rw [← hset]; ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rcases triangularFan_adj_v_iff.mp hx with rfl | ⟨j, rfl, h | h⟩ | ⟨j, rfl, h | h⟩
      · left; rw [Sym2.eq_swap]; rfl
      · right; right; left; exact fanSym2Color_v_v _ _ _ _ h
      · right; left; dsimp [f]; rw [Sym2.eq_swap, fanSym2Color_v_v _ _ _ _ h]
        congr 1; omega
      · right; right; right; right; dsimp [f]; rw [fanSym2Color_v_w_left _ _ _ _ h, h]
      · right; right; right; left; dsimp [f]; rw [fanSym2Color_v_w_right _ _ _ _ h]
        congr 1; omega
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨.u, triangularFan_adj_v_iff.mpr (Or.inl rfl), by rw [Sym2.eq_swap]; rfl⟩
      · exact ⟨.v ⟨i.1 - 1, by omega⟩,
          triangularFan_adj_v_iff.mpr (Or.inr (Or.inl ⟨_, rfl, Or.inr (by dsimp; omega)⟩)),
          by dsimp [f]; rw [Sym2.eq_swap]; exact fanSym2Color_v_v _ _ _ _ (by dsimp; omega)⟩
      · exact ⟨.v ⟨i.1 + 1, hiL⟩,
          triangularFan_adj_v_iff.mpr (Or.inr (Or.inl ⟨_, rfl, Or.inl rfl⟩)),
          fanSym2Color_v_v _ _ _ _ rfl⟩
      · exact ⟨.w ⟨i.1 - 1, by omega⟩,
          triangularFan_adj_v_iff.mpr (Or.inr (Or.inr ⟨_, rfl, Or.inr (by dsimp; omega)⟩)),
          fanSym2Color_v_w_right _ _ _ _ (by dsimp; omega)⟩
      · exact ⟨.w ⟨i.1, by omega⟩,
          triangularFan_adj_v_iff.mpr (Or.inr (Or.inr ⟨_, rfl, Or.inl rfl⟩)),
          fanSym2Color_v_w_left _ _ _ _ rfl⟩
  have hinc_all : ∀ x : FanVert n,
      ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ t ∧
        {k : ℕ | ∃ y : FanVert n, (triangularFan n).Adj x y ∧ f s(x, y) = k} = Set.Icc a b := by
    intro x
    cases x with
    | u => exact hinc_u
    | w j =>
      obtain ⟨a, ha1, hat, heq⟩ := hinc_w j
      exact ⟨a, a + 1, ha1, by omega, hat, heq⟩
    | v i =>
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · obtain ⟨a, ha1, hat, heq⟩ := hinc_v0
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        exact ⟨a, a + 2, ha1, by omega, hat, hi_eq ▸ heq⟩
      · by_cases hiL : i.1 + 1 < n - 1
        · obtain ⟨a, ha1, hat, heq⟩ := hinc_vm i hipos hiL
          exact ⟨a, a + 4, ha1, by omega, hat, heq⟩
        · obtain ⟨a, ha1, hat, heq⟩ := hinc_vL
          have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          exact ⟨a, a + 2, ha1, by omega, hat, hi_eq ▸ heq⟩
  refine (IsNormalizedIntervalEdgeColoring.ofSym2 ?_ ?_ ?_ ?_).isIntervalEdgeColoring
  · intro x w₁ w₂ h₁ h₂ heq
    cases x with
    | u =>
      rcases triangularFan_adj_u_iff.mp h₁ with ⟨i₁, rfl⟩
      rcases triangularFan_adj_u_iff.mp h₂ with ⟨i₂, rfl⟩
      exact congrArg FanVert.v (hu.1 (Set.mem_univ _) (Set.mem_univ _) heq)
    | w j =>
      rcases triangularFan_adj_w_iff.mp h₁ with ⟨i₁, rfl, hw₁ | hw₁⟩ <;>
        rcases triangularFan_adj_w_iff.mp h₂ with ⟨i₂, rfl, hw₂ | hw₂⟩
      · exact congrArg FanVert.v (Fin.ext (hw₁.trans hw₂.symm))
      · obtain ⟨a, _, _, hpair⟩ := hw j
        simp only [Sym2.eq_swap, fanSym2Color_v_w_left _ _ _ _ hw₁,
          fanSym2Color_v_w_right _ _ _ _ hw₂] at heq
        rcases hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
      · obtain ⟨a, _, _, hpair⟩ := hw j
        simp only [Sym2.eq_swap, fanSym2Color_v_w_right _ _ _ _ hw₁,
          fanSym2Color_v_w_left _ _ _ _ hw₂] at heq
        rcases hpair with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
      · exact congrArg FanVert.v (Fin.ext (hw₁.trans hw₂.symm))
    | v i =>
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · obtain ⟨a, _, _, hfin⟩ := hv0
        have hinj := fin3_inj_of_eq_Icc hfin
        let nb : Fin 3 → FanVert n := ![.u, .v ⟨1, by omega⟩, .w ⟨0, by omega⟩]
        let col : Fin 3 → ℕ := ![spoke 0, spine 0, capL 0]
        have htag : ∀ w, (triangularFan n).Adj (.v i) w →
            ∃ k : Fin 3, w = nb k ∧ f s(.v i, w) = col k := fun w hw' ↦ by
          rcases triangularFan_adj_v_iff.mp hw' with rfl | ⟨j, rfl, hj | hj⟩ | ⟨j, rfl, hj | hj⟩
          · exact ⟨0, rfl, by
              dsimp [f, col]; rw [Sym2.eq_swap, fanSym2Color_u_v, hi0]⟩
          · exact ⟨1, congrArg FanVert.v (Fin.ext (by dsimp; omega)), by
              dsimp [f, col]; rw [fanSym2Color_v_v spoke spine capL capR hj, hi0]⟩
          · rw [hi0] at hj; omega
          · exact ⟨2, congrArg FanVert.w (Fin.ext (by dsimp; omega)), by
              dsimp [f, col]
              rw [fanSym2Color_v_w_left spoke spine capL capR hj, ← hj, hi0]⟩
          · rw [hi0] at hj; omega
        obtain ⟨k₁, hk₁, hc₁⟩ := htag w₁ h₁
        obtain ⟨k₂, hk₂, hc₂⟩ := htag w₂ h₂
        have hk : k₁ = k₂ := hinj (hc₁.symm.trans (heq.trans hc₂))
        rw [hk₁, hk₂, hk]
      · by_cases hiL : i.1 + 1 < n - 1
        · obtain ⟨a, _, _, hfin⟩ := hvm i hipos hiL
          have hinj := fin5_inj_of_eq_Icc hfin
          let nb : Fin 5 → FanVert n :=
            ![.u, .v ⟨i.1 - 1, by omega⟩, .v ⟨i.1 + 1, hiL⟩,
              .w ⟨i.1 - 1, by omega⟩, .w ⟨i.1, by omega⟩]
          let col : Fin 5 → ℕ :=
            ![spoke i.1, spine (i.1 - 1), spine i.1, capR (i.1 - 1), capL i.1]
          have htag : ∀ w, (triangularFan n).Adj (.v i) w →
              ∃ k : Fin 5, w = nb k ∧ f s(.v i, w) = col k := fun w hw' ↦ by
            rcases triangularFan_adj_v_iff.mp hw' with rfl | ⟨j, rfl, hj | hj⟩ | ⟨j, rfl, hj | hj⟩
            · exact ⟨0, rfl, by
                dsimp [f, col]; rw [Sym2.eq_swap, fanSym2Color_u_v]⟩
            · exact ⟨2, congrArg FanVert.v (Fin.ext hj.symm), by
                simpa [f, col] using fanSym2Color_v_v spoke spine capL capR hj⟩
            · exact ⟨1, congrArg FanVert.v (Fin.ext (by dsimp; omega)), by
                dsimp [f, col]; rw [Sym2.eq_swap, fanSym2Color_v_v spoke spine capL capR hj]
                congr 1; omega⟩
            · exact ⟨4, congrArg FanVert.w (Fin.ext hj.symm), by
                dsimp [f, col]; rw [fanSym2Color_v_w_left spoke spine capL capR hj, hj]⟩
            · exact ⟨3, congrArg FanVert.w (Fin.ext (by dsimp; omega)), by
                dsimp [f, col]; rw [fanSym2Color_v_w_right spoke spine capL capR hj]
                congr 1; omega⟩
          obtain ⟨k₁, hk₁, hc₁⟩ := htag w₁ h₁
          obtain ⟨k₂, hk₂, hc₂⟩ := htag w₂ h₂
          have hk : k₁ = k₂ := hinj (hc₁.symm.trans (heq.trans hc₂))
          rw [hk₁, hk₂, hk]
        · obtain ⟨a, _, _, hfin⟩ := hvL
          have hinj := fin3_inj_of_eq_Icc hfin
          have hi_eq : i.1 = n - 2 := by have := i.isLt; omega
          let nb : Fin 3 → FanVert n :=
            ![.u, .v ⟨n - 3, by omega⟩, .w ⟨n - 3, by omega⟩]
          let col : Fin 3 → ℕ := ![spoke (n - 2), spine (n - 3), capR (n - 3)]
          have htag : ∀ w, (triangularFan n).Adj (.v i) w →
              ∃ k : Fin 3, w = nb k ∧ f s(.v i, w) = col k := fun w hw' ↦ by
            rcases triangularFan_adj_v_iff.mp hw' with rfl | ⟨j, rfl, hj | hj⟩ | ⟨j, rfl, hj | hj⟩
            · exact ⟨0, rfl, by
                dsimp [f, col]; rw [Sym2.eq_swap, fanSym2Color_u_v, hi_eq]⟩
            · have := j.isLt; omega
            · exact ⟨1, congrArg FanVert.v (Fin.ext (by dsimp; omega)), by
                dsimp [f, col]; rw [Sym2.eq_swap, fanSym2Color_v_v spoke spine capL capR hj]
                congr 1; omega⟩
            · have := j.isLt; omega
            · exact ⟨2, congrArg FanVert.w (Fin.ext (by dsimp; omega)), by
                dsimp [f, col]; rw [fanSym2Color_v_w_right spoke spine capL capR hj]
                congr 1; omega⟩
          obtain ⟨k₁, hk₁, hc₁⟩ := htag w₁ h₁
          obtain ⟨k₂, hk₂, hc₂⟩ := htag w₂ h₂
          have hk : k₁ = k₂ := hinj (hc₁.symm.trans (heq.trans hc₂))
          rw [hk₁, hk₂, hk]
  · intro x y hxy
    obtain ⟨a, b, ha1, _, hbt, heq⟩ := hinc_all x
    have hmem : f s(x, y) ∈ Set.Icc a b := heq ▸ ⟨y, hxy, rfl⟩
    change f s(x, y) ∈ Set.Icc 1 t
    rw [Set.mem_Icc] at hmem ⊢; omega
  · intro k hk
    rcases hsurj_full k hk with ⟨i, rfl⟩ | ⟨j, rfl | rfl | rfl⟩
    · exact ⟨.u, .v i, triangularFan_adj_u_iff.mpr ⟨i, rfl⟩, rfl⟩
    · exact ⟨.v ⟨j.1, by omega⟩, .v ⟨j.1 + 1, by omega⟩,
        triangularFan_adj_v_iff.mpr (Or.inr (Or.inl ⟨_, rfl, Or.inl rfl⟩)),
        fanSym2Color_v_v _ _ _ _ rfl⟩
    · exact ⟨.v ⟨j.1, by omega⟩, .w j,
        triangularFan_adj_v_iff.mpr (Or.inr (Or.inr ⟨j, rfl, Or.inl rfl⟩)),
        fanSym2Color_v_w_left _ _ _ _ rfl⟩
    · exact ⟨.v ⟨j.1 + 1, by omega⟩, .w j,
        triangularFan_adj_v_iff.mpr (Or.inr (Or.inr ⟨j, rfl, Or.inr rfl⟩)),
        fanSym2Color_v_w_right _ _ _ _ rfl⟩
  · intro x
    obtain ⟨a, b, _, _, _, heq⟩ := hinc_all x
    rw [heq]; exact Set.ordConnected_Icc

/-- A subset of `[a, a + 2]` containing `a`, `a + 1`, and `a + 2` equals `{a, a + 1, a + 2}`. -/
lemma finset_eq_of_elements {S : Finset ℕ} {a : ℕ} (ha : ∀ x ∈ S, a ≤ x ∧ x ≤ a + 2)
    (h0 : a ∈ S) (h1 : a + 1 ∈ S) (h2 : a + 2 ∈ S) :
    S = ({a, a + 1, a + 2} : Finset ℕ) := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hz ↦ by have := ha z hz; omega, ?_⟩
  rintro (rfl | rfl | rfl) <;> assumption

/-- A subset of `[a, a + 4]` containing `a..a + 4` equals `{a, a + 1, a + 2, a + 3, a + 4}`. -/
lemma finset5_eq_of_elements {S : Finset ℕ} {a : ℕ} (ha : ∀ x ∈ S, a ≤ x ∧ x ≤ a + 4)
    (h0 : a ∈ S) (h1 : a + 1 ∈ S) (h2 : a + 2 ∈ S) (h3 : a + 3 ∈ S) (h4 : a + 4 ∈ S) :
    S = ({a, a + 1, a + 2, a + 3, a + 4} : Finset ℕ) := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hz ↦ by have := ha z hz; omega, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption

end FanColoringTemplate

/-! ### 2. Small Odd Triangular Fans (`TF_3` and `TF_5`, Figure 2) -/

section SmallOddFans

private def spokeThree : ℕ → ℕ
  | 0 => 1
  | _ => 2

private def spineThree : ℕ → ℕ := fun _ ↦ 3
private def capLThree : ℕ → ℕ := fun _ ↦ 2
private def capRThree : ℕ → ℕ := fun _ ↦ 1

private def spokeFive : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | _ => 4

private def spineFive : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ => 3

private def capLFive : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | _ => 1

private def capRFive : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | _ => 2

/-- Base case `TF_3` (Fig. 2, `pic2.eps`): `triangularFan 3` admits an interval `3`-coloring. -/
theorem fan_three_colorable :
    ∃ c, (triangularFan 3).IsIntervalEdgeColoring 3 c := by
  refine ⟨_, isIntervalEdgeColoring_of_fanTables (n := 3) (t := 3) (by omega)
    spokeThree spineThree capLThree capRThree ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine ⟨fun i₁ _ i₂ _ h ↦ ?_, 1, 2, le_rfl, by omega, ?_⟩
    · fin_cases i₁ <;> fin_cases i₂ <;> simp_all [spokeThree]
    · ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [spokeThree] at hi <;> omega, fun hz ↦ ?_⟩
      rcases (show z = 1 ∨ z = 2 by omega) with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  · intro j; fin_cases j
    exact ⟨1, le_rfl, by omega, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨1, le_rfl, by omega, by decide⟩
  · exact ⟨1, le_rfl, by omega, by decide⟩
  · intro i hi0 hiL; have := i.isLt; omega
  · intro k hk; rw [Set.mem_Icc] at hk
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨0, Or.inl rfl⟩

/-- Base case `TF_5` (Fig. 2, `pic2.eps`): `triangularFan 5` admits an interval `5`-coloring. -/
theorem fan_five_colorable :
    ∃ c, (triangularFan 5).IsIntervalEdgeColoring 5 c := by
  refine ⟨_, isIntervalEdgeColoring_of_fanTables (n := 5) (t := 5) (by omega)
    spokeFive spineFive capLFive capRFive ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine ⟨fun i₁ _ i₂ _ h ↦ ?_, 2, 5, by omega, le_rfl, ?_⟩
    · fin_cases i₁ <;> fin_cases i₂ <;> simp_all [spokeFive]
    · ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [spokeFive] at hi <;> omega, fun hz ↦ ?_⟩
      rcases (show z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 by omega) with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
  · intro j; fin_cases j
    · exact ⟨3, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨4, by omega, le_rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, le_rfl, by omega, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, le_rfl, by omega, by decide⟩
  · exact ⟨2, by omega, by omega, by decide⟩
  · intro i hi0 hiL
    have : i.1 = 1 ∨ i.1 = 2 := by have := i.isLt; omega
    rcases this with h | h <;> rw [h]
    · exact ⟨1, le_rfl, le_rfl, by decide⟩
    · exact ⟨1, le_rfl, le_rfl, by decide⟩
  · intro k hk; rw [Set.mem_Icc] at hk
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨0, Or.inl rfl⟩
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inl ⟨2, rfl⟩

end SmallOddFans

end Papers.arxiv_1303_1039
