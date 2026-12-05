module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sian-Jheng Lin, Wei-Ho Chung, "Novel
   Repair-by-Transfer Codes and Systematic Exact-MBR Codes with Lower Complexities and Smaller
   Field Sizes", arXiv:1309.3752 (v1), https://arxiv.org/abs/1309.3752v1. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1309_3752.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shah et al. Complete-Graph RBT Codes and RBT Comparisons

Formalizes Section 2.1 (Shah et al. complete-graph repair-by-transfer code and Figure 1) and
Section 5.1 (field-size and encoding-complexity comparisons between Shah et al.'s code and the
proposed RBT code).

## Main declarations

- `Papers.arxiv_1309_3752.ShahEdge` and `Papers.arxiv_1309_3752.card_shahEdge`:
  complete-graph `K_n` edge packets (`choose n 2` packets, `Section 2.1`).
- `Papers.arxiv_1309_3752.card_shahNodeEdges`,
  `Papers.arxiv_1309_3752.shahRepairPackets`, and
  `Papers.arxiv_1309_3752.card_shahAccessedEdges`: per-node storage `n - 1`, zero-arithmetic
  repair, and exact count `rbtMessageSize n k` of distinct packets accessed by `k` nodes.
- `Papers.arxiv_1309_3752.fig1_shah_example`: verification of Figure 1 (`n = 5, k = 3, d = 4`).
- `Papers.arxiv_1309_3752.le_choose_two_of_three_le` and
  `Papers.arxiv_1309_3752.lt_choose_two_of_four_le`: field-size reduction `n < choose n 2`
  (`Section 5.1`, Table 1).
- `Papers.arxiv_1309_3752.shahEncodingOps`,
  `Papers.arxiv_1309_3752.sysRBTEncodingOps_eq`, and
  `Papers.arxiv_1309_3752.sysRBTEncodingOps_le_shahEncodingOps_half`: exact operation counts
  and `O(n^4)` vs `O(n^3)` comparison (Section 5.1, Figure 3).

## Source correspondence

- `arXiv:1309.3752v1`, Section 2.1 (Figure 1).
- `arXiv:1309.3752v1`, Section 5.1 (Table 1, Figure 3).
-/

namespace Papers.arxiv_1309_3752

open Finset

private lemma two_mul_choose_two_sh (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma card_lt_pairs (n : ℕ) :
    ((univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card = n.choose 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : (univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p ↦ p.1 < p.2) =
        ((univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).image
          (Prod.map Fin.castSucc Fin.castSucc) ∪
        (univ : Finset (Fin m)).image (fun i ↦ (i.castSucc, Fin.last m)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Prod.exists, Prod.map_apply]
      constructor
      · intro hab
        by_cases hbm : b.1 < m
        · refine Or.inl ⟨⟨a.1, by omega⟩, ⟨b.1, hbm⟩, hab, ?_⟩
          ext <;> rfl
        · refine Or.inr ⟨⟨a.1, by omega⟩, ?_⟩
          ext
          · rfl
          · simp only [Fin.val_last]
            omega
      · rintro (⟨a', b', hlt, hpair⟩ | ⟨i, hpair⟩)
        · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
          exact hlt
        · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
          exact i.2
    have hdisj : Disjoint
        (((univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).image
          (Prod.map Fin.castSucc Fin.castSucc))
        ((univ : Finset (Fin m)).image (fun i ↦ (i.castSucc, Fin.last m))) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨⟨_, b'⟩, _, h1⟩
      rcases h2 with ⟨_, _, h2⟩
      have hsnd := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
      exact Fin.castSucc_ne_last b' hsnd
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦
        Prod.ext (Fin.castSucc_injective m (congrArg Prod.fst h))
          (Fin.castSucc_injective m (congrArg Prod.snd h))),
      Finset.card_image_of_injective _ (fun i j h ↦
        Fin.castSucc_injective m (congrArg Prod.fst h)),
      ih, Finset.card_fin, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

public section

/-! ### Section 2.1: Shah et al. Complete-Graph RBT Codes and Figure 1 -/

/-- Undirected edge `{p : Fin n × Fin n // p.1 < p.2}` of the complete graph `K_n` representing a
code packet stored in two distinct nodes in Shah et al.'s RBT scheme (`Section 2.1`). -/
abbrev ShahEdge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- The complete graph `K_n` has `choose n 2` code packets (`Section 2.1`). -/
theorem card_shahEdge (n : ℕ) : Fintype.card (ShahEdge n) = n.choose 2 := by
  rw [Fintype.card_subtype]
  exact card_lt_pairs n

/-- Canonical packet stored at edge `(u, v)`. -/
def shahEdgeSymbol {F : Type*} {n : ℕ} (packets : ShahEdge n → F) (u v : Fin n) (h : u ≠ v) : F :=
  if huv : u < v then packets ⟨(u, v), huv⟩
  else packets ⟨(v, u), lt_of_le_of_ne (not_lt.mp huv) h.symm⟩

/-- Symmetry of `shahEdgeSymbol`: nodes `u` and `v` store the same edge packet. -/
theorem shahEdgeSymbol_symm {F : Type*} {n : ℕ} (packets : ShahEdge n → F)
    (u v : Fin n) (h : u ≠ v) :
    shahEdgeSymbol packets u v h = shahEdgeSymbol packets v u h.symm := by
  unfold shahEdgeSymbol
  rcases lt_trichotomy u v with huv | heq | hvu
  · have hnv : ¬ v < u := not_lt_of_gt huv
    simp [huv, hnv]
  · exact absurd heq h
  · have hnu : ¬ u < v := not_lt_of_gt hvu
    simp [hvu, hnu]

/-- Set of edges in `K_n` incident to node `v : Fin n`. -/
def shahNodeEdges (n : ℕ) (v : Fin n) : Finset (ShahEdge n) :=
  univ.filter fun e ↦ e.1.1 = v ∨ e.1.2 = v

/-- Each node in Shah et al.'s code stores `n - 1` incident packets (`Section 2.1`). -/
theorem card_shahNodeEdges (n : ℕ) (v : Fin n) : (shahNodeEdges n v).card = n - 1 := by
  classical
  have hbij : (shahNodeEdges n v).card = (univ.erase v : Finset (Fin n)).card := by
    refine Finset.card_bij (fun e _ ↦ if e.1.1 = v then e.1.2 else e.1.1) ?_ ?_ ?_
    · intro e he
      simp only [shahNodeEdges, mem_filter, mem_univ, true_and] at he
      simp only [mem_erase, mem_univ, and_true]
      rcases he with h1 | h2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ← h1]
        exact e.2.ne'
      · split_ifs with h1
        · rw [← h1]; exact e.2.ne'
        · exact h2 ▸ e.2.ne
    · intro e₁ he₁ e₂ he₂ heq
      simp only [shahNodeEdges, mem_filter, mem_univ, true_and] at he₁ he₂
      ext1
      split_ifs at heq with h1 h2 h2
      · exact Prod.ext (h1.trans h2.symm) heq
      · exfalso
        have h2' : e₂.1.2 = v := he₂.resolve_left h2
        have h1' : e₁.1.1 < e₁.1.2 := e₁.2
        have h2'' : e₂.1.1 < e₂.1.2 := e₂.2
        rw [h1, heq] at h1'
        rw [h2'] at h2''
        exact absurd (h1'.trans h2'') (lt_irrefl _)
      · exfalso
        have h1' : e₁.1.2 = v := he₁.resolve_left h1
        have h1'' : e₁.1.1 < e₁.1.2 := e₁.2
        have h2' : e₂.1.1 < e₂.1.2 := e₂.2
        rw [h2, ← heq] at h2'
        rw [h1'] at h1''
        exact absurd (h2'.trans h1'') (lt_irrefl _)
      · have h1' : e₁.1.2 = v := he₁.resolve_left h1
        have h2' : e₂.1.2 = v := he₂.resolve_left h2
        exact Prod.ext heq (h1'.trans h2'.symm)
    · intro u hu
      rw [mem_erase] at hu
      have huv : u ≠ v := hu.1
      by_cases hlt : u < v
      · refine ⟨⟨(u, v), hlt⟩, ?_, ?_⟩
        · simp [shahNodeEdges]
        · simp [hlt.ne]
      · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
        refine ⟨⟨(v, u), hgt⟩, ?_, ?_⟩
        · simp [shahNodeEdges]
        · simp
  rw [hbij, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- Zero-arithmetic repair in Shah et al.: downloading edge `(h₀, u)` from helper `u ≠ h₀`
recovers node `h₀`'s stored packet verbatim (`Section 2.1`). -/
theorem shahRepairPackets {F : Type*} {n : ℕ} (packets : ShahEdge n → F) (h₀ : Fin n) :
    (fun u : { u : Fin n // u ≠ h₀ } ↦ shahEdgeSymbol packets u.1 h₀ u.2) =
      (fun u : { u : Fin n // u ≠ h₀ } ↦ shahEdgeSymbol packets h₀ u.1 u.2.symm) := by
  ext u
  exact shahEdgeSymbol_symm packets u.1 h₀ u.2

private lemma two_mul_choose_two_coe (m : ℕ) :
    (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have h := two_mul_choose_two_sh m
  cases m with
  | zero => simp
  | succ m =>
    have h1 : 1 ≤ m + 1 := by omega
    zify [h1] at h ⊢
    exact h

private lemma choose_two_eq_add_rbtMessageSize {n k : ℕ} (hk : k ≤ n) :
    n.choose 2 = (n - k).choose 2 + rbtMessageSize n k := by
  rw [rbtMessageSize_def]
  cases n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ m =>
    have hn1 : 1 ≤ m + 1 := by omega
    have h2k := two_mul_choose_two_sh k
    have hle : k.choose 2 ≤ (m + 1 - 1) * k := by
      have hsub : k - 1 ≤ m + 1 - 1 := Nat.sub_le_sub_right hk 1
      have hmul : k * (k - 1) ≤ k * (m + 1 - 1) := Nat.mul_le_mul_left k hsub
      rw [Nat.mul_comm k (m + 1 - 1)] at hmul
      omega
    zify [hle, hk, hn1]
    apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
    have hn_coe := two_mul_choose_two_coe (m + 1)
    have hnk_coe := two_mul_choose_two_coe (m + 1 - k)
    have hk_coe := two_mul_choose_two_coe k
    rw [Int.mul_add, Int.mul_sub, hn_coe, hnk_coe, hk_coe, Nat.cast_sub hk]
    push_cast
    ring

/-- Exact distinct packet count in Shah et al.: any `k` connected nodes `I` collectively store
`(n - 1) * k - choose k 2 = rbtMessageSize n k` distinct edges of `K_n` (`Section 2.1`). -/
theorem card_shahAccessedEdges {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k) :
    (I.biUnion (shahNodeEdges n)).card = rbtMessageSize n k := by
  classical
  let allE : Finset (ShahEdge n) := univ
  let nonI : Finset (ShahEdge n) := allE.filter fun e ↦ e.1.1 ∉ I ∧ e.1.2 ∉ I
  have hcomp : I.biUnion (shahNodeEdges n) = allE.filter fun e ↦ e.1.1 ∈ I ∨ e.1.2 ∈ I := by
    ext e
    simp only [mem_biUnion, shahNodeEdges, mem_filter, mem_univ, true_and, allE]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩
      · exact Or.inl hv
      · exact Or.inr hv
    · rintro (h1 | h2)
      · exact ⟨e.1.1, h1, Or.inl rfl⟩
      · exact ⟨e.1.2, h2, Or.inr rfl⟩
  have hpart := card_filter_add_card_filter_not (s := allE)
    (p := fun e : ShahEdge n ↦ e.1.1 ∈ I ∨ e.1.2 ∈ I)
  have hnonI_eq : allE.filter (fun e : ShahEdge n ↦ ¬ (e.1.1 ∈ I ∨ e.1.2 ∈ I)) = nonI := by
    ext e
    simp [nonI, not_or]
  have hnonI_card : 2 * nonI.card = (n - k) * (n - k - 1) := by
    let comp : Finset (Fin n) := univ \ I
    have hcomp_card : comp.card = n - k := by
      rw [Finset.card_sdiff]
      simp [hI]
    let pLt := comp.offDiag.filter fun p ↦ p.1 < p.2
    let pGt := comp.offDiag.filter fun p ↦ ¬ (p.1 < p.2)
    have hpart2 := card_filter_add_card_filter_not (s := comp.offDiag)
      (p := fun p : Fin n × Fin n ↦ p.1 < p.2)
    have hlt_eq : pLt.card = nonI.card := by
      refine Finset.card_bij (fun p hp ↦ ⟨p, (mem_filter.mp hp).2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [pLt, mem_filter, mem_offDiag, mem_sdiff, mem_univ, true_and, comp] at hp
        simp only [nonI, mem_filter, mem_univ, true_and, allE]
        exact ⟨hp.1.1, hp.1.2.1⟩
      · intro p₁ _ p₂ _ h
        exact congrArg Subtype.val h
      · intro e he
        simp only [nonI, mem_filter, mem_univ, true_and, allE] at he
        refine ⟨e.1, ?_, Subtype.ext rfl⟩
        simp only [pLt, mem_filter, mem_offDiag, mem_sdiff, mem_univ, true_and, comp]
        exact ⟨⟨he.1, he.2, e.2.ne⟩, e.2⟩
    have hgt_eq : pGt.card = nonI.card := by
      refine Finset.card_bij (fun p hp ↦
        ⟨Prod.swap p, by
          simp only [pGt, mem_filter, mem_offDiag] at hp
          exact lt_of_le_of_ne (not_lt.mp hp.2) hp.1.2.2.symm⟩) ?_ ?_ ?_
      · intro p hp
        simp only [pGt, mem_filter, mem_offDiag, mem_sdiff, mem_univ, true_and, comp] at hp
        simp only [nonI, mem_filter, mem_univ, true_and, allE, Prod.swap]
        exact ⟨hp.1.2.1, hp.1.1⟩
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective (congrArg Subtype.val h)
      · intro e he
        simp only [nonI, mem_filter, mem_univ, true_and, allE] at he
        refine ⟨Prod.swap e.1, ?_, Subtype.ext (Prod.swap_swap e.1)⟩
        simp only [pGt, mem_filter, mem_offDiag, mem_sdiff, mem_univ, true_and, comp]
        exact ⟨⟨he.2, he.1, e.2.ne'⟩, not_lt_of_gt e.2⟩
    have hoff : comp.offDiag.card = (n - k) * (n - k - 1) := by
      rw [Finset.offDiag_card, hcomp_card, ← Nat.mul_sub_one]
    change pLt.card + pGt.card = comp.offDiag.card at hpart2
    omega
  have hnonI_choose : nonI.card = (n - k).choose 2 := by
    have := two_mul_choose_two_sh (n - k)
    omega
  have hall_card : allE.card = n.choose 2 := by
    rw [card_univ, card_shahEdge]
  rw [← hcomp, hnonI_eq, hnonI_choose, hall_card] at hpart
  have hkn : k ≤ n := by rw [← hI]; simpa using card_le_univ I
  have hsplit_eq := choose_two_eq_add_rbtMessageSize hkn
  omega

/-- Figure 1 (Section 2.1): for `(n = 5, k = 3, d = 4)`, `K_5` has `10` packets, each
node stores `4` packets, and any `3` connected nodes access `9 = B` distinct packets. -/
theorem fig1_shah_example (I : Finset (Fin 5)) (hI : I.card = 3) :
    Fintype.card (ShahEdge 5) = 10 ∧
    (∀ v : Fin 5, (shahNodeEdges 5 v).card = 4) ∧
    (I.biUnion (shahNodeEdges 5)).card = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_shahEdge]; decide
  · intro v; rw [card_shahNodeEdges]
  · rw [card_shahAccessedEdges I hI, rbtMessageSize_def]; decide

/-! ### Section 5.1: Field Size and Encoding Complexity Comparisons for RBT Codes -/

/-- Field-size reduction for RBT codes (`Section 5.1`, Table 1): `n ≤ choose n 2` for `3 ≤ n`. -/
theorem le_choose_two_of_three_le {n : ℕ} (hn : 3 ≤ n) : n ≤ n.choose 2 := by
  have h2 := two_mul_choose_two_sh n
  have hn1 : 1 ≤ n := by omega
  zify [hn1] at h2 ⊢
  nlinarith

/-- Strict field-size reduction (`Section 5.1`): `n < choose n 2` for `4 ≤ n`. -/
theorem lt_choose_two_of_four_le {n : ℕ} (hn : 4 ≤ n) : n < n.choose 2 := by
  have h2 := two_mul_choose_two_sh n
  have hn1 : 1 ≤ n := by omega
  zify [hn1] at h2 ⊢
  nlinarith

/-- Encoding arithmetic operation count `(choose n 2 - B) * B` for Shah et al.'s `(choose n 2, B)`
systematic MDS code (`Section 5.1`). -/
def shahEncodingOps (n k : ℕ) : ℕ :=
  (n.choose 2 - rbtMessageSize n k) * rbtMessageSize n k

/-- Parity-matrix multiplication `Φ̌ * U_R` operation count `k * (n - k)^2` (`Section 3.3`,
`Section 5.1`). -/
def sysRBTParityURProdOps (n k : ℕ) : ℕ :=
  k * (n - k) ^ 2

/-- Congruence `Φ̌ * U_L * Φ̌ᵀ` operation count bound `2 * k^2 * (n - k)` (`Section 3.3`,
`Section 5.1`). -/
def sysRBTCongruenceOps (n k : ℕ) : ℕ :=
  2 * k ^ 2 * (n - k)

/-- Total systematic RBT encoding operation count `k * (n - k)^2 + 2 * k^2 * (n - k)`
(`Section 5.1`). -/
def sysRBTEncodingOps (n k : ℕ) : ℕ :=
  sysRBTParityURProdOps n k + sysRBTCongruenceOps n k

/-- Exact redundancy count `choose n 2 - B = choose (n - k) 2` in Shah et al.'s `(N, B)` code. -/
theorem choose_two_sub_rbtMessageSize {n k : ℕ} (hk : k ≤ n) :
    n.choose 2 - rbtMessageSize n k = (n - k).choose 2 := by
  have h := choose_two_eq_add_rbtMessageSize hk
  omega

/-- Exact identity `sysRBTEncodingOps n k = k * (n^2 - k^2)` (`Section 5.1`, line 672). -/
theorem sysRBTEncodingOps_eq {n k : ℕ} (hk : k ≤ n) :
    sysRBTEncodingOps n k = k * (n ^ 2 - k ^ 2) := by
  unfold sysRBTEncodingOps sysRBTParityURProdOps sysRBTCongruenceOps
  have hnk : (n - k) * ((n - k) + 2 * k) = n ^ 2 - k ^ 2 := by
    zify [hk, show k ^ 2 ≤ n ^ 2 from Nat.pow_le_pow_left hk 2]
    ring
  calc
    k * (n - k) ^ 2 + 2 * k ^ 2 * (n - k)
        = k * ((n - k) * ((n - k) + 2 * k)) := by ring
    _ = k * (n ^ 2 - k ^ 2) := by rw [hnk]

/-- Asymptotic cubic upper bound for systematic RBT encoding (`Section 5.1`):
`sysRBTEncodingOps n k ≤ n ^ 3` whenever `k ≤ n`. -/
theorem sysRBTEncodingOps_cubic_upper {n k : ℕ} (hk : k ≤ n) :
    sysRBTEncodingOps n k ≤ n ^ 3 := by
  rw [sysRBTEncodingOps_eq hk]
  calc
    k * (n ^ 2 - k ^ 2) ≤ n * n ^ 2 := Nat.mul_le_mul hk (Nat.sub_le _ _)
    _ = n ^ 3 := by ring

/-- Exact evaluation at `k = n / 2` for even `n`: crossover showing `sysRBTEncodingOps n (n/2)`
does not exceed `shahEncodingOps n (n/2)` for all even `n ≥ 12` (Section 5.1, Figure 3),
whereas at `n = 10` (`k = 5`), `shahEncodingOps 10 5 = 350 < 375 = sysRBTEncodingOps 10 5`. -/
theorem sysRBTEncodingOps_le_shahEncodingOps_half {n : ℕ} (hn : 12 ≤ n) (heven : Even n) :
    sysRBTEncodingOps n (n / 2) ≤ shahEncodingOps n (n / 2) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 6 ≤ m := by omega
  have hk : (m + m) / 2 = m := by omega
  rw [hk, sysRBTEncodingOps_eq (by omega)]
  unfold shahEncodingOps
  rw [choose_two_sub_rbtMessageSize (by omega)]
  have hsub : m + m - m = m := by omega
  rw [hsub]
  have h2m : 2 * m.choose 2 = m * (m - 1) := two_mul_choose_two_sh m
  have h2B : 2 * rbtMessageSize (m + m) m = m * (3 * m - 1) := by
    rw [rbtMessageSize_def]
    have hle : m.choose 2 ≤ (m + m - 1) * m := by
      have hmul : m * (m - 1) ≤ (m + m - 1) * m := by
        rw [Nat.mul_comm m (m - 1)]
        exact Nat.mul_le_mul_right m (by omega)
      omega
    have hcoe := two_mul_choose_two_coe m
    zify [hle, show 1 ≤ m + m from by omega, show 1 ≤ m from by omega,
      show 1 ≤ 3 * m from by omega]
    linarith [hcoe]
  have hLHS : 4 * (m * ((m + m) ^ 2 - m ^ 2)) = 12 * m ^ 3 := by
    have hsq : (m + m) ^ 2 - m ^ 2 = 3 * m ^ 2 := by
      zify [show m ^ 2 ≤ (m + m) ^ 2 by nlinarith]
      ring
    rw [hsq]
    ring
  have hRHS : 4 * (m.choose 2 * rbtMessageSize (m + m) m) = m ^ 2 * (m - 1) * (3 * m - 1) := by
    calc
      4 * (m.choose 2 * rbtMessageSize (m + m) m)
          = (2 * m.choose 2) * (2 * rbtMessageSize (m + m) m) := by ring
      _ = (m * (m - 1)) * (m * (3 * m - 1)) := by rw [h2m, h2B]
      _ = m ^ 2 * (m - 1) * (3 * m - 1) := by ring
  have hcmp : 12 * m ^ 3 ≤ m ^ 2 * (m - 1) * (3 * m - 1) := by
    have hlin : 12 * m ≤ (m - 1) * (3 * m - 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 6 := ⟨m - 6, by omega⟩
      have h1 : t + 6 - 1 = t + 5 := by omega
      have h2 : 3 * (t + 6) - 1 = 3 * t + 17 := by omega
      rw [h1, h2]
      nlinarith
    calc
      12 * m ^ 3 = m ^ 2 * (12 * m) := by ring
      _ ≤ m ^ 2 * ((m - 1) * (3 * m - 1)) := Nat.mul_le_mul_left _ hlin
      _ = m ^ 2 * (m - 1) * (3 * m - 1) := by ring
  omega

/-- Small-`n` crossover check at `n = 10, k = 5` (Section 5.1, Figure 3): Shah et al.'s
operation count `350` is smaller than `375` before the cubic-vs-quartic crossover at `n ≥ 12`. -/
theorem shahEncodingOps_lt_sysRBTEncodingOps_ten :
    shahEncodingOps 10 5 = 350 ∧
    sysRBTEncodingOps 10 5 = 375 ∧
    shahEncodingOps 10 5 < sysRBTEncodingOps 10 5 := by
  unfold shahEncodingOps sysRBTEncodingOps sysRBTParityURProdOps sysRBTCongruenceOps
  rw [rbtMessageSize_def]
  decide

/-- Quartic scaling lower bound for Shah et al.'s encoding complexity when `k = m` and `n = 2 * m`
(`Section 5.1`). -/
theorem shahEncodingOps_quartic_lower {m : ℕ} (hm : 2 ≤ m) :
    m ^ 2 * (m - 1) ^ 2 ≤ 4 * shahEncodingOps (2 * m) m := by
  unfold shahEncodingOps
  rw [choose_two_sub_rbtMessageSize (by omega)]
  have hsub : 2 * m - m = m := by omega
  rw [hsub]
  have h2m : 2 * m.choose 2 = m * (m - 1) := two_mul_choose_two_sh m
  have h2B : 2 * rbtMessageSize (2 * m) m = m * (3 * m - 1) := by
    rw [rbtMessageSize_def]
    have hle : m.choose 2 ≤ (2 * m - 1) * m := by
      have hmul : m * (m - 1) ≤ (2 * m - 1) * m := by
        rw [Nat.mul_comm m (m - 1)]
        exact Nat.mul_le_mul_right m (by omega)
      omega
    have hcoe := two_mul_choose_two_coe m
    zify [hle, show 1 ≤ 2 * m from by omega, show 1 ≤ m from by omega,
      show 1 ≤ 3 * m from by omega]
    linarith [hcoe]
  have h4 : 4 * (m.choose 2 * rbtMessageSize (2 * m) m) = m ^ 2 * (m - 1) * (3 * m - 1) := by
    calc
      4 * (m.choose 2 * rbtMessageSize (2 * m) m)
          = (2 * m.choose 2) * (2 * rbtMessageSize (2 * m) m) := by ring
      _ = (m * (m - 1)) * (m * (3 * m - 1)) := by rw [h2m, h2B]
      _ = m ^ 2 * (m - 1) * (3 * m - 1) := by ring
  rw [h4]
  have hm1 : m - 1 ≤ 3 * m - 1 := by omega
  calc
    m ^ 2 * (m - 1) ^ 2 = m ^ 2 * (m - 1) * (m - 1) := by ring
    _ ≤ m ^ 2 * (m - 1) * (3 * m - 1) := Nat.mul_le_mul_left _ hm1

end

end Papers.arxiv_1309_3752
