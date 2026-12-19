module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, "An obstruction to
   subfactor principal graphs from the graph planar algebra embedding theorem", arXiv:1302.5148
   (v2), https://arxiv.org/abs/1302.5148. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1302_5148.Dimensions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminary Calculations: Lemmas 1.3, 1.4, and 1.5 of arXiv:1302.5148v2

This module proves Lemmas 1.3, 1.4, and 1.5 from Section 1 of arXiv:1302.5148v2:

* **Lemma 1.3** (`lemma3_lws_0` through `lemma3_lws_3`, Eqs. (1.1)-(1.6)): lowest-weight cap
  relations in the rectangular basis. Eqs. (1.4)-(1.6) are stated with the dimension ratios given
  by the general formula in the paper's proof; the displayed equations in v2 print them inverted
  (`lemma3_lws_P_ne_printed` shows the two ratios differ whenever `dim(3) ≠ dim(P')`).
* **Lemma 1.4** (`lemma4_jw_0123P` through `lemma4_jw_P323Q`, Eqs. (1.7)-(1.13)): all seven
  matrix entries of the 4-strand Jones-Wenzl idempotent
  `jw4Matrix E a b = tl4Hom E a b (jonesWenzl δ 4)` (with denominator `q^4 + 2 + q^(-4)` in
  Eqs. (1.9)-(1.10), where v2 prints `q^2 + 2 + q^(-2)`; `lemma4_jw_2323P_ne_printed` shows that
  the two expressions differ).
* **Lemma 1.5** (`lemma5_S_0123P`): `S_{0123P, 0123P} = 1` or `S_{0123P, 0123P} = -r` from
  Eq. (0.1) in `ℳ_{0, P}`.
-/

public section

namespace Papers.arxiv_1302_5148

open scoped BigOperators
open TauCeti.TemperleyLieb

section KappaPow

variable {V : Type*}

/-- Weight factor `dim(v)^κ` appearing in Lemma 1.3: `dim(v)` when `i = 0` or `i = 4`
(basepoint or midpoint, `κ = 1`), and `√(dim(v))` otherwise (`κ = 1/2`). -/
noncomputable def kappaPow (dim : V → ℝ) (i : Fin 8) (v : V) : ℝ :=
  if i = 0 ∨ i = 4 then dim v else Real.sqrt (dim v)

lemma kappaPow_pos {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) (i : Fin 8) (v : V) :
    0 < kappaPow dim i v := by
  unfold kappaPow
  split_ifs
  · exact hpos v
  · exact Real.sqrt_pos.mpr (hpos v)

lemma kappaPow_div_eq {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) (i : Fin 8) (u v : V) :
    kappaPow dim i u / kappaPow dim i v =
      if i = 0 ∨ i = 4 then dim u / dim v else Real.sqrt (dim u / dim v) := by
  unfold kappaPow
  split_ifs
  · rfl
  · rw [Real.sqrt_div (le_of_lt (hpos u))]

end KappaPow

section Lemma3

variable {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
variable (B : BeginsLikeGamma G)

/-- **Lemma 1.3, Eq. (1.1)** (`eq:lws-0`): `S(⋯ 0 1 0 ⋯) = 0`. -/
theorem lemma3_lws_0 {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) {S : GPA4 G}
    (hlw : S.IsLowestWeight dim) (i : Fin 8) (L : Loop8 G)
    (hprev : L.v (i - 1) = B.v0) (hnext : L.v (i + 1) = B.v0) :
    S (L.replaceAt i B.v1 (by rw [hprev]; exact B.adj_01) (by rw [hnext]; exact B.adj_10)) = 0 := by
  have hcap := S.rect_cap hpos (hlw.at i) L (hprev.trans hnext.symm)
  have hsum : ∑ β : G.neighborSet (L.v (i - 1)),
      ((kappaPow dim i β.val : ℝ) : ℂ) *
        S (L.replaceAt i β.val ((G.mem_neighborSet _ _).mp β.property)
          (by rw [← hprev.trans hnext.symm]; exact
            ((G.mem_neighborSet _ _).mp β.property).symm)) = 0 :=
    hcap
  rw [Finset.sum_eq_single ⟨B.v1, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_01)⟩]
      at hsum
  · have hne : ((kappaPow dim i B.v1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (kappaPow_pos hpos i B.v1))
    exact (mul_eq_zero.mp hsum).resolve_left hne
  · intro β _ hβ
    exfalso; apply hβ; apply Subtype.ext
    have hadj : G.Adj B.v0 β.val := by rw [← hprev]; exact (G.mem_neighborSet _ _).mp β.property
    exact (B.adj_v0 β.val).mp hadj
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma 1.3, Eq. (1.2)** (`eq:lws-1`):
`S(⋯ 1 2 1 ⋯) = -(1 / dim(2))^κ * S(⋯ 1 0 1 ⋯)` (when `dim(0) = 1`). -/
theorem lemma3_lws_1 {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) (hd0 : dim B.v0 = 1)
    {S : GPA4 G} (hlw : S.IsLowestWeight dim) (i : Fin 8) (L : Loop8 G)
    (hprev : L.v (i - 1) = B.v1) (hnext : L.v (i + 1) = B.v1) :
    S (L.replaceAt i B.v2 (by rw [hprev]; exact B.adj_12) (by rw [hnext]; exact B.adj_21)) =
      -((1 / kappaPow dim i B.v2 : ℝ) : ℂ) *
        S (L.replaceAt i B.v0 (by rw [hprev]; exact B.adj_10) (by rw [hnext]; exact B.adj_01)) := by
  classical
  have hcap := S.rect_cap hpos (hlw.at i) L (hprev.trans hnext.symm)
  let u0 : G.neighborSet (L.v (i - 1)) :=
    ⟨B.v0, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_10)⟩
  let u2 : G.neighborSet (L.v (i - 1)) :=
    ⟨B.v2, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_12)⟩
  have huniv : (Finset.univ : Finset (G.neighborSet (L.v (i - 1)))) = {u0, u2} := by
    ext β
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u0, u2]
    exact (B.adj_v1 β.val).mp (by rw [← hprev]; exact (G.mem_neighborSet _ _).mp β.property)
  have hne : u0 ≠ u2 := fun h ↦ B.v0_ne_v2 (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair hne] at hcap
  have hd2_ne : ((kappaPow dim i B.v2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (kappaPow_pos hpos i B.v2))
  have hk0 : kappaPow dim i B.v0 = 1 := by
    unfold kappaPow
    rw [hd0, Real.sqrt_one]
    split_ifs <;> rfl
  apply mul_left_cancel₀ hd2_ne
  rw [Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hd2_ne]
  dsimp only [u0, u2] at hcap
  unfold kappaPow at hk0 ⊢
  rw [hk0, Complex.ofReal_one, one_mul] at hcap
  linear_combination hcap

/-- **Lemma 1.3, Eq. (1.3)** (`eq:lws-2`):
`S(⋯ 2 3 2 ⋯) = -(dim(1) / dim(3))^κ * S(⋯ 2 1 2 ⋯)`. -/
theorem lemma3_lws_2 {dim : V → ℝ} (hpos : ∀ v, 0 < dim v)
    {S : GPA4 G} (hlw : S.IsLowestWeight dim) (i : Fin 8) (L : Loop8 G)
    (hprev : L.v (i - 1) = B.v2) (hnext : L.v (i + 1) = B.v2) :
    S (L.replaceAt i B.v3 (by rw [hprev]; exact B.adj_23) (by rw [hnext]; exact B.adj_32)) =
      -((kappaPow dim i B.v1 / kappaPow dim i B.v3 : ℝ) : ℂ) *
        S (L.replaceAt i B.v1 (by rw [hprev]; exact B.adj_21) (by rw [hnext]; exact B.adj_12)) := by
  classical
  have hcap := S.rect_cap hpos (hlw.at i) L (hprev.trans hnext.symm)
  let u1 : G.neighborSet (L.v (i - 1)) :=
    ⟨B.v1, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_21)⟩
  let u3 : G.neighborSet (L.v (i - 1)) :=
    ⟨B.v3, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_23)⟩
  have huniv : (Finset.univ : Finset (G.neighborSet (L.v (i - 1)))) = {u1, u3} := by
    ext β
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u1, u3]
    exact (B.adj_v2 β.val).mp (by rw [← hprev]; exact (G.mem_neighborSet _ _).mp β.property)
  have hne : u1 ≠ u3 := fun h ↦ B.v1_ne_v3 (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair hne] at hcap
  have hd3_ne : ((kappaPow dim i B.v3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (kappaPow_pos hpos i B.v3))
  apply mul_left_cancel₀ hd3_ne
  rw [Complex.ofReal_div]
  field_simp [hd3_ne]
  dsimp only [u1, u3] at hcap
  unfold kappaPow
  linear_combination hcap

/-- **Lemma 1.3, Eq. (1.4)** (`eq:lws-P`):
`S(⋯ P 3 P ⋯) = -(dim(P') / dim(3))^κ * S(⋯ P P' P ⋯)`.
The displayed equation in v2 prints the ratio as `dim(3) / dim(P')`; the general formula in the
paper's proof of Lemma 1.3 gives `dim(P') / dim(3)`, as here. -/
theorem lemma3_lws_P {dim : V → ℝ} (hpos : ∀ v, 0 < dim v)
    {S : GPA4 G} (hlw : S.IsLowestWeight dim) (i : Fin 8) (L : Loop8 G)
    (hprev : L.v (i - 1) = B.vP) (hnext : L.v (i + 1) = B.vP) :
    S (L.replaceAt i B.v3 (by rw [hprev]; exact B.adj_P3) (by rw [hnext]; exact B.adj_3P)) =
      -((kappaPow dim i B.vP' / kappaPow dim i B.v3 : ℝ) : ℂ) *
        S (L.replaceAt i B.vP' (by rw [hprev]; exact B.adj_PP')
          (by rw [hnext]; exact B.adj_P'P)) := by
  classical
  have hcap := S.rect_cap hpos (hlw.at i) L (hprev.trans hnext.symm)
  let u3 : G.neighborSet (L.v (i - 1)) :=
    ⟨B.v3, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_P3)⟩
  let uP' : G.neighborSet (L.v (i - 1)) :=
    ⟨B.vP', (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_PP')⟩
  have huniv : (Finset.univ : Finset (G.neighborSet (L.v (i - 1)))) = {u3, uP'} := by
    ext β
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u3, uP']
    exact (B.adj_vP β.val).mp (by rw [← hprev]; exact (G.mem_neighborSet _ _).mp β.property)
  have hne : u3 ≠ uP' := fun h ↦ B.v3_ne_vP' (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair hne] at hcap
  have hd3_ne : ((kappaPow dim i B.v3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (kappaPow_pos hpos i B.v3))
  apply mul_left_cancel₀ hd3_ne
  rw [Complex.ofReal_div]
  field_simp [hd3_ne]
  dsimp only [u3, uP'] at hcap
  unfold kappaPow
  linear_combination hcap

omit [∀ v, Fintype (G.neighborSet v)] in
/-- The coefficient `-(dim(P') / dim(3))^κ` in `lemma3_lws_P` differs from the inverted
coefficient `-(dim(3) / dim(P'))^κ` displayed in Eq. (1.4) of v2 whenever `dim(3) ≠ dim(P')`. -/
theorem lemma3_lws_P_ne_printed {dim : V → ℝ} (hpos : ∀ v, 0 < dim v)
    (hne : dim B.v3 ≠ dim B.vP') (i : Fin 8) :
    -(kappaPow dim i B.vP' / kappaPow dim i B.v3) ≠
      -(kappaPow dim i B.v3 / kappaPow dim i B.vP') := by
  have h3 : 0 < kappaPow dim i B.v3 := kappaPow_pos hpos i B.v3
  have hP' : 0 < kappaPow dim i B.vP' := kappaPow_pos hpos i B.vP'
  intro heq
  have hdiv : kappaPow dim i B.vP' / kappaPow dim i B.v3 =
      kappaPow dim i B.v3 / kappaPow dim i B.vP' := neg_inj.mp heq
  rw [div_eq_div_iff (ne_of_gt h3) (ne_of_gt hP')] at hdiv
  have hkeq : kappaPow dim i B.v3 = kappaPow dim i B.vP' := by nlinarith
  unfold kappaPow at hkeq
  split_ifs at hkeq
  · exact hne hkeq
  · exact hne ((Real.sqrt_inj (le_of_lt (hpos B.v3)) (le_of_lt (hpos B.vP'))).mp hkeq)

/-- **Lemma 1.3, Eq. (1.5)** (`eq:lws-Q`):
`S(⋯ Q 3 Q ⋯) = -(dim(Q') / dim(3))^κ * S(⋯ Q Q' Q ⋯)`.
As for Eq. (1.4), the displayed equation in v2 prints the ratio as `dim(3) / dim(Q')`. -/
theorem lemma3_lws_Q {dim : V → ℝ} (hpos : ∀ v, 0 < dim v)
    {S : GPA4 G} (hlw : S.IsLowestWeight dim) (i : Fin 8) (L : Loop8 G)
    (hprev : L.v (i - 1) = B.vQ) (hnext : L.v (i + 1) = B.vQ) :
    S (L.replaceAt i B.v3 (by rw [hprev]; exact B.adj_Q3) (by rw [hnext]; exact B.adj_3Q)) =
      -((kappaPow dim i B.vQ' / kappaPow dim i B.v3 : ℝ) : ℂ) *
        S (L.replaceAt i B.vQ' (by rw [hprev]; exact B.adj_QQ')
          (by rw [hnext]; exact B.adj_Q'Q)) := by
  classical
  have hcap := S.rect_cap hpos (hlw.at i) L (hprev.trans hnext.symm)
  let u3 : G.neighborSet (L.v (i - 1)) :=
    ⟨B.v3, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_Q3)⟩
  let uQ' : G.neighborSet (L.v (i - 1)) :=
    ⟨B.vQ', (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_QQ')⟩
  have huniv : (Finset.univ : Finset (G.neighborSet (L.v (i - 1)))) = {u3, uQ'} := by
    ext β
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u3, uQ']
    exact (B.adj_vQ β.val).mp (by rw [← hprev]; exact (G.mem_neighborSet _ _).mp β.property)
  have hne : u3 ≠ uQ' := fun h ↦ B.v3_ne_vQ' (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair hne] at hcap
  have hd3_ne : ((kappaPow dim i B.v3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (kappaPow_pos hpos i B.v3))
  apply mul_left_cancel₀ hd3_ne
  rw [Complex.ofReal_div]
  field_simp [hd3_ne]
  dsimp only [u3, uQ'] at hcap
  unfold kappaPow
  linear_combination hcap

/-- **Lemma 1.3, Eq. (1.6)** (`eq:lws-3`):
`S(⋯ 3 Q 3 ⋯) = -(dim(2) / dim(Q))^κ * S(⋯ 3 2 3 ⋯) - (dim(P) / dim(Q))^κ * S(⋯ 3 P 3 ⋯)`.
The displayed equation in v2 prints the two ratios as `dim(Q) / dim(2)` and `1 / r`; the general
formula in the paper's proof of Lemma 1.3 gives `dim(2) / dim(Q)` and `r = dim(P) / dim(Q)`. -/
theorem lemma3_lws_3 {dim : V → ℝ} (hpos : ∀ v, 0 < dim v)
    {S : GPA4 G} (hlw : S.IsLowestWeight dim) (i : Fin 8) (L : Loop8 G)
    (hprev : L.v (i - 1) = B.v3) (hnext : L.v (i + 1) = B.v3) :
    S (L.replaceAt i B.vQ (by rw [hprev]; exact B.adj_3Q) (by rw [hnext]; exact B.adj_Q3)) =
      -((kappaPow dim i B.v2 / kappaPow dim i B.vQ : ℝ) : ℂ) *
        S (L.replaceAt i B.v2 (by rw [hprev]; exact B.adj_32) (by rw [hnext]; exact B.adj_23)) -
      ((kappaPow dim i B.vP / kappaPow dim i B.vQ : ℝ) : ℂ) *
        S (L.replaceAt i B.vP (by rw [hprev]; exact B.adj_3P) (by rw [hnext]; exact B.adj_P3)) := by
  classical
  have hcap := S.rect_cap hpos (hlw.at i) L (hprev.trans hnext.symm)
  let u2 : G.neighborSet (L.v (i - 1)) :=
    ⟨B.v2, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_32)⟩
  let uP : G.neighborSet (L.v (i - 1)) :=
    ⟨B.vP, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_3P)⟩
  let uQ : G.neighborSet (L.v (i - 1)) :=
    ⟨B.vQ, (G.mem_neighborSet _ _).mpr (by rw [hprev]; exact B.adj_3Q)⟩
  have huniv : (Finset.univ : Finset (G.neighborSet (L.v (i - 1)))) = {u2, uP, uQ} := by
    ext β
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, u2, uP, uQ]
    exact (B.adj_v3 β.val).mp (by rw [← hprev]; exact (G.mem_neighborSet _ _).mp β.property)
  have h2P : u2 ≠ uP := fun h ↦ B.v2_ne_vP (congrArg Subtype.val h)
  have h2Q : u2 ≠ uQ := fun h ↦ B.v2_ne_vQ (congrArg Subtype.val h)
  have hPQ : uP ≠ uQ := fun h ↦ B.vP_ne_vQ (congrArg Subtype.val h)
  rw [huniv, Finset.sum_insert (by simp [h2P, h2Q]), Finset.sum_pair hPQ] at hcap
  have hdQ_ne : ((kappaPow dim i B.vQ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (kappaPow_pos hpos i B.vQ))
  apply mul_left_cancel₀ hdQ_ne
  rw [Complex.ofReal_div, Complex.ofReal_div]
  field_simp [hdQ_ne]
  dsimp only [u2, uP, uQ] at hcap
  unfold kappaPow
  linear_combination hcap

end Lemma3

section Lemma4

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- Quantum integers `[2]_δ, [3]_δ, [4]_δ` at `δ = q + q⁻¹` in `ℂ`. -/
lemma qInt_values_complex {q : ℝ} (hq : 1 < q) :
    let δ : ℂ := ((q + q⁻¹ : ℝ) : ℂ)
    TauCeti.qInt ℂ δ 2 = ((q + q⁻¹ : ℝ) : ℂ) ∧
    TauCeti.qInt ℂ δ 3 = ((q ^ 2 + 1 + q ^ (-2 : ℤ) : ℝ) : ℂ) ∧
    TauCeti.qInt ℂ δ 4 = ((q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ) : ℝ) : ℂ) ∧
    TauCeti.qInt ℂ δ 2 ≠ 0 ∧
    TauCeti.qInt ℂ δ 3 ≠ 0 ∧
    TauCeti.qInt ℂ δ 4 ≠ 0 := by
  intro δ
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  have h2 : TauCeti.qInt ℂ δ 2 = ((q + q⁻¹ : ℝ) : ℂ) := TauCeti.qInt_two δ
  have h3 : TauCeti.qInt ℂ δ 3 = ((q ^ 2 + 1 + q ^ (-2 : ℤ) : ℝ) : ℂ) := by
    rw [TauCeti.qInt_add_two δ 1, TauCeti.qInt_two, TauCeti.qInt_one]
    dsimp only [δ]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    rw [zpow_neg, zpow_two]
    field_simp [hq0]
    ring
  have h4 : TauCeti.qInt ℂ δ 4 = ((q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ) : ℝ) : ℂ) := by
    rw [TauCeti.qInt_add_two δ 2, h3, h2]
    dsimp only [δ]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0]
    ring
  refine ⟨h2, h3, h4, ?_, ?_, ?_⟩
  · rw [h2]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  · rw [h3]; apply Complex.ofReal_ne_zero.mpr
    have : 0 < q ^ (-2 : ℤ) := zpow_pos hqpos _
    have : 0 < q ^ 2 := by positivity
    linarith
  · rw [h4]; apply Complex.ofReal_ne_zero.mpr
    have : 0 < q ^ (-3 : ℤ) := zpow_pos hqpos _
    have : 0 < q ^ 3 := by positivity
    have : 0 < q⁻¹ := by positivity
    linarith

private lemma tl4Gen_zero_row_eq_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dim : V → ℝ} {a b : V} (p : Path4 G a b) (h : a ≠ p.v₂)
    (q : Path4 G a b) : tl4Gen G dim a b 0 p q = 0 := by
  simp [tl4Gen_zero_apply, h]

private lemma tl4Gen_zero_col_eq_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dim : V → ℝ} {a b : V} (q : Path4 G a b) (h : a ≠ q.v₂)
    (p : Path4 G a b) : tl4Gen G dim a b 0 p q = 0 := by
  rw [tl4Gen_zero_apply]
  split_ifs with hc
  · exact absurd (hc.left.trans hc.right.left) h
  · rfl

private lemma tl4Gen_one_row_eq_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dim : V → ℝ} {a b : V} (p : Path4 G a b) (h : p.v₁ ≠ p.v₃)
    (q : Path4 G a b) : tl4Gen G dim a b 1 p q = 0 := by
  simp [tl4Gen_one_apply, h]

private lemma tl4Gen_one_col_eq_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dim : V → ℝ} {a b : V} (q : Path4 G a b) (h : q.v₁ ≠ q.v₃)
    (p : Path4 G a b) : tl4Gen G dim a b 1 p q = 0 := by
  rw [tl4Gen_one_apply]
  split_ifs with hc
  · exact absurd (hc.right.left.symm.trans (hc.left.trans hc.right.right)) h
  · rfl

private lemma tl4Gen_two_row_eq_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dim : V → ℝ} {a b : V} (p : Path4 G a b) (h : p.v₂ ≠ b)
    (q : Path4 G a b) : tl4Gen G dim a b 2 p q = 0 := by
  simp [tl4Gen_two_apply, h]

private lemma tl4Gen_two_col_eq_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {dim : V → ℝ} {a b : V} (q : Path4 G a b) (h : q.v₂ ≠ b)
    (p : Path4 G a b) : tl4Gen G dim a b 2 p q = 0 := by
  rw [tl4Gen_two_apply]
  split_ifs with hc
  · exact absurd (hc.right.right.symm.trans hc.left) h
  · rfl

private lemma mul_row_eq_zero {α : Type*} [Fintype α] {A B : Matrix α α ℂ} {p q : α}
    (h : ∀ r, A p r = 0) : (A * B) p q = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ ↦ by rw [h r, zero_mul]

private lemma mul_col_eq_zero {α : Type*} [Fintype α] {A B : Matrix α α ℂ} {p q : α}
    (h : ∀ r, B r q = 0) : (A * B) p q = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ ↦ by rw [h r, mul_zero]

private lemma tl4Gen_zero_mul_two_eq_zero {dim : V → ℝ} {a b : V} (hab : a ≠ b) :
    tl4Gen G dim a b 0 * tl4Gen G dim a b 2 = 0 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  simp only [tl4Gen_zero_apply, tl4Gen_two_apply]
  split_ifs with h1 h2
  · exact absurd (h1.left.trans (h1.right.left.trans h2.left)) hab
  all_goals simp

private lemma tl4Gen_zero_mul_one_of_eq {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) {a b : V}
    {p q : Path4 G a b} (ha : a = p.v₂) (hp3 : p.v₃ = q.v₃) (hq13 : q.v₁ = q.v₃)
    (hpq1 : p.v₁ = q.v₁) :
    (tl4Gen G dim a b 0 * tl4Gen G dim a b 1) p q =
      ((Real.sqrt (dim a * dim q.v₂) / dim a : ℝ) : ℂ) := by
  let r₀ : Path4 G a b :=
    ⟨q.v₁, a, q.v₃, q.adj₀₁, q.adj₀₁.symm,
      by have h := p.adj₂₃; rw [← ha, hp3] at h; exact h, q.adj₃₄⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
  · simp only [tl4Gen_zero_apply, tl4Gen_one_apply, r₀, ha, hp3, hq13, hpq1, true_and, ↓reduceIte]
    rw [← Complex.ofReal_mul, Real.sqrt_mul_self (le_of_lt (hpos q.v₃))]
    have hq3 : dim q.v₃ ≠ 0 := ne_of_gt (hpos q.v₃)
    congr 1; field_simp [hq3]
  · intro r _ hr
    simp only [tl4Gen_zero_apply, tl4Gen_one_apply]
    split_ifs with h1 h2
    · exfalso
      exact hr (Path4.ext h2.right.left (h1.right.left.symm.trans h1.left.symm)
        (h1.right.right.symm.trans hp3))
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tl4Gen_one_mul_two_of_eq {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) {a b : V}
    {p q : Path4 G a b} (hp13 : p.v₁ = p.v₃) (hpq1 : p.v₁ = q.v₁) (hq2b : q.v₂ = b)
    (hpq3 : p.v₃ = q.v₃) :
    (tl4Gen G dim a b 1 * tl4Gen G dim a b 2) p q =
      ((Real.sqrt (dim p.v₂ * dim b) / dim b : ℝ) : ℂ) := by
  let r₀ : Path4 G a b :=
    ⟨p.v₁, b, p.v₃, p.adj₀₁, by rw [hp13]; exact p.adj₃₄, p.adj₃₄.symm, p.adj₃₄⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
  · have hq31 : q.v₃ = q.v₁ := hpq3.symm.trans (hp13.symm.trans hpq1)
    simp only [tl4Gen_one_apply, tl4Gen_two_apply, r₀, hp13, hq2b, hpq3, hq31, true_and, ↓reduceIte]
    rw [← Complex.ofReal_mul, Real.sqrt_mul_self (le_of_lt (hpos q.v₁))]
    have hq1 : dim q.v₁ ≠ 0 := ne_of_gt (hpos q.v₁)
    congr 1; field_simp [hq1]
  · intro r _ hr
    simp only [tl4Gen_one_apply, tl4Gen_two_apply]
    split_ifs with h1 h2
    · exfalso
      exact hr (Path4.ext h1.right.left.symm h2.left h1.right.right.symm)
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tl4Gen_two_mul_one_of_eq {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) {a b : V}
    {p q : Path4 G a b} (hp2b : p.v₂ = b) (hpq1 : p.v₁ = q.v₁) (hq13 : q.v₁ = q.v₃)
    (hp3q1 : p.v₃ = q.v₁) :
    (tl4Gen G dim a b 2 * tl4Gen G dim a b 1) p q =
      ((Real.sqrt (dim b * dim q.v₂) / dim b : ℝ) : ℂ) := by
  have hq1b : G.Adj q.v₁ b := by
    have h := p.adj₁₂; rw [hpq1, hp2b] at h; exact h
  let r₀ : Path4 G a b :=
    ⟨q.v₁, b, q.v₃, q.adj₀₁, hq1b, hq13 ▸ hq1b.symm, q.adj₃₄⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
  · simp only [tl4Gen_two_apply, tl4Gen_one_apply, r₀, hp2b, hpq1, hq13, hp3q1, true_and,
      ↓reduceIte]
    rw [← Complex.ofReal_mul, Real.sqrt_mul_self (le_of_lt (hpos q.v₃))]
    have hq3 : dim q.v₃ ≠ 0 := ne_of_gt (hpos q.v₃)
    congr 1; field_simp [hq3]
  · intro r _ hr
    simp only [tl4Gen_two_apply, tl4Gen_one_apply]
    split_ifs with h1 h2
    · exfalso
      exact hr (Path4.ext h2.right.left (h1.right.right.symm.trans hp2b) h2.right.right)
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tl4Gen_zero_mul_two_of_eq {dim : V → ℝ} {a b : V} {p q : Path4 G a b}
    (ha : a = p.v₂) (hpq2 : p.v₂ = q.v₂) (hq2b : q.v₂ = b) :
    (tl4Gen G dim a b 0 * tl4Gen G dim a b 2) p q =
      ((Real.sqrt (dim p.v₁ * dim q.v₁) / dim a : ℝ) : ℂ) *
        ((Real.sqrt (dim p.v₃ * dim q.v₃) / dim b : ℝ) : ℂ) := by
  let r₀ : Path4 G a b :=
    ⟨q.v₁, a, p.v₃, q.adj₀₁, q.adj₀₁.symm,
      by have h := p.adj₂₃; rw [← ha] at h; exact h, p.adj₃₄⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
  · simp only [tl4Gen_zero_apply, tl4Gen_two_apply, r₀, ha, hpq2, hq2b, true_and, ↓reduceIte]
  · intro r _ hr
    simp only [tl4Gen_zero_apply, tl4Gen_two_apply]
    split_ifs with h1 h2
    · exfalso
      exact hr (Path4.ext h2.right.left (h1.right.left.symm.trans h1.left.symm) h1.right.right.symm)
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tl4Gen_zero_mul_two_mul_one_of_eq {dim : V → ℝ} (hpos : ∀ v, 0 < dim v) {a : V}
    {p q : Path4 G a a} (ha : a = p.v₂) (hp1 : p.v₁ = q.v₁) (hp3 : p.v₃ = q.v₃)
    (hq13 : q.v₁ = q.v₃) :
    (tl4Gen G dim a a 0 * tl4Gen G dim a a 2 * tl4Gen G dim a a 1) p q =
      ((dim q.v₁ * Real.sqrt (dim a * dim q.v₂) / (dim a * dim a) : ℝ) : ℂ) := by
  let r₀ : Path4 G a a :=
    ⟨q.v₁, a, q.v₃, q.adj₀₁, q.adj₀₁.symm,
      by have h := p.adj₂₃; rw [← ha, hp3] at h; exact h, q.adj₃₄⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single r₀]
  · rw [tl4Gen_zero_mul_two_of_eq ha ha.symm rfl]
    simp only [tl4Gen_one_apply, r₀, hp1, hp3, hq13, true_and, ↓reduceIte]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.sqrt_mul_self (le_of_lt (hpos q.v₃))]
    have hq3 : dim q.v₃ ≠ 0 := ne_of_gt (hpos q.v₃)
    congr 1; field_simp [hq3]
  · intro r _ hr
    by_cases hr2 : r.v₂ = a
    · simp only [tl4Gen_one_apply]
      split_ifs with h1
      · exfalso; exact hr (Path4.ext h1.right.left hr2 h1.right.right)
      · simp
    · rw [mul_col_eq_zero (tl4Gen_two_col_eq_zero r hr2), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The entries of `jw4Matrix E a b`, expanded via the 14-term formula `jonesWenzl_four_eq`. -/
lemma jw4Matrix_apply_eq {q : ℝ} (E : PositiveEigenvector G (q + q⁻¹)) (hq : 1 < q)
    (a b : V) (p r : Path4 G a b) :
    let δ : ℂ := ((q + q⁻¹ : ℝ) : ℂ)
    let e0 := tl4Gen G E.dim a b 0
    let e1 := tl4Gen G E.dim a b 1
    let e2 := tl4Gen G E.dim a b 2
    let q2 := TauCeti.qInt ℂ δ 2
    let q3 := TauCeti.qInt ℂ δ 3
    let q4 := TauCeti.qInt ℂ δ 4
    jw4Matrix E a b p r =
      (1 : Matrix (Path4 G a b) (Path4 G a b) ℂ) p r
      - (q3 / q4) * e0 p r
      - (q2 ^ 2 / q4) * e1 p r
      - (q3 / q4) * e2 p r
      + (q2 / q4) * (e0 * e1) p r
      + (q2 / q4) * (e1 * e0) p r
      + (q2 / q4) * (e1 * e2) p r
      + (q2 / q4) * (e2 * e1) p r
      + (q2 ^ 3 / (q3 * q4)) * (e0 * e2) p r
      - (1 / q4) * (e0 * e1 * e2) p r
      - (1 / q4) * (e2 * e1 * e0) p r
      - (q2 ^ 2 / (q3 * q4)) * (e0 * e2 * e1) p r
      - (q2 ^ 2 / (q3 * q4)) * (e1 * e0 * e2) p r
      + (q2 / (q3 * q4)) * (e1 * e0 * e2 * e1) p r := by
  intro δ e0 e1 e2 q2 q3 q4
  rcases qInt_values_complex hq with ⟨_, _, _, h2, h3, h4⟩
  rw [jw4Matrix_def, jonesWenzl_four_eq δ h2 h3 h4]
  dsimp only [δ, e0, e1, e2, q2, q3, q4]
  simp only [map_add, map_sub, map_smul, map_mul, map_one, tl4Hom_e,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- **Lemma 1.4, Eq. (1.7)** (`eq:f0123P`): `(f^{(4)})_{0123P, 0123P} = 1`. -/
theorem lemma4_jw_0123P (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) :
    jw4Matrix E B.v0 B.vP B.p0123P B.p0123P = 1 := by
  rw [jw4Matrix_apply_eq E hq]
  have h0r : ∀ r, tl4Gen G E.dim B.v0 B.vP 0 B.p0123P r = 0 :=
    tl4Gen_zero_row_eq_zero B.p0123P B.v0_ne_v2
  have h1r : ∀ r, tl4Gen G E.dim B.v0 B.vP 1 B.p0123P r = 0 :=
    tl4Gen_one_row_eq_zero B.p0123P B.v1_ne_v3
  have h2r : ∀ r, tl4Gen G E.dim B.v0 B.vP 2 B.p0123P r = 0 :=
    tl4Gen_two_row_eq_zero B.p0123P B.v2_ne_vP
  simp only [Matrix.one_apply_eq, h0r, h1r, h2r, mul_row_eq_zero h0r, mul_row_eq_zero h1r,
    mul_row_eq_zero h2r, Matrix.mul_assoc]
  ring

/-- **Lemma 1.4, Eq. (1.8)** (`eq:f0123Q`): `(f^{(4)})_{0123Q, 0123Q} = 1`. -/
theorem lemma4_jw_0123Q (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) :
    jw4Matrix E B.v0 B.vQ B.p0123Q B.p0123Q = 1 := by
  rw [jw4Matrix_apply_eq E hq]
  have h0r : ∀ r, tl4Gen G E.dim B.v0 B.vQ 0 B.p0123Q r = 0 :=
    tl4Gen_zero_row_eq_zero B.p0123Q B.v0_ne_v2
  have h1r : ∀ r, tl4Gen G E.dim B.v0 B.vQ 1 B.p0123Q r = 0 :=
    tl4Gen_one_row_eq_zero B.p0123Q B.v1_ne_v3
  have h2r : ∀ r, tl4Gen G E.dim B.v0 B.vQ 2 B.p0123Q r = 0 :=
    tl4Gen_two_row_eq_zero B.p0123Q B.v2_ne_vQ
  simp only [Matrix.one_apply_eq, h0r, h1r, h2r, mul_row_eq_zero h0r, mul_row_eq_zero h1r,
    mul_row_eq_zero h2r, Matrix.mul_assoc]
  ring

/-- Shared computation for Eqs. (1.9)-(1.10): for any `b ≠ v2` and the path `p = 2 - 3 - 2 - 3 - b`,
the diagonal entry `(f^{(4)})_{p, p}` equals `(q^2 - 1 + q^(-2)) / (q^4 + 2 + q^(-4))`. -/
private lemma lemma4_jw_2323_diag (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    {b : V} (hb : B.v2 ≠ b) {p : Path4 G B.v2 b}
    (hv1 : p.v₁ = B.v3) (hv2 : p.v₂ = B.v2) (hv3 : p.v₃ = B.v3) :
    jw4Matrix E B.v2 b p p =
      (((q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ)) : ℝ) : ℂ) := by
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  rcases lemma1_dimensions B hq0 E hdim0 (r := E.dim B.vP / E.dim B.vQ)
    (by have := ne_of_gt (E.pos B.vQ); field_simp [this]) with ⟨_, _, hd2, hd3, _, _, _, _⟩
  rcases qInt_values_complex hq with ⟨hq2, hq3, hq4, _, _, _⟩
  rw [jw4Matrix_apply_eq E hq]
  have h2r : ∀ r, tl4Gen G E.dim B.v2 b 2 p r = 0 := tl4Gen_two_row_eq_zero p (hv2.trans_ne hb)
  have h2c : ∀ r, tl4Gen G E.dim B.v2 b 2 r p = 0 := tl4Gen_two_col_eq_zero p (hv2.trans_ne hb)
  have h02 : tl4Gen G E.dim B.v2 b 0 * tl4Gen G E.dim B.v2 b 2 = 0 :=
    tl4Gen_zero_mul_two_eq_zero hb
  have he0 : tl4Gen G E.dim B.v2 b 0 p p = ((E.dim B.v3 / E.dim B.v2 : ℝ) : ℂ) := by
    simp [tl4Gen_zero_apply, hv1, hv2, Real.sqrt_mul_self (le_of_lt (E.pos B.v3))]
  have he1 : tl4Gen G E.dim B.v2 b 1 p p = ((E.dim B.v2 / E.dim B.v3 : ℝ) : ℂ) := by
    simp [tl4Gen_one_apply, hv1, hv2, hv3, Real.sqrt_mul_self (le_of_lt (E.pos B.v2))]
  have he01 : (tl4Gen G E.dim B.v2 b 0 * tl4Gen G E.dim B.v2 b 1) p p = 1 := by
    rw [tl4Gen_zero_mul_one_of_eq E.pos hv2.symm rfl (hv1.trans hv3.symm) rfl, hv2,
      Real.sqrt_mul_self (le_of_lt (E.pos B.v2)), div_self (ne_of_gt (E.pos B.v2)),
      Complex.ofReal_one]
  have he10 : (tl4Gen G E.dim B.v2 b 1 * tl4Gen G E.dim B.v2 b 0) p p = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single p]
    · rw [he1, he0, ← Complex.ofReal_mul, div_mul_div_cancel₀' (ne_of_gt (E.pos B.v2)),
        div_self (ne_of_gt (E.pos B.v3)), Complex.ofReal_one]
    · intro r _ hr
      simp only [tl4Gen_one_apply, tl4Gen_zero_apply]
      split_ifs with h1 h2
      · exfalso
        exact hr (Path4.ext h1.right.left.symm h2.right.left h1.right.right.symm)
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1021 : (tl4Gen G E.dim B.v2 b 1 * tl4Gen G E.dim B.v2 b 0 *
      tl4Gen G E.dim B.v2 b 2 * tl4Gen G E.dim B.v2 b 1) p p = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (tl4Gen _ _ _ _ 0), h02,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply]
  have h021 : (tl4Gen G E.dim B.v2 b 0 * tl4Gen G E.dim B.v2 b 2 *
      tl4Gen G E.dim B.v2 b 1) p p = 0 := by
    rw [h02, Matrix.zero_mul, Matrix.zero_apply]
  have h102 : (tl4Gen G E.dim B.v2 b 1 * tl4Gen G E.dim B.v2 b 0 *
      tl4Gen G E.dim B.v2 b 2) p p = 0 := by
    rw [Matrix.mul_assoc, h02, Matrix.mul_zero, Matrix.zero_apply]
  have h210 : (tl4Gen G E.dim B.v2 b 2 * tl4Gen G E.dim B.v2 b 1 *
      tl4Gen G E.dim B.v2 b 0) p p = 0 := by
    rw [Matrix.mul_assoc]; exact mul_row_eq_zero h2r
  rw [Matrix.one_apply_eq, he0, he1, he01, he10, h2r, mul_col_eq_zero h2c, mul_row_eq_zero h2r,
    mul_col_eq_zero h2c, mul_col_eq_zero h2c, h210, h021, h102, h1021, hq2, hq3, hq4, hd2, hd3]
  have h4r : q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ) ≠ 0 := by
    have := zpow_pos hqpos (-3 : ℤ); positivity
  have h2r' : q ^ 2 + 1 + q ^ (-2 : ℤ) ≠ 0 := by
    have := zpow_pos hqpos (-2 : ℤ); positivity
  have hden : q ^ 4 + 2 + q ^ (-4 : ℤ) ≠ 0 := by
    have := zpow_pos hqpos (-4 : ℤ); positivity
  simp only [mul_zero, sub_zero, add_zero, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_pow]
  apply congrArg Complex.ofReal
  simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
    show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast] at h4r h2r' hden ⊢
  field_simp [hq0, h4r, h2r', hden]
  ring

/-- **Lemma 1.4, Eq. (1.9)** (`eq:f2323P`):
`(f^{(4)})_{2323P, 2323P} = (q^2 - 1 + q^(-2)) / (q^4 + 2 + q^(-4))`.
The displayed equation in v2 prints the denominator as `q^2 + 2 + q^(-2)`. The five-term sum in
the paper's proof of Lemma 1.4 simplifies to `(q^2 - 1 + q^(-2)) / (q^2 + q^(-2))^2`, which is the
value proved here. -/
theorem lemma4_jw_2323P (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1) :
    jw4Matrix E B.v2 B.vP B.p2323P B.p2323P =
      (((q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ)) : ℝ) : ℂ) :=
  lemma4_jw_2323_diag B hq E hdim0 B.v2_ne_vP rfl rfl rfl

/-- The value of `(f^{(4)})_{2323P, 2323P}` in `lemma4_jw_2323P` differs, for every `q > 1`, from
the expression `(q^2 - 1 + q^(-2)) / (q^2 + 2 + q^(-2))` displayed in Eqs. (1.9)-(1.10) of v2. -/
theorem lemma4_jw_2323P_ne_printed {q : ℝ} (hq : 1 < q) :
    (q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ)) ≠
      (q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 2 + 2 + q ^ (-2 : ℤ)) := by
  have hqpos : 0 < q := by linarith
  have hnum : 0 < q ^ 2 - 1 + q ^ (-2 : ℤ) := by
    have : 1 < q ^ 2 := by nlinarith
    have : 0 < q ^ (-2 : ℤ) := zpow_pos hqpos _
    linarith
  have hd1 : 0 < q ^ 4 + 2 + q ^ (-4 : ℤ) := by
    have : 0 < q ^ (-4 : ℤ) := zpow_pos hqpos _
    positivity
  have hd2 : 0 < q ^ 2 + 2 + q ^ (-2 : ℤ) := by
    have : 0 < q ^ (-2 : ℤ) := zpow_pos hqpos _
    positivity
  intro heq
  have hdeq : q ^ 4 + 2 + q ^ (-4 : ℤ) = q ^ 2 + 2 + q ^ (-2 : ℤ) := by
    rw [div_eq_div_iff (ne_of_gt hd1) (ne_of_gt hd2)] at heq
    exact mul_left_cancel₀ (ne_of_gt hnum) heq.symm
  have hq0 : q ≠ 0 := by linarith
  simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
    zpow_natCast] at hdeq
  field_simp [hq0] at hdeq
  have hfac : (q ^ 2 - 1) ^ 2 * (q ^ 4 + q ^ 2 + 1) = 0 := by linarith
  have hq2_gt : 1 < q ^ 2 := by nlinarith
  have hpos1 : 0 < (q ^ 2 - 1) ^ 2 := by positivity
  have hpos2 : 0 < q ^ 4 + q ^ 2 + 1 := by positivity
  nlinarith

/-- **Lemma 1.4, Eq. (1.10)** (`eq:f2323Q`, corrected denominator):
`(f^{(4)})_{2323Q, 2323Q} = (q^2 - 1 + q^(-2)) / (q^4 + 2 + q^(-4))`. -/
theorem lemma4_jw_2323Q (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1) :
    jw4Matrix E B.v2 B.vQ B.p2323Q B.p2323Q =
      (((q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ)) : ℝ) : ℂ) :=
  lemma4_jw_2323_diag B hq E hdim0 B.v2_ne_vQ rfl rfl rfl

private lemma lemma4_jw_2323P_23P3P_alg {q r d2 d3 dP : ℝ} (hq : 1 < q) (hr_pos : 0 < r)
    (hd2_pos : 0 < d2) (hd3_pos : 0 < d3) (hdP_pos : 0 < dP)
    (hd2 : d2 = q ^ 2 + 1 + q ^ (-2 : ℤ))
    (hd3 : d3 = q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))
    (hdP : dP = (r / (r + 1)) * (q ^ 4 + q ^ 2 + 1 + q ^ (-2 : ℤ) + q ^ (-4 : ℤ))) :
    -((q + q⁻¹) ^ 2 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt (d2 * dP) / d3)) +
      (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt (d2 * dP) / d2) +
      (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt (d2 * dP) / dP) -
      1 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (d3 * Real.sqrt (d2 * dP) / (d2 * dP)) =
    1 / Real.sqrt (d2 * dP) * (1 / (1 + r)) *
      (((q ^ 2 + q ^ 6) - r * (1 + q ^ 4 + q ^ 8)) / (1 + q ^ 4) ^ 2) := by
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  have hr1 : 1 + r ≠ 0 := by linarith
  have hr1' : r + 1 ≠ 0 := by linarith
  have hs_ne : Real.sqrt (d2 * dP) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hd2_pos hdP_pos))
  have h4r : q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ) ≠ 0 := by
    have := zpow_pos hqpos (-3 : ℤ); positivity
  have hd2_ne : d2 ≠ 0 := ne_of_gt hd2_pos
  have hd3_ne : d3 ≠ 0 := ne_of_gt hd3_pos
  have hdP_ne : dP ≠ 0 := ne_of_gt hdP_pos
  have hq4_den : (1 + q ^ 4) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hs_ne
  have hL : Real.sqrt (d2 * dP) *
      (-((q + q⁻¹) ^ 2 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt (d2 * dP) / d3)) +
        (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt (d2 * dP) / d2) +
        (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt (d2 * dP) / dP) -
        1 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (d3 * Real.sqrt (d2 * dP) / (d2 * dP))) =
      -((q + q⁻¹) ^ 2 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (d2 * dP / d3)) +
        (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * dP +
        (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * d2 -
        1 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * d3 := by
    field_simp [h4r, hd2_ne, hd3_ne, hdP_ne]
    rw [Real.sq_sqrt (le_of_lt (mul_pos hd2_pos hdP_pos))]
  have hR : Real.sqrt (d2 * dP) *
      (1 / Real.sqrt (d2 * dP) * (1 / (1 + r)) *
        ((q ^ 2 + q ^ 6 - r * (1 + q ^ 4 + q ^ 8)) / (1 + q ^ 4) ^ 2)) =
      1 / (1 + r) * ((q ^ 2 + q ^ 6 - r * (1 + q ^ 4 + q ^ 8)) / (1 + q ^ 4) ^ 2) := by
    field_simp [hs_ne]
  rw [hL, hR, hd2, hd3, hdP]
  simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
    show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast] at h4r ⊢
  field_simp [hq0, h4r, hr1, hr1', hq4_den]
  ring

/-- **Lemma 1.4, Eq. (1.11)** (`eq:f2323P,23P3P`):
`(f^{(4)})_{2323P, 23P3P} = (1 / √(dim(2) dim(P))) * (1 / (1 + r)) *
((q^2 + q^6) - r (1 + q^4 + q^8)) / (1 + q^4)^2`. -/
theorem lemma4_jw_2323P_23P3P (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹))
    (hdim0 : E.dim B.v0 = 1) (hr : E.dim B.vP = r * E.dim B.vQ) :
    jw4Matrix E B.v2 B.vP B.p2323P B.p23P3P =
      ((1 / Real.sqrt (E.dim B.v2 * E.dim B.vP) * (1 / (1 + r)) *
        (((q ^ 2 + q ^ 6) - r * (1 + q ^ 4 + q ^ 8)) / (1 + q ^ 4) ^ 2) : ℝ) : ℂ) := by
  have hq0 : q ≠ 0 := by linarith
  have hr_pos : 0 < r := pos_of_mul_pos_left (hr ▸ E.pos B.vP) (le_of_lt (E.pos B.vQ))
  rcases lemma1_dimensions B hq0 E hdim0 hr with ⟨_, _, hd2, hd3, hdP, _, _, _⟩
  rcases qInt_values_complex hq with ⟨hq2, hq3, hq4, _, _, _⟩
  rw [jw4Matrix_apply_eq E hq]
  have hne : B.p2323P ≠ B.p23P3P := fun h ↦ B.v2_ne_vP (congrArg Path4.v₂ h)
  have h0c : ∀ x, tl4Gen G E.dim B.v2 B.vP 0 x B.p23P3P = 0 :=
    tl4Gen_zero_col_eq_zero B.p23P3P B.v2_ne_vP
  have h2r : ∀ x, tl4Gen G E.dim B.v2 B.vP 2 B.p2323P x = 0 :=
    tl4Gen_two_row_eq_zero B.p2323P B.v2_ne_vP
  have h02 : tl4Gen G E.dim B.v2 B.vP 0 * tl4Gen G E.dim B.v2 B.vP 2 = 0 :=
    tl4Gen_zero_mul_two_eq_zero B.v2_ne_vP
  have he1 : tl4Gen G E.dim B.v2 B.vP 1 B.p2323P B.p23P3P =
      ((Real.sqrt (E.dim B.v2 * E.dim B.vP) / E.dim B.v3 : ℝ) : ℂ) := by
    simp [tl4Gen_one_apply, BeginsLikeGamma.p2323P, BeginsLikeGamma.p23P3P]
  have he01 : (tl4Gen G E.dim B.v2 B.vP 0 * tl4Gen G E.dim B.v2 B.vP 1) B.p2323P B.p23P3P =
      ((Real.sqrt (E.dim B.v2 * E.dim B.vP) / E.dim B.v2 : ℝ) : ℂ) :=
    tl4Gen_zero_mul_one_of_eq E.pos rfl rfl rfl rfl
  have he12 : (tl4Gen G E.dim B.v2 B.vP 1 * tl4Gen G E.dim B.v2 B.vP 2) B.p2323P B.p23P3P =
      ((Real.sqrt (E.dim B.v2 * E.dim B.vP) / E.dim B.vP : ℝ) : ℂ) :=
    tl4Gen_one_mul_two_of_eq E.pos rfl rfl rfl rfl
  have he012 : (tl4Gen G E.dim B.v2 B.vP 0 * tl4Gen G E.dim B.v2 B.vP 1 *
      tl4Gen G E.dim B.v2 B.vP 2) B.p2323P B.p23P3P =
      ((E.dim B.v3 * Real.sqrt (E.dim B.v2 * E.dim B.vP) / (E.dim B.v2 * E.dim B.vP) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single B.p23P3P]
    · rw [he01]
      simp only [tl4Gen_two_apply, BeginsLikeGamma.p23P3P, true_and, ↓reduceIte,
        Real.sqrt_mul_self (le_of_lt (E.pos B.v3)), ← Complex.ofReal_mul]
      congr 1; ring
    · intro r _ hr'
      by_cases h13 : r.v₁ = r.v₃
      · simp only [tl4Gen_two_apply, BeginsLikeGamma.p23P3P]
        split_ifs with h2
        · exfalso; exact hr' (Path4.ext h2.right.left h2.right.right (h13.symm.trans h2.right.left))
        · simp
      · rw [mul_col_eq_zero (tl4Gen_one_col_eq_zero r h13), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1021 : (tl4Gen G E.dim B.v2 B.vP 1 * tl4Gen G E.dim B.v2 B.vP 0 *
      tl4Gen G E.dim B.v2 B.vP 2 * tl4Gen G E.dim B.v2 B.vP 1) B.p2323P B.p23P3P = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (tl4Gen _ _ _ _ 0), h02,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply]
  have h021 : (tl4Gen G E.dim B.v2 B.vP 0 * tl4Gen G E.dim B.v2 B.vP 2 *
      tl4Gen G E.dim B.v2 B.vP 1) B.p2323P B.p23P3P = 0 := by
    rw [h02, Matrix.zero_mul, Matrix.zero_apply]
  have h102 : (tl4Gen G E.dim B.v2 B.vP 1 * tl4Gen G E.dim B.v2 B.vP 0 *
      tl4Gen G E.dim B.v2 B.vP 2) B.p2323P B.p23P3P = 0 := by
    rw [Matrix.mul_assoc, h02, Matrix.mul_zero, Matrix.zero_apply]
  rw [Matrix.one_apply_ne hne, h0c, h2r, mul_col_eq_zero h0c, mul_row_eq_zero h2r,
    mul_col_eq_zero h0c, h021, h102, h1021, h02, Matrix.zero_apply,
    he1, he01, he12, he012, hq2, hq3, hq4]
  simp only [mul_zero, sub_zero, add_zero, zero_sub, ← Complex.ofReal_one, ← Complex.ofReal_neg,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_pow]
  exact congrArg Complex.ofReal
    (lemma4_jw_2323P_23P3P_alg hq hr_pos (E.pos B.v2) (E.pos B.v3) (E.pos B.vP) hd2 hd3 hdP)

private lemma lemma4_jw_23232_23P32_alg {q d2 d3 dP : ℝ} (hq : 1 < q)
    (hd2_pos : 0 < d2) (hd3_pos : 0 < d3) (hdP_pos : 0 < dP)
    (hd2 : d2 = q ^ 2 + 1 + q ^ (-2 : ℤ))
    (hd3 : d3 = q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) :
    -((q + q⁻¹) ^ 2 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt (d2 * dP) / d3)) +
      (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt (d2 * dP) / d2) +
      (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt (d2 * dP) / d2) -
      (q + q⁻¹) ^ 2 / ((q ^ 2 + 1 + q ^ (-2 : ℤ)) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) *
        (d3 * Real.sqrt (d2 * dP) / (d2 * d2)) +
      (q + q⁻¹) / ((q ^ 2 + 1 + q ^ (-2 : ℤ)) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) *
        (Real.sqrt (d2 * dP) / d2) =
    -Real.sqrt (dP / d2) * q ^ 8 / ((1 + q ^ 4) ^ 2 * (1 + q ^ 2 + q ^ 4) ^ 2) := by
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  rw [Real.sqrt_mul (le_of_lt hd2_pos), Real.sqrt_div (le_of_lt hdP_pos)]
  have hs2_ne : Real.sqrt d2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd2_pos)
  have h3r : q ^ 2 + 1 + q ^ (-2 : ℤ) ≠ 0 := by have := zpow_pos hqpos (-2 : ℤ); positivity
  have h4r : q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ) ≠ 0 := by have := zpow_pos hqpos (-3 : ℤ); positivity
  have hd2_ne : d2 ≠ 0 := ne_of_gt hd2_pos
  have hd3_ne : d3 ≠ 0 := ne_of_gt hd3_pos
  have hden1 : (1 + q ^ 4) ^ 2 ≠ 0 := by positivity
  have hden2 : (1 + q ^ 2 + q ^ 4) ^ 2 ≠ 0 := by positivity
  have hfactor :
      -((q + q⁻¹) ^ 2 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt d2 * Real.sqrt dP / d3)) +
        (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt d2 * Real.sqrt dP / d2) +
        (q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)) * (Real.sqrt d2 * Real.sqrt dP / d2) -
        (q + q⁻¹) ^ 2 / ((q ^ 2 + 1 + q ^ (-2 : ℤ)) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) *
          (d3 * (Real.sqrt d2 * Real.sqrt dP) / (d2 * d2)) +
        (q + q⁻¹) / ((q ^ 2 + 1 + q ^ (-2 : ℤ)) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) *
          (Real.sqrt d2 * Real.sqrt dP / d2) =
      (Real.sqrt dP / Real.sqrt d2) *
        (-((q + q⁻¹) ^ 2 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) * (d2 / d3) +
          2 * ((q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) -
          (q + q⁻¹) ^ 2 / ((q ^ 2 + 1 + q ^ (-2 : ℤ)) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) *
            (d3 / d2) +
          (q + q⁻¹) / ((q ^ 2 + 1 + q ^ (-2 : ℤ)) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ)))) := by
    field_simp [hs2_ne, h3r, h4r, hd2_ne, hd3_ne]
    rw [Real.sq_sqrt (le_of_lt hd2_pos)]
    ring
  rw [hfactor]
  have hcoeff :
      -((q + q⁻¹) ^ 2 / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) * (d2 / d3) +
        2 * ((q + q⁻¹) / (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) -
        (q + q⁻¹) ^ 2 / ((q ^ 2 + 1 + q ^ (-2 : ℤ)) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) *
          (d3 / d2) +
        (q + q⁻¹) / ((q ^ 2 + 1 + q ^ (-2 : ℤ)) * (q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ))) =
      -(q ^ 8 / ((1 + q ^ 4) ^ 2 * (1 + q ^ 2 + q ^ 4) ^ 2)) := by
    rw [hd2, hd3]
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
      zpow_natCast] at h3r h4r ⊢
    field_simp [hq0, h3r, h4r, hden1, hden2]
    ring
  rw [hcoeff]
  ring

/-- **Lemma 1.4, Eq. (1.12)** (`eq:f23232,23P32`):
`(f^{(4)})_{23232, 23P32} = -√(dim(P) / dim(2)) * q^8 / ((1 + q^4)^2 (1 + q^2 + q^4)^2)`. -/
theorem lemma4_jw_23232_23P32 (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1) :
    jw4Matrix E B.v2 B.v2 B.p23232 B.p23P32 =
      ((-Real.sqrt (E.dim B.vP / E.dim B.v2) *
        q ^ 8 / ((1 + q ^ 4) ^ 2 * (1 + q ^ 2 + q ^ 4) ^ 2) : ℝ) : ℂ) := by
  have hq0 : q ≠ 0 := by linarith
  rcases lemma1_dimensions B hq0 E hdim0 (r := E.dim B.vP / E.dim B.vQ)
    (by have := ne_of_gt (E.pos B.vQ); field_simp [this]) with ⟨_, _, hd2, hd3, _, _, _, _⟩
  rcases qInt_values_complex hq with ⟨hq2, hq3, hq4, _, _, _⟩
  rw [jw4Matrix_apply_eq E hq]
  have hne : B.p23232 ≠ B.p23P32 := fun h ↦ B.v2_ne_vP (congrArg Path4.v₂ h)
  have h0c : ∀ x, tl4Gen G E.dim B.v2 B.v2 0 x B.p23P32 = 0 :=
    tl4Gen_zero_col_eq_zero B.p23P32 B.v2_ne_vP
  have h2c : ∀ x, tl4Gen G E.dim B.v2 B.v2 2 x B.p23P32 = 0 :=
    tl4Gen_two_col_eq_zero B.p23P32 B.v2_ne_vP.symm
  have he1 : tl4Gen G E.dim B.v2 B.v2 1 B.p23232 B.p23P32 =
      ((Real.sqrt (E.dim B.v2 * E.dim B.vP) / E.dim B.v3 : ℝ) : ℂ) := by
    simp [tl4Gen_one_apply, BeginsLikeGamma.p23232, BeginsLikeGamma.p23P32]
  have he01 : (tl4Gen G E.dim B.v2 B.v2 0 * tl4Gen G E.dim B.v2 B.v2 1) B.p23232 B.p23P32 =
      ((Real.sqrt (E.dim B.v2 * E.dim B.vP) / E.dim B.v2 : ℝ) : ℂ) :=
    tl4Gen_zero_mul_one_of_eq E.pos rfl rfl rfl rfl
  have he21 : (tl4Gen G E.dim B.v2 B.v2 2 * tl4Gen G E.dim B.v2 B.v2 1) B.p23232 B.p23P32 =
      ((Real.sqrt (E.dim B.v2 * E.dim B.vP) / E.dim B.v2 : ℝ) : ℂ) :=
    tl4Gen_two_mul_one_of_eq E.pos rfl rfl rfl rfl
  have he021 : (tl4Gen G E.dim B.v2 B.v2 0 * tl4Gen G E.dim B.v2 B.v2 2 *
      tl4Gen G E.dim B.v2 B.v2 1) B.p23232 B.p23P32 =
      ((E.dim B.v3 * Real.sqrt (E.dim B.v2 * E.dim B.vP) / (E.dim B.v2 * E.dim B.v2) : ℝ) : ℂ) :=
    tl4Gen_zero_mul_two_mul_one_of_eq E.pos rfl rfl rfl rfl
  have he1021 : (tl4Gen G E.dim B.v2 B.v2 1 * tl4Gen G E.dim B.v2 B.v2 0 *
      tl4Gen G E.dim B.v2 B.v2 2 * tl4Gen G E.dim B.v2 B.v2 1) B.p23232 B.p23P32 =
      ((Real.sqrt (E.dim B.v2 * E.dim B.vP) / E.dim B.v2 : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (tl4Gen _ _ _ _ 0),
      Matrix.mul_apply, Finset.sum_eq_single B.p23232]
    · rw [he021]
      simp only [tl4Gen_one_apply, BeginsLikeGamma.p23232, true_and, ↓reduceIte,
        Real.sqrt_mul_self (le_of_lt (E.pos B.v2)), ← Complex.ofReal_mul]
      have h2ne : E.dim B.v2 ≠ 0 := ne_of_gt (E.pos B.v2)
      have h3ne : E.dim B.v3 ≠ 0 := ne_of_gt (E.pos B.v3)
      congr 1; field_simp [h2ne, h3ne]
    · intro r _ hr
      by_cases h2 : B.v2 = r.v₂
      · simp only [tl4Gen_one_apply, BeginsLikeGamma.p23232]
        split_ifs with h1
        · exfalso; exact hr (Path4.ext h1.right.left.symm h2.symm h1.right.right.symm)
        · simp
      · rw [Matrix.mul_assoc, mul_row_eq_zero (tl4Gen_zero_row_eq_zero r h2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Matrix.one_apply_ne hne, h0c, h2c, mul_col_eq_zero h0c, mul_col_eq_zero h2c,
    mul_col_eq_zero h2c, mul_col_eq_zero h2c, mul_col_eq_zero h0c, mul_col_eq_zero h2c,
    he1, he01, he21, he021, he1021, hq2, hq3, hq4]
  simp only [mul_zero, sub_zero, add_zero, zero_sub, ← Complex.ofReal_neg,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_pow]
  exact congrArg Complex.ofReal
    (lemma4_jw_23232_23P32_alg hq (E.pos B.v2) (E.pos B.v3) (E.pos B.vP) hd2 hd3)

/-- **Lemma 1.4, Eq. (1.13)** (`eq:fP323Q`):
`(f^{(4)})_{P323Q, P323Q} = (1 - q^2 + q^4 - q^6 + q^8) / (1 + q^4)^2`. -/
theorem lemma4_jw_P323Q (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1) :
    jw4Matrix E B.vP B.vQ B.pP323Q B.pP323Q =
      (((1 - q ^ 2 + q ^ 4 - q ^ 6 + q ^ 8) / (1 + q ^ 4) ^ 2 : ℝ) : ℂ) := by
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  have h1 := lemma1_dimensions B hq0 E hdim0 (r := E.dim B.vP / E.dim B.vQ)
    (by have := ne_of_gt (E.pos B.vQ); field_simp [this])
  rcases h1 with ⟨_, _, hd2, hd3, _, _, _, _⟩
  rcases qInt_values_complex hq with ⟨hq2, hq3, hq4, _, _, _⟩
  rw [jw4Matrix_apply_eq E hq]
  have h0r : ∀ x, tl4Gen G E.dim B.vP B.vQ 0 B.pP323Q x = 0 :=
    tl4Gen_zero_row_eq_zero B.pP323Q B.v2_ne_vP.symm
  have h0c : ∀ x, tl4Gen G E.dim B.vP B.vQ 0 x B.pP323Q = 0 :=
    tl4Gen_zero_col_eq_zero B.pP323Q B.v2_ne_vP.symm
  have h2r : ∀ x, tl4Gen G E.dim B.vP B.vQ 2 B.pP323Q x = 0 :=
    tl4Gen_two_row_eq_zero B.pP323Q B.v2_ne_vQ
  have h2c : ∀ x, tl4Gen G E.dim B.vP B.vQ 2 x B.pP323Q = 0 :=
    tl4Gen_two_col_eq_zero B.pP323Q B.v2_ne_vQ
  have h02 : (tl4Gen G E.dim B.vP B.vQ 0 * tl4Gen G E.dim B.vP B.vQ 2) = 0 := by
    ext x y; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp only [tl4Gen_zero_apply, tl4Gen_two_apply]
    split_ifs with h1' h2'
    · exfalso; exact B.vP_ne_vQ (h1'.left.trans (h1'.right.left.trans h2'.left))
    all_goals simp
  have h1021 : (tl4Gen G E.dim B.vP B.vQ 1 * tl4Gen G E.dim B.vP B.vQ 0 *
      tl4Gen G E.dim B.vP B.vQ 2 * tl4Gen G E.dim B.vP B.vQ 1) B.pP323Q B.pP323Q = 0 := by
    have : tl4Gen G E.dim B.vP B.vQ 1 * tl4Gen G E.dim B.vP B.vQ 0 *
        tl4Gen G E.dim B.vP B.vQ 2 * tl4Gen G E.dim B.vP B.vQ 1 = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (tl4Gen _ _ _ _ 0), h02,
        Matrix.zero_mul, Matrix.mul_zero]
    rw [this, Matrix.zero_apply]
  have he1 : tl4Gen G E.dim B.vP B.vQ 1 B.pP323Q B.pP323Q =
      ((E.dim B.v2 / E.dim B.v3 : ℝ) : ℂ) := by
    simp [tl4Gen_one_apply, BeginsLikeGamma.pP323Q, Real.sqrt_mul_self (le_of_lt (E.pos B.v2))]
  have h01 : (tl4Gen G E.dim B.vP B.vQ 0 * tl4Gen G E.dim B.vP B.vQ 1) B.pP323Q B.pP323Q = 0 :=
    mul_row_eq_zero h0r
  have h10 : (tl4Gen G E.dim B.vP B.vQ 1 * tl4Gen G E.dim B.vP B.vQ 0) B.pP323Q B.pP323Q = 0 :=
    mul_col_eq_zero h0c
  have h12 : (tl4Gen G E.dim B.vP B.vQ 1 * tl4Gen G E.dim B.vP B.vQ 2) B.pP323Q B.pP323Q = 0 :=
    mul_col_eq_zero h2c
  have h21 : (tl4Gen G E.dim B.vP B.vQ 2 * tl4Gen G E.dim B.vP B.vQ 1) B.pP323Q B.pP323Q = 0 :=
    mul_row_eq_zero h2r
  have h012 : (tl4Gen G E.dim B.vP B.vQ 0 * tl4Gen G E.dim B.vP B.vQ 1 *
      tl4Gen G E.dim B.vP B.vQ 2) B.pP323Q B.pP323Q = 0 :=
    mul_col_eq_zero h2c
  have h210 : (tl4Gen G E.dim B.vP B.vQ 2 * tl4Gen G E.dim B.vP B.vQ 1 *
      tl4Gen G E.dim B.vP B.vQ 0) B.pP323Q B.pP323Q = 0 :=
    mul_col_eq_zero h0c
  have h021 : (tl4Gen G E.dim B.vP B.vQ 0 * tl4Gen G E.dim B.vP B.vQ 2 *
      tl4Gen G E.dim B.vP B.vQ 1) B.pP323Q B.pP323Q = 0 := by
    rw [h02, Matrix.zero_mul, Matrix.zero_apply]
  have h102 : (tl4Gen G E.dim B.vP B.vQ 1 * tl4Gen G E.dim B.vP B.vQ 0 *
      tl4Gen G E.dim B.vP B.vQ 2) B.pP323Q B.pP323Q = 0 :=
    mul_col_eq_zero h2c
  rw [Matrix.one_apply_eq, h0r, h2r, h01, h10, h12, h21, h012, h210, h021, h102, h1021,
    h02, Matrix.zero_apply, he1, hq2, hq4, hd2, hd3]
  have h4r : q ^ 3 + q + q⁻¹ + q ^ (-3 : ℤ) ≠ 0 := by
    have := zpow_pos hqpos (-3 : ℤ); positivity
  have hden : (1 + q ^ 4) ^ 2 ≠ 0 := by positivity
  simp only [mul_zero, sub_zero, add_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_pow]
  apply congrArg Complex.ofReal
  simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (3 : ℤ) = (3 : ℕ) from rfl,
    zpow_natCast] at h4r ⊢
  field_simp [hq0, h4r, hden]
  ring

end Lemma4

section Lemma5

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- The quadratic identity Eq. (0.1) (`eq:S2`) restricted to the `(a, b)` matrix block `ℳ_{a, b}`:
`S_{a, b} ^ 2 = (1 - r) • S_{a, b} + r • (f^{(4)})_{a, b}`. -/
@[expose] def SatisfiesS2Block {δ : ℝ} (E : PositiveEigenvector G δ) (r : ℝ) (S : GPA4 G)
    (a b : V) : Prop :=
  S.toMatrix a b * S.toMatrix a b =
    ((1 - r : ℝ) : ℂ) • S.toMatrix a b + (r : ℂ) • jw4Matrix E a b

/-- **Lemma 1.5** (`lem:0123P`) of arXiv:1302.5148v2:
`S_{0123P, 0123P} = 1` or `S_{0123P, 0123P} = -r`. -/
theorem lemma5_S_0123P (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) {S : GPA4 G}
    (hS2 : SatisfiesS2Block E r S B.v0 B.vP) :
    S (Loop8.ofPath4 B.p0123P B.p0123P) = 1 ∨
    S (Loop8.ofPath4 B.p0123P B.p0123P) = -(r : ℂ) := by
  have hentry := congrArg (fun M ↦ M B.p0123P B.p0123P) hS2
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    B.sum_path4_0P, GPA4.toMatrix_apply, lemma4_jw_0123P B hq E, mul_one] at hentry
  set κ : ℂ := S (Loop8.ofPath4 B.p0123P B.p0123P)
  have hfac : (κ - 1) * (κ + (r : ℂ)) = 0 := by
    push_cast at hentry
    linear_combination hentry
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

end Lemma5

end Papers.arxiv_1302_5148

