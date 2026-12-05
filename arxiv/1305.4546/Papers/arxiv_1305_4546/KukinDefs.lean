module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqun Chen, Yu Li, Qingyan Tang,
   "Gr\"obner-Shirshov bases for some Lie algebras", arXiv:1305.4546,
   https://arxiv.org/abs/1305.4546. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.LyndonShirshov.FreeBasis
public import PaperLib.Algebra.Lie.LyndonShirshov.LieContexts
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Computability.Reduce

import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Kukin's Construction: Definitions, Left-Normed Bracketings, and Monicity

Definitions, word embeddings, left-normed bracketings, leading-word bounds, and monicity of the
Gröbner–Shirshov basis candidate `S₁` for Kukin's Lie algebra `A_P` from Section 3 of Yuqun Chen,
Yu Li, and Qingyan Tang, "Gr\"obner-Shirshov bases for some Lie algebras" (`arXiv:1305.4546`).

## Main declarations

- `KukinGen`, `kukinGenEquivFin5`, `embedBool`, `embedHatBool`, `embedWord`,
  `isALSW_z_mul_embedWord`, `isALSW_hat_mul_z_mul_embedWord`.
- `leftNormed`, `leftNormed_mem_lieIdeal`, `toMonoidAlgebra_leftNormed_z_ne_zero`,
  `isMonicPoly_toMonoidAlgebra_leftNormed_z`, `leadingWord_toMonoidAlgebra_leftNormed_z`,
  `coeff_toMonoidAlgebra_leftNormed_z_self`, `length_eq_of_mem_support_leftNormed_z`,
  `toDegLex_le_of_mem_support_leftNormed_z`, `mem_support_leftNormed_z_le_z`.
- `kukinMonoidRels`, `kukinRel1`, `kukinRel2`, `kukinRel3`, `kukinRelSet`, `KukinLieAlgebra`,
  `kukinRel3Prime`, `kukinGSBSet`, `isLieMonicSet_kukinGSBSet`.

## Source correspondence

`main.tex`, Section 3 (lines 277–311).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1305_4546

open FreeLieAlgebra (toMonoidAlgebra)
open MonoidAlgebra (IsMonicPoly leadingWord leadingCoeff)
open FreeMonoid (IsALSW toDegLex ofDegLex toShirshovLex)

/-! ### Generators, order, and word embeddings -/

section Generators

/-- The five Lie algebra generators of Kukin's construction, ordered `y < x < z < yHat < xHat`. -/
inductive KukinGen : Type
  | y | x | z | yHat | xHat
  deriving DecidableEq, Repr

/-- Explicit bijection from `KukinGen` to `Fin 5` realizing `y < x < z < yHat < xHat`. -/
@[expose] def kukinGenEquivFin5 : KukinGen ≃ Fin 5 where
  toFun
    | .y => 0 | .x => 1 | .z => 2 | .yHat => 3 | .xHat => 4
  invFun i := match i.1, i.2 with
    | 0, _ => .y | 1, _ => .x | 2, _ => .z | 3, _ => .yHat | 4, _ => .xHat
  left_inv a := by cases a <;> rfl
  right_inv := by rintro ⟨k, hk⟩; interval_cases k <;> rfl

instance instFintypeKukinGen : Fintype KukinGen := Fintype.ofEquiv (Fin 5) kukinGenEquivFin5.symm
instance instLinearOrderKukinGen : LinearOrder KukinGen :=
  LinearOrder.lift' kukinGenEquivFin5 kukinGenEquivFin5.injective
instance instWellFoundedLTKukinGen : WellFoundedLT KukinGen :=
  ⟨(InvImage.wf kukinGenEquivFin5 wellFounded_lt).apply⟩
instance instPrimcodableKukinGen : Primcodable KukinGen :=
  Primcodable.ofEquiv (Fin 5) kukinGenEquivFin5

lemma kukinGen_y_lt_x : KukinGen.y < KukinGen.x := by decide
lemma kukinGen_x_lt_z : KukinGen.x < KukinGen.z := by decide
lemma kukinGen_z_lt_yHat : KukinGen.z < KukinGen.yHat := by decide
lemma kukinGen_yHat_lt_xHat : KukinGen.yHat < KukinGen.xHat := by decide

/-- Embedding of semigroup letters `Bool` (`false ↦ y`, `true ↦ x`) into `KukinGen`. -/
@[expose] def embedBool : Bool → KukinGen | false => .y | true => .x

/-- Embedding of hatted semigroup letters `Bool` (`false ↦ yHat`, `true ↦ xHat`) into `KukinGen`.
-/
@[expose] def embedHatBool : Bool → KukinGen | false => .yHat | true => .xHat

/-- Word homomorphism embedding `{y, x}^*` (`FreeMonoid Bool`) into `FreeMonoid KukinGen`. -/
@[expose] def embedWord : FreeMonoid Bool →* FreeMonoid KukinGen := FreeMonoid.map embedBool

lemma embedBool_def (b : Bool) : embedBool b = bif b then .x else .y := by cases b <;> rfl
lemma embedHatBool_def (b : Bool) : embedHatBool b = bif b then .xHat else .yHat := by
  cases b <;> rfl
lemma embedWord_def : embedWord = FreeMonoid.map embedBool := rfl

@[simp] lemma embedBool_false : embedBool false = .y := rfl
@[simp] lemma embedBool_true : embedBool true = .x := rfl
@[simp] lemma embedHatBool_false : embedHatBool false = .yHat := rfl
@[simp] lemma embedHatBool_true : embedHatBool true = .xHat := rfl

lemma embedBool_injective : Function.Injective embedBool := by decide
lemma embedBool_strictMono : StrictMono embedBool := by decide
lemma embedHatBool_injective : Function.Injective embedHatBool := by decide
lemma embedBool_lt_z (b : Bool) : embedBool b < .z := by cases b <;> decide
lemma z_lt_embedHatBool (b : Bool) : .z < embedHatBool b := by cases b <;> decide
lemma embedBool_lt_embedHatBool (b c : Bool) : embedBool b < embedHatBool c :=
  (embedBool_lt_z b).trans (z_lt_embedHatBool c)
lemma embedBool_ne_z (b : Bool) : embedBool b ≠ .z := (embedBool_lt_z b).ne
lemma z_ne_embedHatBool (c : Bool) : KukinGen.z ≠ embedHatBool c := (z_lt_embedHatBool c).ne

@[simp] lemma embedWord_one : embedWord 1 = 1 := map_one embedWord
@[simp] lemma embedWord_of (b : Bool) : embedWord (FreeMonoid.of b) = FreeMonoid.of (embedBool b) :=
  FreeMonoid.map_of embedBool b
@[simp] lemma embedWord_mul (u v : FreeMonoid Bool) :
    embedWord (u * v) = embedWord u * embedWord v := map_mul embedWord u v
@[simp] lemma embedWord_ofList (l : List Bool) :
    embedWord (FreeMonoid.ofList l) = FreeMonoid.ofList (l.map embedBool) := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [FreeMonoid.ofList_cons, embedWord_mul, embedWord_of, ih, List.map_cons,
      ← FreeMonoid.ofList_cons]
@[simp] lemma toList_embedWord (u : FreeMonoid Bool) :
    (embedWord u).toList = u.toList.map embedBool := by
  simpa using congrArg FreeMonoid.toList (embedWord_ofList u.toList)

lemma embedWord_injective : Function.Injective embedWord := fun u v huv ↦ by
  have hl := congrArg FreeMonoid.toList huv
  rw [toList_embedWord, toList_embedWord] at hl
  exact FreeMonoid.ext ((List.map_injective_iff.mpr embedBool_injective) hl)

@[simp] lemma embedWord_eq_iff {u v : FreeMonoid Bool} : embedWord u = embedWord v ↔ u = v :=
  embedWord_injective.eq_iff

lemma mem_toList_embedWord {u : FreeMonoid Bool} {a : KukinGen}
    (ha : a ∈ (embedWord u).toList) : ∃ b : Bool, a = embedBool b := by
  rw [toList_embedWord, List.mem_map] at ha; rcases ha with ⟨b, _, rfl⟩; exact ⟨b, rfl⟩

lemma lt_z_of_mem_toList_embedWord {u : FreeMonoid Bool} {a : KukinGen}
    (ha : a ∈ (embedWord u).toList) : a < .z :=
  let ⟨b, hb⟩ := mem_toList_embedWord ha; hb ▸ embedBool_lt_z b

lemma lt_embedHatBool_of_mem_toList_z_mul_embedWord (c : Bool) (u : FreeMonoid Bool)
    {a : KukinGen} (ha : a ∈ (FreeMonoid.of KukinGen.z * embedWord u).toList) :
    a < embedHatBool c := by
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact z_lt_embedHatBool c
  · exact (lt_z_of_mem_toList_embedWord ha).trans (z_lt_embedHatBool c)

private lemma list_lex_cons_iff {α : Type*} [LT α] {a b : α} {as bs : List α} :
    List.Lex (· < ·) (a :: as) (b :: bs) ↔ a < b ∨ a = b ∧ List.Lex (· < ·) as bs :=
  ⟨fun h ↦ by cases h with | rel hab => exact Or.inl hab | cons h' => exact Or.inr ⟨rfl, h'⟩,
    fun h ↦ h.elim List.Lex.rel fun ⟨heq, h'⟩ ↦ heq ▸ List.Lex.cons h'⟩

private lemma list_lex_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) :
    ∀ {l₁ l₂ : List α}, List.Lex (· < ·) (l₁.map f) (l₂.map f) ↔ List.Lex (· < ·) l₁ l₂
  | [], [] | [], _ :: _ | _ :: _, [] => by simp
  | _ :: _, _ :: _ => by
    simp only [List.map_cons, list_lex_cons_iff, hf.lt_iff_lt, hf.injective.eq_iff,
      list_lex_map_strictMono hf]

lemma toDegLex_embedWord_lt_iff {u v : FreeMonoid Bool} :
    toDegLex (embedWord u) < toDegLex (embedWord v) ↔ toDegLex u < toDegLex v := by
  simp only [FreeMonoid.DegLex.lt_iff, FreeMonoid.ofDegLex_toDegLex, toList_embedWord,
    List.length_map, list_lex_map_strictMono embedBool_strictMono]

lemma toDegLex_z_mul_embedWord_lt_iff {u v : FreeMonoid Bool} :
    toDegLex (FreeMonoid.of KukinGen.z * embedWord u) <
        toDegLex (FreeMonoid.of KukinGen.z * embedWord v) ↔
      toDegLex u < toDegLex v := by
  constructor
  · intro h
    have h1 : toDegLex (FreeMonoid.of KukinGen.z) * toDegLex (embedWord u) <
        toDegLex (FreeMonoid.of KukinGen.z) * toDegLex (embedWord v) := by
      simpa only [map_mul] using h
    by_contra! hle; rcases hle.eq_or_lt with heq | hlt
    · obtain rfl : v = u := toDegLex.injective heq; exact lt_irrefl _ h1
    · exact lt_asymm h1 (FreeMonoid.DegLex.mul_lt_mul_left (toDegLex_embedWord_lt_iff.mpr hlt) _)
  · intro h
    simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_left
      (toDegLex_embedWord_lt_iff.mpr h) (toDegLex (FreeMonoid.of KukinGen.z))

private lemma isALSW_of_mul_of_forall_lt {X : Type*} [LinearOrder X] (a : X) {t : FreeMonoid X}
    (ht : ∀ c ∈ t.toList, c < a) : IsALSW (FreeMonoid.of a * t) := by
  refine FreeMonoid.isALSW_iff_lt_suffix.mpr ⟨FreeMonoid.mul_ne_one_left (FreeMonoid.of_ne_one a),
    fun p s hp hs hsplit ↦ ?_⟩
  have hlp := FreeMonoid.ne_one_iff_length_pos.mp hp
  have hls := FreeMonoid.ne_one_iff_length_pos.mp hs
  obtain ⟨b, t', rfl⟩ : ∃ b t', s = FreeMonoid.of b * t' := by
    cases hsl : s.toList with
    | nil => simp [hsl] at hls
    | cons b bs => exact ⟨b, FreeMonoid.ofList bs, FreeMonoid.ext (by simp [hsl])⟩
  have hpt : p.toList ++ (b :: t'.toList) = a :: t.toList := by
    simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hsplit.symm
  cases hpl : p.toList with
  | nil => simp [hpl] at hlp
  | cons x xs =>
    rw [hpl, List.cons_append, List.cons.injEq] at hpt
    exact FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff.mpr (Or.inl (ht b (by
      rw [← hpt.2]; exact List.mem_append_right xs List.mem_cons_self)))

lemma isALSW_z_mul_embedWord (u : FreeMonoid Bool) :
    IsALSW (FreeMonoid.of KukinGen.z * embedWord u) :=
  isALSW_of_mul_of_forall_lt .z fun _ ha ↦ lt_z_of_mem_toList_embedWord ha

lemma isALSW_hat_mul_z_mul_embedWord (c : Bool) (u : FreeMonoid Bool) :
    IsALSW (FreeMonoid.of (embedHatBool c) * (FreeMonoid.of KukinGen.z * embedWord u)) :=
  isALSW_of_mul_of_forall_lt (embedHatBool c) fun _ ha ↦
    lt_embedHatBool_of_mem_toList_z_mul_embedWord c u ha

lemma freeMonoid_mulRecOnRight {α : Type*} {motive : FreeMonoid α → Prop}
    (one : motive 1) (mul_of : ∀ p a, motive p → motive (p * FreeMonoid.of a))
    (p : FreeMonoid α) : motive p := by
  rw [← FreeMonoid.ofList_toList p]
  induction p.toList using List.reverseRecOn with
  | nil => exact one
  | append_singleton _ a ih =>
    rw [FreeMonoid.ofList_append, FreeMonoid.ofList_singleton]; exact mul_of _ a ih

private def kukinToBool : KukinGen → Bool | .x => true | _ => false

private lemma embedWord_eq_of_subset {u : FreeMonoid Bool} {b : FreeMonoid KukinGen}
    (hb : ∀ a ∈ b.toList, a ∈ (embedWord u).toList) : ∃ e : FreeMonoid Bool, b = embedWord e := by
  refine ⟨FreeMonoid.ofList (b.toList.map kukinToBool), FreeMonoid.ext ?_⟩
  rw [toList_embedWord, FreeMonoid.toList_ofList, List.map_map]
  symm
  rw [List.map_congr_left (fun a ha ↦ ?_), List.map_id]
  obtain ⟨r, rfl⟩ := mem_toList_embedWord (hb a ha); cases r <;> rfl

lemma split_z_embedWord {u₁ u₂ : FreeMonoid Bool} {a b : FreeMonoid KukinGen}
    (h : FreeMonoid.of KukinGen.z * embedWord u₁ =
      a * (FreeMonoid.of KukinGen.z * embedWord u₂) * b) :
    a = 1 ∧ ∃ e : FreeMonoid Bool, b = embedWord e ∧ u₁ = u₂ * e := by
  have ha1 : a = 1 := by
    by_contra ha_ne; have ha_pos := FreeMonoid.ne_one_iff_length_pos.mp ha_ne
    cases hal : a.toList with
    | nil => simp [hal] at ha_pos
    | cons a₀ as =>
      have hl := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, hal, List.cons_append,
        List.nil_append, List.append_assoc, List.cons.injEq] at hl
      exact lt_irrefl KukinGen.z (lt_z_of_mem_toList_embedWord (by
        rw [hl.2]; exact List.mem_append_right _ List.mem_cons_self))
  subst ha1; rw [one_mul, mul_assoc] at h
  have htail := mul_left_cancel h
  obtain ⟨e, rfl⟩ := embedWord_eq_of_subset fun g hg ↦ by
    rw [htail, FreeMonoid.toList_mul, List.mem_append]; exact Or.inr hg
  rw [← embedWord_mul, embedWord_eq_iff] at htail
  exact ⟨rfl, e, rfl, htail⟩

end Generators

/-! ### Left-normed bracketing and leading words -/

section LeftNormed

/-- Left-normed Lie bracketing `⌊p u⌋` obtained by folding `u : FreeMonoid Bool` from left to
right against `FreeLieAlgebra.of K (embedBool b)`. -/
@[expose] noncomputable def leftNormed (K : Type*) [CommRing K]
    (p : FreeLieAlgebra K KukinGen) (u : FreeMonoid Bool) : FreeLieAlgebra K KukinGen :=
  u.toList.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedBool b)⁆) p

lemma leftNormed_def (K : Type*) [CommRing K]
    (p : FreeLieAlgebra K KukinGen) (u : FreeMonoid Bool) :
    leftNormed K p u =
      u.toList.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedBool b)⁆) p := rfl
@[simp] lemma leftNormed_one (K : Type*) [CommRing K] (p : FreeLieAlgebra K KukinGen) :
    leftNormed K p 1 = p := rfl
@[simp] lemma leftNormed_of (K : Type*) [CommRing K] (p : FreeLieAlgebra K KukinGen) (b : Bool) :
    leftNormed K p (FreeMonoid.of b) = ⁅p, FreeLieAlgebra.of K (embedBool b)⁆ := rfl
@[simp] lemma leftNormed_mul (K : Type*) [CommRing K]
    (p : FreeLieAlgebra K KukinGen) (u v : FreeMonoid Bool) :
    leftNormed K p (u * v) = leftNormed K (leftNormed K p u) v := by
  simp only [leftNormed_def, FreeMonoid.toList_mul, List.foldl_append]

@[simp] lemma leftNormed_zero (K : Type*) [CommRing K] (u : FreeMonoid Bool) :
    leftNormed K 0 u = 0 := by
  suffices ∀ l : List Bool,
      l.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedBool b)⁆)
        (0 : FreeLieAlgebra K KukinGen) = 0 from this u.toList
  intro l; induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons, zero_lie]; exact ih

lemma leftNormed_add (K : Type*) [CommRing K]
    (p q : FreeLieAlgebra K KukinGen) (u : FreeMonoid Bool) :
    leftNormed K (p + q) u = leftNormed K p u + leftNormed K q u := by
  suffices ∀ (l : List Bool) (a b : FreeLieAlgebra K KukinGen),
      l.foldl (fun acc c ↦ ⁅acc, FreeLieAlgebra.of K (embedBool c)⁆) (a + b) =
        l.foldl (fun acc c ↦ ⁅acc, FreeLieAlgebra.of K (embedBool c)⁆) a +
          l.foldl (fun acc c ↦ ⁅acc, FreeLieAlgebra.of K (embedBool c)⁆) b from this u.toList p q
  intro l; induction l with
  | nil => intro _ _; rfl
  | cons _ _ ih => intro _ _; simp only [List.foldl_cons, add_lie]; exact ih _ _

lemma leftNormed_smul (K : Type*) [CommRing K]
    (c : K) (p : FreeLieAlgebra K KukinGen) (u : FreeMonoid Bool) :
    leftNormed K (c • p) u = c • leftNormed K p u := by
  suffices ∀ (l : List Bool) (a : FreeLieAlgebra K KukinGen),
      l.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedBool b)⁆) (c • a) =
        c • l.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedBool b)⁆) a from this u.toList p
  intro l; induction l with
  | nil => intro _; rfl
  | cons _ _ ih => intro _; simp only [List.foldl_cons, smul_lie]; exact ih _

lemma leftNormed_neg (K : Type*) [CommRing K]
    (p : FreeLieAlgebra K KukinGen) (u : FreeMonoid Bool) :
    leftNormed K (-p) u = -leftNormed K p u := by simpa using leftNormed_smul K (-1) p u

lemma leftNormed_sub (K : Type*) [CommRing K]
    (p q : FreeLieAlgebra K KukinGen) (u : FreeMonoid Bool) :
    leftNormed K (p - q) u = leftNormed K p u - leftNormed K q u := by
  rw [sub_eq_add_neg, leftNormed_add, leftNormed_neg, ← sub_eq_add_neg]

theorem leftNormed_mem_lieIdeal {K : Type*} [CommRing K]
    (I : LieIdeal K (FreeLieAlgebra K KukinGen)) {p : FreeLieAlgebra K KukinGen}
    (hp : p ∈ I) (u : FreeMonoid Bool) : leftNormed K p u ∈ I := by
  suffices ∀ (l : List Bool) {a : FreeLieAlgebra K KukinGen}, a ∈ I →
      l.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedBool b)⁆) a ∈ I from this u.toList hp
  intro l; induction l with
  | nil => intro _ ha; exact ha
  | cons _ _ ih =>
    intro _ ha; simp only [List.foldl_cons]
    exact ih (by rw [← lie_skew]; exact I.neg_mem (I.lie_mem ha))

private def leftNormedMagma (t : FreeMagma KukinGen) : List Bool → FreeMagma KukinGen
  | [] => t
  | b :: bs => leftNormedMagma (t * FreeMagma.of (embedBool b)) bs

private lemma yield_leftNormedMagma (t : FreeMagma KukinGen) :
    ∀ l : List Bool, (leftNormedMagma t l).yield = t.yield * embedWord (FreeMonoid.ofList l)
  | [] => by simp [leftNormedMagma]
  | b :: bs => by
    rw [leftNormedMagma, yield_leftNormedMagma (t * FreeMagma.of (embedBool b)) bs,
      FreeMagma.yield_mul, FreeMagma.yield_of, FreeMonoid.ofList_cons, embedWord_mul,
      embedWord_of, mul_assoc]

private lemma word_leftNormedMagma (K : Type*) [CommRing K] (t : FreeMagma KukinGen) :
    ∀ l : List Bool, TauCeti.FreeLieAlgebra.word K (leftNormedMagma t l) =
      l.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedBool b)⁆)
        (TauCeti.FreeLieAlgebra.word K t)
  | [] => rfl
  | b :: bs => by
    rw [leftNormedMagma, word_leftNormedMagma K (t * FreeMagma.of (embedBool b)) bs,
      TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of, List.foldl_cons]

private lemma isLexDescending_leftNormedMagma {head : KukinGen}
    (hhead : ∀ b : Bool, embedBool b < head) :
    ∀ (l : List Bool) (t : FreeMagma KukinGen) (pref : FreeMonoid KukinGen),
      t.IsLexDescending → t.yield = FreeMonoid.of head * pref →
      (leftNormedMagma t l).IsLexDescending
  | [], _, _, ht, _ => ht
  | b :: bs, t, pref, ht, hy => by
    refine isLexDescending_leftNormedMagma hhead bs (t * FreeMagma.of (embedBool b))
      (pref * FreeMonoid.of (embedBool b)) ?_
      (by rw [FreeMagma.yield_mul, FreeMagma.yield_of, hy, mul_assoc])
    rw [FreeMagma.isLexDescending_mul]
    refine ⟨ht, trivial, ht.isALSW, FreeMonoid.isALSW_of _, ?_⟩
    rw [hy, FreeMagma.yield_of]
    simpa only [mul_one] using FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff
      (u := 1) (v := pref).mpr (Or.inl (hhead b))

private lemma mem_yield_of_mem_support_word (K : Type*) [CommRing K] {X : Type*}
    (t : FreeMagma X) {w : FreeMonoid X}
    (hw : w ∈ (toMonoidAlgebra K (TauCeti.FreeLieAlgebra.word K t)).coeff.support)
    {a : X} (ha : a ∈ w.toList) : a ∈ t.yield.toList := by
  classical
  induction t using FreeMagma.recOnMul generalizing w with
  | ih1 x =>
    rw [TauCeti.FreeLieAlgebra.word_of, FreeLieAlgebra.toMonoidAlgebra_of] at hw
    simpa [Finset.mem_singleton.mp (Finsupp.support_single_subset hw)] using ha
  | ih2 l r ihl ihr =>
    rw [TauCeti.FreeLieAlgebra.word_mul, FreeLieAlgebra.toMonoidAlgebra_lie] at hw
    rw [FreeMagma.yield_mul, FreeMonoid.toList_mul, List.mem_append]
    rcases Finset.mem_union.mp (Finsupp.support_sub hw) with hw1 | hw2
    · obtain ⟨u, hu, v, hv, rfl⟩ :=
        Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hw1)
      rw [FreeMonoid.toList_mul, List.mem_append] at ha
      exact ha.elim (fun h ↦ Or.inl (ihl hu h)) (fun h ↦ Or.inr (ihr hv h))
    · obtain ⟨v, hv, u, hu, rfl⟩ :=
        Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hw2)
      rw [FreeMonoid.toList_mul, List.mem_append] at ha
      exact ha.elim (fun h ↦ Or.inr (ihr hv h)) (fun h ↦ Or.inl (ihl hu h))

section DegLexLeadingWords

open scoped FreeMonoid.DegLex

private lemma isLexDescending_leftNormed_z (u : FreeMonoid Bool) :
    (leftNormedMagma (FreeMagma.of KukinGen.z) u.toList).IsLexDescending :=
  isLexDescending_leftNormedMagma embedBool_lt_z u.toList (FreeMagma.of KukinGen.z) 1 trivial
    (by simp)

private lemma word_leftNormed_z (K : Type*) [CommRing K] (u : FreeMonoid Bool) :
    TauCeti.FreeLieAlgebra.word K (leftNormedMagma (FreeMagma.of KukinGen.z) u.toList) =
      leftNormed K (FreeLieAlgebra.of K KukinGen.z) u := by
  rw [word_leftNormedMagma, TauCeti.FreeLieAlgebra.word_of, leftNormed_def]

private lemma yield_leftNormed_z (u : FreeMonoid Bool) :
    (leftNormedMagma (FreeMagma.of KukinGen.z) u.toList).yield =
      FreeMonoid.of KukinGen.z * embedWord u := by
  rw [yield_leftNormedMagma, FreeMagma.yield_of, FreeMonoid.ofList_toList]

theorem toMonoidAlgebra_leftNormed_z_ne_zero (K : Type*) [CommRing K] [Nontrivial K]
    (u : FreeMonoid Bool) :
    toMonoidAlgebra K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u) ≠ 0 := by
  rw [← word_leftNormed_z]
  exact FreeLieAlgebra.toMonoidAlgebra_word_ne_zero (R := K) (isLexDescending_leftNormed_z u)

theorem isMonicPoly_toMonoidAlgebra_leftNormed_z (K : Type*) [CommRing K] [Nontrivial K]
    (u : FreeMonoid Bool) :
    IsMonicPoly (toMonoidAlgebra K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u)) := by
  rw [← word_leftNormed_z]
  exact FreeLieAlgebra.isMonicPoly_toMonoidAlgebra_word (R := K) (isLexDescending_leftNormed_z u)

theorem leadingWord_toMonoidAlgebra_leftNormed_z (K : Type*) [CommRing K] [Nontrivial K]
    (u : FreeMonoid Bool)
    (hne : toMonoidAlgebra K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u) ≠ 0 :=
      toMonoidAlgebra_leftNormed_z_ne_zero K u) :
    leadingWord (toMonoidAlgebra K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u)) hne =
      FreeMonoid.of KukinGen.z * embedWord u := by
  have hne' : toMonoidAlgebra K (TauCeti.FreeLieAlgebra.word K
      (leftNormedMagma (FreeMagma.of KukinGen.z) u.toList)) ≠ 0 := by rwa [word_leftNormed_z]
  simpa only [word_leftNormed_z, yield_leftNormed_z] using
    FreeLieAlgebra.leadingWord_toMonoidAlgebra_word (R := K) (isLexDescending_leftNormed_z u) hne'

theorem coeff_toMonoidAlgebra_leftNormed_z_self (K : Type*) [CommRing K] (u : FreeMonoid Bool) :
    (toMonoidAlgebra K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u)).coeff
        (FreeMonoid.of KukinGen.z * embedWord u) = 1 := by
  rw [← word_leftNormed_z, ← yield_leftNormed_z]
  exact FreeLieAlgebra.coeff_toMonoidAlgebra_word_self K (isLexDescending_leftNormed_z u)

theorem length_eq_of_mem_support_leftNormed_z (K : Type*) [CommRing K] (u : FreeMonoid Bool)
    {w : FreeMonoid KukinGen}
    (hw : w ∈ (toMonoidAlgebra K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u)).coeff.support) :
    w.toList.length = u.toList.length + 1 := by
  rw [← word_leftNormed_z] at hw
  have hlen := FreeLieAlgebra.length_eq_of_mem_support_toMonoidAlgebra_word K _ hw
  rw [yield_leftNormed_z] at hlen; simpa [FreeMonoid.toList_mul, Nat.add_comm] using hlen

theorem toDegLex_le_of_mem_support_leftNormed_z (K : Type*) [CommRing K] (u : FreeMonoid Bool)
    {w : FreeMonoid KukinGen}
    (hw : w ∈ (toMonoidAlgebra K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u)).coeff.support) :
    toDegLex w ≤ toDegLex (FreeMonoid.of KukinGen.z * embedWord u) := by
  rw [← word_leftNormed_z] at hw
  simpa only [yield_leftNormed_z] using
    FreeLieAlgebra.toDegLex_le_of_mem_support_toMonoidAlgebra_word K
      (isLexDescending_leftNormed_z u) hw

theorem mem_support_leftNormed_z_le_z (K : Type*) [CommRing K] (u : FreeMonoid Bool)
    {w : FreeMonoid KukinGen}
    (hw : w ∈ (toMonoidAlgebra K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u)).coeff.support)
    {a : KukinGen} (ha : a ∈ w.toList) : a = .y ∨ a = .x ∨ a = .z := by
  rw [← word_leftNormed_z] at hw
  have ha' := mem_yield_of_mem_support_word K _ hw ha
  rw [yield_leftNormed_z, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.mem_cons] at ha'
  rcases ha' with rfl | ha''
  · exact Or.inr (Or.inr rfl)
  · obtain ⟨b, rfl⟩ := mem_toList_embedWord ha''; cases b <;> simp

end DegLexLeadingWords

end LeftNormed

/-! ### Kukin semigroup presentation, Lie algebra `A_P`, and GSB candidate `S₁` -/

section PresentationAndGSB

open scoped FreeMonoid.DegLex

/-- The semigroup defining relations `{(relU i, relV i) | i : I}` on `FreeMonoid Bool`. -/
@[expose] def kukinMonoidRels {I : Type*} (relU relV : I → FreeMonoid Bool) :
    FreeMonoid Bool → FreeMonoid Bool → Prop := fun a b ↦ ∃ i : I, a = relU i ∧ b = relV i

lemma kukinMonoidRels_def {I : Type*} (relU relV : I → FreeMonoid Bool) :
    kukinMonoidRels relU relV = fun a b ↦ ∃ i : I, a = relU i ∧ b = relV i := rfl
@[simp, grind =] lemma kukinMonoidRels_iff {I : Type*} {relU relV : I → FreeMonoid Bool}
    {a b : FreeMonoid Bool} :
    kukinMonoidRels relU relV a b ↔ ∃ i : I, a = relU i ∧ b = relV i := Iff.rfl

/-- Type-`(1)` defining relations `[xHat, x], [xHat, y], [yHat, x], [yHat, y]`. -/
@[expose] noncomputable def kukinRel1 (K : Type*) [CommRing K] : Set (FreeLieAlgebra K KukinGen) :=
  { p | ∃ c b : Bool,
    p = ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool b)⁆ }

lemma kukinRel1_def (K : Type*) [CommRing K] : kukinRel1 K = { p | ∃ c b : Bool,
    p = ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool b)⁆ } := rfl
@[simp, grind =] lemma mem_kukinRel1_iff {K : Type*} [CommRing K] {p : FreeLieAlgebra K KukinGen} :
    p ∈ kukinRel1 K ↔ ∃ c b : Bool,
      p = ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool b)⁆ := Iff.rfl

/-- Type-`(2)` defining relations `[xHat, z] + [z, x]` and `[yHat, z] + [z, y]`. -/
@[expose] noncomputable def kukinRel2 (K : Type*) [CommRing K] : Set (FreeLieAlgebra K KukinGen) :=
  { p | ∃ c : Bool, p = ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K KukinGen.z⁆ +
    ⁅FreeLieAlgebra.of K KukinGen.z, FreeLieAlgebra.of K (embedBool c)⁆ }

lemma kukinRel2_def (K : Type*) [CommRing K] : kukinRel2 K = { p | ∃ c : Bool,
    p = ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K KukinGen.z⁆ +
      ⁅FreeLieAlgebra.of K KukinGen.z, FreeLieAlgebra.of K (embedBool c)⁆ } := rfl
@[simp, grind =] lemma mem_kukinRel2_iff {K : Type*} [CommRing K] {p : FreeLieAlgebra K KukinGen} :
    p ∈ kukinRel2 K ↔ ∃ c : Bool,
      p = ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K KukinGen.z⁆ +
        ⁅FreeLieAlgebra.of K KukinGen.z, FreeLieAlgebra.of K (embedBool c)⁆ := Iff.rfl

/-- Type-`(3)` defining relations `⌊z u_i⌋ - ⌊z v_i⌋` for `i : I`. -/
@[expose] noncomputable def kukinRel3 (K : Type*) [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) : Set (FreeLieAlgebra K KukinGen) :=
  { p | ∃ i : I, p = leftNormed K (FreeLieAlgebra.of K KukinGen.z) (relU i) -
    leftNormed K (FreeLieAlgebra.of K KukinGen.z) (relV i) }

lemma kukinRel3_def (K : Type*) [CommRing K] {I : Type*} (relU relV : I → FreeMonoid Bool) :
    kukinRel3 K relU relV = { p | ∃ i : I,
      p = leftNormed K (FreeLieAlgebra.of K KukinGen.z) (relU i) -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) (relV i) } := rfl
@[simp, grind =] lemma mem_kukinRel3_iff {K : Type*} [CommRing K] {I : Type*}
    {relU relV : I → FreeMonoid Bool} {p : FreeLieAlgebra K KukinGen} :
    p ∈ kukinRel3 K relU relV ↔ ∃ i : I,
      p = leftNormed K (FreeLieAlgebra.of K KukinGen.z) (relU i) -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) (relV i) := Iff.rfl

/-- Full defining relation set `S = (1) ∪ (2) ∪ (3)` for Kukin's Lie algebra `A_P`. -/
@[expose] noncomputable def kukinRelSet (K : Type*) [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) : Set (FreeLieAlgebra K KukinGen) :=
  kukinRel1 K ∪ kukinRel2 K ∪ kukinRel3 K relU relV

lemma kukinRelSet_def (K : Type*) [CommRing K] {I : Type*} (relU relV : I → FreeMonoid Bool) :
    kukinRelSet K relU relV = kukinRel1 K ∪ kukinRel2 K ∪ kukinRel3 K relU relV := rfl
@[simp, grind =] lemma mem_kukinRelSet_iff {K : Type*} [CommRing K] {I : Type*}
    {relU relV : I → FreeMonoid Bool} {p : FreeLieAlgebra K KukinGen} :
    p ∈ kukinRelSet K relU relV ↔
      p ∈ kukinRel1 K ∨ p ∈ kukinRel2 K ∨ p ∈ kukinRel3 K relU relV := by
  simp only [kukinRelSet_def, Set.mem_union, or_assoc]

/-- Kukin's Lie algebra `A_P = Lie(x, xHat, y, yHat, z | S)` associated with the semigroup
presentation `P = sgp⟨x, y | u_i = v_i, i ∈ I⟩`. -/
abbrev KukinLieAlgebra (K : Type*) [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) : Type _ :=
  FreeLieAlgebra K KukinGen ⧸
    LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)

/-- Expanded type-`(3)'` relations `⌊z u⌋ - ⌊z v⌋` for `(u, v) ∈ conGen (kukinMonoidRels)` with
`v < u` in the `DegLex` order on `FreeMonoid Bool`. -/
@[expose] noncomputable def kukinRel3Prime (K : Type*) [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) : Set (FreeLieAlgebra K KukinGen) :=
  { p | ∃ u v : FreeMonoid Bool, conGen (kukinMonoidRels relU relV) u v ∧ toDegLex v < toDegLex u ∧
    p = leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
      leftNormed K (FreeLieAlgebra.of K KukinGen.z) v }

lemma kukinRel3Prime_def (K : Type*) [CommRing K] {I : Type*} (relU relV : I → FreeMonoid Bool) :
    kukinRel3Prime K relU relV = { p | ∃ u v : FreeMonoid Bool,
      conGen (kukinMonoidRels relU relV) u v ∧ toDegLex v < toDegLex u ∧
        p = leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
          leftNormed K (FreeLieAlgebra.of K KukinGen.z) v } := rfl
@[simp, grind =] lemma mem_kukinRel3Prime_iff {K : Type*} [CommRing K] {I : Type*}
    {relU relV : I → FreeMonoid Bool} {p : FreeLieAlgebra K KukinGen} :
    p ∈ kukinRel3Prime K relU relV ↔ ∃ u v : FreeMonoid Bool,
      conGen (kukinMonoidRels relU relV) u v ∧ toDegLex v < toDegLex u ∧
        p = leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
          leftNormed K (FreeLieAlgebra.of K KukinGen.z) v := Iff.rfl

/-- The Gröbner–Shirshov basis candidate `S₁ = (1) ∪ (2) ∪ (3)'` for `KukinLieAlgebra`. -/
@[expose] noncomputable def kukinGSBSet (K : Type*) [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) : Set (FreeLieAlgebra K KukinGen) :=
  kukinRel1 K ∪ kukinRel2 K ∪ kukinRel3Prime K relU relV

lemma kukinGSBSet_def (K : Type*) [CommRing K] {I : Type*} (relU relV : I → FreeMonoid Bool) :
    kukinGSBSet K relU relV = kukinRel1 K ∪ kukinRel2 K ∪ kukinRel3Prime K relU relV := rfl
@[simp, grind =] lemma mem_kukinGSBSet_iff {K : Type*} [CommRing K] {I : Type*}
    {relU relV : I → FreeMonoid Bool} {p : FreeLieAlgebra K KukinGen} :
    p ∈ kukinGSBSet K relU relV ↔
      p ∈ kukinRel1 K ∨ p ∈ kukinRel2 K ∨ p ∈ kukinRel3Prime K relU relV := by
  simp only [kukinGSBSet_def, Set.mem_union, or_assoc]

/-! ### Monicity and leading words of `S₁` -/

lemma degLex_lt_iff_toDegLex_lt {X : Type*} [LinearOrder X] {u v : FreeMonoid X} :
    u < v ↔ toDegLex u < toDegLex v := by
  rw [FreeMonoid.DegLex.freeMonoid_lt_iff, FreeMonoid.DegLex.lt_iff]
  simp only [FreeMonoid.ofDegLex_toDegLex]

lemma isMonicPoly_add_of_support_lt {K X : Type*} [CommRing K] [LinearOrder X]
    {f g : FreeLieAlgebra K X} (hf : IsMonicPoly (toMonoidAlgebra K f))
    (hg : ∀ z ∈ (toMonoidAlgebra K g).coeff.support,
      z < leadingWord (toMonoidAlgebra K f) hf.ne_zero) :
    IsMonicPoly (toMonoidAlgebra K (f + g)) ∧ ∀ hne : toMonoidAlgebra K (f + g) ≠ 0,
      leadingWord (toMonoidAlgebra K (f + g)) hne =
        leadingWord (toMonoidAlgebra K f) hf.ne_zero := by
  classical
  set w := leadingWord (toMonoidAlgebra K f) hf.ne_zero
  have h10 : (1 : K) ≠ 0 := by
    rw [← hf.leadingCoeff_eq_one hf.ne_zero]
    exact MonoidAlgebra.leadingCoeff_ne_zero (toMonoidAlgebra K f) hf.ne_zero
  have hgw : (toMonoidAlgebra K g).coeff w = 0 := by
    by_contra hm; exact lt_irrefl w (hg w (Finsupp.mem_support_iff.mpr hm))
  have hcf : (toMonoidAlgebra K (f + g)).coeff w = 1 := by
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      ← MonoidAlgebra.leadingCoeff_def, hf.leadingCoeff_eq_one hf.ne_zero, hgw, add_zero]
  have hne0 : toMonoidAlgebra K (f + g) ≠ 0 := fun h0 ↦ by
    rw [h0, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcf; exact h10 hcf.symm
  have hlw : leadingWord (toMonoidAlgebra K (f + g)) hne0 = w := by
    rw [MonoidAlgebra.leadingWord_eq_iff]
    refine ⟨Finsupp.mem_support_iff.mpr (hcf ▸ h10), fun z hz ↦ ?_⟩
    rw [map_add] at hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with hzf | hzg
    · exact (toMonoidAlgebra K f).le_leadingWord_of_mem_support hf.ne_zero hzf
    · exact (hg z hzg).le
  exact ⟨MonoidAlgebra.isMonicPoly_iff.mpr ⟨hne0, by rw [MonoidAlgebra.leadingCoeff_def, hlw, hcf]⟩,
    fun _ ↦ hlw⟩

lemma isMonicPoly_sub_of_support_lt {K X : Type*} [CommRing K] [LinearOrder X]
    {f g : FreeLieAlgebra K X} (hf : IsMonicPoly (toMonoidAlgebra K f))
    (hg : ∀ z ∈ (toMonoidAlgebra K g).coeff.support,
      z < leadingWord (toMonoidAlgebra K f) hf.ne_zero) :
    IsMonicPoly (toMonoidAlgebra K (f - g)) ∧ ∀ hne : toMonoidAlgebra K (f - g) ≠ 0,
      leadingWord (toMonoidAlgebra K (f - g)) hne =
        leadingWord (toMonoidAlgebra K f) hf.ne_zero := by
  rw [sub_eq_add_neg]
  refine isMonicPoly_add_of_support_lt hf fun z hz ↦ ?_
  rw [map_neg] at hz
  have hneg : (-(toMonoidAlgebra K g)).coeff = -(toMonoidAlgebra K g).coeff := rfl
  rw [hneg, Finsupp.support_neg] at hz; exact hg z hz

private lemma isLexDescending_two {a b : KukinGen} (h : b < a) :
    (FreeMagma.of a * FreeMagma.of b).IsLexDescending :=
  (FreeMagma.isLexDescending_mul _ _).mpr ⟨trivial, trivial, FreeMonoid.isALSW_of a,
    FreeMonoid.isALSW_of b, by
      rw [FreeMagma.yield_of, FreeMagma.yield_of]
      simpa only [mul_one] using
        FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff (u := 1) (v := 1).mpr (Or.inl h)⟩

lemma kukinRel1_monic (K : Type*) [CommRing K] [Nontrivial K] (c b : Bool) :
    let s := ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool b)⁆
    IsMonicPoly (toMonoidAlgebra K s) ∧ ∀ hne : toMonoidAlgebra K s ≠ 0,
      leadingWord (toMonoidAlgebra K s) hne =
        FreeMonoid.of (embedHatBool c) * FreeMonoid.of (embedBool b) := by
  intro s
  have hs_eq : s = TauCeti.FreeLieAlgebra.word K
      (FreeMagma.of (embedHatBool c) * FreeMagma.of (embedBool b)) := by
    simp [s, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of]
  have hlex := isLexDescending_two (embedBool_lt_embedHatBool b c)
  refine ⟨by rw [hs_eq]; exact FreeLieAlgebra.isMonicPoly_toMonoidAlgebra_word (R := K) hlex,
    fun hne ↦ ?_⟩
  have hne' : toMonoidAlgebra K (TauCeti.FreeLieAlgebra.word K
      (FreeMagma.of (embedHatBool c) * FreeMagma.of (embedBool b))) ≠ 0 := by rwa [← hs_eq]
  simpa only [hs_eq, FreeMagma.yield_mul, FreeMagma.yield_of] using
    FreeLieAlgebra.leadingWord_toMonoidAlgebra_word (R := K) hlex hne'

lemma leftNormed_rel2_monic (K : Type*) [CommRing K] [Nontrivial K] (c : Bool)
    (u : FreeMonoid Bool) :
    let f := ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K KukinGen.z⁆ +
      ⁅FreeLieAlgebra.of K KukinGen.z, FreeLieAlgebra.of K (embedBool c)⁆
    IsMonicPoly (toMonoidAlgebra K (leftNormed K f u)) ∧
      ∀ hne : toMonoidAlgebra K (leftNormed K f u) ≠ 0,
        leadingWord (toMonoidAlgebra K (leftNormed K f u)) hne =
          FreeMonoid.of (embedHatBool c) * FreeMonoid.of KukinGen.z * embedWord u := by
  intro f
  set f₁ := leftNormed K ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K KukinGen.z⁆ u
  set f₂ := leftNormed K ⁅FreeLieAlgebra.of K KukinGen.z, FreeLieAlgebra.of K (embedBool c)⁆ u
  set t₁ := leftNormedMagma (FreeMagma.of (embedHatBool c) * FreeMagma.of KukinGen.z) u.toList
  set t₂ := leftNormedMagma (FreeMagma.of KukinGen.z * FreeMagma.of (embedBool c)) u.toList
  have hf₁_eq : f₁ = TauCeti.FreeLieAlgebra.word K t₁ := by
    rw [word_leftNormedMagma, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of,
      TauCeti.FreeLieAlgebra.word_of, ← leftNormed_def]
  have hf₂_eq : f₂ = TauCeti.FreeLieAlgebra.word K t₂ := by
    rw [word_leftNormedMagma, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of,
      TauCeti.FreeLieAlgebra.word_of, ← leftNormed_def]
  have hlex₁ : t₁.IsLexDescending :=
    isLexDescending_leftNormedMagma (fun b ↦ embedBool_lt_embedHatBool b c) u.toList _
      (FreeMonoid.of KukinGen.z) (isLexDescending_two (z_lt_embedHatBool c)) (by simp)
  have hlex₂ : t₂.IsLexDescending :=
    isLexDescending_leftNormedMagma embedBool_lt_z u.toList _
      (FreeMonoid.of (embedBool c)) (isLexDescending_two (embedBool_lt_z c)) (by simp)
  have hf₁_monic : IsMonicPoly (toMonoidAlgebra K f₁) := by
    rw [hf₁_eq]; exact FreeLieAlgebra.isMonicPoly_toMonoidAlgebra_word (R := K) hlex₁
  have hy₁ : t₁.yield =
      FreeMonoid.of (embedHatBool c) * FreeMonoid.of KukinGen.z * embedWord u := by
    rw [yield_leftNormedMagma, FreeMagma.yield_mul, FreeMagma.yield_of, FreeMagma.yield_of,
      FreeMonoid.ofList_toList]
  have hlw₁ : leadingWord (toMonoidAlgebra K f₁) hf₁_monic.ne_zero =
      FreeMonoid.of (embedHatBool c) * FreeMonoid.of KukinGen.z * embedWord u := by
    have hne₁' : toMonoidAlgebra K (TauCeti.FreeLieAlgebra.word K t₁) ≠ 0 := by
      rw [← hf₁_eq]; exact hf₁_monic.ne_zero
    simpa only [hf₁_eq, hy₁] using
      FreeLieAlgebra.leadingWord_toMonoidAlgebra_word (R := K) hlex₁ hne₁'
  have hy₂ : t₂.yield = FreeMonoid.of KukinGen.z * FreeMonoid.of (embedBool c) * embedWord u := by
    rw [yield_leftNormedMagma, FreeMagma.yield_mul, FreeMagma.yield_of, FreeMagma.yield_of,
      FreeMonoid.ofList_toList]
  have hsupp₂ : ∀ z ∈ (toMonoidAlgebra K f₂).coeff.support,
      z < leadingWord (toMonoidAlgebra K f₁) hf₁_monic.ne_zero := by
    intro z hz; rw [hf₂_eq] at hz
    have hle := FreeLieAlgebra.toDegLex_le_of_mem_support_toMonoidAlgebra_word K hlex₂ hz
    rw [hlw₁, degLex_lt_iff_toDegLex_lt]; refine hle.trans_lt ?_
    rw [hy₂, FreeMonoid.DegLex.lt_iff]
    refine Or.inr ⟨by simp [FreeMonoid.toList_mul, Nat.add_assoc], ?_⟩
    simpa only [FreeMonoid.ofDegLex_toDegLex, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.singleton_append, List.cons_append, List.nil_append] using
      List.Lex.rel (z_lt_embedHatBool c)
  rw [leftNormed_add]
  obtain ⟨hmon, hlw⟩ := isMonicPoly_add_of_support_lt hf₁_monic hsupp₂
  exact ⟨hmon, fun _ ↦ (hlw _).trans hlw₁⟩

lemma kukinRel2_monic (K : Type*) [CommRing K] [Nontrivial K] (c : Bool) :
    let s := ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K KukinGen.z⁆ +
      ⁅FreeLieAlgebra.of K KukinGen.z, FreeLieAlgebra.of K (embedBool c)⁆
    IsMonicPoly (toMonoidAlgebra K s) ∧ ∀ hne : toMonoidAlgebra K s ≠ 0,
      leadingWord (toMonoidAlgebra K s) hne =
        FreeMonoid.of (embedHatBool c) * FreeMonoid.of KukinGen.z := by
  simpa using leftNormed_rel2_monic K c 1

lemma kukinRel3Prime_monic (K : Type*) [CommRing K] [Nontrivial K]
    {u v : FreeMonoid Bool} (hvu : toDegLex v < toDegLex u) :
    let s := leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
      leftNormed K (FreeLieAlgebra.of K KukinGen.z) v
    IsMonicPoly (toMonoidAlgebra K s) ∧ ∀ hne : toMonoidAlgebra K s ≠ 0,
      leadingWord (toMonoidAlgebra K s) hne = FreeMonoid.of KukinGen.z * embedWord u := by
  have hu_monic := isMonicPoly_toMonoidAlgebra_leftNormed_z K u
  have hlw_u := leadingWord_toMonoidAlgebra_leftNormed_z K u hu_monic.ne_zero
  have hsupp_v : ∀ w ∈ (toMonoidAlgebra K
      (leftNormed K (FreeLieAlgebra.of K KukinGen.z) v)).coeff.support,
      w < leadingWord (toMonoidAlgebra K
        (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u)) hu_monic.ne_zero := by
    intro w hw; rw [hlw_u, degLex_lt_iff_toDegLex_lt]
    exact (toDegLex_le_of_mem_support_leftNormed_z K v hw).trans_lt
      (toDegLex_z_mul_embedWord_lt_iff.mpr hvu)
  obtain ⟨hmon, hlw⟩ := isMonicPoly_sub_of_support_lt hu_monic hsupp_v
  exact ⟨hmon, fun _ ↦ (hlw _).trans hlw_u⟩

theorem isLieMonicSet_kukinGSBSet (K : Type*) [CommRing K] [Nontrivial K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) :
    FreeLieAlgebra.IsLieMonicSet K (kukinGSBSet K relU relV) := by
  rintro _ ((⟨c, b, rfl⟩ | ⟨c, rfl⟩) | ⟨u, v, _, hvu, rfl⟩)
  · exact (kukinRel1_monic K c b).1
  · exact (kukinRel2_monic K c).1
  · exact (kukinRel3Prime_monic K hvu).1

lemma kukinGSBSet_leadingWord_cases {K : Type*} [CommRing K] [Nontrivial K] {I : Type*}
    {relU relV : I → FreeMonoid Bool} {s : FreeLieAlgebra K KukinGen}
    (hsS : s ∈ kukinGSBSet K relU relV) (hs : toMonoidAlgebra K s ≠ 0) :
    (∃ c r : Bool,
        s = ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool r)⁆ ∧
        leadingWord (toMonoidAlgebra K s) hs =
          FreeMonoid.of (embedHatBool c) * FreeMonoid.of (embedBool r)) ∨
      (∃ c : Bool,
        s = ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K KukinGen.z⁆ +
          ⁅FreeLieAlgebra.of K KukinGen.z, FreeLieAlgebra.of K (embedBool c)⁆ ∧
        leadingWord (toMonoidAlgebra K s) hs =
          FreeMonoid.of (embedHatBool c) * FreeMonoid.of KukinGen.z) ∨
      (∃ u v : FreeMonoid Bool,
        conGen (kukinMonoidRels relU relV) u v ∧ toDegLex v < toDegLex u ∧
        s = leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
          leftNormed K (FreeLieAlgebra.of K KukinGen.z) v ∧
        leadingWord (toMonoidAlgebra K s) hs = FreeMonoid.of KukinGen.z * embedWord u) := by
  rcases hsS with (⟨c, r, rfl⟩ | ⟨c, rfl⟩) | ⟨u, v, hρ, hvu, rfl⟩
  · exact Or.inl ⟨c, r, rfl, (kukinRel1_monic K c r).2 hs⟩
  · exact Or.inr (Or.inl ⟨c, rfl, (kukinRel2_monic K c).2 hs⟩)
  · exact Or.inr (Or.inr ⟨u, v, hρ, hvu, rfl, (kukinRel3Prime_monic K hvu).2 hs⟩)

end PresentationAndGSB

end Papers.arxiv_1305_4546

end
