module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Rupel, David I. Spivak, "The operad
   of temporal wiring diagrams: formalizing a graphical language for discrete-time processes",
   arXiv:1307.6894v1, https://arxiv.org/abs/1307.6894v1. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.Data.Stream.Init

/-!
# Lists, Streams, and Historical Propagators

Formalization of lists, `List.dropLast`, `List.zip` (`zipWith`), $n$-historical propagators
`HistoricalProp`, the $n$-moment delay propagator `delayProp`, closure operations
(`HistoricalProp.ofMap`, `HistoricalProp.id`, `HistoricalProp.prod`, `HistoricalProp.comp`,
`HistoricalProp.compZeroLeft`, `HistoricalProp.compZeroRight`, `HistoricalProp.compZero`,
`HistoricalProp.dropLast`), streams `Stream'`, the bijection `histPUnitEquivStream`, and the
bijection `historicalEquivStreamHistorical` between list-based and stream-based historical
propagators under standard Lean axioms.

## Main declarations

- `listEquivSigmaFin`, `zipWithEquiv`, `zip_dropLast`: canonical equivalences for lists and
  equal-length list pairs, plus drop-last compatibility with `List.zip`.
- `HistoricalProp`, `HistoricalProp.take_prefix`, `HistoricalProp.dropLast_eq_of_zero`:
  $n$-historical propagators `List R → List S` with prefix preservation and zero-delay boundary.
- `delayProp`, `exDelay_check`: the $n$-moment delay propagator prepending $n$ basepoints.
- `HistoricalProp.ofMap`, `HistoricalProp.id`, `HistoricalProp.prod`, `HistoricalProp.comp`,
  `HistoricalProp.compZeroLeft`, `HistoricalProp.compZeroRight`, `HistoricalProp.compZero`,
  `HistoricalProp.dropLast`: closure properties and algebraic identities on historical propagators.
- `StreamHistoricalProp`, `histPUnitEquivStream`, `historicalEquivStreamHistorical`: equivalences
  between `HistoricalProp n PUnit S` and `Stream' S`, and between `HistoricalProp` and
  `StreamHistoricalProp`.
-/

@[expose] public section

namespace Papers.arxiv_1307_6894

universe u v w u₁ u₂ u₃ u₄

section ListEquivs

/-- Canonical bijection `List S ≃ Σ t : ℕ, (Fin t → S)` sending a list to its length and
indexing map, and reconstructing a list via `List.ofFn`. -/
def listEquivSigmaFin (S : Type u) : List S ≃ Σ t : ℕ, (Fin t → S) where
  toFun l := ⟨l.length, fun i ↦ l[i.val]⟩
  invFun p := List.ofFn p.2
  left_inv _ := List.ofFn_getElem
  right_inv p := by
    rcases p with ⟨t, f⟩
    dsimp only
    have h : ∀ (m : ℕ) (hm : m = t) (g : Fin m → S),
        (∀ i : Fin m, g i = f ⟨i.1, hm ▸ i.2⟩) →
        (⟨m, g⟩ : Σ k : ℕ, Fin k → S) = ⟨t, f⟩ := by
      intro m hm g hg
      subst hm
      congr 1
      funext i
      exact hg i
    exact h (List.ofFn f).length List.length_ofFn (fun i ↦ (List.ofFn f)[i.val])
      (fun i ↦ List.getElem_ofFn i.2)

/-- The length component of `listEquivSigmaFin S l` is `l.length`. -/
@[simp]
theorem listEquivSigmaFin_apply_fst (S : Type u) (l : List S) :
    (listEquivSigmaFin S l).1 = l.length := rfl

/-- The indexing function of `listEquivSigmaFin S l` returns `l[i]`. -/
@[simp]
theorem listEquivSigmaFin_apply_snd (S : Type u) (l : List S) (i : Fin l.length) :
    (listEquivSigmaFin S l).2 i = l[i.val] := rfl

/-- Evaluation of `(listEquivSigmaFin S).symm`. -/
@[simp]
theorem listEquivSigmaFin_symm_apply (S : Type u) (p : Σ t : ℕ, Fin t → S) :
    (listEquivSigmaFin S).symm p = List.ofFn p.2 := rfl

/-- Canonical bijection `{ p : List A × List B // p.1.length = p.2.length } ≃ List (A × B)`
given by `List.zip` and `List.unzip`. -/
def zipWithEquiv (A : Type u) (B : Type v) :
    { p : List A × List B // p.1.length = p.2.length } ≃ List (A × B) where
  toFun p := p.1.1.zip p.1.2
  invFun l := ⟨l.unzip, by simp⟩
  left_inv p := Subtype.ext (List.unzip_zip p.2)
  right_inv l := List.zip_unzip l

/-- Evaluation of `zipWithEquiv` on an equal-length pair of lists. -/
@[simp]
theorem zipWithEquiv_apply {A : Type u} {B : Type v}
    (p : { p : List A × List B // p.1.length = p.2.length }) :
    zipWithEquiv A B p = p.1.1.zip p.1.2 := rfl

/-- Evaluation of `(zipWithEquiv A B).symm` on a list of pairs. -/
@[simp]
theorem zipWithEquiv_symm_apply {A : Type u} {B : Type v} (l : List (A × B)) :
    (zipWithEquiv A B).symm l = ⟨l.unzip, by simp⟩ := rfl

/-- Dropping the last entry commutes with `List.zip`. -/
theorem zip_dropLast {A : Type u} {B : Type v} (l₁ : List A) (l₂ : List B) :
    (l₁.zip l₂).dropLast = l₁.dropLast.zip l₂.dropLast := by
  match l₁, l₂ with
  | [], _ => simp
  | _ :: _, [] => simp
  | [a], b :: bs => simp
  | a :: a' :: as, [b] => simp
  | a :: a' :: as, b :: b' :: bs =>
    simp only [List.zip_cons_cons, List.dropLast_cons_cons]
    exact congrArg ((a, b) :: ·) (zip_dropLast (a' :: as) (b' :: bs))

end ListEquivs

/-- An $n$-historical propagator from `R` to `S` is a map `List R → List S` that increases
list length by `n` and commutes with `List.dropLast` on nonempty lists. -/
structure HistoricalProp (n : ℕ) (R : Type u) (S : Type v) : Type (max u v) where
  /-- The underlying list-to-list map. -/
  toFun : List R → List S
  /-- Output length equals input length plus `n`. -/
  length_eq : ∀ l : List R, (toFun l).length = l.length + n
  /-- Dropping the last element commutes on nonempty lists. -/
  dropLast_eq : ∀ l : List R, 1 ≤ l.length → (toFun l).dropLast = toFun l.dropLast

namespace HistoricalProp

/-- Coercion of a `HistoricalProp` to its underlying function `List R → List S`. -/
instance instDFunLikeHistoricalProp {n : ℕ} {R : Type u} {S : Type v} :
    DFunLike (HistoricalProp n R S) (List R) (fun _ ↦ List S) where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    cases h
    rfl

/-- Applying a `HistoricalProp` constructed by `mk` reduces to the underlying map. -/
@[simp]
theorem coe_mk {n : ℕ} {R : Type u} {S : Type v} (f : List R → List S)
    (hl : ∀ l : List R, (f l).length = l.length + n)
    (hd : ∀ l : List R, 1 ≤ l.length → (f l).dropLast = f l.dropLast) :
    ⇑(⟨f, hl, hd⟩ : HistoricalProp n R S) = f := rfl

/-- The `toFun` projection equals the function coercion. -/
theorem toFun_eq_coe {n : ℕ} {R : Type u} {S : Type v} (f : HistoricalProp n R S) :
    f.toFun = f := rfl

/-- Two historical propagators are equal iff they agree on all input lists. -/
@[ext]
theorem ext {n : ℕ} {R : Type u} {S : Type v} {f g : HistoricalProp n R S}
    (h : ∀ l : List R, f l = g l) : f = g :=
  DFunLike.ext f g h

/-- Applying an `n`-historical propagator increases list length by `n`. -/
@[simp]
theorem apply_length {n : ℕ} {R : Type u} {S : Type v}
    (f : HistoricalProp n R S) (l : List R) :
    (f l).length = l.length + n :=
  f.length_eq l

/-- Applying an `n`-historical propagator to a nonempty list commutes with `List.dropLast`. -/
theorem apply_dropLast {n : ℕ} {R : Type u} {S : Type v}
    (f : HistoricalProp n R S) {l : List R} (hl : 1 ≤ l.length) :
    (f l).dropLast = f l.dropLast :=
  f.dropLast_eq l hl

/-- Applying an `n`-historical propagator to the empty list yields a list of length `n`. -/
theorem apply_nil_length {n : ℕ} {R : Type u} {S : Type v} (f : HistoricalProp n R S) :
    (f []).length = n := by
  simp

/-- Any `0`-historical propagator maps the empty list to the empty list. -/
@[simp]
theorem apply_nil_of_zero {R : Type u} {S : Type v} (f : HistoricalProp 0 R S) :
    f [] = [] :=
  List.eq_nil_of_length_eq_zero (by simp)

/-- For `n = 0`, `List.dropLast` commutes with `f` on every list, including `[]`. -/
theorem dropLast_eq_of_zero {R : Type u} {S : Type v} (f : HistoricalProp 0 R S) (l : List R) :
    (f l).dropLast = f l.dropLast := by
  cases l with
  | nil => simp
  | cons a as => exact f.apply_dropLast (by simp)

/-- An `n`-historical propagator maps any prefix of length `t ≤ l.length` to the prefix of
length `t + n` of the output. -/
theorem take_prefix {n : ℕ} {R : Type u} {S : Type v}
    (f : HistoricalProp n R S) {l : List R} {t : ℕ} (ht : t ≤ l.length) :
    f (l.take t) = (f l).take (t + n) := by
  have haux : ∀ k t : ℕ, t + k = l.length → f (l.take t) = (f l).take (t + n) := by
    intro k
    induction k with
    | zero =>
      intro t hlen
      have ht_eq : t = l.length := by omega
      subst ht_eq
      rw [List.take_length, ← f.apply_length l, List.take_length]
    | succ k ih =>
      intro t hlen
      have hsucc_le : t + 1 ≤ l.length := by omega
      have hih := ih (t + 1) (by omega)
      have htake_len : 1 ≤ (l.take (t + 1)).length := by
        rw [List.length_take]
        omega
      calc
        f (l.take t) = f ((l.take (t + 1)).dropLast) := by
          rw [List.dropLast_take hsucc_le, Nat.add_one_sub_one]
        _ = (f (l.take (t + 1))).dropLast := (f.apply_dropLast htake_len).symm
        _ = ((f l).take (t + 1 + n)).dropLast := by rw [hih]
        _ = (f l).take (t + n) := by
          rw [List.dropLast_take (by rw [f.apply_length]; omega)]
          congr 1
          omega
  exact haux (l.length - t) t (Nat.add_sub_of_le ht)

end HistoricalProp

section Delay

/-- The `n`-moment delay propagator on a pointed type `S`, prepending `n` copies of `S.point`. -/
def delayProp (n : ℕ) (S : Pointed.{u}) : HistoricalProp n S S where
  toFun l := List.replicate n S.point ++ l
  length_eq l := by simp [Nat.add_comm]
  dropLast_eq l hl := by
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.dropLast_append_of_ne_nil hne]

/-- Evaluation of `delayProp`. -/
@[simp]
theorem delayProp_apply (n : ℕ) (S : Pointed.{u}) (l : List S) :
    delayProp n S l = List.replicate n S.point ++ l := rfl

/-- The first `n` entries of `delayProp n S l` equal `S.point`. -/
theorem delayProp_apply_get_lt {n : ℕ} {S : Pointed.{u}} {l : List S} {i : ℕ}
    (hi : i < n) :
    (delayProp n S l)[i]'(by simp; omega) = S.point := by
  simp only [delayProp_apply]
  rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hi),
    List.getElem_replicate]

/-- For `n ≤ i < l.length + n`, entry `i` of `delayProp n S l` equals `l[i - n]`. -/
theorem delayProp_apply_get_ge {n : ℕ} {S : Pointed.{u}} {l : List S} {i : ℕ}
    (hni : n ≤ i) (hil : i < l.length + n) :
    (delayProp n S l)[i]'(by simp; omega) = l[i - n]'(by omega) := by
  simp only [delayProp_apply]
  rw [List.getElem_append_right (by simp only [List.length_replicate]; exact hni)]
  simp

/-- Concrete verification of `delayProp` for `n = 3` on a four-element set with basepoint. -/
theorem exDelay_check :
    let S := typeToPointed.obj (Fin 4)
    let a : S := some 0
    let b : S := some 1
    let d : S := some 3
    delayProp 3 S [a, a, b, S.point, d] =
      [S.point, S.point, S.point, a, a, b, S.point, d] :=
  rfl

end Delay

namespace HistoricalProp

/-- Any function `S → T` induces a `0`-historical propagator via `List.map`. -/
def ofMap {S : Type u} {T : Type v} (f : S → T) : HistoricalProp 0 S T where
  toFun := List.map f
  length_eq l := by simp
  dropLast_eq l _ := by simp

/-- Evaluation of `HistoricalProp.ofMap`. -/
@[simp]
theorem ofMap_apply {S : Type u} {T : Type v} (f : S → T) (l : List S) :
    ofMap f l = l.map f := rfl

/-- The identity `0`-historical propagator on a type `S`. -/
def id (S : Type u) : HistoricalProp 0 S S :=
  ofMap _root_.id

/-- Evaluation of `HistoricalProp.id`. -/
@[simp]
theorem id_apply (S : Type u) (l : List S) :
    HistoricalProp.id S l = l := by
  simp [HistoricalProp.id]

/-- Cartesian product of two `n`-historical propagators. -/
def prod {n : ℕ} {S : Type u₁} {S' : Type u₂} {T : Type u₃} {T' : Type u₄}
    (q : HistoricalProp n S S') (r : HistoricalProp n T T') :
    HistoricalProp n (S × T) (S' × T') where
  toFun l := (q (l.map Prod.fst)).zip (r (l.map Prod.snd))
  length_eq l := by simp
  dropLast_eq l hl := by
    rw [zip_dropLast, q.apply_dropLast (by simpa using hl),
      r.apply_dropLast (by simpa using hl), List.map_dropLast, List.map_dropLast]

/-- Evaluation of `HistoricalProp.prod`. -/
@[simp]
theorem prod_apply {n : ℕ} {S : Type u₁} {S' : Type u₂} {T : Type u₃} {T' : Type u₄}
    (q : HistoricalProp n S S') (r : HistoricalProp n T T') (l : List (S × T)) :
    q.prod r l = (q (l.map Prod.fst)).zip (r (l.map Prod.snd)) := rfl

/-- Composition of an `n`-historical propagator with an `m`-historical propagator is
`(m + n)`-historical. -/
def comp {m n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    (q' : HistoricalProp n S' S'') (q : HistoricalProp m S S') :
    HistoricalProp (m + n) S S'' where
  toFun l := q' (q l)
  length_eq l := by simp [Nat.add_assoc]
  dropLast_eq l hl := by
    have hq : 1 ≤ (q l).length := by
      rw [q.apply_length]
      omega
    rw [q'.apply_dropLast hq, q.apply_dropLast hl]

/-- Evaluation of `HistoricalProp.comp`. -/
@[simp]
theorem comp_apply {m n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    (q' : HistoricalProp n S' S'') (q : HistoricalProp m S S') (l : List S) :
    (q'.comp q) l = q' (q l) := rfl

/-- Left composition with a `0`-historical propagator preserves delay `n`. -/
def compZeroLeft {n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    (q' : HistoricalProp 0 S' S'') (q : HistoricalProp n S S') :
    HistoricalProp n S S'' where
  toFun l := q' (q l)
  length_eq l := by simp
  dropLast_eq l hl := by rw [q'.dropLast_eq_of_zero, q.apply_dropLast hl]

/-- Evaluation of `HistoricalProp.compZeroLeft`. -/
@[simp]
theorem compZeroLeft_apply {n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    (q' : HistoricalProp 0 S' S'') (q : HistoricalProp n S S') (l : List S) :
    (q'.compZeroLeft q) l = q' (q l) := rfl

/-- Right composition with a `0`-historical propagator preserves delay `n`. -/
def compZeroRight {n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    (q' : HistoricalProp n S' S'') (q : HistoricalProp 0 S S') :
    HistoricalProp n S S'' where
  toFun l := q' (q l)
  length_eq l := by simp
  dropLast_eq l hl := by
    have hq : 1 ≤ (q l).length := by
      rw [q.apply_length]
      omega
    rw [q'.apply_dropLast hq, q.apply_dropLast hl]

/-- Evaluation of `HistoricalProp.compZeroRight`. -/
@[simp]
theorem compZeroRight_apply {n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    (q' : HistoricalProp n S' S'') (q : HistoricalProp 0 S S') (l : List S) :
    (q'.compZeroRight q) l = q' (q l) := rfl

/-- Composition of two `0`-historical propagators is `0`-historical. -/
def compZero {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    (q' : HistoricalProp 0 S' S'') (q : HistoricalProp 0 S S') :
    HistoricalProp 0 S S'' where
  toFun l := q' (q l)
  length_eq l := by simp
  dropLast_eq l hl := by rw [q'.dropLast_eq_of_zero, q.apply_dropLast hl]

/-- Evaluation of `HistoricalProp.compZero`. -/
@[simp]
theorem compZero_apply {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    (q' : HistoricalProp 0 S' S'') (q : HistoricalProp 0 S S') (l : List S) :
    (q'.compZero q) l = q' (q l) := rfl

/-- Dropping the last output element of an `n`-historical propagator (`n ≥ 1`) produces an
`(n - 1)`-historical propagator. -/
def dropLast {n : ℕ} (hn : 1 ≤ n) {S : Type u} {S' : Type v}
    (q : HistoricalProp n S S') : HistoricalProp (n - 1) S S' where
  toFun l := (q l).dropLast
  length_eq l := by
    rw [List.length_dropLast, q.apply_length]
    omega
  dropLast_eq l hl := by rw [q.apply_dropLast hl]

/-- Evaluation of `HistoricalProp.dropLast`. -/
@[simp]
theorem dropLast_apply {n : ℕ} (hn : 1 ≤ n) {S : Type u} {S' : Type v}
    (q : HistoricalProp n S S') (l : List S) :
    q.dropLast hn l = (q l).dropLast := rfl

/-- Left identity law for `compZeroLeft`. -/
@[simp]
theorem compZeroLeft_id {n : ℕ} {S : Type u} {S' : Type v} (q : HistoricalProp n S S') :
    (HistoricalProp.id S').compZeroLeft q = q := by
  ext l
  simp

/-- Right identity law for `compZeroRight`. -/
@[simp]
theorem compZeroRight_id {n : ℕ} {S : Type u} {S' : Type v} (q : HistoricalProp n S S') :
    q.compZeroRight (HistoricalProp.id S) = q := by
  ext l
  simp

/-- Left identity law for `compZero`. -/
@[simp]
theorem compZero_id_left {S : Type u} {S' : Type v} (q : HistoricalProp 0 S S') :
    (HistoricalProp.id S').compZero q = q := by
  ext l
  simp

/-- Right identity law for `compZero`. -/
@[simp]
theorem compZero_id_right {S : Type u} {S' : Type v} (q : HistoricalProp 0 S S') :
    q.compZero (HistoricalProp.id S) = q := by
  ext l
  simp

/-- Functoriality of `HistoricalProp.ofMap` under `compZero`. -/
theorem compZero_ofMap {S : Type u} {S' : Type v} {S'' : Type w}
    (g : S' → S'') (f : S → S') :
    (ofMap g).compZero (ofMap f) = ofMap (g ∘ f) := by
  ext l
  simp

/-- Mixed associativity for `compZeroLeft`. -/
theorem compZeroLeft_assoc {n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    {S''' : Type u₄} (h : HistoricalProp 0 S'' S''') (g : HistoricalProp 0 S' S'')
    (f : HistoricalProp n S S') :
    (h.compZero g).compZeroLeft f = h.compZeroLeft (g.compZeroLeft f) := by
  ext l
  simp

/-- Mixed associativity between `compZeroLeft` and `compZeroRight`. -/
theorem compZeroLeft_compZeroRight {n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    {S''' : Type u₄} (h : HistoricalProp 0 S'' S''') (g : HistoricalProp n S' S'')
    (f : HistoricalProp 0 S S') :
    (h.compZeroLeft g).compZeroRight f = h.compZeroLeft (g.compZeroRight f) := by
  ext l
  simp

/-- Mixed associativity for `compZeroRight`. -/
theorem compZeroRight_assoc {n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    {S''' : Type u₄} (h : HistoricalProp n S'' S''') (g : HistoricalProp 0 S' S'')
    (f : HistoricalProp 0 S S') :
    (h.compZeroRight g).compZeroRight f = h.compZeroRight (g.compZero f) := by
  ext l
  simp

/-- Applying `q.prod r` to a zipped pair of equal-length lists zips the individual outputs. -/
theorem prod_zip {n : ℕ} {S : Type u₁} {S' : Type u₂} {T : Type u₃} {T' : Type u₄}
    (q : HistoricalProp n S S') (r : HistoricalProp n T T')
    {l₁ : List S} {l₂ : List T} (hl : l₁.length = l₂.length) :
    q.prod r (l₁.zip l₂) = (q l₁).zip (r l₂) := by
  simp [List.map_fst_zip (le_of_eq hl), List.map_snd_zip (le_of_eq hl.symm)]

/-- Projecting the first coordinate after `q.prod r` recovers `q` on the first projections. -/
theorem map_fst_prod {n : ℕ} {S : Type u₁} {S' : Type u₂} {T : Type u₃} {T' : Type u₄}
    (q : HistoricalProp n S S') (r : HistoricalProp n T T') (l : List (S × T)) :
    (q.prod r l).map Prod.fst = q (l.map Prod.fst) := by
  simp only [prod_apply]
  exact List.map_fst_zip (by simp)

/-- Projecting the second coordinate after `q.prod r` recovers `r` on the second projections. -/
theorem map_snd_prod {n : ℕ} {S : Type u₁} {S' : Type u₂} {T : Type u₃} {T' : Type u₄}
    (q : HistoricalProp n S S') (r : HistoricalProp n T T') (l : List (S × T)) :
    (q.prod r l).map Prod.snd = r (l.map Prod.snd) := by
  simp only [prod_apply]
  exact List.map_snd_zip (by simp)

/-- Product of `ofMap` propagators equals `ofMap` of `Prod.map`. -/
theorem prod_ofMap {S : Type u₁} {S' : Type u₂} {T : Type u₃} {T' : Type u₄}
    (f : S → S') (g : T → T') :
    (ofMap f).prod (ofMap g) = ofMap (Prod.map f g) := by
  apply HistoricalProp.ext
  intro l
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [prod_apply, ofMap_apply, List.map_cons, List.zip_cons_cons]
    have htl : (List.map f (tl.map Prod.fst)).zip (List.map g (tl.map Prod.snd)) =
        tl.map (Prod.map f g) := by
      simpa [prod_apply, ofMap_apply] using ih
    rw [htl]
    rfl

/-- Product of identity propagators is the identity propagator on the product type. -/
@[simp]
theorem prod_id (S : Type u) (T : Type v) :
    (HistoricalProp.id S).prod (HistoricalProp.id T) = HistoricalProp.id (S × T) := by
  apply HistoricalProp.ext
  intro l
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [prod_apply, id_apply, List.map_cons, List.zip_cons_cons]
    have htl : (tl.map Prod.fst).zip (tl.map Prod.snd) = tl := by
      simpa [prod_apply, id_apply] using ih
    rw [htl]

/-- Functoriality of `prod` under `comp`. -/
theorem prod_comp {m n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    {T : Type w} {T' : Type*} {T'' : Type*}
    (q' : HistoricalProp n S' S'') (q : HistoricalProp m S S')
    (r' : HistoricalProp n T' T'') (r : HistoricalProp m T T') :
    (q'.prod r').comp (q.prod r) = (q'.comp q).prod (r'.comp r) := by
  apply HistoricalProp.ext
  intro l
  rw [comp_apply, prod_apply, map_fst_prod, map_snd_prod, prod_apply, comp_apply, comp_apply]

/-- Functoriality of `prod` under `compZeroLeft`. -/
theorem prod_compZeroLeft {n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    {T : Type w} {T' : Type*} {T'' : Type*}
    (q' : HistoricalProp 0 S' S'') (q : HistoricalProp n S S')
    (r' : HistoricalProp 0 T' T'') (r : HistoricalProp n T T') :
    (q'.prod r').compZeroLeft (q.prod r) = (q'.compZeroLeft q).prod (r'.compZeroLeft r) := by
  apply HistoricalProp.ext
  intro l
  rw [compZeroLeft_apply, prod_apply, map_fst_prod, map_snd_prod, prod_apply,
    compZeroLeft_apply, compZeroLeft_apply]

/-- Functoriality of `prod` under `compZeroRight`. -/
theorem prod_compZeroRight {n : ℕ} {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    {T : Type w} {T' : Type*} {T'' : Type*}
    (q' : HistoricalProp n S' S'') (q : HistoricalProp 0 S S')
    (r' : HistoricalProp n T' T'') (r : HistoricalProp 0 T T') :
    (q'.prod r').compZeroRight (q.prod r) = (q'.compZeroRight q).prod (r'.compZeroRight r) := by
  apply HistoricalProp.ext
  intro l
  rw [compZeroRight_apply, prod_apply, map_fst_prod, map_snd_prod, prod_apply,
    compZeroRight_apply, compZeroRight_apply]

/-- Functoriality of `prod` under `compZero`. -/
theorem prod_compZero {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    {T : Type w} {T' : Type*} {T'' : Type*}
    (q' : HistoricalProp 0 S' S'') (q : HistoricalProp 0 S S')
    (r' : HistoricalProp 0 T' T'') (r : HistoricalProp 0 T T') :
    (q'.prod r').compZero (q.prod r) = (q'.compZero q).prod (r'.compZero r) := by
  apply HistoricalProp.ext
  intro l
  rw [compZero_apply, prod_apply, map_fst_prod, map_snd_prod, prod_apply,
    compZero_apply, compZero_apply]

end HistoricalProp

section Streams

private theorem list_punit_eq_replicate (l : List PUnit) :
    l = List.replicate l.length PUnit.unit := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private def punitHistToStream {n : ℕ} {S : Type u}
    (f : HistoricalProp n PUnit S) : Stream' S :=
  fun k ↦ (f (List.replicate (k + 1) PUnit.unit))[k]'(by simp; omega)

private theorem histPUnit_stream_take (n : ℕ) {S : Type u}
    (f : HistoricalProp n PUnit S) (t : ℕ) :
    (punitHistToStream f).take (t + n) = f (List.replicate t PUnit.unit) := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    rw [Stream'.length_take] at hk₁
    rw [Stream'.take_get k (t + n) (punitHistToStream f) (by rw [Stream'.length_take]; exact hk₁)]
    change (f (List.replicate (k + 1) PUnit.unit))[k]'(by simp; omega) =
      (f (List.replicate t PUnit.unit))[k]'hk₂
    rcases le_or_gt (k + 1) t with hkt | htk
    · have htake_rep :
          (List.replicate t PUnit.unit).take (k + 1) = List.replicate (k + 1) PUnit.unit := by
        simp [List.take_replicate, Nat.min_eq_left hkt]
      have hpre := f.take_prefix (l := List.replicate t PUnit.unit) (t := k + 1)
        (by simp only [List.length_replicate]; exact hkt)
      rw [htake_rep] at hpre
      simp only [hpre, List.getElem_take]
    · have hle : t ≤ k + 1 := by omega
      have htake_rep :
          (List.replicate (k + 1) PUnit.unit).take t = List.replicate t PUnit.unit := by
        simp [List.take_replicate, Nat.min_eq_left hle]
      have hpre := f.take_prefix (l := List.replicate (k + 1) PUnit.unit) (t := t)
        (by simp only [List.length_replicate]; exact hle)
      rw [htake_rep] at hpre
      simp only [hpre, List.getElem_take]

/-- Canonical bijection between `n`-historical propagators from `PUnit` to `S` and `S`-streams
`Stream' S`. -/
def histPUnitEquivStream (n : ℕ) (S : Type u) : HistoricalProp n PUnit S ≃ Stream' S where
  toFun f k := (f (List.replicate (k + 1) PUnit.unit))[k]'(by simp; omega)
  invFun σ :=
    { toFun := fun l ↦ σ.take (l.length + n)
      length_eq := fun l ↦ Stream'.length_take (l.length + n) σ
      dropLast_eq := fun l hl ↦ by
        rw [Stream'.dropLast_take, List.length_dropLast]
        congr 1
        omega }
  left_inv f := by
    apply HistoricalProp.ext
    intro l
    change (punitHistToStream f).take (l.length + n) = f l
    rw [histPUnit_stream_take n f l.length, ← list_punit_eq_replicate l]
  right_inv σ := by
    apply Stream'.ext
    intro k
    change (σ.take ((List.replicate (k + 1) PUnit.unit).length + n))[k]'(by simp; omega) = σ.get k
    exact Stream'.take_get k ((List.replicate (k + 1) PUnit.unit).length + n) σ (by simp; omega)

/-- Evaluation of `histPUnitEquivStream`. -/
@[simp]
theorem histPUnitEquivStream_apply (n : ℕ) (S : Type u) (f : HistoricalProp n PUnit S) (k : ℕ) :
    histPUnitEquivStream n S f k =
      (f (List.replicate (k + 1) PUnit.unit))[k]'(by simp; omega) := rfl

/-- Evaluation of `(histPUnitEquivStream n S).symm`. -/
@[simp]
theorem histPUnitEquivStream_symm_apply (n : ℕ) (S : Type u) (σ : Stream' S)
    (l : List PUnit) :
    (histPUnitEquivStream n S).symm σ l = σ.take (l.length + n) := rfl

/-- An `n`-historical stream propagator from `S` to `T` is a stream map whose output up to
time `t + n` depends only on the input stream up to time `t`. -/
structure StreamHistoricalProp (n : ℕ) (S : Type u) (T : Type v) : Type (max u v) where
  /-- The underlying stream-to-stream map. -/
  toFun : Stream' S → Stream' T
  /-- Causality condition: agreement on the first `t` entries yields agreement on `t + n`. -/
  causal : ∀ (t : ℕ) (σ₁ σ₂ : Stream' S),
    σ₁.take t = σ₂.take t → (toFun σ₁).take (t + n) = (toFun σ₂).take (t + n)

namespace StreamHistoricalProp

/-- Coercion of a `StreamHistoricalProp` to `Stream' S → Stream' T`. -/
instance instDFunLikeStreamHistoricalProp {n : ℕ} {S : Type u} {T : Type v} :
    DFunLike (StreamHistoricalProp n S T) (Stream' S) (fun _ ↦ Stream' T) where
  coe F := F.toFun
  coe_injective f g h := by
    cases f
    cases g
    cases h
    rfl

/-- Applying a `StreamHistoricalProp` constructed by `mk` reduces to the underlying map. -/
@[simp]
theorem coe_mk {n : ℕ} {S : Type u} {T : Type v} (F : Stream' S → Stream' T)
    (hc : ∀ (t : ℕ) (σ₁ σ₂ : Stream' S),
      σ₁.take t = σ₂.take t → (F σ₁).take (t + n) = (F σ₂).take (t + n)) :
    ⇑(⟨F, hc⟩ : StreamHistoricalProp n S T) = F := rfl

/-- The `toFun` projection equals the function coercion. -/
theorem toFun_eq_coe {n : ℕ} {S : Type u} {T : Type v} (F : StreamHistoricalProp n S T) :
    F.toFun = F := rfl

/-- Two historical stream propagators are equal iff they agree on all input streams. -/
@[ext]
theorem ext {n : ℕ} {S : Type u} {T : Type v} {F G : StreamHistoricalProp n S T}
    (h : ∀ σ : Stream' S, F σ = G σ) : F = G :=
  DFunLike.ext F G h

/-- Causality property stated in terms of function coercion. -/
theorem apply_causal {n : ℕ} {S : Type u} {T : Type v} (F : StreamHistoricalProp n S T)
    {t : ℕ} {σ₁ σ₂ : Stream' S} (h : σ₁.take t = σ₂.take t) :
    (F σ₁).take (t + n) = (F σ₂).take (t + n) :=
  F.causal t σ₁ σ₂ h

end StreamHistoricalProp

private def histToStream {n : ℕ} {S : Type u} {T : Type v}
    (f : HistoricalProp n S T) (σ : Stream' S) : Stream' T :=
  fun k ↦ (f (σ.take (k + 1)))[k]'(by simp; omega)

private theorem stream_take_historical {n : ℕ} {S : Type u} {T : Type v}
    (f : HistoricalProp n S T) (σ : Stream' S) (t : ℕ) :
    (histToStream f σ).take (t + n) = f (σ.take t) := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    rw [Stream'.length_take] at hk₁
    rw [Stream'.take_get k (t + n) (histToStream f σ) (by rw [Stream'.length_take]; exact hk₁)]
    change (f (σ.take (k + 1)))[k]'(by simp; omega) = (f (σ.take t))[k]'hk₂
    rcases le_or_gt (k + 1) t with hkt | htk
    · have hpre := f.take_prefix (l := σ.take t) (t := k + 1)
        (by simp only [Stream'.length_take]; exact hkt)
      rw [Stream'.take_take, Nat.min_eq_right hkt] at hpre
      simp only [hpre, List.getElem_take]
    · have hle : t ≤ k + 1 := by omega
      have hpre := f.take_prefix (l := σ.take (k + 1)) (t := t)
        (by simp only [Stream'.length_take]; exact hle)
      rw [Stream'.take_take, Nat.min_eq_right hle] at hpre
      simp only [hpre, List.getElem_take]

/-- Canonical bijection between list-based `n`-historical propagators `HistoricalProp n S T`
and stream-based `n`-historical propagators `StreamHistoricalProp n S T`. -/
def historicalEquivStreamHistorical (n : ℕ) (S : Pointed.{u}) (T : Type v) :
    HistoricalProp n S T ≃ StreamHistoricalProp n S T where
  toFun f :=
    { toFun := fun σ k ↦ (f (σ.take (k + 1)))[k]'(by simp; omega)
      causal := fun t σ₁ σ₂ h ↦ by
        change (histToStream f σ₁).take (t + n) = (histToStream f σ₂).take (t + n)
        rw [stream_take_historical, h, stream_take_historical] }
  invFun F :=
    { toFun := fun l ↦ (F (l ++ₛ Stream'.const S.point)).take (l.length + n)
      length_eq := fun l ↦ Stream'.length_take (l.length + n) _
      dropLast_eq := fun l hl ↦ by
        rw [Stream'.dropLast_take]
        have hlen_dl : l.dropLast.length ≤ l.length := by
          rw [List.length_dropLast]
          omega
        have htake_eq :
            (l ++ₛ Stream'.const S.point).take l.dropLast.length =
              (l.dropLast ++ₛ Stream'.const S.point).take l.dropLast.length := by
          rw [Stream'.take_append_of_le_length l.dropLast.length l (Stream'.const S.point) hlen_dl,
            Stream'.take_append_of_le_length l.dropLast.length l.dropLast
              (Stream'.const S.point) (le_refl _),
            List.take_length, List.length_dropLast, ← List.dropLast_eq_take]
        have hcausal := F.apply_causal htake_eq
        rw [← hcausal]
        congr 1
        rw [List.length_dropLast]
        omega }
  left_inv f := by
    apply HistoricalProp.ext
    intro l
    change (histToStream f (l ++ₛ Stream'.const S.point)).take (l.length + n) = f l
    rw [stream_take_historical, Stream'.take_append_of_le_length l.length l
      (Stream'.const S.point) (le_refl _), List.take_length]
  right_inv F := by
    apply StreamHistoricalProp.ext
    intro σ
    apply Stream'.ext
    intro k
    change ((F (σ.take (k + 1) ++ₛ Stream'.const S.point)).take
      ((σ.take (k + 1)).length + n))[k]'(by simp; omega) = (F σ).get k
    rw [Stream'.take_get k ((σ.take (k + 1)).length + n)
      (F (σ.take (k + 1) ++ₛ Stream'.const S.point)) (by simp; omega)]
    have htake : (σ.take (k + 1) ++ₛ Stream'.const S.point).take (k + 1) = σ.take (k + 1) := by
      rw [Stream'.take_append_of_le_length (k + 1) (σ.take (k + 1)) (Stream'.const S.point)
        (by simp), List.take_of_length_le (by simp)]
    have hcausal := F.apply_causal htake
    have hget := congrArg (fun xs : List T ↦ xs[k]?) hcausal
    rw [Stream'.getElem?_take (by omega), Stream'.getElem?_take (by omega)] at hget
    exact Option.some.inj hget

/-- Evaluation of `historicalEquivStreamHistorical` on an input stream and index. -/
@[simp]
theorem historicalEquivStreamHistorical_apply (n : ℕ) (S : Pointed.{u})
    (T : Type v) (f : HistoricalProp n S T) (σ : Stream' S) (k : ℕ) :
    historicalEquivStreamHistorical n S T f σ k =
      (f (σ.take (k + 1)))[k]'(by simp; omega) := rfl

/-- Evaluation of `(historicalEquivStreamHistorical n S T).symm` on an input list. -/
@[simp]
theorem historicalEquivStreamHistorical_symm_apply (n : ℕ) (S : Pointed.{u})
    (T : Type v) (F : StreamHistoricalProp n S T) (l : List S) :
    (historicalEquivStreamHistorical n S T).symm F l =
      (F (l ++ₛ Stream'.const S.point)).take (l.length + n) := rfl

/-- Any `(t + n)`-prefix of `historicalEquivStreamHistorical n S T f σ` equals `f (σ.take t)`. -/
@[simp]
theorem historicalEquivStreamHistorical_apply_take (n : ℕ) (S : Pointed.{u})
    (T : Type v) (f : HistoricalProp n S T) (σ : Stream' S) (t : ℕ) :
    (historicalEquivStreamHistorical n S T f σ).take (t + n) = f (σ.take t) :=
  stream_take_historical f σ t

end Streams

end Papers.arxiv_1307_6894
