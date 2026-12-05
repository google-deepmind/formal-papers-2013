module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, "A counterexample to a
   question of Hof, Knill and Simon", arXiv:1307.1589 (v1), https://arxiv.org/abs/1307.1589, DOI:
   https://doi.org/10.37236/3758. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Combinatorics.Words.Period

/-!
# Definitions and Notation for `arxiv-1307.1589`

Formalizes the definitions, notation, and concrete morphisms from Sections 1, 2, and 3 of
Sébastien Labbé, *"A counterexample to a question of Hof, Knill and Simon"* (`arXiv:1307.1589v1`,
*Electron. J. Combin.* 21(3) (2014), #P3.11) on canonical `Mathlib` and `PaperLib` carriers
(`List`, `List.Palindrome`, `List.HasBoundedPeriod`, `WordMorphism`,
`InfiniteWord.oneSidedWordFactors`).

## Main declarations

* Word combinatorics (§2.1): `wordPow`, `IsPrimitiveWord`, `AreConjugateWords`,
  `AreConjugateWordsVia`, `fine_and_wilf` (Lemma 4).
* Symmetric words (§2.2): `IsPalindromicInfiniteWord`, `HasPointOfSymmetry`, `IsSymmetricWord`,
  `exampleSymmetricWord`, `hasPointOfSymmetry_exampleSymmetricWord_six`.
* Morphisms, conjugacy, class `P`, and stabilizers (§2.3–§2.4):
  `HeteroWordMorphism`, `toHeteroMorphism`, `IsPrimitiveMorphism`, `IsUniformMorphism`,
  `IsSturmianMorphism`, `IsCode`, `IsRightConjugateMorphism`, `IsLeftConjugateMorphism`,
  `AreConjugateMorphisms`, `IsErasingMorphism`, `IsNonerasingMorphism`, `fstLetter`, `lstLetter`,
  `IsInClassP`, `HasConjugateInClassP`, `MapsInfiniteWord`, `MemStabilizer`, `StabilizerSet`,
  `IsRigidWord`, `HofKnillSimonCorrectedConjecture` (Conjecture 1).
* Counterexample setup (§3): `TernaryAlphabet`, `BinaryAlphabet`, `gammaMorphism`,
  `isProlongable_gammaMorphism`, `xGamma`, `pWord`, `pPrevAca`, `muMorphism`,
  `isProlongable_muMorphism`, `wMu`, `piMorphism`, `stabK0ErasingMorphism`, `gamma0Morphism`,
  `gamma1Morphism`, `gamma2Morphism`, `gamma3Morphism`.
-/

public section

namespace Papers.arxiv_1307_1589

universe u v

/-! ### 1. Combinatorics on Words (§2.1) -/

/-- The `p`-th power `u^p` of a finite word `u : List α` by concatenation (`article.tex:241`). -/
def wordPow {α : Type u} (u : List α) (p : ℕ) : List α :=
  (List.replicate p u).flatten

theorem wordPow_def {α : Type u} (u : List α) (p : ℕ) :
    wordPow u p = (List.replicate p u).flatten := by rfl

@[simp]
theorem wordPow_zero {α : Type u} (u : List α) : wordPow u 0 = [] := by rfl

@[simp]
theorem wordPow_succ {α : Type u} (u : List α) (p : ℕ) :
    wordPow u (p + 1) = u ++ wordPow u p := by rfl

theorem wordPow_one {α : Type u} (u : List α) : wordPow u 1 = u := by
  simp [wordPow_def]

@[simp]
theorem length_wordPow {α : Type u} (u : List α) (p : ℕ) :
    (wordPow u p).length = p * u.length := by
  simp [wordPow_def]

@[simp]
theorem expand_wordPow {α : Type u} (φ : WordMorphism α) (u : List α) (p : ℕ) :
    φ.expand (wordPow u p) = wordPow (φ.expand u) p := by
  induction p with
  | zero => simp
  | succ p ih => simp [wordPow_succ, ih]

/-- A finite word `w` is primitive if it is not a nontrivial power of another word: whenever
`w = u^p` for a word `u` and integer `p`, we have `w = u` and `p = 1` (`article.tex:240-242`). -/
def IsPrimitiveWord {α : Type u} (w : List α) : Prop :=
  ∀ (u : List α) (p : ℕ), wordPow u p = w → u = w ∧ p = 1

theorem isPrimitiveWord_def {α : Type u} (w : List α) :
    IsPrimitiveWord w = ∀ (u : List α) (p : ℕ), wordPow u p = w → u = w ∧ p = 1 := by rfl

@[simp]
theorem isPrimitiveWord_iff {α : Type u} {w : List α} :
    IsPrimitiveWord w ↔ ∀ (u : List α) (p : ℕ), wordPow u p = w → u = w ∧ p = 1 := by rfl

theorem IsPrimitiveWord.ne_nil {α : Type u} {w : List α} (hw : IsPrimitiveWord w) :
    w ≠ [] := by
  intro h
  subst h
  have h2 := (hw [] 2 (by simp [wordPow_def])).2
  omega

theorem IsPrimitiveWord.length_pos {α : Type u} {w : List α} (hw : IsPrimitiveWord w) :
    0 < w.length :=
  List.length_pos_of_ne_nil hw.ne_nil

/-- Two finite words `u` and `v` are conjugate if `u = x ++ y` and `v = y ++ x` for some words
`x, y` (`article.tex:249-250`). -/
def AreConjugateWords {α : Type u} (u v : List α) : Prop :=
  ∃ x y : List α, u = x ++ y ∧ v = y ++ x

theorem areConjugateWords_def {α : Type u} (u v : List α) :
    AreConjugateWords u v = ∃ x y : List α, u = x ++ y ∧ v = y ++ x := by rfl

@[simp]
theorem areConjugateWords_iff {α : Type u} {u v : List α} :
    AreConjugateWords u v ↔ ∃ x y : List α, u = x ++ y ∧ v = y ++ x := by rfl

/-- Word conjugacy witnessed by an explicit conjugating word `u` such that `u ++ w = w' ++ u`
(`article.tex:296`). -/
def AreConjugateWordsVia {α : Type u} (w w' u : List α) : Prop :=
  u ++ w = w' ++ u

theorem areConjugateWordsVia_def {α : Type u} (w w' u : List α) :
    AreConjugateWordsVia w w' u = (u ++ w = w' ++ u) := by rfl

@[simp]
theorem areConjugateWordsVia_iff {α : Type u} {w w' u : List α} :
    AreConjugateWordsVia w w' u ↔ u ++ w = w' ++ u := by rfl

theorem AreConjugateWordsVia.length_eq {α : Type u} {w w' u : List α}
    (h : AreConjugateWordsVia w w' u) : w.length = w'.length := by
  have hlen := congrArg List.length h
  simp only [List.length_append] at hlen
  omega

/-- **Lemma 4 (Fine and Wilf)** (`article.tex:254-257`):
If a finite word `w` has periods `p` and `q` and `|w| ≥ p + q - gcd(p, q)`, then `gcd(p, q)` is
also a period of `w`. -/
theorem fine_and_wilf {α : Type u} {w : List α} {p q : ℕ}
    (hp : w.HasBoundedPeriod p) (hq : w.HasBoundedPeriod q)
    (hlen : p + q - Nat.gcd p q ≤ w.length) :
    w.HasBoundedPeriod (Nat.gcd p q) :=
  List.HasBoundedPeriod.gcd hp hq hlen

/-! ### 2. Symmetric Words and Points of Symmetry (§2.2) -/

/-- A right-infinite word `w : ℕ → α` is palindromic if its factor language `L(w)` contains
arbitrarily long palindromes (`article.tex:264-265`). -/
def IsPalindromicInfiniteWord {α : Type u} (w : ℕ → α) : Prop :=
  ∀ n : ℕ, ∃ u ∈ InfiniteWord.oneSidedWordFactors w, n ≤ u.length ∧ u.Palindrome

theorem isPalindromicInfiniteWord_def {α : Type u} (w : ℕ → α) :
    IsPalindromicInfiniteWord w =
      ∀ n : ℕ, ∃ u ∈ InfiniteWord.oneSidedWordFactors w, n ≤ u.length ∧ u.Palindrome := by rfl

@[simp]
theorem isPalindromicInfiniteWord_iff {α : Type u} {w : ℕ → α} :
    IsPalindromicInfiniteWord w ↔
      ∀ n : ℕ, ∃ u ∈ InfiniteWord.oneSidedWordFactors w, n ≤ u.length ∧ u.Palindrome := by rfl

/-- An integer `0 ≤ a < |w|` is a point of symmetry of a finite word `w = w_0 ⋯ w_{n-1}` if
`w_{(a - i) mod n} = w_i` for all `0 ≤ i < n` (`article.tex:270-276`). -/
def HasPointOfSymmetry {α : Type u} (w : List α) (a : ℕ) : Prop :=
  a < w.length ∧
    ∀ (i : ℕ) (hi : i < w.length),
      w[(a + w.length - i) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = w[i]

theorem hasPointOfSymmetry_def {α : Type u} (w : List α) (a : ℕ) :
    HasPointOfSymmetry w a =
      (a < w.length ∧
        ∀ (i : ℕ) (hi : i < w.length),
          w[(a + w.length - i) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = w[i]) := by
  rfl

@[simp]
theorem hasPointOfSymmetry_iff {α : Type u} {w : List α} {a : ℕ} :
    HasPointOfSymmetry w a ↔
      a < w.length ∧
        ∀ (i : ℕ) (hi : i < w.length),
          w[(a + w.length - i) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = w[i] := by
  rfl

instance instDecidableHasPointOfSymmetry {α : Type u} [DecidableEq α] (w : List α) (a : ℕ) :
    Decidable (HasPointOfSymmetry w a) := by
  rw [hasPointOfSymmetry_iff]
  exact instDecidableAnd

/-- A finite word `w` is symmetric if it is the product of two palindromes
(`article.tex:269-270`). -/
def IsSymmetricWord {α : Type u} (w : List α) : Prop :=
  ∃ p q : List α, p.Palindrome ∧ q.Palindrome ∧ w = p ++ q

theorem isSymmetricWord_def {α : Type u} (w : List α) :
    IsSymmetricWord w = ∃ p q : List α, p.Palindrome ∧ q.Palindrome ∧ w = p ++ q := by rfl

@[simp]
theorem isSymmetricWord_iff {α : Type u} {w : List α} :
    IsSymmetricWord w ↔ ∃ p q : List α, p.Palindrome ∧ q.Palindrome ∧ w = p ++ q := by rfl

/-- The 13-letter example word `w = abcdcbaxyzzyx` from the table in `article.tex:277-288`,
encoded on `Fin 7` (`0=a, 1=b, 2=c, 3=d, 4=x, 5=y, 6=z`). -/
def exampleSymmetricWord : List (Fin 7) :=
  [0, 1, 2, 3, 2, 1, 0, 4, 5, 6, 6, 5, 4]

/-- Verification of the table in `article.tex:277-288`: `6` is the unique point of symmetry of
`w = abcdcbaxyzzyx`. -/
theorem hasPointOfSymmetry_exampleSymmetricWord_six :
    HasPointOfSymmetry exampleSymmetricWord 6 ∧
      ∀ a < exampleSymmetricWord.length, HasPointOfSymmetry exampleSymmetricWord a → a = 6 := by
  simp only [hasPointOfSymmetry_iff, exampleSymmetricWord]
  decide

/-! ### 3. Morphisms, Conjugacy, Class `P`, and Stabilizers (§2.3–§2.4) -/

/-- A word morphism between two (possibly distinct) alphabets `β` and `α`, extending
`mapLetter : β → List α` to `β^* → α^*` by concatenation (`article.tex:319-321`, `358`, `566`). -/
@[ext]
structure HeteroWordMorphism (β : Type u) (α : Type v) where
  /-- The finite word over `α` assigned to each letter of `β`. -/
  mapLetter : β → List α

namespace HeteroWordMorphism

variable {β : Type u} {α : Type v}

/-- Extend `π : HeteroWordMorphism β α` to finite words `List β → List α`. -/
def expand (π : HeteroWordMorphism β α) (w : List β) : List α :=
  w.flatMap π.mapLetter

theorem expand_def (π : HeteroWordMorphism β α) (w : List β) :
    π.expand w = w.flatMap π.mapLetter := by rfl

@[simp]
theorem expand_nil (π : HeteroWordMorphism β α) : π.expand [] = [] := by rfl

@[simp]
theorem expand_cons (π : HeteroWordMorphism β α) (b : β) (w : List β) :
    π.expand (b :: w) = π.mapLetter b ++ π.expand w := by rfl

theorem expand_singleton (π : HeteroWordMorphism β α) (b : β) :
    π.expand [b] = π.mapLetter b := by simp

@[simp]
theorem expand_append (π : HeteroWordMorphism β α) (u v : List β) :
    π.expand (u ++ v) = π.expand u ++ π.expand v := by
  simp [expand_def]

@[simp]
theorem expand_wordPow (π : HeteroWordMorphism β α) (u : List β) (p : ℕ) :
    π.expand (wordPow u p) = wordPow (π.expand u) p := by
  induction p with
  | zero => simp
  | succ p ih => simp [wordPow_succ, ih]

/-- Compose an endomorphism `φ : WordMorphism α` on the left with `π : HeteroWordMorphism β α`. -/
def compLeft (φ : WordMorphism α) (π : HeteroWordMorphism β α) : HeteroWordMorphism β α :=
  ⟨fun b ↦ φ.expand (π.mapLetter b)⟩

@[simp]
theorem compLeft_mapLetter (φ : WordMorphism α) (π : HeteroWordMorphism β α) (b : β) :
    (compLeft φ π).mapLetter b = φ.expand (π.mapLetter b) := by rfl

@[simp]
theorem expand_compLeft (φ : WordMorphism α) (π : HeteroWordMorphism β α) (w : List β) :
    (compLeft φ π).expand w = φ.expand (π.expand w) := by
  induction w with
  | nil => simp
  | cons b w ih => simp [ih]

/-- Compose `π : HeteroWordMorphism β α` on the left with an endomorphism `μ : WordMorphism β`. -/
def compRight (π : HeteroWordMorphism β α) (μ : WordMorphism β) : HeteroWordMorphism β α :=
  ⟨fun b ↦ π.expand (μ.mapLetter b)⟩

@[simp]
theorem compRight_mapLetter (π : HeteroWordMorphism β α) (μ : WordMorphism β) (b : β) :
    (compRight π μ).mapLetter b = π.expand (μ.mapLetter b) := by rfl

@[simp]
theorem expand_compRight (π : HeteroWordMorphism β α) (μ : WordMorphism β) (w : List β) :
    (compRight π μ).expand w = π.expand (μ.expand w) := by
  induction w with
  | nil => simp
  | cons b w ih => simp [ih]

end HeteroWordMorphism

/-- View an endomorphism `φ : WordMorphism α` as a `HeteroWordMorphism α α`. -/
def toHeteroMorphism {α : Type u} (φ : WordMorphism α) : HeteroWordMorphism α α :=
  ⟨φ.mapLetter⟩

@[simp]
theorem toHeteroMorphism_mapLetter {α : Type u} (φ : WordMorphism α) (a : α) :
    (toHeteroMorphism φ).mapLetter a = φ.mapLetter a := by rfl

@[simp]
theorem expand_toHeteroMorphism {α : Type u} (φ : WordMorphism α) (w : List α) :
    (toHeteroMorphism φ).expand w = φ.expand w := by
  rw [HeteroWordMorphism.expand_def, WordMorphism.expand_def]
  rfl

/-- A word morphism `φ : WordMorphism α` is primitive if there exists an integer `k ≥ 1` such that
for all letters `a, b ∈ α`, `b` occurs in `φ^k(a)` (`article.tex:324-327`). -/
def IsPrimitiveMorphism {α : Type u} (φ : WordMorphism α) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ a b : α, b ∈ (φ.pow k).mapLetter a

theorem isPrimitiveMorphism_def {α : Type u} (φ : WordMorphism α) :
    IsPrimitiveMorphism φ = (∃ k : ℕ, 1 ≤ k ∧ ∀ a b : α, b ∈ (φ.pow k).mapLetter a) := by rfl

@[simp]
theorem isPrimitiveMorphism_iff {α : Type u} {φ : WordMorphism α} :
    IsPrimitiveMorphism φ ↔ ∃ k : ℕ, 1 ≤ k ∧ ∀ a b : α, b ∈ (φ.pow k).mapLetter a := by rfl

/-- A word morphism `φ` is uniform if `|φ(a)| = |φ(b)|` for all letters `a, b`
(`article.tex:330-331`). -/
def IsUniformMorphism {α : Type u} (φ : WordMorphism α) : Prop :=
  ∀ a b : α, (φ.mapLetter a).length = (φ.mapLetter b).length

theorem isUniformMorphism_def {α : Type u} (φ : WordMorphism α) :
    IsUniformMorphism φ = ∀ a b : α, (φ.mapLetter a).length = (φ.mapLetter b).length := by rfl

@[simp]
theorem isUniformMorphism_iff {α : Type u} {φ : WordMorphism α} :
    IsUniformMorphism φ ↔ ∀ a b : α, (φ.mapLetter a).length = (φ.mapLetter b).length := by rfl

/-- A subset `X ⊆ α^*` is a code if there exists a nonempty alphabet `β` and an injective morphism
`β^* → α^*` whose letter images form `X`, equivalently `expand : List X → List α` is injective
(`article.tex:357-359`). -/
def IsCode {α : Type u} (X : Set (List α)) : Prop :=
  Function.Injective (fun w : List X ↦ (w.map Subtype.val).flatten)

theorem isCode_def {α : Type u} (X : Set (List α)) :
    IsCode X = Function.Injective (fun w : List X ↦ (w.map Subtype.val).flatten) := by rfl

@[simp]
theorem isCode_iff {α : Type u} {X : Set (List α)} :
    IsCode X ↔ Function.Injective (fun w : List X ↦ (w.map Subtype.val).flatten) := by rfl

/-- `φ` is right conjugate to `φ'` (or `φ'` is left conjugate to `φ`), denoted `φ ◁ φ'`, if there
exists a word `w` such that `φ(x) ++ w = w ++ φ'(x)` for all words `x` (equivalently for all
letters `a`, `article.tex:361-370`, equation `\label{FirstCond}`). -/
def IsRightConjugateMorphism {α : Type u} (φ φ' : WordMorphism α) : Prop :=
  ∃ w : List α, ∀ a : α, φ.mapLetter a ++ w = w ++ φ'.mapLetter a

theorem isRightConjugateMorphism_def {α : Type u} (φ φ' : WordMorphism α) :
    IsRightConjugateMorphism φ φ' =
      ∃ w : List α, ∀ a : α, φ.mapLetter a ++ w = w ++ φ'.mapLetter a := by rfl

@[simp]
theorem isRightConjugateMorphism_iff {α : Type u} {φ φ' : WordMorphism α} :
    IsRightConjugateMorphism φ φ' ↔
      ∃ w : List α, ∀ a : α, φ.mapLetter a ++ w = w ++ φ'.mapLetter a := by rfl

/-- `φ'` is left conjugate to `φ` if `φ` is right conjugate to `φ'` (`article.tex:363`). -/
def IsLeftConjugateMorphism {α : Type u} (φ' φ : WordMorphism α) : Prop :=
  IsRightConjugateMorphism φ φ'

/-- Two morphisms `φ` and `φ'` are conjugate if `φ ◁ φ'` or `φ' ◁ φ` (`article.tex:371-375`). -/
def AreConjugateMorphisms {α : Type u} (φ φ' : WordMorphism α) : Prop :=
  IsRightConjugateMorphism φ φ' ∨ IsRightConjugateMorphism φ' φ

theorem areConjugateMorphisms_def {α : Type u} (φ φ' : WordMorphism α) :
    AreConjugateMorphisms φ φ' =
      (IsRightConjugateMorphism φ φ' ∨ IsRightConjugateMorphism φ' φ) := by rfl

@[simp]
theorem areConjugateMorphisms_iff {α : Type u} {φ φ' : WordMorphism α} :
    AreConjugateMorphisms φ φ' ↔
      IsRightConjugateMorphism φ φ' ∨ IsRightConjugateMorphism φ' φ := by rfl

/-- Word-level characterization of `IsRightConjugateMorphism`: `φ(a) w = w φ'(a)` for all letters
`a` iff `φ(x) w = w φ'(x)` for all finite words `x` (`article.tex:366-370`). -/
theorem isRightConjugateMorphism_iff_forall_words {α : Type u} {φ φ' : WordMorphism α} :
    IsRightConjugateMorphism φ φ' ↔
      ∃ w : List α, ∀ x : List α, φ.expand x ++ w = w ++ φ'.expand x := by
  rw [isRightConjugateMorphism_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, fun x ↦ ?_⟩, fun ⟨w, hw⟩ ↦ ⟨w, fun a ↦ by simpa using hw [a]⟩⟩
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [WordMorphism.expand_cons, WordMorphism.expand_cons, List.append_assoc, ih,
      ← List.append_assoc, hw a, List.append_assoc]

/-- A morphism is erasing if the image of at least one letter is the empty word
(`article.tex:377-378`). -/
def IsErasingMorphism {α : Type u} (φ : WordMorphism α) : Prop :=
  ∃ a : α, φ.mapLetter a = []

/-- A morphism is nonerasing if the image of every letter is nonempty (`article.tex:379`). -/
def IsNonerasingMorphism {α : Type u} (φ : WordMorphism α) : Prop :=
  ∀ a : α, φ.mapLetter a ≠ []

@[simp]
theorem isNonerasingMorphism_iff {α : Type u} {φ : WordMorphism α} :
    IsNonerasingMorphism φ ↔ ∀ a : α, φ.mapLetter a ≠ [] := by rfl

/-- First letter map `Fst(φ)(a)` of a nonerasing morphism `φ` (`article.tex:379-381`). -/
def fstLetter {α : Type u} (φ : WordMorphism α) (hφ : IsNonerasingMorphism φ) (a : α) : α :=
  (φ.mapLetter a).head (isNonerasingMorphism_iff.1 hφ a)

theorem fstLetter_def {α : Type u} (φ : WordMorphism α) (hφ : IsNonerasingMorphism φ) (a : α) :
    fstLetter φ hφ a = (φ.mapLetter a).head (isNonerasingMorphism_iff.1 hφ a) := by rfl

/-- Last letter map `Lst(φ)(a)` of a nonerasing morphism `φ` (`article.tex:382-383`). -/
def lstLetter {α : Type u} (φ : WordMorphism α) (hφ : IsNonerasingMorphism φ) (a : α) : α :=
  (φ.mapLetter a).getLast (isNonerasingMorphism_iff.1 hφ a)

theorem lstLetter_def {α : Type u} (φ : WordMorphism α) (hφ : IsNonerasingMorphism φ) (a : α) :
    lstLetter φ hφ a = (φ.mapLetter a).getLast (isNonerasingMorphism_iff.1 hφ a) := by rfl

/-- A morphism `φ` is in class `P` if there exists a palindrome `p` such that for every letter `a`,
`φ(a) = p ++ q_a` for some palindrome `q_a` (`article.tex:98-101`, `410-412`). -/
def IsInClassP {α : Type u} (φ : WordMorphism α) : Prop :=
  ∃ p : List α, p.Palindrome ∧ ∀ a : α, ∃ q : List α, q.Palindrome ∧ φ.mapLetter a = p ++ q

theorem isInClassP_def {α : Type u} (φ : WordMorphism α) :
    IsInClassP φ =
      (∃ p : List α, p.Palindrome ∧
        ∀ a : α, ∃ q : List α, q.Palindrome ∧ φ.mapLetter a = p ++ q) := by rfl

@[simp]
theorem isInClassP_iff {α : Type u} {φ : WordMorphism α} :
    IsInClassP φ ↔
      ∃ p : List α, p.Palindrome ∧
        ∀ a : α, ∃ q : List α, q.Palindrome ∧ φ.mapLetter a = p ++ q := by rfl

/-- A morphism `φ` has a conjugate in class `P` if there exists `φ'` in class `P` such that `φ` and
`φ'` are conjugate (`article.tex:165`, `414`, `418`). -/
def HasConjugateInClassP {α : Type u} (φ : WordMorphism α) : Prop :=
  ∃ φ' : WordMorphism α, AreConjugateMorphisms φ φ' ∧ IsInClassP φ'

theorem hasConjugateInClassP_def {α : Type u} (φ : WordMorphism α) :
    HasConjugateInClassP φ =
      ∃ φ' : WordMorphism α, AreConjugateMorphisms φ φ' ∧ IsInClassP φ' := by rfl

@[simp]
theorem hasConjugateInClassP_iff {α : Type u} {φ : WordMorphism α} :
    HasConjugateInClassP φ ↔
      ∃ φ' : WordMorphism α, AreConjugateMorphisms φ φ' ∧ IsInClassP φ' := by rfl

/-- A word morphism `π : HeteroWordMorphism β α` maps a right-infinite word `w : ℕ → β` to a
right-infinite word `w' : ℕ → α` (`π(w) = w'`, `article.tex:332`) if every finite prefix image
`π(w[0..n))` is a prefix of `w'` and the prefix image lengths grow without bound. -/
def MapsInfiniteWord {β : Type u} {α : Type v}
    (π : HeteroWordMorphism β α) (w : ℕ → β) (w' : ℕ → α) : Prop :=
  (∀ n : ℕ, List.infPrefix w' (π.expand (List.infPrefix w n)).length =
    π.expand (List.infPrefix w n)) ∧
  (∀ m : ℕ, ∃ n : ℕ, m < (π.expand (List.infPrefix w n)).length)

theorem mapsInfiniteWord_def {β : Type u} {α : Type v}
    (π : HeteroWordMorphism β α) (w : ℕ → β) (w' : ℕ → α) :
    MapsInfiniteWord π w w' =
      ((∀ n : ℕ, List.infPrefix w' (π.expand (List.infPrefix w n)).length =
        π.expand (List.infPrefix w n)) ∧
      (∀ m : ℕ, ∃ n : ℕ, m < (π.expand (List.infPrefix w n)).length)) := by rfl

@[simp]
theorem mapsInfiniteWord_iff {β : Type u} {α : Type v}
    {π : HeteroWordMorphism β α} {w : ℕ → β} {w' : ℕ → α} :
    MapsInfiniteWord π w w' ↔
      (∀ n : ℕ, List.infPrefix w' (π.expand (List.infPrefix w n)).length =
        π.expand (List.infPrefix w n)) ∧
      (∀ m : ℕ, ∃ n : ℕ, m < (π.expand (List.infPrefix w n)).length) := by rfl

/-- A morphism `φ : WordMorphism α` belongs to the stabilizer `Stab(w)` of a right-infinite word
`w : ℕ → α` if `φ(w) = w` (`article.tex:438-441`). -/
def MemStabilizer {α : Type u} (w : ℕ → α) (φ : WordMorphism α) : Prop :=
  MapsInfiniteWord (toHeteroMorphism φ) w w

theorem memStabilizer_def {α : Type u} (w : ℕ → α) (φ : WordMorphism α) :
    MemStabilizer w φ = MapsInfiniteWord (toHeteroMorphism φ) w w := by rfl

@[simp]
theorem memStabilizer_iff {α : Type u} {w : ℕ → α} {φ : WordMorphism α} :
    MemStabilizer w φ ↔
      (∀ n : ℕ, List.infPrefix w (φ.expand (List.infPrefix w n)).length =
        φ.expand (List.infPrefix w n)) ∧
      (∀ m : ℕ, ∃ n : ℕ, m < (φ.expand (List.infPrefix w n)).length) := by
  simp [memStabilizer_def]

/-- The stabilizer `Stab(w)` as a set of endomorphisms `WordMorphism α` (`article.tex:438-441`). -/
def StabilizerSet {α : Type u} (w : ℕ → α) : Set (WordMorphism α) :=
  {φ : WordMorphism α | MemStabilizer w φ}

@[simp]
theorem mem_stabilizerSet_iff {α : Type u} {w : ℕ → α} {φ : WordMorphism α} :
    φ ∈ StabilizerSet w ↔ MemStabilizer w φ := by rfl

/-- A right-infinite word `w : ℕ → α` is rigid if its stabilizer `Stab(w)` is cyclic, i.e.
generated by powers of a single morphism `ψ` (`article.tex:441`, `664`). -/
def IsRigidWord {α : Type u} (w : ℕ → α) : Prop :=
  ∃ ψ : WordMorphism α, StabilizerSet w = {φ : WordMorphism α | ∃ k : ℕ, φ = ψ.pow k}

theorem isRigidWord_def {α : Type u} (w : ℕ → α) :
    IsRigidWord w =
      ∃ ψ : WordMorphism α, StabilizerSet w = {φ : WordMorphism α | ∃ k : ℕ, φ = ψ.pow k} := by
  rfl

@[simp]
theorem isRigidWord_iff {α : Type u} {w : ℕ → α} :
    IsRigidWord w ↔
      ∃ ψ : WordMorphism α, StabilizerSet w = {φ : WordMorphism α | ∃ k : ℕ, φ = ψ.pow k} := by
  rfl

/-- **Conjecture 1 (Hof, Knill, Simon; Blondin Massé, Labbé)** (`article.tex:162-166`):
For every finite alphabet `α` and every fixed point `u` of a primitive morphism `γ` on `α`, `u` is
palindromic if and only if there exists a morphism `φ ≠ Id` such that `φ(u) = u` (`φ ∈ Stab(u)`)
and `φ` has a conjugate in class `P`. -/
def HofKnillSimonCorrectedConjecture (α : Type u) : Prop :=
  ∀ (γ : WordMorphism α) (a : α) (ha : γ.IsProlongable a),
    IsPrimitiveMorphism γ →
      (IsPalindromicInfiniteWord (γ.fixedPoint ha) ↔
        ∃ φ ∈ StabilizerSet (γ.fixedPoint ha), φ ≠ WordMorphism.id ∧ HasConjugateInClassP φ)

theorem hofKnillSimonCorrectedConjecture_def (α : Type u) :
    HofKnillSimonCorrectedConjecture α =
      ∀ (γ : WordMorphism α) (a : α) (ha : γ.IsProlongable a),
        IsPrimitiveMorphism γ →
          (IsPalindromicInfiniteWord (γ.fixedPoint ha) ↔
            ∃ φ ∈ StabilizerSet (γ.fixedPoint ha),
              φ ≠ WordMorphism.id ∧ HasConjugateInClassP φ) := by rfl

/-! ### 4. The Ternary Counterexample and Binary Sturmian Factorization (§3) -/

/-- The ternary alphabet `A = {a, b, c}` (`article.tex:451`). -/
inductive TernaryAlphabet : Type
  | a : TernaryAlphabet
  | b : TernaryAlphabet
  | c : TernaryAlphabet
  deriving DecidableEq, Repr

instance instFintypeTernaryAlphabet : Fintype TernaryAlphabet where
  elems := {.a, .b, .c}
  complete x := by cases x <;> decide

/-- The binary alphabet `{x, y}` (`article.tex:558-570`). -/
inductive BinaryAlphabet : Type
  | x : BinaryAlphabet
  | y : BinaryAlphabet
  deriving DecidableEq, Repr

instance instFintypeBinaryAlphabet : Fintype BinaryAlphabet where
  elems := {.x, .y}
  complete z := by cases z <;> decide

/-- The Sturmian generators on `{x, y}` (`article.tex:337-356`, `638-639`):
`E₀ : (x ↦ xy, y ↦ x)`, `E₁ : (x ↦ yx, y ↦ x)`, `E : (x ↦ y, y ↦ x)`. -/
def sturmianGenE0 : WordMorphism BinaryAlphabet where
  mapLetter
    | .x => [.x, .y]
    | .y => [.x]

@[simp]
theorem sturmianGenE0_mapLetter_x : sturmianGenE0.mapLetter .x = [.x, .y] := by rfl

@[simp]
theorem sturmianGenE0_mapLetter_y : sturmianGenE0.mapLetter .y = [.x] := by rfl

/-- Sturmian generator `E₁ : x ↦ yx, y ↦ x` (`article.tex:337-356`). -/
def sturmianGenE1 : WordMorphism BinaryAlphabet where
  mapLetter
    | .x => [.y, .x]
    | .y => [.x]

@[simp]
theorem sturmianGenE1_mapLetter_x : sturmianGenE1.mapLetter .x = [.y, .x] := by rfl

@[simp]
theorem sturmianGenE1_mapLetter_y : sturmianGenE1.mapLetter .y = [.x] := by rfl

/-- Sturmian exchange generator `E : x ↦ y, y ↦ x` (`article.tex:337-356`). -/
def sturmianGenE : WordMorphism BinaryAlphabet where
  mapLetter
    | .x => [.y]
    | .y => [.x]

@[simp]
theorem sturmianGenE_mapLetter_x : sturmianGenE.mapLetter .x = [.y] := by rfl

@[simp]
theorem sturmianGenE_mapLetter_y : sturmianGenE.mapLetter .y = [.x] := by rfl

/-- The monoid of Sturmian morphisms generated by `sturmianGenE0`, `sturmianGenE1`, and
`sturmianGenE` (`article.tex:337-356`). -/
inductive IsSturmianMorphism : WordMorphism BinaryAlphabet → Prop
  | id : IsSturmianMorphism WordMorphism.id
  | genE0 : IsSturmianMorphism sturmianGenE0
  | genE1 : IsSturmianMorphism sturmianGenE1
  | genE : IsSturmianMorphism sturmianGenE
  | comp {ψ φ : WordMorphism BinaryAlphabet} :
      IsSturmianMorphism ψ → IsSturmianMorphism φ → IsSturmianMorphism (ψ.comp φ)

/-- The ternary counterexample morphism `γ : a ↦ aca, b ↦ cab, c ↦ b` (`article.tex:451-454`). -/
def gammaMorphism : WordMorphism TernaryAlphabet where
  mapLetter
    | .a => [.a, .c, .a]
    | .b => [.c, .a, .b]
    | .c => [.b]

@[simp]
theorem gammaMorphism_mapLetter_a : gammaMorphism.mapLetter .a = [.a, .c, .a] := by rfl

@[simp]
theorem gammaMorphism_mapLetter_b : gammaMorphism.mapLetter .b = [.c, .a, .b] := by rfl

@[simp]
theorem gammaMorphism_mapLetter_c : gammaMorphism.mapLetter .c = [.b] := by rfl

private lemma length_gammaMorphism_expand_ge (w : List TernaryAlphabet) :
    w.length ≤ (gammaMorphism.expand w).length := by
  induction w with
  | nil => simp
  | cons s w ih =>
    cases s <;> simp only [WordMorphism.expand_cons, gammaMorphism_mapLetter_a,
      gammaMorphism_mapLetter_b, gammaMorphism_mapLetter_c, List.length_append,
      List.length_cons, List.length_nil] <;> omega

private lemma prefix_a_gammaMorphism_iterWord (k : ℕ) :
    [.a] <+: gammaMorphism.iterWord .a k := by
  induction k with
  | zero =>
    rw [WordMorphism.iterWord_zero]
  | succ m ihm =>
    rw [WordMorphism.iterWord_succ]
    have hstep : [.a] <+: gammaMorphism.expand [.a] := ⟨[.c, .a], rfl⟩
    exact hstep.trans (gammaMorphism.expand_prefix_of_prefix ihm)

private lemma length_gammaMorphism_iterWord_a (k : ℕ) :
    2 * k + 1 ≤ (gammaMorphism.iterWord .a k).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [WordMorphism.iterWord_succ]
    rcases prefix_a_gammaMorphism_iterWord k with ⟨t, ht⟩
    have hlen : (gammaMorphism.iterWord .a k).length = t.length + 1 := by
      rw [← ht]; simp
    have hexp : (gammaMorphism.expand (gammaMorphism.iterWord .a k)).length =
        (gammaMorphism.expand t).length + 3 := by
      rw [← ht, WordMorphism.expand_append]; simp
    have hge := length_gammaMorphism_expand_ge t
    omega

/-- `γ` is prolongable at `a` (`article.tex:455`). -/
theorem isProlongable_gammaMorphism : gammaMorphism.IsProlongable .a := by
  refine ⟨⟨[.c, .a], rfl⟩, fun n ↦ ⟨n, ?_⟩⟩
  have h := length_gammaMorphism_iterWord_a n
  omega

/-- The right-infinite fixed point `x_γ` of `γ` starting with `a` (`article.tex:455-461`). -/
noncomputable def xGamma : ℕ → TernaryAlphabet :=
  gammaMorphism.fixedPoint isProlongable_gammaMorphism

theorem xGamma_def : xGamma = gammaMorphism.fixedPoint isProlongable_gammaMorphism := by rfl

/-- The sequence of palindromes `(p_k)_{k ≥ 0}` defined by `p_0 = b` and `p_{k+1} = γ(ca p_k)`
(`article.tex:474-481`). -/
def pWord : ℕ → List TernaryAlphabet
  | 0 => [.b]
  | k + 1 => gammaMorphism.expand ([.c, .a] ++ pWord k)

@[simp]
theorem pWord_zero : pWord 0 = [.b] := by rfl

@[simp]
theorem pWord_succ (k : ℕ) :
    pWord (k + 1) = gammaMorphism.expand ([.c, .a] ++ pWord k) := by rfl

/-- The word `p_{k-1} aca` for `k ≥ 0`, realizing `p_{-1} aca = a^{-1} aca = ca` at `k = 0` and
`p_m ++ [a, c, a]` at `k = m + 1` (`article.tex:476`, `502`, `520`). -/
def pPrevAca : ℕ → List TernaryAlphabet
  | 0 => [.c, .a]
  | k + 1 => pWord k ++ [.a, .c, .a]

@[simp]
theorem pPrevAca_zero : pPrevAca 0 = [.c, .a] := by rfl

@[simp]
theorem pPrevAca_succ (k : ℕ) : pPrevAca (k + 1) = pWord k ++ [.a, .c, .a] := by rfl

/-- The binary Sturmian morphism `μ : x ↦ xy, y ↦ xxy` (`article.tex:559-563`). -/
def muMorphism : WordMorphism BinaryAlphabet where
  mapLetter
    | .x => [.x, .y]
    | .y => [.x, .x, .y]

@[simp]
theorem muMorphism_mapLetter_x : muMorphism.mapLetter .x = [.x, .y] := by rfl

@[simp]
theorem muMorphism_mapLetter_y : muMorphism.mapLetter .y = [.x, .x, .y] := by rfl

private lemma length_muMorphism_expand_ge (w : List BinaryAlphabet) :
    2 * w.length ≤ (muMorphism.expand w).length := by
  induction w with
  | nil => simp
  | cons s w ih =>
    cases s <;> simp only [WordMorphism.expand_cons, muMorphism_mapLetter_x,
      muMorphism_mapLetter_y, List.length_append, List.length_cons, List.length_nil] <;> omega

private lemma length_muMorphism_iterWord_x (k : ℕ) :
    2 ^ k ≤ (muMorphism.iterWord .x k).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [WordMorphism.iterWord_succ, Nat.pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 2 ih).trans (length_muMorphism_expand_ge _)

/-- `μ` is prolongable at `x` (`article.tex:572`). -/
theorem isProlongable_muMorphism : muMorphism.IsProlongable .x := by
  refine ⟨⟨[.y], rfl⟩, fun n ↦ ⟨n + 1, ?_⟩⟩
  have h1 : n < 2 ^ (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) Nat.lt_two_pow_self.le
  exact lt_of_lt_of_le h1 (length_muMorphism_iterWord_x (n + 1))

/-- The right-infinite fixed point `w_μ` of `μ` starting with `x` (`article.tex:572-578`). -/
noncomputable def wMu : ℕ → BinaryAlphabet :=
  muMorphism.fixedPoint isProlongable_muMorphism

theorem wMu_def : wMu = muMorphism.fixedPoint isProlongable_muMorphism := by rfl

/-- The coding morphism `π : x ↦ ac, y ↦ ab` (`article.tex:566-570`). -/
def piMorphism : HeteroWordMorphism BinaryAlphabet TernaryAlphabet where
  mapLetter
    | .x => [.a, .c]
    | .y => [.a, .b]

@[simp]
theorem piMorphism_mapLetter_x : piMorphism.mapLetter .x = [.a, .c] := by rfl

@[simp]
theorem piMorphism_mapLetter_y : piMorphism.mapLetter .y = [.a, .b] := by rfl

/-- The erasing `k = 0` stabilizer morphism `φ₀ : a ↦ ε, b ↦ ab, c ↦ ac` (`article.tex:680`,
`893`; see `README.md`, `## Formalization Notes`). -/
def stabK0ErasingMorphism : WordMorphism TernaryAlphabet where
  mapLetter
    | .a => []
    | .b => [.a, .b]
    | .c => [.a, .c]

@[simp]
theorem stabK0ErasingMorphism_mapLetter_a : stabK0ErasingMorphism.mapLetter .a = [] := by rfl

@[simp]
theorem stabK0ErasingMorphism_mapLetter_b :
    stabK0ErasingMorphism.mapLetter .b = [.a, .b] := by rfl

@[simp]
theorem stabK0ErasingMorphism_mapLetter_c :
    stabK0ErasingMorphism.mapLetter .c = [.a, .c] := by rfl

/-- The four `k = 1` stabilizer morphisms `γ₀, γ₁, γ₂, γ₃ = γ` (`article.tex:681-707`). -/
def gamma0Morphism : WordMorphism TernaryAlphabet where
  mapLetter
    | .a => []
    | .b => [.a, .c, .a, .c, .a, .b]
    | .c => [.a, .c, .a, .b]

@[simp]
theorem gamma0Morphism_mapLetter_a : gamma0Morphism.mapLetter .a = [] := by rfl

@[simp]
theorem gamma0Morphism_mapLetter_b :
    gamma0Morphism.mapLetter .b = [.a, .c, .a, .c, .a, .b] := by rfl

@[simp]
theorem gamma0Morphism_mapLetter_c :
    gamma0Morphism.mapLetter .c = [.a, .c, .a, .b] := by rfl

/-- `γ₁ : a ↦ a, b ↦ cacab, c ↦ cab` (`article.tex:689-694`). -/
def gamma1Morphism : WordMorphism TernaryAlphabet where
  mapLetter
    | .a => [.a]
    | .b => [.c, .a, .c, .a, .b]
    | .c => [.c, .a, .b]

@[simp]
theorem gamma1Morphism_mapLetter_a : gamma1Morphism.mapLetter .a = [.a] := by rfl

@[simp]
theorem gamma1Morphism_mapLetter_b :
    gamma1Morphism.mapLetter .b = [.c, .a, .c, .a, .b] := by rfl

@[simp]
theorem gamma1Morphism_mapLetter_c :
    gamma1Morphism.mapLetter .c = [.c, .a, .b] := by rfl

/-- `γ₂ : a ↦ ac, b ↦ acab, c ↦ ab` (`article.tex:695-700`). -/
def gamma2Morphism : WordMorphism TernaryAlphabet where
  mapLetter
    | .a => [.a, .c]
    | .b => [.a, .c, .a, .b]
    | .c => [.a, .b]

@[simp]
theorem gamma2Morphism_mapLetter_a : gamma2Morphism.mapLetter .a = [.a, .c] := by rfl

@[simp]
theorem gamma2Morphism_mapLetter_b :
    gamma2Morphism.mapLetter .b = [.a, .c, .a, .b] := by rfl

@[simp]
theorem gamma2Morphism_mapLetter_c : gamma2Morphism.mapLetter .c = [.a, .b] := by rfl

/-- `γ₃ = γ : a ↦ aca, b ↦ cab, c ↦ b` (`article.tex:701-706`). -/
def gamma3Morphism : WordMorphism TernaryAlphabet := gammaMorphism

theorem gamma3Morphism_def : gamma3Morphism = gammaMorphism := by rfl

end Papers.arxiv_1307_1589
