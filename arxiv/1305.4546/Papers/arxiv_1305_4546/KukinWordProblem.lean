module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqun Chen, Yu Li, Qingyan Tang,
   "Gr\"obner-Shirshov bases for some Lie algebras", arXiv:1305.4546,
   https://arxiv.org/abs/1305.4546. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.LyndonShirshov.CompositionDiamond
public import Mathlib.Computability.Reduce
public import Papers.arxiv_1305_4546.KukinGSB

/-!
# Kukin's Embedding and Word-Problem Reduction (`t4.12`)

Proof of Corollary `t4.12` and the undecidable word-problem reduction from Section 3 of Yuqun Chen,
Yu Li, and Qingyan Tang, "Gr\"obner-Shirshov bases for some Lie algebras" (`arXiv:1305.4546`),
together with a concrete intended-domain benchmark witness over `ℤ`.

## Main declarations

- `leftNormedHat`, `kukinCongrOfLieIdeal`, `lieSpan_kukinGSBSet_eq`.
- `kukin_word_eq_iff`, `kukin_word_eq_iff_field`, `kukin_word_eq_iff_int`.
- `KukinLieExpr`, `KukinLieExpr.eval`, `eval_surjective`, `encodeKukinLieExpr`,
  `decodeKukinLieExpr`, `decode_encodeKukinLieExpr`, `leftNormedExpr`,
  `kukinMonoidWordProblem`, `kukinLieWordProblem`, `kukin_wordProblem_oneOneReducible`,
  `kukin_wordProblem_manyOneReducible`, `kukin_wordProblem_undecidable`,
  `kukin_commMonoid_witness_int`.

## Source correspondence

`main.tex`, Corollary `\label{t4.12}` and lines 341–380.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1305_4546

open FreeLieAlgebra (toMonoidAlgebra
  isLieGrobnerShirshovBasis_iff_forall_leadingWord_mem_lieSpan)
open MonoidAlgebra (leadingWord)
open FreeMonoid (toDegLex ofDegLex)

/-! ### Ideal equality and Kukin's word-problem equivalence (`t4.12`) -/

section IdealEqualityAndEmbedding

open scoped FreeMonoid.DegLex

/-- Left-normed Lie bracketing by hatted generators `embedHatBool` along a `List Bool`. -/
@[expose] noncomputable def leftNormedHat (K : Type*) [CommRing K]
    (p : FreeLieAlgebra K KukinGen) (l : List Bool) : FreeLieAlgebra K KukinGen :=
  l.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedHatBool b)⁆) p

lemma leftNormedHat_def (K : Type*) [CommRing K] (p : FreeLieAlgebra K KukinGen) (l : List Bool) :
    leftNormedHat K p l =
      l.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedHatBool b)⁆) p := rfl
@[simp] lemma leftNormedHat_nil (K : Type*) [CommRing K] (p : FreeLieAlgebra K KukinGen) :
    leftNormedHat K p [] = p := rfl
@[simp] lemma leftNormedHat_append (K : Type*) [CommRing K]
    (p : FreeLieAlgebra K KukinGen) (l₁ l₂ : List Bool) :
    leftNormedHat K p (l₁ ++ l₂) = leftNormedHat K (leftNormedHat K p l₁) l₂ := by
  simp only [leftNormedHat_def, List.foldl_append]

private lemma leftNormedHat_sub (K : Type*) [CommRing K]
    (p q : FreeLieAlgebra K KukinGen) (l : List Bool) :
    leftNormedHat K (p - q) l = leftNormedHat K p l - leftNormedHat K q l := by
  induction l generalizing p q with
  | nil => rfl
  | cons _ _ ih => simp only [leftNormedHat_def, List.foldl_cons, sub_lie]; exact ih _ _

private lemma leftNormedHat_mem_lieIdeal {K : Type*} [CommRing K]
    (I : LieIdeal K (FreeLieAlgebra K KukinGen)) {p : FreeLieAlgebra K KukinGen}
    (hp : p ∈ I) (l : List Bool) : leftNormedHat K p l ∈ I := by
  induction l generalizing p with
  | nil => exact hp
  | cons _ _ ih =>
    simp only [leftNormedHat_def, List.foldl_cons]
    exact ih (by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hp))

private lemma leftNormed_of_mul_sub_hat_mem (K : Type*) [CommRing K] (c : Bool)
    (p : FreeMonoid Bool) :
    leftNormed K (FreeLieAlgebra.of K KukinGen.z) (FreeMonoid.of c * p) -
        ⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) p, FreeLieAlgebra.of K (embedHatBool c)⁆ ∈
      LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRel1 K ∪ kukinRel2 K) := by
  set I₁₂ := LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRel1 K ∪ kukinRel2 K)
  induction p using freeMonoid_mulRecOnRight with
  | one =>
    simp only [mul_one, leftNormed_of, leftNormed_one]
    rw [← lie_skew _ (FreeLieAlgebra.of K (embedHatBool c)), sub_neg_eq_add, add_comm]
    exact LieSubmodule.subset_lieSpan (Or.inr ⟨c, rfl⟩)
  | mul_of p' b ih =>
    have hL : leftNormed K (FreeLieAlgebra.of K KukinGen.z)
        (FreeMonoid.of c * (p' * FreeMonoid.of b)) =
        ⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) (FreeMonoid.of c * p'),
          FreeLieAlgebra.of K (embedBool b)⁆ := by
      rw [← mul_assoc, leftNormed_mul, leftNormed_of]
    have hR : ⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) (p' * FreeMonoid.of b),
          FreeLieAlgebra.of K (embedHatBool c)⁆ =
        ⁅⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) p', FreeLieAlgebra.of K (embedBool b)⁆,
          FreeLieAlgebra.of K (embedHatBool c)⁆ := by
      rw [leftNormed_mul, leftNormed_of]
    rw [hL, hR]
    have hjac : ⁅⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) p',
          FreeLieAlgebra.of K (embedBool b)⁆, FreeLieAlgebra.of K (embedHatBool c)⁆ =
        ⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) p',
          ⁅FreeLieAlgebra.of K (embedBool b), FreeLieAlgebra.of K (embedHatBool c)⁆⁆ +
          ⁅⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) p',
            FreeLieAlgebra.of K (embedHatBool c)⁆, FreeLieAlgebra.of K (embedBool b)⁆ := by
      rw [lie_lie, ← lie_skew (FreeLieAlgebra.of K (embedBool b))
        ⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) p',
          FreeLieAlgebra.of K (embedHatBool c)⁆, sub_neg_eq_add]
    rw [hjac, ← sub_sub, sub_right_comm, ← sub_lie]
    have h1 : ⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) (FreeMonoid.of c * p') -
        ⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) p', FreeLieAlgebra.of K (embedHatBool c)⁆,
        FreeLieAlgebra.of K (embedBool b)⁆ ∈ I₁₂ := by
      rw [← lie_skew]; exact I₁₂.neg_mem (I₁₂.lie_mem ih)
    have h2 : ⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) p',
        ⁅FreeLieAlgebra.of K (embedBool b), FreeLieAlgebra.of K (embedHatBool c)⁆⁆ ∈ I₁₂ := by
      rw [← lie_skew (FreeLieAlgebra.of K (embedBool b))]
      exact I₁₂.lie_mem (I₁₂.neg_mem (LieSubmodule.subset_lieSpan (Or.inl ⟨c, b, rfl⟩)))
    exact sub_mem h1 h2

private lemma leftNormed_mul_sub_leftNormedHat_mem (K : Type*) [CommRing K]
    (a p : FreeMonoid Bool) :
    leftNormed K (FreeLieAlgebra.of K KukinGen.z) (a * p) -
        leftNormedHat K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) p) a.toList.reverse ∈
      LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRel1 K ∪ kukinRel2 K) := by
  set I₁₂ := LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRel1 K ∪ kukinRel2 K)
  induction a using FreeMonoid.mulRecOn with
  | one => simp
  | of_mul c a' ih =>
    rw [mul_assoc, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.reverse_cons, leftNormedHat_append, leftNormedHat_def, List.foldl_cons, List.foldl_nil]
    have hstep1 := leftNormed_of_mul_sub_hat_mem K c (a' * p)
    have hstep2 : ⁅leftNormed K (FreeLieAlgebra.of K KukinGen.z) (a' * p),
        FreeLieAlgebra.of K (embedHatBool c)⁆ -
        ⁅leftNormedHat K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) p) a'.toList.reverse,
          FreeLieAlgebra.of K (embedHatBool c)⁆ ∈ I₁₂ := by
      rw [← sub_lie, ← lie_skew]; exact I₁₂.neg_mem (I₁₂.lie_mem ih)
    simpa only [sub_add_sub_cancel] using add_mem hstep1 hstep2

/-- Congruence on `FreeMonoid Bool` defined by equality of left-normed bracketings in
`KukinLieAlgebra K relU relV`. -/
noncomputable def kukinCongrOfLieIdeal (K : Type*) [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) : Con (FreeMonoid Bool) where
  r u v := leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
      leftNormed K (FreeLieAlgebra.of K KukinGen.z) v ∈
    LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)
  iseqv :=
    { refl := fun _ ↦ by simp
      symm := fun h ↦ by rw [← neg_sub]; exact neg_mem h
      trans := fun h₁ h₂ ↦ by simpa only [sub_add_sub_cancel] using add_mem h₁ h₂ }
  mul' := by
    intro u₁ v₁ u₂ v₂ h₁ h₂
    set J := LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)
    have h12_le : LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRel1 K ∪ kukinRel2 K) ≤
        J := LieSubmodule.lieSpan_mono
      (Set.union_subset (fun _ h ↦ Or.inl (Or.inl h)) (fun _ h ↦ Or.inl (Or.inr h)))
    have hright : leftNormed K (FreeLieAlgebra.of K KukinGen.z) (u₁ * u₂) -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₁ * u₂) ∈ J := by
      rw [leftNormed_mul, leftNormed_mul, ← leftNormed_sub]; exact leftNormed_mem_lieIdeal J h₁ u₂
    have hleft : leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₁ * u₂) -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₁ * v₂) ∈ J := by
      have ha1 := h12_le (leftNormed_mul_sub_leftNormedHat_mem K v₁ u₂)
      have ha2 := h12_le (leftNormed_mul_sub_leftNormedHat_mem K v₁ v₂)
      have hhat : leftNormedHat K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u₂)
            v₁.toList.reverse -
          leftNormedHat K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) v₂)
            v₁.toList.reverse ∈ J := by
        rw [← leftNormedHat_sub]; exact leftNormedHat_mem_lieIdeal J h₂ v₁.toList.reverse
      rw [show leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₁ * u₂) -
          leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₁ * v₂) =
          (leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₁ * u₂) -
            leftNormedHat K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u₂) v₁.toList.reverse) +
          (leftNormedHat K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u₂) v₁.toList.reverse -
            leftNormedHat K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) v₂) v₁.toList.reverse) -
          (leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₁ * v₂) -
            leftNormedHat K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) v₂) v₁.toList.reverse) by
        abel]
      exact sub_mem (add_mem ha1 hhat) ha2
    simpa only [sub_add_sub_cancel] using add_mem hright hleft

private lemma leftNormed_sub_mem_lieSpan_of_conGen {K : Type*} [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) {u v : FreeMonoid Bool}
    (huv : conGen (kukinMonoidRels relU relV) u v) :
    leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) v ∈
      LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV) := by
  have hle : conGen (kukinMonoidRels relU relV) ≤ kukinCongrOfLieIdeal K relU relV := by
    rw [Con.conGen_le]; rintro a b ⟨i, rfl, rfl⟩
    exact LieSubmodule.subset_lieSpan (Or.inr ⟨i, rfl⟩)
  exact hle huv

/-- The Gröbner–Shirshov basis `kukinGSBSet K relU relV` generates the exact same Lie ideal as
`kukinRelSet K relU relV`. -/
theorem lieSpan_kukinGSBSet_eq (K : Type*) [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) :
    LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinGSBSet K relU relV) =
      LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV) := by
  apply le_antisymm
  · rw [LieSubmodule.lieSpan_le]
    rintro p ((⟨c, b, rfl⟩ | ⟨c, rfl⟩) | ⟨u, v, huv, _, rfl⟩)
    · exact LieSubmodule.subset_lieSpan (Or.inl (Or.inl ⟨c, b, rfl⟩))
    · exact LieSubmodule.subset_lieSpan (Or.inl (Or.inr ⟨c, rfl⟩))
    · exact leftNormed_sub_mem_lieSpan_of_conGen relU relV huv
  · rw [LieSubmodule.lieSpan_le]
    rintro p ((⟨c, b, rfl⟩ | ⟨c, rfl⟩) | ⟨i, rfl⟩)
    · exact LieSubmodule.subset_lieSpan (Or.inl (Or.inl ⟨c, b, rfl⟩))
    · exact LieSubmodule.subset_lieSpan (Or.inl (Or.inr ⟨c, rfl⟩))
    · rcases lt_trichotomy (toDegLex (relV i)) (toDegLex (relU i)) with hlt | heq | hgt
      · exact LieSubmodule.subset_lieSpan (Or.inr
          ⟨relU i, relV i, ConGen.Rel.of _ _ ⟨i, rfl, rfl⟩, hlt, rfl⟩)
      · obtain heq' : relV i = relU i := toDegLex.injective heq
        rw [heq', sub_self]; exact zero_mem _
      · rw [← neg_sub]
        exact neg_mem (LieSubmodule.subset_lieSpan (Or.inr
          ⟨relV i, relU i, (ConGen.Rel.of _ _ ⟨i, rfl, rfl⟩).symm, hgt, rfl⟩))

private lemma min_conGen_eq_of_mkQ_eq {K : Type*} [CommRing K] [Nontrivial K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) {c₁ c₂ : FreeMonoid Bool}
    (hmin : ∀ c : FreeMonoid Bool, conGen (kukinMonoidRels relU relV) c₁ c →
      toDegLex c₁ ≤ toDegLex c)
    (hlt : toDegLex c₂ < toDegLex c₁)
    (hmem : leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₁ -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₂ ∈
      LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)) : False := by
  rw [← lieSpan_kukinGSBSet_eq] at hmem
  have hgs := isLieGrobnerShirshovBasis_kukinGSBSet K relU relV
  have hlead := (isLieGrobnerShirshovBasis_iff_forall_leadingWord_mem_lieSpan
    hgs.isLieMonicSet).mp hgs
  set f := leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₁ -
    leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₂
  have hf_monic := (kukinRel3Prime_monic K hlt).1
  have hlf : leadingWord (toMonoidAlgebra K f) hf_monic.ne_zero =
      FreeMonoid.of KukinGen.z * embedWord c₁ := (kukinRel3Prime_monic K hlt).2 _
  obtain ⟨s, hsS, hs, a, b, hEq⟩ := hlead f hmem hf_monic.ne_zero
  rw [hlf] at hEq
  rcases kukinGSBSet_leadingWord_cases hsS hs with
    ⟨c, _, _, hls⟩ | ⟨c, _, hls⟩ | ⟨u₀, v₀, hρ₀, hvu₀, _, hls⟩
  · have hm : embedHatBool c ∈ (FreeMonoid.of KukinGen.z * embedWord c₁).toList := by
      rw [hEq, hls]; simp [FreeMonoid.toList_mul]
    exact lt_irrefl _ (lt_embedHatBool_of_mem_toList_z_mul_embedWord c c₁ hm)
  · have hm : embedHatBool c ∈ (FreeMonoid.of KukinGen.z * embedWord c₁).toList := by
      rw [hEq, hls]; simp [FreeMonoid.toList_mul]
    exact lt_irrefl _ (lt_embedHatBool_of_mem_toList_z_mul_embedWord c c₁ hm)
  · rw [hls] at hEq
    obtain ⟨_, e, _, heq_c₁⟩ := split_z_embedWord hEq
    have hρ' : conGen (kukinMonoidRels relU relV) c₁ (v₀ * e) := by
      rw [heq_c₁]; exact (conGen (kukinMonoidRels relU relV)).mul hρ₀
        ((conGen (kukinMonoidRels relU relV)).refl e)
    have hlt' : toDegLex (v₀ * e) < toDegLex c₁ := by
      rw [heq_c₁]; simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_right hvu₀ (toDegLex e)
    exact lt_irrefl _ (hlt'.trans_le (hmin (v₀ * e) hρ'))

/-- **Kukin's theorem (`t4.12`)**: two words `u, v : FreeMonoid Bool` represent the same element in
the presented semigroup `P = sgp⟨x, y | u_i = v_i, i ∈ I⟩` if and only if `⌊z u⌋ = ⌊z v⌋` in the
Kukin Lie algebra `KukinLieAlgebra K relU relV`, over any nontrivial commutative ring `K`. -/
theorem kukin_word_eq_iff (K : Type*) [CommRing K] [Nontrivial K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) (u v : FreeMonoid Bool) :
    PresentedMonoid.mk (kukinMonoidRels relU relV) u =
        PresentedMonoid.mk (kukinMonoidRels relU relV) v ↔
      (LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)).mkQ
          (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u) =
        (LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)).mkQ
          (leftNormed K (FreeLieAlgebra.of K KukinGen.z) v) := by
  let ρ := conGen (kukinMonoidRels relU relV)
  let J := LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)
  constructor
  · intro h
    rw [PresentedMonoid.mk_eq_mk_iff] at h
    have hmem := leftNormed_sub_mem_lieSpan_of_conGen (K := K) relU relV h
    rw [← sub_eq_zero, ← map_sub]
    change J.toSubmodule.mkQ _ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hmem
  · intro hmk
    rw [PresentedMonoid.mk_eq_mk_iff]
    have hmem : leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) v ∈ J := by
      have h0 : J.toSubmodule.mkQ (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
          leftNormed K (FreeLieAlgebra.of K KukinGen.z) v) = 0 := by
        rw [map_sub, sub_eq_zero]; exact hmk
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨c₁_d, hc₁_mem, hc₁_min⟩ := exists_minimal_of_wellFoundedLT
      (fun d : FreeMonoid.DegLex Bool ↦ ρ u (ofDegLex d)) ⟨toDegLex u, ρ.refl u⟩
    obtain ⟨c₂_d, hc₂_mem, hc₂_min⟩ := exists_minimal_of_wellFoundedLT
      (fun d : FreeMonoid.DegLex Bool ↦ ρ v (ofDegLex d)) ⟨toDegLex v, ρ.refl v⟩
    set c₁ := ofDegLex c₁_d
    set c₂ := ofDegLex c₂_d
    have hmin₁ : ∀ c, ρ c₁ c → toDegLex c₁ ≤ toDegLex c := fun c hcc ↦ by
      by_contra! hlt
      have hlt' : toDegLex c < c₁_d := by simpa only [c₁, FreeMonoid.toDegLex_ofDegLex] using hlt
      exact (hc₁_min (hc₁_mem.trans hcc) hlt'.le).not_gt hlt'
    have hmin₂ : ∀ c, ρ c₂ c → toDegLex c₂ ≤ toDegLex c := fun c hcc ↦ by
      by_contra! hlt
      have hlt' : toDegLex c < c₂_d := by simpa only [c₂, FreeMonoid.toDegLex_ofDegLex] using hlt
      exact (hc₂_min (hc₂_mem.trans hcc) hlt'.le).not_gt hlt'
    have hmem_c : leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₁ -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₂ ∈ J := by
      rw [show leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₁ -
          leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₂ =
          (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
            leftNormed K (FreeLieAlgebra.of K KukinGen.z) v) -
          (leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
            leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₁) +
          (leftNormed K (FreeLieAlgebra.of K KukinGen.z) v -
            leftNormed K (FreeLieAlgebra.of K KukinGen.z) c₂) by abel]
      exact add_mem (sub_mem hmem (leftNormed_sub_mem_lieSpan_of_conGen relU relV hc₁_mem))
        (leftNormed_sub_mem_lieSpan_of_conGen relU relV hc₂_mem)
    rcases lt_trichotomy c₁_d c₂_d with hlt | heq | hgt
    · have hlt' : toDegLex c₁ < toDegLex c₂ := by
        simpa only [c₁, c₂, FreeMonoid.toDegLex_ofDegLex] using hlt
      exact False.elim (min_conGen_eq_of_mkQ_eq relU relV hmin₂ hlt'
        (by rw [← neg_sub]; exact neg_mem hmem_c))
    · have hc_eq : c₁ = c₂ := congrArg ofDegLex heq
      exact hc₁_mem.trans (by rw [hc_eq]; exact hc₂_mem.symm)
    · have hgt' : toDegLex c₂ < toDegLex c₁ := by
        simpa only [c₁, c₂, FreeMonoid.toDegLex_ofDegLex] using hgt
      exact False.elim (min_conGen_eq_of_mkQ_eq relU relV hmin₁ hgt' hmem_c)

/-- Field specialization of Kukin's word-problem equivalence `kukin_word_eq_iff`. -/
theorem kukin_word_eq_iff_field (k : Type*) [Field k] {I : Type*}
    (relU relV : I → FreeMonoid Bool) (u v : FreeMonoid Bool) :
    PresentedMonoid.mk (kukinMonoidRels relU relV) u =
        PresentedMonoid.mk (kukinMonoidRels relU relV) v ↔
      (LieSubmodule.lieSpan k (FreeLieAlgebra k KukinGen) (kukinRelSet k relU relV)).mkQ
          (leftNormed k (FreeLieAlgebra.of k KukinGen.z) u) =
        (LieSubmodule.lieSpan k (FreeLieAlgebra k KukinGen) (kukinRelSet k relU relV)).mkQ
          (leftNormed k (FreeLieAlgebra.of k KukinGen.z) v) :=
  kukin_word_eq_iff k relU relV u v

/-- Integer specialization of Kukin's word-problem equivalence `kukin_word_eq_iff`. -/
theorem kukin_word_eq_iff_int {I : Type*} (relU relV : I → FreeMonoid Bool)
    (u v : FreeMonoid Bool) :
    PresentedMonoid.mk (kukinMonoidRels relU relV) u =
        PresentedMonoid.mk (kukinMonoidRels relU relV) v ↔
      (LieSubmodule.lieSpan ℤ (FreeLieAlgebra ℤ KukinGen) (kukinRelSet ℤ relU relV)).mkQ
          (leftNormed ℤ (FreeLieAlgebra.of ℤ KukinGen.z) u) =
        (LieSubmodule.lieSpan ℤ (FreeLieAlgebra ℤ KukinGen) (kukinRelSet ℤ relU relV)).mkQ
          (leftNormed ℤ (FreeLieAlgebra.of ℤ KukinGen.z) v) :=
  kukin_word_eq_iff ℤ relU relV u v

end IdealEqualityAndEmbedding

/-! ### Word-problem reduction and concrete benchmark witness -/

section WordProblemAndWitness

/-- Paper-local AST for Lie polynomials in `FreeLieAlgebra K KukinGen`. -/
inductive KukinLieExpr (K : Type*) : Type _
  | zero : KukinLieExpr K
  | of : KukinGen → KukinLieExpr K
  | neg : KukinLieExpr K → KukinLieExpr K
  | smul : K → KukinLieExpr K → KukinLieExpr K
  | add : KukinLieExpr K → KukinLieExpr K → KukinLieExpr K
  | lie : KukinLieExpr K → KukinLieExpr K → KukinLieExpr K
  deriving DecidableEq, Repr

/-- Evaluation of a formal Lie expression `KukinLieExpr K` in `FreeLieAlgebra K KukinGen`. -/
@[expose] noncomputable def KukinLieExpr.eval (K : Type*) [CommRing K] :
    KukinLieExpr K → FreeLieAlgebra K KukinGen
  | .zero => 0 | .of a => FreeLieAlgebra.of K a | .neg e => -(eval K e)
  | .smul c e => c • (eval K e) | .add e₁ e₂ => eval K e₁ + eval K e₂
  | .lie e₁ e₂ => ⁅eval K e₁, eval K e₂⁆

lemma KukinLieExpr.eval_def (K : Type*) [CommRing K] (e : KukinLieExpr K) :
    e.eval K = match e with
      | .zero => 0 | .of a => FreeLieAlgebra.of K a | .neg e' => -(e'.eval K)
      | .smul c e' => c • (e'.eval K) | .add e₁ e₂ => e₁.eval K + e₂.eval K
      | .lie e₁ e₂ => ⁅e₁.eval K, e₂.eval K⁆ := by cases e <;> rfl

@[simp] lemma KukinLieExpr.eval_zero (K : Type*) [CommRing K] :
    (KukinLieExpr.zero : KukinLieExpr K).eval K = 0 := rfl
@[simp] lemma KukinLieExpr.eval_of (K : Type*) [CommRing K] (a : KukinGen) :
    (KukinLieExpr.of a : KukinLieExpr K).eval K = FreeLieAlgebra.of K a := rfl
@[simp] lemma KukinLieExpr.eval_neg (K : Type*) [CommRing K] (e : KukinLieExpr K) :
    (KukinLieExpr.neg e).eval K = -(e.eval K) := rfl
@[simp] lemma KukinLieExpr.eval_smul (K : Type*) [CommRing K] (c : K) (e : KukinLieExpr K) :
    (KukinLieExpr.smul c e).eval K = c • (e.eval K) := rfl
@[simp] lemma KukinLieExpr.eval_add (K : Type*) [CommRing K] (e₁ e₂ : KukinLieExpr K) :
    (KukinLieExpr.add e₁ e₂).eval K = e₁.eval K + e₂.eval K := rfl
@[simp] lemma KukinLieExpr.eval_lie (K : Type*) [CommRing K] (e₁ e₂ : KukinLieExpr K) :
    (KukinLieExpr.lie e₁ e₂).eval K = ⁅e₁.eval K, e₂.eval K⁆ := rfl

/-- Every element of `FreeLieAlgebra K KukinGen` is represented by a `KukinLieExpr K`. -/
theorem eval_surjective (K : Type*) [CommRing K] : Function.Surjective (KukinLieExpr.eval K) := by
  let L : LieSubalgebra K (FreeLieAlgebra K KukinGen) :=
    { carrier := Set.range (KukinLieExpr.eval K)
      zero_mem' := ⟨.zero, rfl⟩
      add_mem' := by rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩; exact ⟨.add e₁ e₂, rfl⟩
      smul_mem' := by rintro c _ ⟨e, rfl⟩; exact ⟨.smul c e, rfl⟩
      lie_mem' := by rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩; exact ⟨.lie e₁ e₂, rfl⟩ }
  have hspan : LieSubalgebra.lieSpan K (FreeLieAlgebra K KukinGen)
      (Set.range (FreeLieAlgebra.of K)) ≤ L := by
    rw [LieSubalgebra.lieSpan_le]; rintro _ ⟨a, rfl⟩; exact ⟨.of a, rfl⟩
  rw [TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top] at hspan
  exact fun x ↦ hspan (LieSubalgebra.mem_top x)

/-- Gödel encoding of `KukinLieExpr K` into `ℕ`. -/
@[expose] def encodeKukinLieExpr {K : Type*} [Encodable K] : KukinLieExpr K → ℕ
  | .zero => 0
  | .of a => Nat.pair 0 (Encodable.encode a) + 1
  | .neg e => Nat.pair 1 (encodeKukinLieExpr e) + 1
  | .smul c e => Nat.pair 2 (Nat.pair (Encodable.encode c) (encodeKukinLieExpr e)) + 1
  | .add e₁ e₂ => Nat.pair 3 (Nat.pair (encodeKukinLieExpr e₁) (encodeKukinLieExpr e₂)) + 1
  | .lie e₁ e₂ => Nat.pair 4 (Nat.pair (encodeKukinLieExpr e₁) (encodeKukinLieExpr e₂)) + 1

/-- Gödel decoding of `ℕ` into `Option (KukinLieExpr K)`. -/
@[expose] def decodeKukinLieExpr (K : Type*) [Encodable K] : ℕ → Option (KukinLieExpr K)
  | 0 => some .zero
  | m + 1 => match m.unpair.1 with
    | 0 => (Encodable.decode (α := KukinGen) m.unpair.2).map .of
    | 1 => (decodeKukinLieExpr K m.unpair.2).map .neg
    | 2 => (Encodable.decode (α := K) m.unpair.2.unpair.1).bind fun c ↦
        (decodeKukinLieExpr K m.unpair.2.unpair.2).map (KukinLieExpr.smul c)
    | 3 => (decodeKukinLieExpr K m.unpair.2.unpair.1).bind fun e₁ ↦
        (decodeKukinLieExpr K m.unpair.2.unpair.2).map (KukinLieExpr.add e₁)
    | 4 => (decodeKukinLieExpr K m.unpair.2.unpair.1).bind fun e₁ ↦
        (decodeKukinLieExpr K m.unpair.2.unpair.2).map (KukinLieExpr.lie e₁)
    | _ => none
termination_by n => n
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

private lemma decodeKukinLieExpr_zero (K : Type*) [Encodable K] :
    decodeKukinLieExpr K 0 = some .zero := by rw [decodeKukinLieExpr]

private lemma decodeKukinLieExpr_succ (K : Type*) [Encodable K] (m : ℕ) :
    decodeKukinLieExpr K (m + 1) =
      match m.unpair.1 with
      | 0 => (Encodable.decode (α := KukinGen) m.unpair.2).map .of
      | 1 => (decodeKukinLieExpr K m.unpair.2).map .neg
      | 2 => (Encodable.decode (α := K) m.unpair.2.unpair.1).bind fun c ↦
          (decodeKukinLieExpr K m.unpair.2.unpair.2).map (KukinLieExpr.smul c)
      | 3 => (decodeKukinLieExpr K m.unpair.2.unpair.1).bind fun e₁ ↦
          (decodeKukinLieExpr K m.unpair.2.unpair.2).map (KukinLieExpr.add e₁)
      | 4 => (decodeKukinLieExpr K m.unpair.2.unpair.1).bind fun e₁ ↦
          (decodeKukinLieExpr K m.unpair.2.unpair.2).map (KukinLieExpr.lie e₁)
      | _ => none := by conv_lhs => rw [decodeKukinLieExpr]

/-- Round-trip correctness of `decodeKukinLieExpr` and `encodeKukinLieExpr`. -/
theorem decode_encodeKukinLieExpr {K : Type*} [Encodable K] (e : KukinLieExpr K) :
    decodeKukinLieExpr K (encodeKukinLieExpr e) = some e := by
  induction e with
  | zero => exact decodeKukinLieExpr_zero K
  | _ => simp [encodeKukinLieExpr, decodeKukinLieExpr_succ, Encodable.encodek, *]

instance instEncodableKukinLieExpr {K : Type*} [Encodable K] : Encodable (KukinLieExpr K) where
  encode := encodeKukinLieExpr
  decode := decodeKukinLieExpr K
  encodek := decode_encodeKukinLieExpr

private def optSuccPair (t x y : ℕ) : ℕ :=
  if x = 0 then 0 else if y = 0 then 0 else Nat.pair t (Nat.pair (x - 1) (y - 1)) + 2

private lemma primrec_optSuccPair :
    Primrec (fun q : ℕ × ℕ × ℕ ↦ optSuccPair q.1 q.2.1 q.2.2) := by
  refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
    (Primrec.const 0) (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec₂.natPair.comp Primrec.fst
      (Primrec₂.natPair.comp (Primrec.pred.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.pred.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.const 2)))

private def kukinLieExprStep (K : Type*) [Primcodable K] (L : List ℕ) : ℕ :=
  if L.length = 0 then 1 else
    let m := L.length - 1; let tag := m.unpair.1; let p := m.unpair.2
    if tag = 0 then
      let g := Encodable.encode (Encodable.decode (α := KukinGen) p)
      if g = 0 then 0 else Nat.pair 0 (g - 1) + 2
    else if tag = 1 then
      let x := (L[p]?).getD 0; if x = 0 then 0 else Nat.pair 1 (x - 1) + 2
    else if tag = 2 then optSuccPair 2 (Encodable.encode (Encodable.decode (α := K) p.unpair.1))
        ((L[p.unpair.2]?).getD 0)
    else if tag = 3 ∨ tag = 4 then
      optSuccPair tag ((L[p.unpair.1]?).getD 0) ((L[p.unpair.2]?).getD 0)
    else 0

private lemma primrec_kukinLieExprStep (K : Type*) [Primcodable K] :
    Primrec (kukinLieExprStep K) := by
  have hm : Primrec (fun L : List ℕ ↦ L.length - 1) := Primrec.pred.comp Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hm)
  have hp := Primrec.snd.comp (Primrec.unpair.comp hm)
  have hp1 := Primrec.fst.comp (Primrec.unpair.comp hp)
  have hp2 := Primrec.snd.comp (Primrec.unpair.comp hp)
  have hg := (Primrec.encdec (α := KukinGen)).comp hp
  have hx := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hp) (Primrec.const 0)
  have hx1 := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hp1) (Primrec.const 0)
  have hx2 := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id hp2) (Primrec.const 0)
  have hc := (Primrec.encdec (α := K)).comp hp1
  refine Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0)) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp hg (Primrec.const 0)) (Primrec.const 0)
        (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.pred.comp hg))
          (Primrec.const 2)))
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
        (Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const 0)
          (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const 1) (Primrec.pred.comp hx))
            (Primrec.const 2)))
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
          (primrec_optSuccPair.comp (Primrec.pair (Primrec.const 2) (Primrec.pair hc hx2)))
          (Primrec.ite (PrimrecPred.or (Primrec.eq.comp htag (Primrec.const 3))
              (Primrec.eq.comp htag (Primrec.const 4)))
            (primrec_optSuccPair.comp (Primrec.pair htag (Primrec.pair hx1 hx2)))
            (Primrec.const 0)))))

private lemma kukinLieExprStep_spec (K : Type*) [Primcodable K] (n : ℕ) :
    kukinLieExprStep K ((List.range n).map fun i ↦ Encodable.encode (decodeKukinLieExpr K i)) =
      Encodable.encode (decodeKukinLieExpr K n) := by
  set L := (List.range n).map fun i ↦ Encodable.encode (decodeKukinLieExpr K i)
  have hlen : L.length = n := by simp [L]
  have hget : ∀ i < n, L[i]? = some (Encodable.encode (decodeKukinLieExpr K i)) := fun i hi ↦ by
    simp [L, List.getElem?_range hi]
  cases n with
  | zero =>
    simp [kukinLieExprStep, hlen, decodeKukinLieExpr_zero, Encodable.encode_some,
      show Encodable.encode (KukinLieExpr.zero : KukinLieExpr K) = 0 from rfl]
  | succ m =>
    have hp_lt : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hp1_lt : m.unpair.2.unpair.1 < m + 1 :=
      Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le m))
    have hp2_lt : m.unpair.2.unpair.2 < m + 1 :=
      Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le m))
    rw [kukinLieExprStep, hlen, Nat.add_sub_cancel, decodeKukinLieExpr_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hget _ hp_lt,
      hget _ hp1_lt, hget _ hp2_lt, Option.getD_some]
    rcases htag : m.unpair.1 with _ | _ | _ | _ | _ | k
    · simp only [↓reduceIte]; cases Encodable.decode (α := KukinGen) m.unpair.2 <;>
        simp [Encodable.encode_none, Encodable.encode_some]; rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte]; cases decodeKukinLieExpr K m.unpair.2 <;>
        simp [Encodable.encode_none, Encodable.encode_some]; rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte, optSuccPair]
      cases Encodable.decode (α := K) m.unpair.2.unpair.1 <;>
        cases decodeKukinLieExpr K m.unpair.2.unpair.2 <;>
        simp [Encodable.encode_none, Encodable.encode_some]; rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte, true_or, optSuccPair]
      cases decodeKukinLieExpr K m.unpair.2.unpair.1 <;>
        cases decodeKukinLieExpr K m.unpair.2.unpair.2 <;>
        simp [Encodable.encode_none, Encodable.encode_some]; rfl
    · simp only [Nat.reduceEqDiff, ↓reduceIte, or_true, optSuccPair]
      cases decodeKukinLieExpr K m.unpair.2.unpair.1 <;>
        cases decodeKukinLieExpr K m.unpair.2.unpair.2 <;>
        simp [Encodable.encode_none, Encodable.encode_some]; rfl
    · simp [Encodable.encode_none]

instance instPrimcodableKukinLieExpr {K : Type*} [Primcodable K] :
    Primcodable (KukinLieExpr K) where
  prim := by
    have hrec : Primrec₂ (fun (_ : Unit) (n : ℕ) ↦
        Encodable.encode (decodeKukinLieExpr K n)) :=
      Primrec.nat_strong_rec (fun _ n ↦ Encodable.encode (decodeKukinLieExpr K n))
        (g := fun _ L ↦ some (kukinLieExprStep K L))
        (Primrec.option_some.comp ((primrec_kukinLieExprStep K).comp Primrec.snd)).to₂
        fun _ n ↦ by simp [kukinLieExprStep_spec]
    exact Primrec.nat_iff.mp ((hrec.comp (Primrec.const ()) Primrec.id).of_eq fun _ ↦ rfl)

private lemma primrec_kukinLieExpr_of (K : Type*) [Primcodable K] :
    Primrec (KukinLieExpr.of : KukinGen → KukinLieExpr K) :=
  Primrec.encode_iff.mp ((Primrec.nat_add.comp
    (Primrec₂.natPair.comp (Primrec.const 0) Primrec.encode) (Primrec.const 1)).of_eq fun _ ↦ rfl)

private lemma primrec_kukinLieExpr_lie (K : Type*) [Primcodable K] :
    Primrec₂ (KukinLieExpr.lie : KukinLieExpr K → KukinLieExpr K → KukinLieExpr K) :=
  Primrec₂.encode_iff.mp ((Primrec.nat_add.comp
    (Primrec₂.natPair.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 1)).of_eq fun _ ↦ rfl)

/-- Formal left-normed expression `⌊z u⌋` in `KukinLieExpr K` for `u : List Bool`. -/
@[expose] def leftNormedExpr (K : Type*) : List Bool → KukinLieExpr K
  | l => l.foldl (fun acc b ↦ .lie acc (.of (embedBool b))) (.of .z)

lemma leftNormedExpr_def (K : Type*) (l : List Bool) :
    leftNormedExpr K l = l.foldl (fun acc b ↦ .lie acc (.of (embedBool b))) (.of .z) := rfl
@[simp] lemma leftNormedExpr_nil (K : Type*) : leftNormedExpr K [] = .of .z := rfl

@[simp] lemma leftNormedExpr_eval (K : Type*) [CommRing K] (l : List Bool) :
    (leftNormedExpr K l).eval K =
      leftNormed K (FreeLieAlgebra.of K KukinGen.z) (FreeMonoid.ofList l) := by
  have hgen : ∀ (bs : List Bool) (e : KukinLieExpr K),
      (bs.foldl (fun acc b ↦ .lie acc (.of (embedBool b))) e).eval K =
        bs.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedBool b)⁆) (e.eval K) := by
    intro bs; induction bs with
    | nil => intro _; rfl
    | cons _ _ ih => intro e; simp only [List.foldl_cons]; exact ih _
  simpa [leftNormedExpr_def, leftNormed_def] using hgen l (.of .z)

lemma leftNormedExpr_injective (K : Type*) : Function.Injective (leftNormedExpr K) := by
  intro l₁; induction l₁ using List.reverseRecOn with
  | nil =>
    intro l₂ h; cases l₂ using List.reverseRecOn with
    | nil => rfl
    | append_singleton _ _ =>
      simp only [leftNormedExpr_def, List.foldl_nil, List.foldl_concat] at h; cases h
  | append_singleton l₁' b₁ ih =>
    intro l₂ h; cases l₂ using List.reverseRecOn with
    | nil => simp only [leftNormedExpr_def, List.foldl_concat, List.foldl_nil] at h; cases h
    | append_singleton l₂' b₂ =>
      simp only [leftNormedExpr_def, List.foldl_concat, KukinLieExpr.lie.injEq,
        KukinLieExpr.of.injEq] at h
      have hl : l₁' = l₂' := ih h.1
      have hb := embedBool_injective h.2
      subst hl hb; rfl

lemma primrec_leftNormedExpr (K : Type*) [Primcodable K] : Primrec (leftNormedExpr K) :=
  (Primrec.list_foldl Primrec.id (Primrec.const (.of KukinGen.z))
    ((primrec_kukinLieExpr_lie K).comp (Primrec.fst.comp Primrec.snd)
      ((primrec_kukinLieExpr_of K).comp
        ((Primrec.dom_finite embedBool).comp (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
    fun _ ↦ rfl

lemma computable_leftNormedExprPair (K : Type*) [Primcodable K] :
    Computable (fun p : List Bool × List Bool ↦ (leftNormedExpr K p.1, leftNormedExpr K p.2)) :=
  (Primrec.pair ((primrec_leftNormedExpr K).comp Primrec.fst)
    ((primrec_leftNormedExpr K).comp Primrec.snd)).to_comp

/-- Word problem predicate for the semigroup `P = sgp⟨x, y | relU i = relV i, i ∈ I⟩`. -/
@[expose] def kukinMonoidWordProblem {I : Type*} (relU relV : I → FreeMonoid Bool)
    (p : List Bool × List Bool) : Prop :=
  PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.ofList p.1) =
    PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.ofList p.2)

lemma kukinMonoidWordProblem_def {I : Type*} (relU relV : I → FreeMonoid Bool)
    (p : List Bool × List Bool) : kukinMonoidWordProblem relU relV p =
      (PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.ofList p.1) =
        PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.ofList p.2)) := rfl
@[simp, grind =] lemma kukinMonoidWordProblem_iff {I : Type*} {relU relV : I → FreeMonoid Bool}
    {p : List Bool × List Bool} : kukinMonoidWordProblem relU relV p ↔
      PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.ofList p.1) =
        PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.ofList p.2) := Iff.rfl

/-- Word problem predicate for Kukin's Lie algebra `A_P` on pairs of formal Lie expressions. -/
@[expose] noncomputable def kukinLieWordProblem (K : Type*) [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) (q : KukinLieExpr K × KukinLieExpr K) : Prop :=
  (LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)).mkQ
      (q.1.eval K) =
    (LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)).mkQ
      (q.2.eval K)

lemma kukinLieWordProblem_def (K : Type*) [CommRing K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) (q : KukinLieExpr K × KukinLieExpr K) :
    kukinLieWordProblem K relU relV q =
      ((LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)).mkQ
          (q.1.eval K) =
        (LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)).mkQ
          (q.2.eval K)) := rfl
@[simp, grind =] lemma kukinLieWordProblem_iff (K : Type*) [CommRing K] {I : Type*}
    {relU relV : I → FreeMonoid Bool} {q : KukinLieExpr K × KukinLieExpr K} :
    kukinLieWordProblem K relU relV q ↔
      (LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)).mkQ
          (q.1.eval K) =
        (LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) (kukinRelSet K relU relV)).mkQ
          (q.2.eval K) := Iff.rfl

/-- One-one computable reduction from the word problem of `P` to `KukinLieAlgebra K relU relV`. -/
theorem kukin_wordProblem_oneOneReducible (K : Type*) [CommRing K] [Nontrivial K] [Primcodable K]
    {I : Type*} (relU relV : I → FreeMonoid Bool) :
    kukinMonoidWordProblem relU relV ≤₁ kukinLieWordProblem K relU relV := by
  refine ⟨fun p ↦ (leftNormedExpr K p.1, leftNormedExpr K p.2), computable_leftNormedExprPair K,
    ?_, fun p ↦ ?_⟩
  · intro p₁ p₂ h
    exact Prod.ext (leftNormedExpr_injective K (congrArg Prod.fst h))
      (leftNormedExpr_injective K (congrArg Prod.snd h))
  · simp only [kukinMonoidWordProblem_iff, kukinLieWordProblem_iff, leftNormedExpr_eval]
    exact kukin_word_eq_iff K relU relV (FreeMonoid.ofList p.1) (FreeMonoid.ofList p.2)

/-- Many-one computable reduction from the word problem of `P` to `KukinLieAlgebra K relU relV`. -/
theorem kukin_wordProblem_manyOneReducible (K : Type*) [CommRing K] [Nontrivial K] [Primcodable K]
    {I : Type*} (relU relV : I → FreeMonoid Bool) :
    kukinMonoidWordProblem relU relV ≤₀ kukinLieWordProblem K relU relV :=
  (kukin_wordProblem_oneOneReducible K relU relV).to_many_one

/-- Undecidability transfer: if `P` has an undecidable word problem, then so does `A_P`. -/
theorem kukin_wordProblem_undecidable (K : Type*) [CommRing K] [Nontrivial K] [Primcodable K]
    {I : Type*} (relU relV : I → FreeMonoid Bool)
    (hP : ¬ ComputablePred (kukinMonoidWordProblem relU relV)) :
    ¬ ComputablePred (kukinLieWordProblem K relU relV) :=
  mt (ComputablePred.computable_of_oneOneReducible
    (kukin_wordProblem_oneOneReducible K relU relV)) hP

/-- Integer specialization of `kukin_wordProblem_oneOneReducible`. -/
theorem kukin_wordProblem_oneOneReducible_int {I : Type*} (relU relV : I → FreeMonoid Bool) :
    kukinMonoidWordProblem relU relV ≤₁ kukinLieWordProblem ℤ relU relV :=
  kukin_wordProblem_oneOneReducible ℤ relU relV

/-- Integer specialization of `kukin_wordProblem_manyOneReducible`. -/
theorem kukin_wordProblem_manyOneReducible_int {I : Type*} (relU relV : I → FreeMonoid Bool) :
    kukinMonoidWordProblem relU relV ≤₀ kukinLieWordProblem ℤ relU relV :=
  kukin_wordProblem_manyOneReducible ℤ relU relV

/-- Integer specialization of `kukin_wordProblem_undecidable`. -/
theorem kukin_wordProblem_undecidable_int {I : Type*} (relU relV : I → FreeMonoid Bool)
    (hP : ¬ ComputablePred (kukinMonoidWordProblem relU relV)) :
    ¬ ComputablePred (kukinLieWordProblem ℤ relU relV) :=
  kukin_wordProblem_undecidable ℤ relU relV hP

/-- Non-degenerate intended-domain sanity witness over `ℤ`: the free commutative monoid on two
generators `P = sgp⟨x, y | xy = yx⟩` embeds faithfully into `KukinLieAlgebra ℤ`, equating `⌊z x y⌋`
and `⌊z y x⌋` while separating `⌊z x⌋` from `⌊z y⌋`. -/
theorem kukin_commMonoid_witness_int :
    ∃ (I : Type) (relU relV : I → FreeMonoid Bool),
      let P := PresentedMonoid (kukinMonoidRels relU relV)
      let J := LieSubmodule.lieSpan ℤ (FreeLieAlgebra ℤ KukinGen) (kukinRelSet ℤ relU relV)
      PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.of true * FreeMonoid.of false) =
          PresentedMonoid.mk (kukinMonoidRels relU relV)
            (FreeMonoid.of false * FreeMonoid.of true) ∧
        J.mkQ (leftNormed ℤ (FreeLieAlgebra.of ℤ KukinGen.z)
            (FreeMonoid.of true * FreeMonoid.of false)) =
          J.mkQ (leftNormed ℤ (FreeLieAlgebra.of ℤ KukinGen.z)
            (FreeMonoid.of false * FreeMonoid.of true)) ∧
        PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.of true) ≠
          PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.of false) ∧
        J.mkQ (leftNormed ℤ (FreeLieAlgebra.of ℤ KukinGen.z) (FreeMonoid.of true)) ≠
          J.mkQ (leftNormed ℤ (FreeLieAlgebra.of ℤ KukinGen.z) (FreeMonoid.of false)) ∧
        Nonempty P := by
  let relU : Unit → FreeMonoid Bool := fun _ ↦ FreeMonoid.of true * FreeMonoid.of false
  let relV : Unit → FreeMonoid Bool := fun _ ↦ FreeMonoid.of false * FreeMonoid.of true
  refine ⟨Unit, relU, relV, ?_⟩
  have hmk_eq : PresentedMonoid.mk (kukinMonoidRels relU relV)
      (FreeMonoid.of true * FreeMonoid.of false) =
      PresentedMonoid.mk (kukinMonoidRels relU relV)
      (FreeMonoid.of false * FreeMonoid.of true) :=
    PresentedMonoid.mk_eq_mk_of_rel ⟨(), rfl, rfl⟩
  have hlie_eq := (kukin_word_eq_iff_int relU relV _ _).mp hmk_eq
  have hmk_ne : PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.of true) ≠
      PresentedMonoid.mk (kukinMonoidRels relU relV) (FreeMonoid.of false) := by
    let f : Bool → Multiplicative ℕ × Multiplicative ℕ
      | true => (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
      | false => (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
    have hf : ∀ a b : FreeMonoid Bool, kukinMonoidRels relU relV a b →
        FreeMonoid.lift f a = FreeMonoid.lift f b := by
      rintro a b ⟨_, rfl, rfl⟩; simp [relU, relV, f]
    intro heq
    have hlift := congrArg (PresentedMonoid.lift f hf) heq
    change PresentedMonoid.lift f hf (PresentedMonoid.of (kukinMonoidRels relU relV) true) =
      PresentedMonoid.lift f hf (PresentedMonoid.of (kukinMonoidRels relU relV) false) at hlift
    simp only [PresentedMonoid.lift_of, f] at hlift
    have h1 : (Multiplicative.ofAdd 1 : Multiplicative ℕ) = Multiplicative.ofAdd 0 :=
      congrArg Prod.fst hlift
    have h2 : (1 : ℕ) = 0 := congrArg Multiplicative.toAdd h1
    exact one_ne_zero h2
  have hlie_ne : (LieSubmodule.lieSpan ℤ (FreeLieAlgebra ℤ KukinGen)
      (kukinRelSet ℤ relU relV)).mkQ (leftNormed ℤ (FreeLieAlgebra.of ℤ KukinGen.z)
        (FreeMonoid.of true)) ≠
      (LieSubmodule.lieSpan ℤ (FreeLieAlgebra ℤ KukinGen)
      (kukinRelSet ℤ relU relV)).mkQ (leftNormed ℤ (FreeLieAlgebra.of ℤ KukinGen.z)
        (FreeMonoid.of false)) :=
    fun heq ↦ hmk_ne ((kukin_word_eq_iff_int relU relV _ _).mpr heq)
  exact ⟨hmk_eq, hlie_eq, hmk_ne, hlie_ne, ⟨1⟩⟩

end WordProblemAndWitness

end Papers.arxiv_1305_4546

end
