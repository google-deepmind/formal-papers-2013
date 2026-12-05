module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqun Chen, Yu Li, Qingyan Tang,
   "Gr\"obner-Shirshov bases for some Lie algebras", arXiv:1305.4546,
   https://arxiv.org/abs/1305.4546. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.LyndonShirshov.SingletonReduction
public import Papers.arxiv_1305_4546.KukinDefs

import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Kukin's Gröbner–Shirshov Basis Theorem (`L4.12`)

Proof of Theorem `L4.12` from Section 3 of Yuqun Chen, Yu Li, and Qingyan Tang,
"Gr\"obner-Shirshov bases for some Lie algebras" (`arXiv:1305.4546`): for any semigroup
presentation `P = sgp⟨x, y | u_i = v_i, i ∈ I⟩`, the expanded relation set
`S₁ = (1) ∪ (2) ∪ (3)'` is a Lie Gröbner–Shirshov basis in `FreeLieAlgebra K KukinGen` over any
nontrivial commutative ring `K` (and in particular over fields and `ℤ`).

## Main declarations

- `isLieGrobnerShirshovBasis_kukinGSBSet`, `isLieGrobnerShirshovBasis_kukinGSBSet_field`,
  `isLieGrobnerShirshovBasis_kukinGSBSet_int`.

## Source correspondence

`main.tex`, Theorem `\label{L4.12}` (lines 307–338).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1305_4546

open FreeLieAlgebra (toMonoidAlgebra lieTrivialMod lieTrivialMod_mono IsLieTrivialMod
  isLieTrivialMod_iff lieInclusionComp lieInclusionComp_def lieIntersectionComp
  lieIntersectionComp_def specialNormalWord specialNormalWord_mem_lieSpan
  isMonicPoly_toMonoidAlgebra_specialNormalWord leadingWord_toMonoidAlgebra_specialNormalWord
  IsNormalSWord evalCtx_nil evalCtx_mem_lieTrivialMod_of_lt
  mem_lieTrivialMod_singleton_of_leadingWord_lt)
open MonoidAlgebra (IsMonicPoly leadingWord)
open FreeMonoid (IsALSW toDegLex ofDegLex)

section GSBTheorem

open scoped FreeMonoid.DegLex

private lemma leadingWord_sub_lt_of_isMonicPoly {K X : Type*} [CommRing K] [LinearOrder X]
    {A B : FreeLieAlgebra K X} {w : FreeMonoid X}
    (hA : IsMonicPoly (toMonoidAlgebra K A))
    (lwA : leadingWord (toMonoidAlgebra K A) hA.ne_zero = w)
    (hB : IsMonicPoly (toMonoidAlgebra K B))
    (lwB : leadingWord (toMonoidAlgebra K B) hB.ne_zero = w) :
    A - B = 0 ∨ ∃ hne : toMonoidAlgebra K (A - B) ≠ 0,
      leadingWord (toMonoidAlgebra K (A - B)) hne < w := by
  by_cases h0 : A - B = 0
  · exact Or.inl h0
  · refine Or.inr ⟨FreeLieAlgebra.toMonoidAlgebra_ne_zero h0,
      (MonoidAlgebra.leadingWord_lt_iff _).mpr fun z hz ↦ ?_⟩
    rw [map_sub] at hz
    have hne_w : z ≠ w := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hz (by
        rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, ← lwA,
          ← MonoidAlgebra.leadingCoeff_def, hA.leadingCoeff_eq_one hA.ne_zero, lwA, ← lwB,
          ← MonoidAlgebra.leadingCoeff_def, hB.leadingCoeff_eq_one hB.ne_zero, sub_self])
    have hle : z ≤ w := (Finset.mem_union.mp (Finsupp.support_sub hz)).elim
      (fun hzA ↦ lwA ▸ (toMonoidAlgebra K A).le_leadingWord_of_mem_support hA.ne_zero hzA)
      (fun hzB ↦ lwB ▸ (toMonoidAlgebra K B).le_leadingWord_of_mem_support hB.ne_zero hzB)
    exact lt_of_le_of_ne hle hne_w

private lemma lie_hat_leftNormed_z_bounds (K : Type*) [CommRing K] (c : Bool)
    (u : FreeMonoid Bool) :
    (toMonoidAlgebra K ⁅FreeLieAlgebra.of K (embedHatBool c),
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) u⁆).coeff
        (FreeMonoid.of (embedHatBool c) * (FreeMonoid.of KukinGen.z * embedWord u)) = 1 ∧
      ∀ z ∈ (toMonoidAlgebra K ⁅FreeLieAlgebra.of K (embedHatBool c),
          leftNormed K (FreeLieAlgebra.of K KukinGen.z) u⁆).coeff.support,
        toDegLex z ≤
          toDegLex (FreeMonoid.of (embedHatBool c) * (FreeMonoid.of KukinGen.z * embedWord u)) := by
  rw [FreeLieAlgebra.toMonoidAlgebra_lie, FreeLieAlgebra.toMonoidAlgebra_of]
  refine FreeLieAlgebra.coeff_lie_eq_one_and_degLex_le (FreeMonoid.isALSW_of (embedHatBool c))
    (isALSW_z_mul_embedWord u) ?_ (by simp) (fun z hz ↦ ?_)
    (coeff_toMonoidAlgebra_leftNormed_z_self K u)
    (fun z hz ↦ toDegLex_le_of_mem_support_leftNormed_z K u hz)
  · simpa only [mul_one] using FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff
      (u := embedWord u) (v := 1).mpr (Or.inl (z_lt_embedHatBool c))
  · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset hz)]

private lemma lie_hat_kukinRel3Prime_monic (K : Type*) [CommRing K] [Nontrivial K] (c : Bool)
    {u v : FreeMonoid Bool} (hvu : toDegLex v < toDegLex u) :
    let g := leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
      leftNormed K (FreeLieAlgebra.of K KukinGen.z) v
    IsMonicPoly (toMonoidAlgebra K ⁅FreeLieAlgebra.of K (embedHatBool c), g⁆) ∧
      ∀ hne : toMonoidAlgebra K ⁅FreeLieAlgebra.of K (embedHatBool c), g⁆ ≠ 0,
        leadingWord (toMonoidAlgebra K ⁅FreeLieAlgebra.of K (embedHatBool c), g⁆) hne =
          FreeMonoid.of (embedHatBool c) * (FreeMonoid.of KukinGen.z * embedWord u) := by
  intro g
  set p₁ := ⁅FreeLieAlgebra.of K (embedHatBool c), leftNormed K (FreeLieAlgebra.of K KukinGen.z) u⁆
  set p₂ := ⁅FreeLieAlgebra.of K (embedHatBool c), leftNormed K (FreeLieAlgebra.of K KukinGen.z) v⁆
  obtain ⟨hp₁_coeff, hp₁_le⟩ := lie_hat_leftNormed_z_bounds K c u
  obtain ⟨_, hp₂_le⟩ := lie_hat_leftNormed_z_bounds K c v
  set w := FreeMonoid.of (embedHatBool c) * (FreeMonoid.of KukinGen.z * embedWord u)
  have hp₁_ne : toMonoidAlgebra K p₁ ≠ 0 := fun h0 ↦ by
    rw [h0, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hp₁_coeff
    exact one_ne_zero hp₁_coeff.symm
  have hp₁_lw : leadingWord (toMonoidAlgebra K p₁) hp₁_ne = w := by
    rw [MonoidAlgebra.leadingWord_eq_iff]
    refine ⟨Finsupp.mem_support_iff.mpr (hp₁_coeff ▸ one_ne_zero), fun z hz ↦ ?_⟩
    rw [← not_lt, degLex_lt_iff_toDegLex_lt]; exact (hp₁_le z hz).not_gt
  have hp₁_monic : IsMonicPoly (toMonoidAlgebra K p₁) := MonoidAlgebra.isMonicPoly_iff.mpr
    ⟨hp₁_ne, by rw [MonoidAlgebra.leadingCoeff_def, hp₁_lw, hp₁_coeff]⟩
  have hp₂_lt : ∀ z ∈ (toMonoidAlgebra K p₂).coeff.support,
      z < leadingWord (toMonoidAlgebra K p₁) hp₁_ne := by
    intro z hz; rw [hp₁_lw, degLex_lt_iff_toDegLex_lt]
    refine (hp₂_le z hz).trans_lt ?_
    simpa only [w, map_mul] using FreeMonoid.DegLex.mul_lt_mul_left
      (toDegLex_z_mul_embedWord_lt_iff.mpr hvu) (toDegLex (FreeMonoid.of (embedHatBool c)))
  rw [show ⁅FreeLieAlgebra.of K (embedHatBool c), g⁆ = p₁ - p₂ from lie_sub _ _ _]
  exact isMonicPoly_sub_of_support_lt hp₁_monic hp₂_lt |>.imp id fun h hne ↦ (h hne).trans hp₁_lw

private noncomputable def commutatorDefect (K : Type*) [CommRing K] (c : Bool)
    (p : FreeMonoid Bool) : FreeLieAlgebra K KukinGen :=
  leftNormed K ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K KukinGen.z⁆ p -
    ⁅FreeLieAlgebra.of K (embedHatBool c), leftNormed K (FreeLieAlgebra.of K KukinGen.z) p⁆

private def kukinPrefixOk (c : Bool) (z : FreeMonoid KukinGen) : Prop :=
  (∃ a ≤ KukinGen.z, ∃ q, z = FreeMonoid.of a * q) ∨
    ∃ r < KukinGen.z, ∃ q, z = FreeMonoid.of (embedHatBool c) * FreeMonoid.of r * q

private lemma prefix_bound_lie_hat_leftNormed_z {K : Type*} [CommRing K]
    (c b : Bool) (p : FreeMonoid Bool) {z : FreeMonoid KukinGen}
    (hz : z ∈ (toMonoidAlgebra K
      ⁅⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool b)⁆,
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) p⁆).coeff.support) :
    z.toList.length = p.toList.length + 3 ∧ kukinPrefixOk c z := by
  classical
  rw [FreeLieAlgebra.toMonoidAlgebra_lie, FreeLieAlgebra.toMonoidAlgebra_lie,
    FreeLieAlgebra.toMonoidAlgebra_of, FreeLieAlgebra.toMonoidAlgebra_of] at hz
  have h1 : ∀ u ∈ (MonoidAlgebra.single (FreeMonoid.of (embedHatBool c)) (1 : K) *
      MonoidAlgebra.single (FreeMonoid.of (embedBool b)) 1 -
      MonoidAlgebra.single (FreeMonoid.of (embedBool b)) 1 *
      MonoidAlgebra.single (FreeMonoid.of (embedHatBool c)) 1).coeff.support,
      u = FreeMonoid.of (embedHatBool c) * FreeMonoid.of (embedBool b) ∨
        u = FreeMonoid.of (embedBool b) * FreeMonoid.of (embedHatBool c) := by
    intro u hu; simp only [MonoidAlgebra.single_mul_single, one_mul] at hu
    rcases Finset.mem_union.mp (Finsupp.support_sub hu) with h' | h'
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h'))
    · exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset h'))
  rcases Finset.mem_union.mp (Finsupp.support_sub hz) with hzL | hzR
  · obtain ⟨u, hu, v, hv, rfl⟩ :=
      Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hzL)
    have hv_len := length_eq_of_mem_support_leftNormed_z K p hv
    rcases h1 u hu with rfl | rfl
    · exact ⟨by simp [FreeMonoid.toList_mul, hv_len],
        Or.inr ⟨embedBool b, embedBool_lt_z b, v, rfl⟩⟩
    · exact ⟨by simp [FreeMonoid.toList_mul, hv_len],
        Or.inl ⟨embedBool b, (embedBool_lt_z b).le, FreeMonoid.of (embedHatBool c) * v,
          by simp [mul_assoc]⟩⟩
  · obtain ⟨v, hv, u, hu, rfl⟩ :=
      Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hzR)
    have hv_len := length_eq_of_mem_support_leftNormed_z K p hv
    cases hvl : v.toList with
    | nil => simp [hvl] at hv_len
    | cons a vs =>
      have ha_le : a ≤ KukinGen.z := by
        rcases mem_support_leftNormed_z_le_z K p hv (by rw [hvl]; exact List.mem_cons_self) with
          rfl | rfl | rfl
        · exact (embedBool_lt_z false).le
        · exact (embedBool_lt_z true).le
        · exact le_rfl
      have hu_len : u.toList.length = 2 := by
        rcases h1 u hu with rfl | rfl <;> simp [FreeMonoid.toList_mul]
      have hv_eq : v = FreeMonoid.of a * FreeMonoid.ofList vs := FreeMonoid.ext (by simp [hvl])
      rw [hv_eq]
      have hv_len' : (FreeMonoid.of a * FreeMonoid.ofList vs).toList.length =
          p.toList.length + 1 := hv_eq ▸ hv_len
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.length_cons] at hv_len'
      exact ⟨by simp [FreeMonoid.toList_mul, hu_len]; omega,
        Or.inl ⟨a, ha_le, FreeMonoid.ofList vs * u, by simp [mul_assoc]⟩⟩

private lemma list_foldl_length_and_prefix {K : Type*} [CommRing K] (c : Bool) :
    ∀ (l : List Bool) (q : FreeLieAlgebra K KukinGen) (n : ℕ),
      (∀ z ∈ (toMonoidAlgebra K q).coeff.support, z.toList.length = n ∧ kukinPrefixOk c z) →
      ∀ z ∈ (toMonoidAlgebra K
        (l.foldl (fun acc b ↦ ⁅acc, FreeLieAlgebra.of K (embedBool b)⁆) q)).coeff.support,
        z.toList.length = n + l.length ∧ kukinPrefixOk c z
  | [], _, _, hq, _, hz => hq _ hz
  | b :: bs, q, n, hq, _, hz => by
    classical
    simp only [List.foldl_cons, List.length_cons] at hz ⊢
    have hstep : ∀ z ∈ (toMonoidAlgebra K ⁅q, FreeLieAlgebra.of K (embedBool b)⁆).coeff.support,
        z.toList.length = n + 1 ∧ kukinPrefixOk c z := by
      intro z hzq
      rw [FreeLieAlgebra.toMonoidAlgebra_lie, FreeLieAlgebra.toMonoidAlgebra_of] at hzq
      rcases Finset.mem_union.mp (Finsupp.support_sub hzq) with hz1 | hz2
      · obtain ⟨u, hu, v, hv, rfl⟩ :=
          Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hz1)
        obtain ⟨hu_len, hu_p⟩ := hq u hu
        have hv_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
        refine ⟨by simp [hu_len, hv_eq], ?_⟩
        rcases hu_p with ⟨a, ha, q', rfl⟩ | ⟨r, hr, q', rfl⟩
        · exact Or.inl ⟨a, ha, q' * v, by simp [mul_assoc]⟩
        · exact Or.inr ⟨r, hr, q' * v, by simp [mul_assoc]⟩
      · obtain ⟨v, hv, u, hu, rfl⟩ :=
          Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hz2)
        have hv_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
        rw [hv_eq]
        exact ⟨by simp [(hq u hu).1], Or.inl ⟨embedBool b, (embedBool_lt_z b).le, u, rfl⟩⟩
    have hrec := list_foldl_length_and_prefix c bs _ (n + 1) hstep _ hz
    exact ⟨by omega, hrec.2⟩

private lemma commutatorDefect_mem_lieTrivialMod {K : Type*} [CommRing K] [Nontrivial K]
    {I : Type*} (relU relV : I → FreeMonoid Bool) (c : Bool) (u p : FreeMonoid Bool)
    (hpu : p.toList.length ≤ u.toList.length) :
    commutatorDefect K c p ∈ lieTrivialMod K (kukinGSBSet K relU relV)
      (FreeMonoid.of (embedHatBool c) * FreeMonoid.of KukinGen.z * embedWord u) := by
  set w := FreeMonoid.of (embedHatBool c) * FreeMonoid.of KukinGen.z * embedWord u
  have hterm : ∀ (p₁ : FreeMonoid Bool) (b : Bool) (p₂ : FreeMonoid Bool),
      p₁.toList.length + 1 + p₂.toList.length ≤ u.toList.length →
      leftNormed K ⁅⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool b)⁆,
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) p₁⁆ p₂ ∈
        lieTrivialMod K (kukinGSBSet K relU relV) w := by
    intro p₁ b p₂ hlen
    set s := ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool b)⁆
    set T := leftNormed K ⁅s, leftNormed K (FreeLieAlgebra.of K KukinGen.z) p₁⁆ p₂
    have hT_ideal : T ∈ LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) {s} := by
      refine leftNormed_mem_lieIdeal _ ?_ p₂; rw [← lie_skew]
      exact (LieSubmodule.lieSpan K _ {s}).neg_mem
        ((LieSubmodule.lieSpan K _ {s}).lie_mem (LieSubmodule.subset_lieSpan rfl))
    have hT_lt : T = 0 ∨
        ∃ hne : toMonoidAlgebra K T ≠ 0, leadingWord (toMonoidAlgebra K T) hne < w := by
      by_cases hT0 : T = 0
      · exact Or.inl hT0
      · refine Or.inr ⟨FreeLieAlgebra.toMonoidAlgebra_ne_zero hT0,
          (MonoidAlgebra.leadingWord_lt_iff _).mpr fun z hz ↦ ?_⟩
        obtain ⟨hz_len, hz_pref⟩ := list_foldl_length_and_prefix c p₂.toList _
          (p₁.toList.length + 3) (fun y hy ↦ prefix_bound_lie_hat_leftNormed_z c b p₁ hy) z hz
        have hw_len : w.toList.length = u.toList.length + 2 := by
          simp [w, FreeMonoid.toList_mul, toList_embedWord]
        rw [degLex_lt_iff_toDegLex_lt, FreeMonoid.DegLex.lt_iff]
        simp only [FreeMonoid.ofDegLex_toDegLex]
        rcases Nat.lt_or_eq_of_le hlen with hlt_len | heq_len
        · left; omega
        · right; refine ⟨by omega, ?_⟩
          simp only [w, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append]
          rcases hz_pref with ⟨a, ha_le, q', rfl⟩ | ⟨r, hr_lt, q', rfl⟩
          · rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
            exact List.Lex.rel (ha_le.trans_lt (z_lt_embedHatBool c))
          · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
              List.cons_append, List.nil_append]
            exact List.Lex.cons (List.Lex.rel hr_lt)
    exact lieTrivialMod_mono (Set.singleton_subset_iff.mpr (Or.inl (Or.inl ⟨c, b, rfl⟩))) le_rfl
      (mem_lieTrivialMod_singleton_of_leadingWord_lt (kukinRel1_monic K c b).1 hT_ideal hT_lt)
  suffices hgen : ∀ (p₁ p₂ : FreeMonoid Bool),
      p₁.toList.length + p₂.toList.length ≤ u.toList.length →
      leftNormed K (commutatorDefect K c p₁) p₂ ∈ lieTrivialMod K (kukinGSBSet K relU relV) w by
    simpa using hgen p 1 (by simpa using hpu)
  intro p₁; induction p₁ using freeMonoid_mulRecOnRight with
  | one => intro p₂ _; simp [commutatorDefect]
  | mul_of p₁' b ih =>
    intro p₂ hlen
    have hid : commutatorDefect K c (p₁' * FreeMonoid.of b) =
        ⁅commutatorDefect K c p₁', FreeLieAlgebra.of K (embedBool b)⁆ +
          ⁅⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool b)⁆,
            leftNormed K (FreeLieAlgebra.of K KukinGen.z) p₁'⁆ := by
      simp only [commutatorDefect, leftNormed_mul, leftNormed_of]
      rw [sub_lie, leibniz_lie (FreeLieAlgebra.of K (embedHatBool c))
        (leftNormed K (FreeLieAlgebra.of K KukinGen.z) p₁') (FreeLieAlgebra.of K (embedBool b)),
        ← lie_skew (leftNormed K (FreeLieAlgebra.of K KukinGen.z) p₁')
          ⁅FreeLieAlgebra.of K (embedHatBool c), FreeLieAlgebra.of K (embedBool b)⁆]; abel
    rw [hid, leftNormed_add]
    have h1 : leftNormed K ⁅commutatorDefect K c p₁', FreeLieAlgebra.of K (embedBool b)⁆ p₂ =
        leftNormed K (commutatorDefect K c p₁') (FreeMonoid.of b * p₂) := by
      rw [leftNormed_mul, leftNormed_of]
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlen
    exact add_mem (h1 ▸ ih (FreeMonoid.of b * p₂) (by simp [FreeMonoid.toList_mul]; omega))
      (hterm p₁' b p₂ (by omega))

private lemma kukin_inclusion_composition {K : Type*} [CommRing K] [Nontrivial K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) {f g : FreeLieAlgebra K KukinGen}
    (hfS : f ∈ kukinGSBSet K relU relV) (hf : toMonoidAlgebra K f ≠ 0)
    (hgS : g ∈ kukinGSBSet K relU relV) (hg : toMonoidAlgebra K g ≠ 0)
    {w a b : FreeMonoid KukinGen}
    (hw₁ : w = leadingWord (toMonoidAlgebra K f) hf)
    (hw₂ : w = a * leadingWord (toMonoidAlgebra K g) hg * b) :
    IsLieTrivialMod K (kukinGSBSet K relU relV) w (lieInclusionComp K f g hg a b) := by
  have hlg_ge2 : 2 ≤ (leadingWord (toMonoidAlgebra K g) hg).toList.length := by
    rcases kukinGSBSet_leadingWord_cases hgS hg with
      ⟨_, _, _, hlg⟩ | ⟨_, _, hlg⟩ | ⟨u, v, _, hvu, _, hlg⟩
    · simp [hlg, FreeMonoid.toList_mul]
    · simp [hlg, FreeMonoid.toList_mul]
    · have : u ≠ 1 := fun h1 ↦ not_lt_of_ge (FreeMonoid.DegLex.one_le (toDegLex v)) (h1 ▸ hvu)
      have := FreeMonoid.ne_one_iff_length_pos.mp this
      simp [hlg, FreeMonoid.toList_mul, toList_embedWord]; omega
  have hlen2_eq : ∀ {x₁ x₂ : KukinGen},
      w = FreeMonoid.of x₁ * FreeMonoid.of x₂ →
      a = 1 ∧ b = 1 ∧
        FreeMonoid.of x₁ * FreeMonoid.of x₂ = leadingWord (toMonoidAlgebra K g) hg := by
    intro x₁ x₂ hwx
    have hlen := congrArg (fun z : FreeMonoid KukinGen ↦ z.toList.length) (hwx.symm.trans hw₂)
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlen
    obtain rfl : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    obtain rfl : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    exact ⟨rfl, rfl, by simpa using hwx.symm.trans hw₂⟩
  rcases kukinGSBSet_leadingWord_cases hfS hf with
    ⟨c₁, r₁, rfl, hlf⟩ | ⟨c₁, rfl, hlf⟩ | ⟨u₁, v₁, hρ₁, hvu₁, rfl, hlf⟩
  · obtain ⟨rfl, rfl, heq⟩ := hlen2_eq (hw₁.trans hlf)
    rcases kukinGSBSet_leadingWord_cases hgS hg with
      ⟨c₂, r₂, rfl, hlg⟩ | ⟨c₂, rfl, hlg⟩ | ⟨u₂, _, _, _, rfl, hlg⟩
    · have hl := congrArg FreeMonoid.toList (heq.trans hlg)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq, and_true] at hl
      obtain rfl := embedHatBool_injective hl.1; obtain rfl := embedBool_injective hl.2
      simp [isLieTrivialMod_iff, lieInclusionComp_def]
    · have hl := congrArg FreeMonoid.toList (heq.trans hlg)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq, and_true] at hl
      exact False.elim (embedBool_ne_z r₁ hl.2)
    · have hl := congrArg FreeMonoid.toList (heq.trans hlg)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq] at hl
      exact False.elim (z_ne_embedHatBool c₁ hl.1.symm)
  · obtain ⟨rfl, rfl, heq⟩ := hlen2_eq (hw₁.trans hlf)
    rcases kukinGSBSet_leadingWord_cases hgS hg with
      ⟨c₂, r₂, rfl, hlg⟩ | ⟨c₂, rfl, hlg⟩ | ⟨u₂, _, _, _, rfl, hlg⟩
    · have hl := congrArg FreeMonoid.toList (heq.trans hlg)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq, and_true] at hl
      exact False.elim (embedBool_ne_z r₂ hl.2.symm)
    · have hl := congrArg FreeMonoid.toList (heq.trans hlg)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq, and_true] at hl
      obtain rfl := embedHatBool_injective hl
      simp [isLieTrivialMod_iff, lieInclusionComp_def]
    · have hl := congrArg FreeMonoid.toList (heq.trans hlg)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq] at hl
      exact False.elim (z_ne_embedHatBool c₁ hl.1.symm)
  · rcases kukinGSBSet_leadingWord_cases hgS hg with
      ⟨c₂, _, rfl, hlg⟩ | ⟨c₂, rfl, hlg⟩ | ⟨u₂, v₂, hρ₂, hvu₂, rfl, hlg⟩
    · have hm : embedHatBool c₂ ∈ (FreeMonoid.of KukinGen.z * embedWord u₁).toList := by
        rw [← hlf, ← hw₁, hw₂, hlg]; simp [FreeMonoid.toList_mul]
      exact False.elim (lt_irrefl _ (lt_embedHatBool_of_mem_toList_z_mul_embedWord c₂ u₁ hm))
    · have hm : embedHatBool c₂ ∈ (FreeMonoid.of KukinGen.z * embedWord u₁).toList := by
        rw [← hlf, ← hw₁, hw₂, hlg]; simp [FreeMonoid.toList_mul]
      exact False.elim (lt_irrefl _ (lt_embedHatBool_of_mem_toList_z_mul_embedWord c₂ u₁ hm))
    · have hsplit : FreeMonoid.of KukinGen.z * embedWord u₁ =
          a * (FreeMonoid.of KukinGen.z * embedWord u₂) * b := by rw [← hlf, ← hw₁, hw₂, hlg]
      obtain ⟨rfl, e, rfl, rfl⟩ := split_z_embedWord hsplit
      set f' := leftNormed K (FreeLieAlgebra.of K KukinGen.z) (u₂ * e) -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) v₁
      set g' := leftNormed K (FreeLieAlgebra.of K KukinGen.z) u₂ -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) v₂
      rw [isLieTrivialMod_iff, lieInclusionComp_def,
        show f' - specialNormalWord K g' hg 1 (embedWord e) =
          (f' - leftNormed K g' e) +
            (leftNormed K g' e - specialNormalWord K g' hg 1 (embedWord e)) by abel]
      refine add_mem ?_ ?_
      · rw [show f' - leftNormed K g' e = leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₂ * e) -
            leftNormed K (FreeLieAlgebra.of K KukinGen.z) v₁ by
            simp only [f', g', leftNormed_sub, leftNormed_mul]; abel]
        have hρ_eq : conGen (kukinMonoidRels relU relV) (v₂ * e) v₁ :=
          (((conGen (kukinMonoidRels relU relV)).mul hρ₂
            ((conGen (kukinMonoidRels relU relV)).refl e)).symm).trans hρ₁
        have hv₂e_lt : toDegLex (v₂ * e) < toDegLex (u₂ * e) := by
          simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_right hvu₂ (toDegLex e)
        rcases lt_trichotomy (toDegLex v₁) (toDegLex (v₂ * e)) with hlt | heq | hgt
        · set s' := leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₂ * e) -
            leftNormed K (FreeLieAlgebra.of K KukinGen.z) v₁
          have hs'_monic := (kukinRel3Prime_monic K hlt).1
          have hs'_lw : leadingWord (toMonoidAlgebra K s') hs'_monic.ne_zero =
              FreeMonoid.of KukinGen.z * embedWord (v₂ * e) := (kukinRel3Prime_monic K hlt).2 _
          have hlt_w : (FreeMonoid.ctxYield ([] : List (Bool × FreeMagma KukinGen))).1 *
              leadingWord (toMonoidAlgebra K s') hs'_monic.ne_zero *
              (FreeMonoid.ctxYield ([] : List (Bool × FreeMagma KukinGen))).2 < w := by
            simp only [FreeMonoid.ctxYield_nil, one_mul, mul_one, hs'_lw, hw₁, hlf,
              degLex_lt_iff_toDegLex_lt]
            exact toDegLex_z_mul_embedWord_lt_iff.mpr hv₂e_lt
          have hs'_mem : s' ∈ kukinGSBSet K relU relV := Or.inr ⟨v₂ * e, v₁, hρ_eq, hlt, rfl⟩
          have hmem := evalCtx_mem_lieTrivialMod_of_lt (ctx := []) hs'_mem hs'_monic.ne_zero
            (FreeLieAlgebra.isNormalSWord_iff.mpr ⟨hs'_monic.ne_zero, by simp⟩) hlt_w
          simpa only [evalCtx_nil] using hmem
        · obtain rfl : v₁ = v₂ * e := toDegLex.injective heq; simp
        · set s' := leftNormed K (FreeLieAlgebra.of K KukinGen.z) v₁ -
            leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₂ * e)
          rw [show leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₂ * e) -
              leftNormed K (FreeLieAlgebra.of K KukinGen.z) v₁ = -s' by simp [s']]
          have hs'_monic := (kukinRel3Prime_monic K hgt).1
          have hs'_lw : leadingWord (toMonoidAlgebra K s') hs'_monic.ne_zero =
              FreeMonoid.of KukinGen.z * embedWord v₁ := (kukinRel3Prime_monic K hgt).2 _
          have hlt_w : (FreeMonoid.ctxYield ([] : List (Bool × FreeMagma KukinGen))).1 *
              leadingWord (toMonoidAlgebra K s') hs'_monic.ne_zero *
              (FreeMonoid.ctxYield ([] : List (Bool × FreeMagma KukinGen))).2 < w := by
            simp only [FreeMonoid.ctxYield_nil, one_mul, mul_one, hs'_lw, hw₁, hlf,
              degLex_lt_iff_toDegLex_lt]
            exact toDegLex_z_mul_embedWord_lt_iff.mpr hvu₁
          have hs'_mem : s' ∈ kukinGSBSet K relU relV :=
            Or.inr ⟨v₁, v₂ * e, hρ_eq.symm, hgt, rfl⟩
          have hmem := evalCtx_mem_lieTrivialMod_of_lt (ctx := []) hs'_mem hs'_monic.ne_zero
            (FreeLieAlgebra.isNormalSWord_iff.mpr ⟨hs'_monic.ne_zero, by simp⟩) hlt_w
          exact neg_mem (by simpa only [evalCtx_nil] using hmem)
      · have hg_monic := (kukinRel3Prime_monic K hvu₂).1
        have hleft_eq : leftNormed K g' e =
            leftNormed K (FreeLieAlgebra.of K KukinGen.z) (u₂ * e) -
              leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₂ * e) := by
          simp only [g', leftNormed_sub, leftNormed_mul]
        have hlt_ue : toDegLex (v₂ * e) < toDegLex (u₂ * e) := by
          simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_right hvu₂ (toDegLex e)
        have hleft_monic : IsMonicPoly (toMonoidAlgebra K (leftNormed K g' e)) := by
          rw [hleft_eq]; exact (kukinRel3Prime_monic K hlt_ue).1
        have hleft_lw : leadingWord (toMonoidAlgebra K (leftNormed K g' e)) hleft_monic.ne_zero =
            w := by
          have hne' : toMonoidAlgebra K (leftNormed K (FreeLieAlgebra.of K KukinGen.z) (u₂ * e) -
              leftNormed K (FreeLieAlgebra.of K KukinGen.z) (v₂ * e)) ≠ 0 := by
            rw [← hleft_eq]; exact hleft_monic.ne_zero
          have hres := (kukinRel3Prime_monic K hlt_ue).2 hne'
          rw [hw₁, hlf]; simpa only [hleft_eq] using hres
        have hw_al :
            IsALSW (1 * leadingWord (toMonoidAlgebra K g') hg_monic.ne_zero * embedWord e) := by
          rw [one_mul, hlg, mul_assoc, ← embedWord_mul]; exact isALSW_z_mul_embedWord (u₂ * e)
        have hsp_monic := isMonicPoly_toMonoidAlgebra_specialNormalWord hg_monic hw_al
        have hsp_lw : leadingWord (toMonoidAlgebra K (specialNormalWord K g' hg 1 (embedWord e)))
            hsp_monic.ne_zero = w := by
          have h := leadingWord_toMonoidAlgebra_specialNormalWord hg_monic hw_al hsp_monic.ne_zero
          rwa [one_mul, hlg, mul_assoc, ← embedWord_mul, ← hlf, ← hw₁] at h
        have hideal : leftNormed K g' e - specialNormalWord K g' hg 1 (embedWord e) ∈
            LieSubmodule.lieSpan K (FreeLieAlgebra K KukinGen) {g'} :=
          sub_mem (leftNormed_mem_lieIdeal _ (LieSubmodule.subset_lieSpan rfl) e)
            (specialNormalWord_mem_lieSpan hg rfl 1 (embedWord e))
        exact lieTrivialMod_mono (Set.singleton_subset_iff.mpr
          (Or.inr ⟨u₂, v₂, hρ₂, hvu₂, rfl⟩)) le_rfl
          (mem_lieTrivialMod_singleton_of_leadingWord_lt hg_monic hideal
            (leadingWord_sub_lt_of_isMonicPoly hleft_monic hleft_lw hsp_monic hsp_lw))

private lemma kukin_intersection_composition {K : Type*} [CommRing K] [Nontrivial K] {I : Type*}
    (relU relV : I → FreeMonoid Bool) {f g : FreeLieAlgebra K KukinGen}
    (hfS : f ∈ kukinGSBSet K relU relV) (hf : toMonoidAlgebra K f ≠ 0)
    (hgS : g ∈ kukinGSBSet K relU relV) (hg : toMonoidAlgebra K g ≠ 0)
    {w a b : FreeMonoid KukinGen} (ha : a ≠ 1) (_hb : b ≠ 1)
    (hw₁ : w = leadingWord (toMonoidAlgebra K f) hf * b)
    (hw₂ : w = a * leadingWord (toMonoidAlgebra K g) hg)
    (hlen : w.toList.length < (leadingWord (toMonoidAlgebra K f) hf).toList.length +
      (leadingWord (toMonoidAlgebra K g) hg).toList.length) :
    IsLieTrivialMod K (kukinGSBSet K relU relV) w (lieIntersectionComp K f hf g hg a b) := by
  have ha_pos := FreeMonoid.ne_one_iff_length_pos.mp ha
  have ha_lt_f : a.toList.length < (leadingWord (toMonoidAlgebra K f) hf).toList.length := by
    have hlen_w := congrArg (fun z : FreeMonoid KukinGen ↦ z.toList.length) hw₂
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen_w hlen; omega
  have hchar_at_a : ∀ {x₀ : KukinGen},
      (leadingWord (toMonoidAlgebra K f) hf).toList[a.toList.length]? = some x₀ →
      x₀ = .xHat ∨ x₀ = .yHat ∨ x₀ = .z := by
    intro x₀ hx₀
    have hlist := congrArg FreeMonoid.toList (hw₁.symm.trans hw₂)
    simp only [FreeMonoid.toList_mul] at hlist
    have hget := congrArg (fun l : List KukinGen ↦ l[a.toList.length]?) hlist
    rw [List.getElem?_append_left ha_lt_f, List.getElem?_append_right le_rfl, Nat.sub_self,
      hx₀] at hget
    cases hgl : (leadingWord (toMonoidAlgebra K g) hg).toList with
    | nil => simp [hgl] at hget
    | cons x₁ xs =>
      rw [hgl, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hhead : ∃ t, leadingWord (toMonoidAlgebra K g) hg = FreeMonoid.of x₀ * t :=
        ⟨FreeMonoid.ofList xs, FreeMonoid.ext (by simp [hgl])⟩
      rcases hhead with ⟨t, ht⟩
      rcases kukinGSBSet_leadingWord_cases hgS hg with
        ⟨c₂, _, _, hlg⟩ | ⟨c₂, _, hlg⟩ | ⟨_, _, _, _, _, hlg⟩
      · have hl := congrArg FreeMonoid.toList (ht.symm.trans hlg)
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
          List.cons.injEq] at hl; rw [hl.1]; cases c₂ <;> simp
      · have hl := congrArg FreeMonoid.toList (ht.symm.trans hlg)
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
          List.cons.injEq] at hl; rw [hl.1]; cases c₂ <;> simp
      · have hl := congrArg FreeMonoid.toList (ht.symm.trans hlg)
        simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
          List.cons.injEq] at hl; exact Or.inr (Or.inr hl.1)
  rcases kukinGSBSet_leadingWord_cases hfS hf with
    ⟨c₁, r₁, rfl, hlf⟩ | ⟨c₁, rfl, hlf⟩ | ⟨u₁, _, _, _, rfl, hlf⟩
  · rw [hlf] at ha_lt_f; simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.length_append, List.length_singleton] at ha_lt_f
    have ha1 : a.toList.length = 1 := by omega
    have hx₀ := hchar_at_a (x₀ := embedBool r₁) (by rw [hlf, ha1]; simp)
    cases r₁ <;> simp at hx₀
  · rw [hlf] at ha_lt_f; simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.length_append, List.length_singleton] at ha_lt_f
    have ha1 : a.toList.length = 1 := by omega
    obtain rfl : a = FreeMonoid.of (embedHatBool c₁) := by
      have hlist := congrArg FreeMonoid.toList (hw₁.symm.trans hw₂); rw [hlf] at hlist
      obtain ⟨a₀, ha₀⟩ := List.length_eq_one_iff.mp ha1
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, ha₀, List.cons_append,
        List.nil_append, List.cons.injEq] at hlist
      exact FreeMonoid.ext (by simp [ha₀, hlist.1])
    rcases kukinGSBSet_leadingWord_cases hgS hg with
      ⟨c₂, _, rfl, hlg⟩ | ⟨c₂, rfl, hlg⟩ | ⟨u, v, hρ, hvu, rfl, hlg⟩
    · have hlist := congrArg FreeMonoid.toList (hw₁.symm.trans hw₂); rw [hlf, hlg] at hlist
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
        List.nil_append, List.cons.injEq] at hlist
      exact False.elim (z_ne_embedHatBool c₂ hlist.2.1)
    · have hlist := congrArg FreeMonoid.toList (hw₁.symm.trans hw₂); rw [hlf, hlg] at hlist
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
        List.nil_append, List.cons.injEq] at hlist
      exact False.elim (z_ne_embedHatBool c₂ hlist.2.1)
    · obtain rfl : b = embedWord u := by
        have h1 : FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z * b =
            FreeMonoid.of (embedHatBool c₁) * (FreeMonoid.of KukinGen.z * embedWord u) := by
          simpa only [hlf, hlg] using hw₁.symm.trans hw₂
        rw [mul_assoc] at h1; exact mul_left_cancel (mul_left_cancel h1)
      obtain rfl : w = FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z * embedWord u :=
        hw₁.trans (by rw [hlf])
      set f' := ⁅FreeLieAlgebra.of K (embedHatBool c₁), FreeLieAlgebra.of K KukinGen.z⁆ +
        ⁅FreeLieAlgebra.of K KukinGen.z, FreeLieAlgebra.of K (embedBool c₁)⁆
      set g' := leftNormed K (FreeLieAlgebra.of K KukinGen.z) u -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) v
      have hf_monic : IsMonicPoly (toMonoidAlgebra K f') := (kukinRel2_monic K c₁).1
      have hg_monic : IsMonicPoly (toMonoidAlgebra K g') := (kukinRel3Prime_monic K hvu).1
      have hlf' : leadingWord (toMonoidAlgebra K f') hf_monic.ne_zero =
          FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z := hlf
      have hlg' : leadingWord (toMonoidAlgebra K g') hg_monic.ne_zero =
          FreeMonoid.of KukinGen.z * embedWord u := hlg
      have hw_al : IsALSW (FreeMonoid.of (embedHatBool c₁) *
          (FreeMonoid.of KukinGen.z * embedWord u)) := isALSW_hat_mul_z_mul_embedWord c₁ u
      have hw_al_f : IsALSW (1 * leadingWord (toMonoidAlgebra K f') hf_monic.ne_zero *
          embedWord u) := by simpa only [one_mul, hlf', mul_assoc] using hw_al
      have hw_al_g : IsALSW (FreeMonoid.of (embedHatBool c₁) *
          leadingWord (toMonoidAlgebra K g') hg_monic.ne_zero * 1) := by
        simpa only [mul_one, hlg'] using hw_al
      have hsp_f_monic := isMonicPoly_toMonoidAlgebra_specialNormalWord hf_monic hw_al_f
      have hsp_f_lw : leadingWord (toMonoidAlgebra K (specialNormalWord K f' hf 1 (embedWord u)))
          hsp_f_monic.ne_zero =
          FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z * embedWord u := by
        have h := leadingWord_toMonoidAlgebra_specialNormalWord hf_monic hw_al_f hsp_f_monic.ne_zero
        rwa [one_mul, hlf'] at h
      have hln_f_monic := (leftNormed_rel2_monic K c₁ u).1
      have hf'_mem : f' ∈ kukinGSBSet K relU relV := Or.inl (Or.inr ⟨c₁, rfl⟩)
      have hg'_mem : g' ∈ kukinGSBSet K relU relV := Or.inr ⟨u, v, hρ, hvu, rfl⟩
      have hP1 := lieTrivialMod_mono (Set.singleton_subset_iff.mpr hf'_mem) le_rfl
        (mem_lieTrivialMod_singleton_of_leadingWord_lt hf_monic
          (sub_mem (specialNormalWord_mem_lieSpan hf rfl 1 (embedWord u))
            (leftNormed_mem_lieIdeal _ (LieSubmodule.subset_lieSpan rfl) u))
          (leadingWord_sub_lt_of_isMonicPoly hsp_f_monic hsp_f_lw hln_f_monic
            ((leftNormed_rel2_monic K c₁ u).2 hln_f_monic.ne_zero)))
      have hsp_g_monic := isMonicPoly_toMonoidAlgebra_specialNormalWord hg_monic hw_al_g
      have hsp_g_lw : leadingWord (toMonoidAlgebra K
          (specialNormalWord K g' hg (FreeMonoid.of (embedHatBool c₁)) 1)) hsp_g_monic.ne_zero =
          FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z * embedWord u := by
        have h := leadingWord_toMonoidAlgebra_specialNormalWord hg_monic hw_al_g hsp_g_monic.ne_zero
        rwa [mul_one, hlg', ← mul_assoc] at h
      have hhat_g_monic := (lie_hat_kukinRel3Prime_monic K c₁ hvu).1
      have hhat_g_lw : leadingWord (toMonoidAlgebra K
          ⁅FreeLieAlgebra.of K (embedHatBool c₁), g'⁆) hhat_g_monic.ne_zero =
          FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z * embedWord u := by
        simpa only [mul_assoc] using
          (lie_hat_kukinRel3Prime_monic K c₁ hvu).2 hhat_g_monic.ne_zero
      have hP3 := lieTrivialMod_mono (Set.singleton_subset_iff.mpr hg'_mem) le_rfl
        (mem_lieTrivialMod_singleton_of_leadingWord_lt hg_monic
          (sub_mem ((LieSubmodule.lieSpan K _ {g'}).lie_mem (LieSubmodule.subset_lieSpan rfl))
            (specialNormalWord_mem_lieSpan hg rfl (FreeMonoid.of (embedHatBool c₁)) 1))
          (leadingWord_sub_lt_of_isMonicPoly hhat_g_monic hhat_g_lw hsp_g_monic hsp_g_lw))
      have hv_len : v.toList.length ≤ u.toList.length := by
        rw [FreeMonoid.DegLex.lt_iff, FreeMonoid.ofDegLex_toDegLex,
          FreeMonoid.ofDegLex_toDegLex] at hvu
        rcases hvu with h | ⟨h, _⟩ <;> omega
      have hfv_lt : leftNormed K f' v = 0 ∨ ∃ hne : toMonoidAlgebra K (leftNormed K f' v) ≠ 0,
          leadingWord (toMonoidAlgebra K (leftNormed K f' v)) hne <
            FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z * embedWord u := by
        have hmon := (leftNormed_rel2_monic K c₁ v).1
        refine Or.inr ⟨hmon.ne_zero, ?_⟩
        rw [(leftNormed_rel2_monic K c₁ v).2 hmon.ne_zero, degLex_lt_iff_toDegLex_lt]
        simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_left
          (toDegLex_embedWord_lt_iff.mpr hvu)
          (toDegLex (FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z))
      have hfv := lieTrivialMod_mono (Set.singleton_subset_iff.mpr hf'_mem) le_rfl
        (mem_lieTrivialMod_singleton_of_leadingWord_lt hf_monic
          (leftNormed_mem_lieIdeal _ (LieSubmodule.subset_lieSpan rfl) v) hfv_lt)
      set s'' := leftNormed K (FreeLieAlgebra.of K KukinGen.z) (FreeMonoid.of c₁ * u) -
        leftNormed K (FreeLieAlgebra.of K KukinGen.z) (FreeMonoid.of c₁ * v)
      have hρ_c := (conGen (kukinMonoidRels relU relV)).mul
        ((conGen (kukinMonoidRels relU relV)).refl (FreeMonoid.of c₁)) hρ
      have hlt_c : toDegLex (FreeMonoid.of c₁ * v) < toDegLex (FreeMonoid.of c₁ * u) := by
        simpa only [map_mul] using
          FreeMonoid.DegLex.mul_lt_mul_left hvu (toDegLex (FreeMonoid.of c₁))
      have hs''_monic := (kukinRel3Prime_monic K hlt_c).1
      have hs''_lw : leadingWord (toMonoidAlgebra K s'') hs''_monic.ne_zero =
          FreeMonoid.of KukinGen.z * embedWord (FreeMonoid.of c₁ * u) :=
        (kukinRel3Prime_monic K hlt_c).2 hs''_monic.ne_zero
      have hs''_lt : (FreeMonoid.ctxYield ([] : List (Bool × FreeMagma KukinGen))).1 *
          leadingWord (toMonoidAlgebra K s'') hs''_monic.ne_zero *
          (FreeMonoid.ctxYield ([] : List (Bool × FreeMagma KukinGen))).2 <
          FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z * embedWord u := by
        simp only [FreeMonoid.ctxYield_nil, one_mul, mul_one, hs''_lw]
        rw [degLex_lt_iff_toDegLex_lt, FreeMonoid.DegLex.lt_iff]
        refine Or.inr ⟨by simp [FreeMonoid.toList_mul, Nat.add_assoc], ?_⟩
        simpa only [FreeMonoid.ofDegLex_toDegLex, embedWord_mul, embedWord_of,
          FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.cons_append,
          List.nil_append] using List.Lex.rel (z_lt_embedHatBool c₁)
      have hs''_norm : IsNormalSWord K s'' hs''_monic.ne_zero [] :=
        FreeLieAlgebra.isNormalSWord_iff.mpr ⟨hs''_monic.ne_zero, by simp⟩
      have hs''_triv : s'' ∈ lieTrivialMod K (kukinGSBSet K relU relV)
          (FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z * embedWord u) := by
        have hs''_mem : s'' ∈ kukinGSBSet K relU relV :=
          Or.inr ⟨FreeMonoid.of c₁ * u, FreeMonoid.of c₁ * v, hρ_c, hlt_c, rfl⟩
        have hmem := evalCtx_mem_lieTrivialMod_of_lt hs''_mem hs''_monic.ne_zero hs''_norm hs''_lt
        simpa only [evalCtx_nil] using hmem
      have hP2 : leftNormed K f' u - ⁅FreeLieAlgebra.of K (embedHatBool c₁), g'⁆ ∈
          lieTrivialMod K (kukinGSBSet K relU relV)
            (FreeMonoid.of (embedHatBool c₁) * FreeMonoid.of KukinGen.z * embedWord u) := by
        rw [show leftNormed K f' u - ⁅FreeLieAlgebra.of K (embedHatBool c₁), g'⁆ =
            commutatorDefect K c₁ u - commutatorDefect K c₁ v + leftNormed K f' v + s'' by
          simp only [commutatorDefect, f', g', s'', leftNormed_add, leftNormed_mul, leftNormed_of,
            lie_sub]; abel]
        exact add_mem (add_mem (sub_mem
          (commutatorDefect_mem_lieTrivialMod relU relV c₁ u u le_rfl)
          (commutatorDefect_mem_lieTrivialMod relU relV c₁ u v hv_len)) hfv) hs''_triv
      rw [isLieTrivialMod_iff, lieIntersectionComp_def,
        show specialNormalWord K f' hf 1 (embedWord u) -
          specialNormalWord K g' hg (FreeMonoid.of (embedHatBool c₁)) 1 =
          (specialNormalWord K f' hf 1 (embedWord u) - leftNormed K f' u) +
            (leftNormed K f' u - ⁅FreeLieAlgebra.of K (embedHatBool c₁), g'⁆) +
            (⁅FreeLieAlgebra.of K (embedHatBool c₁), g'⁆ -
              specialNormalWord K g' hg (FreeMonoid.of (embedHatBool c₁)) 1) by abel]
      exact add_mem (add_mem hP1 hP2) hP3
  · rw [hlf] at ha_lt_f; simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, toList_embedWord,
      List.singleton_append, List.length_cons, List.length_map] at ha_lt_f
    have hget_some : a.toList.length - 1 < (u₁.toList.map embedBool).length := by
      simp only [List.length_map]; omega
    have hx₀_mem : (FreeMonoid.of KukinGen.z * embedWord u₁).toList[a.toList.length]? =
        some (u₁.toList.map embedBool)[a.toList.length - 1] := by
      have ha1 : a.toList.length = (a.toList.length - 1) + 1 := by omega
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, toList_embedWord,
        List.singleton_append]
      conv_lhs => rw [ha1]
      exact List.getElem?_eq_getElem hget_some
    have hx₀ := hchar_at_a (by rw [hlf, hx₀_mem])
    have hx₀_u₁ := List.getElem_mem hget_some
    rw [List.mem_map] at hx₀_u₁; rcases hx₀_u₁ with ⟨b₀, _, hb₀⟩
    rw [← hb₀] at hx₀
    cases b₀ <;> rcases hx₀ with h | h | h <;> cases h

/-- **Kukin's Gröbner–Shirshov basis theorem (`L4.12`)**: over any nontrivial commutative ring
`K`, `kukinGSBSet K relU relV = (1) ∪ (2) ∪ (3)'` is a Lie Gröbner–Shirshov basis in
`FreeLieAlgebra K KukinGen`. -/
theorem isLieGrobnerShirshovBasis_kukinGSBSet (K : Type*) [CommRing K] [Nontrivial K]
    {I : Type*} (relU relV : I → FreeMonoid Bool) :
    FreeLieAlgebra.IsLieGrobnerShirshovBasis K (kukinGSBSet K relU relV) :=
  ⟨isLieMonicSet_kukinGSBSet K relU relV,
    fun _ hfS hf _ hgS hg _ _ _ ha hb hw₁ hw₂ hlen ↦
      kukin_intersection_composition relU relV hfS hf hgS hg ha hb hw₁ hw₂ hlen,
    fun _ hfS hf _ hgS hg _ _ _ hw₁ hw₂ ↦
      kukin_inclusion_composition relU relV hfS hf hgS hg hw₁ hw₂⟩

/-- Field specialization of `isLieGrobnerShirshovBasis_kukinGSBSet`. -/
theorem isLieGrobnerShirshovBasis_kukinGSBSet_field (k : Type*) [Field k]
    {I : Type*} (relU relV : I → FreeMonoid Bool) :
    FreeLieAlgebra.IsLieGrobnerShirshovBasis k (kukinGSBSet k relU relV) :=
  isLieGrobnerShirshovBasis_kukinGSBSet k relU relV

/-- Integer specialization of `isLieGrobnerShirshovBasis_kukinGSBSet`. -/
theorem isLieGrobnerShirshovBasis_kukinGSBSet_int {I : Type*} (relU relV : I → FreeMonoid Bool) :
    FreeLieAlgebra.IsLieGrobnerShirshovBasis ℤ (kukinGSBSet ℤ relU relV) :=
  isLieGrobnerShirshovBasis_kukinGSBSet ℤ relU relV

end GSBTheorem

end Papers.arxiv_1305_4546

end
