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

public import Papers.arxiv_1307_1589.Defs

/-!
# Stabilizer of the Counterexample Fixed Point (`arxiv-1307.1589`, §3.2–§3.3)

Formalizes the correspondence between the ternary fixed point `xGamma` (`x_γ`) and the binary
Sturmian fixed point `wMu` (`w_μ`) via the coding morphism `piMorphism` (`π`), the parity
constraint on morphisms in `Stab(x_γ)`, the Sturmian factorization of `muMorphism` (`μ`) and
rigidity of `w_μ`, the full description of `Stab(x_γ)` (Proposition 15), and the preservation of
primitivity by `μ`, `π`, and `γ` (Lemma 18).

## Main declarations

* Lemma 13: `gamma_compLeft_pi_eq_pi_compRight_mu`,
  `gamma_pow_compLeft_pi_eq_pi_compRight_mu_pow`, `piMorphism_expand_injective`,
  `mapsInfiniteWord_pi_wMu_xGamma`, `xGamma_two_mul`, `xGamma_two_mul_add_one`,
  `xGamma_eq_a_iff_even`, `existsUnique_mapsInfiniteWord_pi_xGamma`.
* Lemma 14: `odd_or_even_length_of_memStabilizer_xGamma`.
* Sturmian factorization and rigidity (`article.tex:638-641`, `663-665`):
  `isSturmianMorphism_muMorphism`, `memStabilizer_wMu_iff_exists_pow_mu`, `isRigidWord_wMu`.
* Proposition 15: `memStabilizer_xGamma_iff_exists_pow_gamma`,
  `stabilizerSet_xGamma_eq`, `memStabilizer_xGamma_gamma0`, `memStabilizer_xGamma_gamma1`,
  `memStabilizer_xGamma_gamma2`, `memStabilizer_xGamma_gamma3`.
* Lemma 18: `isPrimitiveWord_mu_expand_iff`,
  `isPrimitiveWord_pi_expand_iff`, `isPrimitiveWord_gamma_expand_of_mem_range_pi`,
  `isPrimitiveWord_gamma_pow_ab`, `isPrimitiveWord_gamma_pow_ac`.
-/

public section

namespace Papers.arxiv_1307_1589

universe u

/-! ### 1. General Prefix and Stabilizer Helpers -/

private lemma infPrefix_eq_of_prefix {α : Type u} {w : ℕ → α} {P Q : List α}
    (hQ : List.infPrefix w Q.length = Q) (hPQ : P <+: Q) : List.infPrefix w P.length = P := by
  rcases hPQ with ⟨R, rfl⟩; have htake := congrArg (List.take P.length) hQ
  rw [List.infPrefix_take, List.length_append, Nat.min_eq_left (Nat.le_add_right _ _),
    List.take_left] at htake; exact htake

private lemma prefix_of_infPrefix_eq {α : Type u} {w : ℕ → α} {P Q : List α} {m n : ℕ}
    (hP : List.infPrefix w m = P) (hQ : List.infPrefix w n = Q) (hlen : m ≤ n) : P <+: Q := by
  rw [← hP, ← hQ]; exact List.infPrefix_prefix_of_le hlen

private lemma prefix_iterWord_of_infPrefix_eq {α : Type u} {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) {P : List α} (hP : List.infPrefix (φ.fixedPoint ha) P.length = P) :
    ∃ k : ℕ, P <+: φ.iterWord a k := by
  obtain ⟨k, hk⟩ := ha.2 P.length
  exact ⟨k, prefix_of_infPrefix_eq hP (φ.infPrefix_fixedPoint_iterWord ha k) (le_of_lt hk)⟩

private lemma memStabilizer_id {α : Type u} (w : ℕ → α) : MemStabilizer w WordMorphism.id := by
  rw [memStabilizer_iff]; exact ⟨fun n ↦ by simp, fun m ↦ ⟨m + 1, by simp⟩⟩

private lemma memStabilizer_comp {α : Type u} {w : ℕ → α} {ψ φ : WordMorphism α}
    (hψ : MemStabilizer w ψ) (hφ : MemStabilizer w φ) : MemStabilizer w (ψ.comp φ) := by
  rw [memStabilizer_iff] at hψ hφ ⊢; refine ⟨fun n ↦ ?_, fun m ↦ ?_⟩
  · rw [WordMorphism.expand_comp]; simpa [hφ.1 n] using hψ.1 (φ.expand (List.infPrefix w n)).length
  · obtain ⟨n₁, hn₁⟩ := hψ.2 m; obtain ⟨n₂, hn₂⟩ := hφ.2 n₁; refine ⟨n₂, ?_⟩
    rw [WordMorphism.expand_comp]
    have hpref : List.infPrefix w n₁ <+: φ.expand (List.infPrefix w n₂) := by
      rw [← hφ.1 n₂]; exact List.infPrefix_prefix_of_le (le_of_lt hn₂)
    exact lt_of_lt_of_le hn₁ (ψ.expand_prefix_of_prefix hpref).length_le

private lemma memStabilizer_fixedPoint {α : Type u} {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) : MemStabilizer (φ.fixedPoint ha) φ := by
  rw [memStabilizer_iff]; refine ⟨fun n ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ha.2 n
    have hpref : List.infPrefix (φ.fixedPoint ha) n <+: φ.iterWord a k := by
      rw [← φ.infPrefix_fixedPoint_iterWord ha k]; exact List.infPrefix_prefix_of_le (le_of_lt hk)
    have hexp : φ.expand (List.infPrefix (φ.fixedPoint ha) n) <+: φ.iterWord a (k + 1) := by
      rw [WordMorphism.iterWord_succ]; exact φ.expand_prefix_of_prefix hpref
    exact infPrefix_eq_of_prefix (φ.infPrefix_fixedPoint_iterWord ha (k + 1)) hexp
  · obtain ⟨k, hk⟩ := ha.2 m; refine ⟨(φ.iterWord a k).length, ?_⟩
    rw [φ.infPrefix_fixedPoint_iterWord ha k, ← WordMorphism.iterWord_succ]
    exact lt_of_lt_of_le hk (ha.iterWord_isPrefix_succ k).length_le

private lemma memStabilizer_pow_fixedPoint {α : Type u} {φ : WordMorphism α} {a : α}
    (ha : φ.IsProlongable a) (k : ℕ) : MemStabilizer (φ.fixedPoint ha) (φ.pow k) := by
  induction k with
  | zero => rw [WordMorphism.pow_zero]; exact memStabilizer_id _
  | succ k ih =>
    rw [WordMorphism.pow_succ]; exact memStabilizer_comp (memStabilizer_fixedPoint ha) ih

/-! ### 2. Lemma 13: Correspondence Between `x_γ` and `w_μ` (`article.tex:590-615`) -/

/-- **Lemma 13 (part 1)** (`article.tex:590-604`):
The intertwining relation `γ ∘ π = π ∘ μ`. -/
theorem gamma_compLeft_pi_eq_pi_compRight_mu :
    HeteroWordMorphism.compLeft gammaMorphism piMorphism =
      HeteroWordMorphism.compRight piMorphism muMorphism :=
  HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp)

/-- Iterated intertwining relation `γ^k ∘ π = π ∘ μ^k` (`article.tex:665-666`). -/
theorem gamma_pow_compLeft_pi_eq_pi_compRight_mu_pow (k : ℕ) :
    HeteroWordMorphism.compLeft (gammaMorphism.pow k) piMorphism =
      HeteroWordMorphism.compRight piMorphism (muMorphism.pow k) := by
  induction k with
  | zero => exact HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp)
  | succ k ih =>
    refine HeteroWordMorphism.ext (funext fun b ↦ ?_)
    simp only [HeteroWordMorphism.compLeft_mapLetter, HeteroWordMorphism.compRight_mapLetter,
      WordMorphism.pow_succ, WordMorphism.comp_mapLetter, WordMorphism.expand_comp]
    have h1 := congrArg (fun π ↦ gammaMorphism.expand (π.mapLetter b)) ih
    simp only [HeteroWordMorphism.compLeft_mapLetter,
      HeteroWordMorphism.compRight_mapLetter] at h1
    rw [h1, ← HeteroWordMorphism.expand_compLeft, gamma_compLeft_pi_eq_pi_compRight_mu,
      HeteroWordMorphism.expand_compRight]

private lemma length_piMorphism_expand (w : List BinaryAlphabet) :
    (piMorphism.expand w).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [HeteroWordMorphism.expand_cons, ih] <;> omega

private lemma take_two_mul_piMorphism_expand (w : List BinaryAlphabet) (m : ℕ) :
    (piMorphism.expand w).take (2 * m) = piMorphism.expand (w.take m) := by
  induction w generalizing m with
  | nil => simp
  | cons b w ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.mul_add, Nat.mul_one]
      cases b <;> simp [HeteroWordMorphism.expand_cons, List.take_succ_cons, ih]

private lemma drop_two_mul_piMorphism_expand (w : List BinaryAlphabet) (m : ℕ) :
    (piMorphism.expand w).drop (2 * m) = piMorphism.expand (w.drop m) := by
  induction w generalizing m with
  | nil => simp
  | cons b w ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.mul_add, Nat.mul_one]
      cases b <;> simp [HeteroWordMorphism.expand_cons, List.drop_succ_cons, ih]

/-- The coding morphism `π : {x, y}^* → {a, b, c}^*` is injective (`article.tex:607-613`). -/
theorem piMorphism_expand_injective : Function.Injective piMorphism.expand := by
  intro w₁; induction w₁ with
  | nil =>
    intro w₂ h; cases w₂ with
    | nil => rfl | cons b w₂ => cases b <;> simp [HeteroWordMorphism.expand_cons] at h
  | cons b₁ w₁ ih =>
    intro w₂ h; cases w₂ with
    | nil => cases b₁ <;> simp [HeteroWordMorphism.expand_cons] at h
    | cons b₂ w₂ =>
      cases b₁ <;> cases b₂ <;>
        simp only [HeteroWordMorphism.expand_cons, piMorphism_mapLetter_x,
          piMorphism_mapLetter_y, List.cons_append, List.nil_append, List.cons.injEq,
          reduceCtorEq, false_and, true_and] at h
      · exact congrArg (List.cons .x) (ih h)
      · exact congrArg (List.cons .y) (ih h)

private lemma piMorphism_iterWord_prefix_gammaMorphism_iterWord (k : ℕ) :
    piMorphism.expand (muMorphism.iterWord .x k) <+: gammaMorphism.iterWord .a (k + 1) := by
  induction k with
  | zero => exact ⟨[.a], by simp [WordMorphism.iterWord_one]⟩
  | succ k ih =>
    rw [WordMorphism.iterWord_succ, ← HeteroWordMorphism.expand_compRight,
      ← gamma_compLeft_pi_eq_pi_compRight_mu, HeteroWordMorphism.expand_compLeft,
      WordMorphism.iterWord_succ gammaMorphism]
    exact gammaMorphism.expand_prefix_of_prefix ih

private lemma infPrefix_xGamma_two_mul (n : ℕ) :
    List.infPrefix xGamma (2 * n) = piMorphism.expand (List.infPrefix wMu n) := by
  obtain ⟨k, hk⟩ := isProlongable_muMorphism.2 n
  have hpref1 : List.infPrefix wMu n <+: muMorphism.iterWord .x k := by
    rw [← muMorphism.infPrefix_fixedPoint_iterWord isProlongable_muMorphism k, ← wMu_def]
    exact List.infPrefix_prefix_of_le (le_of_lt hk)
  rcases hpref1 with ⟨t, ht⟩
  have hpref2 : piMorphism.expand (List.infPrefix wMu n) <+:
      piMorphism.expand (muMorphism.iterWord .x k) :=
    ⟨piMorphism.expand t, by rw [← ht, HeteroWordMorphism.expand_append]⟩
  have hinf := infPrefix_eq_of_prefix
    (gammaMorphism.infPrefix_fixedPoint_iterWord isProlongable_gammaMorphism (k + 1))
    (hpref2.trans (piMorphism_iterWord_prefix_gammaMorphism_iterWord k))
  rw [← xGamma_def, length_piMorphism_expand, List.length_infPrefix] at hinf; exact hinf

/-- **Lemma 13 (part 2)** (`article.tex:592-593`):
The coding morphism `π` maps `w_μ` to `x_γ` (`π(w_μ) = x_γ`). -/
theorem mapsInfiniteWord_pi_wMu_xGamma : MapsInfiniteWord piMorphism wMu xGamma := by
  rw [mapsInfiniteWord_iff]; refine ⟨fun n ↦ ?_, fun m ↦ ⟨m + 1, ?_⟩⟩
  · rw [length_piMorphism_expand, List.length_infPrefix]; exact infPrefix_xGamma_two_mul n
  · rw [length_piMorphism_expand, List.length_infPrefix]; omega

private lemma pair_xGamma_two_mul (n : ℕ) :
    [xGamma (2 * n), xGamma (2 * n + 1)] = piMorphism.mapLetter (wMu n) := by
  have h1 := infPrefix_xGamma_two_mul (n + 1)
  rw [Nat.mul_add, Nat.mul_one, List.infPrefix_succ, List.infPrefix_succ, List.append_assoc,
    List.infPrefix_succ wMu, HeteroWordMorphism.expand_append, HeteroWordMorphism.expand_singleton,
    ← infPrefix_xGamma_two_mul n] at h1
  exact List.append_cancel_left h1

/-- At every even position `2n`, `x_γ` has the letter `a` (`article.tex:583-586`). -/
theorem xGamma_two_mul (n : ℕ) : xGamma (2 * n) = .a := by
  have h := pair_xGamma_two_mul n; cases hmu : wMu n <;> rw [hmu] at h
  · rw [piMorphism_mapLetter_x] at h; exact (List.cons.inj h).1
  · rw [piMorphism_mapLetter_y] at h; exact (List.cons.inj h).1

/-- At every odd position `2n + 1`, `x_γ` has `c` when `(w_μ)_n = x` and `b` when `(w_μ)_n = y`
(`article.tex:583-587`). -/
theorem xGamma_two_mul_add_one (n : ℕ) :
    xGamma (2 * n + 1) = match wMu n with | .x => .c | .y => .b := by
  have h := pair_xGamma_two_mul n; cases hmu : wMu n <;> rw [hmu] at h
  · rw [piMorphism_mapLetter_x] at h; exact (List.cons.inj (List.cons.inj h).2).1
  · rw [piMorphism_mapLetter_y] at h; exact (List.cons.inj (List.cons.inj h).2).1

/-- A position `m` in `x_γ` holds the letter `a` if and only if `m` is even
(`article.tex:583-585`). -/
theorem xGamma_eq_a_iff_even (m : ℕ) : xGamma m = .a ↔ m % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · simp only [h0, iff_true]; rw [show m = 2 * (m / 2) by omega, xGamma_two_mul]
  · simp only [h1, Nat.one_ne_zero, iff_false]
    rw [show m = 2 * (m / 2) + 1 by omega, xGamma_two_mul_add_one]; cases wMu (m / 2) <;> decide

/-- **Lemma 13 (part 3)** (`article.tex:592-593`):
There exists a unique right-infinite word `w` over `{x, y}` such that `π(w) = x_γ`
(namely `w_μ`). -/
theorem existsUnique_mapsInfiniteWord_pi_xGamma :
    ∃! w : ℕ → BinaryAlphabet, MapsInfiniteWord piMorphism w xGamma := by
  refine ⟨wMu, mapsInfiniteWord_pi_wMu_xGamma, fun w hw ↦ funext fun n ↦ ?_⟩
  dsimp only at hw; rw [mapsInfiniteWord_iff] at hw; have h1 := hw.1 (n + 1)
  rw [length_piMorphism_expand, List.length_infPrefix, infPrefix_xGamma_two_mul] at h1
  have hget := congrArg (·[n]?) (piMorphism_expand_injective h1.symm)
  simp only [List.getElem?_infPrefix, Nat.lt_succ_self, ↓reduceIte] at hget
  exact Option.some.inj hget

/-! ### 3. Lemma 14: Odd or Even Image Lengths in `Stab(x_γ)` (`article.tex:617-635`) -/

private abbrev wMu12 : List BinaryAlphabet := [.x, .y, .x, .x, .y, .x, .y, .x, .y, .x, .x, .y]

private lemma infPrefix_wMu_twelve : List.infPrefix wMu 12 = wMu12 := by
  have h3 : muMorphism.iterWord .x 3 = wMu12 := by simp [WordMorphism.iterWord_succ]
  have h := muMorphism.infPrefix_fixedPoint_iterWord isProlongable_muMorphism 3
  rw [← wMu_def, h3] at h; exact h

private lemma infPrefix_wMu_take (n : ℕ) (hn : n ≤ 12) : List.infPrefix wMu n = wMu12.take n := by
  have h := congrArg (List.take n) infPrefix_wMu_twelve
  rw [List.infPrefix_take, show min n 12 = n by omega] at h; exact h

private lemma infPrefix_xGamma_ten :
    List.infPrefix xGamma 10 = [.a, .c, .a, .b, .a, .c, .a, .c, .a, .b] := by
  have h := infPrefix_xGamma_two_mul 5; rw [infPrefix_wMu_take 5 (by omega)] at h; simpa using h

private lemma even_length_of_append_prefix_xGamma {P Q W : List TernaryAlphabet}
    (hW : List.infPrefix xGamma W.length = W) (hQ : Q <+: W) (hPQ : P ++ Q <+: W) (hQne : Q ≠ []) :
    P.length % 2 = 0 := by
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
  have hQinf : List.infPrefix xGamma Q.length = Q := infPrefix_eq_of_prefix hW hQ
  have hPQinf : List.infPrefix xGamma (P ++ Q).length = P ++ Q := infPrefix_eq_of_prefix hW hPQ
  have hQ0 : Q[0] = .a := by
    have h0 := congrArg (·[0]?) hQinf.symm
    simp only [List.getElem?_eq_getElem hQpos, List.getElem?_infPrefix, hQpos, ↓reduceIte] at h0
    rw [Option.some.inj h0, ← xGamma_two_mul 0, Nat.mul_zero]
  have hPlen : P.length < (P ++ Q).length := by rw [List.length_append]; omega
  have hP0 : xGamma P.length = .a := by
    have hPget := congrArg (·[P.length]?) hPQinf
    simp only [List.getElem?_infPrefix, hPlen, ↓reduceIte,
      List.getElem?_eq_getElem hPlen] at hPget
    have happ : (P ++ Q)[P.length] = Q[0] := by
      rw [List.getElem_append_right (le_refl P.length)]; simp
    rw [Option.some.inj hPget, happ, hQ0]
  exact (xGamma_eq_a_iff_even P.length).1 hP0

private lemma expand_piMorphism_eq_nil_of_ac_ab {φ : WordMorphism TernaryAlphabet}
    (hac : φ.expand [.a, .c] = []) (hab : φ.expand [.a, .b] = [])
    (z : List BinaryAlphabet) : φ.expand (piMorphism.expand z) = [] := by
  induction z with
  | nil => simp
  | cons b z ih =>
    rw [HeteroWordMorphism.expand_cons, WordMorphism.expand_append, ih, List.append_nil]
    cases b <;> simp [hac, hab]

/-- **Lemma 14** (`article.tex:617-635`):
If `φ ∈ Stab(x_γ)`, then `|φ(a)|`, `|φ(b)|`, and `|φ(c)|` are all odd or all even. -/
theorem odd_or_even_length_of_memStabilizer_xGamma {φ : WordMorphism TernaryAlphabet}
    (hφ : MemStabilizer xGamma φ) :
    ((φ.mapLetter .a).length % 2 = 1 ∧ (φ.mapLetter .b).length % 2 = 1 ∧
      (φ.mapLetter .c).length % 2 = 1) ∨
    ((φ.mapLetter .a).length % 2 = 0 ∧ (φ.mapLetter .b).length % 2 = 0 ∧
      (φ.mapLetter .c).length % 2 = 0) := by
  rw [memStabilizer_iff] at hφ; set U := φ.expand [.a, .c]; set V := φ.expand [.a, .b]
  set W := φ.expand (List.infPrefix xGamma 10)
  have hW : List.infPrefix xGamma W.length = W := hφ.1 10
  have hW_eq : W = U ++ V ++ U ++ U ++ V := by
    dsimp [W, U, V]; rw [infPrefix_xGamma_ten]; simp [WordMorphism.expand_cons, List.append_assoc]
  have hU_len : U.length = (φ.mapLetter .a).length + (φ.mapLetter .c).length := by dsimp [U]; simp
  have hV_len : V.length = (φ.mapLetter .a).length + (φ.mapLetter .b).length := by dsimp [V]; simp
  have hUV_even : U.length % 2 = 0 ∧ V.length % 2 = 0 := by
    by_cases hUne : U ≠ []
    · have hU_pref : U <+: W := ⟨V ++ U ++ U ++ V, by rw [hW_eq]; simp [List.append_assoc]⟩
      have h1_pref : (U ++ V) ++ U <+: W := ⟨U ++ V, by rw [hW_eq]; simp [List.append_assoc]⟩
      have hev1 := even_length_of_append_prefix_xGamma hW hU_pref h1_pref hUne
      have hev2 := even_length_of_append_prefix_xGamma hW hU_pref ⟨V, hW_eq.symm⟩ hUne
      simp only [List.length_append] at hev1 hev2; omega
    · push Not at hUne
      have hVne : V ≠ [] := fun hV0 ↦ by
        obtain ⟨n, hn⟩ := hφ.2 0
        have hexp := φ.expand_prefix_of_prefix
          (List.infPrefix_prefix_of_le (w := xGamma) (m := n) (n := 2 * n) (by omega))
        rw [infPrefix_xGamma_two_mul, expand_piMorphism_eq_nil_of_ac_ab hUne hV0] at hexp
        simp [List.prefix_nil.1 hexp] at hn
      have hW_V : W = V ++ V := by rw [hW_eq, hUne]; simp
      exact ⟨by simp [hUne],
        even_length_of_append_prefix_xGamma hW ⟨V, hW_V.symm⟩ ⟨[], by simp [hW_V]⟩ hVne⟩
  omega

/-! ### 4. Sturmian Factorization of `μ` and Rigidity of `w_μ` (`article.tex:638-641`, `663-665`) -/

/-- The binary morphism `μ : x ↦ xy, y ↦ xxy` is a Sturmian morphism (`article.tex:638-639`). -/
theorem isSturmianMorphism_muMorphism : IsSturmianMorphism muMorphism := by
  have hfac : muMorphism = sturmianGenE0.comp (sturmianGenE1.comp sturmianGenE) :=
    WordMorphism.ext (funext fun z ↦ by cases z <;> simp)
  rw [hfac]; exact IsSturmianMorphism.comp .genE0 (.comp .genE1 .genE)

private lemma length_muMorphism_expand_bounds (w : List BinaryAlphabet) :
    2 * w.length ≤ (muMorphism.expand w).length ∧
      (muMorphism.expand w).length ≤ 3 * w.length := by
  induction w with
  | nil => simp | cons b w ih => cases b <;> simp [WordMorphism.expand_cons] <;> omega

private lemma muMorphism_expand_injective : Function.Injective muMorphism.expand := by
  intro w₁; induction w₁ with
  | nil =>
    intro w₂ h; cases w₂ with
    | nil => rfl | cons b w₂ => cases b <;> simp [WordMorphism.expand_cons] at h
  | cons b₁ w₁ ih =>
    intro w₂ h; cases w₂ with
    | nil => cases b₁ <;> simp [WordMorphism.expand_cons] at h
    | cons b₂ w₂ =>
      cases b₁ <;> cases b₂ <;>
        simp only [WordMorphism.expand_cons, muMorphism_mapLetter_x, muMorphism_mapLetter_y,
          List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq, false_and,
          true_and] at h
      · exact congrArg (List.cons .x) (ih h)
      · exact congrArg (List.cons .y) (ih h)

private lemma muMorphism_expand_prefix_iff {w₁ w₂ : List BinaryAlphabet} :
    muMorphism.expand w₁ <+: muMorphism.expand w₂ ↔ w₁ <+: w₂ := by
  refine ⟨?_, fun h ↦ muMorphism.expand_prefix_of_prefix h⟩
  induction w₁ generalizing w₂ with
  | nil => intro _; exact List.nil_prefix
  | cons b₁ w₁ ih =>
    rintro ⟨t, ht⟩; cases w₂ with
    | nil => cases b₁ <;> simp [WordMorphism.expand_cons] at ht
    | cons b₂ w₂ =>
      cases b₁ <;> cases b₂ <;>
        simp only [WordMorphism.expand_cons, muMorphism_mapLetter_x, muMorphism_mapLetter_y,
          List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq, false_and,
          true_and] at ht
      · exact (List.prefix_cons_inj _).2 (ih ⟨t, ht⟩)
      · exact (List.prefix_cons_inj _).2 (ih ⟨t, ht⟩)

private lemma suffix_y_right_of_append {A P : List BinaryAlphabet}
    (h : [.y] <:+ A ++ P) : P = [] ∨ [.y] <:+ P := by
  rcases P.eq_nil_or_concat with rfl | ⟨P', c, rfl⟩
  · exact Or.inl rfl
  · rw [List.concat_eq_append] at h ⊢; right; rcases h with ⟨t, ht⟩; rw [← List.append_assoc] at ht
    have hlast := congrArg List.getLast? ht
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
    cases Option.some.inj hlast; exact ⟨P', rfl⟩

private lemma exists_muMorphism_expand_of_prefix {w P : List BinaryAlphabet}
    (hP : P <+: muMorphism.expand w) (hy : P = [] ∨ [.y] <:+ P) :
    ∃ u : List BinaryAlphabet, muMorphism.expand u = P := by
  induction w generalizing P with
  | nil => simp only [WordMorphism.expand_nil, List.prefix_nil] at hP; exact ⟨[], hP.symm⟩
  | cons b w ih =>
    rcases hy with rfl | hy
    · exact ⟨[], rfl⟩
    · rcases hP with ⟨s, hs⟩; cases b with
      | x =>
        rw [WordMorphism.expand_cons, muMorphism_mapLetter_x] at hs
        rcases P with _ | ⟨c₁, _ | ⟨c₂, P'⟩⟩
        · simp at hy
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
          rcases hs with ⟨rfl, _⟩; exact False.elim (by revert hy; decide)
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
          rcases hs with ⟨rfl, rfl, hs'⟩
          obtain ⟨u', hu'⟩ := ih ⟨s, hs'⟩ (suffix_y_right_of_append (A := [.x, .y]) hy)
          exact ⟨.x :: u', by simp [WordMorphism.expand_cons, hu']⟩
      | y =>
        rw [WordMorphism.expand_cons, muMorphism_mapLetter_y] at hs
        rcases P with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, P'⟩⟩⟩
        · simp at hy
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
          rcases hs with ⟨rfl, _⟩; exact False.elim (by revert hy; decide)
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
          rcases hs with ⟨rfl, rfl, _⟩; exact False.elim (by revert hy; decide)
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
          rcases hs with ⟨rfl, rfl, rfl, hs'⟩
          obtain ⟨u', hu'⟩ := ih ⟨s, hs'⟩ (suffix_y_right_of_append (A := [.x, .x, .y]) hy)
          exact ⟨.y :: u', by simp [WordMorphism.expand_cons, hu']⟩

private lemma length_muMorphism_expand_ne_one (v : List BinaryAlphabet) :
    (muMorphism.expand v).length ≠ 1 := by
  cases v with | nil => simp | cons b v => cases b <;> simp [WordMorphism.expand_cons]

private lemma not_prefix_append_y_muMorphism_expand {w Q : List BinaryAlphabet}
    (hQ : Q ++ [.y] <+: muMorphism.expand w) (hy : [.y] <:+ Q) : False := by
  obtain ⟨v₁, hv₁⟩ := exists_muMorphism_expand_of_prefix ((List.prefix_append Q [.y]).trans hQ)
    (Or.inr hy)
  obtain ⟨v₂, hv₂⟩ := exists_muMorphism_expand_of_prefix hQ (Or.inr ⟨Q, rfl⟩)
  have hv12 : v₁ <+: v₂ := by
    rw [← muMorphism_expand_prefix_iff, hv₁, hv₂]; exact List.prefix_append Q [.y]
  rcases hv12 with ⟨v₃, rfl⟩; rw [WordMorphism.expand_append, hv₁] at hv₂
  exact length_muMorphism_expand_ne_one v₃ (by rw [List.append_cancel_left hv₂]; rfl)

private lemma exists_muMorphism_expand_of_append_xyxxy_prefix_wMu {P : List BinaryAlphabet}
    (hP : List.infPrefix wMu (P ++ [BinaryAlphabet.x, .y, .x, .x, .y]).length =
      P ++ [BinaryAlphabet.x, .y, .x, .x, .y]) :
    ∃ u : List BinaryAlphabet, muMorphism.expand u = P := by
  rw [wMu_def] at hP; obtain ⟨k, hk⟩ := prefix_iterWord_of_infPrefix_eq isProlongable_muMorphism hP
  have hk2 : P ++ [.x, .y, .x, .x, .y] <+:
      muMorphism.expand (muMorphism.expand (muMorphism.iterWord .x k)) := by
    simpa [WordMorphism.iterWord_succ] using
      hk.trans (isProlongable_muMorphism.iterWord_isPrefix_of_le (Nat.le_add_right k 2))
  have hsub : P ++ [.x, .y] <+: P ++ [.x, .y, .x, .x, .y] :=
    ⟨[.x, .x, .y], by simp [List.append_assoc]⟩
  obtain ⟨u, hu⟩ := exists_muMorphism_expand_of_prefix (hsub.trans hk2)
    (Or.inr ⟨P ++ [.x], by simp⟩)
  rcases u.eq_nil_or_concat with rfl | ⟨u', b, rfl⟩
  · have hlen := congrArg List.length hu; simp at hlen
  · cases b with
    | x =>
      rw [List.concat_eq_append, WordMorphism.expand_append, WordMorphism.expand_singleton,
        muMorphism_mapLetter_x] at hu; exact ⟨u', List.append_cancel_right hu⟩
    | y =>
      rw [List.concat_eq_append, WordMorphism.expand_append, WordMorphism.expand_singleton,
        muMorphism_mapLetter_y] at hu
      have hP_eq : P = muMorphism.expand u' ++ [.x] :=
        (List.append_cancel_right (by simpa [List.append_assoc] using hu)).symm
      have hexp : muMorphism.expand (u' ++ [.y, .y]) = P ++ [.x, .y, .x, .x, .y] := by
        rw [hP_eq, WordMorphism.expand_append]; simp [WordMorphism.expand_cons, List.append_assoc]
      rw [← hexp, muMorphism_expand_prefix_iff] at hk2
      exact False.elim (not_prefix_append_y_muMorphism_expand
        (by simpa [List.append_assoc] using hk2) ⟨u', rfl⟩)

private lemma exists_muMorphism_expand_of_append_prefix_wMu_of_le {P S : List BinaryAlphabet}
    (hPS : List.infPrefix wMu (P ++ S).length = P ++ S)
    (hS : List.infPrefix wMu S.length = S) (hSlen : 5 ≤ S.length) :
    ∃ u : List BinaryAlphabet, muMorphism.expand u = P := by
  rcases prefix_of_infPrefix_eq (infPrefix_wMu_take 5 (by omega)) hS hSlen with ⟨R, rfl⟩
  have hpref : P ++ [.x, .y, .x, .x, .y] <+: P ++ ([.x, .y, .x, .x, .y] ++ R) :=
    ⟨R, by simp [List.append_assoc]⟩
  exact exists_muMorphism_expand_of_append_xyxxy_prefix_wMu (infPrefix_eq_of_prefix hPS hpref)

private lemma exists_muMorphism_expand_of_append_mem_range {A B : List BinaryAlphabet}
    (hA : ∃ a, muMorphism.expand a = A) (hAB : ∃ b, muMorphism.expand b = A ++ B) :
    ∃ c, muMorphism.expand c = B := by
  rcases hA with ⟨a, rfl⟩; rcases hAB with ⟨b, hb⟩
  rcases muMorphism_expand_prefix_iff.1 ⟨B, hb.symm⟩ with ⟨c, rfl⟩
  rw [WordMorphism.expand_append] at hb; exact ⟨c, List.append_cancel_left hb⟩

private lemma infPrefix_wMu_expand_take {σ : WordMorphism BinaryAlphabet}
    (hσ : MemStabilizer wMu σ) (n : ℕ) (hn : n ≤ 12) :
    List.infPrefix wMu (σ.expand (wMu12.take n)).length = σ.expand (wMu12.take n) := by
  simpa [infPrefix_wMu_take n hn] using (memStabilizer_iff.1 hσ).1 n

private lemma prefix_wMu12_of_expand_take {σ : WordMorphism BinaryAlphabet}
    (hσ : MemStabilizer wMu σ) (n : ℕ) (hn : n ≤ 12)
    (hlen : (σ.expand (wMu12.take n)).length ≤ 12) : σ.expand (wMu12.take n) <+: wMu12 :=
  prefix_of_infPrefix_eq (infPrefix_wMu_expand_take hσ n hn) infPrefix_wMu_twelve hlen

private lemma small_stabilizer_wMu_cases {lu lv : ℕ} (hsmall : 2 * lu + lv < 5) :
    let u := wMu12.take lu; let v := (wMu12.drop lu).take lv
    u ++ v ++ u ++ u ++ v ++ u ++ v ++ u <+: wMu12 → (lu = 0 ∧ lv = 0) ∨ (lu = 1 ∧ lv = 1) := by
  have hlu : lu < 3 := by omega
  have hlv : lv < 5 := by omega
  revert hsmall; generalize lu = a, lv = b at hlu hlv ⊢
  rcases a with _ | _ | _ | a <;> try omega
  all_goals rcases b with _ | _ | _ | _ | _ | b <;> try omega
  all_goals decide

private lemma memStabilizer_wMu_of_comp_muMorphism {σ' : WordMorphism BinaryAlphabet}
    (h : MemStabilizer wMu (muMorphism.comp σ')) : MemStabilizer wMu σ' := by
  rw [memStabilizer_iff] at h ⊢; refine ⟨fun n ↦ ?_, fun m ↦ ?_⟩
  · have h1 := h.1 n; rw [WordMorphism.expand_comp, wMu_def] at h1
    obtain ⟨k, hk⟩ := prefix_iterWord_of_infPrefix_eq isProlongable_muMorphism h1
    rw [← wMu_def] at hk
    have hk1 : muMorphism.expand (σ'.expand (List.infPrefix wMu n)) <+:
        muMorphism.expand (muMorphism.iterWord .x k) := by
      simpa [WordMorphism.iterWord_succ] using
        hk.trans (isProlongable_muMorphism.iterWord_isPrefix_succ k)
    have hinf := infPrefix_eq_of_prefix
      (muMorphism.infPrefix_fixedPoint_iterWord isProlongable_muMorphism k)
      (muMorphism_expand_prefix_iff.1 hk1)
    simpa [wMu_def] using hinf
  · obtain ⟨n, hn⟩ := h.2 (3 * m); rw [WordMorphism.expand_comp] at hn
    have hle := (length_muMorphism_expand_bounds (σ'.expand (List.infPrefix wMu n))).2
    exact ⟨n, by omega⟩

private lemma exists_pow_mu_of_memStabilizer_wMu_aux :
    ∀ (N : ℕ) (σ : WordMorphism BinaryAlphabet),
      (σ.mapLetter .x).length + (σ.mapLetter .y).length ≤ N →
      MemStabilizer wMu σ → ∃ k : ℕ, σ = muMorphism.pow k := by
  intro N; induction N with
  | zero =>
    intro σ hN hσ
    have hx : σ.mapLetter .x = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : σ.mapLetter .y = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨n, hn⟩ := (memStabilizer_iff.1 hσ).2 0
    have hnil : ∀ w : List BinaryAlphabet, σ.expand w = [] := fun w ↦ by
      induction w with
      | nil => rfl | cons b w ih => cases b <;> simp [WordMorphism.expand_cons, hx, hy, ih]
    simp [hnil] at hn
  | succ N ih =>
    intro σ hN hσ; set u := σ.mapLetter .x; set v := σ.mapLetter .y
    by_cases hsmall : 2 * u.length + v.length < 5
    · have hu_pref : u <+: wMu12 := by
        simpa [u] using prefix_wMu12_of_expand_take hσ 1 (by omega)
          (by simp only [List.take, WordMorphism.expand_cons, WordMorphism.expand_nil,
            List.append_nil]; change u.length ≤ 12; omega)
      have huv_pref : u ++ v <+: wMu12 := by
        simpa [u, v] using prefix_wMu12_of_expand_take hσ 2 (by omega)
          (by simp only [List.take, WordMorphism.expand_cons, WordMorphism.expand_nil,
            List.append_nil, List.length_append]; change u.length + v.length ≤ 12; omega)
      have hu_eq : u = wMu12.take u.length := by
        rcases hu_pref with ⟨t, ht⟩; rw [← ht, List.take_left]
      have hv_eq : v = (wMu12.drop u.length).take v.length := by
        rcases huv_pref with ⟨t, ht⟩
        have h1 := congrArg (fun l ↦ (l.drop u.length).take v.length) ht
        rw [List.append_assoc, List.drop_left, List.take_left] at h1; exact h1
      have h8_pref : u ++ v ++ u ++ u ++ v ++ u ++ v ++ u <+: wMu12 := by
        have h := prefix_wMu12_of_expand_take hσ 8 (by omega) (by
          simp only [List.take, WordMorphism.expand_cons, WordMorphism.expand_nil,
            List.length_append, List.length_nil]
          change u.length + (v.length + (u.length + (u.length +
            (v.length + (u.length + (v.length + (u.length + 0))))))) ≤ 12; omega)
        simpa [u, v, WordMorphism.expand_cons, List.append_assoc] using h
      have h8_pref' :
          let u0 := wMu12.take u.length; let v0 := (wMu12.drop u.length).take v.length
          u0 ++ v0 ++ u0 ++ u0 ++ v0 ++ u0 ++ v0 ++ u0 <+: wMu12 := by
        simpa [← hu_eq, ← hv_eq] using h8_pref
      rcases small_stabilizer_wMu_cases hsmall h8_pref' with ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩
      · exact ih σ (by change u.length + v.length ≤ N; omega) hσ
      · refine ⟨0, WordMorphism.ext (funext fun b ↦ ?_)⟩; cases b
        · change u = _; rw [hu_eq, hu1]; simp
        · change v = _; rw [hv_eq, hu1, hv1]; simp
    · have hge5 : 5 ≤ (u ++ v ++ u).length := by simp only [List.length_append]; omega
      have h3_inf : List.infPrefix wMu (u ++ v ++ u).length = u ++ v ++ u := by
        simpa [u, v, WordMorphism.expand_cons, List.append_assoc] using
          infPrefix_wMu_expand_take hσ 3 (by omega)
      have h6_inf : List.infPrefix wMu ((u ++ v ++ u) ++ (u ++ v ++ u)).length =
          (u ++ v ++ u) ++ (u ++ v ++ u) := by
        simpa [u, v, WordMorphism.expand_cons, List.append_assoc] using
          infPrefix_wMu_expand_take hσ 6 (by omega)
      have h8_inf : List.infPrefix wMu (((u ++ v ++ u) ++ (u ++ v)) ++ (u ++ v ++ u)).length =
          ((u ++ v ++ u) ++ (u ++ v)) ++ (u ++ v ++ u) := by
        simpa [u, v, WordMorphism.expand_cons, List.append_assoc] using
          infPrefix_wMu_expand_take hσ 8 (by omega)
      have h_uvu := exists_muMorphism_expand_of_append_prefix_wMu_of_le h6_inf h3_inf hge5
      have h_uvu_uv := exists_muMorphism_expand_of_append_prefix_wMu_of_le h8_inf h3_inf hge5
      have h_uv := exists_muMorphism_expand_of_append_mem_range h_uvu h_uvu_uv
      obtain ⟨u', hu'⟩ := exists_muMorphism_expand_of_append_mem_range h_uv h_uvu
      obtain ⟨v', hv'⟩ := exists_muMorphism_expand_of_append_mem_range ⟨u', hu'⟩ h_uv
      let σ' : WordMorphism BinaryAlphabet := ⟨fun | .x => u' | .y => v'⟩
      have hσ_comp : σ = muMorphism.comp σ' :=
        WordMorphism.ext (funext fun b ↦ by cases b <;> simp [σ', u, v, hu', hv'])
      have hσ' : MemStabilizer wMu σ' := memStabilizer_wMu_of_comp_muMorphism (by rwa [← hσ_comp])
      have hlen_u : 2 * u'.length ≤ u.length := by
        rw [← hu']; exact (length_muMorphism_expand_bounds u').1
      have hlen_v : 2 * v'.length ≤ v.length := by
        rw [← hv']; exact (length_muMorphism_expand_bounds v').1
      have hlen' : (σ'.mapLetter .x).length + (σ'.mapLetter .y).length ≤ N := by
        change u'.length + v'.length ≤ N; have : u.length + v.length ≤ N + 1 := hN; omega
      obtain ⟨k, hk⟩ := ih σ' hlen' hσ'
      exact ⟨k + 1, by rw [WordMorphism.pow_succ, ← hk, hσ_comp]⟩

/-- Characterization of the stabilizer of `w_μ`: `Stab(w_μ) = ⟨μ⟩` (`article.tex:663-665`). -/
theorem memStabilizer_wMu_iff_exists_pow_mu (σ : WordMorphism BinaryAlphabet) :
    MemStabilizer wMu σ ↔ ∃ k : ℕ, σ = muMorphism.pow k := by
  refine ⟨fun hσ ↦ exists_pow_mu_of_memStabilizer_wMu_aux _ σ (le_refl _) hσ, ?_⟩
  rintro ⟨k, rfl⟩; rw [wMu_def]; exact memStabilizer_pow_fixedPoint isProlongable_muMorphism k

/-- The Sturmian fixed point `w_μ` is rigid (`article.tex:640`, `663-664`). -/
theorem isRigidWord_wMu : IsRigidWord wMu := by
  rw [isRigidWord_iff]; refine ⟨muMorphism, Set.ext fun σ ↦ ?_⟩
  rw [mem_stabilizerSet_iff]; exact memStabilizer_wMu_iff_exists_pow_mu σ

/-! ### 5. Proposition 15: Stabilizer of `x_γ` (`article.tex:643-707`) -/

/-- **Proposition 15** (`article.tex:643-676`):
A morphism `φ` stabilizes `x_γ` if and only if `φ ∘ π = γ^k ∘ π` for some `k ∈ ℕ`. -/
theorem memStabilizer_xGamma_iff_exists_pow_gamma (φ : WordMorphism TernaryAlphabet) :
    MemStabilizer xGamma φ ↔
      ∃ k : ℕ,
        HeteroWordMorphism.compLeft φ piMorphism =
          HeteroWordMorphism.compLeft (gammaMorphism.pow k) piMorphism := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · have hpar := odd_or_even_length_of_memStabilizer_xGamma hφ
    set U := φ.expand [.a, .c]; set V := φ.expand [.a, .b]
    have hU_even : U.length % 2 = 0 := by dsimp [U]; simp; omega
    have hV_even : V.length % 2 = 0 := by dsimp [V]; simp; omega
    have h4 : List.infPrefix xGamma 4 = piMorphism.expand [.x, .y] := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, infPrefix_xGamma_two_mul, infPrefix_wMu_take 2 (by omega)]
      rfl
    have hUV_eq : φ.expand (List.infPrefix xGamma 4) = U ++ V := by
      rw [h4]; dsimp [U, V]; simp [WordMorphism.expand_cons, List.append_assoc]
    have hUV_inf : List.infPrefix xGamma (U ++ V).length = U ++ V := by
      rw [← hUV_eq]; exact (memStabilizer_iff.1 hφ).1 4
    let mU := U.length / 2; let mV := V.length / 2
    have hmU : U.length = 2 * mU := by omega
    have hmV : V.length = 2 * mV := by omega
    have hUV_len : (U ++ V).length = 2 * (mU + mV) := by
      rw [List.length_append, hmU, hmV, Nat.mul_add]
    rw [hUV_len, infPrefix_xGamma_two_mul] at hUV_inf
    let u := (List.infPrefix wMu (mU + mV)).take mU
    let v := ((List.infPrefix wMu (mU + mV)).drop mU).take mV
    have hu : piMorphism.expand u = U := by
      dsimp [u]; rw [← take_two_mul_piMorphism_expand, hUV_inf, ← hmU, List.take_left]
    have hv : piMorphism.expand v = V := by
      dsimp [v]; rw [← take_two_mul_piMorphism_expand, ← drop_two_mul_piMorphism_expand, hUV_inf,
        ← hmU, ← hmV, List.drop_left, List.take_length]
    let σ : WordMorphism BinaryAlphabet := ⟨fun | .x => u | .y => v⟩
    have hcomp : HeteroWordMorphism.compLeft φ piMorphism =
        HeteroWordMorphism.compRight piMorphism σ :=
      HeteroWordMorphism.ext (funext fun b ↦ by
        cases b <;> simp only [HeteroWordMorphism.compLeft_mapLetter,
          HeteroWordMorphism.compRight_mapLetter, piMorphism_mapLetter_x,
          piMorphism_mapLetter_y, σ, hu, hv] <;> rfl)
    have hσ : MemStabilizer wMu σ := by
      rw [memStabilizer_iff]; refine ⟨fun n ↦ ?_, fun m ↦ ?_⟩
      · have hexp : φ.expand (List.infPrefix xGamma (2 * n)) =
            piMorphism.expand (σ.expand (List.infPrefix wMu n)) := by
          rw [infPrefix_xGamma_two_mul, ← HeteroWordMorphism.expand_compLeft, hcomp,
            HeteroWordMorphism.expand_compRight]
        have h1 := (memStabilizer_iff.1 hφ).1 (2 * n)
        rw [hexp, length_piMorphism_expand, infPrefix_xGamma_two_mul] at h1
        exact piMorphism_expand_injective h1
      · obtain ⟨N, hN⟩ := (memStabilizer_iff.1 hφ).2 (2 * m + 1)
        have hpref : List.infPrefix xGamma N <+: List.infPrefix xGamma (2 * N) :=
          List.infPrefix_prefix_of_le (by omega)
        have hle := (φ.expand_prefix_of_prefix hpref).length_le
        rw [infPrefix_xGamma_two_mul, ← HeteroWordMorphism.expand_compLeft, hcomp,
          HeteroWordMorphism.expand_compRight, length_piMorphism_expand] at hle
        exact ⟨N, by omega⟩
    obtain ⟨k, hσ_eq⟩ := (memStabilizer_wMu_iff_exists_pow_mu σ).1 hσ
    exact ⟨k, by rw [hcomp, hσ_eq, gamma_pow_compLeft_pi_eq_pi_compRight_mu_pow]⟩
  · rintro ⟨k, hk⟩
    have hpow : MemStabilizer xGamma (gammaMorphism.pow k) := by
      rw [xGamma_def]; exact memStabilizer_pow_fixedPoint isProlongable_gammaMorphism k
    rw [memStabilizer_iff] at hpow ⊢
    have h2n : ∀ n : ℕ, φ.expand (List.infPrefix xGamma (2 * n)) =
        (gammaMorphism.pow k).expand (List.infPrefix xGamma (2 * n)) := fun n ↦ by
      rw [infPrefix_xGamma_two_mul, ← HeteroWordMorphism.expand_compLeft, hk,
        HeteroWordMorphism.expand_compLeft]
    refine ⟨fun n ↦ ?_, fun m ↦ ?_⟩
    · have hpref : φ.expand (List.infPrefix xGamma n) <+:
          (gammaMorphism.pow k).expand (List.infPrefix xGamma (2 * n)) := by
        rw [← h2n n]; exact φ.expand_prefix_of_prefix (List.infPrefix_prefix_of_le (by omega))
      exact infPrefix_eq_of_prefix (hpow.1 (2 * n)) hpref
    · obtain ⟨n, hn⟩ := hpow.2 m; refine ⟨2 * n, ?_⟩; rw [h2n n]
      have hle := ((gammaMorphism.pow k).expand_prefix_of_prefix
        (List.infPrefix_prefix_of_le (w := xGamma) (m := n) (n := 2 * n) (by omega))).length_le
      omega

/-- Set-level statement of **Proposition 15** (`article.tex:643-645`). -/
theorem stabilizerSet_xGamma_eq :
    StabilizerSet xGamma =
      {φ : WordMorphism TernaryAlphabet |
        ∃ k : ℕ,
          HeteroWordMorphism.compLeft φ piMorphism =
            HeteroWordMorphism.compLeft (gammaMorphism.pow k) piMorphism} := by
  ext φ; rw [mem_stabilizerSet_iff]; exact memStabilizer_xGamma_iff_exists_pow_gamma φ

/-- `γ₀ ∈ Stab(x_γ)` (`article.tex:681-688`). -/
theorem memStabilizer_xGamma_gamma0 : MemStabilizer xGamma gamma0Morphism :=
  (memStabilizer_xGamma_iff_exists_pow_gamma gamma0Morphism).2
    ⟨1, HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp)⟩

/-- `γ₁ ∈ Stab(x_γ)` (`article.tex:689-694`). -/
theorem memStabilizer_xGamma_gamma1 : MemStabilizer xGamma gamma1Morphism :=
  (memStabilizer_xGamma_iff_exists_pow_gamma gamma1Morphism).2
    ⟨1, HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp)⟩

/-- `γ₂ ∈ Stab(x_γ)` (`article.tex:695-700`). -/
theorem memStabilizer_xGamma_gamma2 : MemStabilizer xGamma gamma2Morphism :=
  (memStabilizer_xGamma_iff_exists_pow_gamma gamma2Morphism).2
    ⟨1, HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp)⟩

/-- `γ₃ = γ ∈ Stab(x_γ)` (`article.tex:701-706`). -/
theorem memStabilizer_xGamma_gamma3 : MemStabilizer xGamma gamma3Morphism :=
  (memStabilizer_xGamma_iff_exists_pow_gamma gamma3Morphism).2
    ⟨1, HeteroWordMorphism.ext (funext fun b ↦ by cases b <;> simp [gamma3Morphism_def])⟩

/-! ### 6. Lemma 18: Preservation of Primitivity (`article.tex:853-879`) -/

private lemma wordPow_append_self {α : Type u} (u : List α) (p : ℕ) :
    wordPow u p ++ u = wordPow u (p + 1) := by
  induction p with
  | zero => simp | succ p ih => simp [wordPow_succ, List.append_assoc, ih]

private lemma suffix_y_muMorphism_expand {w : List BinaryAlphabet} (hw : w ≠ []) :
    [.y] <:+ muMorphism.expand w := by
  rcases List.exists_cons_of_ne_nil hw with ⟨b, w', rfl⟩; clear hw
  induction w' generalizing b with
  | nil =>
    cases b
    · exact ⟨[.x], by simp⟩
    · exact ⟨[.x, .x], by simp⟩
  | cons b' w' ih =>
    rw [WordMorphism.expand_cons]; rcases ih b' with ⟨t, ht⟩
    exact ⟨muMorphism.mapLetter b ++ t, by rw [List.append_assoc, ht]⟩

/-- **Lemma 18 (i)** (`article.tex:856`, `861-869`):
For every finite word `w ∈ {x, y}^*`, `μ(w)` is primitive if and only if `w` is primitive. -/
theorem isPrimitiveWord_mu_expand_iff (w : List BinaryAlphabet) :
    IsPrimitiveWord (muMorphism.expand w) ↔ IsPrimitiveWord w := by
  refine ⟨fun h ↦ isPrimitiveWord_iff.2 fun u p hup ↦ ?_,
    fun hw ↦ isPrimitiveWord_iff.2 fun u p hup ↦ ?_⟩
  · have hexp : wordPow (muMorphism.expand u) p = muMorphism.expand w := by
      rw [← expand_wordPow, hup]
    obtain ⟨hu, hp⟩ := isPrimitiveWord_iff.1 h (muMorphism.expand u) p hexp
    exact ⟨muMorphism_expand_injective hu, hp⟩
  · have hw_ne : w ≠ [] := hw.ne_nil
    have hexp_ne : muMorphism.expand w ≠ [] := fun h0 ↦
      hw_ne (muMorphism_expand_injective (by simpa using h0))
    rcases p with _ | q
    · rw [wordPow_zero] at hup; exact False.elim (hexp_ne hup.symm)
    · have hu_pref : u <+: muMorphism.expand w := ⟨wordPow u q, by rw [← wordPow_succ, hup]⟩
      have hu_suff : u <:+ muMorphism.expand w := ⟨wordPow u q, by rw [wordPow_append_self, hup]⟩
      have hy_exp : [.y] <:+ muMorphism.expand w := suffix_y_muMorphism_expand hw_ne
      rcases hu_suff with ⟨t, ht⟩; rw [← ht] at hy_exp
      obtain ⟨v, hv⟩ := exists_muMorphism_expand_of_prefix hu_pref (suffix_y_right_of_append hy_exp)
      have hvpow : wordPow v (q + 1) = w :=
        muMorphism_expand_injective (by rw [expand_wordPow, hv, hup])
      obtain ⟨rfl, hq1⟩ := isPrimitiveWord_iff.1 hw v (q + 1) hvpow
      exact ⟨hv.symm, hq1⟩

private lemma getElem_piMorphism_expand_eq_a_iff (w : List BinaryAlphabet) (i : ℕ)
    (hi : i < (piMorphism.expand w).length) : (piMorphism.expand w)[i] = .a ↔ i % 2 = 0 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    rcases i with _ | _ | i
    · cases b <;> simp [HeteroWordMorphism.expand_cons]
    · cases b <;> simp [HeteroWordMorphism.expand_cons]
    · have hi' : i < (piMorphism.expand w).length := by
        cases b <;> simp [HeteroWordMorphism.expand_cons] at hi <;> omega
      have hget : (piMorphism.expand (b :: w))[i + 1 + 1] = (piMorphism.expand w)[i] := by
        cases b <;> simp [HeteroWordMorphism.expand_cons]
      rw [hget, ih i hi', show (i + 1 + 1) % 2 = i % 2 by omega]

/-- The coding morphism `π : {x, y}^* → {a, b, c}^*` preserves and reflects word primitivity
(`article.tex:857`). -/
theorem isPrimitiveWord_pi_expand_iff (w : List BinaryAlphabet) :
    IsPrimitiveWord (piMorphism.expand w) ↔ IsPrimitiveWord w := by
  refine ⟨fun h ↦ isPrimitiveWord_iff.2 fun u p hup ↦ ?_,
    fun hw ↦ isPrimitiveWord_iff.2 fun u p hup ↦ ?_⟩
  · have hexp : wordPow (piMorphism.expand u) p = piMorphism.expand w := by
      rw [← HeteroWordMorphism.expand_wordPow, hup]
    obtain ⟨hu, hp⟩ := isPrimitiveWord_iff.1 h (piMorphism.expand u) p hexp
    exact ⟨piMorphism_expand_injective hu, hp⟩
  · have hw_ne : w ≠ [] := hw.ne_nil
    have hexp_ne : piMorphism.expand w ≠ [] := fun h0 ↦
      hw_ne (piMorphism_expand_injective (by simpa using h0))
    rcases p with _ | _ | q
    · rw [wordPow_zero] at hup; exact False.elim (hexp_ne hup.symm)
    · rw [wordPow_one] at hup; exact ⟨hup, rfl⟩
    · have hu_ne : u ≠ [] := by
        rintro rfl
        have h0 : wordPow ([] : List TernaryAlphabet) (q + 2) = [] := by simp [wordPow_def]
        exact hexp_ne (hup.symm.trans h0)
      have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
      have hu_pref : u <+: piMorphism.expand w :=
        ⟨wordPow u (q + 1), by rw [← wordPow_succ, hup]⟩
      have huu_pref : u ++ u <+: piMorphism.expand w :=
        ⟨wordPow u q, by rw [List.append_assoc, ← wordPow_succ, ← wordPow_succ, hup]⟩
      have h0_lt : 0 < (piMorphism.expand w).length := List.length_pos_of_ne_nil hexp_ne
      have hu0 : u[0] = .a := by
        rw [hu_pref.getElem hu_pos, getElem_piMorphism_expand_eq_a_iff w 0 h0_lt]
      have hu_lt_uu : u.length < (u ++ u).length := by rw [List.length_append]; omega
      have hlen_lt : u.length < (piMorphism.expand w).length :=
        lt_of_lt_of_le hu_lt_uu huu_pref.length_le
      have hul : (piMorphism.expand w)[u.length] = .a := by
        rw [← huu_pref.getElem hu_lt_uu, List.getElem_append_right (le_refl u.length)]
        simpa using hu0
      have heven : u.length % 2 = 0 :=
        (getElem_piMorphism_expand_eq_a_iff w u.length hlen_lt).1 hul
      let m := u.length / 2; have hm : u.length = 2 * m := by omega
      have hu_eq : piMorphism.expand (w.take m) = u := by
        rcases hu_pref with ⟨t, ht⟩
        rw [← take_two_mul_piMorphism_expand, ← hm, ← ht, List.take_left]
      have hvpow : wordPow (w.take m) (q + 2) = w :=
        piMorphism_expand_injective (by rw [HeteroWordMorphism.expand_wordPow, hu_eq, hup])
      obtain ⟨_, hq⟩ := isPrimitiveWord_iff.1 hw (w.take m) (q + 2) hvpow; omega

/-- **Lemma 18 (ii)** (`article.tex:857`, `871-878`):
For every word `w ∈ {ab, ac}^*` (i.e. `w ∈ Set.range piMorphism.expand`), `γ(w)` is primitive if
and only if `w` is primitive. -/
theorem isPrimitiveWord_gamma_expand_of_mem_range_pi {w : List TernaryAlphabet}
    (hw : w ∈ Set.range piMorphism.expand) :
    IsPrimitiveWord (gammaMorphism.expand w) ↔ IsPrimitiveWord w := by
  rcases hw with ⟨z, rfl⟩
  have hcomm : gammaMorphism.expand (piMorphism.expand z) =
      piMorphism.expand (muMorphism.expand z) := by
    rw [← HeteroWordMorphism.expand_compLeft, gamma_compLeft_pi_eq_pi_compRight_mu,
      HeteroWordMorphism.expand_compRight]
  rw [hcomm, isPrimitiveWord_pi_expand_iff, isPrimitiveWord_mu_expand_iff,
    isPrimitiveWord_pi_expand_iff]

private lemma isPrimitiveWord_singleton {α : Type u} (a : α) : IsPrimitiveWord [a] := by
  rw [isPrimitiveWord_iff]; intro u p hup
  have hlen := congrArg List.length hup; rw [length_wordPow, List.length_singleton] at hlen
  rcases p with _ | _ | p <;> rcases u with _ | ⟨_, _ | _⟩ <;> simp at hlen
  rw [wordPow_one] at hup; exact ⟨hup, rfl⟩

private lemma isPrimitiveWord_mu_pow_expand_iff (k : ℕ) (w : List BinaryAlphabet) :
    IsPrimitiveWord ((muMorphism.pow k).expand w) ↔ IsPrimitiveWord w := by
  induction k with
  | zero => simp [WordMorphism.pow_zero]
  | succ k ih =>
    rw [WordMorphism.pow_succ, WordMorphism.expand_comp, isPrimitiveWord_mu_expand_iff, ih]

/-- For every `k ≥ 0`, `γ^k(ab)` is a primitive word (`article.tex:849-850`). -/
theorem isPrimitiveWord_gamma_pow_ab (k : ℕ) :
    IsPrimitiveWord ((gammaMorphism.pow k).expand [.a, .b]) := by
  have hab : ([.a, .b] : List TernaryAlphabet) = piMorphism.expand [.y] := by simp
  rw [hab, ← HeteroWordMorphism.expand_compLeft, gamma_pow_compLeft_pi_eq_pi_compRight_mu_pow,
    HeteroWordMorphism.expand_compRight, isPrimitiveWord_pi_expand_iff,
    isPrimitiveWord_mu_pow_expand_iff]
  exact isPrimitiveWord_singleton BinaryAlphabet.y

/-- For every `k ≥ 0`, `γ^k(ac)` is a primitive word (`article.tex:849-850`). -/
theorem isPrimitiveWord_gamma_pow_ac (k : ℕ) :
    IsPrimitiveWord ((gammaMorphism.pow k).expand [.a, .c]) := by
  have hac : ([.a, .c] : List TernaryAlphabet) = piMorphism.expand [.x] := by simp
  rw [hac, ← HeteroWordMorphism.expand_compLeft, gamma_pow_compLeft_pi_eq_pi_compRight_mu_pow,
    HeteroWordMorphism.expand_compRight, isPrimitiveWord_pi_expand_iff,
    isPrimitiveWord_mu_pow_expand_iff]
  exact isPrimitiveWord_singleton BinaryAlphabet.x

end Papers.arxiv_1307_1589
