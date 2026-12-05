module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Parinya Chalermsook,
   Kurt Mehlhorn, Adrian Neumann, "New Approximability Results for the Robust k-Median Problem",
   arXiv:1309.4602, https://arxiv.org/abs/1309.4602. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_4602.EquivalenceAndGap
public import Papers.arxiv_1309_4602.HardnessPrimitives
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable Padded Instance Builders and Polynomial-Time Objective Evaluators

This module defines the executable single-pass membership test `hcMem`, the padded instance
builders (`buildRawMCSPInst`, `buildValidMCSPInst`, `buildUniformMedianInst`,
`buildLineMedianInst`), certifies `ComputableInPolyTime` for all builders and for integer-metric
objective evaluation (`RobustKMedianInst.objNat`), and proves the single-pass fold invariant
`hcFold_spec`.

## Main definitions

* `Papers.arxiv_1309_4602.hcFold`, `Papers.arxiv_1309_4602.hcMem`: single-pass membership test
  `(h, z) ∈ X(v, ℓ)` for the mixed-radix encoding of `hypergraphLabelCoverOfCNF φ r`.
* `Papers.arxiv_1309_4602.buildRawMCSPInst`, `Papers.arxiv_1309_4602.buildValidMCSPInst`,
  `Papers.arxiv_1309_4602.buildUniformMedianInst`,
  `Papers.arxiv_1309_4602.buildLineMedianInst`: executable padded builders.
* `Papers.arxiv_1309_4602.RobustKMedianInst.objNat`: polynomial-time integer-metric objective
  evaluator matching `RobustKMedianInst.objRat`.

## Main results

* `Papers.arxiv_1309_4602.computableInPolyTime_buildUniformMedianInst`,
  `Papers.arxiv_1309_4602.computableInPolyTime_buildLineMedianInst`,
  `Papers.arxiv_1309_4602.computableInPolyTime_buildValidMCSPInst`: polynomial-time certificates.
* `Papers.arxiv_1309_4602.RobustKMedianInst.computableInPolyTime_objNat`,
  `Papers.arxiv_1309_4602.RobustKMedianInst.objNat_cast_eq_objRat`: objective evaluation.
* `Papers.arxiv_1309_4602.hcFold_spec`: exact loop invariant of `hcFold`.
-/

public section

namespace Papers.arxiv_1309_4602

open Finset Cslib Cslib.Logic.PL Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 3: Executable Single-Pass Membership `hcMem` & Padded Instance Builders -/

/-- Prime modulus `p = findPrimeGe (max r (7 * L * r^2 + 1))` for the polynomial partition system
of `hypergraphLabelCoverOfCNF φ r`. -/
@[expose] def hcPrime (r : ℕ) : ℕ :=
  let L := hadamardLen hadamardBlockMult r
  findPrimeGe (max r (7 * L * r ^ 2 + 1))

theorem hcPrime_spec (r : ℕ) :
    let L := hadamardLen hadamardBlockMult r
    Nat.Prime (hcPrime r) ∧ max r (7 * L * r ^ 2 + 1) ≤ hcPrime r ∧
      hcPrime r ≤ 2 * max (max r (7 * L * r ^ 2 + 1)) 2 := by
  dsimp only [hcPrime]
  have hs := findPrimeGe_spec (max r (7 * hadamardLen hadamardBlockMult r * r ^ 2 + 1))
  exact ⟨hs.1, (le_max_left _ _).trans hs.2.1, hs.2.2⟩

/-- Number of hyperedges `|E| = m₀ ^ L`. -/
@[expose] def hcNumE (G : BaseGameData) (r : ℕ) : ℕ :=
  G.edges.length ^ hadamardLen hadamardBlockMult r

theorem hcNumE_eq (G : BaseGameData) (r : ℕ) :
    hcNumE G r = G.edges.length ^ hadamardLen hadamardBlockMult r := by rfl

/-- Size of the deterministic partition system `|Z| = p ^ (r + 1)`. -/
@[expose] def hcNumZ (r : ℕ) : ℕ :=
  (hcPrime r) ^ (r + 1)

theorem hcNumZ_eq (r : ℕ) : hcNumZ r = (hcPrime r) ^ (r + 1) := by rfl

/-- Universe size `|U| = |E| * |Z|`. -/
@[expose] def hcNumU (G : BaseGameData) (r : ℕ) : ℕ :=
  hcNumE G r * hcNumZ r

theorem hcNumU_eq (G : BaseGameData) (r : ℕ) : hcNumU G r = hcNumE G r * hcNumZ r := by rfl

/-- Per-part vertex count `|V_j| = nL ^ Lh * nR ^ Lh`. -/
@[expose] def hcNumVpart (G : BaseGameData) (r : ℕ) : ℕ :=
  let Lh := hadamardHalfLen hadamardBlockMult r
  G.nL ^ Lh * G.nR ^ Lh

theorem hcNumVpart_eq (G : BaseGameData) (r : ℕ) :
    hcNumVpart G r =
      G.nL ^ hadamardHalfLen hadamardBlockMult r *
        G.nR ^ hadamardHalfLen hadamardBlockMult r := by rfl

/-- Total vertex count `|V| = r * |V_j|`. -/
@[expose] def hcNumV (G : BaseGameData) (r : ℕ) : ℕ :=
  r * hcNumVpart G r

theorem hcNumV_eq (G : BaseGameData) (r : ℕ) : hcNumV G r = r * hcNumVpart G r := by rfl

/-- Per-part label count `|L_j| = 16384 ^ Lh * 128 ^ Lh`. -/
@[expose] def hcNumL (r : ℕ) : ℕ :=
  let Lh := hadamardHalfLen hadamardBlockMult r
  16384 ^ Lh * 128 ^ Lh

theorem hcNumL_eq (r : ℕ) :
    hcNumL r =
      16384 ^ hadamardHalfLen hadamardBlockMult r *
        128 ^ hadamardHalfLen hadamardBlockMult r := by rfl

/-- Total MCSP set / Robust `k`-Median location count `|X| = |V| * |L_j|`. -/
@[expose] def hcNumX (G : BaseGameData) (r : ℕ) : ℕ :=
  hcNumV G r * hcNumL r

theorem hcNumX_eq (G : BaseGameData) (r : ℕ) : hcNumX G r = hcNumV G r * hcNumL r := by rfl

/-- Fold state for the single-pass hyperedge membership test `hcFold`:
`(ok, hCur, vLCur, vRCur, ℓLCur, ℓRCur, cAcc, pow128)`. -/
private abbrev HCFoldState : Type :=
  Bool × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))

private def encHCFoldState : HCFoldState ↪ List Bool :=
  encPair encBool (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat (encPair encNat encNat))))))

/-- One coordinate step `t` of the single-pass membership fold. -/
private def hcFoldStep (G : BaseGameData) (kBits twoK j : ℕ) (st : HCFoldState) (t : ℕ) :
    HCFoldState :=
  let m₀ := G.edges.length
  let nL := G.nL
  let nR := G.nR
  let ok := st.1
  let hCur := st.2.1
  let vLCur := st.2.2.1
  let vRCur := st.2.2.2.1
  let ℓLCur := st.2.2.2.2.1
  let ℓRCur := st.2.2.2.2.2.1
  let cAcc := st.2.2.2.2.2.2.1
  let pow128 := st.2.2.2.2.2.2.2
  let eIdx := min m₀ (hCur % m₀)
  let ed := G.edges.getD eIdx (0, 0, fun _ => sym0)
  let bit := bitInnerProd kBits (j + 1) (t % twoK)
  if !bit then
    let ok' := ok && decide (ed.1 = vLCur % nL)
    let col := encodeSym (ed.2.2 (decodePairSym (ℓLCur % 16384)))
    (ok', hCur / m₀, vLCur / nL, vRCur, ℓLCur / 16384, ℓRCur, cAcc + col * pow128, pow128 * 128)
  else
    let ok' := ok && decide (ed.2.1 = vRCur % nR)
    let col := ℓRCur % 128
    (ok', hCur / m₀, vLCur, vRCur / nR, ℓLCur, ℓRCur / 128, cAcc + col * pow128, pow128 * 128)

/-- Single-pass fold computing `(edgeVertex_matches, colorCode)` over all `t < L`. -/
def hcFold (G : BaseGameData) (r j hCode vL vR ℓL ℓR : ℕ) : Bool × ℕ :=
  let L := hadamardLen hadamardBlockMult r
  let kBits := hadamardBits r
  let twoK := 2 ^ kBits
  let st := (List.range L).foldl (hcFoldStep G kBits twoK j)
    (true, hCode, vL, vR, ℓL, ℓR, 0, 1)
  (st.1, st.2.2.2.2.2.2.1)

/-- Executable membership predicate `hcMem G r i e`: true iff universe element `e` belongs to
candidate set `X_i` in the mixed-radix encoding of `mcspOfLabelCover H P`. -/
@[expose] def hcMem (G : BaseGameData) (r i e : ℕ) : Bool :=
  let L := hadamardLen hadamardBlockMult r
  let Lh := hadamardHalfLen hadamardBlockMult r
  let p := hcPrime r
  let numZ := p ^ (r + 1)
  let numVL := G.nL ^ Lh
  let numVR := G.nR ^ Lh
  let numVpart := numVL * numVR
  let numLL := 16384 ^ Lh
  let numLR := 128 ^ Lh
  let numL := numLL * numLR
  let hCode := e / numZ
  let z := e % numZ
  let vGlob := i / numL
  let ℓIdx := i % numL
  let j := vGlob / numVpart
  let vIdx := vGlob % numVpart
  let vL := vIdx % numVL
  let vR := vIdx / numVL
  let ℓL := ℓIdx % numLL
  let ℓR := ℓIdx / numLL
  let res := hcFold G r j hCode vL vR ℓL ℓR
  res.1 && decide (polyPartNat r (7 * L) p z res.2 = j)

/-- Formula expanding `hcMem G r i e` in terms of `hcFold` and `polyPartNat`. -/
theorem hcMem_eq (G : BaseGameData) (r i e : ℕ) :
    let L := hadamardLen hadamardBlockMult r
    let Lh := hadamardHalfLen hadamardBlockMult r
    let p := hcPrime r
    let numZ := p ^ (r + 1)
    let numVL := G.nL ^ Lh
    let numVpart := numVL * G.nR ^ Lh
    let numLL := 16384 ^ Lh
    let numL := numLL * 128 ^ Lh
    let res := hcFold G r ((i / numL) / numVpart) (e / numZ)
      (((i / numL) % numVpart) % numVL) (((i / numL) % numVpart) / numVL)
      ((i % numL) % numLL) ((i % numL) / numLL)
    hcMem G r i e =
      (res.1 && decide (polyPartNat r (7 * L) p (e % numZ) res.2 = (i / numL) / numVpart)) := by
  rfl

/-- Integer line coordinate `lineCoordNat numL i = (i / numL) * (numL + 1) + (i % numL)` for
Section 4: consecutive labels of the same vertex have distance `1`, distinct vertices have
distance at least `2`. -/
@[expose] def lineCoordNat (numL i : ℕ) : ℕ :=
  (i / numL) * (numL + 1) + (i % numL)

/-- Formula for `lineCoordNat`. -/
theorem lineCoordNat_eq (numL i : ℕ) :
    lineCoordNat numL i = (i / numL) * (numL + 1) + (i % numL) := by rfl

/-- Executable padded raw MCSP builder from `((φ, r), B)`. -/
@[expose] def buildRawMCSPInst (input : (CNF ℕ × ℕ) × ℕ) : MCSPInst :=
  let φ := input.1.1
  let r := input.1.2
  let B := input.2
  let G := baseGameDataOfCNF φ
  let capU := min B (hcNumU G r)
  let capX := min B (hcNumX G r)
  { univSize := capU
    sets := (List.range capX).map fun i => (List.range capU).filter fun e => hcMem G r i e
    t := min capX (hcNumV G r) }

theorem buildRawMCSPInst_univSize (φ : CNF ℕ) (r B : ℕ) :
    (buildRawMCSPInst ((φ, r), B)).univSize = min B (hcNumU (baseGameDataOfCNF φ) r) := by rfl

theorem buildRawMCSPInst_sets (φ : CNF ℕ) (r B : ℕ) :
    (buildRawMCSPInst ((φ, r), B)).sets =
      (List.range (min B (hcNumX (baseGameDataOfCNF φ) r))).map fun i =>
        (List.range (min B (hcNumU (baseGameDataOfCNF φ) r))).filter fun e =>
          hcMem (baseGameDataOfCNF φ) r i e := by rfl

theorem buildRawMCSPInst_t (φ : CNF ℕ) (r B : ℕ) :
    (buildRawMCSPInst ((φ, r), B)).t =
      min (min B (hcNumX (baseGameDataOfCNF φ) r)) (hcNumV (baseGameDataOfCNF φ) r) := by rfl

/-- Executable padded valid (covering) MCSP builder from `((φ, r), B)`: keeps only covered
elements of `List.range capU` so `M.IsValid` holds unconditionally. -/
@[expose] def buildValidMCSPInst (input : (CNF ℕ × ℕ) × ℕ) : MCSPInst :=
  let φ := input.1.1
  let r := input.1.2
  let B := input.2
  let G := baseGameDataOfCNF φ
  let capU := min B (hcNumU G r)
  let capX := min B (hcNumX G r)
  let cov := (List.range capU).filter fun e => (List.range capX).any fun i => hcMem G r i e
  { univSize := cov.length
    sets := (List.range capX).map fun i =>
      (List.range cov.length).filter fun idx => hcMem G r i (cov.getD idx 0)
    t := min capX (hcNumV G r) }

theorem buildValidMCSPInst_univSize (φ : CNF ℕ) (r B : ℕ) :
    let G := baseGameDataOfCNF φ
    let cov := (List.range (min B (hcNumU G r))).filter fun e =>
      (List.range (min B (hcNumX G r))).any fun i => hcMem G r i e
    (buildValidMCSPInst ((φ, r), B)).univSize = cov.length := by rfl

theorem buildValidMCSPInst_sets (φ : CNF ℕ) (r B : ℕ) :
    let G := baseGameDataOfCNF φ
    let cov := (List.range (min B (hcNumU G r))).filter fun e =>
      (List.range (min B (hcNumX G r))).any fun i => hcMem G r i e
    (buildValidMCSPInst ((φ, r), B)).sets =
      (List.range (min B (hcNumX G r))).map fun i =>
        (List.range cov.length).filter fun idx => hcMem G r i (cov.getD idx 0) := by rfl

theorem buildValidMCSPInst_t (φ : CNF ℕ) (r B : ℕ) :
    (buildValidMCSPInst ((φ, r), B)).t =
      min (min B (hcNumX (baseGameDataOfCNF φ) r)) (hcNumV (baseGameDataOfCNF φ) r) := by rfl

/-- Executable padded uniform-metric Robust `k`-Median builder from `((φ, r), B)`. -/
@[expose] def buildUniformMedianInst (input : (CNF ℕ × ℕ) × ℕ) : RobustKMedianInst :=
  let φ := input.1.1
  let r := input.1.2
  let B := input.2
  let G := baseGameDataOfCNF φ
  let capU := min B (hcNumU G r)
  let capX := min B (hcNumX G r)
  { numLocs := capX
    clientSets := (List.range capU).map fun e => (List.range capX).filter fun i => hcMem G r i e
    dist := (List.range capX).map fun u =>
      (List.range capX).map fun v => if u = v then (0 : ℚ) else 1
    k := capX - min capX (hcNumV G r) }

theorem buildUniformMedianInst_numLocs (φ : CNF ℕ) (r B : ℕ) :
    (buildUniformMedianInst ((φ, r), B)).numLocs = min B (hcNumX (baseGameDataOfCNF φ) r) := by rfl

theorem buildUniformMedianInst_clientSets (φ : CNF ℕ) (r B : ℕ) :
    (buildUniformMedianInst ((φ, r), B)).clientSets =
      (List.range (min B (hcNumU (baseGameDataOfCNF φ) r))).map fun e =>
        (List.range (min B (hcNumX (baseGameDataOfCNF φ) r))).filter fun i =>
          hcMem (baseGameDataOfCNF φ) r i e := by rfl

theorem buildUniformMedianInst_dist (φ : CNF ℕ) (r B : ℕ) :
    (buildUniformMedianInst ((φ, r), B)).dist =
      (List.range (min B (hcNumX (baseGameDataOfCNF φ) r))).map fun u =>
        (List.range (min B (hcNumX (baseGameDataOfCNF φ) r))).map fun v =>
          if u = v then (0 : ℚ) else 1 := by rfl

theorem buildUniformMedianInst_k (φ : CNF ℕ) (r B : ℕ) :
    (buildUniformMedianInst ((φ, r), B)).k =
      min B (hcNumX (baseGameDataOfCNF φ) r) -
        min (min B (hcNumX (baseGameDataOfCNF φ) r)) (hcNumV (baseGameDataOfCNF φ) r) := by rfl

/-- Executable padded line-metric Robust `k`-Median builder from `((φ, r), B)`. -/
@[expose] def buildLineMedianInst (input : (CNF ℕ × ℕ) × ℕ) : RobustKMedianInst :=
  let φ := input.1.1
  let r := input.1.2
  let B := input.2
  let G := baseGameDataOfCNF φ
  let capU := min B (hcNumU G r)
  let capX := min B (hcNumX G r)
  let numL := hcNumL r
  { numLocs := capX
    clientSets := (List.range capU).map fun e => (List.range capX).filter fun i => hcMem G r i e
    dist := (List.range capX).map fun u =>
      (List.range capX).map fun v =>
        let cu := lineCoordNat numL u
        let cv := lineCoordNat numL v
        ((if cu ≤ cv then cv - cu else cu - cv : ℕ) : ℚ)
    k := capX - min capX (hcNumV G r) }

theorem buildLineMedianInst_numLocs (φ : CNF ℕ) (r B : ℕ) :
    (buildLineMedianInst ((φ, r), B)).numLocs = min B (hcNumX (baseGameDataOfCNF φ) r) := by rfl

theorem buildLineMedianInst_clientSets (φ : CNF ℕ) (r B : ℕ) :
    (buildLineMedianInst ((φ, r), B)).clientSets =
      (List.range (min B (hcNumU (baseGameDataOfCNF φ) r))).map fun e =>
        (List.range (min B (hcNumX (baseGameDataOfCNF φ) r))).filter fun i =>
          hcMem (baseGameDataOfCNF φ) r i e := by rfl

theorem buildLineMedianInst_dist (φ : CNF ℕ) (r B : ℕ) :
    (buildLineMedianInst ((φ, r), B)).dist =
      (List.range (min B (hcNumX (baseGameDataOfCNF φ) r))).map fun u =>
        (List.range (min B (hcNumX (baseGameDataOfCNF φ) r))).map fun v =>
          let cu := lineCoordNat (hcNumL r) u
          let cv := lineCoordNat (hcNumL r) v
          ((if cu ≤ cv then cv - cu else cu - cv : ℕ) : ℚ) := by rfl

theorem buildLineMedianInst_k (φ : CNF ℕ) (r B : ℕ) :
    (buildLineMedianInst ((φ, r), B)).k =
      min B (hcNumX (baseGameDataOfCNF φ) r) -
        min (min B (hcNumX (baseGameDataOfCNF φ) r)) (hcNumV (baseGameDataOfCNF φ) r) := by rfl

/-! ### Section 4: Polynomial-Time Certificates for `hcMem` and All Four Padded Builders -/

private theorem computableInPolyTime_baseGameFields :
    ComputableInPolyTime (fun G : BaseGameData => (G.nL, G.nR, G.edges))
      encBaseGameData
      (encPair encUnary (encPair encUnary
        (encList (encPair encUnary (encPair encUnary encBaseProj))))) :=
  ComputableInPolyTime.of_eq fun G => (encBaseGameData_apply G).symm

/-- Helper: binary size bound `n.size ≤ k` from `n < 2 ^ k`. -/
private theorem encNat_length_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encNat n).length ≤ k := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

/-- Polynomial-time certificate for `hcPrime` (unary → unary). -/
theorem computableInPolyTime_hcPrime :
    ComputableInPolyTime hcPrime encUnary encUnary := by
  unfold hcPrime
  have hL := computableInPolyTime_hadamardLen
  have hr2 := ComputableInPolyTime.unary_mul.comp
    (ComputableInPolyTime.id'.prod ComputableInPolyTime.id')
  have h7L := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 7).prod hL)
  have hterm := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (h7L.prod hr2)).prod (ComputableInPolyTime.const 1))
  have hmax := ComputableInPolyTime.unary_max' ComputableInPolyTime.id' hterm
  convert computableInPolyTime_findPrimeGe.comp hmax using 1
  funext r
  simp [sq]

/-- Polynomial-time certificate for `hcFold`. -/
theorem computableInPolyTime_hcFold :
    ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        hcFold q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2
          q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair (encPair
        (encPair encBaseGameData encUnary) encNat) encNat) encNat) encNat) encNat) encNat)
      (encPair encBool encNat) := by
  let encIn := encPair (encPair (encPair (encPair (encPair (encPair
    (encPair encBaseGameData encUnary) encNat) encNat) encNat) encNat) encNat) encNat
  let encPar := encPair (encPair (encPair encBaseGameData encUnary) encUnary) encNat
  have hG : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1.1.1)
      encIn encBaseGameData :=
    ((((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1.1.2)
      encIn encUnary :=
    ((((((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hj : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1.2)
      encIn encNat :=
    (((((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
  have hh : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.2)
      encIn encNat :=
    ((((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hvL : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
      encIn encNat :=
    (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)
  have hvR : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2)
      encIn encNat :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hℓL : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.2)
      encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hℓR : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.2)
      encIn encNat :=
    ComputableInPolyTime.snd _ _
  have hstep : ComputableInPolyTime
      (fun w : ((((BaseGameData × ℕ) × ℕ) × ℕ) × HCFoldState) × ℕ =>
        hcFoldStep w.1.1.1.1.1 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2)
      (encPair (encPair encPar encHCFoldState) encUnary) encHCFoldState := by
    let encW := encPair (encPair encPar encHCFoldState) encUnary
    have hpar : ComputableInPolyTime
        (fun w : ((((BaseGameData × ℕ) × ℕ) × ℕ) × HCFoldState) × ℕ => w.1.1) encW encPar :=
      (ComputableInPolyTime.fst encPar encHCFoldState).comp (ComputableInPolyTime.fst _ _)
    have hst : ComputableInPolyTime
        (fun w : ((((BaseGameData × ℕ) × ℕ) × ℕ) × HCFoldState) × ℕ => w.1.2)
        encW encHCFoldState :=
      (ComputableInPolyTime.snd encPar encHCFoldState).comp (ComputableInPolyTime.fst _ _)
    have ht : ComputableInPolyTime
        (fun w : ((((BaseGameData × ℕ) × ℕ) × ℕ) × HCFoldState) × ℕ => w.2) encW encUnary :=
      ComputableInPolyTime.snd _ _
    have hGw := ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
      ((ComputableInPolyTime.fst _ _).comp hpar)
    have hkw := ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      ((ComputableInPolyTime.fst _ _).comp hpar)
    have h2kw := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hpar)
    have hjw := (ComputableInPolyTime.snd _ _).comp hpar
    have hGf := computableInPolyTime_baseGameFields.comp hGw
    have hnLU := hGf.fst'
    have hnRU := hGf.snd'.fst'
    have hedges := hGf.snd'.snd'
    have hm0U := (ComputableInPolyTime.length_list _).comp hedges
    have hm0 := unary_to_binary.comp hm0U
    have hnL := unary_to_binary.comp hnLU
    have hnR := unary_to_binary.comp hnRU
    have hok := hst.fst'
    have hhC := hst.snd'.fst'
    have hvLC := hst.snd'.snd'.fst'
    have hvRC := hst.snd'.snd'.snd'.fst'
    have hℓLC := hst.snd'.snd'.snd'.snd'.fst'
    have hℓRC := hst.snd'.snd'.snd'.snd'.snd'.fst'
    have hcA := hst.snd'.snd'.snd'.snd'.snd'.snd'.fst'
    have hpow := hst.snd'.snd'.snd'.snd'.snd'.snd'.snd'
    have heIdx := ComputableInPolyTime.binary_min_unary' hm0U
      (ComputableInPolyTime.binary_mod' hhC hm0)
    have hed := ComputableInPolyTime.listGetDWithInput hedges heIdx (0, 0, fun _ => sym0)
    have hed1 := unary_to_binary.comp hed.fst'
    have hed21 := unary_to_binary.comp hed.snd'.fst'
    have hed22 := hed.snd'.snd'
    have hbit := computableInPolyTime_bitInnerProd.comp
      ((hkw.prod (ComputableInPolyTime.binary_add' hjw (ComputableInPolyTime.const 1))).prod
        (unary_to_binary.comp (ComputableInPolyTime.unary_mod' ht h2kw)))
    have hnbit : ComputableInPolyTime
        (fun w : ((((BaseGameData × ℕ) × ℕ) × ℕ) × HCFoldState) × ℕ =>
          !(bitInnerProd w.1.1.1.1.2 (w.1.1.2 + 1) (w.2 % w.1.1.1.2))) encW encBool :=
      (ComputableInPolyTime.of_finite (fun b : Bool => !b)).comp hbit
    have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
        (encPair encBool encBool) encBool := .of_finite _
    have hokL := hand.comp (hok.prod (ComputableInPolyTime.decide_eq' hed1
      (ComputableInPolyTime.binary_mod' hvLC hnL)))
    have hokR := hand.comp (hok.prod (ComputableInPolyTime.decide_eq' hed21
      (ComputableInPolyTime.binary_mod' hvRC hnR)))
    have hcolL := computableInPolyTime_evalBaseProj.comp
      (hed22.prod (ComputableInPolyTime.binary_mod' hℓLC (ComputableInPolyTime.const 16384)))
    have hcolR := ComputableInPolyTime.binary_mod' hℓRC (ComputableInPolyTime.const 128)
    have hhNext := ComputableInPolyTime.binary_div' hhC hm0
    have hpowNext := ComputableInPolyTime.binary_mul' hpow (ComputableInPolyTime.const 128)
    have hbrL : ComputableInPolyTime
        (fun w : ((((BaseGameData × ℕ) × ℕ) × ℕ) × HCFoldState) × ℕ =>
          let m₀ := w.1.1.1.1.1.edges.length
          let nL := w.1.1.1.1.1.nL
          let ed := w.1.1.1.1.1.edges.getD (min m₀ (w.1.2.2.1 % m₀)) (0, 0, fun _ => sym0)
          (w.1.2.1 && decide (ed.1 = w.1.2.2.2.1 % nL), w.1.2.2.1 / m₀, w.1.2.2.2.1 / nL,
            w.1.2.2.2.2.1, w.1.2.2.2.2.2.1 / 16384, w.1.2.2.2.2.2.2.1,
            w.1.2.2.2.2.2.2.2.1 + encodeSym (ed.2.2 (decodePairSym (w.1.2.2.2.2.2.1 % 16384))) *
              w.1.2.2.2.2.2.2.2.2,
            w.1.2.2.2.2.2.2.2.2 * 128)) encW encHCFoldState :=
      hokL.prod (hhNext.prod ((ComputableInPolyTime.binary_div' hvLC hnL).prod
        (hvRC.prod ((ComputableInPolyTime.binary_div' hℓLC (ComputableInPolyTime.const 16384)).prod
          (hℓRC.prod ((ComputableInPolyTime.binary_add' hcA
            (ComputableInPolyTime.binary_mul' hcolL hpow)).prod hpowNext))))))
    have hbrR : ComputableInPolyTime
        (fun w : ((((BaseGameData × ℕ) × ℕ) × ℕ) × HCFoldState) × ℕ =>
          let m₀ := w.1.1.1.1.1.edges.length
          let nR := w.1.1.1.1.1.nR
          let ed := w.1.1.1.1.1.edges.getD (min m₀ (w.1.2.2.1 % m₀)) (0, 0, fun _ => sym0)
          (w.1.2.1 && decide (ed.2.1 = w.1.2.2.2.2.1 % nR), w.1.2.2.1 / m₀, w.1.2.2.2.1,
            w.1.2.2.2.2.1 / nR, w.1.2.2.2.2.2.1, w.1.2.2.2.2.2.2.1 / 128,
            w.1.2.2.2.2.2.2.2.1 + (w.1.2.2.2.2.2.2.1 % 128) * w.1.2.2.2.2.2.2.2.2,
            w.1.2.2.2.2.2.2.2.2 * 128)) encW encHCFoldState :=
      hokR.prod (hhNext.prod (hvLC.prod ((ComputableInPolyTime.binary_div' hvRC hnR).prod
        (hℓLC.prod ((ComputableInPolyTime.binary_div' hℓRC (ComputableInPolyTime.const 128)).prod
          ((ComputableInPolyTime.binary_add' hcA
            (ComputableInPolyTime.binary_mul' hcolR hpow)).prod hpowNext))))))
    have hite := hnbit.ite hbrL hbrR
    convert hite using 1
    funext w
    unfold hcFoldStep
    rfl
  -- Reachable prefix bound: all cursors decrease, `cAcc < pow128 = 128 ^ i`.
  have hinv : ∀ (q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) (i : ℕ),
      let G := q.1.1.1.1.1.1.1
      let r := q.1.1.1.1.1.1.2
      let L := hadamardLen hadamardBlockMult r
      let st := ((List.range L).take i).foldl
        (hcFoldStep G (hadamardBits r) (2 ^ hadamardBits r) q.1.1.1.1.1.2)
        (true, q.1.1.1.1.2, q.1.1.1.2, q.1.1.2, q.1.2, q.2, 0, 1)
      st.2.1 ≤ q.1.1.1.1.2 ∧ st.2.2.1 ≤ q.1.1.1.2 ∧ st.2.2.2.1 ≤ q.1.1.2 ∧
      st.2.2.2.2.1 ≤ q.1.2 ∧ st.2.2.2.2.2.1 ≤ q.2 ∧
      st.2.2.2.2.2.2.1 < st.2.2.2.2.2.2.2 ∧ st.2.2.2.2.2.2.2 ≤ 128 ^ i := by
    intro q i
    induction i with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, pow_zero]
      exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by norm_num, le_rfl⟩
    | succ i ih =>
      dsimp only at ih ⊢
      by_cases hi : i < hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2
      · have htake : (List.range (hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2)).take (i + 1) =
            (List.range (hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2)).take i ++ [i] := by
          rw [List.take_succ_eq_append_getElem (by simpa using hi)]
          simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st0 := ((List.range (hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2)).take i).foldl
          (hcFoldStep q.1.1.1.1.1.1.1 (hadamardBits q.1.1.1.1.1.1.2)
            (2 ^ hadamardBits q.1.1.1.1.1.1.2) q.1.1.1.1.1.2)
          (true, q.1.1.1.1.2, q.1.1.1.2, q.1.1.2, q.1.2, q.2, 0, 1)
        dsimp only [hcFoldStep]
        split_ifs
        · refine ⟨(Nat.div_le_self _ _).trans ih.1, (Nat.div_le_self _ _).trans ih.2.1,
            ih.2.2.1, (Nat.div_le_self _ _).trans ih.2.2.2.1, ih.2.2.2.2.1, ?_, ?_⟩
          · set eIdx := min q.1.1.1.1.1.1.1.edges.length (st0.2.1 % q.1.1.1.1.1.1.1.edges.length)
            have hcol := encodeSym_lt
              ((q.1.1.1.1.1.1.1.edges.getD eIdx (0, 0, fun _ => sym0)).2.2
                (decodePairSym (st0.2.2.2.2.1 % 16384)))
            nlinarith [ih.2.2.2.2.2.1]
          · calc _ ≤ 128 ^ i * 128 := Nat.mul_le_mul_right 128 ih.2.2.2.2.2.2
              _ = 128 ^ (i + 1) := (pow_succ _ _).symm
        · refine ⟨(Nat.div_le_self _ _).trans ih.1, ih.2.1,
            (Nat.div_le_self _ _).trans ih.2.2.1, ih.2.2.2.1,
            (Nat.div_le_self _ _).trans ih.2.2.2.2.1, ?_, ?_⟩
          · have hcol : st0.2.2.2.2.2.1 % 128 < 128 := Nat.mod_lt _ (by norm_num)
            nlinarith [ih.2.2.2.2.2.1]
          · calc _ ≤ 128 ^ i * 128 := Nat.mul_le_mul_right 128 ih.2.2.2.2.2.2
              _ = 128 ^ (i + 1) := (pow_succ _ _).symm
      · have htake : (List.range (hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2)).take (i + 1) =
            (List.range (hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2)).take i := by
          rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
        rw [htake]
        exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1,
          ih.2.2.2.2.2.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))⟩
  have hB : PolyBounded
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => (encIn q).length)
      (fun q => 64 * ((encNat q.1.1.1.1.2).length + (encNat q.1.1.1.2).length +
        (encNat q.1.1.2).length + (encNat q.1.2).length + (encNat q.2).length +
        hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2 + 1)) := by
    have hL := (computableInPolyTime_hadamardLen.comp hr).polyBounded
    exact (PolyBounded.const 64).mul
      ((((((hh.polyBounded_length.add hvL.polyBounded_length).add hvR.polyBounded_length).add
        hℓL.polyBounded_length).add hℓR.polyBounded_length).add hL).add (.const 1))
  have hpar_in : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        (((q.1.1.1.1.1.1.1, hadamardBits q.1.1.1.1.1.1.2),
          2 ^ hadamardBits q.1.1.1.1.1.1.2), q.1.1.1.1.1.2))
      encIn encPar :=
    (((hG.prod (computableInPolyTime_hadamardBits.comp hr)).prod
      (computableInPolyTime_two_pow_hadamardBits.comp hr)).prod hj)
  have hinit : ComputableInPolyTime
      (fun q : ((((((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        (true, q.1.1.1.1.2, q.1.1.1.2, q.1.1.2, q.1.2, q.2, 0, 1))
      encIn encHCFoldState :=
    (ComputableInPolyTime.const true).prod
      (hh.prod (hvL.prod (hvR.prod (hℓL.prod (hℓR.prod
        ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 1)))))))
  have hfold := ComputableInPolyTime.foldlWith (encIn := encIn) (encA := encUnary)
    (encB := encHCFoldState) (encL := encList encUnary) (encP := encPar)
    (par := fun q => (((q.1.1.1.1.1.1.1, hadamardBits q.1.1.1.1.1.1.2),
      2 ^ hadamardBits q.1.1.1.1.1.1.2), q.1.1.1.1.1.2))
    (list := fun q => List.range (hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2))
    (init := fun q => (true, q.1.1.1.1.2, q.1.1.1.2, q.1.1.2, q.1.2, q.2, 0, 1))
    (step := fun p st t => hcFoldStep p.1.1.1 p.1.1.2 p.1.2 p.2 st t)
    hpar_in (ComputableInPolyTime.range.comp (computableInPolyTime_hadamardLen.comp hr))
    hinit hstep hB
    (fun q i hi => by
      simp only [List.length_range] at hi
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hinv q i
      have hsz : ∀ a b : ℕ, a ≤ b → (encNat a).length ≤ (encNat b).length := fun a b hab => by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hab
      have hl1 := hsz _ _ h1
      have hl2 := hsz _ _ h2
      have hl3 := hsz _ _ h3
      have hl4 := hsz _ _ h4
      have hl5 := hsz _ _ h5
      have hpow_lt : ((((List.range (hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2)).take i).foldl
          (hcFoldStep q.1.1.1.1.1.1.1 (hadamardBits q.1.1.1.1.1.1.2)
            (2 ^ hadamardBits q.1.1.1.1.1.1.2) q.1.1.1.1.1.2)
          (true, q.1.1.1.1.2, q.1.1.1.2, q.1.1.2, q.1.2, q.2, 0, 1)).2.2.2.2.2.2.2) <
          2 ^ (7 * i + 1) := by
        have h128 : 128 ^ i = 2 ^ (7 * i) := by
          rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul]
        have hle := h7.trans_eq h128
        have hpos : 0 < 2 ^ (7 * i) := by positivity
        rw [pow_succ]; omega
      have hl7 := encNat_length_le_of_lt_pow hpow_lt
      have hl6 := (hsz _ _ h6.le).trans hl7
      change (encHCFoldState
        (((List.range (hadamardLen hadamardBlockMult q.1.1.1.1.1.1.2)).take i).foldl
          (hcFoldStep q.1.1.1.1.1.1.1 (hadamardBits q.1.1.1.1.1.1.2)
            (2 ^ hadamardBits q.1.1.1.1.1.1.2) q.1.1.1.1.1.2)
          (true, q.1.1.1.1.2, q.1.1.1.2, q.1.1.2, q.1.2, q.2, 0, 1))).length ≤ _
      simp only [encHCFoldState, length_encPair, encBool_apply, List.length_singleton]
      omega)
  exact hfold.fst'.prod hfold.snd'.snd'.snd'.snd'.snd'.snd'.fst'

/-- Polynomial-time certificate for `hcMem`. -/
theorem computableInPolyTime_hcMem :
    ComputableInPolyTime (fun q : ((BaseGameData × ℕ) × ℕ) × ℕ => hcMem q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encBaseGameData encUnary) encNat) encNat) encBool := by
  let encIn := encPair (encPair (encPair encBaseGameData encUnary) encNat) encNat
  have hG : ComputableInPolyTime (fun q : ((BaseGameData × ℕ) × ℕ) × ℕ => q.1.1.1)
      encIn encBaseGameData :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime (fun q : ((BaseGameData × ℕ) × ℕ) × ℕ => q.1.1.2)
      encIn encUnary :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
      (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun q : ((BaseGameData × ℕ) × ℕ) × ℕ => q.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have he : ComputableInPolyTime (fun q : ((BaseGameData × ℕ) × ℕ) × ℕ => q.2) encIn encNat :=
    ComputableInPolyTime.snd _ _
  have hL := computableInPolyTime_hadamardLen.comp hr
  have hLh := computableInPolyTime_hadamardHalfLen.comp hr
  have hpU := computableInPolyTime_hcPrime.comp hr
  have hp := unary_to_binary.comp hpU
  have hr1 := ComputableInPolyTime.unary_add.comp (hr.prod (ComputableInPolyTime.const 1))
  have hnumZ := ComputableInPolyTime.binary_pow' hp hr1
  have hGf := computableInPolyTime_baseGameFields.comp hG
  have hnL := unary_to_binary.comp hGf.fst'
  have hnR := unary_to_binary.comp hGf.snd'.fst'
  have hnumVL := ComputableInPolyTime.binary_pow' hnL hLh
  have hnumVR := ComputableInPolyTime.binary_pow' hnR hLh
  have hnumVpart := ComputableInPolyTime.binary_mul' hnumVL hnumVR
  have hnumLL := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 16384) hLh
  have hnumLR := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 128) hLh
  have hnumL := ComputableInPolyTime.binary_mul' hnumLL hnumLR
  have hhCode := ComputableInPolyTime.binary_div' he hnumZ
  have hz := ComputableInPolyTime.binary_mod' he hnumZ
  have hvGlob := ComputableInPolyTime.binary_div' hi hnumL
  have hℓIdx := ComputableInPolyTime.binary_mod' hi hnumL
  have hj := ComputableInPolyTime.binary_div' hvGlob hnumVpart
  have hvIdx := ComputableInPolyTime.binary_mod' hvGlob hnumVpart
  have hvL := ComputableInPolyTime.binary_mod' hvIdx hnumVL
  have hvR := ComputableInPolyTime.binary_div' hvIdx hnumVL
  have hℓL := ComputableInPolyTime.binary_mod' hℓIdx hnumLL
  have hℓR := ComputableInPolyTime.binary_div' hℓIdx hnumLL
  have hres := computableInPolyTime_hcFold.comp
    (((((((hG.prod hr).prod hj).prod hhCode).prod hvL).prod hvR).prod hℓL).prod hℓR)
  have h7L := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 7).prod hL)
  have hpart := computableInPolyTime_polyPartNat.comp
    ((((hr.prod h7L).prod hp).prod hz).prod hres.snd')
  have heq := ComputableInPolyTime.decide_eq' hpart hj
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := .of_finite _
  exact hand.comp (hres.fst'.prod heq)

/-- Helper: `hcNumU`, `hcNumV`, `hcNumL`, `hcNumX` are polynomial-time in `(G, r)` (`encNat`). -/
private theorem computableInPolyTime_hcSizes :
    let encGR := encPair encBaseGameData encUnary
    ComputableInPolyTime (fun p : BaseGameData × ℕ => hcNumU p.1 p.2) encGR encNat ∧
    ComputableInPolyTime (fun p : BaseGameData × ℕ => hcNumV p.1 p.2) encGR encNat ∧
    ComputableInPolyTime (fun p : BaseGameData × ℕ => hcNumL p.2) encGR encNat ∧
    ComputableInPolyTime (fun p : BaseGameData × ℕ => hcNumX p.1 p.2) encGR encNat := by
  let encGR := encPair encBaseGameData encUnary
  have hG := ComputableInPolyTime.fst encBaseGameData encUnary
  have hr := ComputableInPolyTime.snd encBaseGameData encUnary
  have hGf := computableInPolyTime_baseGameFields.comp hG
  have hnL := unary_to_binary.comp hGf.fst'
  have hnR := unary_to_binary.comp hGf.snd'.fst'
  have hm0 := unary_to_binary.comp ((ComputableInPolyTime.length_list _).comp hGf.snd'.snd')
  have hL := computableInPolyTime_hadamardLen.comp hr
  have hLh := computableInPolyTime_hadamardHalfLen.comp hr
  have hp := unary_to_binary.comp (computableInPolyTime_hcPrime.comp hr)
  have hr1 := ComputableInPolyTime.unary_add.comp (hr.prod (ComputableInPolyTime.const 1))
  have hnumE := ComputableInPolyTime.binary_pow' hm0 hL
  have hnumZ := ComputableInPolyTime.binary_pow' hp hr1
  have hnumU := ComputableInPolyTime.binary_mul' hnumE hnumZ
  have hnumVpart := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_pow' hnL hLh) (ComputableInPolyTime.binary_pow' hnR hLh)
  have hnumV := ComputableInPolyTime.binary_mul' (unary_to_binary.comp hr) hnumVpart
  have hnumL := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 16384) hLh)
    (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 128) hLh)
  have hnumX := ComputableInPolyTime.binary_mul' hnumV hnumL
  exact ⟨hnumU, hnumV, hnumL, hnumX⟩

/-- Helper: polynomial-time certificate for filtering `List.range capX` by `hcMem G r i e`. -/
private theorem computableInPolyTime_hcMemRow :
    ComputableInPolyTime
      (fun p : ((BaseGameData × ℕ) × ℕ) × ℕ =>
        (List.range p.1.2).filter fun i => hcMem p.1.1.1 p.1.1.2 i p.2)
      (encPair (encPair (encPair encBaseGameData encUnary) encUnary) encNat) (encList encNat) := by
  let encP := encPair (encPair (encPair encBaseGameData encUnary) encUnary) encNat
  have hlist : ComputableInPolyTime
      (fun p : ((BaseGameData × ℕ) × ℕ) × ℕ => List.range p.1.2) encP (encList encNat) :=
    computableInPolyTime_range_encNat.comp
      ((ComputableInPolyTime.snd (encPair encBaseGameData encUnary) encUnary).comp
        (ComputableInPolyTime.fst _ _))
  have htest : ComputableInPolyTime
      (fun q : (((BaseGameData × ℕ) × ℕ) × ℕ) × ℕ => hcMem q.1.1.1.1 q.1.1.1.2 q.2 q.1.2)
      (encPair encP encNat) encBool := by
    have hGr := ((ComputableInPolyTime.fst (encPair encBaseGameData encUnary) encUnary).comp
      (ComputableInPolyTime.fst (encPair (encPair encBaseGameData encUnary) encUnary) encNat)).comp
      (ComputableInPolyTime.fst encP encNat)
    have hi := ComputableInPolyTime.snd encP encNat
    have he := (ComputableInPolyTime.snd (encPair (encPair encBaseGameData encUnary) encUnary)
      encNat).comp (ComputableInPolyTime.fst encP encNat)
    convert computableInPolyTime_hcMem.comp ((hGr.prod hi).prod he) using 1
    funext q; rfl
  exact ComputableInPolyTime.filterWithInput hlist htest

/-- Shared polynomial-time projections and capped dimension bounds for `((φ, r), B)` builders. -/
private theorem computableInPolyTime_instPrefix :
    let encIn := encPair (encPair encCNF encUnary) encUnary
    ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => baseGameDataOfCNF x.1.1) encIn
      encBaseGameData ∧
    ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => x.1.2) encIn encUnary ∧
    ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => min x.2 (hcNumU (baseGameDataOfCNF x.1.1)
      x.1.2)) encIn encUnary ∧
    ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => min x.2 (hcNumX (baseGameDataOfCNF x.1.1)
      x.1.2)) encIn encUnary ∧
    ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => min (min x.2 (hcNumX (baseGameDataOfCNF x.1.1)
      x.1.2)) (hcNumV (baseGameDataOfCNF x.1.1) x.1.2)) encIn encUnary ∧
    ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => hcNumL x.1.2) encIn encNat := by
  let encIn := encPair (encPair encCNF encUnary) encUnary
  have hφ : ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => x.1.1) encIn encCNF :=
    (ComputableInPolyTime.fst encCNF encUnary).comp (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => x.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encCNF encUnary).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => x.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hG : ComputableInPolyTime (fun x : (CNF ℕ × ℕ) × ℕ => baseGameDataOfCNF x.1.1)
      encIn encBaseGameData :=
    computableInPolyTime_baseGameDataOfCNF.comp hφ
  obtain ⟨hU_sz, hV_sz, hL_sz, hX_sz⟩ := computableInPolyTime_hcSizes
  have hcapU := ComputableInPolyTime.binary_min_unary' hB (hU_sz.comp (hG.prod hr))
  have hcapX := ComputableInPolyTime.binary_min_unary' hB (hX_sz.comp (hG.prod hr))
  have hcapV := ComputableInPolyTime.binary_min_unary' hcapX (hV_sz.comp (hG.prod hr))
  refine ⟨hG, hr, ?_, ?_, ?_, ?_⟩
  · convert hcapU using 1
    funext x; rfl
  · convert hcapX using 1
    funext x; rfl
  · convert hcapV using 1
    funext x; rfl
  · convert hL_sz.comp (hG.prod hr) using 1
    funext x; rfl

/-- Polynomial-time certificate for `buildUniformMedianInst`. -/
theorem computableInPolyTime_buildUniformMedianInst :
    ComputableInPolyTime buildUniformMedianInst
      (encPair (encPair encCNF encUnary) encUnary) encRobustKMedianInst := by
  obtain ⟨hG, hr, hcapU, hcapX, hcapV, -⟩ := computableInPolyTime_instPrefix
  have hrangeU := computableInPolyTime_range_encNat.comp hcapU
  have hrangeX := computableInPolyTime_range_encNat.comp hcapX
  have hS := ComputableInPolyTime.mapWith computableInPolyTime_hcMemRow
    ((hG.prod hr).prod hcapX) hrangeU
  have hd_entry : ComputableInPolyTime (fun p : ℕ × ℕ => if p.1 = p.2 then (0 : ℚ) else 1)
      (encPair encNat encNat) encRat := by
    have heq : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
        (encPair encNat encNat) encBool := by fun_prop
    convert heq.ite (ComputableInPolyTime.const (0 : ℚ)) (ComputableInPolyTime.const (1 : ℚ))
      using 1
    funext p; simp
  have hd_row := ComputableInPolyTime.mapWith hd_entry
    (ComputableInPolyTime.snd (encList encNat) encNat)
    (ComputableInPolyTime.fst (encList encNat) encNat)
  have hd := ComputableInPolyTime.mapWith hd_row hrangeX hrangeX
  have hk := unary_to_binary.comp (ComputableInPolyTime.unary_sub.comp (hcapX.prod hcapV))
  convert computableInPolyTime_robustKMedianMk (unary_to_binary.comp hcapX) hS hd hk using 1
  funext x; unfold buildUniformMedianInst; rfl

/-- Polynomial-time certificate for `buildLineMedianInst`. -/
theorem computableInPolyTime_buildLineMedianInst :
    ComputableInPolyTime buildLineMedianInst
      (encPair (encPair encCNF encUnary) encUnary) encRobustKMedianInst := by
  obtain ⟨hG, hr, hcapU, hcapX, hcapV, hnumL⟩ := computableInPolyTime_instPrefix
  have hrangeU := computableInPolyTime_range_encNat.comp hcapU
  have hrangeX := computableInPolyTime_range_encNat.comp hcapX
  have hS := ComputableInPolyTime.mapWith computableInPolyTime_hcMemRow
    ((hG.prod hr).prod hcapX) hrangeU
  have hcoord : ComputableInPolyTime (fun p : ℕ × ℕ => lineCoordNat p.1 p.2)
      (encPair encNat encNat) encNat := by
    unfold lineCoordNat
    have h1 := ComputableInPolyTime.fst encNat encNat
    have h2 := ComputableInPolyTime.snd encNat encNat
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_div' h2 h1)
        (ComputableInPolyTime.binary_add' h1 (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.binary_mod' h2 h1)
  have hd_entry : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        let cu := lineCoordNat p.1.1 p.1.2
        let cv := lineCoordNat p.1.1 p.2
        ((if cu ≤ cv then cv - cu else cu - cv : ℕ) : ℚ))
      (encPair (encPair encNat encNat) encNat) encRat := by
    let encE := encPair (encPair encNat encNat) encNat
    have hcu : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => lineCoordNat p.1.1 p.1.2)
        encE encNat :=
      hcoord.comp (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
    have hcv : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => lineCoordNat p.1.1 p.2)
        encE encNat :=
      hcoord.comp
        (((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.fst (encPair encNat encNat) encNat)).prod
          (ComputableInPolyTime.snd (encPair encNat encNat) encNat))
    have hle := ComputableInPolyTime.binary_le' hcu hcv
    have hdiff : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × ℕ =>
          if lineCoordNat p.1.1 p.1.2 ≤ lineCoordNat p.1.1 p.2 then
            lineCoordNat p.1.1 p.2 - lineCoordNat p.1.1 p.1.2
          else lineCoordNat p.1.1 p.1.2 - lineCoordNat p.1.1 p.2) encE encNat := by
      have hite := hle.ite (ComputableInPolyTime.binary_sub' hcv hcu)
        (ComputableInPolyTime.binary_sub' hcu hcv)
      convert hite using 1
      funext p; simp
    exact ComputableInPolyTime.rat_natCast.comp hdiff
  have hd_row := ComputableInPolyTime.mapWith hd_entry
    (((ComputableInPolyTime.fst encNat (encList encNat)).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    ((ComputableInPolyTime.snd encNat (encList encNat)).comp (ComputableInPolyTime.fst _ _))
  have hd := ComputableInPolyTime.mapWith hd_row (hnumL.prod hrangeX) hrangeX
  have hk := unary_to_binary.comp (ComputableInPolyTime.unary_sub.comp (hcapX.prod hcapV))
  convert computableInPolyTime_robustKMedianMk (unary_to_binary.comp hcapX) hS hd hk using 1
  funext x; unfold buildLineMedianInst; rfl

/-- Polynomial-time certificate for `buildValidMCSPInst`. -/
theorem computableInPolyTime_buildValidMCSPInst :
    ComputableInPolyTime buildValidMCSPInst
      (encPair (encPair encCNF encUnary) encUnary) encMCSPInst := by
  let encIn := encPair (encPair encCNF encUnary) encUnary
  obtain ⟨hG, hr, hcapU, hcapX, hcapV, -⟩ := computableInPolyTime_instPrefix
  have hrangeU := computableInPolyTime_range_encNat.comp hcapU
  have hrangeX := computableInPolyTime_range_encNat.comp hcapX
  have hany : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
        (List.range (min q.1.2 (hcNumX (baseGameDataOfCNF q.1.1.1) q.1.1.2))).any
          fun i => hcMem (baseGameDataOfCNF q.1.1.1) q.1.1.2 i q.2)
      (encPair encIn encNat) encBool := by
    have hlist := hrangeX.comp (ComputableInPolyTime.fst encIn encNat)
    have htest : ComputableInPolyTime
        (fun w : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
          hcMem (baseGameDataOfCNF w.1.1.1.1) w.1.1.1.2 w.2 w.1.2)
        (encPair (encPair encIn encNat) encNat) encBool := by
      have hGw := (hG.comp (ComputableInPolyTime.fst encIn encNat)).comp
        (ComputableInPolyTime.fst (encPair encIn encNat) encNat)
      have hrw := (hr.comp (ComputableInPolyTime.fst encIn encNat)).comp
        (ComputableInPolyTime.fst (encPair encIn encNat) encNat)
      have hiw := ComputableInPolyTime.snd (encPair encIn encNat) encNat
      have hew := (ComputableInPolyTime.snd encIn encNat).comp
        (ComputableInPolyTime.fst (encPair encIn encNat) encNat)
      convert computableInPolyTime_hcMem.comp (((hGw.prod hrw).prod hiw).prod hew) using 1
      funext w; rfl
    exact ComputableInPolyTime.anyWithInput hlist htest
  have hcov : ComputableInPolyTime
      (fun x : (CNF ℕ × ℕ) × ℕ =>
        (List.range (min x.2 (hcNumU (baseGameDataOfCNF x.1.1) x.1.2))).filter fun e =>
          (List.range (min x.2 (hcNumX (baseGameDataOfCNF x.1.1) x.1.2))).any
            fun i => hcMem (baseGameDataOfCNF x.1.1) x.1.2 i e)
      encIn (encList encNat) :=
    ComputableInPolyTime.filterWithInput hrangeU hany
  have hcovLenU := (ComputableInPolyTime.length_list encNat).comp hcov
  have hcovLen := unary_to_binary.comp hcovLenU
  have hsetRow : ComputableInPolyTime
      (fun p : ((BaseGameData × ℕ) × List ℕ) × ℕ =>
        (List.range p.1.2.length).filter fun idx => hcMem p.1.1.1 p.1.1.2 p.2 (p.1.2.getD idx 0))
      (encPair (encPair (encPair encBaseGameData encUnary) (encList encNat)) encNat)
      (encList encNat) := by
    let encP := encPair (encPair (encPair encBaseGameData encUnary) (encList encNat)) encNat
    have hcovP : ComputableInPolyTime
        (fun p : ((BaseGameData × ℕ) × List ℕ) × ℕ => p.1.2) encP (encList encNat) :=
      (ComputableInPolyTime.snd (encPair encBaseGameData encUnary) (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair (encPair encBaseGameData encUnary) (encList encNat))
          encNat)
    have hlenP := (ComputableInPolyTime.length_list encNat).comp hcovP
    have hlistU := ComputableInPolyTime.range.comp hlenP
    let testFn : ((BaseGameData × ℕ) × List ℕ) × ℕ → ℕ → Bool :=
      fun p idx => hcMem p.1.1.1 p.1.1.2 p.2 (p.1.2.getD idx 0)
    have htest : ComputableInPolyTime
        (fun w : (((BaseGameData × ℕ) × List ℕ) × ℕ) × ℕ => testFn w.1 w.2)
        (encPair encP encUnary) encBool := by
      have hget := ComputableInPolyTime.listGetDWithInput
        (hcovP.comp (ComputableInPolyTime.fst encP encUnary))
        (ComputableInPolyTime.snd encP encUnary) 0
      have hGrw :=
        ((ComputableInPolyTime.fst (encPair encBaseGameData encUnary) (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair (encPair encBaseGameData encUnary) (encList encNat))
          encNat)).comp (ComputableInPolyTime.fst encP encUnary)
      have hiw := (ComputableInPolyTime.snd
        (encPair (encPair encBaseGameData encUnary) (encList encNat)) encNat).comp
        (ComputableInPolyTime.fst encP encUnary)
      convert computableInPolyTime_hcMem.comp ((hGrw.prod hiw).prod hget) using 1
      funext w; rfl
    have hfiltU := ComputableInPolyTime.filterWithInput (test := testFn) hlistU htest
    exact ((ComputableInPolyTime.map unary_to_binary).comp hfiltU).of_enc_eq fun p => by
      simp [testFn, List.getD_eq_getElem?_getD]
  have hsets := ComputableInPolyTime.mapWith hsetRow ((hG.prod hr).prod hcov) hrangeX
  have ht := unary_to_binary.comp hcapV
  have hraw : ComputableInPolyTime
      (fun x : (CNF ℕ × ℕ) × ℕ =>
        let M := buildValidMCSPInst x
        (M.univSize, M.sets, M.t))
      encIn (encPair encNat (encPair (encList (encList encNat)) encNat)) := by
    convert hcovLen.prod (hsets.prod ht) using 1
    funext x; unfold buildValidMCSPInst; rfl
  exact hraw.of_enc_eq fun x => encMCSPInst_apply (buildValidMCSPInst x)

/-! ### Section 5: Integer-Metric Objective Evaluation (`objNat`) in Polynomial Time -/

namespace RobustKMedianInst

/-- Integer distance lookup `dist[u][v].num.toNat`. -/
@[expose] def distNat (I : RobustKMedianInst) (u v : ℕ) : ℕ :=
  (I.distAt u v).num.toNat

/-- Integer client-to-facility distance matching `clientDist` on integer-valued metrics. -/
@[expose] def clientDistNat (I : RobustKMedianInst) (F : List ℕ) (v : ℕ) : ℕ :=
  match F with
  | [] => 0
  | u :: rest => rest.foldl (fun acc w => min acc (I.distNat v w)) (I.distNat v u)

/-- Integer client-set cost matching `clientSetCost` on integer-valued metrics. -/
@[expose] def clientSetCostNat (I : RobustKMedianInst) (F : List ℕ) (S : List ℕ) : ℕ :=
  (S.map (I.clientDistNat F)).sum

/-- Integer Robust `k`-Median objective matching `objRat` on integer-valued metrics. -/
@[expose] def objNat (I : RobustKMedianInst) (F : List ℕ) : ℕ :=
  (I.clientSets.map (I.clientSetCostNat F)).foldl max 0

/-- Exact agreement `((I.objNat F : ℕ) : ℚ) = I.objRat F` whenever all matrix entries are
nonnegative integers and `F` is nonempty. -/
theorem objNat_cast_eq_objRat {I : RobustKMedianInst}
    (hint : ∀ u v : ℕ, ∃ d : ℕ, I.distAt u v = (d : ℚ)) {F : List ℕ} (hF : F ≠ []) :
    ((I.objNat F : ℕ) : ℚ) = I.objRat F := by
  have hdist : ∀ u v : ℕ, ((I.distNat u v : ℕ) : ℚ) = I.distAt u v := fun u v => by
    obtain ⟨d, hd⟩ := hint u v
    unfold distNat
    rw [hd]
    simp
  have hfold_min : ∀ (v : ℕ) (l : List ℕ) (init : ℕ),
      (l.foldl (fun acc w => min acc (I.distNat v w)) init ≤ init ∧
        ∀ w ∈ l, l.foldl (fun acc w => min acc (I.distNat v w)) init ≤ I.distNat v w) ∧
      (l.foldl (fun acc w => min acc (I.distNat v w)) init = init ∨
        ∃ w ∈ l, l.foldl (fun acc w => min acc (I.distNat v w)) init = I.distNat v w) := by
    intro v l
    induction l with
    | nil => intro init; exact ⟨⟨le_rfl, fun _ h => by simp at h⟩, Or.inl rfl⟩
    | cons a t ih =>
      intro init
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih (min init (I.distNat v a))
      refine ⟨⟨h1.trans (min_le_left _ _), fun w hw => ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact h1.trans (min_le_right _ _)
        · exact h2 w hw
      · rcases h3 with h | ⟨w, hw, h⟩
        · rw [List.foldl_cons, h]
          rcases min_choice init (I.distNat v a) with hm | hm
          · exact Or.inl hm
          · exact Or.inr ⟨a, List.mem_cons_self .., hm⟩
        · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩
  have hcd : ∀ v : ℕ, ((I.clientDistNat F v : ℕ) : ℚ) = I.clientDist F v := by
    intro v
    cases F with
    | nil => exact absurd rfl hF
    | cons u rest =>
      obtain ⟨⟨h1, h2⟩, h3⟩ := hfold_min v rest (I.distNat v u)
      refine le_antisymm ?_ ?_
      · obtain ⟨w, hw, hdw⟩ := I.exists_mem_distAt_eq_clientDist hF v
        rw [← hdw, ← hdist v w]
        unfold clientDistNat
        rcases List.mem_cons.mp hw with rfl | hw
        · exact_mod_cast h1
        · exact_mod_cast h2 w hw
      · dsimp only [clientDistNat]
        rcases h3 with h | ⟨w, hw, h⟩
        · rw [h, hdist]
          exact I.clientDist_le (List.mem_cons_self ..)
        · rw [h, hdist]
          exact I.clientDist_le (List.mem_cons_of_mem _ hw)
  have hcset : ∀ S : List ℕ, ((I.clientSetCostNat F S : ℕ) : ℚ) = I.clientSetCost F S := by
    intro S
    rw [clientSetCostNat, I.clientSetCost_eq_sum, Nat.cast_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ => hcd v
  rw [objNat, I.objRat_eq_foldl]
  have hfold_max : ∀ (l : List ℕ) (init : ℕ),
      ((l.foldl max init : ℕ) : ℚ) = (l.map (fun n : ℕ => (n : ℚ))).foldl max (init : ℚ) := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, Nat.cast_max]
  rw [hfold_max, Nat.cast_zero, List.map_map]
  congr 1
  exact List.map_congr_left fun S _ => hcset S

/-- Polynomial-time certificate for `RobustKMedianInst.objNat`. -/
theorem computableInPolyTime_objNat :
    ComputableInPolyTime (fun p : RobustKMedianInst × List ℕ => p.1.objNat p.2)
      (encPair encRobustKMedianInst (encList encNat)) encNat := by
  let encIF := encPair encRobustKMedianInst (encList encNat)
  have hdistN : ComputableInPolyTime
      (fun p : (RobustKMedianInst × ℕ) × ℕ => p.1.1.distNat p.1.2 p.2)
      (encPair (encPair encRobustKMedianInst encNat) encNat) encNat := by
    let encD := encPair (encPair encRobustKMedianInst encNat) encNat
    have hI : ComputableInPolyTime (fun p : (RobustKMedianInst × ℕ) × ℕ => p.1.1)
        encD encRobustKMedianInst :=
      (ComputableInPolyTime.fst encRobustKMedianInst encNat).comp
        (ComputableInPolyTime.fst (encPair encRobustKMedianInst encNat) encNat)
    have hu : ComputableInPolyTime (fun p : (RobustKMedianInst × ℕ) × ℕ => p.1.2)
        encD encNat :=
      (ComputableInPolyTime.snd encRobustKMedianInst encNat).comp
        (ComputableInPolyTime.fst (encPair encRobustKMedianInst encNat) encNat)
    have hv : ComputableInPolyTime (fun p : (RobustKMedianInst × ℕ) × ℕ => p.2)
        encD encNat :=
      ComputableInPolyTime.snd (encPair encRobustKMedianInst encNat) encNat
    have hmat := (computableInPolyTime_robustKMedianFields.comp hI).snd'.snd'.fst'
    have hrow := ComputableInPolyTime.listGetD_binary
      (encA := encList encRat) (encL := encList (encList encRat)) ([] : List ℚ) hmat hu
    have hrat := ComputableInPolyTime.listGetD_binary
      (encA := encRat) (encL := encList encRat) (0 : ℚ) hrow hv
    have hnum := ComputableInPolyTime.rat_num.comp hrat
    have hnat := ComputableInPolyTime.intBin_toNat.comp hnum
    convert hnat using 1
    funext p
    rw [distNat, p.1.1.distAt_eq]; rfl
  have hcdN : ComputableInPolyTime
      (fun p : (RobustKMedianInst × List ℕ) × ℕ => p.1.1.clientDistNat p.1.2 p.2)
      (encPair encIF encNat) encNat := by
    let encP := encPair encIF encNat
    have hI : ComputableInPolyTime (fun p : (RobustKMedianInst × List ℕ) × ℕ => p.1.1)
        encP encRobustKMedianInst :=
      (ComputableInPolyTime.fst encRobustKMedianInst (encList encNat)).comp
        (ComputableInPolyTime.fst encIF encNat)
    have hF : ComputableInPolyTime (fun p : (RobustKMedianInst × List ℕ) × ℕ => p.1.2)
        encP (encList encNat) :=
      (ComputableInPolyTime.snd encRobustKMedianInst (encList encNat)).comp
        (ComputableInPolyTime.fst encIF encNat)
    have hv : ComputableInPolyTime (fun p : (RobustKMedianInst × List ℕ) × ℕ => p.2)
        encP encNat :=
      ComputableInPolyTime.snd encIF encNat
    have hisE := (ComputableInPolyTime.listIsEmpty' encNat).comp hF
    have hhead := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hF
    have htail : ComputableInPolyTime
        (fun p : (RobustKMedianInst × List ℕ) × ℕ => p.1.2.tail) encP (encList encNat) := by
      have hdrop := ComputableInPolyTime.listDropWithInput hF (ComputableInPolyTime.const 1)
      convert hdrop using 1
      funext p
      cases p.1.2 <;> rfl
    have hinit := hdistN.comp ((hI.prod hv).prod hhead)
    have hstep : ComputableInPolyTime
        (fun w : ((RobustKMedianInst × ℕ) × ℕ) × ℕ =>
          min w.1.2 (w.1.1.1.distNat w.1.1.2 w.2))
        (encPair (encPair (encPair encRobustKMedianInst encNat) encNat) encNat) encNat :=
      ComputableInPolyTime.binary_min'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (hdistN.comp (((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    have hfold := ComputableInPolyTime.foldlWith (encIn := encP) (encA := encNat) (encB := encNat)
      (encL := encList encNat) (encP := encPair encRobustKMedianInst encNat)
      (par := fun p => (p.1.1, p.2)) (list := fun p => p.1.2.tail)
      (init := fun p => p.1.1.distNat p.2 (p.1.2.headD 0))
      (step := fun Iv acc w => min acc (Iv.1.distNat Iv.2 w))
      (hI.prod hv) htail hinit hstep
      (B := fun p => (encNat (p.1.1.distNat p.2 (p.1.2.headD 0))).length)
      hinit.polyBounded_length
      (fun p i _ => by
        have hle : ∀ (l : List ℕ) (a : ℕ),
            l.foldl (fun acc w => min acc (p.1.1.distNat p.2 w)) a ≤ a := by
          intro l
          induction l with
          | nil => intro a; exact le_rfl
          | cons b t ih => intro a; exact (ih _).trans (min_le_left _ _)
        simp only [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size (hle _ _))
    have hite := hisE.ite (ComputableInPolyTime.const 0) hfold
    convert hite using 1
    funext p
    cases hp : p.1.2 <;> simp [clientDistNat, hp]
  have hcsetN : ComputableInPolyTime
      (fun p : (RobustKMedianInst × List ℕ) × List ℕ => p.1.1.clientSetCostNat p.1.2 p.2)
      (encPair encIF (encList encNat)) encNat :=
    ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWith hcdN (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _))
  have hcosts := ComputableInPolyTime.mapWith hcsetN ComputableInPolyTime.id'
    ((computableInPolyTime_robustKMedianFields.comp
      (ComputableInPolyTime.fst encRobustKMedianInst (encList encNat))).snd'.fst')
  have hmax : ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat :=
    ComputableInPolyTime.foldl' (encIn := encList encNat) (encA := encNat) (encB := encNat)
      (encL := encList encNat) ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_max' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _))
      (B := fun l => (encList encNat l).length) PolyBounded.self
      (fun l i _ => by
        have hle : ∀ (xs : List ℕ) (a : ℕ), (encNat a).length ≤ (encList encNat l).length →
            (∀ x ∈ xs, (encNat x).length ≤ (encList encNat l).length) →
            (encNat (xs.foldl max a)).length ≤ (encList encNat l).length := by
          intro xs
          induction xs with
          | nil => intro a ha _; exact ha
          | cons b t ih =>
            intro a ha hxs
            apply ih (max a b)
            · rcases max_choice a b with h | h <;> rw [h]
              · exact ha
              · exact hxs b (List.mem_cons_self ..)
            · exact fun x hx => hxs x (List.mem_cons_of_mem _ hx)
        exact hle _ 0 (by simp [encNat_apply]) fun x hx =>
          SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) l x
            (List.mem_of_mem_take hx))
  exact hmax.comp hcosts

end RobustKMedianInst

namespace MCSPInst

/-- Polynomial-time certificate for `MCSPInst.congestion` via flattening `M.sets` (no `List.range`
over binary `M.univSize` needed, since elements outside `M.sets.flatten` have congestion `0`). -/
theorem computableInPolyTime_congestion :
    ComputableInPolyTime (fun p : MCSPInst × List ℕ => p.1.congestion p.2)
      (encPair encMCSPInst (encList encNat)) encNat := by
  let encMI := encPair encMCSPInst (encList encNat)
  have hfields : ComputableInPolyTime (fun M : MCSPInst => (M.univSize, M.sets, M.t))
      encMCSPInst (encPair encNat (encPair (encList (encList encNat)) encNat)) :=
    ComputableInPolyTime.of_eq fun M => (encMCSPInst_apply M).symm
  have hcongAt : ComputableInPolyTime
      (fun q : (MCSPInst × List ℕ) × ℕ => q.1.1.congestionAt q.1.2 q.2)
      (encPair encMI encNat) encNat := by
    let encQ := encPair encMI encNat
    have hM := (ComputableInPolyTime.fst encMCSPInst (encList encNat)).comp
      (ComputableInPolyTime.fst encMI encNat)
    have hI := (ComputableInPolyTime.snd encMCSPInst (encList encNat)).comp
      (ComputableInPolyTime.fst encMI encNat)
    have hsets := (hfields.comp hM).snd'.fst'
    have htest : ComputableInPolyTime
        (fun w : ((MCSPInst × List ℕ) × ℕ) × ℕ => decide (w.1.2 ∈ w.1.1.1.sets.getD w.2 []))
        (encPair encQ encNat) encBool := by
      have hrow := ComputableInPolyTime.listGetD_binary
        (encA := encList encNat) (encL := encList (encList encNat)) ([] : List ℕ)
        (hsets.comp (ComputableInPolyTime.fst encQ encNat))
        (ComputableInPolyTime.snd encQ encNat)
      have he := (ComputableInPolyTime.snd encMI encNat).comp
        (ComputableInPolyTime.fst encQ encNat)
      exact ComputableInPolyTime.decide_mem hrow he
    have hcnt := ComputableInPolyTime.countPWithInput
      (test := fun q i => decide (q.2 ∈ q.1.1.sets.getD i [])) hI htest
    convert unary_to_binary.comp hcnt using 1
    funext q
    exact q.1.1.congestionAt_eq_countP q.1.2 q.2
  have hM0 := ComputableInPolyTime.fst encMCSPInst (encList encNat)
  have huniv0 := (hfields.comp hM0).fst'
  have hsets0 := (hfields.comp hM0).snd'.fst'
  have hflat := (ComputableInPolyTime.flatten encNat).comp hsets0
  have hltU : ComputableInPolyTime
      (fun q : (MCSPInst × List ℕ) × ℕ => decide (q.2 < q.1.1.univSize))
      (encPair encMI encNat) encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encMI encNat)
      (huniv0.comp (ComputableInPolyTime.fst encMI encNat))
  have hcand := ComputableInPolyTime.filterWithInput
    (test := fun p e => decide (e < p.1.univSize)) hflat hltU
  have hvals := ComputableInPolyTime.mapWith hcongAt ComputableInPolyTime.id' hcand
  have hmax : ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat :=
    ComputableInPolyTime.foldl' (encIn := encList encNat) (encA := encNat) (encB := encNat)
      (encL := encList encNat) ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_max' (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _))
      (B := fun l => (encList encNat l).length) PolyBounded.self
      (fun l i _ => by
        have hle : ∀ (xs : List ℕ) (a : ℕ), (encNat a).length ≤ (encList encNat l).length →
            (∀ x ∈ xs, (encNat x).length ≤ (encList encNat l).length) →
            (encNat (xs.foldl max a)).length ≤ (encList encNat l).length := by
          intro xs
          induction xs with
          | nil => intro a ha _; exact ha
          | cons b t ih =>
            intro a ha hxs
            apply ih (max a b)
            · rcases max_choice a b with h | h <;> rw [h]
              · exact ha
              · exact hxs b (List.mem_cons_self ..)
            · exact fun x hx => hxs x (List.mem_cons_of_mem _ hx)
        exact hle _ 0 (by simp [encNat_apply]) fun x hx =>
          SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) l x
            (List.mem_of_mem_take hx))
  convert hmax.comp hvals using 1
  funext ⟨M, I⟩
  dsimp only [Function.comp_apply]
  rw [MCSPInst.foldl_max_eq, Nat.zero_max, M.congestion_eq_sup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun e _ => ?_
    by_cases h0 : M.congestionAt I e.1 = 0
    · rw [h0]; exact Nat.zero_le _
    · have hpos : 0 < M.congestionAt I e.1 := Nat.pos_of_ne_zero h0
      rw [M.congestionAt_eq_countP, List.countP_pos_iff] at hpos
      obtain ⟨i, -, hi_mem⟩ := hpos
      rw [decide_eq_true_eq] at hi_mem
      have hflat_mem : e.1 ∈ M.sets.flatten := by
        rw [List.mem_flatten]
        by_cases hi : i < M.sets.length
        · refine ⟨M.sets[i], List.getElem_mem hi, ?_⟩
          simpa [List.getD_eq_getElem?_getD, hi] using hi_mem
        · have hnone : M.sets[i]? = none := List.getElem?_eq_none (by omega)
          simp [List.getD_eq_getElem?_getD, hnone] at hi_mem
      have hcand_mem : e.1 ∈ M.sets.flatten.filter fun x => decide (x < M.univSize) :=
        List.mem_filter.mpr ⟨hflat_mem, decide_eq_true e.2⟩
      exact Finset.le_sup (f := id)
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e.1, hcand_mem, rfl⟩))
  · refine Finset.sup_le fun v hv => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hlt : e < M.univSize := decide_eq_true_iff.mp (List.mem_filter.mp he).2
    exact Finset.le_sup (f := fun x : Fin M.univSize => M.congestionAt I x.1)
      (Finset.mem_univ ⟨e, hlt⟩)

end MCSPInst

/-! ### Section 6: Exact Semantic Correspondence, YES/NO Gap & Size Budget Bounds -/

/-- Loop invariant for `hcFold`: on canonical mixed-radix encodings `(hCode, vL, vR, ℓL, ℓR)` of
`(h, j, v, ℓ)` from `H = hypergraphLabelCoverOfCNF φ r`, `hcFold` returns
`(H.edgeVertex h j = v, colorCode (H.proj h j ℓ))`. -/
theorem hcFold_spec (φ : CNF ℕ) {r : ℕ} (hr : 2 ≤ r)
    (j : Fin r) (h : (hypergraphLabelCoverOfCNF φ r).E)
    (v : (hypergraphLabelCoverOfCNF φ r).V j) (ℓ : (hypergraphLabelCoverOfCNF φ r).L j) :
    let G := baseGameOfCNF φ
    let GD := baseGameDataOfCNF φ
    let L := hadamardLen hadamardBlockMult r
    let Lh := hadamardHalfLen hadamardBlockMult r
    let w := codewordBit hadamardBlockMult r j
    let hCode := (equivDigits G.m L G.hm h).1
    let vCode := (equivBoolChoiceCode w G.hnL G.hnR
      (card_codewordBit_eq hadamardBlockMult hr j false)
      (card_codewordBit_eq hadamardBlockMult hr j true) v).1
    let ℓCode := (equivBoolChoiceCode w (by norm_num : 0 < 16384) (by norm_num : 0 < 128)
      (card_codewordBit_eq hadamardBlockMult hr j false)
      (card_codewordBit_eq hadamardBlockMult hr j true)
      (fun t => (ℓ t).map equivPair16384 equivSym128)).1
    let cCode := (equivDigits 128 L (by norm_num)
      (fun t => equivSym128 ((hypergraphLabelCoverOfCNF φ r).proj h j ℓ t))).1
    hcFold GD r j.1 hCode (vCode % G.nL ^ Lh) (vCode / G.nL ^ Lh)
      (ℓCode % 16384 ^ Lh) (ℓCode / 16384 ^ Lh) =
      (decide ((hypergraphLabelCoverOfCNF φ r).edgeVertex h j = v), cCode) := by
  intro G GD L Lh w hCode vCode ℓCode cCode
  have hspec := baseGameDataOfCNF_spec φ
  have hm₀_eq : GD.edges.length = G.m := hspec.2.2.1
  have hnL_eq : GD.nL = G.nL := hspec.1
  have hnR_eq : GD.nR = G.nR := hspec.2.1
  let vL := vCode % G.nL ^ Lh
  let vR := vCode / G.nL ^ Lh
  let ℓL := ℓCode % 16384 ^ Lh
  let ℓR := ℓCode / 16384 ^ Lh
  let step := hcFoldStep GD (hadamardBits r) (2 ^ hadamardBits r) j.1
  have hinv : ∀ m ≤ L,
      let st := (List.range m).foldl step (true, hCode, vL, vR, ℓL, ℓR, 0, 1)
      (st.1 = true ↔ ∀ (t : Fin L), t.1 < m →
        (hypergraphLabelCoverOfCNF φ r).edgeVertex h j t = v t) ∧
      st.2.1 = hCode / G.m ^ m ∧
      st.2.2.1 = vL / G.nL ^ countBitBefore w false m ∧
      st.2.2.2.1 = vR / G.nR ^ countBitBefore w true m ∧
      st.2.2.2.2.1 = ℓL / 16384 ^ countBitBefore w false m ∧
      st.2.2.2.2.2.1 = ℓR / 128 ^ countBitBefore w true m ∧
      st.2.2.2.2.2.2.1 = ∑ t ∈ Finset.univ.filter (fun t : Fin L => t.1 < m),
        (equivSym128 ((hypergraphLabelCoverOfCNF φ r).proj h j ℓ t)).1 * 128 ^ t.1 ∧
      st.2.2.2.2.2.2.2 = 128 ^ m := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.div_one, countBitBefore_zero,
        Nat.not_lt_zero, false_implies, implies_true, Finset.filter_false,
        Finset.sum_empty, and_self]
    | succ m ih =>
      obtain ⟨hok, hh, hvL_eq, hvR_eq, hℓL_eq, hℓR_eq, hc_eq, hpow_eq⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let t : Fin L := ⟨m, hm⟩
      have hhe : (hCode / G.m ^ m) % G.m = (h t).1 := digitsEncode_div_mod G.hm L h t
      have hmin_e : min GD.edges.length ((hCode / G.m ^ m) % GD.edges.length) = (h t).1 := by
        rw [hm₀_eq, hhe, Nat.min_eq_right (le_of_lt (h t).2)]
      have hed := hspec.2.2.2 (h t)
      have hv_coord := equivBoolChoiceCode_coord w G.hnL G.hnR
        (card_codewordBit_eq hadamardBlockMult hr j false)
        (card_codewordBit_eq hadamardBlockMult hr j true) v t
      have hℓ_coord := equivBoolChoiceCode_coord w (by norm_num : 0 < 16384)
        (by norm_num : 0 < 128)
        (card_codewordBit_eq hadamardBlockMult hr j false)
        (card_codewordBit_eq hadamardBlockMult hr j true)
        (fun s => (ℓ s).map equivPair16384 equivSym128) t
      have hfilt_succ : (Finset.univ.filter fun s : Fin L => s.1 < m + 1) =
          insert t (Finset.univ.filter fun s : Fin L => s.1 < m) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, t]; omega
      have ht_not : t ∉ Finset.univ.filter (fun s : Fin L => s.1 < m) := by
        simp [t]
      have hcf := countBitBefore_succ w false hm
      have hct := countBitBefore_succ w true hm
      have hbit_eq : bitInnerProd (hadamardBits r) (j.1 + 1) (m % 2 ^ hadamardBits r) = w t := rfl
      have htoL_map : ∀ {c : Bool} (hc : c = false) {α β α' β' : Type}
          (f : α → α') (g : β → β') (x : BoolChoice c α β),
          (x.map f g).toLeft hc = f (x.toLeft hc) := by rintro _ rfl _ _ _ _ f g x; rfl
      have htoR_map : ∀ {c : Bool} (hc : c = true) {α β α' β' : Type}
          (f : α → α') (g : β → β') (x : BoolChoice c α β),
          (x.map f g).toRight hc = g (x.toRight hc) := by rintro _ rfl _ _ _ _ f g x; rfl
      have helim_false : ∀ {c : Bool} (hc : c = false) {α β γ : Type}
          (f : α → γ) (g : β → γ) (x : BoolChoice c α β),
          x.elim f g = f (x.toLeft hc) := by rintro _ rfl _ _ _ f g x; rfl
      have helim_true : ∀ {c : Bool} (hc : c = true) {α β γ : Type}
          (f : α → γ) (g : β → γ) (x : BoolChoice c α β),
          x.elim f g = g (x.toRight hc) := by rintro _ rfl _ _ _ f g x; rfl
      have heq_toL : ∀ {c : Bool} (hc : c = false) {α β : Type} (x y : BoolChoice c α β),
          x = y ↔ x.toLeft hc = y.toLeft hc := by rintro _ rfl _ _ x y; rfl
      have heq_toR : ∀ {c : Bool} (hc : c = true) {α β : Type} (x y : BoolChoice c α β),
          x = y ↔ x.toRight hc = y.toRight hc := by rintro _ rfl _ _ x y; rfl
      have htoL_mk : ∀ {c : Bool} (hc : c = false) {α β : Type} (x : α) (y : β),
          (BoolChoice.mk c x y).toLeft hc = x := by rintro _ rfl _ _ x y; rfl
      have htoR_mk : ∀ {c : Bool} (hc : c = true) {α β : Type} (x : α) (y : β),
          (BoolChoice.mk c x y).toRight hc = y := by rintro _ rfl _ _ x y; rfl
      dsimp only
      dsimp only [step, hcFoldStep]
      rw [hh, hvL_eq, hvR_eq, hℓL_eq, hℓR_eq, hc_eq, hpow_eq, hmin_e, hed, hm₀_eq, hnL_eq, hnR_eq,
        hbit_eq]
      by_cases hwt : w t = false
      · have hnwt : (!w t) = true := by rw [hwt]; rfl
        rw [ite_eq_left hnwt]
        dsimp only
        have hvL_t : (vL / G.nL ^ countBitBefore w false m) % G.nL = ((v t).toLeft hwt).1 :=
          hv_coord.1 hwt
        have hℓL_t : (ℓL / 16384 ^ countBitBefore w false m) % 16384 =
            encodePairSym ((ℓ t).toLeft hwt) := by
          have h1 := hℓ_coord.1 hwt
          rw [htoL_map hwt] at h1
          exact h1
        have hcol_eq : encodeSym (G.proj (h t) (decodePairSym
            ((ℓL / 16384 ^ countBitBefore w false m) % 16384))) =
            (equivSym128 ((hypergraphLabelCoverOfCNF φ r).proj h j ℓ t)).1 := by
          rw [hℓL_t, decodePairSym_encodePairSym]
          change encodeSym (G.proj (h t) ((ℓ t).toLeft hwt)) =
            encodeSym ((ℓ t).elim (fun p => G.proj (h t) p) id)
          rw [helim_false hwt]
        have hmatch_iff : (G.edgeL (h t)).1 = (vL / G.nL ^ countBitBefore w false m) % G.nL ↔
            (hypergraphLabelCoverOfCNF φ r).edgeVertex h j t = v t := by
          rw [hvL_t]
          change (G.edgeL (h t)).1 = ((v t).toLeft hwt).1 ↔
            BoolChoice.mk (w t) (G.edgeL (h t)) (G.edgeR (h t)) = v t
          rw [heq_toL hwt, htoL_mk hwt, Fin.ext_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [step] at hok
          rw [Bool.and_eq_true, decide_eq_true_eq, hok]
          have ht_val : t.1 = m := rfl
          constructor
          · rintro ⟨hprev, hnow⟩ s hs
            by_cases hlt : s.1 < m
            · exact hprev s hlt
            · have hs_eq : s = t := Fin.ext (by omega)
              rw [hs_eq]; exact hmatch_iff.mp hnow
          · intro hall
            exact ⟨fun s hs => hall s (by omega), hmatch_iff.mpr (hall t (by omega))⟩
        · rw [Nat.div_div_eq_div_mul, ← pow_succ]
        · rw [hcf, ite_eq_left hwt, Nat.div_div_eq_div_mul, ← pow_succ]
        · rw [hct, ite_eq_right (by rw [hwt]; decide), add_zero]
        · rw [hcf, ite_eq_left hwt, Nat.div_div_eq_div_mul, ← pow_succ]
        · rw [hct, ite_eq_right (by rw [hwt]; decide), add_zero]
        · rw [hfilt_succ, Finset.sum_insert ht_not, hcol_eq, add_comm]
        · rw [pow_succ]
      · have hwt_true : w t = true := Bool.eq_true_of_not_eq_false hwt
        have hnwt : (!w t) ≠ true := by rw [hwt_true]; decide
        rw [ite_eq_right hnwt]
        dsimp only
        have hvR_t : (vR / G.nR ^ countBitBefore w true m) % G.nR = ((v t).toRight hwt_true).1 :=
          hv_coord.2 hwt_true
        have hℓR_t : (ℓR / 128 ^ countBitBefore w true m) % 128 =
            encodeSym ((ℓ t).toRight hwt_true) := by
          have h1 := hℓ_coord.2 hwt_true
          rw [htoR_map hwt_true] at h1
          exact h1
        have hcol_eq : (ℓR / 128 ^ countBitBefore w true m) % 128 =
            (equivSym128 ((hypergraphLabelCoverOfCNF φ r).proj h j ℓ t)).1 := by
          rw [hℓR_t]
          change encodeSym ((ℓ t).toRight hwt_true) =
            encodeSym ((ℓ t).elim (fun p => G.proj (h t) p) id)
          rw [helim_true hwt_true]
          rfl
        have hmatch_iff : (G.edgeR (h t)).1 = (vR / G.nR ^ countBitBefore w true m) % G.nR ↔
            (hypergraphLabelCoverOfCNF φ r).edgeVertex h j t = v t := by
          rw [hvR_t]
          change (G.edgeR (h t)).1 = ((v t).toRight hwt_true).1 ↔
            BoolChoice.mk (w t) (G.edgeL (h t)) (G.edgeR (h t)) = v t
          rw [heq_toR hwt_true, htoR_mk hwt_true, Fin.ext_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [step] at hok
          rw [Bool.and_eq_true, decide_eq_true_eq, hok]
          have ht_val : t.1 = m := rfl
          constructor
          · rintro ⟨hprev, hnow⟩ s hs
            by_cases hlt : s.1 < m
            · exact hprev s hlt
            · have hs_eq : s = t := Fin.ext (by omega)
              rw [hs_eq]; exact hmatch_iff.mp hnow
          · intro hall
            exact ⟨fun s hs => hall s (by omega), hmatch_iff.mpr (hall t (by omega))⟩
        · rw [Nat.div_div_eq_div_mul, ← pow_succ]
        · rw [hcf, ite_eq_right hwt, add_zero]
        · rw [hct, ite_eq_left hwt_true, Nat.div_div_eq_div_mul, ← pow_succ]
        · rw [hcf, ite_eq_right hwt, add_zero]
        · rw [hct, ite_eq_left hwt_true, Nat.div_div_eq_div_mul, ← pow_succ]
        · rw [hfilt_succ, Finset.sum_insert ht_not, hcol_eq, add_comm]
        · rw [pow_succ]
  obtain ⟨hok, -, -, -, -, -, hc_eq, -⟩ := hinv L le_rfl
  have hok_eq : ((List.range L).foldl step (true, hCode, vL, vR, ℓL, ℓR, 0, 1)).1 =
      decide ((hypergraphLabelCoverOfCNF φ r).edgeVertex h j = v) := by
    apply Bool.eq_iff_iff.mpr
    rw [hok, decide_eq_true_iff]
    constructor
    · intro h'
      change (fun t => (hypergraphLabelCoverOfCNF φ r).edgeVertex h j t) = fun t => v t
      exact funext fun t => h' t t.2
    · intro h' t _
      exact congrFun h' t
  have hfilt_all : Finset.univ.filter (fun t : Fin L => t.1 < L) = Finset.univ := by
    ext t; simp
  have hc_full : ((List.range L).foldl step (true, hCode, vL, vR, ℓL, ℓR, 0, 1)).2.2.2.2.2.2.1 =
      cCode := by
    rw [hc_eq, hfilt_all]
    dsimp only [cCode]
    rw [equivDigits_val]
    exact (digitsEncode_sum 128 L _).symm
  exact Prod.ext hok_eq hc_full


end Papers.arxiv_1309_4602
