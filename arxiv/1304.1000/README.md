# Formalization of *Passages in Graphs* (`arXiv:1304.1000v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Passages in Graphs*
- **Author(s)**: Wil van der Aalst
- **Copyright**: Copyright © 2013 Wil van der Aalst (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1304.1000 (`arXiv:1304.1000v1`); arXiv cs.DM (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, Section 5 quality metrics,
and concrete figure examples (`G₁` and `G₂`, Figures 1–4) in Wil van der Aalst's
*Passages in Graphs* (`arXiv:1304.1000v1`), isolated inside `namespace Papers.arxiv_1304_1000` and
built on canonical `Mathlib` and `PaperLib` directed-graph (`Digraph`, `Digraph.arcSet`) and
combinatorial partition (`_root_.Partition`, `Setoid.IsPartition`, `Finpartition`, `Nat.bell`)
carriers.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Module Structure

- [Papers/arxiv_1304_1000.lean](Papers/arxiv_1304_1000/) — Umbrella module importing all components.
- [Basic.lean](Papers/arxiv_1304_1000/Basic.lean) — Section 2: `IsPassage`, `passageSet`, `passageInit` (`π₁`),
  `passageTerm` (`π₂`), `PassageDisjoint` (`#`), `PassageConnected` (`▷`), trivial passages,
  closure under `∪`, `∩`, `\`, arbitrary `sUnion`/`sInter`, `π₁`/`π₂` equality and disjointness
  characterizations, and the fixpoint characterization.
- [Partition.lean](Papers/arxiv_1304_1000/Partition.lean) — Section 3: `IsPassagePartition`, induced edge equivalence
  `passagePartitionRel` (`~_Part`), `IsMinimalPassage` (`pas_min`), `minimalPassageOfEdge` (via
  intersection and finite fixpoint iteration `passageIter`), minimal passage partitioning, minimal
  passage decomposition of arbitrary passages, and enumeration (`2^k` passages, `B_k` passage
  partitionings, and bounds `n ≤ k ≤ |E|`, including the `E = ∅` boundary case).
- [PassageGraph.lean](Papers/arxiv_1304_1000/PassageGraph.lean) — Sections 4–5: `passageInVerts` (`in`),
  `passageOutVerts` (`out`), `passageIOVerts` (`io`), five-way vertex partition
  (`partitionIsoVerts`, `partitionInVerts`, `partitionOutVerts`, `partitionConnectingVerts`,
  `partitionLocalVerts`) with pairwise disjointness and full vertex cover, `passageGraph`, and
  Section 5 metrics (`avgPassageSize`, `maxPassageSize`, `edgeProbability`, `passageGraphAccuracy`,
  and `acc = 1` characterization).
- [Examples.lean](Papers/arxiv_1304_1000/Examples.lean) — Figures 1–4: concrete verifications on `graphG1` (`9` vertices,
  `12` edges, `5` minimal passages, `32` passages, `52` partitionings, composite passages
  `P₆`, `P₇`, and example partitionings) and `graphG2` (`15` vertices, `20` edges, `8` minimal
  passages, `256` passages, `4140` partitionings, full 5-way vertex classification, and exact
  passage graph adjacency).

## Formalization Notes

None. All definitions, lemmas, theorems, passage-graph constructions, quality metrics, and figure examples (`G₁` and `G₂`) from `arXiv:1304.1000v1` are formalized directly under standard Lean axioms.
