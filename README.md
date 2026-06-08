# CausalAnalysis

A Lean 4 / Mathlib library for causal analysis, following Glymour, Zhang, and
Spirtes (2019), *Review of Causal Discovery Methods Based on Graphical Models*.

## Contents

- `CausalAnalysis/definitions.lean` — the definition of a directed graphical
  causal model (DGCM): a vertex set of random variables, a directed-edge
  relation with a causal interpretation, and a joint distribution.
- `CausalAnalysis/PC.lean` — a computable implementation of the PC algorithm
  (Spirtes–Glymour–Scheines 2001) for causal discovery. Given a finite vertex
  set and a conditional-independence oracle, `PC.run` returns a CPDAG via the
  three standard phases: skeleton pruning, v-structure orientation, and
  Meek-rule propagation. The file also contains the structural theorems listed
  below.
- `CausalAnalysis/Examples.lean` — concrete sanity checks on small graphs,
  each discharged by kernel `decide`. Covers chain/fork (CI-equivalent,
  undirected output), collider (v-structure orientation), and a 4-vertex DAG
  that exercises Meek's rule 1.

## Verified properties

Structural theorems about `PC.run`, proved in `PC.lean`:

- **Termination of `propagate`** (`propagate_fixed`): the output of phase 3
  is a fixed point of `meekRound`. The fuel `G.edges.card` is enough — each
  non-trivial Meek round strictly decreases `edges.card`.
- **Skeleton invariance under `propagate`** (`propagate_adj_iff`): for
  distinct `a`, `b`, `(propagate G).Adj a b ↔ G.Adj a b`. Phase 3 only
  converts undirected edges to directed ones; it never changes which pairs
  are adjacent.
- **Adjacency-monotonicity of `orientVStructures`**
  (`orientVStructures_adj_of_adj`): phase 2 only erases edges, so adjacency
  can only narrow. The reverse implication can fail under an inconsistent
  oracle and is left unproved.
- **Architectural skeleton invariance** (`run_adj_skeletonPhase`): every
  adjacency in `PC.run`'s output was already present after the skeleton
  phase. The skeleton phase determines adjacency; phases 2 and 3 only
  orient.

Soundness and completeness of `PC.run` against the true Markov equivalence
class are not yet proved — these require building out d-separation, the
Markov property, and faithfulness in `definitions.lean`.

## Building

Requires the Lean toolchain pinned in `lean-toolchain` (currently
`leanprover/lean4:v4.30.0-rc2`) and Mathlib `v4.30.0-rc2`. To check all
proofs and the concrete examples:

```
lake build CausalAnalysis.PC CausalAnalysis.Examples
```
