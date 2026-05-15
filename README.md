# CausalAnalysis

A Lean 4 / Mathlib library for causal analysis, following Glymour, Zhang, and
Spirtes (2019), *Review of Causal Discovery Methods Based on Graphical Models*.

## Contents

- `CausalAnalysis/definitions.lean` — the definition of a directed graphical
  causal model (DGCM): a vertex set of random variables, a directed-edge
  relation with a causal interpretation, and a joint distribution.
- `CausalAnalysis/PC.lean` — a computable implementation of the PC algorithm
  (Spirtes–Glymour–Scheines 2001) for causal discovery. Given a finite vertex
  set and a conditional-independence oracle, `PC.run` returns the CPDAG of the
  Markov equivalence class via the three standard phases: skeleton pruning,
  v-structure orientation, and Meek-rule propagation.

## Building

Requires the Lean toolchain pinned in `lean-toolchain` (currently
`leanprover/lean4:v4.30.0-rc2`) and Mathlib `v4.30.0-rc2`.

```
lake build
```
