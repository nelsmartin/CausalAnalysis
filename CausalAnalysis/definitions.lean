import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Directed Graphical Causal Models

Formalization of the definition of a directed graphical causal model (DGCM),
following Glymour, Zhang, and Spirtes (2019), *Review of Causal Discovery
Methods Based on Graphical Models*, Frontiers in Genetics 10:524.

The paper describes a DGCM (§2) as having three components: a set of variables
regarded as random variables; a set of directed edges between pairs of
variables, each carrying a causal interpretation; and a joint probability
distribution over the values of the variables.
-/

open MeasureTheory

universe u v

/-- A **directed graphical causal model** (DGCM) over a vertex set `V`, where
each variable `v : V` takes values in the measurable space `α v`.

A DGCM bundles three pieces of data, matching the three components in
Glymour–Zhang–Spirtes (2019, §2):

1. A vertex set `V` of variables, regarded as random variables (recorded via
   the measurable spaces `α v`).
2. A relation `edge : V → V → Prop` of directed edges. The causal reading of
   `edge v w` is that holding every other variable fixed while `v` is
   exogenously varied changes the distribution of `w` — i.e. `v` is a *direct
   cause* of `w`.
3. A joint probability distribution `jointDist` over the values of all
   variables.

Additional properties discussed in the paper — acyclicity, the Causal Markov
condition (every variable is independent of its non-descendants conditional on
its parents), and Causal Faithfulness — are not built into the definition;
they are stated as separate assumptions about a `DGCM`. -/
structure DGCM (V : Type u) (α : V → Type v) [∀ v, MeasurableSpace (α v)] where
  /-- `edge v w` records a directed edge `v ⟶ w`, interpreted causally:
  `v` is a direct cause of `w`. -/
  edge : V → V → Prop
  /-- The joint probability distribution over the values of all variables. -/
  jointDist : ProbabilityMeasure (∀ v, α v)

