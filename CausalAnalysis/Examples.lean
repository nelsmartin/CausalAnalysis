import CausalAnalysis.PC

/-!
# Concrete sanity checks for `PC.run`

The three canonical 3-vertex graphs from Glymour–Zhang–Spirtes §3.1,
exercising the parts of PC that the structural theorems in `PC.lean` do
not catch (correctness of the skeleton CI tests and of the v-structure
orientation rule):

* **Chain `0 → 1 → 2`** and **fork `0 ← 1 → 2`** share the CI signature
  `0 ⊥⊥ 2 ∣ {1}`, so PC cannot distinguish them; the expected output is
  the undirected path `0 — 1 — 2`.
* **Collider `0 → 1 ← 2`** has CI signature `0 ⊥⊥ 2 ∣ ∅` (and *not*
  given `{1}` — conditioning on a collider opens the path); the expected
  output orients the v-structure as `0 → 1 ← 2`.

Each test is discharged by `native_decide`.
-/

open CausalAnalysis CausalAnalysis.PC

namespace CausalAnalysis.PC.Examples

/-- Vertex list for our 3-vertex examples. -/
def vs : List (Fin 3) := [0, 1, 2]

/-- Oracle for the chain `0 → 1 → 2` (or equivalently the fork
`0 ← 1 → 2`): the only conditional independence is `0 ⊥⊥ 2 ∣ {1}`. -/
def chainOracle : CIOracle (Fin 3) := fun a b S =>
  decide (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ S = ({1} : Finset (Fin 3)))

/-- Oracle for the collider `0 → 1 ← 2`: the only conditional independence
is the marginal `0 ⊥⊥ 2 ∣ ∅`. -/
def colliderOracle : CIOracle (Fin 3) := fun a b S =>
  decide (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ S = (∅ : Finset (Fin 3)))

/-- Chain / fork: PC produces the undirected path `0 — 1 — 2`. -/
example : (run vs chainOracle).edges =
    ({(0, 1), (1, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) := by
  decide

/-- Collider: PC orients the v-structure `0 → 1 ← 2`. -/
example : (run vs colliderOracle).edges =
    ({(0, 1), (2, 1)} : Finset (Fin 3 × Fin 3)) := by
  decide

/-- Sanity: the vertex list is preserved through all three phases. -/
example : (run vs chainOracle).vertices = vs := by decide
example : (run vs colliderOracle).vertices = vs := by decide

/-! ### Meek-rule firing: 4-vertex example

True DAG `0 → 2 ← 1, 2 → 3`. The collider at `2` forces the v-structure
phase to orient `0 → 2` and `1 → 2`, leaving `2 — 3` undirected. Then
Meek's rule 1 sees `0 → 2 — 3` with `0 ⊥ 3` and orients `2 → 3`. -/

def vs4 : List (Fin 4) := [0, 1, 2, 3]

/-- Oracle for `0 → 2 ← 1, 2 → 3`. CI signature:

* `0 ⊥⊥ 1 ∣ S` iff `2 ∉ S ∧ 3 ∉ S` (collider at 2 with descendant 3);
* `0 ⊥⊥ 3 ∣ S` iff `2 ∈ S` (path `0 → 2 → 3` blocked by 2);
* `1 ⊥⊥ 3 ∣ S` iff `2 ∈ S` (path `1 → 2 → 3` blocked by 2);
* all other pairs are dependent under every conditioning. -/
def meek1Oracle : CIOracle (Fin 4) := fun a b S =>
  decide (
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
      (2 : Fin 4) ∉ S ∧ (3 : Fin 4) ∉ S) ∨
    (((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ (2 : Fin 4) ∈ S) ∨
    (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ (2 : Fin 4) ∈ S))

/-- Meek-1 fires: PC recovers the true DAG `0 → 2, 1 → 2, 2 → 3`. -/
example : (run vs4 meek1Oracle).edges =
    ({(0, 2), (1, 2), (2, 3)} : Finset (Fin 4 × Fin 4)) := by
  decide

example : (run vs4 meek1Oracle).vertices = vs4 := by decide

end CausalAnalysis.PC.Examples
