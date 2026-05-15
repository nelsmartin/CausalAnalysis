import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Sublists

/-!
# The PC Algorithm

A computable implementation of the PC algorithm for causal discovery
(Spirtes, Glymour, Scheines 2001), following Glymour, Zhang, and
Spirtes (2019, §3.1).

Given a finite set of variables and a conditional independence oracle, the PC
algorithm returns a CPDAG (Completed Partially Directed Acyclic Graph). Under
the Causal Markov and Faithfulness assumptions and with a correct oracle, the
output identifies the true Markov equivalence class of the data-generating DAG.

## Representation

To stay fully computable, we use a `List V` for the vertex set (which provides
a canonical iteration order) and a `Finset (V × V)` for edges (for fast
membership tests). The list is expected to have no duplicates.

For an ordered pair of vertices `a`, `b`:

* both `(a, b)` and `(b, a)` in `edges`  ⇒  an **undirected** edge `a — b`;
* `(a, b)` in `edges`, `(b, a)` not       ⇒  the **directed** edge `a → b`;
* neither in `edges`                      ⇒  no edge between `a` and `b`.

## Phases

1. **Skeleton** (`PC.skeletonPhase`): starting from the complete undirected
   graph, remove `a — b` whenever some subset `S` of the current neighbours of
   `a` (or `b`) makes `a ⊥⊥ b ∣ S` according to the oracle.
2. **V-structures** (`PC.orientVStructures`): orient every unshielded triple
   `a — b — c` (with `a`, `c` non-adjacent) as the collider `a → b ← c`,
   provided `b` is not in the recorded separating set of `a, c`.
3. **Orientation propagation** (`PC.propagate`): apply Meek's four rules
   until fixed point.
-/

namespace CausalAnalysis

universe u

/-- A conditional-independence oracle: `ci a b S` is `true` exactly when
`a ⊥⊥ b ∣ S` according to the underlying distribution. -/
abbrev CIOracle (V : Type u) := V → V → Finset V → Bool

/-- A partially directed graph used during the PC algorithm. -/
@[ext] structure CPDAG (V : Type u) where
  /-- The vertex set, as a list (canonical iteration order). -/
  vertices : List V
  /-- The edge set, as a finset of ordered pairs. See the module docstring
  for the encoding of directed vs. undirected edges. -/
  edges : Finset (V × V)

namespace CPDAG

variable {V : Type u} [DecidableEq V]

/-- Adjacency: there is some edge between `a` and `b`. -/
def Adj (G : CPDAG V) (a b : V) : Prop :=
  (a, b) ∈ G.edges ∨ (b, a) ∈ G.edges

instance (G : CPDAG V) (a b : V) : Decidable (G.Adj a b) :=
  inferInstanceAs (Decidable ((a, b) ∈ G.edges ∨ (b, a) ∈ G.edges))

/-- `a — b` is an undirected edge. -/
def IsUndirected (G : CPDAG V) (a b : V) : Prop :=
  (a, b) ∈ G.edges ∧ (b, a) ∈ G.edges

instance (G : CPDAG V) (a b : V) : Decidable (G.IsUndirected a b) :=
  inferInstanceAs (Decidable ((a, b) ∈ G.edges ∧ (b, a) ∈ G.edges))

/-- `a → b` is a directed edge. -/
def IsDirected (G : CPDAG V) (a b : V) : Prop :=
  (a, b) ∈ G.edges ∧ (b, a) ∉ G.edges

instance (G : CPDAG V) (a b : V) : Decidable (G.IsDirected a b) :=
  inferInstanceAs (Decidable ((a, b) ∈ G.edges ∧ (b, a) ∉ G.edges))

/-- The neighbours of `v` (vertices adjacent to `v`), in vertex-list order. -/
def neighbors (G : CPDAG V) (v : V) : List V :=
  G.vertices.filter (fun u => decide (u ≠ v ∧ G.Adj v u))

/-- Drop every edge between `a` and `b`. -/
def eraseEdge (G : CPDAG V) (a b : V) : CPDAG V :=
  { G with edges := (G.edges.erase (a, b)).erase (b, a) }

/-- Orient the edge between `a` and `b` as `a → b` by deleting the arrowhead
at `a` (i.e. removing `(b, a)` from the edge set). -/
def orient (G : CPDAG V) (a b : V) : CPDAG V :=
  { G with edges := G.edges.erase (b, a) }

/-- The complete undirected graph on `vs`. -/
def complete (vs : List V) : CPDAG V where
  vertices := vs
  edges := ((vs.product vs).filter (fun p => decide (p.1 ≠ p.2))).toFinset

end CPDAG

/-- A separating set: for an unordered pair of vertices, the conditioning set
that witnessed their conditional independence during the skeleton phase. -/
abbrev SepSet (V : Type u) := V → V → Option (Finset V)

namespace PC

variable {V : Type u} [DecidableEq V]

/-- Record `S` as the separating set for the unordered pair `{a, b}`. -/
def recordSep (sep : SepSet V) (a b : V) (S : Finset V) : SepSet V :=
  fun x y =>
    if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then some S else sep x y

/-! ### Phase 1: skeleton -/

/-- Search `pool` for a sublist of length exactly `d` that conditions away the
dependence between `a` and `b`. The returned `Finset` is the conditioning set
on which the oracle declared `a ⊥⊥ b`. -/
def findSeparator (ci : CIOracle V) (a b : V) (pool : List V) (d : ℕ) :
    Option (Finset V) :=
  ((pool.sublistsLen d).find? (fun S => ci a b S.toFinset)).map List.toFinset

/-- Try to delete the edge `a — b` at conditioning-set size `d`, considering
subsets of the neighbours of `a` first and then of `b`. -/
def trySeparate (ci : CIOracle V) (d : ℕ) (a b : V)
    (G : CPDAG V) (sep : SepSet V) : CPDAG V × SepSet V :=
  if G.Adj a b then
    let poolA := (G.neighbors a).filter (fun u => decide (u ≠ b))
    match findSeparator ci a b poolA d with
    | some S => (G.eraseEdge a b, recordSep sep a b S)
    | none =>
      let poolB := (G.neighbors b).filter (fun u => decide (u ≠ a))
      match findSeparator ci a b poolB d with
      | some S => (G.eraseEdge a b, recordSep sep a b S)
      | none => (G, sep)
  else (G, sep)

/-- One sweep through every ordered pair of vertices, attempting to remove
each adjacent pair at conditioning-set size `d`. -/
def skeletonPass (ci : CIOracle V) (d : ℕ) (G : CPDAG V) (sep : SepSet V) :
    CPDAG V × SepSet V :=
  (G.vertices.product G.vertices).foldl
    (fun st p => trySeparate ci d p.1 p.2 st.1 st.2)
    (G, sep)

/-- The skeleton phase: iterate `skeletonPass` for depths
`0, 1, …, maxDepth - 1`, starting from an empty separating-set map. -/
def skeletonPhase (ci : CIOracle V) (maxDepth : ℕ) (G : CPDAG V) :
    CPDAG V × SepSet V :=
  (List.range maxDepth).foldl
    (fun st d => skeletonPass ci d st.1 st.2)
    (G, fun _ _ => none)

/-! ### Phase 2: orient v-structures -/

/-- Is `v` in the recorded separating set of `a` and `b`? -/
def inSepSet (sep : SepSet V) (a b v : V) : Bool :=
  match sep a b with
  | none => false
  | some S => decide (v ∈ S)

/-- Orient every unshielded collider `a → b ← c`: for each pair of
non-adjacent neighbours `a, c` of `b`, if `b` is not in the recorded
separating set of `a, c`, orient both edges towards `b`. -/
def orientVStructures (G₀ : CPDAG V) (sep : SepSet V) : CPDAG V :=
  G₀.vertices.foldl (fun G b =>
    let nbs := G.neighbors b
    nbs.foldl (fun G a =>
      nbs.foldl (fun G c =>
        if a ≠ c ∧ ¬ G.Adj a c ∧ inSepSet sep a c b = false then
          (G.orient a b).orient c b
        else G) G) G) G₀

/-! ### Phase 3: Meek's orientation rules -/

/-- Meek's rule 1 (no new v-structure): for every `a → b — c` with `a` not
adjacent to `c`, orient `b → c`. -/
def applyMeek1 (G₀ : CPDAG V) : CPDAG V :=
  G₀.vertices.foldl (fun G a =>
    G₀.vertices.foldl (fun G b =>
      if G.IsDirected a b then
        G₀.vertices.foldl (fun G c =>
          if c ≠ a ∧ c ≠ b ∧ G.IsUndirected b c ∧ ¬ G.Adj a c then
            G.orient b c
          else G) G
      else G) G) G₀

/-- Meek's rule 2 (no new directed cycle): for every `a → b → c` with
`a — c`, orient `a → c`. -/
def applyMeek2 (G₀ : CPDAG V) : CPDAG V :=
  G₀.vertices.foldl (fun G a =>
    G₀.vertices.foldl (fun G b =>
      if G.IsDirected a b then
        G₀.vertices.foldl (fun G c =>
          if G.IsDirected b c ∧ G.IsUndirected a c then
            G.orient a c
          else G) G
      else G) G) G₀

/-- Meek's rule 3: for `a — b` and two non-adjacent vertices `c, d` with
`a — c`, `a — d`, `c → b`, `d → b`, orient `a → b`. -/
def applyMeek3 (G₀ : CPDAG V) : CPDAG V :=
  G₀.vertices.foldl (fun G a =>
    G₀.vertices.foldl (fun G b =>
      if G.IsUndirected a b then
        let nbs := G.neighbors a
        let trigger : Bool :=
          nbs.any fun c =>
            nbs.any fun d => decide
              (c ≠ d ∧ G.IsUndirected a c ∧ G.IsUndirected a d
                ∧ G.IsDirected c b ∧ G.IsDirected d b ∧ ¬ G.Adj c d)
        if trigger then G.orient a b else G
      else G) G) G₀

/-- Meek's rule 4: for `a — b`, `a — c`, `c → d`, `d → b` with `c` adjacent
to `b` and `a` not adjacent to `d`, orient `a → b`. -/
def applyMeek4 (G₀ : CPDAG V) : CPDAG V :=
  G₀.vertices.foldl (fun G a =>
    G₀.vertices.foldl (fun G b =>
      if G.IsUndirected a b then
        let nbs := G.neighbors a
        let trigger : Bool :=
          nbs.any fun c =>
            G₀.vertices.any fun d => decide
              (c ≠ d ∧ d ≠ a ∧ d ≠ b ∧ G.IsUndirected a c
                ∧ G.Adj c b ∧ G.IsDirected c d ∧ G.IsDirected d b
                ∧ ¬ G.Adj a d)
        if trigger then G.orient a b else G
      else G) G) G₀

/-- A single round of Meek's four rules. -/
def meekRound (G : CPDAG V) : CPDAG V :=
  applyMeek4 (applyMeek3 (applyMeek2 (applyMeek1 G)))

/-- Inner loop for `propagate`: structurally recursive on a `Nat` fuel
parameter. Each non-trivial round of Meek's rules removes at least one
arrowhead, so `G.edges.card` rounds always suffice. -/
def propagateAux : ℕ → CPDAG V → CPDAG V
  | 0,     G => G
  | n + 1, G =>
    let G' := meekRound G
    if G'.edges = G.edges then G else propagateAux n G'

/-- Orientation-propagation phase: apply Meek's rules until fixed point. -/
def propagate (G : CPDAG V) : CPDAG V :=
  propagateAux G.edges.card G

/-! ### The PC algorithm -/

/-- The PC algorithm of Spirtes, Glymour, and Scheines (2001).

Given a vertex list `vertices` and a conditional-independence oracle `ci`,
return the CPDAG obtained by:

1. `skeletonPhase` — pruning the complete undirected graph via CI tests at
   conditioning-set sizes `0, 1, …, |vertices| - 1`;
2. `orientVStructures` — orienting unshielded colliders;
3. `propagate` — propagating orientations using Meek's four rules.

Under the Causal Markov and Faithfulness assumptions with a correct oracle,
the output is the CPDAG of the true Markov equivalence class. -/
def run (vertices : List V) (ci : CIOracle V) : CPDAG V :=
  let (G₁, sep) := skeletonPhase ci vertices.length (CPDAG.complete vertices)
  let G₂ := orientVStructures G₁ sep
  propagate G₂

end PC

end CausalAnalysis
