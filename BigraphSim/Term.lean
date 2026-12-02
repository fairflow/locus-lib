/-
  **A tree notation for bigraph data.**

  Writing a `BD` by hand means numbering nodes and edges.  A `Tm` is a tree
  instead: a node has a control, the NAMES of its ports' links, and its
  children; a site has its index.  `compile` numbers everything: a link name
  listed as an outer name becomes that outer name, every other link name
  becomes an edge shared by all its occurrences.

  Untrusted, like every producer here: what it builds is a `BD`, and
  `BD.check` decides whether it is a good bigraph.
-/
import BigraphSim.History

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

/-- **A term**: a node (control, link names of its ports, children) or a
    site. -/
inductive Tm (Ctrl : Type) where
  | node (c : Ctrl) (links : List String) (kids : List (Tm Ctrl))
  | site (i : Nat)

namespace Tm

variable {Ctrl : Type}

/-- What the walk collects: the nodes in order, and the sites. -/
structure Acc (Ctrl : Type) where
  nodes : List (Ctrl × Par × List String)
  sites : List (Nat × Par)

mutual
/-- Number a term under the parent `par`. -/
def go (par : Par) : Tm Ctrl → Acc Ctrl → Acc Ctrl
  | .node c ls kids, acc =>
      goList (.node acc.nodes.length) kids ⟨acc.nodes ++ [(c, par, ls)], acc.sites⟩
  | .site i, acc => ⟨acc.nodes, acc.sites ++ [(i, par)]⟩
/-- Number a list of terms under the parent `par`. -/
def goList (par : Par) : List (Tm Ctrl) → Acc Ctrl → Acc Ctrl
  | [], acc => acc
  | t :: ts, acc => goList par ts (go par t acc)
end

/-- Number the regions, root `r` holding the `r`th list. -/
def goRoots : Nat → List (List (Tm Ctrl)) → Acc Ctrl → Acc Ctrl
  | _, [], acc => acc
  | r, ts :: rest, acc => goRoots (r + 1) rest (goList (.root r) ts acc)

/-- Look a name up. -/
def lookS (l : List (String × Nat)) (s : String) : Option Nat :=
  (l.find? (·.1 == s)).map (·.2)

/-- **Compile** regions to data.  `outer` names the outer names (link name,
    number); every other link name is an edge.

    UNBRIDGED.  An untrusted producer of a description.  Rule docstrings
    picture its output with the algebra's symbols (`K.(…)`, `∣`, `∥`,
    `□ᵢ`); those are informal pictures.  No theorem says a compiled tree is
    the library's nesting, merge product or parallel product of anything;
    what is proved of a rule is about its data (`BD.ctrls_compile`). -/
def compile (outer : List (String × Nat)) (roots : List (List (Tm Ctrl))) : BD Ctrl :=
  let acc := goRoots 0 roots ⟨[], []⟩
  let n := acc.nodes.length
  let edgeNames := ((acc.nodes.flatMap (·.2.2)).filter fun s => (lookS outer s).isNone).eraseDups
  let lk : String → Lk := fun s => match lookS outer s with
    | some y => .name y
    | none => .edge (n + edgeNames.idxOf s)
  let sites := (List.range acc.sites.length).map fun i =>
    ((acc.sites.find? (·.1 == i)).map (·.2)).getD (.root 0)
  ⟨roots.length, sites,
    acc.nodes.map (fun x => .node x.1 x.2.1 (x.2.2.map lk)) ++ edgeNames.map (fun _ => .edge),
    [], outer.map (·.2)⟩

end Tm

end BigraphSim
