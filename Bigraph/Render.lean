/-
  Reading a bigraph off for drawing.

  `describe G` lists what a picture of `G` must show — its regions, its
  nodes with their controls and parents, its sites, each port's and each
  inner name's link, its edges, its outer names — read from `G.prnt`,
  `G.link` and the enumerations `G.finV`, `G.finE`.  The tutorial page
  draws exactly this and nothing else, so a figure cannot show a bigraph
  other than the one Lean holds.

  Telling two nodes apart uses the decidable equality every `Finite`
  carries (BiCoq's finType).  A figure may also outline a FACTOR of a
  composite: the embeddings below say where a factor's nodes sit, and their
  types admit no other choice, since the factors' node types are arbitrary.
-/
import Bigraph.Notation

namespace Bigraph.Bg

variable {Ctrl Name : Type} {S : Sig Ctrl} [DecidableEq Name]
  {I J K I₁ J₁ I₂ J₂ : Iface Name}

/-! ## Where a factor's nodes sit in a composite -/

section Embed

def compInner (H : Bg S J K) (G : Bg S I J) : G.V → (comp H G).V := Sum.inl
def compOuter (H : Bg S J K) (G : Bg S I J) : H.V → (comp H G).V := Sum.inr
def tensorLeft (G₀ : Bg S I₁ J₁) (G₁ : Bg S I₂ J₂) (hI hJ) :
    G₀.V → (tensor G₀ G₁ hI hJ).V := Sum.inl
def tensorRight (G₀ : Bg S I₁ J₁) (G₁ : Bg S I₂ J₂) (hI hJ) :
    G₁.V → (tensor G₀ G₁ hI hJ).V := Sum.inr
def parLeft (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h) : G₁.V → (par G₁ G₂ h).V := Sum.inl
def parRight (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h) : G₂.V → (par G₁ G₂ h).V := Sum.inr
def mergeLeft (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h) : G₁.V → (mergeProd G₁ G₂ h).V :=
  fun v => .inl (.inl v)
def mergeRight (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h) : G₂.V → (mergeProd G₁ G₂ h).V :=
  fun v => .inl (.inr v)
def nestInner (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (G₂ : Bg S I J) : G₂.V → (nest G₁ G₂).V :=
  Sum.inl
def nestOuter (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (G₂ : Bg S I J) : G₁.V → (nest G₁ G₂).V :=
  fun v => .inr (.inl v)

end Embed

/-! ## The description

Plain data, no strings beyond the controls' and names' own `toString`: the
library says WHAT a picture shows, and the generator (`BigraphDraw.lean`)
writes it out.  Keeping string processing out of the library keeps
`describe` free of `Classical.choice`, which the core string functions use. -/

/-- Where a node or a site sits: inside node `i`, or in region `i`. -/
inductive Pos
  | node (i : Nat)
  | root (i : Nat)

/-- Where a point is linked: edge `i`, or the outer name `y`. -/
inductive Lnk
  | edge (i : Nat)
  | name (y : String)

/-- A node: its control, where it sits, and one link per port. -/
structure NodeD where
  c : String
  p : Pos
  ports : List Lnk

/-- What a picture of a bigraph shows.  Nodes and edges are numbered by the
    enumerations `G.finV`, `G.finE`; sites and regions by their own numbers. -/
structure Picture where
  roots : Nat
  nodes : List NodeD
  sites : List Pos
  inner : List (String × Lnk)
  outer : List String
  edges : Nat
  groups : List (String × List Nat)

/-- What a picture of `G` shows, read off `G.prnt` and `G.link`, with named
    `groups` of nodes. -/
def describe [ToString Ctrl] [ToString Name] (G : Bg S I J)
    (groups : List (String × List G.V) := []) : Picture :=
  letI := G.finV.decEq
  letI := G.finE.decEq
  let vs := G.finV.elems
  let es := G.finE.elems
  let pos : Parent G.V J.width → Pos := fun
    | .inl p => .node (vs.idxOf p)
    | .inr r => .root r.val
  let lnk : G.E ⊕ J.names.Elt → Lnk := fun
    | .inl e => .edge (es.idxOf e)
    | .inr y => .name (toString y.val)
  { roots := J.width
    nodes := vs.map fun v =>
      { c := toString (G.ctrl v), p := pos (G.prnt (.inr v))
        ports := (List.finRange (S.ar (G.ctrl v))).map fun i => lnk (G.link (.inr ⟨v, i⟩)) }
    sites := (List.finRange I.width).map fun s => pos (G.prnt (.inl s))
    inner := I.names.names.attach.map fun ⟨x, h⟩ => (toString x, lnk (G.link (.inl ⟨x, h⟩)))
    outer := J.names.names.map toString
    edges := es.length
    groups := groups.map fun (nm, ns) => (nm, ns.map vs.idxOf) }

end Bigraph.Bg
