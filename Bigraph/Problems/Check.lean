/-
  **Checking that two concrete bigraphs are the same, by certificate.**

  `G ≏ H` is a bijection of nodes and one of edges that preserves
  controls, parents and links.  For the small bigraphs of the problem
  books, the bijections can be found by search and then checked by
  computation.  The search is untrusted: it only proposes a certificate,
  a table of positions in the two node lists and in the two edge lists.
  `check` is a Boolean function that the kernel evaluates. `ofCheck`
  proves it sound: a certificate that passes the check yields a support
  equivalence across the two interfaces, so `same_of_check` gives
  `⟪G⟫ = ⟪H⟫` with no hand-written bijection.  This is rule 4 of the
  repository: build unsafely, verify surely.

  The interfaces need only be the same as sets (`SameIface`), as for
  abstract bigraphs; `IfaceIso.ofMem` carries every site and every name to
  itself.
-/
import Bigraph.Notation
import Meta.Audit

set_option autoImplicit false

namespace Bigraph.Bg.Check

open Bigraph Bg

variable {Ctrl Name : Type} [DecidableEq Ctrl] [DecidableEq Name] {S : Sig Ctrl}

/-! ## Tables of positions -/

/-- The position of `v` in the enumeration of a finite type. -/
def idx {V : Type} (fin : Finite V) (v : V) : Option Nat :=
  letI := fin.decEq
  fin.elems.idxOf? v

/-- A table of positions read as a partial map: the `i`-th element of the
    source goes to the element at position `t[i]` of the target. -/
def tbl {V W : Type} (fV : Finite V) (fW : Finite W) (t : List Nat) (v : V) : Option W := do
  let i ← idx fV v
  let j ← t[i]?
  fW.elems[j]?

/-- **A certificate**: the node and edge tables, both ways. -/
structure Cert where
  nodes : List Nat
  nodesInv : List Nat
  edges : List Nat
  edgesInv : List Nat
deriving Repr

/-! ## The check -/

section Check

variable {I J I' J' : Iface Name} (ι : IfaceIso I I') (κ : IfaceIso J J')
  (G : Bg S I J) (H : Bg S I' J') (c : Cert)

/-- The node map, partial until the check has shown it total. -/
def fV : G.V → Option H.V := tbl G.finV H.finV c.nodes
/-- The inverse node map. -/
def gV : H.V → Option G.V := tbl H.finV G.finV c.nodesInv
/-- The edge map. -/
def fE : G.E → Option H.E := tbl G.finE H.finE c.edges
/-- The inverse edge map. -/
def gE : H.E → Option G.E := tbl H.finE G.finE c.edgesInv

/-- A place, mapped. -/
def placeO : Place I.width G.V → Option (Place I'.width H.V)
  | .inl s => some (.inl (ι.siteTo s))
  | .inr v => (fV G H c v).map .inr

/-- A parent, mapped. -/
def parentO : Parent G.V J.width → Option (Parent H.V J'.width)
  | .inl v => (fV G H c v).map .inl
  | .inr r => some (.inr (κ.siteTo r))

/-- A link, mapped. -/
def linkO : G.E ⊕ J.names.Elt → Option (H.E ⊕ J'.names.Elt)
  | .inl e => (fE G H c e).map .inl
  | .inr y => some (.inr (κ.nameTo y))

/-- The places of `G`: its sites, then its nodes. -/
def places : List (Place I.width G.V) :=
  (List.finRange I.width).map .inl ++ G.finV.elems.map .inr

/-- The port `⟨v, i⟩` of `G` has a counterpart in `H`, and the two are
    linked alike. -/
def portOk (v : G.V) (i : Fin (S.ar (G.ctrl v))) : Bool :=
  letI := H.finE.decEq
  match fV G H c v with
  | none => false
  | some w =>
    if h : i.val < S.ar (H.ctrl w) then
      decide (some (H.link (.inr ⟨w, ⟨i.val, h⟩⟩)) = linkO κ G H c (G.link (.inr ⟨v, i⟩)))
    else false

/-- **The check.**  Totality of the four tables, the two inverse laws on
    nodes and on edges, and the preservation of controls, parents and
    links. -/
def check : Bool :=
  letI := G.finV.decEq; letI := H.finV.decEq; letI := G.finE.decEq; letI := H.finE.decEq
  G.finV.elems.all (fun v => decide ((fV G H c v).bind (gV G H c) = some v))
  && H.finV.elems.all (fun w => decide ((gV G H c w).bind (fV G H c) = some w))
  && G.finE.elems.all (fun e => decide ((fE G H c e).bind (gE G H c) = some e))
  && H.finE.elems.all (fun e => decide ((gE G H c e).bind (fE G H c) = some e))
  && G.finV.elems.all (fun v => decide ((fV G H c v).map H.ctrl = some (G.ctrl v)))
  && (places G).all (fun w => decide ((placeO ι G H c w).map H.prnt = parentO κ G H c (G.prnt w)))
  && I.names.names.attach.all (fun x =>
      decide (some (H.link (.inl (ι.nameTo x))) = linkO κ G H c (G.link (.inl x))))
  && G.finV.elems.all (fun v => (List.finRange (S.ar (G.ctrl v))).all (portOk κ G H c v))

end Check

/-! ## Soundness -/

section Sound

variable {I J I' J' : Iface Name} {ι : IfaceIso I I'} {κ : IfaceIso J J'}
  {G : Bg S I J} {H : Bg S I' J'} {c : Cert}

theorem idx_isSome {V : Type} (fin : Finite V) (v : V) : (idx fin v).isSome := by
  letI := fin.decEq
  unfold idx
  exact List.isSome_idxOf?.mpr (fin.complete v)

theorem bind_some_isSome {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : o.isSome := by
  cases o with
  | none => cases h
  | some _ => rfl

variable (h : check ι κ G H c = true)
include h

set_option hygiene false in
/-- Unpack the check into its eight conjuncts, as `hp`. -/
local macro "unpack" : tactic =>
  `(tactic| (have hp := h; simp only [check, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hp))

theorem fV_isSome (v : G.V) : (fV G H c v).isSome := by
  unpack
  exact bind_some_isSome (hp.1.1.1.1.1.1.1 v (G.finV.complete v))

theorem gV_isSome (w : H.V) : (gV G H c w).isSome := by
  unpack
  exact bind_some_isSome (hp.1.1.1.1.1.1.2 w (H.finV.complete w))

theorem fE_isSome (e : G.E) : (fE G H c e).isSome := by
  unpack
  exact bind_some_isSome (hp.1.1.1.1.1.2 e (G.finE.complete e))

theorem gE_isSome (e : H.E) : (gE G H c e).isSome := by
  unpack
  exact bind_some_isSome (hp.1.1.1.1.2 e (H.finE.complete e))

/-- The node map, total. -/
def nodeTo (v : G.V) : H.V := (fV G H c v).get (fV_isSome h v)
/-- The inverse node map, total. -/
def nodeFrom (w : H.V) : G.V := (gV G H c w).get (gV_isSome h w)
/-- The edge map, total. -/
def edgeTo (e : G.E) : H.E := (fE G H c e).get (fE_isSome h e)
/-- The inverse edge map, total. -/
def edgeFrom (e : H.E) : G.E := (gE G H c e).get (gE_isSome h e)

theorem fV_eq (v : G.V) : fV G H c v = some (nodeTo h v) := (Option.some_get _).symm
theorem gV_eq (w : H.V) : gV G H c w = some (nodeFrom h w) := (Option.some_get _).symm
theorem fE_eq (e : G.E) : fE G H c e = some (edgeTo h e) := (Option.some_get _).symm
theorem gE_eq (e : H.E) : gE G H c e = some (edgeFrom h e) := (Option.some_get _).symm

theorem placeO_eq (w : Place I.width G.V) :
    placeO ι G H c w = some (mapPlaceI ι (nodeTo h) w) := by
  cases w with
  | inl s => rfl
  | inr v => simp only [placeO, fV_eq h v, Option.map_some, mapPlaceI]

theorem parentO_eq (p : Parent G.V J.width) :
    parentO κ G H c p = some (mapParentI κ (nodeTo h) p) := by
  cases p with
  | inl v => simp only [parentO, fV_eq h v, Option.map_some, mapParentI]
  | inr r => rfl

theorem linkO_eq (l : G.E ⊕ J.names.Elt) :
    linkO κ G H c l = some (mapLinkI κ (edgeTo h) l) := by
  cases l with
  | inl e => simp only [linkO, fE_eq h e, Option.map_some, mapLinkI]
  | inr y => rfl

/-- **Soundness**: a certificate that passes the check is a support
    equivalence across the two interface isomorphisms. -/
def ofCheck : SupportEquivI ι κ G H where
  nodeTo := nodeTo h
  nodeFrom := nodeFrom h
  edgeTo := edgeTo h
  edgeFrom := edgeFrom h
  node_left v := by
    unpack
    have := hp.1.1.1.1.1.1.1 v (G.finV.complete v)
    rw [fV_eq h, Option.bind_some, gV_eq h] at this
    exact Option.some.inj this
  node_right w := by
    unpack
    have := hp.1.1.1.1.1.1.2 w (H.finV.complete w)
    rw [gV_eq h, Option.bind_some, fV_eq h] at this
    exact Option.some.inj this
  edge_left e := by
    unpack
    have := hp.1.1.1.1.1.2 e (G.finE.complete e)
    rw [fE_eq h, Option.bind_some, gE_eq h] at this
    exact Option.some.inj this
  edge_right e := by
    unpack
    have := hp.1.1.1.1.2 e (H.finE.complete e)
    rw [gE_eq h, Option.bind_some, fE_eq h] at this
    exact Option.some.inj this
  ctrl_eq v := by
    unpack
    have := hp.1.1.1.2 v (G.finV.complete v)
    rw [fV_eq h, Option.map_some] at this
    exact Option.some.inj this
  prnt_eq w := by
    have hw : w ∈ places G := by
      cases w with
      | inl s => exact List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
      | inr v => exact List.mem_append_right _ (List.mem_map.mpr ⟨v, G.finV.complete v, rfl⟩)
    unpack
    have := hp.1.1.2 w hw
    rw [placeO_eq h, parentO_eq h, Option.map_some] at this
    exact Option.some.inj this
  link_eq p q hpq := by
    cases hpq with
    | name x x' hx =>
      subst hx
      unpack
      have := hp.1.2 x (List.mem_attach _ x)
      rw [linkO_eq h] at this
      exact Option.some.inj this
    | port v w hvw i j hij =>
      unpack
      have := hp.2 v (G.finV.complete v) i (List.mem_finRange i)
      simp only [portOk, fV_eq h v] at this
      split at this
      · rename_i hlt
        letI instE : DecidableEq H.E := H.finE.decEq
        replace this := of_decide_eq_true this
        rw [linkO_eq h] at this
        have hj : (⟨i.val, by rw [← hvw]; exact hlt⟩ : Fin (S.ar (H.ctrl w))) = j := Fin.ext hij
        subst hvw
        subst hj
        exact Option.some.inj this
      · cases this

end Sound


/-! ## The search (untrusted)

It proposes a certificate and nothing depends on its being right: only a
certificate that passes `check` is ever used.  Nodes are matched by
control, by backtracking; edges are then read off the links of matched
points, and any edge left over (an idle one) is paired with any left over. -/

section Search

variable {I J I' J' : Iface Name} (ι : IfaceIso I I') (κ : IfaceIso J J')
  (G : Bg S I J) (H : Bg S I' J')

/-- The position of the first element of `l` satisfying `p`. -/
def firstIdx {α : Type} (p : α → Bool) (l : List α) : Option Nat := l.findIdx? p

/-- Invert a table on `n` positions. -/
def invert (t : List Nat) (n : Nat) : List Nat :=
  (List.range n).map fun j => (t.idxOf? j).getD 0

/-- The edge table forced by a node table: an edge of `G` goes where the
    link of any point on it goes in `H`.  Idle edges are paired up in order. -/
def edgesFor (nodes : List Nat) : List Nat :=
  letI := H.finE.decEq
  let c : Cert := ⟨nodes, invert nodes H.finV.elems.length, [], []⟩
  let fromPoint (e : G.E) : Option Nat :=
    letI := G.finE.decEq
    let viaName := I.names.names.attach.findSome? fun x =>
      match G.link (.inl x) with
      | .inl e' => if e' = e then
          (match H.link (.inl (ι.nameTo x)) with
           | .inl f => H.finE.elems.idxOf? f
           | .inr _ => none) else none
      | .inr _ => none
    let viaPort := G.finV.elems.findSome? fun v =>
      (List.finRange (S.ar (G.ctrl v))).findSome? fun i =>
        match G.link (.inr ⟨v, i⟩) with
        | .inl e' => if e' = e then
            (match fV G H c v with
             | some w => if h : i.val < S.ar (H.ctrl w) then
                 (match H.link (.inr ⟨w, ⟨i.val, h⟩⟩) with
                  | .inl f => H.finE.elems.idxOf? f
                  | .inr _ => none) else none
             | none => none) else none
        | .inr _ => none
    viaName <|> viaPort
  let forced := G.finE.elems.map fromPoint
  let used := forced.filterMap id
  let spare := (List.range H.finE.elems.length).filter (fun j => !used.contains j)
  let rec fill : List (Option Nat) → List Nat → List Nat
    | [], _ => []
    | some j :: rest, sp => j :: fill rest sp
    | none :: rest, j :: sp => j :: fill rest sp
    | none :: rest, [] => 0 :: fill rest []
  fill forced spare

/-- Node tables matching controls, by backtracking. -/
def nodeTables : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, used =>
    let i := G.finV.elems.length - (k + 1)
    match G.finV.elems[i]? with
    | none => []
    | some v =>
      ((List.range H.finV.elems.length).filter fun j =>
          !used.contains j && (match H.finV.elems[j]? with
            | some w => decide (H.ctrl w = G.ctrl v)
            | none => false)).flatMap fun j =>
        (nodeTables k (used ++ [j])).map (j :: ·)

/-- **The search**: the first certificate that passes the check, if any. -/
def findCert : Option Cert :=
  if G.finV.elems.length ≠ H.finV.elems.length || G.finE.elems.length ≠ H.finE.elems.length then none
  else
    (nodeTables G H G.finV.elems.length []).findSome? fun nodes =>
      let edges := edgesFor ι G H nodes
      let c : Cert := ⟨nodes, invert nodes H.finV.elems.length, edges,
        invert edges H.finE.elems.length⟩
      if check ι κ G H c then some c else none

end Search

/-! ## Using it -/

/-- **Two concrete bigraphs whose faces are the same as sets, and whose
    certificate passes the check, are the same abstract bigraph.** -/
theorem same_of_check {I J I' J' : Iface Name} (G : Bg S I J) (H : Bg S I' J')
    (hI : SameIface I I') (hJ : SameIface J J') (c : Cert)
    (h : check (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2) G H c = true) :
    (⟪G⟫ : Abstract S Name) = ⟪H⟫ :=
  Quotient.sound (SetEquiv.toLean (.mk hI hJ ⟨ofCheck h⟩))

/-- The search, with the bigraphs first and the faces' agreement after, so
    that the faces are known when the agreement is elaborated.  A failed
    search gives the empty certificate, which the check refuses. -/
def findCertS {I J I' J' : Iface Name} (G : Bg S I J) (H : Bg S I' J')
    (hI : SameIface I I') (hJ : SameIface J J') : Cert :=
  (findCert (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2) G H).getD ⟨[], [], [], []⟩

/-- **Search and check in one step**: `same_of_search G H (by decide)
    (by decide) (by decide)`.  The kernel runs the search and then the
    check; only the check is trusted, through `same_of_check`. -/
theorem same_of_search {I J I' J' : Iface Name} (G : Bg S I J) (H : Bg S I' J')
    (hI : SameIface I I') (hJ : SameIface J J')
    (h : check (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2) G H
      (findCertS G H hI hJ) = true) :
    (⟪G⟫ : Abstract S Name) = ⟪H⟫ :=
  same_of_check G H hI hJ _ h

/-- **Up to idle edges**: a certificate between the leaned bigraphs
    (`Bg.lean`, idle edges discarded) gives the abstract equation, which is
    exactly what `≎` asks (Definition I.15). -/
theorem same_of_check_lean {I J I' J' : Iface Name} (G : Bg S I J) (H : Bg S I' J')
    (hI : SameIface I I') (hJ : SameIface J J') (c : Cert)
    (h : check (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2) G.lean H.lean c = true) :
    (⟪G⟫ : Abstract S Name) = ⟪H⟫ :=
  Quotient.sound (show LeanSetEquiv ⟨I, J, G⟩ ⟨I', J', H⟩ from .mk hI hJ ⟨ofCheck h⟩)

/-- Search and check up to idle edges, in one step. -/
theorem same_of_search_lean {I J I' J' : Iface Name} (G : Bg S I J) (H : Bg S I' J')
    (hI : SameIface I I') (hJ : SameIface J J')
    (h : check (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2) G.lean H.lean
      (findCertS G.lean H.lean hI hJ) = true) :
    (⟪G⟫ : Abstract S Name) = ⟪H⟫ :=
  same_of_check_lean G H hI hJ _ h

end Bigraph.Bg.Check
