/-
  **From concrete pure bigraphs to the library's abstract bigraphs**
  (TR-580 Def 9.12).  The link-graph
  extension of `Bridge.lean`.

  A concrete bigraph `A : I → J` (`Big.lean`: nodes and edges drawn from one
  supply) gives a bigraph of the library (`Bigraph/Basic.lean`: nodes and
  edges types of their own), `A.toBg`: its nodes are the members of the
  supply below the bound that have a control, its edges those that are
  edges, its interfaces the faces with their names listed in increasing
  order.  Its class `⟦A⟧ = A.abs` in the library's abstract bigraphs
  (`Abstract.lean`, packed bigraphs up to ≎) is TR-580's quotient map:

  * `abs_comp` — `⟦·⟧` preserves composition, and `abs_comp_face` — an
    abstract composite of two images is defined only when the faces match;
  * `abs_face` — the faces are determined by the class;
  * `abs_eq_iff` — **the kernel of `⟦·⟧` is lean-support equivalence**:
    `⟦A⟧ = ⟦B⟧ ↔ A ≎ B`;
  * `abs_surj` — every abstract bigraph over `Nat` names is a class.

  So the library's `Abstract S Nat` is exactly the quotient of concrete
  bigraphs by ≎.

  Every equation between library data is read back in `Nat` (`ptOf`,
  `lkOf`, `PlaceGraph.mapParent val`), where it is an equation about the
  concrete bigraph; `Numbering` packages the conditions under which a library
  bigraph is support equivalent to `A.toBg`, and each theorem builds one.
-/
import Bigraph.Concrete.Bridge
import Bigraph.Concrete.BigLean
import Bigraph.Abstract

set_option autoImplicit false

namespace Bigraph.Concrete

open Bg (Abstract)

/-! ## Interfaces -/

/-- `range' s n` is strictly increasing. -/
theorem pairwise_range' : ∀ (s n : Nat), (List.range' s n).Pairwise (fun a b => a < b)
  | _, 0 => .nil
  | s, n + 1 => by
      refine .cons (fun a ha => ?_) (pairwise_range' (s + 1) n)
      exact le_of_mem_range' (s + 1) n ha
where
  /-- Every member of `range' s n` is at least `s`. -/
  le_of_mem_range' : ∀ (s n : Nat) {a : Nat}, a ∈ List.range' s n → s ≤ a
    | _, 0, _, h => nomatch h
    | s, n + 1, a, h => by
        cases h with
        | head => exact Nat.le_refl s
        | tail _ h' => exact Nat.le_of_succ_le (le_of_mem_range' (s + 1) n h')

/-- `range n` has no duplicates. -/
theorem nodup_range_cf (n : Nat) : (List.range n).Nodup := by
  rw [List.range_eq_range']
  exact (pairwise_range' 0 n).imp Nat.ne_of_lt

namespace NSet

/-- The members of `X`, listed in increasing order. -/
def list (X : NSet) : List Nat := (List.range X.bound).filter X.mem

/-- A member is listed. -/
theorem mem_list {X : NSet} {x : Nat} : x ∈ X.list ↔ X.mem x = true := by
  unfold list
  rw [List.mem_filter, List.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_of_not_le (fun hle => by
    rw [X.bound_spec x hle] at h; exact nomatch h), h⟩⟩

/-- The list has no duplicates. -/
theorem nodup_list (X : NSet) : X.list.Nodup :=
  List.Nodup.sublist List.filter_sublist (nodup_range_cf X.bound)

/-- `X` as a library name set. -/
def toNameSet (X : NSet) : NameSet Nat := ⟨X.list, X.nodup_list⟩

end NSet

/-- Two booleans that are `true` together are equal. -/
theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact h.mpr rfl
  · exact (h.mp rfl).symm
  · rfl

/-- **The library interface of a face**: its names listed in increasing order. -/
def Face.toIface (I : Face) : Iface Nat := ⟨I.width, I.names.toNameSet⟩

/-- A name of the library interface is a name of the face. -/
theorem Face.mem_toIface {I : Face} {x : Nat} : x ∈ I.toIface.names.names ↔ I.names.mem x = true :=
  NSet.mem_list

/-- **`toIface` is canonical**: faces whose interfaces are the same as sets
    are equal. -/
theorem Face.eq_of_same {I I' : Face} (h : Bg.SameIface I.toIface I'.toIface) : I = I' := by
  have hn : I.names = I'.names := NSet.ext (funext fun x => bool_eq_of_iff
    (Face.mem_toIface.symm.trans ((h.2 x).trans Face.mem_toIface)))
  have hw : I.width = I'.width := h.1
  cases I; cases I'
  cases hn; cases hw
  rfl

/-! ## The library bigraph of a concrete bigraph -/

/-- A library link, read in `Nat` along a numbering `ev` of its edges. -/
def lkOf {E : Type} {Y : NameSet Nat} (ev : E → Nat) : E ⊕ Y.Elt → Lk
  | .inl e => .edge (ev e)
  | .inr y => .name y.val

/-- `lkOf` is injective along an injective numbering. -/
theorem lkOf_inj {E : Type} {Y : NameSet Nat} {ev : E → Nat} (hev : ∀ a b, ev a = ev b → a = b) :
    ∀ {r r' : E ⊕ Y.Elt}, lkOf ev r = lkOf ev r' → r = r'
  | .inl a, .inl b, h => congrArg Sum.inl (hev a b (Lk.edge.inj h))
  | .inl _, .inr _, h => nomatch h
  | .inr _, .inl _, h => nomatch h
  | .inr _, .inr _, h => congrArg Sum.inr (Subtype.ext (Lk.name.inj h))

/-- `lkOf` reads only the numbers of the edges. -/
theorem lkOf_congr {E : Type} {Y : NameSet Nat} {ev ev' : E → Nat} (h : ∀ e, ev e = ev' e)
    (r : E ⊕ Y.Elt) : lkOf ev r = lkOf ev' r := by
  cases r with
  | inl e => exact congrArg Lk.edge (h e)
  | inr _ => rfl

/-- `lkOf` after `mapLink`. -/
theorem lkOf_mapLink {E F : Type} {Y : NameSet Nat} (ev : F → Nat) (g : E → F) (r : E ⊕ Y.Elt) :
    lkOf ev (Bg.mapLink g r) = lkOf (fun e => ev (g e)) r := by
  cases r <;> rfl

/-- `lkOf` after `mapLinkI` along `ofMem`, which keeps every name. -/
theorem lkOf_mapLinkI {E F : Type} {J J' : Iface Nat} (hw : J.width = J'.width)
    (hn : ∀ a, a ∈ J.names.names ↔ a ∈ J'.names.names) (ev : F → Nat) (g : E → F)
    (r : E ⊕ J.names.Elt) :
    lkOf ev (Bg.mapLinkI (Bg.IfaceIso.ofMem hw hn) g r) = lkOf (fun e => ev (g e)) r := by
  cases r <;> rfl

namespace Big

variable {Ctrl : Type} {S : Sig Ctrl} {I J : Face}

/-- The edges of `A`, as a type. -/
abbrev Edge (A : Big S I J) : Type := {e : Fin A.L.bound // A.L.edge e.val = true}

/-- Two edges with the same number are equal. -/
theorem edge_ext (A : Big S I J) {x y : A.Edge} (h : x.1.val = y.1.val) : x = y :=
  Subtype.ext (Fin.ext h)

/-- An edge, read as a member of `Edge`. -/
def edgeOf (A : Big S I J) (e : Nat) (h : A.L.edge e = true) : A.Edge :=
  ⟨⟨e, A.L.lt_bound_of_edge h⟩, h⟩

/-- A node, read as a member of `Node`, from its control in the link graph. -/
def nodeOf (A : Big S I J) (u : Nat) (h : (A.L.ctrl u).isSome = true) : A.P.Node :=
  A.P.node u (by rw [A.ctrl_eq]; exact Option.isSome_iff_ne_none.mp h)

/-- The control of a node, read in the link graph. -/
theorem ctrl_val (A : Big S I J) (x : A.P.Node) :
    A.L.ctrl x.1.val = some (A.P.toPlace.ctrl x) := by
  rw [← A.ctrl_eq]; exact (Option.some_get x.2).symm

/-- A node of `A` is a node of its link graph. -/
theorem node_isSome (A : Big S I J) (x : A.P.Node) : (A.L.ctrl x.1.val).isSome = true := by
  rw [A.ctrl_val x]; rfl

/-- A link of `A`, read as a link of the library. -/
def toLk (A : Big S I J) : (l : Lk) → (∃ p, A.L.link p = some l) → A.Edge ⊕ J.toIface.names.Elt
  | .edge e, h => .inl (A.edgeOf e (h.elim fun p hp => A.L.cod_edge p e hp))
  | .name y, h => .inr ⟨y, Face.mem_toIface.mpr (h.elim fun p hp => A.L.cod_name p y hp)⟩

/-- `toLk`, read back in `Nat`. -/
theorem toLk_val (A : Big S I J) (l : Lk) (h : ∃ p, A.L.link p = some l) :
    lkOf (fun e : A.Edge => e.1.val) (A.toLk l h) = l := by
  cases l <;> rfl

/-- The link of a linked point, read as a link of the library. -/
def readLk (A : Big S I J) (p : Pt) (h : (A.L.link p).isSome = true) :
    A.Edge ⊕ J.toIface.names.Elt :=
  match hl : A.L.link p with
  | some l => A.toLk l ⟨p, hl⟩
  | none => (Bool.false_ne_true (by rw [hl] at h; exact h)).elim

/-- `readLk`, read back in `Nat`, is the link. -/
theorem readLk_val (A : Big S I J) (p : Pt) (h : (A.L.link p).isSome = true) :
    some (lkOf (fun e : A.Edge => e.1.val) (A.readLk p h)) = A.L.link p := by
  unfold readLk
  split
  · next l hl => rw [toLk_val]; exact hl.symm
  · next hl => exact (Bool.false_ne_true (by rw [hl] at h; exact h)).elim

/-- A point of the library bigraph of `A`, read in `Nat`. -/
def ptOf (A : Big S I J) : I.toIface.names.Elt ⊕ Port S A.P.Node A.P.toPlace.ctrl → Pt
  | .inl x => .name x.val
  | .inr ⟨v, i⟩ => .port v.1.val i.val

/-- Every point of the library bigraph is linked. -/
theorem ptOf_isSome (A : Big S I J) :
    ∀ p, (A.L.link (A.ptOf p)).isSome = true
  | .inl x => by
      show (A.L.link (.name x.val)).isSome = true
      rw [A.L.dom_name]; exact Face.mem_toIface.mp x.2
  | .inr ⟨v, i⟩ => by
      show (A.L.link (.port v.1.val i.val)).isSome = true
      rw [A.L.dom_port]; unfold portB; rw [A.ctrl_val v]; exact decide_eq_true i.isLt

/-- The link map of the library bigraph of `A`. -/
def bgLink (A : Big S I J) (p : I.toIface.names.Elt ⊕ Port S A.P.Node A.P.toPlace.ctrl) :
    A.Edge ⊕ J.toIface.names.Elt :=
  A.readLk (A.ptOf p) (A.ptOf_isSome p)

/-- **The library bigraph of a concrete bigraph** (nodes and edges as subtypes of `Nat`). -/
def toBg (A : Big S I J) : Bg S I.toIface J.toIface where
  V := A.P.Node
  E := A.Edge
  finV := A.P.toPlace.fin
  finE := PlaceRPO.finTest (Finite.ofFin A.L.bound) (fun e => A.L.edge e.val)
  ctrl := A.P.toPlace.ctrl
  prnt := A.P.toPlace.prnt
  link := A.bgLink
  acyclic := A.P.toPlace.acyclic
  atomic_childless := A.P.toPlace.atomic_childless

/-- The link map of `A.toBg`, read back in `Nat`, is `A`'s. -/
theorem toBg_link_val (A : Big S I J) (p : I.toIface.names.Elt ⊕ Port S A.P.Node A.P.toPlace.ctrl) :
    some (lkOf (fun e : A.Edge => e.1.val) (A.toBg.link p)) = A.L.link (A.ptOf p) :=
  A.readLk_val (A.ptOf p) (A.ptOf_isSome p)

/-- The parent map of `A.toBg`, read back in `Nat`, is `A`'s. -/
theorem toBg_prnt_val (A : Big S I J) (w : Place I.width A.P.Node) :
    PlaceGraph.mapParent (fun x : A.P.Node => x.1.val) (A.toBg.prnt w) =
      A.P.prnt (PlaceGraph.mapPlace (fun x : A.P.Node => x.1.val) w) :=
  A.P.toPlace_prnt_val w

/-- **The quotient map** `⟦·⟧` into the library's abstract bigraphs. -/
def abs (A : Big S I J) : Abstract S Nat := Abstract.mk A.toBg

/-! ## Numberings

A library bigraph `G` is support equivalent to `A.toBg` as soon as its
nodes and edges are numbered by `A`'s so that `A`'s controls, parents and
links, read in `Nat`, are `G`'s. -/

/-- **A numbering of a library bigraph `G` by a concrete bigraph `A`**,
    across interfaces with the same names: bijections of the nodes and the
    edges of `G` with those of `A`, under which `A`'s controls, parents and
    links are `G`'s. -/
structure Numbering {I' J' : Iface Nat} (G : Bg S I' J') (A : Big S I J)
    (hI : Bg.SameIface I' I.toIface) (hJ : Bg.SameIface J' J.toIface) where
  /-- The number of a node. -/
  nodeTo : G.V → A.P.Node
  /-- The node of a number. -/
  nodeFrom : A.P.Node → G.V
  /-- The number of an edge. -/
  edgeTo : G.E → A.Edge
  /-- The edge of a number. -/
  edgeFrom : A.Edge → G.E
  /-- The node maps are inverse… -/
  node_left : ∀ v, nodeFrom (nodeTo v) = v
  /-- …both ways. -/
  node_right : ∀ v, nodeTo (nodeFrom v) = v
  /-- The edge maps are inverse… -/
  edge_left : ∀ e, edgeFrom (edgeTo e) = e
  /-- …both ways. -/
  edge_right : ∀ e, edgeTo (edgeFrom e) = e
  /-- The controls agree. -/
  ctrl_eq : ∀ v, A.L.ctrl (nodeTo v).1.val = some (G.ctrl v)
  /-- The parents agree. -/
  prnt_eq : ∀ w,
    A.P.prnt (Bg.mapPlaceI (Bg.IfaceIso.ofMem hI.1 hI.2) (fun v => (nodeTo v).1.val) w) =
      Bg.mapParentI (Bg.IfaceIso.ofMem hJ.1 hJ.2) (fun v => (nodeTo v).1.val) (G.prnt w)
  /-- The links of the inner names agree. -/
  link_name : ∀ x : I'.names.Elt,
    A.L.link (.name x.val) = some (lkOf (fun e => (edgeTo e).1.val) (G.link (.inl x)))
  /-- The links of the ports agree. -/
  link_port : ∀ v (i : Fin (S.ar (G.ctrl v))),
    A.L.link (.port (nodeTo v).1.val i.val) =
      some (lkOf (fun e => (edgeTo e).1.val) (G.link (.inr ⟨v, i⟩)))

/-- **A numbering is a support equivalence**, across the `ofMem`
    isomorphisms of the interfaces. -/
def Numbering.toEquiv {I' J' : Iface Nat} {G : Bg S I' J'} {A : Big S I J}
    {hI : Bg.SameIface I' I.toIface} {hJ : Bg.SameIface J' J.toIface}
    (N : Numbering G A hI hJ) :
    Bg.SupportEquivI (Bg.IfaceIso.ofMem hI.1 hI.2) (Bg.IfaceIso.ofMem hJ.1 hJ.2) G A.toBg where
  nodeTo := N.nodeTo
  nodeFrom := N.nodeFrom
  edgeTo := N.edgeTo
  edgeFrom := N.edgeFrom
  node_left := N.node_left
  node_right := N.node_right
  edge_left := N.edge_left
  edge_right := N.edge_right
  ctrl_eq := fun v => Option.some.inj ((A.ctrl_val (N.nodeTo v)).symm.trans (N.ctrl_eq v))
  prnt_eq := fun w => by
    refine PlG.mapParent_inj (f := fun x : A.P.Node => x.1.val) (fun a b e => A.P.node_ext e) ?_
    refine (A.toBg_prnt_val _).trans ?_
    refine (congrArg A.P.prnt (Bg.mapPlace_mapPlaceI _ _ _ w)).trans ?_
    refine (N.prnt_eq w).trans ?_
    exact (Bg.mapParent_mapParentI (Bg.IfaceIso.ofMem hJ.1 hJ.2) N.nodeTo
      (fun x : A.P.Node => x.1.val) (G.prnt w)).symm
  link_eq := by
    intro p q hpq
    refine lkOf_inj (ev := fun e : A.Edge => e.1.val) (fun a b e => A.edge_ext e)
      (Option.some.inj ?_)
    refine (A.toBg_link_val q).trans ?_
    refine Eq.trans ?_ (congrArg some (lkOf_mapLinkI _ _ _ _ _)).symm
    cases hpq with
    | name x x' hx => subst hx; exact N.link_name x
    | port v w hvw i j hij =>
        subst hvw
        show A.L.link (.port (N.nodeTo v).1.val j.val) = _
        rw [← hij]
        exact N.link_port v i

/-- A numbering gives BiCoq's ≏ between the packed bigraphs. -/
theorem Numbering.setEquiv {I' J' : Iface Nat} {G : Bg S I' J'} {A : Big S I J}
    {hI : Bg.SameIface I' I.toIface} {hJ : Bg.SameIface J' J.toIface}
    (N : Numbering G A hI hJ) : Bg.SetEquiv ⟨I', J', G⟩ ⟨I.toIface, J.toIface, A.toBg⟩ :=
  Bg.SetEquiv.of_iso N.toEquiv

/-- A numbering gives equal classes. -/
theorem Numbering.mk_eq {I' J' : Iface Nat} {G : Bg S I' J'} {A : Big S I J}
    {hI : Bg.SameIface I' I.toIface} {hJ : Bg.SameIface J' J.toIface}
    (N : Numbering G A hI hJ) : Abstract.mk G = A.abs :=
  Quotient.sound N.setEquiv.toLean

/-! ## Composition -/

section Comp

variable {K : Face} (B : Big S J K) (A : Big S I J) (h : A.L.Disjoint B.L)

include h in
/-- An edge of `B` is not an edge of `A`, for disjoint `A`, `B`. -/
theorem edge_A_false {e : Nat} (hB : B.L.edge e = true) : A.L.edge e = false := by
  cases hA : A.L.edge e with
  | false => rfl
  | true => exact absurd ⟨A.L.supp_of_edge hA, B.L.supp_of_edge hB⟩ (h e)

include h in
/-- A node of `B` is not a node of `A`, for disjoint `A`, `B`. -/
theorem ctrl_A_none (b : B.P.Node) : A.L.ctrl b.1.val = none := by
  rw [← A.ctrl_eq]; exact PlG.ctrl_none_of_disjoint B.P A.P (disjointP h) (B.P.node_ctrl b)

/-- An edge of `A` or of `B`, read as an edge of `B ∘ A`. -/
def compEdgeTo : A.Edge ⊕ B.Edge → (B.comp A h).Edge
  | .inl e => (B.comp A h).edgeOf e.1.val (show (A.L.edge e.1.val || B.L.edge e.1.val) = true by
      rw [e.2]; rfl)
  | .inr e => (B.comp A h).edgeOf e.1.val (show (A.L.edge e.1.val || B.L.edge e.1.val) = true by
      rw [e.2]; cases A.L.edge e.1.val <;> rfl)

/-- An edge of `B ∘ A`, read as an edge of `A` (if `A` has it) or of `B`. -/
def compEdgeFrom (x : (B.comp A h).Edge) : A.Edge ⊕ B.Edge :=
  if hA : A.L.edge x.1.val = true then .inl (A.edgeOf x.1.val hA)
  else .inr (B.edgeOf x.1.val ((bor_true.mp x.2).resolve_left hA))

/-- The number of an edge of `A ⊕ B`. -/
def sumEdgeVal : A.Edge ⊕ B.Edge → Nat := Sum.elim (fun x => x.1.val) (fun x => x.1.val)

include h in
/-- `sumEdgeVal` is injective, for disjoint `A`, `B`. -/
theorem sumEdgeVal_inj : ∀ a b : A.Edge ⊕ B.Edge, sumEdgeVal B A a = sumEdgeVal B A b → a = b
  | .inl a, .inl b, e => congrArg Sum.inl (A.edge_ext e)
  | .inl a, .inr b, e => by
      have e' : a.1.val = b.1.val := e
      have := edge_A_false B A h b.2
      rw [← e', a.2] at this; exact nomatch this
  | .inr a, .inl b, e => by
      have e' : a.1.val = b.1.val := e
      have := edge_A_false B A h a.2
      rw [e', b.2] at this; exact nomatch this
  | .inr a, .inr b, e => congrArg Sum.inr (B.edge_ext e)

/-- `compEdgeFrom` keeps the number of an edge. -/
theorem compEdgeFrom_val (x : (B.comp A h).Edge) :
    sumEdgeVal B A (compEdgeFrom B A h x) = x.1.val := by
  unfold compEdgeFrom
  split <;> rfl

/-- `compEdgeTo` keeps the number of an edge. -/
theorem compEdgeTo_val (y : A.Edge ⊕ B.Edge) :
    (compEdgeTo B A h y).1.val = sumEdgeVal B A y := by
  cases y <;> rfl

/-- The links of `A`'s factor, through `B`: `liftE1` read in `Nat`. -/
theorem liftE1_val (r : B.Edge ⊕ K.toIface.names.Elt) :
    lkOf (fun e => (compEdgeTo B A h e).1.val)
      (LinkGraph.liftE1 (E₀ := A.Edge) B.toBg.toLink r) = lkOf (fun e : B.Edge => e.1.val) r := by
  cases r <;> rfl

/-- `liftE0` read in `Nat` is `bind (liftL B)`. -/
theorem liftE0_val (r : A.Edge ⊕ J.toIface.names.Elt) :
    some (lkOf (fun e => (compEdgeTo B A h e).1.val)
      (LinkGraph.liftE0 (E₀ := A.Edge) B.toBg.toLink r)) =
      (some (lkOf (fun e : A.Edge => e.1.val) r)).bind (LiG.liftL B.L) := by
  cases r with
  | inl e => rfl
  | inr y =>
      show some (lkOf _ (LinkGraph.liftE1 (E₀ := A.Edge) B.toBg.toLink (B.toBg.link (.inl y)))) =
        B.L.link (.name y.val)
      exact (congrArg some (liftE1_val B A h _)).trans (B.toBg_link_val (.inl y))

/-- **The composite of the library bigraphs is numbered by the concrete
    composite.** -/
def compNumbering :
    Numbering (Bg.comp B.toBg A.toBg) (B.comp A h) (Bg.SameIface.refl _) (Bg.SameIface.refl _) where
  nodeTo := PlG.compJoin B.P A.P (disjointP h)
  nodeFrom := PlG.compSplit B.P A.P (disjointP h)
  edgeTo := compEdgeTo B A h
  edgeFrom := compEdgeFrom B A h
  node_left := fun y => PlG.sumVal_inj B.P A.P (disjointP h) _ _
    ((PlG.compSplit_val B.P A.P _ _).trans (PlG.compJoin_val B.P A.P _ y))
  node_right := fun x => (B.P.comp A.P (disjointP h)).node_ext
    ((PlG.compJoin_val B.P A.P _ _).trans (PlG.compSplit_val B.P A.P _ x))
  edge_left := fun y => sumEdgeVal_inj B A h _ _
    ((compEdgeFrom_val B A h _).trans (compEdgeTo_val B A h y))
  edge_right := fun x => (B.comp A h).edge_ext
    ((compEdgeTo_val B A h _).trans (compEdgeFrom_val B A h x))
  ctrl_eq := by
    intro v
    cases v with
    | inl a =>
        show LiG.compCtrl B.L A.L a.1.val = some (A.P.toPlace.ctrl a)
        exact LiG.compCtrl_of_some B.L A.L (A.ctrl_val a)
    | inr b =>
        show LiG.compCtrl B.L A.L b.1.val = some (B.P.toPlace.ctrl b)
        rw [LiG.compCtrl_of_none B.L A.L (ctrl_A_none B A h b)]
        exact B.ctrl_val b
  prnt_eq := by
    intro w
    refine (congrArg (B.comp A h).P.prnt (Bg.mapPlaceI_ofMem_self _ _ _ w)).trans ?_
    refine Eq.trans ?_ (Bg.mapParentI_ofMem_self (J := K.toIface) rfl (fun _ => Iff.rfl)
      (fun v => (PlG.compJoin B.P A.P (disjointP h) v).1.val) _).symm
    refine Eq.trans ?_ (PlaceGraph.mapParent_congr
      (fun y => (PlG.compJoin_val B.P A.P (disjointP h) y).symm) _)
    cases w with
    | inl s =>
        show PlG.lift B.P (A.P.prnt (.inl s)) = PlaceGraph.mapParent (PlG.sumVal B.P A.P)
          (PlaceGraph.liftL B.P.toPlace (A.P.toPlace.prnt (.inl s)))
        rw [PlG.liftL_val, PlG.toPlace_prnt_val]
        rfl
    | inr v =>
        cases v with
        | inl a =>
            show PlG.compPrnt B.P A.P (.inr a.1.val) = PlaceGraph.mapParent (PlG.sumVal B.P A.P)
              (PlaceGraph.liftL B.P.toPlace (A.P.toPlace.prnt (.inr a)))
            rw [PlG.compPrnt_of_some B.P A.P (Option.some_get a.2).symm, PlG.liftL_val,
              PlG.toPlace_prnt_val]
            rfl
        | inr b =>
            show PlG.compPrnt B.P A.P (.inr b.1.val) = PlaceGraph.mapParent (PlG.sumVal B.P A.P)
              (PlaceGraph.liftR A.P.toPlace.V (B.P.toPlace.prnt (.inr b)))
            rw [PlG.compPrnt_of_none B.P A.P (by rw [A.ctrl_eq]; exact ctrl_A_none B A h b),
              PlG.liftR_val, PlG.toPlace_prnt_val]
            rfl
  link_name := by
    intro x
    exact (congrArg (fun o => o.bind (LiG.liftL B.L)) (A.toBg_link_val (.inl x))).symm.trans
      (liftE0_val B A h _).symm
  link_port := by
    intro v i
    cases v with
    | inl a =>
        show LiG.compLink B.L A.L (.port a.1.val i.val) = _
        rw [LiG.compLink_port_of_some B.L A.L (A.ctrl_val a)]
        exact (congrArg (fun o => o.bind (LiG.liftL B.L))
          (A.toBg_link_val (.inr ⟨a, i⟩))).symm.trans (liftE0_val B A h _).symm
    | inr b =>
        show LiG.compLink B.L A.L (.port b.1.val i.val) = _
        rw [LiG.compLink_port_of_none B.L A.L (ctrl_A_none B A h b)]
        exact (B.toBg_link_val (.inr ⟨b, i⟩)).symm.trans
          (congrArg some (liftE1_val B A h _)).symm

end Comp

/-- **`⟦·⟧` preserves composition.** -/
theorem abs_comp {I J K : Face} (B : Big S J K) (A : Big S I J) (h : A.L.Disjoint B.L) :
    Abstract.comp B.abs A.abs = some (B.comp A h).abs := by
  show Abstract.comp (Abstract.mk B.toBg) (Abstract.mk A.toBg) = _
  rw [Bg.Abstract.comp_mk]
  exact congrArg some (compNumbering B A h).mk_eq

/-- **An abstract composite of two images is defined only when the faces
    match.** -/
theorem abs_comp_face {I J J' K : Face} (B : Big S J' K) (A : Big S I J) {X : Abstract S Nat}
    (h : Abstract.comp B.abs A.abs = some X) : J = J' := by
  have h' : (Bg.compOpt ⟨J'.toIface, K.toIface, B.toBg⟩ ⟨I.toIface, J.toIface, A.toBg⟩).map
      (Quotient.mk (Bg.leanSetoid S Nat)) = some X := h
  unfold Bg.compOpt at h'
  by_cases hs : Bg.SameIface J.toIface J'.toIface
  · exact Face.eq_of_same hs
  · rw [dif_neg hs] at h'; exact nomatch h'

/-- **Faces are determined by the abstract bigraph.** -/
theorem abs_face {I J I' J' : Face} (A : Big S I J) (B : Big S I' J') (h : A.abs = B.abs) :
    I = I' ∧ J = J' := by
  have h' : Bg.LeanSetEquiv ⟨I.toIface, J.toIface, A.toBg⟩ ⟨I'.toIface, J'.toIface, B.toBg⟩ :=
    Quotient.exact h
  exact ⟨Face.eq_of_same h'.inner, Face.eq_of_same h'.outer⟩

/-! ## Support translation and idle edges -/

/-- A renamed link, read in `Nat`. -/
theorem renameL_lkOf (π : Perm) {E : Type} {Y : NameSet Nat} (ev : E → Nat) (r : E ⊕ Y.Elt) :
    LiG.renameL π (some (lkOf ev r)) = some (lkOf (fun e => π.f (ev e)) r) := by
  cases r <;> rfl

/-- A renamed parent, read in `Nat`. -/
theorem rename_mapParent (π : Perm) {V : Type} {n : Nat} (g : V → Nat) (r : Parent V n) :
    PlG.rename π (PlaceGraph.mapParent g r) = PlaceGraph.mapParent (fun v => π.f (g v)) r := by
  cases r <;> rfl

section Tr

variable (π : Perm) (A : Big S I J)

/-- An edge of `A`, read as an edge of `A.tr π`: `e ↦ π e`. -/
def trEdgeIn (e : A.Edge) : (A.tr π).Edge :=
  (A.tr π).edgeOf (π.f e.1.val) (show A.L.edge (π.g (π.f e.1.val)) = true by rw [π.gf]; exact e.2)

/-- An edge of `A.tr π`, read as an edge of `A`: `e ↦ π⁻¹ e`. -/
def trEdgeOut (x : (A.tr π).Edge) : A.Edge := A.edgeOf (π.g x.1.val) x.2

/-- **`A.toBg` is numbered by `A.tr π`**: support translation is forgotten. -/
def trNumbering : Numbering A.toBg (A.tr π) (Bg.SameIface.refl _) (Bg.SameIface.refl _) where
  nodeTo := PlG.trIn π A.P
  nodeFrom := PlG.trOut π A.P
  edgeTo := trEdgeIn π A
  edgeFrom := trEdgeOut π A
  node_left := fun y => A.P.node_ext (π.gf y.1.val)
  node_right := fun x => (A.P.tr π).node_ext (π.fg x.1.val)
  edge_left := fun y => A.edge_ext (π.gf y.1.val)
  edge_right := fun x => (A.tr π).edge_ext (π.fg x.1.val)
  ctrl_eq := fun v => by
    show A.L.ctrl (π.g (π.f v.1.val)) = some (A.P.toPlace.ctrl v)
    rw [π.gf]; exact A.ctrl_val v
  prnt_eq := by
    intro w
    refine (congrArg (A.tr π).P.prnt (Bg.mapPlaceI_ofMem_self _ _ _ w)).trans ?_
    refine Eq.trans ?_ (Bg.mapParentI_ofMem_self (J := J.toIface) rfl (fun _ => Iff.rfl)
      (fun v => (PlG.trIn π A.P v).1.val) _).symm
    have hw : PlG.trPlace π (PlaceGraph.mapPlace (fun v => (PlG.trIn π A.P v).1.val) w) =
        PlaceGraph.mapPlace (fun x : A.P.Node => x.1.val) w := by
      cases w with
      | inl s => rfl
      | inr v => exact congrArg Sum.inr (π.gf v.1.val)
    refine (PlG.tr_prnt π A.P _).trans ?_
    refine (congrArg (fun x => PlG.rename π (A.P.prnt x)) hw).trans ?_
    refine (congrArg (PlG.rename π) (A.toBg_prnt_val w).symm).trans ?_
    exact rename_mapParent π _ _
  link_name := fun x =>
    (congrArg (LiG.renameL π) (A.toBg_link_val (.inl x))).symm.trans (renameL_lkOf π _ _)
  link_port := fun v i => by
    show LiG.renameL π (A.L.link (.port (π.g (π.f v.1.val)) i.val)) = _
    rw [π.gf]
    exact (congrArg (LiG.renameL π) (A.toBg_link_val (.inr ⟨v, i⟩))).symm.trans
      (renameL_lkOf π _ _)

end Tr

/-- Every linked point of `A` is a point of `A.toBg`. -/
theorem exists_ptOf (A : Big S I J) (q : Pt) (h : (A.L.link q).isSome = true) :
    ∃ p, A.ptOf p = q := by
  cases q with
  | name x =>
      rw [A.L.dom_name] at h
      exact ⟨.inl ⟨x, Face.mem_toIface.mpr h⟩, rfl⟩
  | port v i =>
      rw [A.L.dom_port] at h
      cases hc : A.L.ctrl v with
      | none => unfold portB at h; rw [hc] at h; exact nomatch h
      | some c =>
          have hv : (A.L.ctrl v).isSome = true := by rw [hc]; rfl
          have hcx : A.P.toPlace.ctrl (A.nodeOf v hv) = c :=
            Option.some.inj ((A.ctrl_val (A.nodeOf v hv)).symm.trans hc)
          have hi : i < S.ar c := by unfold portB at h; rw [hc] at h; exact of_decide_eq_true h
          exact ⟨.inr ⟨A.nodeOf v hv, ⟨i, by rw [hcx]; exact hi⟩⟩, rfl⟩

/-- A used edge of `A.toBg` is used in `A`. -/
theorem usedB_of_used (A : Big S I J) (e : A.Edge) (h : A.toBg.EdgeUsed e) :
    A.L.usedB e.1.val = true := by
  obtain ⟨p, hp⟩ := h
  refine (A.L.usedB_iff _).mpr ⟨A.ptOf p, ?_⟩
  rw [← A.toBg_link_val p, hp]
  rfl

/-- An edge used in `A` is used in `A.toBg`. -/
theorem used_of_usedB (A : Big S I J) (e : A.Edge) (h : A.L.usedB e.1.val = true) :
    A.toBg.EdgeUsed e := by
  obtain ⟨q, hq⟩ := (A.L.usedB_iff _).mp h
  obtain ⟨p, hp⟩ := A.exists_ptOf q (by rw [hq]; rfl)
  refine ⟨p, lkOf_inj (ev := fun e : A.Edge => e.1.val) (fun a b e => A.edge_ext e)
    (Option.some.inj ?_)⟩
  rw [A.toBg_link_val p, hp, hq]
  rfl

/-- A used edge of `A.toBg`, read as an edge of `A.lean`. -/
def leanEdgeTo (A : Big S I J) (e : A.toBg.lean.E) : A.lean.Edge :=
  A.lean.edgeOf e.1.1.val (show (A.L.edge e.1.1.val && A.L.usedB e.1.1.val) = true by
    rw [e.1.2, A.usedB_of_used e.1 e.2]; rfl)

/-- An edge of `A.lean`, read as a used edge of `A.toBg`. -/
def leanEdgeFrom (A : Big S I J) (x : A.lean.Edge) : A.toBg.lean.E :=
  ⟨A.edgeOf x.1.val (band_true x.2).1, A.used_of_usedB _ (band_true x.2).2⟩

/-- The links of `A.toBg.lean`, read in `Nat`, are those of `A.toBg`. -/
theorem lean_link_lkOf (A : Big S I J)
    (p : I.toIface.names.Elt ⊕ Port S A.P.Node A.P.toPlace.ctrl) :
    lkOf (fun e : A.toBg.lean.E => e.1.1.val) (A.toBg.lean.link p) =
      lkOf (fun e : A.Edge => e.1.val) (A.toBg.link p) := by
  exact (lkOf_mapLink (fun e : A.Edge => e.1.val) Subtype.val (A.toBg.lean.link p)).symm.trans
    (congrArg (lkOf _) (Bg.lean_link_val A.toBg p))

/-- **The library's leaning of `A.toBg` is numbered by `A.lean`.** -/
def leanNumbering (A : Big S I J) :
    Numbering A.toBg.lean A.lean (Bg.SameIface.refl _) (Bg.SameIface.refl _) where
  nodeTo := fun v => v
  nodeFrom := fun v => v
  edgeTo := A.leanEdgeTo
  edgeFrom := A.leanEdgeFrom
  node_left := fun _ => rfl
  node_right := fun _ => rfl
  edge_left := fun _ => Subtype.ext (A.edge_ext rfl)
  edge_right := fun _ => A.lean.edge_ext rfl
  ctrl_eq := fun v => A.ctrl_val v
  prnt_eq := by
    intro w
    refine (congrArg A.P.prnt (Bg.mapPlaceI_ofMem_self _ _ _ w)).trans ?_
    refine Eq.trans ?_ (Bg.mapParentI_ofMem_self (J := J.toIface) rfl (fun _ => Iff.rfl)
      (fun v : A.P.Node => v.1.val) _).symm
    exact (A.toBg_prnt_val w).symm
  link_name := fun x =>
    (A.toBg_link_val (.inl x)).symm.trans (congrArg some (A.lean_link_lkOf (.inl x)).symm)
  link_port := fun v i =>
    (A.toBg_link_val (.inr ⟨v, i⟩)).symm.trans (congrArg some (A.lean_link_lkOf (.inr ⟨v, i⟩)).symm)

/-- **`⟦·⟧` identifies lean-support-equivalent bigraphs.** -/
theorem abs_eq_of_leanEquiv (A B : Big S I J) (h : LeanEquiv A B) : A.abs = B.abs := by
  obtain ⟨π, hπ⟩ := h
  have e1 := (leanNumbering A).setEquiv
  have e2 := (trNumbering π A.lean).setEquiv
  have e3 := (leanNumbering B).setEquiv
  rw [hπ] at e2
  exact Quotient.sound (show Bg.LeanSetEquiv ⟨_, _, A.toBg⟩ ⟨_, _, B.toBg⟩ from
    e1.trans (e2.trans e3.symm))

end Big

/-! ## Reading a renaming off a support equivalence -/

/-- **A finite partial injection of the supply extends to a permutation.** -/
theorem exists_perm_extending (D : Nat → Bool) (N : Nat) (hD : ∀ v, D v = true → v < N)
    (φ : Nat → Nat) (hφ : ∀ u v, D u = true → D v = true → φ u = φ v → u = v) :
    ∃ π : Perm, ∀ v, D v = true → π.f v = φ v := by
  have key : ∀ n, ∃ τ : Perm, ∀ v, D v = true → v < n → τ.f v = φ v := by
    intro n
    induction n with
    | zero => exact ⟨Perm.one, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨τ, hτ⟩ := ih
      cases hDn : D n with
      | false =>
        refine ⟨τ, fun v hv hlt => hτ v hv ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
        · exact h
        · subst h; rw [hDn] at hv; cases hv
      | true =>
        obtain ⟨s, hs1, _, hs3⟩ := WRS.exists_swap (τ.f n) (φ n)
        refine ⟨s.mul τ, fun v hv hlt => ?_⟩
        show s.f (τ.f v) = φ v
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
        · rw [hτ v hv h]
          refine hs3 _ (fun h' => ?_) (fun h' => ?_)
          · rw [← hτ v hv h] at h'
            exact Nat.lt_irrefl n (WRS.perm_inj τ h' ▸ h)
          · exact Nat.lt_irrefl n (hφ v n hv hDn h' ▸ h)
        · subst h; exact hs1
  obtain ⟨τ, hτ⟩ := key N
  exact ⟨τ, fun v hv => hτ v hv (hD v hv)⟩

/-- A point renamed along `π`: a port `(v, i)` becomes `(π v, i)`. -/
def renamePt (π : Perm) : Pt → Pt
  | .name x => .name x
  | .port v i => .port (π.f v) i

/-- `renamePt π` undoes `trPt π`. -/
theorem renamePt_trPt (π : Perm) (p : Pt) : renamePt π (LiG.trPt π p) = p := by
  cases p with
  | name x => rfl
  | port v i => exact congrArg (fun u => Pt.port u i) (π.fg v)

namespace Big

variable {Ctrl : Type} {S : Sig Ctrl} {I J : Face}

section Extract

variable {C D : Big S I J} (e : C.toBg ≏ D.toBg)

/-- The renaming of the supply read off a support equivalence `C.toBg ≏ D.toBg`:
    a node or an edge of `C` goes to its image, anything else stays. -/
def suppMap (u : Nat) : Nat :=
  if hn : (C.L.ctrl u).isSome = true then (e.nodeTo (C.nodeOf u hn)).1.val
  else if he : C.L.edge u = true then (e.edgeTo (C.edgeOf u he)).1.val
  else u

/-- `suppMap` on a node. -/
theorem suppMap_node (x : C.P.Node) : suppMap e x.1.val = (e.nodeTo x).1.val := by
  unfold suppMap
  rw [dif_pos (C.node_isSome x)]
  rw [show C.nodeOf x.1.val (C.node_isSome x) = x from C.P.node_ext rfl]

/-- `suppMap` on an edge. -/
theorem suppMap_edge (y : C.Edge) : suppMap e y.1.val = (e.edgeTo y).1.val := by
  unfold suppMap
  rw [dif_neg (by rw [C.L.ctrl_none_of_edge y.2]; exact Bool.false_ne_true), dif_pos y.2]
  rw [show C.edgeOf y.1.val y.2 = y from C.edge_ext rfl]

/-- A member of the support is a node or an edge. -/
theorem supp_cases (C : Big S I J) {u : Nat} (hu : C.L.supp u = true) :
    (∃ x : C.P.Node, x.1.val = u) ∨ (∃ y : C.Edge, y.1.val = u) := by
  rcases bor_true.mp hu with h | h
  · exact .inl ⟨C.nodeOf u h, rfl⟩
  · exact .inr ⟨C.edgeOf u h, rfl⟩

/-- A node of `D` is not an edge of `D`. -/
theorem node_not_edge (D : Big S I J) (x : D.P.Node) (y : D.Edge) (h : x.1.val = y.1.val) :
    False := by
  have h1 := D.L.node_edge x.1.val (Option.isSome_iff_ne_none.mp (D.node_isSome x))
  rw [h, y.2] at h1
  exact nomatch h1

/-- `suppMap` is injective on the support. -/
theorem suppMap_inj (u v : Nat) (hu : C.L.supp u = true) (hv : C.L.supp v = true)
    (h : suppMap e u = suppMap e v) : u = v := by
  rcases supp_cases C hu with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases supp_cases C hv with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · rw [suppMap_node, suppMap_node] at h
    have h' : e.nodeTo x = e.nodeTo x' := D.P.node_ext h
    have h'' : x = x' :=
      (e.node_left x).symm.trans ((congrArg e.nodeFrom h').trans (e.node_left x'))
    exact congrArg (fun z : C.P.Node => z.1.val) h''
  · rw [suppMap_node, suppMap_edge] at h
    exact (node_not_edge D _ _ h).elim
  · rw [suppMap_edge, suppMap_node] at h
    exact (node_not_edge D _ _ h.symm).elim
  · rw [suppMap_edge, suppMap_edge] at h
    have h' : e.edgeTo y = e.edgeTo y' := D.edge_ext h
    have h'' : y = y' :=
      (e.edge_left y).symm.trans ((congrArg e.edgeFrom h').trans (e.edge_left y'))
    exact congrArg (fun z : C.Edge => z.1.val) h''

/-- **A renaming that agrees with a support equivalence on the nodes and
    edges translates one bigraph to the other.** -/
theorem tr_eq_of_agree (π : Perm) (hnode : ∀ x : C.P.Node, π.f x.1.val = (e.nodeTo x).1.val)
    (hedge : ∀ y : C.Edge, π.f y.1.val = (e.edgeTo y).1.val) : C.tr π = D := by
  have hnodeg : ∀ v (hv : (D.L.ctrl v).isSome = true),
      π.g v = (e.nodeFrom (D.nodeOf v hv)).1.val := by
    intro v hv
    have h : π.f (e.nodeFrom (D.nodeOf v hv)).1.val = v :=
      (hnode (e.nodeFrom (D.nodeOf v hv))).trans
        (congrArg (fun z : D.P.Node => z.1.val) (e.node_right (D.nodeOf v hv)))
    exact (congrArg π.g h).symm.trans (π.gf _)
  have hedgeg : ∀ v (hv : D.L.edge v = true), π.g v = (e.edgeFrom (D.edgeOf v hv)).1.val := by
    intro v hv
    have h : π.f (e.edgeFrom (D.edgeOf v hv)).1.val = v :=
      (hedge (e.edgeFrom (D.edgeOf v hv))).trans
        (congrArg (fun z : D.Edge => z.1.val) (e.edge_right (D.edgeOf v hv)))
    exact (congrArg π.g h).symm.trans (π.gf _)
  have hctrl : ∀ v, C.L.ctrl (π.g v) = D.L.ctrl v := by
    intro v
    cases hD : (D.L.ctrl v).isSome with
    | true =>
        rw [hnodeg v hD]
        have h1 : C.L.ctrl (e.nodeFrom (D.nodeOf v hD)).1.val =
            some (C.toBg.ctrl (e.nodeFrom (D.nodeOf v hD))) := C.ctrl_val _
        have h2 : C.toBg.ctrl (e.nodeFrom (D.nodeOf v hD)) = D.toBg.ctrl (D.nodeOf v hD) :=
          (e.ctrl_eq _).symm.trans (congrArg D.toBg.ctrl (e.node_right _))
        have h3 : D.L.ctrl v = some (D.toBg.ctrl (D.nodeOf v hD)) := D.ctrl_val (D.nodeOf v hD)
        rw [h1, h2, h3]
    | false =>
        rw [none_of_isSome_false hD]
        cases hC : (C.L.ctrl (π.g v)).isSome with
        | false => exact none_of_isSome_false hC
        | true =>
            have h1 := hnode (C.nodeOf (π.g v) hC)
            have h1' : v = (e.nodeTo (C.nodeOf (π.g v) hC)).1.val := (π.fg v).symm.trans h1
            have h2 := D.node_isSome (e.nodeTo (C.nodeOf (π.g v) hC))
            rw [← h1', hD] at h2
            exact nomatch h2
  have hedge' : ∀ v, C.L.edge (π.g v) = D.L.edge v := by
    intro v
    cases hD : D.L.edge v with
    | true =>
        rw [hedgeg v hD]
        exact (e.edgeFrom (D.edgeOf v hD)).2
    | false =>
        cases hC : C.L.edge (π.g v) with
        | false => rfl
        | true =>
            have h1 := hedge (C.edgeOf (π.g v) hC)
            have h1' : v = (e.edgeTo (C.edgeOf (π.g v) hC)).1.val := (π.fg v).symm.trans h1
            have h2 := (e.edgeTo (C.edgeOf (π.g v) hC)).2
            rw [← h1', hD] at h2
            exact nomatch h2
  -- parents, read through the equivalence
  have hprntx : ∀ w' : Place I.width C.P.Node,
      PlG.rename π (C.P.prnt (PlaceGraph.mapPlace (fun x : C.P.Node => x.1.val) w')) =
        D.P.prnt (PlaceGraph.mapPlace (fun x => (e.nodeTo x).1.val) w') := by
    intro w'
    refine (congrArg (PlG.rename π) (C.toBg_prnt_val w').symm).trans ?_
    refine (rename_mapParent π _ _).trans ?_
    refine (PlaceGraph.mapParent_congr hnode _).trans ?_
    refine Eq.trans ?_ (congrArg D.P.prnt (PlaceGraph.mapPlace_comp e.nodeTo
      (fun x : D.P.Node => x.1.val) w'))
    refine Eq.trans ?_ (D.toBg_prnt_val _)
    refine Eq.trans ?_ (congrArg (PlaceGraph.mapParent _) (e.prnt_eq w').symm)
    exact (PlaceGraph.mapParent_comp e.nodeTo (fun x : D.P.Node => x.1.val) _).symm
  -- links, read through the equivalence
  have hlinkx : ∀ p', LiG.renameL π (C.L.link (C.ptOf p')) =
      D.L.link (D.ptOf (Bg.transportPoint e.nodeTo e.ctrl_eq p')) := by
    intro p'
    refine (congrArg (LiG.renameL π) (C.toBg_link_val p').symm).trans ?_
    refine (renameL_lkOf π _ _).trans ?_
    refine (congrArg some (lkOf_congr hedge _)).trans ?_
    refine Eq.trans ?_ (D.toBg_link_val _)
    refine congrArg some (Eq.trans ?_ (congrArg (lkOf _) (e.link_eq p' _
      (Bg.samePoint_transportPoint e.nodeTo e.ctrl_eq p')).symm))
    exact (lkOf_mapLink (fun e : D.Edge => e.1.val) e.edgeTo (C.toBg.link p')).symm
  have hpt : ∀ p', D.ptOf (Bg.transportPoint e.nodeTo e.ctrl_eq p') = renamePt π (C.ptOf p') := by
    intro p'
    cases p' with
    | inl x => rfl
    | inr q =>
        obtain ⟨x, i⟩ := q
        exact congrArg (fun u => Pt.port u i.val) (hnode x).symm
  have hdom : ∀ p, (C.L.link (LiG.trPt π p)).isSome = (D.L.link p).isSome := by
    intro p
    cases p with
    | name x => exact (C.L.dom_name x).trans (D.L.dom_name x).symm
    | port v i =>
        have hb : portB S C.L.ctrl (π.g v) i = portB S D.L.ctrl v i := by
          unfold portB; rw [hctrl v]
        exact (C.L.dom_port (π.g v) i).trans (hb.trans (D.L.dom_port v i).symm)
  apply Big.ext
  · apply PlG.ext
    · funext v
      show C.P.ctrl (π.g v) = D.P.ctrl v
      rw [C.ctrl_eq, D.ctrl_eq]; exact hctrl v
    · funext w
      cases w with
      | inl s => exact hprntx (.inl s)
      | inr v =>
          show PlG.rename π (C.P.prnt (.inr (π.g v))) = D.P.prnt (.inr v)
          cases hD : (D.L.ctrl v).isSome with
          | true =>
              rw [hnodeg v hD]
              exact (hprntx (.inr (e.nodeFrom (D.nodeOf v hD)))).trans
                (congrArg (fun z : D.P.Node => D.P.prnt (.inr z.1.val)) (e.node_right _))
          | false =>
              have hDn : D.P.ctrl v = none := by rw [D.ctrl_eq]; exact none_of_isSome_false hD
              have hCn : C.P.ctrl (π.g v) = none := by
                rw [C.ctrl_eq, hctrl v]; exact none_of_isSome_false hD
              rw [D.P.junk v hDn, C.P.junk _ hCn]
              exact congrArg Sum.inl (π.fg v)
  · apply LiG.ext
    · funext v; exact hctrl v
    · funext v; exact hedge' v
    · funext p
      show LiG.renameL π (C.L.link (LiG.trPt π p)) = D.L.link p
      cases hs : (D.L.link p).isSome with
      | false =>
          rw [none_of_isSome_false hs, none_of_isSome_false ((hdom p).trans hs)]
          rfl
      | true =>
          obtain ⟨p', hp'⟩ := C.exists_ptOf (LiG.trPt π p) ((hdom p).trans hs)
          rw [← hp', hlinkx p', hpt p', hp', renamePt_trPt]

include e in
/-- **A support equivalence of the library bigraphs is a support
    translation of the concrete ones.** -/
theorem tr_of_equiv : ∃ π, C.tr π = D := by
  obtain ⟨π, hπ⟩ := exists_perm_extending C.L.supp C.L.bound (fun _ hv => C.L.lt_bound hv)
    (suppMap e) (suppMap_inj e)
  refine ⟨π, tr_eq_of_agree e π (fun x => ?_) (fun y => ?_)⟩
  · exact (hπ _ (C.L.supp_of_node (Option.isSome_iff_ne_none.mp (C.node_isSome x)))).trans
      (suppMap_node e x)
  · exact (hπ _ (C.L.supp_of_edge y.2)).trans (suppMap_edge e y)

end Extract

/-- **`⟦·⟧` identifies only lean-support-equivalent bigraphs.** -/
theorem leanEquiv_of_abs_eq (A B : Big S I J) (h : A.abs = B.abs) : LeanEquiv A B := by
  have h' : Bg.LeanSetEquiv ⟨I.toIface, J.toIface, A.toBg⟩ ⟨I.toIface, J.toIface, B.toBg⟩ :=
    Quotient.exact h
  have h'' : Bg.SetEquiv ⟨I.toIface, J.toIface, A.lean.toBg⟩ ⟨I.toIface, J.toIface, B.lean.toBg⟩ :=
    (leanNumbering A).setEquiv.symm.trans (Bg.SetEquiv.trans h' (leanNumbering B).setEquiv)
  cases h'' with
  | mk hI hJ e =>
      obtain ⟨e⟩ := e
      exact tr_of_equiv (Bg.SupportEquivI.toSelf e)

/-- **The kernel of `⟦·⟧` is lean-support equivalence.** -/
theorem abs_eq_iff {I J : Face} (A B : Big S I J) : A.abs = B.abs ↔ Big.LeanEquiv A B :=
  ⟨leanEquiv_of_abs_eq A B, abs_eq_of_leanEquiv A B⟩

end Big

/-! ## Surjectivity

A library bigraph `G` over `Nat` names is numbered by a concrete one: its
nodes by their positions in `G.finV.elems`, its edges after them by their
positions in `G.finE.elems`. -/

section Index

/-- The position of `a` in `l`. -/
def idxOf {α : Type} (deq : DecidableEq α) (a : α) : List α → Nat
  | [] => 0
  | b :: l => match deq a b with
    | isTrue _ => 0
    | isFalse _ => idxOf deq a l + 1

variable {α : Type} (deq : DecidableEq α)

/-- The position of the head. -/
theorem idxOf_cons_pos {a b : α} {l : List α} (h : a = b) : idxOf deq a (b :: l) = 0 := by
  unfold idxOf
  cases deq a b with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- The position of a member of the tail. -/
theorem idxOf_cons_neg {a b : α} {l : List α} (h : a ≠ b) :
    idxOf deq a (b :: l) = idxOf deq a l + 1 := by
  show (match deq a b with | isTrue _ => 0 | isFalse _ => idxOf deq a l + 1) = _
  cases deq a b with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-- A member's position is in range. -/
theorem idxOf_lt {a : α} : ∀ {l : List α}, a ∈ l → idxOf deq a l < l.length
  | [], h => nomatch h
  | b :: l, h => by
      cases deq a b with
      | isTrue hab => rw [idxOf_cons_pos deq hab]; exact Nat.zero_lt_succ _
      | isFalse hab =>
          rw [idxOf_cons_neg deq hab]
          exact Nat.succ_lt_succ (idxOf_lt ((List.mem_cons.mp h).resolve_left hab))

/-- A member is at its position. -/
theorem getElem_of_idxOf {a : α} : ∀ (l : List α) (n : Nat) (hn : n < l.length), a ∈ l →
    idxOf deq a l = n → l[n] = a
  | [], _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | b :: _, 0, _, _, hi => by
      cases deq a b with
      | isTrue hab => exact hab.symm
      | isFalse hab => rw [idxOf_cons_neg deq hab] at hi; exact nomatch hi
  | b :: l, n + 1, hn, h, hi => by
      cases deq a b with
      | isTrue hab => rw [idxOf_cons_pos deq hab] at hi; exact nomatch hi
      | isFalse hab =>
          rw [idxOf_cons_neg deq hab] at hi
          exact getElem_of_idxOf l n (Nat.lt_of_succ_lt_succ hn)
            ((List.mem_cons.mp h).resolve_left hab) (Nat.succ.inj hi)

/-- In a list without duplicates, the position of the `n`-th member is `n`. -/
theorem idxOf_getElem : ∀ (l : List α), l.Nodup → ∀ (n : Nat) (hn : n < l.length),
    idxOf deq l[n] l = n
  | [], _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => idxOf_cons_pos deq rfl
  | b :: l, hnd, n + 1, hn => by
      have hne : l[n]'(Nat.lt_of_succ_lt_succ hn) ≠ b := fun h' =>
        (List.nodup_cons.mp hnd).1 (h' ▸ List.getElem_mem _)
      show idxOf deq (l[n]'(Nat.lt_of_succ_lt_succ hn)) (b :: l) = n + 1
      rw [idxOf_cons_neg deq hne, idxOf_getElem l (List.nodup_cons.mp hnd).2 n _]

end Index

section Rank

/-- One step of the height of a node: one more than its parent's, or `0`
    under a root. -/
def heightStep {V : Type} {n : Nat} (r : Parent V n) (k : (p : V) → r = .inl p → Nat) : Nat :=
  match r, k with
  | .inl p, k => k p rfl + 1
  | .inr _, _ => 0

/-- `heightStep` under a node parent. -/
theorem heightStep_inl {V : Type} {n : Nat} {r : Parent V n} {p : V}
    (k : (p : V) → r = .inl p → Nat) (h : r = .inl p) : heightStep r k = k p h + 1 := by
  subst h; rfl

/-- **An acyclic parent map has a rank**: a parent is below its child. -/
theorem exists_rank {m n : Nat} {V : Type} (prnt : Place m V → Parent V n)
    (hacc : ∀ v, Acc (Above prnt) v) : ∃ d : V → Nat, ∀ p c, Above prnt p c → d p < d c := by
  let ht : ∀ v, Acc (Above prnt) v → Nat := fun v h =>
    Acc.rec (motive := fun v _ => Nat)
      (fun v _ ih => heightStep (prnt (.inr v)) (fun p hp => ih p hp)) h
  have key : ∀ c (hc : Acc (Above prnt) c) p (hpc : prnt (.inr c) = .inl p),
      ht p (hacc p) < ht c hc := by
    intro c hc p hpc
    cases hc with
    | intro _ h =>
      show ht p (hacc p) < heightStep (prnt (.inr c)) (fun p' hp' => ht p' (h p' hp'))
      rw [heightStep_inl _ hpc]
      exact Nat.lt_succ_self _
  exact ⟨fun v => ht v (hacc v), fun p c hpc => key c (hacc c) p hpc⟩

end Rank

/-- One more than the sum of a list: above every member. -/
def listBound : List Nat → Nat
  | [] => 0
  | a :: l => a + 1 + listBound l

/-- Every member is below `listBound`. -/
theorem lt_listBound : ∀ {l : List Nat} {x : Nat}, x ∈ l → x < listBound l
  | a :: _, _, .head _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_add_right _ _)
  | _ :: _, _, .tail _ h => Nat.lt_of_lt_of_le (lt_listBound h) (Nat.le_add_left _ _)

/-- A library name set, as a finite set of names. -/
def ofNames (X : NameSet Nat) : NSet :=
  NSet.ofTest (fun x => decide (x ∈ X.names)) (listBound X.names)
    (fun _ hx => decide_eq_false (fun hm => Nat.not_le_of_lt (lt_listBound hm) hx))

/-- The face of a library interface over `Nat`. -/
def faceOf (I' : Iface Nat) : Face := ⟨I'.width, ofNames I'.names⟩

/-- A library interface is the same set as the interface of its face. -/
theorem same_faceOf (I' : Iface Nat) : Bg.SameIface I' (faceOf I').toIface :=
  ⟨rfl, fun _ => ⟨fun h => Face.mem_toIface.mpr (decide_eq_true h),
    fun h => of_decide_eq_true (Face.mem_toIface.mp h)⟩⟩

namespace OfBg

variable {Ctrl : Type} {S : Sig Ctrl} {I' J' : Iface Nat} (G : Bg S I' J')

/-- The number of nodes of `G`. -/
abbrev nV : Nat := G.finV.elems.length

/-- The number of edges of `G`. -/
abbrev nE : Nat := G.finE.elems.length

/-- The node numbered `u`. -/
def elemV (u : Nat) (h : u < nV G) : G.V := G.finV.elems[u]

/-- The number of a node: its position. -/
def idxV (v : G.V) : Nat := idxOf G.finV.decEq v G.finV.elems

/-- A node's number is below `nV`. -/
theorem idxV_lt (v : G.V) : idxV G v < nV G := idxOf_lt _ (G.finV.complete v)

/-- The node numbered by a node's number is that node. -/
theorem elemV_idxV (v : G.V) : elemV G (idxV G v) (idxV_lt G v) = v :=
  getElem_of_idxOf _ _ _ _ (G.finV.complete v) rfl

/-- The number of the node numbered `u` is `u`. -/
theorem idxV_elemV (u : Nat) (h : u < nV G) : idxV G (elemV G u h) = u :=
  idxOf_getElem _ _ G.finV.nodup u h

/-- The edge numbered `u` among the edges. -/
def elemE (u : Nat) (h : u < nE G) : G.E := G.finE.elems[u]

/-- The position of an edge. -/
def idxE (e : G.E) : Nat := idxOf G.finE.decEq e G.finE.elems

/-- An edge's position is below `nE`. -/
theorem idxE_lt (e : G.E) : idxE G e < nE G := idxOf_lt _ (G.finE.complete e)

/-- The edge at an edge's position is that edge. -/
theorem elemE_idxE (e : G.E) : elemE G (idxE G e) (idxE_lt G e) = e :=
  getElem_of_idxOf _ _ _ _ (G.finE.complete e) rfl

/-- The position of the edge at `u` is `u`. -/
theorem idxE_elemE (u : Nat) (h : u < nE G) : idxE G (elemE G u h) = u :=
  idxOf_getElem _ _ G.finE.nodup u h

/-- `elemE` at equal positions. -/
theorem elemE_congr {u u' : Nat} (e : u = u') (h : u < nE G) (h' : u' < nE G) :
    elemE G u h = elemE G u' h' := by
  subst e; rfl

/-! ### The place graph -/

/-- The controls: the node numbered `u`'s, below `nV`. -/
def ctrlF (u : Nat) : Option Ctrl := if h : u < nV G then some (G.ctrl (elemV G u h)) else none

/-- The control of a number below `nV`. -/
theorem ctrlF_of_lt {u : Nat} (h : u < nV G) : ctrlF G u = some (G.ctrl (elemV G u h)) := dif_pos h

/-- No control at or beyond `nV`. -/
theorem ctrlF_of_ge {u : Nat} (h : ¬ u < nV G) : ctrlF G u = none := dif_neg h

/-- A number with a control is below `nV`. -/
theorem lt_of_ctrlF {u : Nat} (h : ctrlF G u ≠ none) : u < nV G :=
  Nat.lt_of_not_le fun hle => h (ctrlF_of_ge G (Nat.not_lt_of_le hle))

/-- The control of a node's number is the node's control. -/
theorem ctrlF_idxV (v : G.V) : ctrlF G (idxV G v) = some (G.ctrl v) := by
  rw [ctrlF_of_lt G (idxV_lt G v), elemV_idxV]

/-- A parent, numbered. -/
def parF (r : Parent G.V J'.width) : Nat ⊕ Fin J'.width := PlaceGraph.mapParent (idxV G) r

/-- The parents: those of the numbered places; a non-node is its own parent. -/
def prntF : Fin I'.width ⊕ Nat → Nat ⊕ Fin J'.width
  | .inl s => parF G (G.prnt (.inl s))
  | .inr u => if h : u < nV G then parF G (G.prnt (.inr (elemV G u h))) else .inl u

/-- The parent of a numbered place is its numbered parent. -/
theorem prntF_place (w : Place I'.width G.V) :
    prntF G (PlaceGraph.mapPlace (idxV G) w) = parF G (G.prnt w) := by
  cases w with
  | inl s => rfl
  | inr v =>
      show (if h : idxV G v < nV G then parF G (G.prnt (.inr (elemV G (idxV G v) h)))
        else .inl (idxV G v)) = _
      rw [dif_pos (idxV_lt G v), elemV_idxV]

/-- A site, or a number with a control, is a numbered place. -/
theorem placeOf (w : Fin I'.width ⊕ Nat) (hw : ∀ v, w = .inr v → ctrlF G v ≠ none) :
    ∃ w' : Place I'.width G.V, PlaceGraph.mapPlace (idxV G) w' = w := by
  cases w with
  | inl s => exact ⟨.inl s, rfl⟩
  | inr v =>
      have h := lt_of_ctrlF G (hw v rfl)
      exact ⟨.inr (elemV G v h), congrArg Sum.inr (idxV_elemV G v h)⟩

/-- A numbered parent that is a node is a numbered node. -/
theorem parF_inl {r : Parent G.V J'.width} {u : Nat} (h : parF G r = .inl u) :
    ∃ p, r = .inl p ∧ idxV G p = u := by
  cases r with
  | inl p => exact ⟨p, rfl, Sum.inl.inj h⟩
  | inr _ => exact nomatch h

/-- The concrete place graph of `G`. -/
def toPlG : PlG S I'.width J'.width where
  ctrl := ctrlF G
  prnt := prntF G
  bound := nV G
  bound_spec := fun _ hv => ctrlF_of_ge G (Nat.not_lt_of_le hv)
  bound_tight := by
    rcases Nat.eq_zero_or_pos (nV G) with h | h
    · exact .inl h
    · refine .inr ?_
      rw [ctrlF_of_lt G (Nat.sub_lt h Nat.one_pos)]
      exact fun h' => nomatch h'
  junk := fun v hv => by
    show (if h : v < nV G then _ else _) = _
    rw [dif_neg (fun h => by rw [ctrlF_of_lt G h] at hv; exact nomatch hv)]
  closed := by
    intro w u hw h
    obtain ⟨w', rfl⟩ := placeOf G w hw
    rw [prntF_place] at h
    obtain ⟨p, _, rfl⟩ := parF_inl G h
    rw [ctrlF_idxV]; exact fun h' => nomatch h'
  acyclic := by
    obtain ⟨rk, hrk⟩ := exists_rank G.prnt G.acyclic
    refine ⟨fun u => if h : u < nV G then rk (elemV G u h) else 0, fun v u hv h => ?_⟩
    have hvl := lt_of_ctrlF G hv
    have h' : parF G (G.prnt (.inr (elemV G v hvl))) = .inl u :=
      (show prntF G (.inr v) = parF G (G.prnt (.inr (elemV G v hvl))) from dif_pos hvl).symm.trans h
    obtain ⟨p, hp, rfl⟩ := parF_inl G h'
    show (if h : idxV G p < nV G then rk (elemV G (idxV G p) h) else 0) <
      (if h : v < nV G then rk (elemV G v h) else 0)
    rw [dif_pos (idxV_lt G p), dif_pos hvl, elemV_idxV]
    exact hrk p _ hp
  atomic := by
    intro w u c hw h hc
    obtain ⟨w', rfl⟩ := placeOf G w hw
    rw [prntF_place] at h
    obtain ⟨p, hp, rfl⟩ := parF_inl G h
    rw [ctrlF_idxV] at hc
    cases hc
    exact G.atomic_childless p w' hp

/-! ### The link graph -/

/-- The edges: the numbers from `nV` to `nV + nE`. -/
def edgeF (u : Nat) : Bool := decide (nV G ≤ u) && decide (u < nV G + nE G)

/-- The number of an edge is an edge. -/
theorem edgeF_num (e : G.E) : edgeF G (nV G + idxE G e) = true := by
  show (decide (nV G ≤ nV G + idxE G e) && decide (nV G + idxE G e < nV G + nE G)) = true
  rw [decide_eq_true (Nat.le_add_right _ _),
    decide_eq_true (Nat.add_lt_add_left (idxE_lt G e) _)]
  rfl

/-- An edge lies from `nV` to `nV + nE`. -/
theorem edgeF_true {u : Nat} (h : edgeF G u = true) : nV G ≤ u ∧ u < nV G + nE G :=
  ⟨of_decide_eq_true (band_true h).1, of_decide_eq_true (band_true h).2⟩

/-- A node is not an edge. -/
theorem edgeF_of_lt {u : Nat} (h : u < nV G) : edgeF G u = false := by
  show (decide (nV G ≤ u) && _) = false
  rw [decide_eq_false (Nat.not_le_of_lt h)]
  rfl

/-- A library link, numbered. -/
def lkF : G.E ⊕ J'.names.Elt → Lk := lkOf (fun e => nV G + idxE G e)

/-- The links: those of the numbered points. -/
def linkF : Pt → Option Lk
  | .name x => if h : x ∈ I'.names.names then some (lkF G (G.link (.inl ⟨x, h⟩))) else none
  | .port v i => if h : v < nV G then
      (if hi : i < S.ar (G.ctrl (elemV G v h)) then
        some (lkF G (G.link (.inr ⟨elemV G v h, ⟨i, hi⟩⟩))) else none)
    else none

/-- The link of an inner name of `G`. -/
theorem linkF_name_pos {x : Nat} (hx : x ∈ I'.names.names) :
    linkF G (.name x) = some (lkF G (G.link (.inl ⟨x, hx⟩))) := dif_pos hx

/-- No link for a name outside the inner face. -/
theorem linkF_name_neg {x : Nat} (hx : x ∉ I'.names.names) : linkF G (.name x) = none :=
  dif_neg hx

/-- The link of a port of `G`. -/
theorem linkF_port_pos {v i : Nat} (h : v < nV G) (hi : i < S.ar (G.ctrl (elemV G v h))) :
    linkF G (.port v i) = some (lkF G (G.link (.inr ⟨elemV G v h, ⟨i, hi⟩⟩))) := by
  show (if h : v < nV G then _ else none) = _
  rw [dif_pos h, dif_pos hi]

/-- No link beyond the arity. -/
theorem linkF_port_neg_i {v i : Nat} (h : v < nV G) (hi : ¬ i < S.ar (G.ctrl (elemV G v h))) :
    linkF G (.port v i) = none := by
  show (if h : v < nV G then _ else none) = _
  rw [dif_pos h, dif_neg hi]

/-- No link for a non-node. -/
theorem linkF_port_neg {v i : Nat} (h : ¬ v < nV G) : linkF G (.port v i) = none := dif_neg h

/-- Every link is a numbered link of `G`. -/
theorem linkF_spec {p : Pt} {l : Lk} (h : linkF G p = some l) : ∃ r, lkF G r = l := by
  cases p with
  | name x =>
      by_cases hx : x ∈ I'.names.names
      · rw [linkF_name_pos G hx] at h; exact ⟨_, Option.some.inj h⟩
      · rw [linkF_name_neg G hx] at h; exact nomatch h
  | port v i =>
      by_cases hv : v < nV G
      · by_cases hi : i < S.ar (G.ctrl (elemV G v hv))
        · rw [linkF_port_pos G hv hi] at h; exact ⟨_, Option.some.inj h⟩
        · rw [linkF_port_neg_i G hv hi] at h; exact nomatch h
      · rw [linkF_port_neg G hv] at h; exact nomatch h

/-- The concrete link graph of `G`. -/
def toLiG : LiG S (ofNames I'.names) (ofNames J'.names) where
  ctrl := ctrlF G
  edge := edgeF G
  link := linkF G
  bound := nV G + nE G
  bound_spec := fun v hv => by
    have h1 : ¬ v < nV G := fun h =>
      Nat.not_le_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) hv
    show ((ctrlF G v).isSome || (decide (nV G ≤ v) && decide (v < nV G + nE G))) = false
    rw [ctrlF_of_ge G h1, decide_eq_false (Nat.not_lt_of_le hv)]
    cases decide (nV G ≤ v) <;> rfl
  bound_tight := by
    show nV G + nE G = 0 ∨
      ((ctrlF G (nV G + nE G - 1)).isSome || edgeF G (nV G + nE G - 1)) = true
    rcases Nat.eq_zero_or_pos (nE G) with hE | hE
    · rcases Nat.eq_zero_or_pos (nV G) with hV | hV
      · exact .inl (by rw [hV, hE])
      · refine .inr ?_
        have hlt : nV G + nE G - 1 < nV G := by rw [hE]; exact Nat.sub_lt hV Nat.one_pos
        rw [ctrlF_of_lt G hlt]
        rfl
    · refine .inr ?_
      have h1 : nV G ≤ nV G + nE G - 1 := Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right hE)
      have h2 : nV G + nE G - 1 < nV G + nE G :=
        Nat.sub_lt (Nat.lt_of_lt_of_le hE (Nat.le_add_left _ _)) Nat.one_pos
      have he : edgeF G (nV G + nE G - 1) = true := by
        show (decide _ && decide _) = true
        rw [decide_eq_true h1, decide_eq_true h2]
        rfl
      rw [he]
      cases (ctrlF G _).isSome <;> rfl
  node_edge := fun _ hv => edgeF_of_lt G (lt_of_ctrlF G hv)
  dom_name := fun x => by
    show (linkF G (.name x)).isSome = decide (x ∈ I'.names.names)
    by_cases hx : x ∈ I'.names.names
    · rw [linkF_name_pos G hx, decide_eq_true hx]; rfl
    · rw [linkF_name_neg G hx, decide_eq_false hx]; rfl
  dom_port := fun v i => by
    by_cases h : v < nV G
    · have hc : portB S (ctrlF G) v i = decide (i < S.ar (G.ctrl (elemV G v h))) := by
        unfold portB; rw [ctrlF_of_lt G h]
      rw [hc]
      by_cases hi : i < S.ar (G.ctrl (elemV G v h))
      · rw [linkF_port_pos G h hi, decide_eq_true hi]; rfl
      · rw [linkF_port_neg_i G h hi, decide_eq_false hi]; rfl
    · have hc : portB S (ctrlF G) v i = false := by unfold portB; rw [ctrlF_of_ge G h]
      rw [hc, linkF_port_neg G h]
      rfl
  cod_edge := fun _ e h => by
    obtain ⟨r, hr⟩ := linkF_spec G h
    cases r with
    | inl e' => cases hr; exact edgeF_num G e'
    | inr _ => exact nomatch hr
  cod_name := fun _ y h => by
    obtain ⟨r, hr⟩ := linkF_spec G h
    cases r with
    | inl _ => exact nomatch hr
    | inr y' => cases hr; exact decide_eq_true y'.2

/-- **The concrete bigraph numbering `G`.** -/
def ofBg : Big S (faceOf I') (faceOf J') := ⟨toPlG G, toLiG G, rfl⟩

/-- The number of a node, as a node of `ofBg G`. -/
def nodeTo (v : G.V) : (ofBg G).P.Node :=
  ⟨⟨idxV G v, idxV_lt G v⟩, by
    show (ctrlF G (idxV G v)).isSome = true
    rw [ctrlF_idxV]; rfl⟩

/-- A numbered parent is the parent read along `ofMem`. -/
theorem parF_eq (r : Parent G.V J'.width) :
    parF G r = Bg.mapParentI (Bg.IfaceIso.ofMem (same_faceOf J').1 (same_faceOf J').2)
      (idxV G) r := by
  cases r <;> rfl

/-- A port of `G`, along an equation of nodes. -/
theorem link_congr {v : G.V} (i : Fin (S.ar (G.ctrl v))) :
    ∀ (u : G.V), u = v → ∀ (hi : i.val < S.ar (G.ctrl u)),
      G.link (.inr ⟨u, ⟨i.val, hi⟩⟩) = G.link (.inr ⟨v, i⟩) := by
  intro u hu _
  subst hu
  rfl

/-- **`G` is numbered by `ofBg G`.** -/
def numbering : Big.Numbering G (ofBg G) (same_faceOf I') (same_faceOf J') where
  nodeTo := nodeTo G
  nodeFrom := fun x => elemV G x.1.val x.1.isLt
  edgeTo := fun e => (ofBg G).edgeOf (nV G + idxE G e) (edgeF_num G e)
  edgeFrom := fun x => elemE G (x.1.val - nV G)
    (Nat.sub_lt_left_of_lt_add (edgeF_true G x.2).1 (edgeF_true G x.2).2)
  node_left := fun v => elemV_idxV G v
  node_right := fun x => (ofBg G).P.node_ext (idxV_elemV G _ _)
  edge_left := fun e => (elemE_congr G (Nat.add_sub_cancel_left _ _) _ _).trans (elemE_idxE G e)
  edge_right := fun x => (ofBg G).edge_ext ((congrArg (nV G + ·) (idxE_elemE G _ _)).trans
    (Nat.add_sub_of_le (edgeF_true G x.2).1))
  ctrl_eq := fun v => ctrlF_idxV G v
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact parF_eq G (G.prnt (.inl s))
    | inr v => exact (prntF_place G (.inr v)).trans (parF_eq G _)
  link_name := fun x => linkF_name_pos G x.2
  link_port := fun v i => by
    have hi : i.val < S.ar (G.ctrl (elemV G (idxV G v) (idxV_lt G v))) := by
      rw [elemV_idxV]; exact i.isLt
    show linkF G (.port (idxV G v) i.val) = _
    rw [linkF_port_pos G (idxV_lt G v) hi]
    exact congrArg (fun r => some (lkF G r)) (link_congr G i _ (elemV_idxV G v) hi)

end OfBg

/-- **`⟦·⟧` is onto**: every abstract bigraph over `Nat` names is the class of
    a concrete one. -/
theorem Big.abs_surj {Ctrl : Type} {S : Sig Ctrl} (G : Abstract S Nat) :
    ∃ (I J : Face) (A : Big S I J), A.abs = G := by
  refine Quotient.ind (motive := fun G : Abstract S Nat => ∃ (I J : Face) (A : Big S I J),
    A.abs = G) (fun P => ?_) G
  obtain ⟨I', J', G⟩ := P
  exact ⟨faceOf I', faceOf J', OfBg.ofBg G, (OfBg.numbering G).mk_eq.symm⟩

end Bigraph.Concrete

