/-
  Bigraphs — Jensen and Milner's definitions (TR-580), formalised.

  Source: [JM04], Jensen & Milner, *Bigraphs and mobile processes
  (revised)*, UCAM-CL-TR-580, 2004 (see `REFERENCES.md`).  Every
  definition below carries the number of the definition it formalises.
  Where this file departs from the report it says so and says why.

  WHAT THIS IS FOR.  locus is a term calculus that RESEMBLES a bigraph;
  it differs from one in three ways (no arities, a total tensor, no
  support).  This directory is the real thing, built so that
  those three can become theorems rather than caveats, and so that a
  spatial notation has an actual place structure underneath it.

  REPRESENTATION CHOICES, and the evidence for them.

  * Node and edge sets are TYPES carrying an explicit `Finite` record, not
    ordinals.  In TR-580 they are finite sets, and the node set of a
    composite is the disjoint union `V₀ ⨄ V₁` — so making them types lets
    the composite's node set be literally `V₀ ⊕ V₁`, which discharges the
    side condition that composition needs disjoint node sets BY THE TYPE
    rather than as a hypothesis to carry and re-establish.  [BiCoq] gives
    this as its reason for using finTypes, and it is the one thing it
    reports as coming free.

  * Widths are `Fin m` / `Fin n`: in TR-580 widths are finite ordinals,
    so sites and roots are identified by position.  Names are identified
    by name, not position, which is why they are a separate, list-backed
    construction below.

  * Acyclicity is `Acc`.  [BiCoq] reports that encoding it by well-founded
    accessibility was one of the two cheap parts, because it composes
    structurally.  Taking the reported success.

  * Links are given IDENTITY (an edge set), not defined as equivalence
    classes over points.  This is TR-580's own correction ([JM04, §8,
    footnote 5]): an earlier presentation by equivalence classes was
    dropped because it made RPOs and IPOs much harder to construct and
    characterise.  A recorded negative result about representation, taken.
-/

namespace Bigraph

/-! ## Names

In TR-580 the names of an interface are identified by name rather than by
position ([JM04, §8]), and that is exactly why the tensor product is
partial: it needs disjoint interfaces.  So names get their own
construction, kept apart from the positional widths. -/

/-- A finite set of names, as a duplicate-free list.  BiCoq's `NoDupList`,
    for the same reason: a `List` with `Nodup` is the cheapest finite set
    that still has decidable membership and no library dependency. -/
structure NameSet (Name : Type) where
  names : List Name
  nodup : names.Nodup
deriving Repr

namespace NameSet

variable {Name : Type}

/-- The elements of a name set, as a type. -/
abbrev Elt (X : NameSet Name) : Type := { x : Name // x ∈ X.names }

/-- The empty name set. -/
def empty : NameSet Name := ⟨[], List.nodup_nil⟩

instance : EmptyCollection (NameSet Name) := ⟨empty⟩

/-- Membership, so that disjointness can be stated. -/
instance : Membership Name (NameSet Name) := ⟨fun X x => x ∈ X.names⟩

/-- Two name sets are disjoint when they share no name.  **This is the
    side condition that makes the tensor product partial** (Def 9.3). -/
def Disjoint (X Y : NameSet Name) : Prop := ∀ x, x ∈ X.names → x ∉ Y.names

theorem disjoint_comm {X Y : NameSet Name} (h : Disjoint X Y) : Disjoint Y X :=
  fun x hx hy => h x hy hx

theorem disjoint_empty_left (X : NameSet Name) : Disjoint (empty : NameSet Name) X :=
  fun _ hx => absurd hx (List.not_mem_nil)

end NameSet

/-! ## Finiteness

TR-580 requires the node set V to be **finite** ([JM04, Def. 7.1]).
Finiteness is carried explicitly
rather than by a `Fintype` class, because the library has no dependencies
and because composition has to produce the enumeration of a sum. -/

/-- A type with a complete, duplicate-free enumeration and decidable
    equality — BiCoq's *finType*, which in MathComp is an `eqType` with an
    enumeration.  The cheapest finite-set structure that still supports the
    checker in `Bigraph/Layout.lean`, and the drawing in `Bigraph/Render.lean`,
    which must tell two nodes apart. -/
structure Finite (V : Type) where
  elems    : List V
  complete : ∀ v : V, v ∈ elems
  nodup    : elems.Nodup
  decEq    : DecidableEq V

namespace Finite

/-- Ordinals are finite. -/
def ofFin (n : Nat) : Finite (Fin n) where
  elems := List.finRange n
  complete := List.mem_finRange
  nodup := List.nodup_finRange n
  decEq := inferInstance

/-- **A disjoint union of finite types is finite** — and this is the
    construction composition needs.  Note what it buys: the node set of a
    composite is `V₀ ⊕ V₁`, so TR-580's side condition that the two node
    sets be disjoint is discharged BY THE TYPE.  There is no
    disjointness hypothesis to carry, which is BiCoq's reported reason for
    making node sets finTypes. -/
def sum {A B : Type} (a : Finite A) (b : Finite B) : Finite (A ⊕ B) where
  elems := a.elems.map .inl ++ b.elems.map .inr
  complete := by
    intro v
    cases v with
    | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, a.complete x, rfl⟩)
    | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y, b.complete y, rfl⟩)
  nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact a.nodup.map Sum.inl (fun x y hne h => hne (by simpa using h))
    · exact b.nodup.map Sum.inr (fun x y hne h => hne (by simpa using h))
    · intro p hp q hq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
      simp
  decEq := @instDecidableEqSum _ _ a.decEq b.decEq

end Finite

/-! ## Signatures

**Definition 6.1** ([JM04]), in outline: a (pure) signature `K` is a set of
controls.  It assigns each control `K` an arity `ar(K)`, a finite ordinal;
it says which controls are atomic, and which non-atomic controls are
active.  A control that is not active is passive; in particular every
atomic control is passive.

Note the shape, which is easy to get wrong and which a source check
corrected here: **atomic is not a third status.**  Atomicity is decided
first; activity is predicated ONLY of the non-atomic controls; passive is
the complement and includes every atomic control.  `Sig.active` below
therefore takes a proof of non-atomicity, which makes the wrong reading
untypeable. -/

/-- A pure signature (Def 6.1). -/
structure Sig (Ctrl : Type) where
  /-- `ar K` — the arity, a finite ordinal. -/
  ar     : Ctrl → Nat
  /-- Which controls are atomic. -/
  atomic : Ctrl → Bool
  /-- Which of the NON-ATOMIC controls are active.  The hypothesis is
      TR-580's: activity is predicated only of non-atomic controls. -/
  active : (K : Ctrl) → atomic K = false → Bool

namespace Sig

variable {Ctrl : Type} (S : Sig Ctrl)

/-- Passive means not active, and every atomic control is passive
    (Def 6.1).  Derived, not stored — so it cannot drift from
    `active`. -/
def passive (K : Ctrl) : Bool :=
  if h : S.atomic K = false then !(S.active K h) else true

/-- Every atomic control is passive — the parenthesis of Def 6.1, as a
    theorem rather than a convention. -/
theorem atomic_passive {K : Ctrl} (h : S.atomic K = true) : S.passive K = true := by
  simp [passive, h]

/-- Active and passive are exclusive, for a non-atomic control. -/
theorem active_not_passive {K : Ctrl} (h : S.atomic K = false) :
    S.passive K = !(S.active K h) := by
  simp [passive, h]

end Sig

/-! ## Place graphs

**Definition 7.1** ([JM04]), in outline: a place graph
`A = (V, ctrl, prnt) : m→n` consists of finite ordinals `m` (inner width)
and `n` (outer width), a finite node set `V`, the assignment of controls
`ctrl : V→K`, and the parent function `prnt : m ⨄ V → V ⨄ n`, subject to
two conditions:
`prnt` is acyclic (`prntᵏ(v) ≠ v` for every `k > 0` and `v ∈ V`), and no
node with an atomic control is a parent.

Both side conditions are carried.  BiCoq omits the second (it has no notion
of atomic), so this is one place where the formalisation is stricter than
the Coq development and faithful to the report. -/

/-- A place, in TR-580's sense: a site or a node, that is, an element of
    the domain of the parent map ([JM04, §7]). -/
abbrev Place (m : Nat) (V : Type) : Type := Fin m ⊕ V

/-- The codomain of the parent map: nodes and roots. -/
abbrev Parent (V : Type) (n : Nat) : Type := V ⊕ Fin n

/-- `Above prnt p c` — `p` is the parent of `c`.  Stated as a relation so
    that acyclicity can be `Acc`: `Acc (Above prnt) v` unfolds to "the
    parent of `v` is accessible", so accessibility of every node is
    exactly the finiteness of every upward parent chain. -/
def Above {m n : Nat} {V : Type} (prnt : Place m V → Parent V n) (p c : V) : Prop :=
  prnt (.inr c) = .inl p

/-- **Acyclicity from a rank.**  The standard way to discharge Def 7.1's
    side condition: exhibit anything that strictly decreases going up.
    TR-580 states acyclicity as `prntᵏ(v) ≠ v`; this is the constructive
    certificate for it, and it is what an example or a generator supplies. -/
theorem acc_of_rank {m n : Nat} {V : Type}
    (prnt : Place m V → Parent V n) (rank : V → Nat)
    (h : ∀ p c, Above prnt p c → rank p < rank c) :
    ∀ v, Acc (Above prnt) v := by
  have key : ∀ k v, rank v ≤ k → Acc (Above prnt) v := by
    intro k
    induction k with
    | zero =>
        intro v hv
        exact Acc.intro _ (fun p hp => absurd (h p v hp) (by omega))
    | succ k ih =>
        intro v hv
        exact Acc.intro _ (fun p hp => ih p (by have := h p v hp; omega))
  intro v
  exact key (rank v) v (Nat.le_refl _)

/-- A place graph `A : m → n` over a signature (Def 7.1). -/
structure PlaceGraph {Ctrl : Type} (S : Sig Ctrl) (m n : Nat) where
  /-- The node set.  A TYPE rather than an ordinal, so that composition's
      `V₀ ⨄ V₁` is literal and TR-580's disjointness side condition is
      discharged by the type instead of carried as a hypothesis. -/
  V      : Type
  /-- The node set is **finite** (Def 7.1). -/
  fin    : Finite V
  /-- `ctrl : V → K`. -/
  ctrl   : V → Ctrl
  /-- `prnt : m ⨄ V → V ⨄ n`. -/
  prnt   : Place m V → Parent V n
  /-- **Acyclic**: every upward parent chain terminates. -/
  acyclic : ∀ v, Acc (Above prnt) v
  /-- **No atomic node is a parent.**  The second side condition of
      Def 7.1, which BiCoq does not have. -/
  atomic_childless :
    ∀ (v : V) (w : Place m V),
      prnt w = .inl v → S.atomic (ctrl v) = false

namespace PlaceGraph

variable {Ctrl : Type} {S : Sig Ctrl} {m n : Nat}

/-- **Definition 7.3**: a node or root is barren when nothing has it as
    parent. -/
def Barren (A : PlaceGraph S m n) (p : Parent A.V n) : Prop :=
  ∀ w, A.prnt w ≠ p

/-- **Definition 7.3**: siblings are places with a common parent. -/
def Siblings (A : PlaceGraph S m n) (w₁ w₂ : Place m A.V) : Prop :=
  A.prnt w₁ = A.prnt w₂

/-- **Proposition 7.6**, first half: a place graph is epi exactly when
    none of its roots is barren.  Taken as the definition of the property,
    to be related to categorical epi once composition is in place. -/
def NoBarrenRoot (A : PlaceGraph S m n) : Prop :=
  ∀ r : Fin n, ¬ A.Barren (.inr r)

/-- **Proposition 7.6**, second half: a place graph is mono exactly when
    no two of its sites are siblings. -/
def NoSiblingSites (A : PlaceGraph S m n) : Prop :=
  ∀ s₁ s₂ : Fin m, A.Siblings (.inl s₁) (.inl s₂) → s₁ = s₂

end PlaceGraph

/-! ## Link graphs

**Definition 8.1** ([JM04]), in outline: a link graph
`A = (V, E, ctrl, link) : X→Y` consists of finite sets `X` (inner names),
`Y` (outer names), `V` (nodes) and `E` (edges), the assignment of
controls `ctrl : V→K`, and the link function `link : X ⨄ P → E ⨄ Y`,
where the ports of
`A` are `P ≝ Σ_{v∈V} ar(ctrl(v))`.

`P` is a dependent sum, and Lean writes it as one.  Ports are therefore
positional per node, which is TR-580's reading; [ACS24] treats ports as
unordered, and the two texts do not reconcile.  Following TR-580. -/

/-- `P ≝ Σ_{v∈V} ar(ctrl(v))` — the ports (Def 8.1).  Literally TR-580's
    dependent sum. -/
abbrev Port {Ctrl : Type} (S : Sig Ctrl) (V : Type) (ctrl : V → Ctrl) : Type :=
  (v : V) × Fin (S.ar (ctrl v))

/-- A link graph `A : X → Y` over a signature (Def 8.1). -/
structure LinkGraph {Ctrl Name : Type} (S : Sig Ctrl) (X Y : NameSet Name) where
  V     : Type
  E     : Type
  finV  : Finite V
  finE  : Finite E
  ctrl  : V → Ctrl
  /-- `link : X ⨄ P → E ⨄ Y`.  TR-580 calls the domain the **points** and
      the codomain the **links**. -/
  link  : X.Elt ⊕ Port S V ctrl → E ⊕ Y.Elt

namespace LinkGraph

variable {Ctrl Name : Type} {S : Sig Ctrl} {X Y : NameSet Name}

/-- The points of a link graph: its inner names and its ports. -/
abbrev Point (A : LinkGraph S X Y) : Type := X.Elt ⊕ Port S A.V A.ctrl

/-- The links: its edges and its outer names. -/
abbrev Link (A : LinkGraph S X Y) : Type := A.E ⊕ Y.Elt

/-- **Definition 8.2**: a link is idle when no point is mapped to it. -/
def Idle (A : LinkGraph S X Y) (l : A.Link) : Prop := ∀ p, A.link p ≠ l

/-- **Definition 8.2**: a link graph is lean when none of its edges is
    idle.  Names may be idle, and TR-580 §8 notes that idle names are
    sometimes needed; edges may not usefully be. -/
def Lean (A : LinkGraph S X Y) : Prop := ∀ e : A.E, ¬ A.Idle (.inl e)

/-- **Definition 8.2**: peers are two distinct points with the same
    link. -/
def Peers (A : LinkGraph S X Y) (p q : A.Point) : Prop :=
  p ≠ q ∧ A.link p = A.link q

end LinkGraph

/-! ## Interfaces and bigraphs

**Definition 9.1**: the objects (interfaces) are pairs `I = ⟨m,X⟩`; and
**Definition 6.2**: a bigraph is a place graph and a link graph sharing
their node set and control map, which is exactly when TR-580 §6 allows
the two to be combined.

That sharing condition is carried here as definitional equality of the two
components' `nv` and `ctrl`, which is why `Bg` takes them as fields and
builds its constituents from them rather than pairing two independent
structures. -/

/-- An interface `⟨m, X⟩` (Def 9.1): a width and a finite set of names. -/
structure Iface (Name : Type) where
  width : Nat
  names : NameSet Name

namespace Iface

variable {Name : Type}

/-- §9: the origin `ϵ`, which is both the empty name set and width 0. -/
def origin : Iface Name := ⟨0, NameSet.empty⟩

/-- §9: the interface `⟨0,X⟩`, written `X` for short. -/
def ofNames (X : NameSet Name) : Iface Name := ⟨0, X⟩

/-- §9: the interface `⟨m,∅⟩`, written `m` for short. -/
def ofWidth (m : Nat) : Iface Name := ⟨m, NameSet.empty⟩

end Iface

/-- A concrete pure bigraph `G : I → J` (Def 6.2).

    The node set and control map are shared between the two constituents by
    construction, discharging §6's combination condition definitionally. -/
structure Bg {Ctrl Name : Type} (S : Sig Ctrl) (I J : Iface Name) where
  V    : Type
  E    : Type
  finV : Finite V
  finE : Finite E
  ctrl : V → Ctrl
  prnt : Place I.width V → Parent V J.width
  link : I.names.Elt ⊕ Port S V ctrl → E ⊕ J.names.Elt
  acyclic : ∀ v, Acc (Above prnt) v
  atomic_childless :
    ∀ (v : V) (w : Place I.width V),
      prnt w = .inl v → S.atomic (ctrl v) = false

namespace Bg

variable {Ctrl Name : Type} {S : Sig Ctrl} {I J : Iface Name}

/-- `Gᴾ` — the place-graph constituent (Def 6.2). -/
def toPlace (G : Bg S I J) : PlaceGraph S I.width J.width where
  V := G.V
  fin := G.finV
  ctrl := G.ctrl
  prnt := G.prnt
  acyclic := G.acyclic
  atomic_childless := G.atomic_childless

/-- `Gᴸ` — the link-graph constituent (Def 6.2). -/
def toLink (G : Bg S I J) : LinkGraph S I.names J.names where
  V := G.V
  E := G.E
  finV := G.finV
  finE := G.finE
  ctrl := G.ctrl
  link := G.link

/-- The two constituents share their node set — §6's combination
    condition, true by construction. -/
theorem constituents_share_nodes (G : Bg S I J) :
    G.toPlace.V = G.toLink.V := rfl

/-- …and their control map. -/
theorem constituents_share_ctrl (G : Bg S I J) :
    G.toPlace.ctrl = G.toLink.ctrl := rfl

end Bg

end Bigraph
