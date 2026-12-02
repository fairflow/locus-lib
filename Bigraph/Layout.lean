/-
  Layout over a place graph.

  The design claim this file discharges: **a formal notion of place helps
  with defining layout, and a shallow map to coordinates is all that is
  needed.**  Layout is not part of the semantics and does not belong in
  it; it is a function ON the semantics.  What the place graph buys is
  that the function can be held to a condition — a child is drawn inside
  its parent — and that condition is then inherited all the way down, by
  a theorem rather than by a renderer's discipline.

  This is the answer to an objection raised in an earlier project: that
  spatial arrangement is presentation and does not belong at L1 at all.
  Agreed, and it is not here: L1 has the
  parent map, and `Layout` is a separate, shallow thing that L1 constrains.
-/
import Bigraph.Basic

namespace Bigraph

/-! ## Boxes -/

/-- An axis-aligned box.  Integer coordinates: a layout is a shallow map,
    and nothing here needs more. -/
structure Rect where
  x : Int
  y : Int
  w : Nat
  h : Nat
deriving Repr, DecidableEq

namespace Rect

/-- `r.right` and `r.bottom` — the far edges. -/
def right  (r : Rect) : Int := r.x + r.w
def bottom (r : Rect) : Int := r.y + r.h

/-- `outer.Contains inner` — `inner` sits within `outer`. -/
def Contains (outer inner : Rect) : Prop :=
  outer.x ≤ inner.x ∧ outer.y ≤ inner.y ∧
  inner.right ≤ outer.right ∧ inner.bottom ≤ outer.bottom

instance (outer inner : Rect) : Decidable (outer.Contains inner) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem contains_refl (r : Rect) : r.Contains r :=
  ⟨Int.le_refl _, Int.le_refl _, Int.le_refl _, Int.le_refl _⟩

theorem contains_trans {a b c : Rect} (hab : a.Contains b) (hbc : b.Contains c) :
    a.Contains c :=
  ⟨Int.le_trans hab.1 hbc.1,
   Int.le_trans hab.2.1 hbc.2.1,
   Int.le_trans hbc.2.2.1 hab.2.2.1,
   Int.le_trans hbc.2.2.2 hab.2.2.2⟩

end Rect

/-! ## Cells — the things that occupy space

A place graph's parent map runs `m ⨄ V → V ⨄ n`.  The things that can be
drawn are therefore the sites, the nodes and the roots: the union of the
map's domain and codomain. -/

/-- Something occupying space in a drawing of a place graph. -/
inductive Cell (m : Nat) (V : Type) (n : Nat) where
  | site : Fin m → Cell m V n
  | node : V     → Cell m V n
  | root : Fin n → Cell m V n
deriving Repr

namespace Cell

/-- A place (site or node) as a cell. -/
def ofPlace {m n : Nat} {V : Type} : Place m V → Cell m V n
  | .inl s => .site s
  | .inr v => .node v

/-- A parent (node or root) as a cell. -/
def ofParent {m n : Nat} {V : Type} : Parent V n → Cell m V n
  | .inl v => .node v
  | .inr r => .root r

end Cell

/-! ## Layouts -/

variable {Ctrl : Type} {S : Sig Ctrl} {m n : Nat}

/-- A layout of a place graph: **a shallow map from cells to boxes**, and
    nothing else.  No semantics, no constraint yet — the constraint is
    `Respects` below. -/
abbrev Layout (A : PlaceGraph S m n) : Type := Cell m A.V n → Rect

/-- The one condition a layout must meet: **every place is drawn inside
    its parent.**  Everything else about a drawing is free. -/
def Respects (A : PlaceGraph S m n) (L : Layout A) : Prop :=
  ∀ w : Place m A.V,
    (L (Cell.ofParent (A.prnt w))).Contains (L (Cell.ofPlace w))

/-! ## What the place graph buys

The point of the exercise.  A renderer that meets the condition *one level
at a time* gets containment *at every depth*, and it is a theorem. -/

/-- `AboveStar A p c` — `p` is `c`'s parent, or an ancestor of it.  The
    reflexive-transitive closure of `Above`, on places.

    **No green slime.**  The obvious spelling puts `A.prnt w` in the
    conclusion's index, and `A.prnt` is a projection applied to a variable:
    not invertible, so `cases` cannot decompose it and every proof over the
    family transports across an equation the unifier will not solve.  The
    parent is therefore a free index `p` with `A.prnt w = p` as a
    HYPOTHESIS — McBride's rule, and the same device `SamePoint` uses for
    the node of a port. -/
inductive AboveStar (A : PlaceGraph S m n) :
    Parent A.V n → Place m A.V → Prop where
  /-- The parent of a place is above it. -/
  | parent {p : Parent A.V n} (w : Place m A.V) (h : A.prnt w = p) :
      AboveStar A p w
  /-- …and above is transitive through a node. -/
  | step {v : A.V} {w : Place m A.V} {p : Parent A.V n}
      (h : A.prnt (.inr v) = p) :
      AboveStar A (.inl v) w → AboveStar A p w

/-- **Containment is inherited.**  A layout that puts each place inside its
    immediate parent puts each place inside *every* ancestor — so a
    renderer only ever has to get one level right.

    This is what having a formal notion of place does for layout: the
    nesting discipline is a consequence of the parent map, not a property
    the drawing code has to maintain. -/
theorem respects_ancestor
    {A : PlaceGraph S m n} {L : Layout A} (h : Respects A L)
    {p : Parent A.V n} {w : Place m A.V} (hp : AboveStar A p w) :
    (L (Cell.ofParent p)).Contains (L (Cell.ofPlace w)) := by
  induction hp with
  | parent w hq => exact hq ▸ h w
  | step hq _ ih => exact hq ▸ Rect.contains_trans (h (.inr _)) ih

/-- A drawing is **sound** when it respects the parent map.  Named so that
    a renderer can carry the proof rather than the intention. -/
abbrev Sound (A : PlaceGraph S m n) (L : Layout A) : Prop := Respects A L

/-! ## Deciding it

The condition is decidable for a place graph with finitely many places,
which is all of them.  A renderer can therefore be *checked* rather than
trusted — trust the checker, not the producer. -/

/-- Every place of a place graph, as a list: the sites then the nodes. -/
def places (A : PlaceGraph S m n) : List (Place m A.V) :=
  (List.finRange m).map .inl ++ A.fin.elems.map .inr

/-- The check a renderer's output is put through. -/
def respectsB (A : PlaceGraph S m n) (L : Layout A) : Bool :=
  (places A).all fun w =>
    decide ((L (Cell.ofParent (A.prnt w))).Contains (L (Cell.ofPlace w)))

/-- **The checker is sound**: if the check passes, the layout respects the
    place graph.  `places` is complete — every site and every node is in
    it — which is what makes this an iff rather than one direction. -/
theorem respects_of_respectsB {A : PlaceGraph S m n} {L : Layout A}
    (h : respectsB A L = true) : Respects A L := by
  intro w
  have hmem : w ∈ places A := by
    cases w with
    | inl s =>
        exact List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
    | inr v =>
        exact List.mem_append_right _ (List.mem_map.mpr ⟨v, A.fin.complete v, rfl⟩)
  have := List.all_eq_true.mp h w hmem
  exact of_decide_eq_true this

end Bigraph
