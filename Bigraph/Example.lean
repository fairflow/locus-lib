/-
  A worked place graph, and its layout — with the gate watched failing.

  A rule of this development: never ship a gate you have not watched
  fail.  So this file
  carries a layout that is CORRECT and a layout that is WRONG, and pins
  both verdicts by `decide`, so that the checker is known to discriminate
  rather than merely to return `true`.
-/
import Bigraph.Layout
import Bigraph.Compose

namespace Bigraph
namespace Example

/-! ## A signature

Two controls.  `room` is non-atomic and active — things happen in it and
it may contain things.  `desk` is **atomic**, so by Def 6.1 it is passive,
and by Def 7.1 it may not be a parent.  The example exercises the side
condition BiCoq's record does not have. -/

inductive C where
  | room
  | desk
deriving DecidableEq, Repr

def sig : Sig C where
  ar := fun
    | .room => 1     -- one port: the way in
    | .desk => 2     -- two ports
  atomic := fun
    | .room => false
    | .desk => true
  active := fun
    | .room => fun _ => true
    | .desk => fun h => absurd h (by simp)

/-- `desk` is atomic, hence passive — Def 6.1's parenthesis. -/
example : sig.passive .desk = true := sig.atomic_passive rfl

/-! ## The place graph

One root, no sites, two nodes: a `room` in the root, and a `desk` in the
room.

    root 0
      └── 0 : room
            └── 1 : desk
-/

def ctrl : Fin 2 → C
  | ⟨0, _⟩ => .room
  | ⟨1, _⟩ => .desk

def prnt : Place 0 (Fin 2) → Parent (Fin 2) 1
  | .inl s => s.elim0
  | .inr ⟨0, _⟩ => .inr ⟨0, by omega⟩   -- the room is in the root
  | .inr ⟨1, _⟩ => .inl ⟨0, by omega⟩   -- the desk is in the room

/-- Depth below the root: the room is at 1, the desk at 2.  Going up
    strictly decreases it, which is `acc_of_rank`'s hypothesis.  Defined
    off `.val` so it reduces without the index's bound proof getting in
    the way. -/
def depth (v : Fin 2) : Nat := v.val + 1

def scene : PlaceGraph sig 0 1 where
  V := Fin 2
  fin := Finite.ofFin 2
  ctrl := ctrl
  prnt := prnt
  acyclic := by
    refine acc_of_rank prnt depth ?_
    intro p c h
    match c, p, h with
    | ⟨1, _⟩, ⟨0, _⟩, _ => simp [depth]
  atomic_childless := by
    intro v w h
    match w, v, h with
    | .inr ⟨1, _⟩, ⟨0, _⟩, _ => rfl

/-- The two nodes, named, so that later statements do not have to
    re-derive that `scene.V` is `Fin 2`. -/
def roomN : scene.V := ⟨0, by decide⟩
def deskN : scene.V := ⟨1, by decide⟩
def root0 : Fin 1 := ⟨0, by decide⟩

/-! ## Layout

A shallow map from cells to boxes.  The root is the canvas; the room is
inside it; the desk is inside the room. -/

def good : Layout scene
  | .root _ => ⟨0, 0, 400, 300⟩
  | .node ⟨0, _⟩ => ⟨20, 20, 360, 260⟩    -- the room, inset in the canvas
  | .node ⟨1, _⟩ => ⟨40, 40, 120, 80⟩     -- the desk, inside the room
  | .site s => s.elim0

/-- **It respects the place graph**, checked rather than asserted. -/
theorem good_ok : Respects scene good :=
  respects_of_respectsB (by decide)

/-- And therefore the desk is inside the *root*, not merely inside the
    room — by `respects_ancestor`, without anyone checking that pair. -/
theorem desk_in_root :
    (good (.root root0)).Contains (good (.node deskN)) :=
  respects_ancestor good_ok (.step rfl (.parent (.inr deskN) rfl))

/-! ## The gate, watched failing

The desk moved out of the room.  Everything else is unchanged, and the
containment it breaks is one level down — exactly the case a renderer gets
wrong. -/

def bad : Layout scene
  | .root _ => ⟨0, 0, 400, 300⟩
  | .node ⟨0, _⟩ => ⟨20, 20, 360, 260⟩
  | .node ⟨1, _⟩ => ⟨300, 200, 200, 200⟩   -- hangs out of the room
  | .site s => s.elim0

/-- **The checker rejects it.**  This is the half of the gate that matters:
    without it, `respectsB` returning `true` would be evidence of nothing. -/
theorem bad_rejected : respectsB scene bad = false := by decide

/-- And the breach is real, not an artefact of the checker: the desk's box
    is genuinely not inside the room's. -/
theorem bad_really_escapes :
    ¬ (bad (.node roomN)).Contains (bad (.node deskN)) := by
  decide

/-! ## The axiom pin

The convention here: PROVED means sorry-free with a pinned axiom set.  The
whole of this directory sits on `propext` and `Quot.sound` — no
`Classical.choice`, which is the bound the rest of the project holds to.  If
an axiom outside a bound arrives, the build stops here; needing fewer never
stops it (`#axioms_within`, `Meta/Audit.lean`). -/












end Example
end Bigraph
