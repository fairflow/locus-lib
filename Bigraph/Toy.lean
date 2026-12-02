/-
  **The toy of Chapter II** (the tutorial's chapter on dynamics, §4–§5): two panels
  whose activity a toggle switches, and a set of numbers kept as a linked
  list, in the terms of the simulator `BigraphSim`.  Every claim the chapter
  makes about the toy is a theorem below, checked by kernel evaluation; the
  figures are drawn from these terms by `BigraphDraw.lean`, and the problem
  book for Chapter II (`Bigraph/Problems/ChII.lean`) uses them too.
-/
import BigraphSim.Run
import BigraphSim.Term
import Meta.Audit

namespace ToyFig

open Bigraph BigraphSim

/-- **The toy's controls.** -/
inductive Toy where
  | shown | hidden | toggle | ping | pong
  | list | head | cell (v : Nat) | stop | add (v : Nat) | scan (v : Nat)
  deriving DecidableEq

/-- Ports: `head`, `stop` and `scan` have one; a `cell` has two, `self` and
    `next`. -/
def Toy.ar : Toy → Nat
  | .head | .stop | .scan _ => 1
  | .cell _ => 2
  | _ => 0

/-- The panels and the list hold things; everything else is atomic. -/
def Toy.atomic : Toy → Bool
  | .shown | .hidden | .list => false
  | _ => true

/-- **Activity**: `hidden` is passive, every other container active. -/
def Toy.active : (c : Toy) → Toy.atomic c = false → Bool
  | .hidden, _ => false
  | _, _ => true

/-- The toy signature. -/
def toy : Sig Toy := ⟨Toy.ar, Toy.atomic, Toy.active⟩

/-- A control as Lean writes it. -/
def toyS : Toy → String
  | .shown => "shown" | .hidden => "hidden" | .toggle => "toggle" | .ping => "ping"
  | .pong => "pong" | .list => "list" | .head => "head" | .cell v => s!"cell {v}"
  | .stop => "stop" | .add v => s!"add {v}" | .scan v => s!"scan {v}"

instance : ToString Toy := ⟨toyS⟩

/-- Terms: a node (control, link names, children), an atom, a site. -/
def nd (c : Toy) (ls : List String) (kids : List (Tm Toy)) : Tm Toy := .node c ls kids
def at_ (c : Toy) (ls : List String := []) : Tm Toy := .node c ls []
def st (i : Nat) : Tm Toy := .site i

/-- **Toggle**: the request swaps the two panels' controls; each panel's
    contents go with it (`η = [0, 1]`). -/
def toggleRule : RuleD Toy where
  redex := Tm.compile [] [[at_ .toggle, nd .shown [] [st 0], nd .hidden [] [st 1]]]
  reactum := Tm.compile [] [[nd .hidden [] [st 0], nd .shown [] [st 1]]]
  eta := [0, 1]

/-- **Ping**: a `ping` becomes a `pong`, wherever the context is active. -/
def pingRule : RuleD Toy where
  redex := Tm.compile [] [[at_ .ping]]
  reactum := Tm.compile [] [[at_ .pong]]
  eta := []

/-- **Add `v`** starts a scan at the head. -/
def start (v : Nat) : RuleD Toy where
  redex := Tm.compile [("p", 0)] [[at_ (.add v), at_ .head ["p"]]]
  reactum := Tm.compile [("p", 0)] [[at_ .head ["p"], at_ (.scan v) ["p"]]]
  eta := []

/-- **Found**: the scan meets a cell holding `v`; it ends, and nothing is added. -/
def hit (v : Nat) : RuleD Toy where
  redex := Tm.compile [("p", 0), ("q", 1)] [[at_ (.scan v) ["p"], at_ (.cell v) ["p", "q"]]]
  reactum := Tm.compile [("p", 0), ("q", 1)] [[at_ (.cell v) ["p", "q"]]]
  eta := []

/-- **Passed**: the scan meets a cell holding `w`, and moves to its `next`.
    Instantiated only for `w ≠ v` (`rules`). -/
def skip (v w : Nat) : RuleD Toy where
  redex := Tm.compile [("p", 0), ("q", 1)] [[at_ (.scan v) ["p"], at_ (.cell w) ["p", "q"]]]
  reactum := Tm.compile [("p", 0), ("q", 1)] [[at_ (.cell w) ["p", "q"], at_ (.scan v) ["q"]]]
  eta := []

/-- **The end**: the scan reaches `stop`; a cell holding `v` is put before
    it, linked to it by a new edge `q`. -/
def atEnd (v : Nat) : RuleD Toy where
  redex := Tm.compile [("p", 0)] [[at_ (.scan v) ["p"], at_ .stop ["p"]]]
  reactum := Tm.compile [("p", 0)] [[at_ (.cell v) ["p", "q"], at_ .stop ["q"]]]
  eta := []

/-- The values the families are instantiated at. -/
def vals : List Nat := [1, 2, 3]

/-- **The rules**: toggle, ping, and the list's families at `vals`, `skip v w`
    only where `w ≠ v`. -/
def rules : List (RuleD Toy) := [toggleRule, pingRule] ++ vals.flatMap fun v =>
  [start v, hit v, atEnd v] ++ (vals.filter (· != v)).map (skip v)

/-- Run the rules from `d`, firing a reaction when it is the only one. -/
def go (d : BD Toy) : Run.Trace Toy :=
  Run.run toy rules (Run.autoUnique fun _ => true) (fun _ => false) 8 d

/-- Where a run ends. -/
def final (t : Run.Trace Toy) : BD Toy := t.states.getLast?.getD ⟨0, [], [], [], []⟩

/-- The first node whose control satisfies `p`. -/
def findCtl (d : BD Toy) (p : Toy → Bool) : Option Nat :=
  (List.range d.n).find? fun v => (d.ctrl v).any p

/-- **A request**, placed by the environment: in region 0, or inside the
    first node of control `c₀`. -/
def placeTop (d : BD Toy) (c : Toy) : BD Toy := { d with items := d.items ++ [.node c (.root 0) []] }
def placeIn (d : BD Toy) (c₀ c : Toy) : BD Toy :=
  match findCtl d (· == c₀) with
  | some v => { d with items := d.items ++ [.node c (.node v) []] }
  | none => d

/-- The controls inside the first node of control `c`. -/
def kidsOf (d : BD Toy) (c : Toy) : List Toy :=
  match findCtl d (· == c) with
  | some v => (List.range d.n).filterMap fun w => if d.parOf w == some (.node v) then d.ctrl w else none
  | none => []

/-- The link of port `i` of node `v`. -/
def linkOf (d : BD Toy) (v i : Nat) : Option Bigraph.Concrete.Lk := (d.ports v).bind (·[i]?)

/-- The cell whose `self` is on the link `l`. -/
def cellAt (d : BD Toy) (l : Bigraph.Concrete.Lk) : Option Nat :=
  (List.range d.n).find? fun v =>
    (match d.ctrl v with | some (.cell _) => true | _ => false) && linkOf d v 0 == some l

/-- Follow the list from the link `l`, at most `f` cells. -/
def follow (d : BD Toy) : Nat → Bigraph.Concrete.Lk → List Nat
  | 0, _ => []
  | f + 1, l => match cellAt d l with
    | some v => match d.ctrl v, linkOf d v 1 with
      | some (.cell x), some l' => x :: follow d f l'
      | _, _ => []
    | none => []

/-- **The list's values**, read from `head` along the links. -/
def walk (d : BD Toy) : List Nat :=
  match findCtl d (· == .head) with
  | some h => match linkOf d h 0 with
    | some l => follow d d.n l
    | none => []
  | none => []

/-- Two panels, the first shown, each holding a `ping`. -/
def panels : BD Toy := Tm.compile [] [[nd .shown [] [at_ .ping], nd .hidden [] [at_ .ping]]]

/-- The run from `panels`, and where it ends. -/
def pinged : BD Toy := final (go panels)

/-- Then the toggle: the request placed beside the panels. -/
def toggled : BD Toy := placeTop pinged .toggle

/-- The list `1, 3`. -/
def list13 : BD Toy := Tm.compile []
  [[nd .list [] [at_ .head ["p0"], at_ (.cell 1) ["p0", "p1"], at_ (.cell 3) ["p1", "p2"],
    at_ .stop ["p2"]]]]

/-- `add 2` and `add 3`, each placed in the list. -/
def add2 : BD Toy := placeIn list13 .list (.add 2)
def add3 : BD Toy := placeIn list13 .list (.add 3)

/-- `add 2` twice at once, in the list `1` (one cell, so that a scan can be
    behind the other's append, and the interleavings stay few enough for
    the kernel). -/
def list1 : BD Toy := Tm.compile [] [[nd .list [] [at_ .head ["p0"], at_ (.cell 1) ["p0", "p1"], at_ .stop ["p1"]]]]
def add2twice : BD Toy := placeIn (placeIn list1 .list (.add 2)) .list (.add 2)

/-- Every state where nothing more reacts, reached from `a` within `f`
    reactions, over every interleaving. -/
def terminals : Nat → BD Toy → List (BD Toy)
  | 0, a => [a]
  | f + 1, a => match Match.step toy rules a with
    | [] => [a]
    | ss => ss.flatMap fun x => terminals f x.2.2

/-- Every rule is a good rule. -/
theorem rules_good : rules.all (·.check toy) = true := by decide +kernel

/-- In `panels` exactly one reaction is possible: the shown `ping`. After
    it, the hidden `ping` is still there, and nothing reacts. -/
theorem shown_reacts : (Match.step toy rules panels).length = 1 ∧ kidsOf pinged .shown = [.pong] ∧
    kidsOf pinged .hidden = [.ping] ∧ (Match.step toy rules pinged).isEmpty = true := by
  decide +kernel

/-- Why the hidden `ping` does not react, as the matcher reads it. -/
theorem hidden_waits : (Match.whyNot toy (fun r => rules.contains r) pingRule pinged).head? =
    some "a passive control above the match blocks it (the context is not active)" := by
  decide +kernel

/-- After the toggle, the waiting `ping` reacts: two reactions, and both
    panels hold a `pong`. -/
theorem toggle_releases : (go toggled).fired.length = 2 ∧ kidsOf (final (go toggled)) .shown = [.pong] ∧
    kidsOf (final (go toggled)) .hidden = [.pong] := by
  decide +kernel

/-- Each run is a chain of certified reactions (`Run.run_sound`). -/
theorem toggle_certified : Run.Chain (Run.Certified toy rules) (go toggled).states :=
  Run.run_sound _ _ 8 _ ⟨by decide +kernel, rfl, rfl⟩

/-- `add 2` walks past 1 and 3 and appends: four reactions, the list `1, 3, 2`. -/
theorem add_absent : (go add2).fired.length = 4 ∧ walk (final (go add2)) = [1, 3, 2] := by
  decide +kernel

/-- `add 3` finds 3 and adds nothing: three reactions, the list `1, 3`. -/
theorem add_present : (go add3).fired.length = 3 ∧ walk (final (go add3)) = [1, 3] := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- Two `add 2` at once in the list `1`: every interleaving ends with the
    list `1, 2`. -/
theorem add_twice : (terminals 8 add2twice).all (walk · == [1, 2]) ∧
    (terminals 8 add2twice).length > 1 := by
  decide +kernel

/-- Every state drawn is a good bigraph. -/
theorem drawn_good : ([toggleRule.redex, toggleRule.reactum, panels, pinged] ++ (go toggled).states ++
    (go add2).states).all (·.check toy) = true := by
  decide +kernel

end ToyFig
