/-
  locus — L2, and what it is for.

  L1 (`Draw.lean`) showed reaction, activity and passivity in a toy
  signature whose boxes were strings.  Three things it could not show,
  because that signature had none of them:

    * a LAX rule firing — `◯` had no dynamics in L1 at all;
    * COPY doing work — nothing shared a value;
    * a DATA computation — there was no data.

  L2 has all three, in the real language (`Locus/Lang.lean`'s `lSig`), and
  every picture of it is derived from the term by `Locus/Render.lean`.

      L2 k  =  ⟨k⟩ (enter k (2 + 3))
                 { r ⇐ tick (4 × 5) ;  η(r + x) }

  where `x` is the node's contents.  In one term:

    DATA        `2 + 3` outside the node and `4 × 5` inside both reduce,
                by the pairing rule then δ.
    COPY        every operand pair compiles to `copy ; (· ⊗ ·)`, and
                `inCtrl` copies the context so the node's argument and its
                body both see it.  The `▲` in the picture is that.
    LAX         the body ends in `η`, so `◯(f;η) ; μ ⟶ ◯f` fires — a rule
                sound in EVERY `LaxMonad`, which is why it may fire before
                an instance is chosen.
    PLACE       `x` is used INSIDE the node, so the context wire crosses
                the boundary by `strC`.  Nothing comes back out; there is
                no costrength.
    ACTIVITY    `L2 "room"` reduces inside the node; `L2 "note"` does not.
                Same term, one boundary changed.

  WHAT THE PICTURES ARE.  `Locus/Render.lean`'s `draw` is an exhaustive
  match over `BMor`, so a diagram that disagrees with the calculus cannot
  be produced — a new term former stops the renderer compiling.  The
  redex marks are not decoration either: `hotOf` asks `stepsAt`, so a box
  is green exactly when a step is available there, by completeness of
  `steps`.

  WHAT L2 STILL CANNOT SHOW.  There is no substitution rule, so a variable
  never becomes the value bound to it: `r + x` stays symbolic however much
  is known about `r` and `x`.  That is not an oversight — the cartesian
  naturality laws that would license it are exactly the ones
  `Locus/Independence.lean` shows are NOT derivable, and for good reason
  (copying an effect is not performing it twice).  A β-rule for the
  EFFECT-FREE fragment is the obvious next thing and is not here.
-/
import Locus.Lang
import Locus.Render

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
namespace L2

open Locus.L
open Locus.Arith (NLit NOp)
open TmNotation

/-! ## The program -/

/-- Inside the node: an effect on a computed number, then a pure result
    built from the effect's value and the node's contents. -/
def body : Tm lSig [Num] (.circ Num) :=
  .prim (.inr .tick) (op2 .mul (lit 4) (lit 5)) ⤜ η[op2 .add #0 #1]

/-- `L2`, parameterised by the name of its control. -/
def L2 (k : String) : Tm lSig [] (.ctrl k (.circ Num)) :=
  .inCtrl (.prim (.inr (.enter k)) (op2 .add (lit 2) (lit 3))) body

abbrev L2Ty (k : String) : BTy String Unit := .ctrl k (.circ Num)

def room : BMor lSig .unit (L2Ty "room") := compile (L2 "room")
def note : BMor lSig .unit (L2Ty "note") := compile (L2 "note")

/-! ## What it does -/

def psv : String → Bool := fun k => !lAct k

/-- The reduction sequence, first reduct each time. -/
def trace {x y : BTy String Unit} : Nat → BMor lSig x y → List (BMor lSig x y)
  | 0,     m => [m]
  | n + 1, m => match steps lFire lAct m with
                | []      => [m]
                | m' :: _ => m :: trace n m'

def roomTrace : List (BMor lSig .unit (L2Ty "room")) := trace 20 room
def noteTrace : List (BMor lSig .unit (L2Ty "note")) := trace 20 note

-- Six states, so five steps in the active node: pair and `+` outside,
-- pair and `×` inside, then the lax rule.
/-- info: 6 -/
#guard_msgs in #eval roomTrace.length

-- Three states in the passive one: only what is OUTSIDE the boundary.
/-- info: 3 -/
#guard_msgs in #eval noteTrace.length

/-- **The boundary is the whole difference.**  Same term, same rules; one
    control name changed, and three reductions stop happening. -/
theorem boundary_is_the_difference :
    roomTrace.length = 6 ∧ noteTrace.length = 3 := ⟨rfl, rfl⟩

/-- And the passive one is genuinely stuck, not merely unexplored. -/
theorem note_stuck : steps lFire lAct (noteTrace.getLast (by decide)) = [] := rfl

/-! ## What it means

Four instances, called in after the reduction, on the SAME term. -/

def run (Mo : LaxMonad) (tk : Nat → Mo.T Nat) : bden (lFrame Mo) (L2Ty "room") :=
  beval (lInterp Mo tk) room PUnit.unit

/-- `r + x` is `20 + 5`: the effect's value plus the node's contents. -/
theorem run_identity : (run identity (fun n => n) : PUnit × Nat).2 = (25 : Nat) := rfl

theorem run_writer :
    (run wr (fun n => ([n], n)) : PUnit × (List Nat × Nat)).2
      = ((([20] : List Nat), (25 : Nat)) : List Nat × Nat) := rfl

theorem run_state :
    ((run (state Nat) (fun n s => (s + n, n)) : PUnit × (Nat → Nat × Nat)).2) 0
      = (((20 : Nat), (25 : Nat)) : Nat × Nat) := rfl

theorem run_nondet :
    (run nondet (fun n => [n, n + 1]) : PUnit × List Nat).2 = ([25, 26] : List Nat) := rfl

/-- info: 25 -/
#guard_msgs in #eval (run identity (fun n => n) : PUnit × Nat).2
/-- info: ([20], 25) -/
#guard_msgs in #eval (run wr (fun n => ([n], n)) : PUnit × (List Nat × Nat)).2
/-- info: [25, 26] -/
#guard_msgs in #eval (run nondet (fun n => [n, n + 1]) : PUnit × List Nat).2

/-- **Reducing L2 changes nothing about what it means**, in every instance
    at once — through `reacts_valid`, not by inspection. -/
theorem reduction_preserves_meaning (Mo : LaxMonad) (tk : Nat → Mo.T Nat)
    (m : BMor lSig .unit (L2Ty "room")) (h : m ∈ steps lFire lAct room) :
    beval (lInterp Mo tk) m = beval (lInterp Mo tk) room :=
  (lStepsPreserveMeaning Mo tk
    (steps_sound (fun hn => lFire_sound hn) (fun _ hk => hk) h)).symm

/-! ## Close-ups

The compiled L2 is a long term and its diagram is a long strip.  These are
the three reductions on their own, small enough to read, each a real term
of the same language reduced by the same `steps`. -/

/-- A data redex on its own: `4 × 5`. -/
def dataA : BMor lSig .unit Num := compile (op2 .mul (lit 4) (lit 5) : Tm lSig [] Num)
/-- After the pairing rule: two literals gathered into one. -/
def dataB : BMor lSig .unit Num := (steps lFire lAct dataA).head?.getD dataA
/-- After δ: the operation applied. -/
def dataC : BMor lSig .unit Num := (steps lFire lAct dataB).head?.getD dataB

/-- info: 2 -/
#guard_msgs in #eval (trace 9 dataA).length - 1
theorem data_takes_two : steps lFire lAct dataC = [] := rfl

/-- A lax redex on its own: `◯(2· ; η) ; μ`. -/
def laxA : BMor lSig (.circ Num) (.circ Num) :=
  .comp (.cmap (.comp (.box (.inl (.op .dbl))) (.eta Num))) (.mu Num)
/-- After `◯(f;η) ; μ ⟶ ◯f`: the modality is gone and a plain map remains. -/
def laxB : BMor lSig (.circ Num) (.circ Num) := (steps lFire lAct laxA).head?.getD laxA

theorem lax_fires : laxB = .cmap (.box (.inl (.op .dbl))) := rfl
theorem lax_then_stuck : steps lFire lAct laxB = [] := rfl

/-- **The lax step is sound in every instance**, which is why it may fire
    before one has been chosen. -/
theorem lax_preserves_meaning (Mo : LaxMonad) (tk : Nat → Mo.T Nat) :
    beval (lInterp Mo tk) laxA = beval (lInterp Mo tk) laxB :=
  lValid Mo tk (Or.inr (Or.inl (MonadStep.retBind _)))

/-! ## Names for the picture

`Locus/Render.lean` takes a label for each primitive and derives
everything else from the term. -/

def litStr : {a : BTy String Unit} → NLit a → String
  | .base _,     v => toString (show Nat from v)
  | .unit,       _ => "()"
  | .tensor _ _, p => litStr p.1 ++ "," ++ litStr p.2
  | .circ _,     v => v.elim
  | .ctrl _ _,   v => v.elim

def opStr : {a b : BTy String Unit} → NOp String a b → String
  | _, _, .add => "+"
  | _, _, .mul => "×"
  | _, _, .dbl => "2·"

def lbl : {a b : BTy String Unit} → lSig.Box a b → String
  | _, _, .inl (.lit v)   => litStr v
  | _, _, .inl (.op o)    => opStr o
  | _, _, .inr .tick      => "tick"
  | _, _, .inr (.enter k) => "⟨" ++ k ++ "⟩"

/-- Green exactly where `stepsAt` found a step, so the mark is the
    calculus's answer and not the renderer's opinion. -/
def hotOf {x y : BTy String Unit} (m : BMor lSig x y) : List String → String → Bool :=
  fun p _ => (stepsAt lFire lAct m).any (fun q => p == q.1)

/-- The term, printed from the same labelling the picture uses. -/
def src {x y : BTy String Unit} (m : BMor lSig x y) : String := term lbl m

end L2
end Locus
