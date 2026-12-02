/-
  locus — DATA, as values and computation rules.

  WHAT WAS MISSING.  The calculus had control (`Reacts`, activity, passive
  controls), location (`ctrl k`, the place layer) and connection (tensor and
  the wires).  It had no data.  `BTy.base b` is an opaque carrier: a model
  assigns it a type and nothing constructs an element of that type, nothing
  eliminates one, and no rule computes with one.  `Locus/CCS.lean` gets away
  with this because CCS has no data either.  A programming language cannot.

  WHAT THIS ADDS, and the shape is deliberate.  Data enters as the SAME
  kind of object the modality does — a plug-in point with a spec, an
  induced signature, an induced rule set, an induced validity theorem —
  rather than as new term formers.  Nothing is added to `BTy`, `BMor`,
  `BMEq` or `Reacts`.

      DataSpec      Lit a         the literals at a type
                    Op a b        the primitive operations
                    step o v      what applying `o` to `v` computes to
                    pair u v      two literals side by side are one literal

      dSig D        `lit v : I ⟶ a` and `op o : a ⟶ b` as boxes
      dRules D      two rule families:
                      δ     lit v ; op o          ⟶  lit (step o v)
                      pair  ι⁻¹ ; (lit u ⊗ lit v) ⟶  lit (pair u v)

  The pairing rule is not bookkeeping.  Without it a binary operation can
  never fire: its redex needs ONE literal at `a ⊗ b`, and two literals side
  by side are two boxes.  It is the data analogue of the problem
  `Locus/CCS.lean` hit with parallel composition, and it has the same
  solution — a rule that gathers.

  WHAT IS PROVED.  `dValid`: every δ-step and every pairing step preserves
  meaning in any `DataModel`, which by `reacts_valid` extends to every
  reaction.  So `(2+3)*4 ⟶* 20` below is a computation of the SEMANTICS,
  not a rewriting game played beside it.

  AND THE POINT OF DOING IT THIS WAY.  Data reduction is reaction, so it
  inherits the place layer's discipline for free: `no_compute_under_seal`
  shows a literal inside a PASSIVE control does not compute, with no clause
  anywhere saying so about data.  Control and data are the same relation.

  NOT DONE HERE.  Variables and binding — every literal here is closed, so
  this is the ground fragment.  Types for operations are the signature's
  types, so there is no polymorphism and no type inference.  A conditional
  needs the reduct to depend on the value in a way `PRule` supports
  (`reactum` is a function of the parameter, so it does) but branching also
  needs the discarded branch not to have computed, which is an activity
  question and is not settled.
-/
import Locus.Match
import Locus.Steps
import Locus.Monad

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type}

/-! ## The plug-in point -/

/-- What it takes to give the calculus data.  `Lit` and `Op` are syntax;
    `step` and `pair` are how they compute.  No equations: the obligations
    live in `DataModel`, where there is something for them to be about. -/
structure DataSpec (C B : Type) where
  Lit  : BTy C B → Type
  Op   : BTy C B → BTy C B → Type
  step : {a b : BTy C B} → Op a b → Lit a → Lit b
  pair : {a b : BTy C B} → Lit a → Lit b → Lit (.tensor a b)

/-- The induced signature: a nullary box per literal, a box per operation. -/
inductive DBox (D : DataSpec C B) : BTy C B → BTy C B → Type where
  | lit {a}   : D.Lit a → DBox D .unit a
  | op  {a b} : D.Op a b → DBox D a b

def dSig (D : DataSpec C B) : BSig C B := { Box := DBox D }

/-- A literal at domain `d`.  NOT `box (lit v)`: a literal ignores its
    context, and `Locus/Term.lean` compiles `star` to `del`, so what the
    compiler actually emits is `del d ; lit v`.  The rules below are
    written for THAT shape, at any `d`, which is what lets data compute
    inside a binder and inside a control rather than only at top level. -/
abbrev dlit (D : DataSpec C B) (d : BTy C B) {a : BTy C B} (v : D.Lit a) :
    BMor (dSig D) d a := .comp (.del d) (.box (.lit v))

/-- Two morphisms side by side, sharing a context by `copy` — which is
    exactly what the compiler emits for a pair. -/
abbrev dtup (D : DataSpec C B) {d a b : BTy C B}
    (p : BMor (dSig D) d a) (q : BMor (dSig D) d b) :
    BMor (dSig D) d (.tensor a b) :=
  .comp (.copy d) (.tens p q)

/-- An operation applied. -/
abbrev dapp (D : DataSpec C B) {d a b : BTy C B}
    (o : D.Op a b) (p : BMor (dSig D) d a) : BMor (dSig D) d b :=
  .comp p (.box (.op o))

/-! ## The rules -/

/-- **δ**: an operation meets a literal and computes. -/
def deltaRule (D : DataSpec C B) (d a b : BTy C B) : PRule (dSig D) where
  Par     := D.Op a b × D.Lit a
  dom     := d
  cod     := b
  redex   := fun t => dapp D t.1 (dlit D d t.2)
  reactum := fun t => dlit D d (D.step t.1 t.2)

/-- **pair**: two literals side by side are one literal.  Needed for any
    operation of arity above one to ever fire. -/
def pairRule (D : DataSpec C B) (d a b : BTy C B) : PRule (dSig D) where
  Par     := D.Lit a × D.Lit b
  dom     := d
  cod     := .tensor a b
  redex   := fun t => dtup D (dlit D d t.1) (dlit D d t.2)
  reactum := fun t => dlit D d (D.pair t.1 t.2)

abbrev DIdx (C B : Type) := BTy C B × BTy C B × BTy C B

def dRules (D : DataSpec C B) : DIdx C B ⊕ DIdx C B → PRule (dSig D)
  | .inl p => deltaRule D p.1 p.2.1 p.2.2
  | .inr p => pairRule D p.1 p.2.1 p.2.2

/-! ## The matcher, proof-carrying

Same idiom as `Locus/CCS.lean`: the decomposition comes out of the match
already proved, so soundness is `List.mem_map` and no inversion lemma for
a dependent pattern is ever needed. -/

def dFire' (D : DataSpec C B) :
    {x y : BTy C B} → (m : BMor (dSig D) x y) →
      List { g : BMor (dSig D) x y // (ruleSetOf (dRules D)).Rule m g }
  | _, _, .comp (.comp (.del d) (.box (.lit v))) (.box (.op o)) =>
      [⟨dlit D d (D.step o v),
        ⟨.inl (_, _, _), PFires.fire (π := deltaRule D _ _ _) (o, v) rfl rfl⟩⟩]
  | _, _, .comp (.copy d) (.tens (.comp (.del _) (.box (.lit u)))
                                 (.comp (.del _) (.box (.lit v)))) =>
      [⟨dlit D d (D.pair u v),
        ⟨.inr (_, _, _), PFires.fire (π := pairRule D _ _ _) (u, v) rfl rfl⟩⟩]
  | _, _, _ => []

def dFire (D : DataSpec C B) {x y : BTy C B} (m : BMor (dSig D) x y) :
    List (BMor (dSig D) x y) :=
  (dFire' D m).map Subtype.val

/-- **Sound**: every reduct offered is an instance of a rule. -/
theorem dFire_sound (D : DataSpec C B) {x y : BTy C B} {m g : BMor (dSig D) x y}
    (h : g ∈ dFire D m) : (ruleSetOf (dRules D)).Rule m g := by
  obtain ⟨⟨g', hg'⟩, _, rfl⟩ := List.mem_map.mp h
  exact hg'

/-- **Complete for δ**. -/
theorem dFire_delta (D : DataSpec C B) {d a b : BTy C B} (o : D.Op a b) (v : D.Lit a) :
    dFire D (dapp D o (dlit D d v)) = [dlit D d (D.step o v)] := rfl

/-- **Complete for pairing**. -/
theorem dFire_pair (D : DataSpec C B) {d a b : BTy C B} (u : D.Lit a) (v : D.Lit b) :
    dFire D (dtup D (dlit D d u) (dlit D d v)) = [dlit D d (D.pair u v)] := rfl

def dRuleSet (D : DataSpec C B) : Rules (dSig D) := ⟨dFire D⟩

/-! ## The model

A `DataSpec` says how data computes; a `DataModel` says what it means, and
its two equations say the computation is CORRECT.  Validity of the rules is
then those two equations and nothing else. -/

structure DataModel (D : DataSpec C B) (M : BFrame C B) where
  lit : {a : BTy C B} → D.Lit a → bden M a
  op  : {a b : BTy C B} → D.Op a b → (bden M a → bden M b)
  step_ok : ∀ {a b : BTy C B} (o : D.Op a b) (v : D.Lit a),
      op o (lit v) = lit (D.step o v)
  pair_ok : ∀ {a b : BTy C B} (u : D.Lit a) (v : D.Lit b),
      lit (D.pair u v) = (lit u, lit v)

def dInterp {D : DataSpec C B} {M : BFrame C B} (V : DataModel D M) :
    BInterp (dSig D) M where
  box := fun {a b} f => match a, b, f with
    | _, _, .lit v => fun _ => V.lit v
    | _, _, .op o  => V.op o

/-- **The rules are valid.**  `step_ok` for δ, `pair_ok` for pairing. -/
theorem dValid {D : DataSpec C B} {M : BFrame C B} (V : DataModel D M) :
    ∀ {a b : BTy C B} {f g : BMor (dSig D) a b},
      (ruleSetOf (dRules D)).Rule f g →
        beval (dInterp V) f = beval (dInterp V) g := by
  rintro a b f g ⟨i, h⟩
  cases i with
  | inl p => cases h with
    | fire t hf hg => subst hf; subst hg; funext _; exact V.step_ok t.1 t.2
  | inr p => cases h with
    | fire t hf hg => subst hf; subst hg; funext _; exact (V.pair_ok t.1 t.2).symm

/-- **Every reaction preserves meaning**, for any activity assignment.  So
    computing with data is computing with the denotation. -/
theorem dStepsPreserveMeaning {D : DataSpec C B} {M : BFrame C B}
    (V : DataModel D M) (act : C → Prop)
    {a b : BTy C B} {f g : BMor (dSig D) a b}
    (h : Reacts (ruleSetOf (dRules D)) act f g) :
    beval (dInterp V) f = beval (dInterp V) g :=
  reacts_valid _ (dValid V) h

/-- And what the matcher finds is a reaction. -/
theorem dFire_reacts {D : DataSpec C B} (act : C → Prop)
    {a b : BTy C B} {f g : BMor (dSig D) a b} (h : g ∈ dFire D f) :
    Reacts (ruleSetOf (dRules D)) act f g :=
  .rule (dFire_sound D h)

/-! ## A worked instance: arithmetic

Controls are `Bool`, and `nAct` makes `true` active and `false` passive —
so the same signature exhibits both "data computes" and "data does not
compute where the place layer says it may not". -/

namespace Arith

/-- The numeric base type, at any control alphabet.  `NLit`, `NOp`,
    `nstep` and `nspec` are polymorphic in `C` so the same arithmetic can
    be used with `Bool` controls (the demo below) or with named ones
    (`Locus/Lang.lean`).  Only the demo fixes `C`. -/
abbrev NTy (C : Type) : BTy C Unit := .base ()

abbrev NT : BTy Bool Unit := NTy Bool

/-- Literals: a number at the base type, a pair at a tensor, nothing at a
    `◯` or inside a control.  A literal is GROUND — this is the fragment
    without variables.

    Reducible, so that `NLit NT` is `Nat` for instance resolution and a
    numeral can be written as one. -/
@[reducible] def NLit {C : Type} : BTy C Unit → Type
  | .base _     => Nat
  | .unit       => PUnit
  | .tensor a b => NLit a × NLit b
  | .circ _     => Empty
  | .ctrl _ _   => Empty

inductive NOp (C : Type) : BTy C Unit → BTy C Unit → Type where
  | add : NOp C (.tensor (NTy C) (NTy C)) (NTy C)
  | mul : NOp C (.tensor (NTy C) (NTy C)) (NTy C)
  | dbl : NOp C (NTy C) (NTy C)

def nstep {C : Type} : {a b : BTy C Unit} → NOp C a b → NLit a → NLit b
  | _, _, .add => fun p => p.1 + p.2
  | _, _, .mul => fun p => p.1 * p.2
  | _, _, .dbl => fun n => 2 * n

def nspecOf (C : Type) : DataSpec C Unit where
  Lit  := NLit
  Op   := NOp C
  step := nstep
  pair := fun u v => (u, v)

abbrev nspec : DataSpec Bool Unit := nspecOf Bool

abbrev NM := BMor (dSig nspec)

/-- A numeral. -/
def num (n : Nat) : NM .unit NT := dlit nspec .unit (show NLit NT from n)

/-- `(2 + 3) * 4`, as a morphism `I ⟶ ℕ`. -/
def prog : NM .unit NT :=
  dapp nspec .mul (dtup nspec (dapp nspec .add (dtup nspec (num 2) (num 3))) (num 4))

/-- `true` is an active control, `false` a passive one. -/
def nAct : Bool → Bool := fun k => k

/-! ### It computes

Deterministic at every stage — one reduct each time — and the sequence is
pair, add, pair, multiply.  The two pairing steps are the rule that gathers
two literals; without it `add` would have nothing to match. -/

/-- Iterate the first reduct to a normal form, with a fuel bound. -/
def iter : Nat → NM .unit NT → NM .unit NT
  | 0,     m => m
  | n + 1, m =>
      match steps (dFire nspec) nAct m with
      | []      => m
      | m' :: _ => iter n m'

/-- How many steps that took. -/
def cost : Nat → NM .unit NT → Nat
  | 0,     _ => 0
  | n + 1, m =>
      match steps (dFire nspec) nAct m with
      | []      => 0
      | m' :: _ => 1 + cost n m'

/-- info: 1 -/
#guard_msgs in #eval (steps (dFire nspec) nAct prog).length
/-- info: 4 -/
#guard_msgs in #eval cost 20 prog
/-- info: 0 -/
#guard_msgs in #eval (steps (dFire nspec) nAct (num 20)).length

/-- **`(2 + 3) * 4` reduces to `20`**, in the calculus, by `rfl`. -/
theorem prog_computes : iter 20 prog = num 20 := rfl

/-- And `20` is normal. -/
theorem twenty_normal : steps (dFire nspec) nAct (num 20) = [] := rfl

/-! ### And the computation is the semantics

`◯` is the identity monad here — the data layer needs no modality, and
being able to SAY that is what `Locus/Monad.lean` bought. -/

def nFrame : BFrame Bool Unit where
  base   := fun _ => Nat
  region := fun _ => PUnit
  mon    := identity

def nlitM : {a : BTy Bool Unit} → NLit a → bden nFrame a
  | .base _,     v => v
  | .unit,       _ => PUnit.unit
  | .tensor _ _, p => (nlitM p.1, nlitM p.2)
  | .circ _,     v => v.elim
  | .ctrl _ _,   v => v.elim

def nopM : {a b : BTy Bool Unit} → NOp Bool a b → (bden nFrame a → bden nFrame b)
  | _, _, .add => fun p => (show Nat from p.1) + (show Nat from p.2)
  | _, _, .mul => fun p => (show Nat from p.1) * (show Nat from p.2)
  | _, _, .dbl => fun n => 2 * (show Nat from n)

def nModel : DataModel nspec nFrame where
  lit     := nlitM
  op      := nopM
  step_ok := fun o v => by cases o <;> rfl
  pair_ok := fun _ _ => rfl

/-- The program denotes `20`. -/
theorem prog_means_20 : beval (dInterp nModel) prog PUnit.unit = (20 : Nat) := rfl

/-- **The first step preserves that**, and not by inspection: the equality
    is produced by `dStepsPreserveMeaning` from the reaction the matcher
    found.  Every later step is the same argument. -/
theorem first_step_preserves_meaning
    (m : NM .unit NT) (h : m ∈ steps (dFire nspec) nAct prog) :
    beval (dInterp nModel) m PUnit.unit = (20 : Nat) :=
  (congrFun (dStepsPreserveMeaning nModel (fun k => nAct k = true)
      (steps_sound (fun hn => dFire_sound nspec hn) (fun _ hk => hk) h))
    PUnit.unit).symm.trans prog_means_20

/-! ### Data obeys the place layer, with nothing said about data

`Reacts` is one relation.  Putting the computation inside a PASSIVE control
stops it, because activity is checked by `stepsAt` at `cmapC` and data
reduction is reaction like any other.  No clause anywhere mentions
literals. -/

/-- `2 + 3` inside a control. -/
def inner : NM .unit NT := dapp nspec .add (dtup nspec (num 2) (num 3))

def sealed : NM (.ctrl false .unit) (.ctrl false NT) := .cmapC false inner
def opened : NM (.ctrl true .unit) (.ctrl true NT) := .cmapC true inner

/-- **REFUTED: data does not compute under a passive control.** -/
theorem no_compute_when_passive : steps (dFire nspec) nAct sealed = [] := rfl

/-- **And it does under an active one** — so the block is activity, not a
    failure of the matcher to look inside. -/
theorem compute_when_active : (steps (dFire nspec) nAct opened).length = 1 := rfl

/-- The two together, as one statement: the SAME term computes or not
    according to the control it sits in. -/
theorem activity_governs_data :
    steps (dFire nspec) nAct sealed = []
      ∧ (steps (dFire nspec) nAct opened).length = 1 :=
  ⟨no_compute_when_passive, compute_when_active⟩

end Arith

end Locus
