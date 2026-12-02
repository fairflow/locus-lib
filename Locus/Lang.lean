/-
  locus — ONE language.

  THE ANSWER TO "DO WE REALLY HAVE A SINGLE LANGUAGE YET?" WAS NO.

  `Tm S Γ a` is indexed by a signature, so each signature is a separate
  language, and the development had six of them: `dSig nspec` (data),
  `eSig` (the `tick` demo), `ccsSig`, `mSig`, `Draw.sig`, `ndSig`.  No
  program could use data and an effect together, because there was no type
  they both lived in.  Worse, adding `tick` in `Locus/Term.lean` meant
  writing a fresh signature with its OWN `lit` and `add`, duplicating
  `Locus/Data.lean` — a fork, not an extension.  And that demo had no
  rules at all: `prog` was interpreted, never reduced.

  THIS FILE IS ONE SIGNATURE.

      lSig  =  dSig nspec  ⊞  effSig

  Data on the left, effects on the right, controls already in `BTy`.  One
  `Tm`, one matcher, one rule set, one model.  `prog` below uses all three
  layers, reduces by `steps`, and is interpreted in four monads.

  HOW `tick` GOT ADDED, which was the other half of the question.  It is a
  constructor of `Eff` and nothing else changed.  `Locus/Sum.lean` is what
  makes that safe rather than merely convenient:

    * `program_survives_extension` — a program written over the data
      signature alone, moved into `lSig`, means exactly what it meant.  It
      cannot observe `tick`: it has no name for it.
    * `reacts_union_left` — the data rules still fire.  A one-way
      guarantee; it says nothing about determinism.
    * `l_activity_still_governs_data` — the place layer still blocks
      computation inside a passive control, in the extended language.

  AND THE RULES.  Two kinds, and the division is the point:

    * DATA rules compute — `lit v ; op o ⟶ lit (step o v)` and the
      pairing rule — transported from `Locus/Data.lean` by `PRule.map`.
    * MONAD rules are the modal equations oriented, from `Locus/Sum.lean`,
      and are sound in EVERY `LaxMonad`.  They let the plumbing around an
      effect reduce before an instance has been chosen.
    * ADMINISTRATIVE rules — also `Locus/Sum.lean` — undo what point-free
      compilation leaves behind.  These were not foreseen: the first
      version of this file reduced `prog` in ZERO steps, because
      `compile` sends a closed literal to `del ι ; lit v` and the pairing
      rule's redex wants a bare `lit`.  Every categorical compiler has
      this; it is worth having found it by running the language rather
      than by reading it.

    An EFFECT has no rule, and should not.  `tick` is irreducible syntax;
    a model gives it meaning.  So `tick (2+3)` reduces to `tick 5` — the
    data computes, the effect waits — and what `tick 5` then MEANS is the
    instance's business.  That is the whole shape of the design in one
    example.

  STILL NOT ONE LANGUAGE WITH.  `Locus/CCS.lean` and `Locus/Modal.lean`
  keep their own signatures; they are studies of what the calculus can
  encode, not parts of the language, and folding them in would mean
  deciding that CCS prefixes and constraint-raising are locus PRIMITIVES,
  which is a language-design decision and not a refactor.  `Draw.lean`'s
  signature is the renderer's demo and is deliberately separate.
-/
import Locus.Sum
import Locus.Data

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
namespace L

open Arith (NLit NOp)

/-- The numeric base type.  Named `Num` here because `Locus.NT` is already
    taken by `Locus/Reaction.lean`'s nondeterminism witnesses. -/
abbrev Num : BTy String Unit := Arith.NTy String

/-- The arithmetic spec, at NAMED controls.  `Locus/Data.lean`'s `Arith`
    demo fixes `C := Bool`; the language wants controls a reader can
    recognise, and a picture wants them even more. -/
abbrev nsp : DataSpec String Unit := Arith.nspecOf String

/-! ## The vocabulary -/

/-- The effect half.  `tick` is an effectful operation on a number: what
    effect, exactly, is not said here and cannot be. -/
inductive Eff : BTy String Unit → BTy String Unit → Type where
  /-- An effectful operation on a number.  What effect, exactly, is not
      said here and cannot be. -/
  | tick  : Eff Num (.circ Num)
  /-- Put a number inside a control node named `k`.  This is how a place
      node gets CREATED; `cmapC` only maps inside one that exists. -/
  | enter : (k : String) → Eff Num (.ctrl k Num)

def effSig : BSig String Unit := { Box := Eff }

/-- **The** signature.  Data and effects in one language; controls are
    already in `BTy`. -/
abbrev lSig : BSig String Unit := dSig nsp ⊞ effSig

/-- `room` is an active control; everything else, `note` in particular, is
    passive.  Named rather than Boolean because a diagram labels its
    boundaries and `true`/`false` would tell a reader nothing. -/
def lAct : String → Bool := fun k => k == "room" 

/-! ## The rules

Data rules transported from `Locus/Data.lean`, plus the reductions every
monad agrees to.  No rule for `tick`. -/

def lPRules : DIdx String Unit ⊕ DIdx String Unit → PRule lSig
  | .inl p => (deltaRule nsp p.1 p.2.1 p.2.2).map (inlH _ _)
  | .inr p => (pairRule nsp p.1 p.2.1 p.2.2).map (inlH _ _)

/-- Data rules, the reductions every monad agrees to, and the
    administrative ones a compiled term needs before its data redexes are
    even visible. -/
def lRuleSet : RuleSet lSig :=
  (ruleSetOf lPRules).union ((monadRules lSig).union (adminRules lSig))

/-! ## The matcher, proof-carrying -/

/-- The composite case, dispatching on the SECOND component FIRST.

    That order is not cosmetic and it is not a style choice.  A matcher
    written as one big nested pattern cannot be proved complete: to rule
    out `cmapEtaMu` on a term `◯f ; ◯g` the equation compiler has to look
    inside `f`, and when `f` is a rule PARAMETER — a variable — it gets
    stuck, so `lFire (◯f ; ◯g)` does not reduce.  The same happens to
    `idR` behind the data patterns.  Taking the second component first
    makes every decision SHALLOW: `μ`, `◯`, a box, a tensor and an
    identity are told apart by one constructor, and the depth is only
    entered after the shallow decision has committed.

    That is what `lFire_complete` below needs, and what the previous shape
    could not supply. -/
def lComp : {x z y : BTy String Unit} → (g : BMor lSig z y) → (f : BMor lSig x z) →
    List { r : BMor lSig x y // lRuleSet.Rule (.comp f g) r }
  | _, _, _, .mu a, .eta _ => [⟨.id _, Or.inr (Or.inl (MonadStep.etaMu a))⟩]
  | _, _, _, .mu _, .cmap (.eta a) => [⟨.id _, Or.inr (Or.inl (MonadStep.cmapEtaMu a))⟩]
  | _, _, _, .mu _, .cmap (.comp f (.eta _)) =>
      [⟨.cmap f, Or.inr (Or.inl (MonadStep.retBind f))⟩]
  | _, _, _, .cmap g, .cmap f =>
      [⟨.cmap (.comp f g), Or.inr (Or.inl (MonadStep.cmapFuse f g))⟩]
  | _, _, _, .box (.inl (.op o)), .comp (.del d) (.box (.inl (.lit v))) =>
      [⟨.comp (.del d) (.box (.inl (.lit (nsp.step o v)))),
        Or.inl ⟨Sum.inl (d, _, _),
          PFires.fire (π := (deltaRule nsp d _ _).map (inlH (dSig nsp) effSig)) (o, v) rfl rfl⟩⟩]
  | _, _, _, .tens (.comp (.del _) (.box (.inl (.lit u))))
                   (.comp (.del _) (.box (.inl (.lit v)))), .copy d =>
      [⟨.comp (.del d) (.box (.inl (.lit (nsp.pair u v)))),
        Or.inl ⟨Sum.inr (d, _, _),
          PFires.fire (π := (pairRule nsp d _ _).map (inlH (dSig nsp) effSig)) (u, v) rfl rfl⟩⟩]
  | _, _, _, _, _ => []

/-- The matcher.  `idR` first, then `idL`, then everything else through
    `lComp` — the administrative rules have to come first for the same
    reason, so that the deep data patterns are never entered with a
    parameter in the way. -/
def lFire' : {x y : BTy String Unit} → (m : BMor lSig x y) →
    List { g : BMor lSig x y // lRuleSet.Rule m g }
  | _, _, .comp f (.id _) => [⟨f, Or.inr (Or.inr (AdminStep.idR f))⟩]
  | _, _, .comp (.id _) f => [⟨f, Or.inr (Or.inr (AdminStep.idL f))⟩]
  | _, _, .comp f g => lComp g f
  | _, _, .cmap (.id a) => [⟨.id _, Or.inr (Or.inl (MonadStep.cmapId a))⟩]
  | _, _, _ => []

def lFire {x y : BTy String Unit} (m : BMor lSig x y) : List (BMor lSig x y) :=
  (lFire' m).map Subtype.val

theorem lFire_sound {x y : BTy String Unit} {m g : BMor lSig x y}
    (h : g ∈ lFire m) : lRuleSet.Rule m g := by
  obtain ⟨⟨g', hg'⟩, _, rfl⟩ := List.mem_map.mp h
  exact hg'

/-- **COMPLETE.**  Every rule of `lRuleSet` is found by the matcher.

    Nine cases, one per rule family, and each is `rfl` on the shape of the
    redex — which is exactly what the shallow dispatch above buys.  `idL`
    is the one that needs anything: its redex is `id ; f` with `f` a
    parameter, and the `idR` pattern ahead of it has to look at the second
    component to skip, so `f` is split into its head constructors first.
    Nineteen shallow cases, all `rfl`, and where `f` is itself an identity
    the two rules agree on the reduct. -/
theorem lFire_complete {x y : BTy String Unit} {m g : BMor lSig x y}
    (h : lRuleSet.Rule m g) : g ∈ lFire m := by
  rcases h with hd | hm | ha
  · obtain ⟨i, hf⟩ := hd
    rcases i with ⟨d, u, v⟩ | ⟨d, u, v⟩ <;> rcases hf with ⟨⟨o, w⟩, rfl, rfl⟩ <;>
      exact List.Mem.head _
  · cases hm <;> exact List.Mem.head _
  · cases ha with
    | idL _ => cases g <;> exact List.Mem.head _
    | idR _ => exact List.Mem.head _

/-- **The matcher IS the rule set.**  Both directions, no side conditions —
    so `steps` is now sound AND complete for the language, and "this term
    is stuck" is a theorem about `lRuleSet` rather than a fact about a
    search. -/
theorem lFire_agrees {x y : BTy String Unit} {m g : BMor lSig x y} :
    g ∈ lFire m ↔ lRuleSet.Rule m g :=
  ⟨lFire_sound, lFire_complete⟩

/-! ## The model

One frame per choice of monad, one interpretation per choice of monad AND
effect meaning.  Everything else is fixed. -/

def lFrame (Mo : LaxMonad) : BFrame String Unit where
  base   := fun _ => Nat
  region := fun _ => PUnit
  mon    := Mo

def lLit (Mo : LaxMonad) : {a : BTy String Unit} → NLit a → bden (lFrame Mo) a
  | .base _,     v => v
  | .unit,       _ => PUnit.unit
  | .tensor _ _, p => (lLit Mo p.1, lLit Mo p.2)
  | .circ _,     v => v.elim
  | .ctrl _ _,   v => v.elim

def lOp (Mo : LaxMonad) :
    {a b : BTy String Unit} → NOp String a b → (bden (lFrame Mo) a → bden (lFrame Mo) b)
  | _, _, .add => fun p => (show Nat from p.1) + (show Nat from p.2)
  | _, _, .mul => fun p => (show Nat from p.1) * (show Nat from p.2)
  | _, _, .dbl => fun n => 2 * (show Nat from n)

def lDataModel (Mo : LaxMonad) : DataModel nsp (lFrame Mo) where
  lit     := lLit Mo
  op      := lOp Mo
  step_ok := fun o _ => by cases o <;> rfl
  pair_ok := fun _ _ => rfl

/-- The effect's meaning.  `tk` must be `ℕ → Mo.T ℕ` — the signature fixed
    that, and no other shape is a term. -/
def lEffInterp (Mo : LaxMonad) (tk : Nat → Mo.T Nat) : BInterp effSig (lFrame Mo) where
  box := fun {a b} f => match a, b, f with
    | _, _, .tick    => tk
    | _, _, .enter _ => fun n => (PUnit.unit, n)

def lInterp (Mo : LaxMonad) (tk : Nat → Mo.T Nat) : BInterp lSig (lFrame Mo) :=
  pairI (dInterp (lDataModel Mo)) (lEffInterp Mo tk)

/-- The data half, on its own.  Named so it can be checked in isolation:
    `Locus/Theory.lean` assembles the language's soundness out of three
    independently-valid features, and this is one of them. -/
theorem lDataValid (Mo : LaxMonad) (tk : Nat → Mo.T Nat) :
    ∀ {a b : BTy String Unit} {f g : BMor lSig a b},
      (ruleSetOf lPRules).Rule f g → beval (lInterp Mo tk) f = beval (lInterp Mo tk) g := by
  rintro a b f g ⟨i, hf⟩
  cases i with
  | inl p =>
      cases hf with
      | fire q h₁ h₂ =>
          subst h₁; subst h₂
          exact PRule.map_valid (lInterp Mo tk) (inlH _ _) (dInterp (lDataModel Mo))
            (fun _ => rfl) (deltaRule nsp p.1 p.2.1 p.2.2)
            (fun r => dValid (lDataModel Mo) ⟨Sum.inl p, PFires.fire r rfl rfl⟩) q
  | inr p =>
      cases hf with
      | fire q h₁ h₂ =>
          subst h₁; subst h₂
          exact PRule.map_valid (lInterp Mo tk) (inlH _ _) (dInterp (lDataModel Mo))
            (fun _ => rfl) (pairRule nsp p.1 p.2.1 p.2.2)
            (fun r => dValid (lDataModel Mo) ⟨Sum.inr p, PFires.fire r rfl rfl⟩) q

/-- **Every rule is valid, in every instance.**  The data half by
    `lDataValid`; the monad and administrative halves by `monadValid` and
    `adminValid`, which need no instance at all. -/
theorem lValid (Mo : LaxMonad) (tk : Nat → Mo.T Nat) :
    ∀ {a b : BTy String Unit} {f g : BMor lSig a b},
      lRuleSet.Rule f g → beval (lInterp Mo tk) f = beval (lInterp Mo tk) g :=
  union_valid (lInterp Mo tk) (lDataValid Mo tk)
    (union_valid (lInterp Mo tk) (monadValid (lInterp Mo tk)) (adminValid (lInterp Mo tk)))

/-- **So every reaction preserves meaning, whatever `◯` is.** -/
theorem lStepsPreserveMeaning (Mo : LaxMonad) (tk : Nat → Mo.T Nat)
    {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : Reacts lRuleSet (fun k => lAct k = true) f g) :
    beval (lInterp Mo tk) f = beval (lInterp Mo tk) g :=
  reacts_valid _ (lValid Mo tk) h

/-! ## A program using all three layers -/

open TmNotation

/-- A numeral. -/
def lit (n : Nat) {Γ : TCtx String Unit} : Tm lSig Γ Num :=
  .prim (.inl (.lit (show NLit Num from n))) .star

/-- `x ⇐ tick (2 * 3 + … )` — an operation applied to a pair. -/
def op2 (o : NOp String (.tensor Num Num) Num) {Γ : TCtx String Unit}
    (s t : Tm lSig Γ Num) : Tm lSig Γ Num :=
  .prim (.inl (.op o)) (.pair s t)

/-- **`x ⇐ tick (2 + 3) ; y ⇐ tick 4 ; ret (x * y)`.**

    Data, an effect and binding in one term, over one signature, with no
    monad anywhere in the type. -/
def prog : Tm lSig [] (.circ Num) :=
  .prim (.inr .tick) (op2 .add (lit 2) (lit 3)) ⤜
    (.prim (.inr .tick) (lit 4) ⤜
      η[op2 .mul #1 #0])

def progMor : BMor lSig .unit (.circ Num) := compile prog

/-! ### It reduces before any monad is chosen

`steps` never looks at a frame.  The data inside the effect computes; the
effect does not. -/

def lIter : Nat → BMor lSig .unit (.circ Num) → BMor lSig .unit (.circ Num)
  | 0,     m => m
  | n + 1, m => match steps lFire lAct m with
                | []      => m
                | m' :: _ => lIter n m'

def lCost : Nat → BMor lSig .unit (.circ Num) → Nat
  | 0,     _ => 0
  | n + 1, m => match steps lFire lAct m with
                | []      => 0
                | m' :: _ => 1 + lCost n m'

-- Two redexes at the first step: the arithmetic pairing, and the lax rule
-- at the inner bind.  Independent of each other, so this is ordinary
-- nondeterminism, not a race.
/-- info: 2 -/
#guard_msgs in #eval (steps lFire lAct progMor).length

-- Three steps to normal form: pair, `add`, and the lax rule
-- `◯(f;η);μ ⟶ ◯f`.  No administrative steps any more — the literal shape
-- the compiler emits IS the shape the rules match.
/-- info: 3 -/
#guard_msgs in #eval lCost 20 progMor

/-- `tick (2+3)` becomes `tick 5` and then stops: the effect is
    irreducible, which is correct — only a model can say what it does. -/
def progNF : BMor lSig .unit (.circ Num) := lIter 20 progMor

theorem prog_normalises : steps lFire lAct progNF = [] := rfl

/-- **And reducing changed nothing about what it means**, in every
    instance at once — `reacts_valid` through `lValid`, not by
    inspection. -/
theorem reduction_is_meaning_preserving (Mo : LaxMonad) (tk : Nat → Mo.T Nat)
    (m : BMor lSig .unit (.circ Num)) (h : m ∈ steps lFire lAct progMor) :
    beval (lInterp Mo tk) m = beval (lInterp Mo tk) progMor :=
  (lStepsPreserveMeaning Mo tk
    (steps_sound (fun hn => lFire_sound hn) (fun _ hk => hk) h)).symm

/-! ### Then an instance is called in -/

def run (Mo : LaxMonad) (tk : Nat → Mo.T Nat) : bden (lFrame Mo) (.circ Num) :=
  beval (lInterp Mo tk) progMor PUnit.unit

abbrev wr : LaxMonad :=
  writer (List Nat) [] (fun x y => x ++ y) (fun _ => rfl) List.append_nil List.append_assoc

theorem run_identity : (run identity (fun n => n) : Nat) = (20 : Nat) := rfl

theorem run_writer :
    (run wr (fun n => ([n], n)) : List Nat × Nat)
      = ((([5, 4] : List Nat), (20 : Nat)) : List Nat × Nat) := rfl

theorem run_state :
    (run (state Nat) (fun n s => (s + n, n)) : Nat → Nat × Nat) 0
      = (((9 : Nat), (20 : Nat)) : Nat × Nat) := rfl

theorem run_nondet :
    (run nondet (fun n => [n, n + 1]) : List Nat) = ([20, 25, 24, 30] : List Nat) := rfl

/-- info: 20 -/
#guard_msgs in #eval (run identity (fun n => n) : Nat)
/-- info: ([5, 4], 20) -/
#guard_msgs in #eval (run wr (fun n => ([n], n)) : List Nat × Nat)
/-- info: [20, 25, 24, 30] -/
#guard_msgs in #eval (run nondet (fun n => [n, n + 1]) : List Nat)

/-- **One program, one signature, four instances.** -/
theorem one_language_four_instances :
    (run identity (fun n => n) : Nat) = (20 : Nat)
      ∧ (run wr (fun n => ([n], n)) : List Nat × Nat)
          = ((([5, 4] : List Nat), (20 : Nat)) : List Nat × Nat)
      ∧ (run (state Nat) (fun n s => (s + n, n)) : Nat → Nat × Nat) 0
          = (((9 : Nat), (20 : Nat)) : Nat × Nat)
      ∧ (run nondet (fun n => [n, n + 1]) : List Nat) = ([20, 25, 24, 30] : List Nat) :=
  ⟨run_identity, run_writer, run_state, run_nondet⟩

/-! ### Nothing the extension broke

The data language's own results, restated in the extended one.  Adding
`tick` did not change how data computes, and did not change the place
layer's hold over it. -/

/-- `2 + 3`, as a ground morphism of the language. -/
def lInner : BMor lSig .unit Num :=
  mapM (inlH _ _) (dapp nsp .add (dtup nsp
    (dlit nsp .unit (show NLit Num from 2)) (dlit nsp .unit (show NLit Num from 3))))

def lSealed : BMor lSig (.ctrl "note" .unit) (.ctrl "note" Num) := .cmapC "note" lInner
def lOpened : BMor lSig (.ctrl "room" .unit) (.ctrl "room" Num) := .cmapC "room" lInner

/-- **Activity still governs data**, in the language that has effects in
    it.  `Locus/Data.lean`'s `activity_governs_data`, transported. -/
theorem l_activity_still_governs_data :
    steps lFire lAct lSealed = []
      ∧ (steps lFire lAct lOpened).length = 1 :=
  ⟨rfl, rfl⟩

end L
end Locus
