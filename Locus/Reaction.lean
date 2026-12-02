/-
  locus — the reaction relation.

  Until now the calculus had only EQUATIONS.  `MEq` and `BMEq` are
  undirected: two terms are equal or they are not, and nothing runs.  This
  file adds a dynamics, in the shape Milner gives bigraphical reactive
  systems: a set of reaction rules, and a relation closed under the term
  formers, which is how a monoidal calculus says "in any context".

  Three things fall out of the typing.

  SUBJECT REDUCTION IS FREE.  A rule is a pair of morphisms AT THE SAME
  TYPE, so a reduct has the type its redex had, by construction rather than
  by theorem.

  ACTIVITY IS WHERE THE PLACE LAYER FINALLY DOES SOMETHING.  Reduction
  under a control requires that control to be ACTIVE.  A passive control is
  a region whose contents do not run until something opens it — a suspended
  computation, an unopened message, a quoted term.  `passive_blocks` proves
  it blocks.  Note what this means for the architecture: the place layer
  carries no EQUATIONAL content (that was `collapsePreserves`) and yet it
  carries real DYNAMIC content.  Those are not in tension; they say the
  boundary decides *when* things happen, not *what* they mean.

  RULES DRAWN FROM THE EQUATIONS ARE SOUND.  `reacts_sound`: if every rule
  is a `BMEq` equation, reaction preserves denotation.  That is the
  orientation reading — a dynamics is the equational theory with a
  direction chosen — and it is the only dynamics for which the existing
  model is already a model.  A rule set that is not equational is allowed by
  the definition and gets no such guarantee, which is the honest place to
  leave it.

  NOT HERE: labelled transitions, and therefore no bisimulation and no
  behavioural theory.  Milner's contextual-label machinery is the next
  object, not this one.
-/
import Locus.BigraphModel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

open scoped BTy

variable {C B : Type}

/-- A reaction rule set: redex/reactum pairs AT THE SAME TYPE. -/
structure RuleSet (S : BSig C B) where
  Rule : {a b : BTy C B} → BMor S a b → BMor S a b → Prop

/-- Reaction: directed, and closed under the term formers, which is how a
    monoidal calculus says "in any context".  Reduction under a control
    needs that control to be ACTIVE. -/
inductive Reacts {S : BSig C B} (R : RuleSet S) (act : C → Prop) :
    {a b : BTy C B} → BMor S a b → BMor S a b → Prop where
  | rule {a b} {f g : BMor S a b} : R.Rule f g → Reacts R act f g
  | compL {a b c} {f f' : BMor S a b} (g : BMor S b c) :
      Reacts R act f f' → Reacts R act (.comp f g) (.comp f' g)
  | compR {a b c} (f : BMor S a b) {g g' : BMor S b c} :
      Reacts R act g g' → Reacts R act (.comp f g) (.comp f g')
  | tensL {a b c d} {f f' : BMor S a b} (g : BMor S c d) :
      Reacts R act f f' → Reacts R act (.tens f g) (.tens f' g)
  | tensR {a b c d} (f : BMor S a b) {g g' : BMor S c d} :
      Reacts R act g g' → Reacts R act (.tens f g) (.tens f g')
  | cmap {a b} {f f' : BMor S a b} :
      Reacts R act f f' → Reacts R act (.cmap f) (.cmap f')
  | ctrl (k : C) {a b} {f f' : BMor S a b} :
      act k → Reacts R act f f' → Reacts R act (.cmapC k f) (.cmapC k f')

variable {S : BSig C B} {M : BFrame C B} {R : RuleSet S} {act : C → Prop}

/-- **Reaction preserves denotation, when the INTERPRETATION validates the
    rules.**

    This is the weaker and more useful hypothesis.  `reacts_sound` below
    asks the rules to be equations of `BMEq`, which a rule set over
    uninterpreted boxes can never satisfy: `BMEq` says nothing about what
    `box "knock"` means, so no orientation of it is an equation.  A rule set
    like that gets no guarantee from `reacts_sound` at all — reduction is
    then a rewriting relation on syntax with no connection to the model.

    What a language actually has is a model in which its primitives mean
    something and its rules hold.  That is this hypothesis, and under it
    every reaction preserves meaning. -/
theorem reacts_valid (I : BInterp S M)
    (hR : ∀ {a b : BTy C B} {f g : BMor S a b}, R.Rule f g → beval I f = beval I g)
    {a b : BTy C B} {f g : BMor S a b} (h : Reacts R act f g) :
    beval I f = beval I g := by
  induction h with
  | rule hr            => exact hR hr
  | compL g _ ih       => funext x; show _ = _; simp only [beval, ih]; try rfl
  | compR f _ ih       => funext x; show _ = _; simp only [beval, ih]; try rfl
  | tensL g _ ih       => funext x; show _ = _; simp only [beval, ih]; try rfl
  | tensR f _ ih       => funext x; show _ = _; simp only [beval, ih]; try rfl
  | cmap _ ih          => funext x; show _ = _; simp only [beval, ih]; try rfl
  | ctrl k _ _ ih      => funext x; show _ = _; simp only [beval, ih]; try rfl

/-- **Reaction preserves denotation, when the rules are equations.**  The
    orientation reading, and a corollary of `reacts_valid`. -/
theorem reacts_sound (I : BInterp S M)
    (hR : ∀ {a b : BTy C B} {f g : BMor S a b}, R.Rule f g → BMEq f g)
    {a b : BTy C B} {f g : BMor S a b} (h : Reacts R act f g) :
    beval I f = beval I g :=
  reacts_valid I (fun hr => soundB I (hR hr)) h

/-- **A passive control blocks reaction inside it.** -/
theorem passive_blocks {k : C} (hk : ¬ act k)
    {a b : BTy C B} {f f' : BMor S a b}
    (hnr : ¬ R.Rule (.cmapC k f) (.cmapC k f')) :
    ¬ Reacts R act (.cmapC k f) (.cmapC k f') := by
  intro h
  cases h with
  | rule hr        => exact hnr hr
  | ctrl _ hact _  => exact hk hact


/-! ### Reaction is nondeterministic, and positionally so

Worth exhibiting rather than assuming, because everything about steering a
reduction rests on it.

The interesting nondeterminism is not two rules competing — that is obvious
and avoidable by writing fewer rules. It is ONE rule matching in TWO PLACES.
Below, a single rule rewrites the primitive `a` to `b`, and the term `a ∘ a`
steps to two distinct terms depending on which occurrence fires.

No strategy in the calculus picks between them, and none should: a strategy
is a decision about the language, not a fact about it. Which means a tool
that animates reduction has to get the choice from somewhere, and while the
language is being designed the honest place to get it from is the person
designing it. -/

def ndSig : BSig Unit String := { Box := fun _ _ => String }
abbrev NT : BTy Unit String := .base "A"
abbrev BoxA : BMor ndSig NT NT := .box "a"
abbrev BoxB : BMor ndSig NT NT := .box "b"

/-- ONE rule: the primitive `a` becomes `b`. -/
def ndRules : RuleSet ndSig where
  Rule := fun {_ _} f g => HEq f BoxA ∧ HEq g BoxB

theorem fires : Reacts ndRules (fun _ => True) BoxA BoxB := .rule ⟨HEq.rfl, HEq.rfl⟩

/-- A term with TWO occurrences of the redex. -/
def two   : BMor ndSig NT NT := .comp BoxA BoxA
def left  : BMor ndSig NT NT := .comp BoxB BoxA
def right : BMor ndSig NT NT := .comp BoxA BoxB

theorem step_left  : Reacts ndRules (fun _ => True) two left  := .compL _ fires
theorem step_right : Reacts ndRules (fun _ => True) two right := .compR _ fires

theorem left_ne_right : left ≠ right := by
  intro h
  injection h with _ _ _ h1 h2
  exact String.noConfusion (BMor.box.inj h1) (by decide)

end Locus
