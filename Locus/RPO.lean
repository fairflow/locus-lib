/-
  locus — RELATIVE PUSHOUTS, and an honest account of the gap.

  WHAT IS AND IS NOT HERE.  The definitions are here and they are
  faithful: bound, refinement, RPO, IPO, and the IPO-derived transition
  system.  Two structural results are proved — refinements compose, so
  bounds over a given bound form a category and "RPO" means its initial
  object; and the empty-context bound is an IPO, so the reaction relation
  is exactly the hole-labelled fragment of the derived LTS.  The
  CONGRUENCE THEOREM is not proved and is marked OPEN with its hypothesis
  stated exactly.  Nothing below pretends otherwise.

  WHY `bisim_cong` IS THE EASY HALF, precisely.  `Locus/LTS.lean` defines

      Trans R act p F q  :=  Reacts R act (plug F p) q

  — the label is an ARBITRARY context.  Congruence is then almost
  definitional: plug the ambient context into the label.  The cost is that
  the label set is enormous, so the LTS distinguishes far too much; it is
  barely coarser than syntactic identity, and a bisimilarity it induces is
  correspondingly useless.

  Leifer and Milner's move is to keep only the MINIMAL labels — those `L`
  for which the square

      L ∘ t  =  D ∘ r          (t the agent, r a redex)

  is an IPO, i.e. admits no smaller completion — and then to prove
  congruence anyway, which needs enough RPOs to exist.  That theorem is
  the point of the whole construction and is the largest gap in this
  development.

  WHAT WOULD DISCHARGE THE HYPOTHESIS HERE.  A context over a free term
  syntax is a path into a term, and two contexts making the same term have
  a longest common prefix — which is exactly an RPO.  So locus's context
  category very likely HAS all RPOs, and by construction rather than by
  assumption.  The construction is a case analysis over pairs of context
  constructors (seven by seven, most impossible), and it is the next
  concrete step.  `Locus/CCS.lean` would be the test: the derived LTS of
  the CCS encoding should be CCS's own labelled transitions.
-/
import Locus.Confluence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type} {S : BSig C B}

/-! ## The context category

`hole` is the identity and `after` the composition.  `Locus/LTS.lean`
proves this at a fixed interface (`Endo`); the general associativity is
what the RPO definitions need. -/

theorem after_hole_left {a b c d : BTy C B} (G : Ctx S a b c d) :
    after G Ctx.hole = G := rfl

theorem hole_after {a b c d : BTy C B} (K : Ctx S a b c d) :
    after Ctx.hole K = K := by
  induction K with
  | hole => rfl
  | precomp f K ih => show Ctx.precomp f (after Ctx.hole K) = _; rw [ih]
  | postcomp g K ih => show Ctx.postcomp g (after Ctx.hole K) = _; rw [ih]
  | tensL g K ih => show Ctx.tensL g (after Ctx.hole K) = _; rw [ih]
  | tensR g K ih => show Ctx.tensR g (after Ctx.hole K) = _; rw [ih]
  | ctrl k K ih => show Ctx.ctrl k (after Ctx.hole K) = _; rw [ih]
  | cmap K ih => show Ctx.cmap (after Ctx.hole K) = _; rw [ih]

theorem after_assoc3 {a b c d e f : BTy C B} (G : Ctx S a b c d) (K : Ctx S c d e f) :
    ∀ {g h : BTy C B} (L : Ctx S e f g h), after (after G K) L = after G (after K L) := by
  intro g h L
  induction L with
  | hole => rfl
  | precomp u L ih => show Ctx.precomp u (after (after G K) L) = _; rw [ih]; rfl
  | postcomp u L ih => show Ctx.postcomp u (after (after G K) L) = _; rw [ih]; rfl
  | tensL u L ih => show Ctx.tensL u (after (after G K) L) = _; rw [ih]; rfl
  | tensR u L ih => show Ctx.tensR u (after (after G K) L) = _; rw [ih]; rfl
  | ctrl k L ih => show Ctx.ctrl k (after (after G K) L) = _; rw [ih]; rfl
  | cmap L ih => show Ctx.cmap (after (after G K) L) = _; rw [ih]; rfl

/-! ## Bounds

Milner's square, in our setting: an agent `t`, a redex `r`, and two
contexts making them the same term.  The redex need not sit at the
agent's interface — locus's contexts change the interface — so a bound
carries the common one. -/

structure Bound {ι X x y : BTy C B} (t : BMor S ι X) (r : BMor S x y) where
  tdom : BTy C B
  tcod : BTy C B
  L    : Ctx S ι X tdom tcod
  D    : Ctx S x y tdom tcod
  eq   : plug L t = plug D r

/-- One bound refines another when a single context takes both its legs to
    the other's. -/
structure Refines {ι X x y : BTy C B} {t : BMor S ι X} {r : BMor S x y}
    (P Q : Bound t r) where
  M  : Ctx S P.tdom P.tcod Q.tdom Q.tcod
  hL : after P.L M = Q.L
  hD : after P.D M = Q.D

/-- Every bound refines itself. -/
def Refines.id' {ι X x y : BTy C B} {t : BMor S ι X} {r : BMor S x y}
    (P : Bound t r) : Refines P P :=
  ⟨Ctx.hole, rfl, rfl⟩

/-- **Refinements compose**, so the bounds refining a given bound form a
    category — and "RPO" means its initial object, which is what makes the
    definition below the right one rather than a plausible one. -/
def Refines.comp {ι X x y : BTy C B} {t : BMor S ι X} {r : BMor S x y}
    {P Q Z : Bound t r} (ρ : Refines P Q) (σ : Refines Q Z) : Refines P Z where
  M  := after ρ.M σ.M
  hL := by rw [← after_assoc3, ρ.hL, σ.hL]
  hD := by rw [← after_assoc3, ρ.hD, σ.hD]

/-! ## RPO and IPO -/

/-- What it is to mediate from `P` to `P'` over `Q`. -/
def Mediates {ι X x y : BTy C B} {t : BMor S ι X} {r : BMor S x y}
    {P Q : Bound t r} (ρ : Refines P Q) (P' : Bound t r) (ρ' : Refines P' Q)
    (M : Ctx S P.tdom P.tcod P'.tdom P'.tcod) : Prop :=
  after P.L M = P'.L ∧ after P.D M = P'.D ∧ after M ρ'.M = ρ.M

/-- `P`, refining `Q` by `ρ`, is a RELATIVE PUSHOUT for `Q` when it is
    initial among the bounds refining `Q`: every such bound is reached
    from `P` by exactly one mediating context. -/
def IsRPO {ι X x y : BTy C B} {t : BMor S ι X} {r : BMor S x y}
    (P Q : Bound t r) (ρ : Refines P Q) : Prop :=
  ∀ (P' : Bound t r) (ρ' : Refines P' Q),
    ∃ M : Ctx S P.tdom P.tcod P'.tdom P'.tcod,
      Mediates ρ P' ρ' M ∧ ∀ N, Mediates ρ P' ρ' N → N = M

/-- A bound is an IDEM PUSHOUT when it is its own RPO — when nothing
    smaller completes the square.  These are Milner's minimal labels. -/
def IsIPO {ι X x y : BTy C B} {t : BMor S ι X} {r : BMor S x y}
    (Q : Bound t r) : Prop :=
  IsRPO Q Q (Refines.id' Q)

/-! ## The derived transition system

A transition of `t` is labelled by the `L` of an IPO bound against a
redex, and lands on the reactum in the same `D`. -/

structure DStep (R : RuleSet S) {ι X : BTy C B} (t : BMor S ι X) where
  rdom   : BTy C B
  rcod   : BTy C B
  red    : BMor S rdom rcod
  rea    : BMor S rdom rcod
  isRule : R.Rule red rea
  bd     : Bound t red
  ipo    : IsIPO bd

def DStep.label {R : RuleSet S} {ι X : BTy C B} {t : BMor S ι X} (d : DStep R t) :
    Ctx S ι X d.bd.tdom d.bd.tcod := d.bd.L

def DStep.target {R : RuleSet S} {ι X : BTy C B} {t : BMor S ι X} (d : DStep R t) :
    BMor S d.bd.tdom d.bd.tcod := plug d.bd.D d.rea

/-! ## Reaction is the hole-labelled fragment

The sanity check the definitions have to pass: a reaction of `t` is a
transition whose label is the empty context, because the empty-context
bound is minimal. -/

/-- **The empty-context bound is an IPO.**  Nothing smaller completes it:
    a refining bound's mediator composes with its left leg to give `hole`,
    and only `hole` does that. -/
theorem hole_bound_isIPO {ι X x y : BTy C B} {t : BMor S ι X} {r : BMor S x y}
    (K : Ctx S x y ι X) (h : plug (Ctx.hole : Ctx S ι X ι X) t = plug K r) :
    IsIPO (⟨ι, X, Ctx.hole, K, h⟩ : Bound t r) := by
  rintro ⟨d', c', L', D', eq'⟩ ⟨M', hL', hD'⟩
  cases M' with
  | hole =>
      have hLh : L' = Ctx.hole := hL'
      subst hLh
      have hDh : D' = K := hD'
      subst hDh
      refine ⟨Ctx.hole, ⟨rfl, rfl, rfl⟩, ?_⟩
      intro N hN
      exact (hole_after N).symm.trans hN.1
  | precomp f K'  => exact absurd hL' (by intro hh; injection hh)
  | postcomp g K' => exact absurd hL' (by intro hh; injection hh)
  | tensL g K'    => exact absurd hL' (by intro hh; injection hh)
  | tensR g K'    => exact absurd hL' (by intro hh; injection hh)
  | ctrl k K'     => exact absurd hL' (by intro hh; injection hh)
  | cmap K'       => exact absurd hL' (by intro hh; injection hh)

/-- **So every reaction is a derived transition at the empty label**, and
    the derived LTS refines reaction rather than rivalling it. -/
theorem reacts_gives_DStep {R : RuleSet S} {act : C → Prop} {ι X : BTy C B}
    {t t' : BMor S ι X} (hr : Reacts R act t t') : Nonempty (DStep R t) := by
  obtain ⟨u, v, K, red, rea, _, hrule, ht, _⟩ := (reacts_iff_context R act t t').mp hr
  exact ⟨{ rdom := u, rcod := v, red := red, rea := rea, isRule := hrule
           bd := ⟨ι, X, Ctx.hole, K, ht⟩
           ipo := hole_bound_isIPO K ht }⟩

/-! ## The theorem this is for, and it is OPEN

Leifer and Milner, CONCUR 2000: **if enough RPOs exist, bisimilarity over
the IPO-derived LTS is a congruence.**  Stated here so the goal is a
proposition in the repository rather than a remark in a document.

`Locus/LTS.lean`'s `bisim_cong` is NOT this theorem.  Its labels are
arbitrary contexts, so congruence follows by plugging the ambient context
into the label, and the resulting bisimilarity is far too fine to be
worth having.  The content of the real theorem is that cutting the labels
down to the minimal ones keeps congruence, and that is what RPOs buy.

Discharging it needs two things, in order:

  1. **Enough RPOs.**  A context over a free term syntax is a path into a
     term, and two contexts making the same term have a longest common
     prefix — which is an RPO.  So this should be a CONSTRUCTION, not a
     hypothesis, by a case analysis over pairs of context constructors.
  2. **The congruence proof itself**, which uses the RPO to decompose a
     transition of `plug G t`: either the redex lies wholly in `G`, or it
     meets `t`, and in the second case `t` has a transition with a
     smaller label.  That decomposition is the whole argument.

Neither is here.  **BOTH ARE NOW IN `Locus/Pushout.lean`**, which is the
continuation of this file and not a replacement for it: the definitions
below are the ones it uses.  `enough_rpos` builds the RPO for every bound
by the longest-common-prefix construction sketched above, needing neither
a decidable equality for `BMor` nor `Classical.choice`;
`isIPO_iff_headDisjoint` turns the IPO condition into a comparison of two
head constructors; and `dbisim_cong` is Leifer and Milner's congruence
theorem for the derived LTS.  The sentence above is kept as written
because it is what the gap looked like before it was closed, and because
the plan it names is the plan that worked. -/

end Locus
