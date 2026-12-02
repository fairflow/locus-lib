/-
  locus — parametric rules, and the match triple.

  PROVENANCE.  This file is shaped by reading `bigraphs/jlibbig`
  ([jLibBig]), a Java library for bigraphical reactive systems.  Two things
  were learned from it, and one earlier claim about it was wrong.

  WRONG: an earlier claim that jLibBig implements IPO matching.  It does
  not.  A grep for `idem`, `IPO`, `RPO` and `pushout` across the whole
  repository returns nothing.  The IPO attribution belonged to DBtk, a
  different tool, and the two were conflated.  Relative pushouts remain
  unimplemented here and unread anywhere.

  LEARNED, and implemented below.  In jLibBig (`core/Match.java`) a match
  of a redex `R` in a bigraph `G` is a triple `⟨C, R, P⟩` of context, redex
  and parameter whose composite is `G`; and its agent matcher
  (`std/AgentMatch.java`) takes the redex as `F` placed beside a suitable
  identity, with a ground parameter.

  THE GAP THAT NAMES.  `Locus/Reaction.lean` has C — `reacts_iff_context`
  proves the inductive closure IS closure under active contexts — and it has
  R.  It has no P.  A `RuleSet` relates two CLOSED terms at the same type,
  so every rule is ground and nothing can be passed through a reaction.

  That is not a cosmetic lack.  It is why `Locus/CCS.lean` had to write the
  communication rule as a single enormous pattern: `α.p | ᾱ.q ⟶ p | q` has
  the continuations as PARAMETERS, and with no parameter in the rule format
  they had to be smuggled into the matched term.

  WHAT THIS FILE ADDS.  A rule with a parameter, in exactly that shape, and
  the match triple as a first-class object, with the theorem that reaction
  is precisely the existence of one.  Matching itself stays the caller's
  problem — jLibBig solves it as a constraint satisfaction problem and this
  file solves it not at all; what it does is let a rule be STATED
  declaratively and a matcher be PROVED against it, instead of the matcher
  being the only statement there is.
-/
import Locus.LTS

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type} {S : BSig C B}

/-- A **parametric rule**: redex and reactum at one interface, both indexed
    by a parameter.  Milner's parametric rules carry an instantiation map
    from the reactum's holes to the redex's; here that map is however
    `reactum` chooses to use the parameter, which is the same information
    and needs no separate coherence condition. -/
structure PRule (S : BSig C B) where
  Par     : Type
  dom     : BTy C B
  cod     : BTy C B
  redex   : Par → BMor S dom cod
  reactum : Par → BMor S dom cod

/-- What one parametric rule relates.

    **No green slime in the morphism indices.**  `π.redex p` is a field of a
    VARIABLE record applied to the constructor's own `p`, so the head is
    stuck: at an abstract `π` the unifier cannot invert it.  Every use here
    instantiates `π` to a concrete rule, where `redex` unfolds and inversion
    works — which is how a slimed family passes unnoticed.  The two
    morphisms are free indices with the equations as fields (McBride's
    "fording").  `π.dom` and `π.cod` stay computed: they mention nothing the
    constructor binds (`slime` skill §2, verdict *fixed*). -/
inductive PFires (π : PRule S) : {a b : BTy C B} → BMor S a b → BMor S a b → Prop where
  | fire {f g : BMor S π.dom π.cod} (p : π.Par)
      (hf : f = π.redex p) (hg : g = π.reactum p) : PFires π f g

/-- A family of parametric rules as a `RuleSet`, so everything already
    proved about `Reacts` applies unchanged. -/
def ruleSetOf {ι : Type} (π : ι → PRule S) : RuleSet S where
  Rule := fun {_ _} f g => ∃ i, PFires (π i) f g

section
variable {ι : Type} {π : ι → PRule S} {act : C → Prop}

/-- **The match triple**, `⟨C, R, P⟩`: a decomposition of `g` as an ACTIVE
    context around an instance of a redex.  `idx` and `par` together are
    jLibBig's `R`; `ctx` is its `C`; `par` is its `P`. -/
structure RedexMatch (π : ι → PRule S) (act : C → Prop)
    {x y : BTy C B} (g : BMor S x y) where
  idx  : ι
  par  : (π idx).Par
  ctx  : Ctx S (π idx).dom (π idx).cod x y
  live : ActiveC act ctx
  eq   : g = plug ctx ((π idx).redex par)

/-- What a match reduces to: the same context around the reactum. -/
def RedexMatch.reduct {x y : BTy C B} {g : BMor S x y}
    (M : RedexMatch π act g) : BMor S x y :=
  plug M.ctx ((π M.idx).reactum M.par)

/-- **Reaction is exactly the existence of a match.**

    This is `reacts_iff_context` with the parameter put back, and it is the
    formal content of jLibBig's `Match` interface: `g` reacts to `g'` when
    `g` decomposes as `C ; R ; P` with `C` active, and `g'` is the same `C`
    and `P` around the reactum. -/
theorem reacts_iff_match {x y : BTy C B} {g g' : BMor S x y} :
    Reacts (ruleSetOf π) act g g' ↔ ∃ M : RedexMatch π act g, g' = M.reduct := by
  constructor
  · intro h
    obtain ⟨u, v, K, r, r', hA, ⟨i, hr⟩, rfl, rfl⟩ := (reacts_iff_context _ _ g g').mp h
    cases hr with
    | fire p hf hg => subst hf; subst hg; exact ⟨⟨i, p, K, hA, rfl⟩, rfl⟩
  · rintro ⟨M, rfl⟩
    refine (reacts_iff_context _ _ _ _).mpr
      ⟨_, _, M.ctx, (π M.idx).redex M.par, (π M.idx).reactum M.par, M.live,
        ⟨M.idx, .fire M.par rfl rfl⟩, M.eq, rfl⟩

/-- The reduct of a match really is a reaction. -/
theorem RedexMatch.reacts {x y : BTy C B} {g : BMor S x y}
    (M : RedexMatch π act g) : Reacts (ruleSetOf π) act g M.reduct :=
  reacts_iff_match.mpr ⟨M, rfl⟩

end

/-! ### A ground rule is a parametric rule with no parameter

So nothing already written is displaced: the old format is the `Par = Unit`
case, and `PUnit` rather than `Unit` only to keep the universe small. -/

/-- The parametric rule that fires exactly once, on one pair. -/
def PRule.ground {a b : BTy C B} (r r' : BMor S a b) : PRule S where
  Par     := PUnit
  dom     := a
  cod     := b
  redex   := fun _ => r
  reactum := fun _ => r'

theorem ground_fires {a b : BTy C B} (r r' : BMor S a b) :
    PFires (PRule.ground r r') r r' := .fire PUnit.unit rfl rfl

end Locus
