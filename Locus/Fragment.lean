/-
  locus — THE ◯-FREE FRAGMENT: confluence, and unique normal forms.

  WHY A FRAGMENT.  Milner's bigraphs have no modality.  The part of locus
  that is bigraphical in his sense is therefore the language with `◯`
  carrying no rules: the data rules and the administrative ones, and not
  `monadRules`.  That rule set is named `pureRules` below.  It is not a
  new language — `lRuleSet` is literally the union of `pureRules` with
  `monadRules`, so everything here is a statement about a sub-feature of
  the one language, in the sense of `Locus/Theory.lean`.

  Note what is NOT dropped: `◯` stays in the SYNTAX, and `Reacts` keeps
  its `cmap` congruence case, so a reduction may still happen underneath a
  `◯`.  What the fragment drops is every rule whose redex mentions `◯`.
  So `.cmap f` reduces exactly when `f` does, and is a normal form exactly
  when `f` is.

  WHAT IS PROVED.

    pure_contracting        every rule of the fragment shrinks `size`
    pure_wf                 so reduction is well founded
    pure_locally_confluent  local confluence, by critical pairs
    pure_confluent          hence confluence, by `newman`
    pure_nf_unique          hence UNIQUE NORMAL FORMS

  and the last is the point: a program of the fragment has one answer, and
  a reduction strategy can change only how long it takes to find it.

  HOW THE CRITICAL-PAIR ANALYSIS IS DONE, and it is not the way the
  earlier hand analysis of critical pairs planned it.  The inversion
  principle is `PureStep`: an inductive with one constructor per rule shape, proved
  EQUIVALENT to `pureRules.Rule` (`pure_rule_iff`).  It is a derived
  inversion principle and not a second definition of the rules — the
  equivalence is what makes it safe to case on.  With it:

    root_det       the root reduction relation is a PARTIAL FUNCTION.
                   This is the root-overlap analysis, all of it: the four
                   redex shapes are pairwise disjoint except `idL`/`idR`
                   on `id ; id`, where both give `id`.
    no_react_*     the nested-overlap analysis: the leaves `id`, `del`,
                   `copy` and `box` have no reduction, and neither do the
                   compound subterms `del d ; lit v` and its tensor, which
                   is why the δ and pairing redexes have no reducible
                   proper subterm.
    rule_vs_any    a root step against an arbitrary step, which is the
                   whole critical-pair table in one theorem.

  TWO CORRECTIONS TO THE HAND ANALYSIS, found by writing the proof.

  (1) The hand analysis gave the nested overlaps as `cmapFuse`, `retBind`
      and `idR`, the three rules with a parameter.  There are FOUR: `idL`'s
      redex `id ; f` carries the parameter `f` too, and a reduction inside
      it is a genuine nested overlap.  It joins — both sides reach `f'` —
      so the omission costs nothing but a case, and that case is
      `rule_vs_any`'s `compR`/`idL` branch below, which the proof cannot
      do without.

  (2) The hand analysis's REASON for δ and pairing having no nested
      overlap was that each sub-position is a leaf or a `tens`.  That is false as
      stated: δ's redex `(del d ; lit v) ; op o` has the proper subterm
      `del d ; lit v`, which is a `comp`, and the pairing redex has two of
      them.  The conclusion survives — `no_react_dlit` proves those
      subterms are irreducible — but it needs an argument rather than an
      inspection, because a `comp` is exactly the shape every rule but one
      is rooted at.

  Neither correction changes the verdict.  They are recorded because a
  critical-pair analysis whose reasons are wrong is a table one cannot
  reuse, and the whole value of the document is that it is meant to be
  checked against.
-/
import Locus.Confluence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
namespace L

open Arith (NLit NOp)

/-! ## The rule set

`lRuleSet` minus the modality: the data rules and the administrative
ones. -/

/-- **The ◯-free fragment's rules.**  `lRuleSet` is
    `(ruleSetOf lPRules).union ((monadRules lSig).union (adminRules lSig))`;
    this is the same union with the middle term deleted. -/
def pureRules : RuleSet lSig := (ruleSetOf lPRules).union (adminRules lSig)

/-- Every reduction of the fragment is a reduction of the language.  The
    fragment restricts the rules, not the syntax. -/
theorem pure_in_l {act : String → Prop} {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : Reacts pureRules act f g) : Reacts lRuleSet act f g := by
  refine reacts_mono_rules ?_ h
  rintro x y u v (hd | ha)
  · exact Or.inl hd
  · exact Or.inr (Or.inr ha)

/-! ## The inversion principle

`pureRules.Rule` is a union of an indexed family of parametric rules with
an inductive one, and neither shape is convenient to case on.  `PureStep`
is: one constructor per rule, with the redex written out.  `pure_rule_iff`
proves it says the same thing, which is what licenses using it as the
inversion principle everywhere below. -/

/-- The four rules of the fragment, written as redex/reactum pairs.
    Constructor-for-rule, so `cases` on one is the critical-pair case
    split. -/
inductive PureStep : {a b : BTy String Unit} → BMor lSig a b → BMor lSig a b → Prop where
  /-- **δ**: an operation meets a literal and computes. -/
  | delta (d : BTy String Unit) (x y : BTy String Unit) (o : NOp String x y) (v : NLit x)
      {r : NLit y} (hr : r = nsp.step o v) :
      PureStep (.comp (.comp (.del d) (.box (.inl (.lit v)))) (.box (.inl (.op o))))
               (.comp (.del d) (.box (.inl (.lit r))))
  /-- **pair**: two literals side by side are one literal. -/
  | pair (d : BTy String Unit) (x y : BTy String Unit) (u : NLit x) (v : NLit y)
      {r : NLit (.tensor x y)} (hr : r = nsp.pair u v) :
      PureStep (.comp (.copy d) (.tens (.comp (.del d) (.box (.inl (.lit u))))
                                       (.comp (.del d) (.box (.inl (.lit v))))))
               (.comp (.del d) (.box (.inl (.lit r))))
  /-- **idL**: a left identity is administrative noise. -/
  | idL {a b : BTy String Unit} (f : BMor lSig a b) : PureStep (.comp (.id a) f) f
  /-- **idR**: and so is a right one. -/
  | idR {a b : BTy String Unit} (f : BMor lSig a b) : PureStep (.comp f (.id b)) f

/-- Each of the four is a rule.  Written as a match rather than by `cases`
    so that the parameters of the parametric rules can be named. -/
theorem step_to_rule : ∀ {a b : BTy String Unit} {f g : BMor lSig a b},
    PureStep f g → pureRules.Rule f g
  | _, _, _, _, .delta d x y o v rfl =>
      Or.inl ⟨Sum.inl (d, x, y), PFires.fire (π := lPRules (Sum.inl (d, x, y))) (o, v) rfl rfl⟩
  | _, _, _, _, .pair d x y u v rfl  =>
      Or.inl ⟨Sum.inr (d, x, y), PFires.fire (π := lPRules (Sum.inr (d, x, y))) (u, v) rfl rfl⟩
  | _, _, _, _, .idL f           => Or.inr (AdminStep.idL f)
  | _, _, _, _, .idR f           => Or.inr (AdminStep.idR f)

/-- **`PureStep` is the fragment's rule relation.**  So casing on a
    `PureStep` is a legitimate inversion of `pureRules.Rule`, and every
    case analysis below is an analysis of the rules themselves. -/
theorem pure_rule_iff {a b : BTy String Unit} {f g : BMor lSig a b} :
    pureRules.Rule f g ↔ PureStep f g := by
  constructor
  · rintro (⟨i, hf⟩ | hadm)
    · cases i with
      | inl p =>
          cases hf with
          | fire q h₁ h₂ => subst h₁; subst h₂; exact .delta p.1 p.2.1 p.2.2 q.1 q.2 rfl
      | inr p =>
          cases hf with
          | fire q h₁ h₂ => subst h₁; subst h₂; exact .pair p.1 p.2.1 p.2.2 q.1 q.2 rfl
    · cases hadm with
      | idL _ => exact .idL _
      | idR _ => exact .idR _
  · exact step_to_rule

/-! ## Termination

Both halves were already proved contracting in `Locus/Terminate.lean`, so
the fragment inherits termination from the language rather than needing an
argument of its own. -/

/-- **Every rule of the fragment shrinks the term.** -/
theorem pure_contracting : Contracting pureRules := by
  rintro a b f g (h | h)
  · exact data_contracting h
  · exact admin_contracting h

/-- So reduction in the fragment is well founded — the hypothesis `newman`
    wants. -/
theorem pure_wf {act : String → Prop} (a b : BTy String Unit) :
    WellFounded (fun (g f : BMor lSig a b) => Reacts pureRules act f g) :=
  reacts_wf pure_contracting a b

/-- **The fragment terminates.** -/
theorem pure_terminates {act : String → Prop} {a b : BTy String Unit}
    (seq : Nat → BMor lSig a b) (h : ∀ n, Reacts pureRules act (seq n) (seq (n + 1))) :
    False :=
  no_infinite pure_contracting seq h

section
variable {act : String → Prop}

/-! ## The nested-overlap analysis

What has to be true for the δ and pairing redexes to have no reducible
proper subterm.  Four leaves, and the two compound subterms those redexes
actually contain. -/

/-- An identity is a normal form. -/
theorem no_react_id {a : BTy String Unit} {g : BMor lSig a a} :
    ¬ Reacts pureRules act (.id a) g := by
  intro h; cases h with | rule hr => cases pure_rule_iff.mp hr

/-- A discard is a normal form. -/
theorem no_react_del {a : BTy String Unit} {g : BMor lSig a .unit} :
    ¬ Reacts pureRules act (.del a) g := by
  intro h; cases h with | rule hr => cases pure_rule_iff.mp hr

/-- A copy is a normal form. -/
theorem no_react_copy {a : BTy String Unit} {g : BMor lSig a (.tensor a a)} :
    ¬ Reacts pureRules act (.copy a) g := by
  intro h; cases h with | rule hr => cases pure_rule_iff.mp hr

/-- A primitive is a normal form: no rule of the fragment is rooted at a
    box, and a box has no subterm. -/
theorem no_react_box {a b : BTy String Unit} {c : lSig.Box a b} {g : BMor lSig a b} :
    ¬ Reacts pureRules act (.box c) g := by
  intro h; cases h with | rule hr => cases pure_rule_iff.mp hr

/-- **A literal in a context is a normal form.**  This is the case
    the hand analysis missed: `del d ; lit v` is the proper subterm of
    the δ redex and it is a `comp`, not a leaf, so its irreducibility is a
    theorem rather than an inspection. -/
theorem no_react_dlit {d x : BTy String Unit} {v : NLit x} {g : BMor lSig d x} :
    ¬ Reacts pureRules act (.comp (.del d) (.box (.inl (.lit v)))) g := by
  intro h
  cases h with
  | rule hr => cases pure_rule_iff.mp hr
  | compL _ h => exact no_react_del h
  | compR _ h => exact no_react_box h

/-- And so is a pair of them, which is the pairing redex's proper
    subterm. -/
theorem no_react_dtup {d x y : BTy String Unit} {u : NLit x} {v : NLit y}
    {g : BMor lSig (.tensor d d) (.tensor x y)} :
    ¬ Reacts pureRules act (.tens (.comp (.del d) (.box (.inl (.lit u))))
                                  (.comp (.del d) (.box (.inl (.lit v))))) g := by
  intro h
  cases h with
  | rule hr => cases pure_rule_iff.mp hr
  | tensL _ h => exact no_react_dlit h
  | tensR _ h => exact no_react_dlit h

/-! ## The root-overlap analysis

One theorem, and it is stronger than the document's claim.  The document
enumerates the root overlaps and finds one, `idL`/`idR` on `id ; id`, and
observes that both sides give `id`.  Equivalently, and more usefully: the
ROOT reduction relation of the fragment is a partial FUNCTION. -/

/-- **Two rules at the root of the same term give the same reduct.**  The
    δ and pairing redexes determine their own parameters, the four shapes
    are pairwise distinct, and the single genuine overlap — `id ; id`, by
    `idL` and by `idR` — has `id` on both sides. -/
theorem root_det {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : PureStep f g₁) (h2 : PureStep f g₂) : g₁ = g₂ := by
  -- The reducts are free indices with their computation as a field (see the
  -- `slime` skill), so `subst_vars` puts back what the unifier used to
  -- impose silently.
  cases h1 <;> cases h2 <;> subst_vars <;> rfl

/-! ## A root step against any step

The critical-pair table, assembled.  A reduction at the root and a
reduction anywhere at all always join. -/

/-- **A root step and an arbitrary step join.**  The congruence cases are
    where the nested overlaps live: a step inside a δ or pairing redex is
    impossible by the `no_react_*` lemmas, and a step inside an `idL` or
    `idR` redex is the parameter moving, which both sides can follow. -/
theorem rule_vs_any {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : pureRules.Rule f g₁) (h2 : Reacts pureRules act f g₂) :
    Joinable pureRules act g₁ g₂ := by
  cases h2 with
  | rule hr2 =>
      exact ⟨g₁, .refl _, (root_det (pure_rule_iff.mp h1) (pure_rule_iff.mp hr2)) ▸ .refl _⟩
  | @compL _ _ _ f₀ f₀' g₀ hf =>
      cases pure_rule_iff.mp h1
      · exact absurd hf no_react_dlit
      · exact absurd hf no_react_copy
      · exact absurd hf no_react_id
      · exact ⟨f₀', .one hf, .one (.rule (step_to_rule (.idR f₀')))⟩
  | @compR _ _ _ f₀ g₀ g₀' hg =>
      cases pure_rule_iff.mp h1
      · exact absurd hg no_react_box
      · exact absurd hg no_react_dtup
      · exact ⟨g₀', .one hg, .one (.rule (step_to_rule (.idL g₀')))⟩
      · exact absurd hg no_react_id
  | tensL _ _ => cases pure_rule_iff.mp h1
  | tensR _ _ => cases pure_rule_iff.mp h1
  | cmap _ => cases pure_rule_iff.mp h1
  | ctrl _ _ _ => cases pure_rule_iff.mp h1

/-! ## Local confluence -/

/-- **THE ◯-FREE FRAGMENT IS LOCALLY CONFLUENT**, under every activity
    assignment.  The critical-pair content is `rule_vs_any`; the induction
    that turns it into local confluence is general and lives in
    `Locus/Confluence.lean`. -/
theorem pure_locally_confluent : LocallyConfluent pureRules act :=
  locallyConfluent_of_rootJoins rule_vs_any

/-! ## Confluence, and unique normal forms -/

/-- **THE ◯-FREE FRAGMENT IS CONFLUENT.**  Newman's lemma, with the
    termination side `pure_wf` and the local side `pure_locally_confluent`
    — the first confluence result for any part of locus. -/
theorem pure_confluent : Confluent pureRules act :=
  newman (fun a b => pure_wf a b) pure_locally_confluent

/-- **AND ITS NORMAL FORMS ARE UNIQUE.**  Two irreducible terms reachable
    from the same program are the same term, so "the answer" is a function
    of the program and not of the reduction strategy. -/
theorem pure_nf_unique {a b : BTy String Unit} {f g₁ g₂ : BMor lSig a b}
    (h1 : RTC pureRules act f g₁) (h2 : RTC pureRules act f g₂)
    (n1 : NormalForm pureRules act g₁) (n2 : NormalForm pureRules act g₂) : g₁ = g₂ :=
  nf_unique pure_confluent h1 h2 n1 n2

/-! ### Two normal forms, exhibited

The uniqueness theorem is worth nothing if nothing is a normal form, so
here are two: a literal in a context, and an identity. -/

/-- A literal in a context is a normal form of the fragment. -/
theorem dlit_normal {d x : BTy String Unit} (v : NLit x) :
    NormalForm pureRules act (.comp (.del d) (.box (.inl (.lit v))) : BMor lSig d x) :=
  fun _ => no_react_dlit

/-- And so is an identity. -/
theorem id_normal (a : BTy String Unit) :
    NormalForm pureRules act (.id a : BMor lSig a a) :=
  fun _ => no_react_id

end

end L
end Locus
