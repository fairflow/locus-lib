/-
  locus — THE REGISTER: every computational gate, and whether it is one.

  WHY THIS FILE EXISTS.  Lean is very much more powerful than locus.  A
  reduction, an equation or a rule can be written down in Lean that has no
  standing in the definition of the language, and nothing about a green
  build would say so.  That is an advantage while exploring and a hazard
  when a theorem is supposed to be about locus rather than about Lean.

  So the question is not "do the proofs go through" but "what, exactly, is
  allowed to make a term move, and is all of it inside the definition".
  This file answers the first half in Lean; the rest of the register is
  prose, summarised below.

  WHAT IS PROVED HERE.

    lRuleSet_parametric   The language's rule set is ONE parametric rule
                          family in `Locus/Match.lean`'s format — Milner's
                          shape, redex and reactum at a shared interface,
                          indexed by a parameter.  Not three rule sets
                          glued by `union`, and not an inductive relation
                          that happens to be called a rule.
    l_reacts_iff_match    So every reaction of locus is a MATCH TRIPLE
                          ⟨C, R, P⟩: an active context around an instance
                          of a redex.  `Locus/Match.lean` proved that for
                          `ruleSetOf` families; this lands it on the
                          language.

  WHAT THE REGISTER RECORDS AND THIS FILE CANNOT PROVE: which rules are
  Milner-PARAMETRIC (the parameter fills a site, the reactum rearranges
  it) and which are GROUND FAMILIES (the
  parameter chooses the rule); where a reactum calls a Lean function rather
  than rearranging the redex; and which claims rest on `#eval` — the
  interpreter — rather than on `rfl` or `decide`, which the kernel checks.
-/
import Locus.Lang
import Locus.Fragment

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
namespace L

open Arith (NLit NOp)

/-! ## The language as one parametric family

Nine rule families, one index type.  The three groups `lRuleSet` unions
together are recovered as three groups of constructors, and nothing else
is added. -/

/-- The index of a rule of locus. -/
inductive LIdx where
  | data      : DIdx String Unit ⊕ DIdx String Unit → LIdx
  | etaMu     (a : BTy String Unit)
  | cmapEtaMu (a : BTy String Unit)
  | cmapFuse  (a b c : BTy String Unit)
  | retBind   (a b : BTy String Unit)
  | cmapId    (a : BTy String Unit)
  | idL       (a b : BTy String Unit)
  | idR       (a b : BTy String Unit)

/-- **The rules of locus, declaratively.**  Each is a redex and a reactum
    at one interface, with its parameter named. -/
def lAllRules : LIdx → PRule lSig
  | .data i => lPRules i
  | .etaMu a =>
      { Par := Unit, dom := .circ a, cod := .circ a
        redex := fun _ => .comp (.eta (.circ a)) (.mu a)
        reactum := fun _ => .id (.circ a) }
  | .cmapEtaMu a =>
      { Par := Unit, dom := .circ a, cod := .circ a
        redex := fun _ => .comp (.cmap (.eta a)) (.mu a)
        reactum := fun _ => .id (.circ a) }
  | .cmapFuse a b c =>
      { Par := BMor lSig a b × BMor lSig b c, dom := .circ a, cod := .circ c
        redex := fun t => .comp (.cmap t.1) (.cmap t.2)
        reactum := fun t => .cmap (.comp t.1 t.2) }
  | .retBind a b =>
      { Par := BMor lSig a b, dom := .circ a, cod := .circ b
        redex := fun f => .comp (.cmap (.comp f (.eta b))) (.mu b)
        reactum := fun f => .cmap f }
  | .cmapId a =>
      { Par := Unit, dom := .circ a, cod := .circ a
        redex := fun _ => .cmap (.id a)
        reactum := fun _ => .id (.circ a) }
  | .idL a b =>
      { Par := BMor lSig a b, dom := a, cod := b
        redex := fun f => .comp (.id a) f
        reactum := fun f => f }
  | .idR a b =>
      { Par := BMor lSig a b, dom := a, cod := b
        redex := fun f => .comp f (.id b)
        reactum := fun f => f }

/-- Firing rule `i` at parameter `p`.  Stating it this way lets the case
    analysis below hand Lean a defeq check rather than a higher-order
    unification problem. -/
theorem fires_of (i : LIdx) (p : (lAllRules i).Par) :
    (ruleSetOf lAllRules).Rule ((lAllRules i).redex p) ((lAllRules i).reactum p) :=
  ⟨i, .fire p rfl rfl⟩

/-- **THE LANGUAGE IS ONE PARAMETRIC RULE FAMILY.**  `lRuleSet` — a union
    of a `ruleSetOf` with two inductively-defined step relations — relates
    exactly the pairs one `ruleSetOf` family does.

    So there is no rule of locus outside the rule format, and no rule of
    the format outside locus. -/
theorem lRuleSet_parametric {a b : BTy String Unit} {f g : BMor lSig a b} :
    lRuleSet.Rule f g ↔ (ruleSetOf lAllRules).Rule f g := by
  constructor
  · rintro (⟨i, hi⟩ | hm | ha)
    · exact ⟨.data i, hi⟩
    · cases hm with
      | etaMu c             => exact fires_of (.etaMu c) ()
      | cmapEtaMu c         => exact fires_of (.cmapEtaMu c) ()
      | @cmapFuse x y z u v => exact fires_of (.cmapFuse x y z) (u, v)
      | @retBind x y u      => exact fires_of (.retBind x y) u
      | cmapId c            => exact fires_of (.cmapId c) ()
    · cases ha with
      | idL _ => exact fires_of (.idL a b) g
      | idR _ => exact fires_of (.idR a b) g
  · rintro ⟨i, hi⟩
    cases i with
    | data j       => cases hi with | fire p h₁ h₂ => subst h₁; subst h₂; exact Or.inl ⟨j, .fire p rfl rfl⟩
    | etaMu a      => cases hi with | fire _ h₁ h₂ => subst h₁; subst h₂; exact Or.inr (Or.inl (.etaMu a))
    | cmapEtaMu a  => cases hi with | fire _ h₁ h₂ => subst h₁; subst h₂; exact Or.inr (Or.inl (.cmapEtaMu a))
    | cmapFuse _ _ _ => cases hi with | fire p h₁ h₂ => subst h₁; subst h₂; exact Or.inr (Or.inl (.cmapFuse p.1 p.2))
    | retBind _ _  => cases hi with | fire p h₁ h₂ => subst h₁; subst h₂; exact Or.inr (Or.inl (.retBind p))
    | cmapId a     => cases hi with | fire _ h₁ h₂ => subst h₁; subst h₂; exact Or.inr (Or.inl (.cmapId a))
    | idL _ _      => cases hi with | fire p h₁ h₂ => subst h₁; subst h₂; exact Or.inr (Or.inr (.idL _))
    | idR _ _      => cases hi with | fire p h₁ h₂ => subst h₁; subst h₂; exact Or.inr (Or.inr (.idR _))

/-- The same at the level of reactions: the two presentations have the same
    dynamics, context closure and activity included. -/
theorem lReacts_parametric {act : String → Prop} {a b : BTy String Unit}
    {f g : BMor lSig a b} :
    Reacts lRuleSet act f g ↔ Reacts (ruleSetOf lAllRules) act f g := by
  constructor
  · intro h
    induction h with
    | rule hr => exact .rule (lRuleSet_parametric.mp hr)
    | compL g _ ih => exact .compL g ih
    | compR f _ ih => exact .compR f ih
    | tensL g _ ih => exact .tensL g ih
    | tensR f _ ih => exact .tensR f ih
    | cmap _ ih => exact .cmap ih
    | ctrl k hk _ ih => exact .ctrl k hk ih
  · intro h
    induction h with
    | rule hr => exact .rule (lRuleSet_parametric.mpr hr)
    | compL g _ ih => exact .compL g ih
    | compR f _ ih => exact .compR f ih
    | tensL g _ ih => exact .tensL g ih
    | tensR f _ ih => exact .tensR f ih
    | cmap _ ih => exact .cmap ih
    | ctrl k hk _ ih => exact .ctrl k hk ih

/-- **EVERY REACTION OF LOCUS IS A MATCH TRIPLE.**  jLibBig's `⟨C, R, P⟩`:
    the term decomposes as an ACTIVE context around an instance of a redex,
    and the reduct is the same context and parameter around the reactum.

    `Locus/Match.lean` proved this for a `ruleSetOf` family; with
    `lRuleSet_parametric` it is a statement about the language. -/
theorem l_reacts_iff_match {act : String → Prop} {a b : BTy String Unit}
    {f g : BMor lSig a b} :
    Reacts lRuleSet act f g
      ↔ ∃ M : RedexMatch lAllRules act f, g = M.reduct :=
  Iff.trans lReacts_parametric reacts_iff_match

/-- The ◯-free fragment is a SUB-FAMILY, not a separate language: every
    rule of `pureRules` is a rule of `lRuleSet`, hence of `lAllRules`.  So
    `pureRules` is not a second rule set over `lSig`, it is a restriction
    of the one there is. -/
theorem pure_parametric {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : pureRules.Rule f g) : (ruleSetOf lAllRules).Rule f g := by
  refine lRuleSet_parametric.mp ?_
  rcases h with hd | ha
  · exact Or.inl hd
  · exact Or.inr (Or.inr ha)

/-! ## Where the dynamics calls out to Lean

`PRule` lets the reactum be any function of the parameter.  Milner's
parametric rule is stricter: the reactum is the redex's parameter put back
through an INSTANTIATION, a map on sites that may copy, discard and permute
but cannot compute.  So `PRule` is strictly the more permissive format, and
the honest question is which rules of locus use the extra room.

Counting `box` constructors answers it exactly.  A rule that only
rearranges its parameter neither creates nor destroys a box; a rule that
computes does.  Seven of the nine families conserve boxes.  The two data
families do not — δ turns `⟨v⟩ ; op o` into `⟨step o v⟩`, and `step` is a
function of the `DataSpec`, which is to say an arbitrary Lean function.

That is not smuggling: `DataSpec` is a declared parameter of the language,
and a data rule could not compute otherwise.  But it IS the whole of the
place where locus's dynamics leaves rearrangement, and it is worth having
the boundary drawn by a theorem rather than by reading. -/

/-- How many primitive boxes a term contains. -/
def boxCount {C B : Type} {S : BSig C B} : {a b : BTy C B} → BMor S a b → Nat
  | _, _, .box _     => 1
  | _, _, .comp f g  => boxCount f + boxCount g
  | _, _, .tens f g  => boxCount f + boxCount g
  | _, _, .cmap f    => boxCount f
  | _, _, .cmapC _ f => boxCount f
  | _, _, _          => 0

/-- Renaming primitives does not change how many there are. -/
theorem boxCount_mapM {C B : Type} {S T : BSig C B} (h : BSigHom S T) :
    ∀ {a b : BTy C B} (f : BMor S a b), boxCount (mapM h f) = boxCount f := by
  intro a b f
  induction f with
  | comp f g ihf ihg => show boxCount (mapM h f) + boxCount (mapM h g) = _; rw [ihf, ihg]; rfl
  | tens f g ihf ihg => show boxCount (mapM h f) + boxCount (mapM h g) = _; rw [ihf, ihg]; rfl
  | cmap f ihf       => show boxCount (mapM h f) = _; rw [ihf]; rfl
  | cmapC k f ihf    => show boxCount (mapM h f) = _; rw [ihf]; rfl
  | _ => rfl

/-- Is this one of the two data families? -/
def LIdx.isData : LIdx → Bool
  | .data _ => true
  | _       => false

/-- **Seven of the nine families only rearrange.**  Redex and reactum
    contain the same number of boxes, so nothing is computed: whatever the
    parameter is, it comes out the other side intact. -/
theorem rules_conserve_boxes : ∀ (i : LIdx), i.isData = false →
    ∀ p : (lAllRules i).Par,
      boxCount ((lAllRules i).reactum p) = boxCount ((lAllRules i).redex p)
  | .data _, h, _ => by simp [LIdx.isData] at h
  | .etaMu _, _, _ => rfl
  | .cmapEtaMu _, _, _ => rfl
  | .cmapFuse _ _ _, _, _ => rfl
  | .retBind _ _, _, p => by show boxCount p = boxCount p + 0; omega
  | .cmapId _, _, _ => rfl
  | .idL _ _, _, p => by show boxCount p = 0 + boxCount p; omega
  | .idR _ _, _, p => by show boxCount p = boxCount p + 0; omega

/-- **And the two data families do not.**  δ and pairing both consume two
    boxes and produce one, and the one they produce holds a literal that no
    box of the redex held: `step` and `pair` are `DataSpec` functions, which
    is where the language's arithmetic actually lives. -/
theorem data_rules_compute : ∀ (j : DIdx String Unit ⊕ DIdx String Unit)
    (p : (lAllRules (.data j)).Par),
      boxCount ((lAllRules (.data j)).reactum p) + 1
        = boxCount ((lAllRules (.data j)).redex p) := by
  rintro (⟨d, a, b⟩ | ⟨d, a, b⟩) p <;> simp only [lAllRules, lPRules, PRule.map] <;>
    rw [boxCount_mapM, boxCount_mapM] <;> rfl

end L
end Locus
