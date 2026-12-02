/-
  locus — L3: a CCS agent whose two futures do not meet.

  THE QUESTION.  CCS is not confluent, and the reason is a competition for
  a partner: an agent `a.B` can be consumed by one of several complements,
  and once it has fired it no longer affords `a`, so a sync that some other
  component was counting on is gone.  Two schedules, two different final
  states.  If the CCS encoding of `Locus/CCS.lean` is faithful and locus
  has unique normal forms, something has to give.

  WHAT GIVES, and it is not the theorem.  Three rule sets are involved and
  they are all different:

    lRuleSet       the language.  CONFLUENT — `l_confluent`.
    pureRules      its ◯-free fragment.  CONFLUENT — `pure_confluent`.
    ccsRules       the encoding of CCS communication.  CONFLUENT too, and
                   that is proved here — `ccs_confluent`.

  So the encoding does NOT exhibit CCS's non-confluence, and the reason is
  exact.  `Locus/CCS.lean` proves agreement with `RedRigid`, CCS reduction
  WITHOUT the structural rule, and rigid reduction has no critical pairs at
  all: `comm` needs two SIBLING prefixes, nothing reduces under a prefix
  (every prefix control is passive), so two redexes of a rigid term are
  always at disjoint positions and always commute.  The competition
  the two-futures agent turns on is created by `≡`, which re-associates and
  commutes `par` until a DIFFERENT pair are siblings.

  So: **the whole of CCS's non-confluence is the structural rule.**  That
  is a statement about CCS, and both halves of it are proved below —
  `ccs_not_confluent` for `Red`, `rigid_confluent` for `RedRigid`.  It also
  sharpens the finding already in `Locus/CCS.lean`: the encoding does not
  merely miss a step at `P0`, it misses the phenomenon.

  L3 IS THE AGENT, encoded.  It is a real locus program, 44 constructors,
  and it takes exactly one step and then stops.
-/
import Locus.CCS
import Locus.Confluence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
namespace CCS

/-! ## The agent

    D  =  ā.0  |  a.0  |  a.(b.0 | b̄.0)

  Three components and one resource.  `ā.0` is the resource: exactly one
  `a` can be consumed.  Two components want it, and they are not
  interchangeable — `a.0` throws it away, while `a.(b.0 | b̄.0)` spends it
  unlocking a further communication.  That inner communication is sealed
  until the prefix is consumed, which in the encoding is Milner's activity
  condition and not a side remark: `ccsAct` is `false` at every prefix
  control, so nothing at all reduces inside `a.(…)`.

  Association matters for the RIGID reduction and not for `Red`, so it is
  written the way `RedRigid` sees it: `ā.0` and `a.0` are siblings, and
  `a.(b.0 | b̄.0)` is the outsider. -/

def aS : Act := .snd 0
def aR : Act := .rcv 0
def bS : Act := .snd 1
def bR : Act := .rcv 1

/-- `b.0 | b̄.0` — the sealed communication. -/
def BB : Proc := .par (.pre bS .nil) (.pre bR .nil)

/-- **D**, the agent. -/
def D : Proc := .par (.par (.pre aR .nil) (.pre aS .nil)) (.pre aS BB)

/-- The greedy schedule: the resource goes to `a.0`, which discards it.
    `a.(b.0 | b̄.0)` is left with no partner and stays sealed for ever. -/
def D1 : Proc := .par (.par .nil .nil) (.pre aS BB)

/-- The other schedule, after one step: the resource went to
    `a.(b.0 | b̄.0)`, which has now opened. -/
def D2a : Proc := .par (.par .nil BB) (.pre aS .nil)

/-- and after the communication it unlocked. -/
def D2 : Proc := .par (.par .nil (.par .nil .nil)) (.pre aS .nil)

/-! ## Both schedules, as derivations -/

/-- The greedy one needs no structural congruence: the partners are
    already siblings. -/
theorem red_D_D1 : Red D D1 := .parL _ (.comm aR .nil .nil rfl)

/-- The other one does.  `≡` re-associates and commutes `par` until `ā.0`
    and `a.(b.0 | b̄.0)` are siblings — and THAT is the whole source of the
    competition. -/
theorem sc_D : SC D (.par (.par (.pre aR .nil) (.pre aS BB)) (.pre aS .nil)) :=
  .trans (.parAssoc _ _ _)
    (.trans (.parCong (.refl _) (.parComm _ _)) (.symm (.parAssoc _ _ _)))

theorem red_D_D2a : Red D D2a := .struct sc_D (.parL _ (.comm aR .nil BB rfl)) (.refl _)

/-- The communication the first schedule threw away. -/
theorem red_D2a_D2 : Red D2a D2 := .parL _ (.parR .nil (.comm bS .nil .nil rfl))

/-! ## Neither can go on, and they are different

  A reduction needs two complementary actions among the ones the agent
  OFFERS, and nothing under a prefix is offered.  `topActs` collects them;
  `≡` permutes the collection and cannot change it; so an agent offering no
  complementary pair is normal, whatever `≡` does to it.  `D1` and `D2`
  both offer `[a]` and nothing else. -/

/-- The actions offered at top level. -/
def topActs : Proc → List Act
  | .nil     => []
  | .pre α _ => [α]
  | .par p q => topActs p ++ topActs q

/-- **Structural congruence permutes what is offered.** -/
theorem sc_topActs {p q : Proc} (h : SC p q) : (topActs p).Perm (topActs q) := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ i1 i2 => exact i1.trans i2
  | parNil p => simp [topActs]
  | parComm p q => exact List.perm_append_comm
  | parAssoc p q r => simp [topActs, List.append_assoc]
  | parCong _ _ i1 i2 => exact i1.append i2

/-- **A reduction needs a complementary pair on offer.**  The `struct` case
    is where `sc_topActs` is spent: a rearrangement cannot conjure one. -/
theorem red_complement {p q : Proc} (h : Red p q) :
    ∃ α, α ∈ topActs p ∧ co α ∈ topActs p := by
  induction h with
  | comm α p q hβ => subst hβ; exact ⟨α, by simp [topActs], by simp [topActs]⟩
  | parL q _ ih =>
      obtain ⟨α, h1, h2⟩ := ih; exact ⟨α, by simp [topActs, h1], by simp [topActs, h2]⟩
  | parR p _ ih =>
      obtain ⟨α, h1, h2⟩ := ih; exact ⟨α, by simp [topActs, h1], by simp [topActs, h2]⟩
  | struct hs _ _ ih =>
      obtain ⟨α, h1, h2⟩ := ih
      exact ⟨α, (sc_topActs hs).mem_iff.mpr h1, (sc_topActs hs).mem_iff.mpr h2⟩

/-- **A normality test that is decidable.** -/
theorem red_normal {p : Proc} (hp : ∀ α ∈ topActs p, co α ∉ topActs p) (q : Proc) :
    ¬ Red p q := fun h => by
  obtain ⟨α, h1, h2⟩ := red_complement h; exact hp α h1 h2

theorem D1_normal (q : Proc) : ¬ Red D1 q := red_normal (by decide) q
theorem D2_normal (q : Proc) : ¬ Red D2 q := red_normal (by decide) q

theorem D1_ne_D2 : D1 ≠ D2 := by decide

/-! ## Many-step reduction, on both sides -/

inductive RedStar : Proc → Proc → Prop where
  | refl (p) : RedStar p p
  | head {p q r} : Red p q → RedStar q r → RedStar p r

inductive RedRigidStar : Proc → Proc → Prop where
  | refl (p) : RedRigidStar p p
  | head {p q r} : RedRigid p q → RedRigidStar q r → RedRigidStar p r

theorem redStar_D_D2 : RedStar D D2 := .head red_D_D2a (.head red_D2a_D2 (.refl _))

/-- **CCS IS NOT CONFLUENT**, and `D` is a witness: two reduction sequences
    out of one agent, ending at two DIFFERENT agents that neither can leave.
    Nothing here is up to `≡` — `D1` and `D2` are distinct terms and each is
    normal against every rearrangement, by `red_normal`. -/
theorem ccs_not_confluent :
    RedStar D D1 ∧ RedStar D D2 ∧ D1 ≠ D2
      ∧ (∀ q, ¬ Red D1 q) ∧ (∀ q, ¬ Red D2 q) :=
  ⟨.head red_D_D1 (.refl _), redStar_D_D2, D1_ne_D2, D1_normal, D2_normal⟩

end CCS

/-! ## L3, the locus program

  `enc D`.  Forty-four constructors.  Its
  behaviour in locus is settled by computation, and `steps` is complete for
  `ccsRules`, so "one step" means there is no other. -/

open CCS

abbrev ccsActP : Act → Prop := fun k => ccsAct k = true

/-- **L3.** -/
def L3 : PMor := enc CCS.D

/-- info: 44 -/
#guard_msgs in #eval size L3

/-- info: 1 -/
#guard_msgs in #eval (steps ccsFire ccsAct L3).length
/-- info: 0 -/
#guard_msgs in #eval (steps ccsFire ccsAct (enc CCS.D1)).length

/-- **L3 takes exactly one step**, the greedy one. -/
theorem l3_one_step : steps ccsFire ccsAct L3 = [enc CCS.D1] := rfl

/-- **and then stops.** -/
theorem l3_normal : steps ccsFire ccsAct (enc CCS.D1) = [] := rfl

/-- The step the encoding cannot take is not a step it cannot PERFORM: once
    `≡` has been applied by hand, the communication it unlocks is there. -/
theorem d2a_steps : steps ccsFire ccsAct (enc CCS.D2a) = [enc CCS.D2] := rfl

/-- **The divergence is not in the encoding at all.**  Every rigid
    reduction of `D` ends at `D1` — read off the computed step set through
    completeness of `steps` and injectivity of `enc`. -/
theorem rigid_D_unique (q : Proc) (h : RedRigid CCS.D q) : q = CCS.D1 := by
  have hm : enc q ∈ steps ccsFire ccsAct L3 :=
    rules_steps_complete (P := ccsRules) (actB := ccsAct) (enc_agrees.mp h)
  rw [l3_one_step] at hm
  exact enc_inj (List.mem_singleton.mp hm)

/-! ## Why: the encoding's rule set is confluent

  One rule, and its redex is a parallel of two prefixes.  Nothing reduces
  inside it — the two components are prefix nodes, and a prefix control is
  passive — so the rule has no nested overlap; and `ccsFire` returns at most
  one reduct, so it has no root overlap either.  That is `RootJoins` with
  nothing left over, and `Locus/Confluence.lean` does the rest. -/

/-- The rule contracts: `encPre` costs five constructors and the rule
    removes two of them. -/
theorem ccs_contracting : Contracting ccsRules.rel := by
  intro x y f g hr
  have h : RuleAt f g := ccsFire_sound hr
  unfold RuleAt at h
  split at h
  · obtain ⟨α, a, b, rfl, rfl⟩ := h; simp [encPar, encPre, size]; omega
  · exact h.elim

/-- **No critical pairs.**  A reaction out of a redex is the rule itself:
    `steps_encPar` enumerates the alternatives and `steps_encPre` empties
    both of them. -/
theorem ccs_rootJoins : RootJoins ccsRules.rel ccsActP := by
  intro x y f g₁ g₂ h1 h2
  have h : RuleAt f g₁ := ccsFire_sound h1
  unfold RuleAt at h
  split at h
  · obtain ⟨α, a, b, rfl, rfl⟩ := h
    have h2' : g₂ ∈ steps ccsFire ccsAct (encPar (encPre α a) (encPre (co α) b)) :=
      rules_steps_complete (P := ccsRules) (actB := ccsAct) h2
    rw [steps_encPar, steps_encPre, steps_encPre, ccsFire_comm] at h2'
    simp at h2'
    exact Joinable.of_eq h2'.symm
  · exact h.elim

/-- **THE ENCODING'S RULE SET IS CONFLUENT.** -/
theorem ccs_confluent : Confluent ccsRules.rel ccsActP :=
  confluent_of_rootJoins ccs_contracting ccs_rootJoins

/-- **AND ITS NORMAL FORMS ARE UNIQUE.**  An encoded agent that stops has
    stopped in one place, whatever order its communications were taken in —
    which is exactly the property CCS does NOT have. -/
theorem ccs_nf_unique {x y : BTy Act String} {f g₁ g₂ : BMor ccsSig x y}
    (h1 : RTC ccsRules.rel ccsActP f g₁) (h2 : RTC ccsRules.rel ccsActP f g₂)
    (n1 : NormalForm ccsRules.rel ccsActP g₁) (n2 : NormalForm ccsRules.rel ccsActP g₂) :
    g₁ = g₂ :=
  nf_unique ccs_confluent h1 h2 n1 n2

/-! ## and therefore so is rigid CCS

  Transported back along the agreement theorem.  The image of `enc` is
  closed under reaction — that is `enc_reflect` — so a locus joining of two
  encoded agents is an agent. -/

/-- A reduction sequence out of an encoded agent stays inside the image,
    and is an encoded rigid sequence. -/
theorem rtc_reflect : ∀ {f m : PMor}, RTC ccsRules.rel ccsActP f m →
    ∀ p : Proc, f = enc p → ∃ q, m = enc q ∧ RedRigidStar p q := by
  intro f m h
  induction h with
  | refl f => intro p hp; exact ⟨p, hp, .refl p⟩
  | head s _ ih =>
      intro p hp
      subst hp
      obtain ⟨q, hq, hred⟩ :=
        enc_reflect p (rules_steps_complete (P := ccsRules) (actB := ccsAct) s)
      obtain ⟨r, hr, hstar⟩ := ih q hq
      exact ⟨r, hr, .head hred hstar⟩

/-- **RIGID CCS REDUCTION IS CONFLUENT.**  A theorem about CCS, obtained
    from the bigraph encoding rather than proved on the syntax: locus joins
    the divergence, and `enc_reflect` carries the join back. -/
theorem rigid_confluent {p q₁ q₂ : Proc} (h1 : RedRigid p q₁) (h2 : RedRigid p q₂) :
    ∃ r, RedRigidStar q₁ r ∧ RedRigidStar q₂ r := by
  obtain ⟨m, hm1, hm2⟩ :=
    ccs_confluent (RTC.one (enc_agrees.mp h1)) (RTC.one (enc_agrees.mp h2))
  obtain ⟨r1, hr1, hs1⟩ := rtc_reflect hm1 q₁ rfl
  obtain ⟨r2, hr2, hs2⟩ := rtc_reflect hm2 q₂ rfl
  have he : r1 = r2 := enc_inj (hr1.symm.trans hr2)
  subst he
  exact ⟨r1, hs1, hs2⟩

/-- **The finding.**  CCS is not confluent; rigid CCS is; so the whole of
    the non-confluence is the structural rule — which is exactly the part
    `Locus/CCS.lean` proved the encoding does not have, and `BMEq` cannot
    state.  `D` is the agent that shows it: two futures under `≡`, one
    without it. -/
theorem nonconfluence_is_the_structural_rule :
    (RedStar CCS.D CCS.D1 ∧ RedStar CCS.D CCS.D2 ∧ CCS.D1 ≠ CCS.D2
      ∧ (∀ q, ¬ Red CCS.D1 q) ∧ (∀ q, ¬ Red CCS.D2 q))
    ∧ (∀ q, RedRigid CCS.D q → q = CCS.D1) :=
  ⟨ccs_not_confluent, rigid_D_unique⟩

end Locus
