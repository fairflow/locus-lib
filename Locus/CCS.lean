/-
  locus — CCS, and an encoding of it.

  WHY.  Every rule set used here so far was invented for the demonstration,
  so there was nothing it could agree or disagree with.  Milner's own use of
  a bigraphical reactive system always has an external referent: the CCS and
  π chapters stipulate a rule set that ENCODES a calculus whose dynamics is
  defined independently, and the encoding is then held to account by an
  agreement theorem.  This file supplies the referent and attempts the
  agreement.

  THE FRAGMENT.  Finite CCS: nil, prefix, parallel.  No sum, no restriction,
  no relabelling, no recursion.  That is enough for the communication rule,
  which is the whole content of the encoding, and small enough that the
  agreement statement is checkable by eye.

  THE ENCODING, and why it is shaped this way.

  * A process is a POINT, `unit ⟶ P`, at a single process type.  The first
    attempt made parallel the tensor, so a process with n components had
    type `Pⁿ ⟶ Pⁿ`.  That cannot work: the communication rule takes two
    prefixed components to two unprefixed ones, which changes the type, and
    `RuleSet` requires redex and reactum AT THE SAME TYPE.  The type was
    recording the syntactic shape, and reduction changes the shape.
  * Parallel is therefore a BOX `par : P ⊗ P ⟶ P`, and a process type that
    reduction preserves.
  * A prefix must CONTAIN its continuation, because CCS does not reduce
    under a prefix and the only thing in this calculus that stops reduction
    is a passive control.  So `α.p` puts `p` inside `cmapC (K α)`, with
    `enter` to get in and `pre` to close the node.  `act` is FALSE at every
    prefix control, which is Milner's passivity doing exactly the work CCS
    needs.

  WHAT AGREES AND WHAT DOES NOT is at the bottom of the file, with a
  kernel-checked counterexample.  Read that before believing the encoding.
-/
import Locus.CCSRef
import Locus.Steps
import Locus.Match

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
/-! ## CCS, on its own terms

`Locus/CCSRef.lean`: `Act`, `co`, `Proc`, `SC`, `Red`, `RedRigid`.  It is
the referent, and nothing in it mentions `BMor`. -/


/-! ## The signature

The control type is `Act` itself, not a string tag.  That is not cosmetic:
with a tag computed by a function, matching a prefix node would need the
elaborator to invert that function, which it cannot do.  Taking the action
AS the control makes the node's type determine the action it carries. -/

open CCS

instance : ToString Act where
  toString
    | .snd n => "!" ++ toString n
    | .rcv n => "?" ++ toString n

abbrev PTy : BTy Act String := .base "P"

/-- The primitives.  `enter` and `close` are the two halves of a prefix
    node: one to get inside, one to shut it. -/
inductive CBox : BTy Act String → BTy Act String → Type where
  | nil   : CBox .unit PTy
  | par   : CBox (.tensor PTy PTy) PTy
  | enter : (α : Act) → CBox .unit (.ctrl α .unit)
  | close : (α : Act) → CBox (.ctrl α PTy) PTy

abbrev ccsSig : BSig Act String := { Box := CBox }

/-- A process is a point. -/
abbrev PMor := BMor ccsSig .unit PTy

def encPre (α : Act) (p : PMor) : PMor :=
  .comp (.box (.enter α)) (.comp (.cmapC α p) (.box (.close α)))

def encPar (p q : PMor) : PMor :=
  .comp (.lunit' .unit) (.comp (.tens p q) (.box .par))

def enc : Proc → PMor
  | .nil     => .box .nil
  | .pre α p => encPre α (enc p)
  | .par p q => encPar (enc p) (enc q)

/-- **Nothing runs under a prefix.**  Every control in the encoding is a
    prefix control and every one is passive, which is Milner's activity
    condition doing precisely the work CCS needs: `α.(p | q)` has no redex
    inside it until the prefix is consumed. -/
def ccsAct : Act → Bool := fun _ => false

/-! ## The rule, as a matcher

One rule.  The guard is the only content: two sibling prefix nodes whose
actions are complementary become their two continuations in parallel.
Everything else about where it may fire is `Reacts`. -/

/-! ## The same rule, stated instead of matched

`ccsFire` above is a matcher: it is how the rule is FOUND.  It is not a
good way to say what the rule IS — the shape is buried in a page-wide
pattern, and until now that pattern was the only statement of it.

`Locus/Match.lean` supplies the format jLibBig's match triple asks for, and
in it the communication rule is four lines.  The parameter is the action and
the two continuations, which is exactly Milner's parametric rule: redex and
reactum share an interface and differ in what they do with the parameter. -/

def commRule : PRule ccsSig where
  Par     := Act × PMor × PMor
  dom     := .unit
  cod     := PTy
  redex   := fun t => encPar (encPre t.1 t.2.1) (encPre (co t.1) t.2.2)
  reactum := fun t => encPar t.2.1 t.2.2

def ccsPRules : Unit → PRule ccsSig := fun _ => commRule

/-- What the rule says, spelled out as a decomposition rather than as a
    fact.  Carrying THIS out of the matcher is what makes the matcher
    invertible: soundness and reflection both read off it. -/
def CommAt (m g : PMor) : Prop :=
  ∃ (α : Act) (a b : PMor), m = encPar (encPre α a) (encPre (co α) b) ∧ g = encPar a b

/-- The same at an arbitrary interface, `False` where the rule cannot live.
    A match on the TYPES only, which the equation compiler handles. -/
def RuleAt : {x y : BTy Act String} → BMor ccsSig x y → BMor ccsSig x y → Prop
  | .unit, .base "P", m, g => CommAt m g
  | _, _, _, _ => False

/-- Is this an encoded prefix?  Recovers the action and the continuation
    **together with the proof that it does** — which is the point.  The
    matcher cannot be inverted after the fact: its pattern is dependent and
    overlapping, and Lean will not generate the split lemmas.  Carrying the
    equation out of the match instead costs one `rfl` and removes the need
    for inversion entirely. -/
def asPre (m : PMor) : Option { t : Act × PMor // m = encPre t.1 t.2 } :=
  match m with
  | .comp (.box (.enter α)) (.comp (.cmapC _ p) (.box (.close _))) => some ⟨(α, p), rfl⟩
  | _ => none

/-- Likewise for a parallel. -/
def asPar (m : PMor) : Option { t : PMor × PMor // m = encPar t.1 t.2 } :=
  match m with
  | .comp (.lunit' .unit) (.comp (.tens l r) (.box .par)) => some ⟨(l, r), rfl⟩
  | _ => none

/-- The matcher, proof-carrying.  Every reduct arrives with the
    decomposition that produced it. -/
def ccsFire' : {x y : BTy Act String} → (m : BMor ccsSig x y) →
    List { g : BMor ccsSig x y // RuleAt m g }
  | .unit, .base "P", m =>
      match asPar m with
      | some ⟨(l, r), hm⟩ =>
          match asPre l, asPre r with
          | some ⟨(α, a), hl⟩, some ⟨(β, b), hr⟩ =>
              if hc : β = co α then
                [⟨encPar a b, by
                    subst hm; subst hl; subst hr; subst hc
                    exact ⟨α, a, b, rfl, rfl⟩⟩]
              else []
          | _, _ => []
      | none => []
  | _, _, _ => []

def ccsFire {x y : BTy Act String} (m : BMor ccsSig x y) : List (BMor ccsSig x y) :=
  (ccsFire' m).map Subtype.val

/-- **The matcher is sound**: everything it offers is an instance of the
    rule, with its decomposition.  No inversion — the proofs came out with
    the data. -/
theorem ccsFire_sound {x y : BTy Act String} {m g : BMor ccsSig x y}
    (h : g ∈ ccsFire m) : RuleAt m g := by
  obtain ⟨⟨g', hg'⟩, _, rfl⟩ := List.mem_map.mp h
  exact hg'

def ccsRules : Rules ccsSig := ⟨ccsFire⟩

/-- **Complete**: every instance is found. -/
theorem ccsFire_comm (α : Act) (p q : PMor) :
    ccsFire (encPar (encPre α p) (encPre (co α) q)) = [encPar p q] := by
  show (ccsFire' (encPar (encPre α p) (encPre (co α) q))).map Subtype.val = _
  rw [show ccsFire' (encPar (encPre α p) (encPre (co α) q))
        = (if _hc : co α = co α then
             [(⟨encPar p q, ⟨α, p, q, rfl, rfl⟩⟩ :
                 { g : PMor // RuleAt (encPar (encPre α p) (encPre (co α) q)) g })]
           else []) from rfl, dif_pos rfl]
  rfl

/-- **The matcher implements exactly the parametric rule.** -/
theorem ccsFire_agrees {f g : PMor} :
    g ∈ ccsFire f ↔ (ruleSetOf ccsPRules).Rule f g := by
  constructor
  · intro h
    obtain ⟨α, a, b, rfl, rfl⟩ : CommAt f g := ccsFire_sound h
    exact ⟨(), @PFires.fire _ _ _ (ccsPRules ()) _ _ (α, a, b) rfl rfl⟩
  · rintro ⟨w, hf⟩
    cases w
    cases hf with
    | fire t hf hg =>
        subst hf; subst hg
        show encPar t.2.1 t.2.2 ∈ ccsFire (encPar (encPre t.1 t.2.1) (encPre (co t.1) t.2.2))
        rw [ccsFire_comm]
        exact List.Mem.head _

/-- So the two presentations of CCS communication relate the same pairs. -/
theorem ccsRules_eq_parametric {f g : PMor} :
    ccsRules.rel.Rule f g ↔ (ruleSetOf ccsPRules).Rule f g := ccsFire_agrees

abbrev ccsReacts (p q : PMor) : Prop :=
  Reacts ccsRules.rel (fun k => ccsAct k = true) p q

/-! ## Agreement, and where it stops -/

/-- **The encoding is sound for rigid reduction.**  Every CCS step that does
    not need structural congruence is a reaction on the encodings. -/
theorem enc_sound {p q : Proc} (h : RedRigid p q) : ccsReacts (enc p) (enc q) := by
  induction h with
  | comm α p q hβ =>
      subst hβ
      refine .rule ?_
      show enc (.par p q) ∈ ccsFire (enc (.par (.pre α p) (.pre (co α) q)))
      rw [show enc (.par (.pre α p) (.pre (co α) q))
            = encPar (encPre α (enc p)) (encPre (co α) (enc q)) from rfl, ccsFire_comm]
      exact List.Mem.head _
  | parL q _ ih => exact .compR _ (.compL _ (.tensL _ ih))
  | parR p _ ih => exact .compR _ (.compL _ (.tensR _ ih))

/-! ## Reflection: the encoding invents nothing

`enc_sound` says every rigid CCS step is a reaction.  The converse — that
every reaction on an encoded process IS an encoded rigid step — is what
says the encoding does not smuggle in behaviour of its own.  It was left
OPEN; this closes it.

The route is `steps`, not `Reacts`.  Inverting a `Reacts` derivation
through `enc` means a shape analysis at every congruence case; computing
`steps` on `enc p` by induction on `p` does the same work once, and
`steps_complete` carries the answer back. -/

/-- The two decompositions, as plain `Option`s, so that `congrArg` can
    separate the three shapes of an encoded process. -/
def parParts (m : PMor) : Option (PMor × PMor) := (asPar m).map Subtype.val
def preParts (m : PMor) : Option (Act × PMor) := (asPre m).map Subtype.val

theorem parParts_encPar (u v : PMor) : parParts (encPar u v) = some (u, v) := rfl
theorem parParts_encPre (α : Act) (a : PMor) : parParts (encPre α a) = none := rfl
theorem parParts_nil : parParts (.box .nil) = none := rfl
theorem preParts_encPre (α : Act) (a : PMor) : preParts (encPre α a) = some (α, a) := rfl
theorem preParts_encPar (u v : PMor) : preParts (encPar u v) = none := rfl
theorem preParts_nil : preParts (.box .nil) = none := rfl

theorem enc_par_inv : ∀ {p : Proc} {u v : PMor}, enc p = encPar u v →
    ∃ p₁ p₂, p = .par p₁ p₂ ∧ enc p₁ = u ∧ enc p₂ = v := by
  intro p u v h
  cases p with
  | nil =>
      have := congrArg parParts h
      rw [show enc Proc.nil = (.box .nil : PMor) from rfl, parParts_nil, parParts_encPar] at this
      exact absurd this (by simp)
  | pre α p' =>
      have := congrArg parParts h
      rw [show enc (.pre α p') = encPre α (enc p') from rfl,
          parParts_encPre, parParts_encPar] at this
      exact absurd this (by simp)
  | par p₁ p₂ =>
      have := congrArg parParts h
      rw [show enc (.par p₁ p₂) = encPar (enc p₁) (enc p₂) from rfl,
          parParts_encPar, parParts_encPar] at this
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact ⟨p₁, p₂, rfl, this.1, this.2⟩

theorem enc_pre_inv : ∀ {p : Proc} {α : Act} {u : PMor}, enc p = encPre α u →
    ∃ p', p = .pre α p' ∧ enc p' = u := by
  intro p α u h
  cases p with
  | nil =>
      have := congrArg preParts h
      rw [show enc Proc.nil = (.box .nil : PMor) from rfl, preParts_nil, preParts_encPre] at this
      exact absurd this (by simp)
  | pre β p' =>
      have := congrArg preParts h
      rw [show enc (.pre β p') = encPre β (enc p') from rfl,
          preParts_encPre, preParts_encPre] at this
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact ⟨p', by rw [this.1], this.2⟩
  | par p₁ p₂ =>
      have := congrArg preParts h
      rw [show enc (.par p₁ p₂) = encPar (enc p₁) (enc p₂) from rfl,
          preParts_encPar, preParts_encPre] at this
      exact absurd this (by simp)

/-! ### What `steps` computes on an encoding -/

theorem steps_enc_nil : steps ccsFire ccsAct (enc .nil) = [] := rfl

theorem steps_encPre (α : Act) (u : PMor) : steps ccsFire ccsAct (encPre α u) = [] := rfl

theorem ccsFire_lunit' :
    ccsFire (.lunit' .unit : BMor ccsSig .unit (.tensor .unit .unit)) = [] := rfl
theorem ccsFire_tens (u v : PMor) :
    ccsFire (.tens u v : BMor ccsSig (.tensor .unit .unit) (.tensor PTy PTy)) = [] := rfl
theorem ccsFire_tensPar (u v : PMor) :
    ccsFire (.comp (.tens u v) (.box .par) : BMor ccsSig (.tensor .unit .unit) PTy) = [] := rfl

theorem ccsFire_boxPar :
    ccsFire (.box .par : BMor ccsSig (.tensor PTy PTy) PTy) = [] := rfl

/-- What `steps` is on a parallel: the rule at the top, or a step in either
    component, and nothing else.  Everything not listed is a dead branch of
    the search — `lunit'`, the tensor, and the `par` box match no rule. -/
theorem steps_encPar (u v : PMor) :
    steps ccsFire ccsAct (encPar u v)
      = ccsFire (encPar u v)
        ++ ((steps ccsFire ccsAct u).map (fun u' => encPar u' v)
            ++ (steps ccsFire ccsAct v).map (fun v' => encPar u v')) := by
  simp [steps, stepsAt, encPar, ccsFire_lunit', ccsFire_tens, ccsFire_tensPar,
    ccsFire_boxPar, List.map_append, List.map_map, Function.comp_def]

theorem encPar_inj {u v u' v' : PMor} (h : encPar u v = encPar u' v') :
    u = u' ∧ v = v' := by
  have := congrArg parParts h
  rw [parParts_encPar, parParts_encPar] at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact this

theorem enc_inj : ∀ {p q : Proc}, enc p = enc q → p = q := by
  intro p
  induction p with
  | nil =>
      intro q h
      cases q with
      | nil => rfl
      | pre β q' =>
          have := congrArg preParts h
          rw [show enc Proc.nil = (.box .nil : PMor) from rfl, preParts_nil,
              show enc (.pre β q') = encPre β (enc q') from rfl, preParts_encPre] at this
          exact absurd this (by simp)
      | par q₁ q₂ =>
          have := congrArg parParts h
          rw [show enc Proc.nil = (.box .nil : PMor) from rfl, parParts_nil,
              show enc (.par q₁ q₂) = encPar (enc q₁) (enc q₂) from rfl, parParts_encPar] at this
          exact absurd this (by simp)
  | pre α p' ih =>
      intro q h
      obtain ⟨q', rfl, hq⟩ := enc_pre_inv h.symm
      rw [ih hq.symm]
  | par p₁ p₂ i1 i2 =>
      intro q h
      obtain ⟨q₁, q₂, rfl, e1, e2⟩ := enc_par_inv h.symm
      rw [i1 e1.symm, i2 e2.symm]

/-- **The encoding invents nothing.**  Every reaction on an encoded process
    is an encoded rigid reduction.  Induction on the PROCESS, with `steps`
    computing the search at each shape: `nil` and a prefix offer nothing,
    and a parallel offers the rule at the top or a step in one side. -/
theorem enc_reflect : ∀ (p : Proc) {m : PMor},
    m ∈ steps ccsFire ccsAct (enc p) → ∃ q, m = enc q ∧ RedRigid p q := by
  intro p
  induction p with
  | nil => intro m hm; rw [steps_enc_nil] at hm; exact absurd hm List.not_mem_nil
  | pre α p' _ =>
      intro m hm
      rw [show enc (.pre α p') = encPre α (enc p') from rfl, steps_encPre] at hm
      exact absurd hm List.not_mem_nil
  | par p₁ p₂ i1 i2 =>
      intro m hm
      rw [show enc (.par p₁ p₂) = encPar (enc p₁) (enc p₂) from rfl, steps_encPar] at hm
      rcases List.mem_append.mp hm with hf | hrest
      · obtain ⟨α, a, b, hdec, hm'⟩ : CommAt (encPar (enc p₁) (enc p₂)) m := ccsFire_sound hf
        obtain ⟨e1, e2⟩ := encPar_inj hdec
        obtain ⟨q₁, hq1, ha⟩ := enc_pre_inv e1
        obtain ⟨q₂, hq2, hb⟩ := enc_pre_inv e2
        refine ⟨.par q₁ q₂, ?_, ?_⟩
        · rw [hm', show enc (.par q₁ q₂) = encPar (enc q₁) (enc q₂) from rfl, ha, hb]
        · rw [hq1, hq2]; exact .comm α q₁ q₂ rfl
      · rcases List.mem_append.mp hrest with h1 | h2
        · obtain ⟨u', hu, rfl⟩ := List.mem_map.mp h1
          obtain ⟨r₁, hr1, hred⟩ := i1 hu
          refine ⟨.par r₁ p₂, ?_, .parL _ hred⟩
          rw [show enc (.par r₁ p₂) = encPar (enc r₁) (enc p₂) from rfl, ← hr1]
        · obtain ⟨v', hv, rfl⟩ := List.mem_map.mp h2
          obtain ⟨r₂, hr2, hred⟩ := i2 hv
          refine ⟨.par p₁ r₂, ?_, .parR _ hred⟩
          rw [show enc (.par p₁ r₂) = encPar (enc p₁) (enc r₂) from rfl, ← hr2]

/-- **AGREEMENT.**  Rigid CCS reduction and reaction on the encodings are
    the same relation.  Left to right is `enc_sound`; right to left is
    `enc_reflect` plus injectivity of the encoding. -/
theorem enc_agrees {p q : Proc} : RedRigid p q ↔ ccsReacts (enc p) (enc q) := by
  constructor
  · exact enc_sound
  · intro h
    obtain ⟨q', hq', hred⟩ :=
      enc_reflect p (rules_steps_complete (P := ccsRules) (actB := ccsAct) h)
    rw [← enc_inj hq'] at hred
    exact hred

/-! ### The counterexample

CCS reduction is defined UP TO structural congruence, and that is not
bookkeeping: `(a.0 | 0) | ā.0` has a redex only after associativity and
commutativity bring the two partners together.  `Reacts` runs on raw terms
and has no such closure, so the encoding of that process has no reaction at
all — and by `steps_complete` that is not a failure to find one.

This is the price of a FREE term syntax.  Milner does not pay it: a bigraph
is a concrete graph taken up to iso, so structural congruence is built into
the objects rather than imposed on them.  Here `BMEq` is a separate
equational theory that `Reacts` does not consult, and — the sharper half —
`BMEq` could not state the equations needed anyway, because it has no way to
impose laws on a signature's PRIMITIVES, and `par` needs to be a commutative
monoid. -/

def aN : Act := .snd 0

/-- `(a.0 | 0) | ā.0` — partners present, but not siblings. -/
def P0 : Proc := .par (.par (.pre aN .nil) .nil) (.pre (co aN) .nil)
/-- `a.0 | ā.0` — the same process up to `≡`, partners adjacent. -/
def P1 : Proc := .par (.pre aN .nil) (.pre (co aN) .nil)

theorem sc_P0 : SC P0 P1 :=
  .trans (.parAssoc _ _ _) (.parCong (.refl _) (.trans (.parComm _ _) (.parNil _)))

/-- **CCS reduces it.** -/
theorem red_P0 : Red P0 (.par .nil .nil) :=
  .struct sc_P0 (.comm aN .nil .nil rfl) (.refl _)

/-- info: 1 -/
#guard_msgs in #eval (steps ccsFire ccsAct (enc P1)).length
/-- info: 0 -/
#guard_msgs in #eval (steps ccsFire ccsAct (enc P0)).length

theorem steps_P0 : steps ccsFire ccsAct (enc P0) = [] := rfl

/-- **The encoding does not.**  Not "we could not find a step": there is
    none, by completeness of `steps`. -/
theorem no_reaction_at_P0 (m : PMor) : ¬ ccsReacts (enc P0) m := by
  intro h
  have hm : m ∈ steps ccsFire ccsAct (enc P0) :=
    rules_steps_complete (P := ccsRules) (actB := ccsAct) h
  rw [steps_P0] at hm
  exact absurd hm List.not_mem_nil

/-- The gap, stated: `Red` reduces `P0` and the encoding has no reaction. -/
theorem encoding_incomplete_for_Red :
    Red P0 (.par .nil .nil) ∧ (∀ m : PMor, ¬ ccsReacts (enc P0) m) :=
  ⟨red_P0, no_reaction_at_P0⟩

/-- **The gap is located, not merely observed.**  `P0` has no RIGID
    reduction at all — read off the missing reaction through `enc_agrees`.
    So the encoding is not dropping a step that `RedRigid` has; the entire
    distance between `Red` and the encoding is the structural rule. -/
theorem no_rigid_at_P0 (q : Proc) : ¬ RedRigid P0 q := fun h =>
  no_reaction_at_P0 (enc q) (enc_agrees.mp h)

/-- The finding in its final form: `Red` steps where `RedRigid` — and hence,
    by agreement, the encoding — cannot. -/
theorem gap_is_the_structural_rule :
    Red P0 (.par .nil .nil) ∧ (∀ q : Proc, ¬ RedRigid P0 q) :=
  ⟨red_P0, no_rigid_at_P0⟩

/-! ### Status

PROVED: `enc_agrees` — rigid CCS reduction and reaction on the encodings are
the SAME relation, in both directions, with no side conditions.  Soundness
is `enc_sound`; reflection is `enc_reflect`, which inverts `Reacts` by
routing it through `steps` (complete by `rules_steps_complete`) and then
reading the shape off the encoding with `enc_par_inv` / `enc_pre_inv`.  The
matcher needed no inversion lemma of its own: `ccsFire'` carries its
decomposition as a subtype, so `ccsFire_sound` is `List.mem_map`.

REFUTED: the encoding is NOT adequate for `Red`, by
`gap_is_the_structural_rule` — a kernel-checked countermodel, not a failed
search.

OPEN: adequacy for full `Red`.  It needs structural congruence on the
bigraph side, which `BMEq` cannot state, because it has no way to impose
laws on a signature's primitives.  That is one equational-theory feature
away, and it is the same feature a definitional `◯ := W ⊗ -` would need. -/

end Locus
