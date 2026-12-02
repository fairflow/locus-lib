/-
  locus — CONFLUENCE: the framework, and what a critical-pair analysis of
  the language found.

  THE GENERAL THEORY.  Reflexive-transitive closure, joinability, local
  confluence, confluence, and **Newman's lemma** — a terminating, locally
  confluent rule set is confluent.  All for an arbitrary rule set; nothing
  about locus enters.  With `Locus/Terminate.lean` the termination side is
  discharged for the language, so confluence reduces entirely to LOCAL
  confluence, which reduces to critical pairs.

  THE EASY HALF, PROVED.  Two reductions at INDEPENDENT positions always
  join, and join in one step each: `comp_indep`, `tens_indep`.  So the only
  possible source of divergence is two redexes that overlap — which is what
  makes a critical-pair analysis the whole of the question.

  WHAT THE ANALYSIS FOUND.  Enumerating the overlaps of the language's
  rule families: at the root, the only pair that overlaps at all is
  `idL`/`idR` on `id ; id`, and both give `id`.  Nested overlaps need a
  rule whose redex has a reducible subterm, and only the rules carrying a
  PARAMETER have one — `cmapFuse`, `retBind`, `idL`, `idR`.  Three of the
  four join on the spot.

  And one did NOT.  With `f := id`:

      ◯(id ; η) ; μ   --retBind-->        ◯(id)
                      --idL, then cmapEtaMu-->   id

  and `◯(id)` and `id` are DIFFERENT TERMS — `cmapId_distinct` below is
  that, kernel-checked.  So the language was terminating and not confluent,
  and the missing rule is one that was in `BMEq` all along and had never
  been oriented: `cmapId`, `◯(id) ⟶ id`.  It is valid in every `LaxMonad`
  (it is `map_id`), it contracts, and it introduces no new overlap, because
  no other rule is `◯`-rooted and `id` is a normal form.

  That is what a critical-pair analysis is FOR, and it is worth saying that
  the rule was found by doing the analysis rather than by thinking about
  the language.

  NO LONGER OPEN.  Local confluence is PROVED twice over: for the ◯-free
  fragment in `Locus/Fragment.lean`, and for the whole of `lRuleSet` in
  `Locus/LocalConfluence.lean`.  Neither subsumes the other — confluence
  of a superset does not give confluence of a subset — and the two were
  proved independently, which is why the earlier hand enumeration of
  critical pairs now carries two corrections rather than none.
-/
import Locus.Terminate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type}

/-! ## Many-step reduction -/

inductive RTC {S : BSig C B} (R : RuleSet S) (act : C → Prop) :
    {a b : BTy C B} → BMor S a b → BMor S a b → Prop where
  | refl {a b : BTy C B} (f : BMor S a b) : RTC R act f f
  | head {a b : BTy C B} {f g h : BMor S a b} :
      Reacts R act f g → RTC R act g h → RTC R act f h

theorem RTC.one {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    {a b : BTy C B} {f g : BMor S a b} (h : Reacts R act f g) : RTC R act f g :=
  .head h (.refl g)

theorem RTC.trans {S : BSig C B} {R : RuleSet S} {act : C → Prop} :
    ∀ {a b : BTy C B} {f g h : BMor S a b}, RTC R act f g → RTC R act g h → RTC R act f h := by
  intro a b f g h h1 h2
  induction h1 with
  | refl _ => exact h2
  | head s _ ih => exact .head s (ih h2)

/-! ## Confluence -/

def Joinable {S : BSig C B} (R : RuleSet S) (act : C → Prop)
    {a b : BTy C B} (f g : BMor S a b) : Prop :=
  ∃ h, RTC R act f h ∧ RTC R act g h

def LocallyConfluent {S : BSig C B} (R : RuleSet S) (act : C → Prop) : Prop :=
  ∀ {a b : BTy C B} {f g₁ g₂ : BMor S a b},
    Reacts R act f g₁ → Reacts R act f g₂ → Joinable R act g₁ g₂

def Confluent {S : BSig C B} (R : RuleSet S) (act : C → Prop) : Prop :=
  ∀ {a b : BTy C B} {f g₁ g₂ : BMor S a b},
    RTC R act f g₁ → RTC R act f g₂ → Joinable R act g₁ g₂

/-- **Newman's lemma.**  Terminating and locally confluent gives
    confluent.  The induction is on the well-founded reduction order, so
    this is where `Locus/Terminate.lean` is spent. -/
theorem newman {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    (hwf : ∀ a b : BTy C B, WellFounded (fun (g f : BMor S a b) => Reacts R act f g))
    (hlc : LocallyConfluent R act) : Confluent R act := by
  have key : ∀ (a b : BTy C B) (f : BMor S a b), ∀ g₁ g₂ : BMor S a b,
      RTC R act f g₁ → RTC R act f g₂ → Joinable R act g₁ g₂ := by
    intro a b f
    refine (hwf a b).induction (C := fun x => ∀ g₁ g₂ : BMor S a b,
      RTC R act x g₁ → RTC R act x g₂ → Joinable R act g₁ g₂) f ?_
    intro x ih g₁ g₂ h1 h2
    cases h1 with
    | refl _ => exact ⟨g₂, h2, .refl _⟩
    | head s1 t1 =>
        cases h2 with
        | refl _ => exact ⟨g₁, .refl _, .head s1 t1⟩
        | head s2 t2 =>
            obtain ⟨k, hk1, hk2⟩ := hlc s1 s2
            obtain ⟨m, hm1, hm2⟩ := ih _ s1 g₁ k t1 hk1
            obtain ⟨n, hn1, hn2⟩ := ih _ s2 m g₂ (hk2.trans hm2) t2
            exact ⟨n, hm1.trans hn1, hn2⟩
  exact fun {a b _ _ _} h1 h2 => key a b _ _ _ h1 h2

/-! ## The easy half: independent positions

Two reductions in different parts of a composite always join, and join in
one step each.  So overlap is the only possible source of divergence, and
a critical-pair analysis is the whole of the confluence question. -/

theorem comp_indep {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    {a b c : BTy C B} {f f' : BMor S a b} {g g' : BMor S b c}
    (hf : Reacts R act f f') (hg : Reacts R act g g') :
    Joinable R act (.comp f' g) (.comp f g') :=
  ⟨.comp f' g', .one (.compR f' hg), .one (.compL g' hf)⟩

theorem tens_indep {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    {a b c d : BTy C B} {f f' : BMor S a b} {g g' : BMor S c d}
    (hf : Reacts R act f f') (hg : Reacts R act g g') :
    Joinable R act (.tens f' g) (.tens f g') :=
  ⟨.tens f' g', .one (.tensR f' hg), .one (.tensL g' hf)⟩

/-! ## Joinability is symmetric, and reduction sequences are congruences

Bookkeeping the local-confluence proofs need and nothing more: the
reflexive-transitive closure inherits every congruence case of `Reacts`,
so a many-step reduction of a part is a many-step reduction of the whole. -/

theorem Joinable.symm {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    {a b : BTy C B} {f g : BMor S a b} (h : Joinable R act f g) : Joinable R act g f := by
  obtain ⟨k, h1, h2⟩ := h
  exact ⟨k, h2, h1⟩

section RTCCong
variable {S : BSig C B} {R : RuleSet S} {act : C → Prop}

theorem RTC.congL {a b c : BTy C B} {f f' : BMor S a b} (g : BMor S b c)
    (h : RTC R act f f') : RTC R act (.comp f g) (.comp f' g) := by
  induction h with
  | refl _ => exact .refl _
  | head s _ ih => exact .head (.compL g s) ih

theorem RTC.congR {a b c : BTy C B} (f : BMor S a b) {g g' : BMor S b c}
    (h : RTC R act g g') : RTC R act (.comp f g) (.comp f g') := by
  induction h with
  | refl _ => exact .refl _
  | head s _ ih => exact .head (.compR f s) ih

theorem RTC.congTL {a b c d : BTy C B} {f f' : BMor S a b} (g : BMor S c d)
    (h : RTC R act f f') : RTC R act (.tens f g) (.tens f' g) := by
  induction h with
  | refl _ => exact .refl _
  | head s _ ih => exact .head (.tensL g s) ih

theorem RTC.congTR {a b c d : BTy C B} (f : BMor S a b) {g g' : BMor S c d}
    (h : RTC R act g g') : RTC R act (.tens f g) (.tens f g') := by
  induction h with
  | refl _ => exact .refl _
  | head s _ ih => exact .head (.tensR f s) ih

theorem RTC.congCmap {a b : BTy C B} {f f' : BMor S a b}
    (h : RTC R act f f') : RTC R act (.cmap f) (.cmap f') := by
  induction h with
  | refl _ => exact .refl _
  | head s _ ih => exact .head (.cmap s) ih

theorem RTC.congCtrl (k : C) {a b : BTy C B} {f f' : BMor S a b}
    (hk : act k) (h : RTC R act f f') : RTC R act (.cmapC k f) (.cmapC k f') := by
  induction h with
  | refl _ => exact .refl _
  | head s _ ih => exact .head (.ctrl k hk s) ih

end RTCCong

section JoinCong
variable {S : BSig C B} {R : RuleSet S} {act : C → Prop}

theorem Joinable.congL {a b c : BTy C B} (g : BMor S b c) {f f' : BMor S a b}
    (h : Joinable R act f f') : Joinable R act (.comp f g) (.comp f' g) := by
  obtain ⟨m, h1, h2⟩ := h; exact ⟨.comp m g, RTC.congL g h1, RTC.congL g h2⟩

theorem Joinable.congR {a b c : BTy C B} (f : BMor S a b) {g g' : BMor S b c}
    (h : Joinable R act g g') : Joinable R act (.comp f g) (.comp f g') := by
  obtain ⟨m, h1, h2⟩ := h; exact ⟨.comp f m, RTC.congR f h1, RTC.congR f h2⟩

theorem Joinable.congTL {a b c d : BTy C B} (g : BMor S c d) {f f' : BMor S a b}
    (h : Joinable R act f f') : Joinable R act (.tens f g) (.tens f' g) := by
  obtain ⟨m, h1, h2⟩ := h; exact ⟨.tens m g, RTC.congTL g h1, RTC.congTL g h2⟩

theorem Joinable.congTR {a b c d : BTy C B} (f : BMor S a b) {g g' : BMor S c d}
    (h : Joinable R act g g') : Joinable R act (.tens f g) (.tens f g') := by
  obtain ⟨m, h1, h2⟩ := h; exact ⟨.tens f m, RTC.congTR f h1, RTC.congTR f h2⟩

theorem Joinable.congCmap {a b : BTy C B} {f f' : BMor S a b}
    (h : Joinable R act f f') : Joinable R act (.cmap f) (.cmap f') := by
  obtain ⟨m, h1, h2⟩ := h; exact ⟨.cmap m, RTC.congCmap h1, RTC.congCmap h2⟩

theorem Joinable.congCtrl (k : C) {a b : BTy C B} (hk : act k) {f f' : BMor S a b}
    (h : Joinable R act f f') : Joinable R act (.cmapC k f) (.cmapC k f') := by
  obtain ⟨m, h1, h2⟩ := h; exact ⟨.cmapC k m, RTC.congCtrl k hk h1, RTC.congCtrl k hk h2⟩

/-- Equal terms are joinable, with no steps at all.  The root critical
    pairs of locus are settled by this rather than by a diagram. -/
theorem Joinable.of_eq {a b : BTy C B} {f g : BMor S a b} (h : f = g) :
    Joinable R act f g := by subst h; exact ⟨f, .refl f, .refl f⟩

end JoinCong

/-! ## Local confluence has only one interesting case

Every local-confluence proof in this development has the same shape, and
only ONE case of it is about the rules: a rule at the ROOT against an
arbitrary reaction out of the same term.  All the others are the induction
hypothesis lifted through a congruence former, or two reactions at
independent positions — and neither of those knows what the rules are.

So the shape is a theorem, `locallyConfluent_of_rootJoins`, and what a
critical-pair analysis of a particular rule set has to discharge is exactly
`RootJoins`.  The language, its ◯-free fragment and the demo rule set of
`Draw.lean` each discharge it separately and then share this. -/

/-- **The critical-pair obligation.**  A root step and an arbitrary step
    out of the same term join.  Root against root is the root overlaps;
    root against a congruence step is the nested ones. -/
def RootJoins {S : BSig C B} (R : RuleSet S) (act : C → Prop) : Prop :=
  ∀ {a b : BTy C B} {f g₁ g₂ : BMor S a b},
    R.Rule f g₁ → Reacts R act f g₂ → Joinable R act g₁ g₂

/-- The induction, stated so the second derivation is introduced only
    after the first has been inducted on. -/
theorem lc_of_rootJoins_aux {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    (hr : RootJoins R act) :
    ∀ {a b : BTy C B} {f g₁ : BMor S a b}, Reacts R act f g₁ →
      ∀ {g₂ : BMor S a b}, Reacts R act f g₂ → Joinable R act g₁ g₂ := by
  intro a b f g₁ h1
  induction h1 with
  | rule h => intro g₂ h2; exact hr h h2
  | compL g₀ hf ih =>
      intro g₂ h2
      cases h2 with
      | rule hr2 => exact (hr hr2 (.compL g₀ hf)).symm
      | compL _ h2' => exact (ih h2').congL g₀
      | compR _ h2' => exact comp_indep hf h2'
  | compR f₀ hg ih =>
      intro g₂ h2
      cases h2 with
      | rule hr2 => exact (hr hr2 (.compR f₀ hg)).symm
      | compL _ h2' => exact (comp_indep h2' hg).symm
      | compR _ h2' => exact (ih h2').congR f₀
  | tensL g₀ hf ih =>
      intro g₂ h2
      cases h2 with
      | rule hr2 => exact (hr hr2 (.tensL g₀ hf)).symm
      | tensL _ h2' => exact (ih h2').congTL g₀
      | tensR _ h2' => exact tens_indep hf h2'
  | tensR f₀ hg ih =>
      intro g₂ h2
      cases h2 with
      | rule hr2 => exact (hr hr2 (.tensR f₀ hg)).symm
      | tensL _ h2' => exact (tens_indep h2' hg).symm
      | tensR _ h2' => exact (ih h2').congTR f₀
  | cmap hf ih =>
      intro g₂ h2
      cases h2 with
      | rule hr2 => exact (hr hr2 (.cmap hf)).symm
      | cmap h2' => exact (ih h2').congCmap
  | ctrl k hk hf ih =>
      intro g₂ h2
      cases h2 with
      | rule hr2 => exact (hr hr2 (.ctrl k hk hf)).symm
      | ctrl _ _ h2' => exact (ih h2').congCtrl k hk

/-- **Local confluence, given the critical pairs.**  True of ANY rule set
    over ANY signature that discharges `RootJoins`. -/
theorem locallyConfluent_of_rootJoins {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    (hr : RootJoins R act) : LocallyConfluent R act :=
  fun h1 h2 => lc_of_rootJoins_aux hr h1 h2

/-- **Confluence, given the critical pairs and a contracting measure.**
    Newman with both halves supplied: this is the whole route from a rule
    set to unique normal forms, and a rule set needs only to be contracting
    and to have its critical pairs joined to walk it. -/
theorem confluent_of_rootJoins {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    (hc : Contracting R) (hr : RootJoins R act) : Confluent R act :=
  newman (fun a b => reacts_wf hc a b) (locallyConfluent_of_rootJoins hr)

/-! ## Normal forms

A term is in normal form when nothing reduces it.  Confluence plus
termination is exactly the statement that each term has ONE of these, and
the uniqueness half is below; the existence half is `reacts_wf`. -/

/-- Nothing reduces `f`. -/
def NormalForm {S : BSig C B} (R : RuleSet S) (act : C → Prop)
    {a b : BTy C B} (f : BMor S a b) : Prop :=
  ∀ g : BMor S a b, ¬ Reacts R act f g

/-- A normal form reduces to itself and to nothing else. -/
theorem NormalForm.rtc_eq {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    {a b : BTy C B} {f g : BMor S a b} (hf : NormalForm R act f) (h : RTC R act f g) :
    f = g := by
  cases h with
  | refl _ => rfl
  | head s _ => exact absurd s (hf _)

/-- **Unique normal forms.**  Under a confluent rule set, two normal forms
    reachable from one term are the SAME term — so "the" normal form of a
    program is well defined, and a reduction strategy cannot change the
    answer, only how long it takes to get there. -/
theorem nf_unique {S : BSig C B} {R : RuleSet S} {act : C → Prop}
    (hc : Confluent R act) {a b : BTy C B} {f g₁ g₂ : BMor S a b}
    (h1 : RTC R act f g₁) (h2 : RTC R act f g₂)
    (n1 : NormalForm R act g₁) (n2 : NormalForm R act g₂) : g₁ = g₂ := by
  obtain ⟨k, hk1, hk2⟩ := hc h1 h2
  exact (n1.rtc_eq hk1).trans (n2.rtc_eq hk2).symm

/-! ## The critical pair that was not joinable

`◯(id)` and `id` are different terms.  Without a rule relating them, the
overlap of `retBind` with `idL` had two normal forms, and the language was
terminating and not confluent.  `MonadStep.cmapId` is the rule that closes
it; this records why it is there. -/

theorem cmapId_distinct {S : BSig C B} (a : BTy C B) :
    (BMor.cmap (BMor.id a) : BMor S (.circ a) (.circ a)) ≠ BMor.id (.circ a) := by
  intro h
  injection h

namespace L

/-- The term the analysis turned up: `◯(id ; η) ; μ`. -/
abbrev crit (b : BTy String Unit) : BMor lSig (.circ b) (.circ b) :=
  .comp (.cmap (.comp (.id b) (.eta b))) (.mu b)

/-- **It diverges**, and both steps are real reactions of the language:
    `retBind` at the root takes it to `◯(id)`, and `idL` inside the `◯`
    takes it to `◯η ; μ`. -/
theorem crit_diverges {act : String → Prop} (b : BTy String Unit) :
    Reacts lRuleSet act (crit b) (.cmap (.id b))
      ∧ Reacts lRuleSet act (crit b) (.comp (.cmap (.eta b)) (.mu b)) :=
  ⟨.rule (Or.inr (Or.inl (MonadStep.retBind (BMor.id b)))),
   .compL (BMor.mu b) (.cmap (.rule (Or.inr (Or.inr (AdminStep.idL (BMor.eta b))))))⟩

/-- **And the two reducts join** — but only because `cmapId` is a rule.
    `cmapId_distinct` says they are different terms, so without it these
    were two distinct normal forms of a terminating system. -/
theorem crit_joins {act : String → Prop} (b : BTy String Unit) :
    Joinable lRuleSet act
      (BMor.cmap (BMor.id b) : BMor lSig (.circ b) (.circ b))
      (.comp (.cmap (.eta b)) (.mu b)) :=
  ⟨BMor.id (.circ b),
   .one (.rule (Or.inr (Or.inl (MonadStep.cmapId b)))),
   .one (.rule (Or.inr (Or.inl (MonadStep.cmapEtaMu b))))⟩

/-- **So confluence of the language now rests on local confluence alone**,
    the termination half being `l_wf`.  Stated as the implication it is:
    the hypothesis is the remaining obligation, discharged case by case in
    `Locus/LocalConfluence.lean`. -/
theorem l_confluent_if_locally {act : String → Prop}
    (hlc : LocallyConfluent lRuleSet act) : Confluent lRuleSet act :=
  newman (fun a b => l_wf a b) hlc

end L

end Locus
