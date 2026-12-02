/-
  locus — the one-step reducts, COMPUTED.

  `Reacts` says which reductions exist.  It does not say how to find them:
  it is an inductive family in `Prop`, and a derivation is something you
  supply, not something you search for.  Everything built on it so far has
  therefore been hand-supplied — including, until this file, the transition
  table the generated page walks.  Which meant the page could only ever
  replay reductions someone had already written down.  It was sound (each
  row carried its derivation) and it was silent about whether the rows were
  all of them.

  This file closes that.  `stepsAt` computes every one-step reduct of a term
  and the two theorems say it is exactly right:

      steps_sound      every term it returns really does reduce
      steps_complete   every term that reduces is one it returns

  Together: `steps m` IS the set of one-step reducts, not an approximation
  from either side.  A page built on it cannot offer a wrong step and cannot
  hide a real one.

  TWO THINGS HAVE TO BECOME COMPUTABLE for this to be stateable, and both
  were `Prop` before.

  THE RULES.  `RuleSet.Rule` is a relation.  A matcher `fire` presents one,
  and the theorems below take the two directions of agreement as hypotheses
  — `fire` finds only real redexes, and `fire` finds all of them.  For a
  rule set given BY a matcher (`Rules.rel`) both hypotheses are `id`, which
  is the honest reading: a rule set for a language people run is a matcher,
  and writing the relation first and the matcher second only creates
  something to keep in sync.

  ACTIVITY.  `act : C → Prop` likewise gets a Boolean `actB`, agreeing in
  the direction each theorem needs: soundness needs `actB k → act k` (do not
  descend into something that is not active), completeness needs
  `act k → actB k` (do not refuse to descend into something that is).

  THE PATH.  `stepsAt` also returns the controls it went through to reach
  each redex, outermost first, which is what lets a caller label a step
  "in the hall" and mark the right box.  `steps` is its second projection,
  so the path is carried alongside the certified data and never in place of
  it: NOTHING below proves the path is the one a given derivation used.  It
  is where the search found the redex, and it is a display aid.

  NOT HERE: multi-step reduction, normal forms, a termination argument, and
  therefore no decision procedure for "does this terminate".  `steps` is one
  step.  Iterating it is the caller's business and so is deciding when to
  stop.
-/
import Locus.Reaction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type} {S : BSig C B}

/-- A rule set presented COMPUTABLY: given a term, the terms it becomes by
    one application of a rule AT THE TOP. -/
structure Rules (S : BSig C B) where
  fire : {a b : BTy C B} → BMor S a b → List (BMor S a b)

/-- The relation a matcher presents.  Agreement in both directions is then
    `id`, because there is only one thing. -/
def Rules.rel (P : Rules S) : RuleSet S where
  Rule := fun {_ _} f g => g ∈ P.fire f

/-- **Every one-step reduct, with the controls it was found under.**

    Exhaustive over `BMor`, like the renderer: a new term former stops this
    file compiling until it is told whether reduction goes under it. -/
def stepsAt (fire : {x y : BTy C B} → BMor S x y → List (BMor S x y)) (actB : C → Bool) :
    {a b : BTy C B} → BMor S a b → List (List C × BMor S a b)
  | _, _, .comp f g =>
      (fire (.comp f g)).map (fun n => ([], n))
        ++ (stepsAt fire actB f).map (fun p => (p.1, BMor.comp p.2 g))
        ++ (stepsAt fire actB g).map (fun p => (p.1, BMor.comp f p.2))
  | _, _, .tens f g =>
      (fire (.tens f g)).map (fun n => ([], n))
        ++ (stepsAt fire actB f).map (fun p => (p.1, BMor.tens p.2 g))
        ++ (stepsAt fire actB g).map (fun p => (p.1, BMor.tens f p.2))
  | _, _, .cmap f =>
      (fire (.cmap f)).map (fun n => ([], n))
        ++ (stepsAt fire actB f).map (fun p => (p.1, BMor.cmap p.2))
  | _, _, .cmapC k f =>
      (fire (.cmapC k f)).map (fun n => ([], n))
        ++ (if actB k then
              (stepsAt fire actB f).map (fun p => (k :: p.1, BMor.cmapC k p.2))
            else [])
  | _, _, m => (fire m).map (fun n => ([], n))

/-- The reducts alone. -/
def steps (fire : {x y : BTy C B} → BMor S x y → List (BMor S x y)) (actB : C → Bool)
    {a b : BTy C B} (m : BMor S a b) : List (BMor S a b) :=
  (stepsAt fire actB m).map Prod.snd

section
variable {fire : {x y : BTy C B} → BMor S x y → List (BMor S x y)} {actB : C → Bool}
variable {R : RuleSet S} {act : C → Prop}

/-- A top-level match is always among the results. -/
theorem mem_stepsAt_fire {a b : BTy C B} (m : BMor S a b) {n : BMor S a b}
    (h : n ∈ fire m) : ([], n) ∈ stepsAt fire actB m := by
  have hm : ([], n) ∈ (fire m).map (fun n => (([] : List C), n)) :=
    List.mem_map.mpr ⟨n, h, rfl⟩
  cases m <;> simp only [stepsAt] <;>
    first
      | exact hm
      | exact List.mem_append_left _ (List.mem_append_left _ hm)
      | exact List.mem_append_left _ hm

/-- **Soundness.  Every reduct it finds really does reduce.** -/
theorem stepsAt_sound
    (hf : ∀ {x y : BTy C B} {m n : BMor S x y}, n ∈ fire m → R.Rule m n)
    (ha : ∀ k, actB k = true → act k) :
    ∀ {a b : BTy C B} (m : BMor S a b) (p : List C × BMor S a b),
      p ∈ stepsAt fire actB m → Reacts R act m p.2 := by
  intro a b m
  induction m
  case comp f g ihf ihg =>
      intro p hp
      simp only [stepsAt, List.mem_append, List.mem_map] at hp
      rcases hp with (⟨n, hn, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · exact .rule (hf hn)
      · exact .compL _ (ihf q hq)
      · exact .compR _ (ihg q hq)
  case tens f g ihf ihg =>
      intro p hp
      simp only [stepsAt, List.mem_append, List.mem_map] at hp
      rcases hp with (⟨n, hn, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · exact .rule (hf hn)
      · exact .tensL _ (ihf q hq)
      · exact .tensR _ (ihg q hq)
  case cmap f ihf =>
      intro p hp
      simp only [stepsAt, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨n, hn, rfl⟩ | ⟨q, hq, rfl⟩
      · exact .rule (hf hn)
      · exact .cmap (ihf q hq)
  case cmapC k _ _ f ihf =>
      intro p hp
      by_cases hk : actB k = true
      · simp only [stepsAt] at hp
        rw [if_pos hk] at hp
        simp only [List.mem_append, List.mem_map] at hp
        rcases hp with ⟨n, hn, rfl⟩ | ⟨q, hq, rfl⟩
        · exact .rule (hf hn)
        · exact .ctrl k (ha k hk) (ihf q hq)
      · simp only [stepsAt] at hp
        rw [if_neg hk, List.append_nil] at hp
        rcases List.mem_map.mp hp with ⟨n, hn, rfl⟩
        exact .rule (hf hn)
  all_goals
    intro p hp
    simp only [stepsAt, List.mem_map] at hp
    rcases hp with ⟨n, hn, rfl⟩
    exact .rule (hf hn)

/-- **Completeness.  Every reduction it could have missed, it did not.** -/
theorem stepsAt_complete
    (hf : ∀ {x y : BTy C B} {m n : BMor S x y}, R.Rule m n → n ∈ fire m)
    (ha : ∀ k, act k → actB k = true)
    {a b : BTy C B} {m n : BMor S a b} (h : Reacts R act m n) :
    ∃ p : List C, (p, n) ∈ stepsAt fire actB m := by
  induction h with
  | @rule _ _ f g hr => exact ⟨[], mem_stepsAt_fire f (hf hr)⟩
  | @compL _ _ _ f f' g _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p, ?_⟩
      simp only [stepsAt, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨(p, f'), hp, rfl⟩)
  | @compR _ _ _ f g g' _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p, ?_⟩
      simp only [stepsAt, List.mem_append, List.mem_map]
      exact Or.inr ⟨(p, g'), hp, rfl⟩
  | @tensL _ _ _ _ f f' g _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p, ?_⟩
      simp only [stepsAt, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨(p, f'), hp, rfl⟩)
  | @tensR _ _ _ _ f g g' _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p, ?_⟩
      simp only [stepsAt, List.mem_append, List.mem_map]
      exact Or.inr ⟨(p, g'), hp, rfl⟩
  | @cmap _ _ f f' _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p, ?_⟩
      simp only [stepsAt, List.mem_append, List.mem_map]
      exact Or.inr ⟨(p, f'), hp, rfl⟩
  | @ctrl k _ _ f f' hact _ ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨k :: p, ?_⟩
      simp only [stepsAt, ha k hact, if_true, List.mem_append, List.mem_map]
      exact Or.inr ⟨(p, f'), hp, rfl⟩

/-- **Soundness, for `steps`.** -/
theorem steps_sound
    (hf : ∀ {x y : BTy C B} {m n : BMor S x y}, n ∈ fire m → R.Rule m n)
    (ha : ∀ k, actB k = true → act k)
    {a b : BTy C B} {m n : BMor S a b} (h : n ∈ steps fire actB m) :
    Reacts R act m n := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact stepsAt_sound hf ha m p hp

/-- **Completeness, for `steps`.** -/
theorem steps_complete
    (hf : ∀ {x y : BTy C B} {m n : BMor S x y}, R.Rule m n → n ∈ fire m)
    (ha : ∀ k, act k → actB k = true)
    {a b : BTy C B} {m n : BMor S a b} (h : Reacts R act m n) :
    n ∈ steps fire actB m := by
  obtain ⟨p, hp⟩ := stepsAt_complete hf ha h
  exact List.mem_map.mpr ⟨(p, n), hp, rfl⟩

end

/-! ### The zero-friction instance

For a rule set GIVEN by its matcher, both agreement hypotheses are `id`. -/

section
variable {P : Rules S} {actB : C → Bool}

theorem rules_steps_sound {a b : BTy C B} {m n : BMor S a b}
    (h : n ∈ steps P.fire actB m) :
    Reacts P.rel (fun k => actB k = true) m n :=
  steps_sound (fun hn => hn) (fun _ hk => hk) h

theorem rules_steps_complete {a b : BTy C B} {m n : BMor S a b}
    (h : Reacts P.rel (fun k => actB k = true) m n) :
    n ∈ steps P.fire actB m :=
  steps_complete (fun hr => hr) (fun _ hk => hk) h

/-- **`steps` is exactly the one-step reduct set.** -/
theorem rules_steps_iff {a b : BTy C B} {m n : BMor S a b} :
    n ∈ steps P.fire actB m ↔ Reacts P.rel (fun k => actB k = true) m n :=
  ⟨rules_steps_sound, rules_steps_complete⟩

end

end Locus
