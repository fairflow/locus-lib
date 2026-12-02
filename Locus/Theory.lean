/-
  locus — GENERAL THEORY OF RULE SETS.

  THE POINT.  A rule set should present a set of
  LANGUAGE FEATURES, not a program, and the theory should be proved once
  for an arbitrary rule set and then applied.  Bigraphs are set up for
  exactly this: a BRS is a signature plus rules plus activity, and Milner's
  results are theorems about a BRS rather than about any particular one.

  WHERE THE DEVELOPMENT ACTUALLY STANDS, since the question was asked.
  There IS already a single rule set for the language:

      lRuleSet = data rules  ∪  monad rules  ∪  administrative rules

  and `Locus/Lang.lean`'s program and `Locus/L2.lean`'s both reduce by it.
  The other rule sets in the repository are not rival languages: `Draw.lean`
  has a toy for the L1 drawing, `Locus/Reaction.lean` has two rules that
  exist to witness nondeterminism, and `Locus/CCS.lean` and
  `Locus/Modal.lean` are studies of what the calculus can ENCODE.  So the
  "fresh rule set per program" worry is about the demos, not the language.

  WHAT WAS MISSING IS THE THEORY.  Nearly every theorem in the repository
  about reaction was already general — `reacts_iff_context`, `steps_sound`,
  `steps_complete`, `reacts_valid`, `reacts_iff_match`, `passive_blocks`
  are all stated for an arbitrary rule set.  What was NOT there is the
  theory of how rule sets COMBINE, which is what makes "a set of features"
  a usable idea rather than a way of speaking:

    reacts_union_iff     a step of a combined rule set is a step of one of
                         its parts.  So a step is always ATTRIBUTABLE: it
                         came from the data feature, or the modality, or
                         administration, and the proof says which.
    reacts_features_iff  the same for a list of features.
    features_valid       soundness is feature-wise: prove each feature
                         valid in a model, get the whole language.
    reacts_push          a feature's DYNAMICS survives a signature
                         extension — the counterpart of
                         `program_survives_extension`, which covered only
                         its meaning.
    reacts_mono_act      opening a control only ever adds steps.

  These are the composition laws.  With them a feature is a self-contained
  object — rules, validity, and the guarantee that adding it neither
  changes what the others do nor hides where a step came from — which is
  what a language built out of features needs.

  WHAT GENERAL THEORY BIGRAPHS OFFER AND THIS STILL LACKS.  Named plainly,
  because the gap is the point of the exercise:

    * RPOs and the derived LTS.  Milner's central result — if a BRS has
      enough relative pushouts, the labels of the derived transition system
      are minimal contexts and bisimilarity is a CONGRUENCE.  Proved once
      for any BRS, applied to each.  Absent here: `Locus/LTS.lean` labels
      transitions by arbitrary contexts, which gives the easy half and not
      the theorem.
    * Confluence.  No critical-pair analysis, no local confluence, no
      Newman.  `Draw.lean` has one closed diamond and says so.
    * Termination.  Nothing at all.
-/
import Locus.Sum
import Locus.Lang

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type}

/-! ## Monotonicity

Two directions in which reaction only ever grows. -/

/-- More rules, more reductions. -/
theorem reacts_mono_rules {S : BSig C B} {R R' : RuleSet S} {act : C → Prop}
    (h : ∀ {x y : BTy C B} {u v : BMor S x y}, R.Rule u v → R'.Rule u v) :
    ∀ {a b : BTy C B} {f g : BMor S a b}, Reacts R act f g → Reacts R' act f g := by
  intro a b f g hr
  induction hr with
  | rule hh        => exact .rule (h hh)
  | compL g _ ih   => exact .compL g ih
  | compR f _ ih   => exact .compR f ih
  | tensL g _ ih   => exact .tensL g ih
  | tensR f _ ih   => exact .tensR f ih
  | cmap _ ih      => exact .cmap ih
  | ctrl k hk _ ih => exact .ctrl k hk ih

/-- **Opening a control only adds steps.**  Activity is a gate, never a
    generator: nothing that reduced stops reducing when a region is made
    active. -/
theorem reacts_mono_act {S : BSig C B} {R : RuleSet S} {act act' : C → Prop}
    (h : ∀ k, act k → act' k) :
    ∀ {a b : BTy C B} {f g : BMor S a b}, Reacts R act f g → Reacts R act' f g := by
  intro a b f g hr
  induction hr with
  | rule hh        => exact .rule hh
  | compL g _ ih   => exact .compL g ih
  | compR f _ ih   => exact .compR f ih
  | tensL g _ ih   => exact .tensL g ih
  | tensR f _ ih   => exact .tensR f ih
  | cmap _ ih      => exact .cmap ih
  | ctrl k hk _ ih => exact .ctrl k (h k hk) ih

/-! ## A step belongs to exactly one part

`Locus/Sum.lean` proved the two inclusions.  The converse is the one that
makes a union of features usable: a single reaction applies a single rule,
so the derivation can always be attributed. -/

/-- **A step of a combined rule set is a step of one of its parts.**  The
    proof carries the disjunction up through every congruence case, which
    is the whole content: reaction is a closure, and a closure of a union
    is the union of the closures because one step uses one rule. -/
theorem reacts_union_iff {S : BSig C B} {R R' : RuleSet S} {act : C → Prop}
    {a b : BTy C B} {f g : BMor S a b} :
    Reacts (R.union R') act f g ↔ Reacts R act f g ∨ Reacts R' act f g := by
  constructor
  · intro h
    induction h with
    | rule hr        => exact hr.imp Reacts.rule Reacts.rule
    | compL g _ ih   => exact ih.imp (.compL g) (.compL g)
    | compR f _ ih   => exact ih.imp (.compR f) (.compR f)
    | tensL g _ ih   => exact ih.imp (.tensL g) (.tensL g)
    | tensR f _ ih   => exact ih.imp (.tensR f) (.tensR f)
    | cmap _ ih      => exact ih.imp .cmap .cmap
    | ctrl k hk _ ih => exact ih.imp (.ctrl k hk) (.ctrl k hk)
  · exact fun h => h.elim reacts_union_left reacts_union_right

/-! ## Features

A feature is a named rule set.  A language is a list of them. -/

structure Feature (S : BSig C B) where
  name  : String
  rules : RuleSet S

/-- The empty rule set, which reduces nothing. -/
def RuleSet.stuck (S : BSig C B) : RuleSet S := { Rule := fun {_ _} _ _ => False }

theorem reacts_stuck {S : BSig C B} {act : C → Prop} {a b : BTy C B} {f g : BMor S a b}
    (h : Reacts (RuleSet.stuck S) act f g) : False := by
  induction h with
  | rule hr      => exact hr
  | compL _ _ ih => exact ih
  | compR _ _ ih => exact ih
  | tensL _ _ ih => exact ih
  | tensR _ _ ih => exact ih
  | cmap _ ih    => exact ih
  | ctrl _ _ _ ih => exact ih

/-- The language a list of features presents. -/
def Feature.langOf {S : BSig C B} (fs : List (Feature S)) : RuleSet S :=
  fs.foldr (fun F R => F.rules.union R) (RuleSet.stuck S)

/-- **Every step is attributable.**  A reduction of the whole language is a
    reduction of one named feature, and the proof says which one. -/
theorem reacts_features_iff {S : BSig C B} {act : C → Prop}
    (fs : List (Feature S)) {a b : BTy C B} {f g : BMor S a b} :
    Reacts (Feature.langOf fs) act f g ↔ ∃ F ∈ fs, Reacts F.rules act f g := by
  induction fs with
  | nil => exact ⟨fun h => absurd h reacts_stuck, fun ⟨_, hF, _⟩ => absurd hF (by simp)⟩
  | cons F fs ih =>
      show Reacts (F.rules.union (Feature.langOf fs)) act f g ↔ _
      rw [reacts_union_iff, ih]
      constructor
      · rintro (h | ⟨G, hG, h⟩)
        · exact ⟨F, List.mem_cons_self .., h⟩
        · exact ⟨G, List.mem_cons_of_mem F hG, h⟩
      · rintro ⟨G, hG, h⟩
        rcases List.mem_cons.mp hG with rfl | hG'
        · exact Or.inl h
        · exact Or.inr ⟨G, hG', h⟩

/-- Validity of a feature in a model. -/
def Feature.Valid {S : BSig C B} {M : BFrame C B} (F : Feature S) (I : BInterp S M) : Prop :=
  ∀ {a b : BTy C B} {f g : BMor S a b}, F.rules.Rule f g → beval I f = beval I g

/-- **Soundness is feature-wise.**  Prove each feature valid in a model and
    the whole language is sound in it — so a feature may be checked once,
    in isolation, and reused. -/
theorem features_valid {S : BSig C B} {M : BFrame C B} (I : BInterp S M)
    (fs : List (Feature S)) (h : ∀ F ∈ fs, F.Valid I) :
    ∀ {a b : BTy C B} {f g : BMor S a b},
      (Feature.langOf fs).Rule f g → beval I f = beval I g := by
  intro a b f g hr
  induction fs with
  | nil => exact absurd hr (fun x => x)
  | cons F fs ih =>
      rcases (hr : F.rules.Rule f g ∨ (Feature.langOf fs).Rule f g) with h1 | h2
      · exact h F (List.mem_cons_self ..) h1
      · exact ih (fun G hG => h G (List.mem_cons_of_mem F hG)) h2

/-- And therefore every reaction of the language preserves meaning. -/
theorem features_preserve_meaning {S : BSig C B} {M : BFrame C B} (I : BInterp S M)
    (fs : List (Feature S)) (h : ∀ F ∈ fs, F.Valid I) (act : C → Prop)
    {a b : BTy C B} {f g : BMor S a b} (hr : Reacts (Feature.langOf fs) act f g) :
    beval I f = beval I g :=
  reacts_valid I (features_valid I fs h) hr

/-! ## A feature's dynamics survives extension

`program_survives_extension` says a program's MEANING is unchanged by
adding an operation.  This says its REDUCTIONS are too. -/

/-- The image of a rule set along a signature map. -/
def RuleSet.push {S T : BSig C B} (h : BSigHom S T) (R : RuleSet S) : RuleSet T where
  Rule := fun {x y} f g => ∃ u v : BMor S x y, R.Rule u v ∧ f = mapM h u ∧ g = mapM h v

/-- **Every reduction of a feature is still a reduction after the
    signature grows.**  `mapM` touches only `box`, so every congruence
    case transports unchanged. -/
theorem reacts_push {S T : BSig C B} (h : BSigHom S T) {R : RuleSet S} {act : C → Prop} :
    ∀ {a b : BTy C B} {f g : BMor S a b},
      Reacts R act f g → Reacts (R.push h) act (mapM h f) (mapM h g) := by
  intro a b f g hr
  induction hr with
  | rule hh        => exact .rule ⟨_, _, hh, rfl, rfl⟩
  | compL g _ ih   => exact .compL (mapM h g) ih
  | compR f _ ih   => exact .compR (mapM h f) ih
  | tensL g _ ih   => exact .tensL (mapM h g) ih
  | tensR f _ ih   => exact .tensR (mapM h f) ih
  | cmap _ ih      => exact .cmap ih
  | ctrl k hk _ ih => exact .ctrl k hk ih

/-! ## The language, as three features

The general theory, applied.  Nothing below is a new proof; it is the
statements above at `lSig`. -/

namespace L

def dataFeature  : Feature lSig := ⟨"data",           ruleSetOf lPRules⟩
def modalFeature : Feature lSig := ⟨"modality",       monadRules lSig⟩
def adminFeature : Feature lSig := ⟨"administration", adminRules lSig⟩

def features : List (Feature lSig) := [dataFeature, modalFeature, adminFeature]

/-- **Every step of the language is data, or the modality, or
    administration** — and the derivation says which.  `lRuleSet` is
    literally a union of the three, so this is `reacts_union_iff` twice. -/
theorem step_attribution {act : String → Prop}
    {a b : BTy String Unit} {f g : BMor lSig a b} :
    Reacts lRuleSet act f g ↔
      Reacts (ruleSetOf lPRules) act f g
        ∨ Reacts (monadRules lSig) act f g
        ∨ Reacts (adminRules lSig) act f g := by
  show Reacts ((ruleSetOf lPRules).union ((monadRules lSig).union (adminRules lSig))) act f g ↔ _
  rw [reacts_union_iff, reacts_union_iff]

/-- The feature list really does present the language: the same
    reactions, though `langOf` ends in an empty rule set and `lRuleSet`
    does not, so the two are not the same term. -/
theorem lang_is_features {act : String → Prop}
    {a b : BTy String Unit} {f g : BMor lSig a b} :
    Reacts lRuleSet act f g ↔ Reacts (Feature.langOf features) act f g := by
  rw [step_attribution, reacts_features_iff]
  constructor
  · rintro (h | h | h)
    · exact ⟨dataFeature, by simp [features], h⟩
    · exact ⟨modalFeature, by simp [features], h⟩
    · exact ⟨adminFeature, by simp [features], h⟩
  · rintro ⟨F, hF, h⟩
    simp only [features, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-! ### Soundness assembled from the parts

Each feature is checked in a model on its own, and the language's
soundness is `features_valid` applied to the three.  The modal and
administrative features need NO instance: they are valid in every
`LaxMonad`, so only the data feature has anything to discharge. -/

theorem dataFeature_valid (Mo : LaxMonad) (tk : Nat → Mo.T Nat) :
    dataFeature.Valid (lInterp Mo tk) := lDataValid Mo tk

theorem modalFeature_valid (Mo : LaxMonad) (tk : Nat → Mo.T Nat) :
    modalFeature.Valid (lInterp Mo tk) := monadValid (lInterp Mo tk)

theorem adminFeature_valid (Mo : LaxMonad) (tk : Nat → Mo.T Nat) :
    adminFeature.Valid (lInterp Mo tk) := adminValid (lInterp Mo tk)

theorem features_all_valid (Mo : LaxMonad) (tk : Nat → Mo.T Nat) :
    ∀ F ∈ features, F.Valid (lInterp Mo tk) := by
  intro F hF
  simp only [features, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact dataFeature_valid Mo tk
  · exact modalFeature_valid Mo tk
  · exact adminFeature_valid Mo tk

/-- **The language is sound because each feature is.**  Three checks, made
    separately, composed by a theorem that knew nothing about any of
    them. -/
theorem lang_sound_featurewise (Mo : LaxMonad) (tk : Nat → Mo.T Nat)
    (act : String → Prop) {a b : BTy String Unit} {f g : BMor lSig a b}
    (h : Reacts (Feature.langOf features) act f g) :
    beval (lInterp Mo tk) f = beval (lInterp Mo tk) g :=
  features_preserve_meaning (lInterp Mo tk) features (features_all_valid Mo tk) act h

/-- **Making a control active never removes a reduction.**  So `note`
    becoming `room` can only add steps — the `L2` contrast is one
    direction of a general fact. -/
theorem activity_monotone {a b : BTy String Unit} {f g : BMor lSig a b}
    (act act' : String → Prop) (h : ∀ k, act k → act' k) :
    Reacts lRuleSet act f g → Reacts lRuleSet act' f g :=
  reacts_mono_act h

end L

end Locus
