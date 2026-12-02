/-
  locus — what the presentation does NOT decide.

  A presentation is only as informative as the things it leaves open, and
  the way to show something is open is to exhibit two models that disagree.
  This file does that for one equation, and it is the one that matters most
  for simultaneity.

  THE EQUATION.  `Locus/Core.lean` derives a left strength from the right
  one by conjugating with `swap`, and with both in hand there are two routes
  from `◯a ⊗ ◯b` to `◯(a ⊗ b)` — two sub-programs side by side, each
  carrying its own constraint, combined into one constraint on the pair.
  `dstL` absorbs the left factor's constraint first, `dstR` the right's.

  THE LITERATURE.  This is not new, and it should not be presented as if it
  were.  A monad for which the two routes agree is a COMMUTATIVE monad in
  the sense of Kock, *Strong functors and monoidal monads*, Archiv der
  Mathematik 23 (1972), 113–120, where the main theorem is that commutative
  monads on a symmetric monoidal (closed) category correspond exactly to
  symmetric monoidal monads.  What is ours is only which side locus lands
  on, and that is a design question, not a theorem.

  WHY IT IS NOT DECORATION.  Power and Robinson, *Premonoidal categories
  and notions of computation*, MSCS 7 (1997), 453–468: the Kleisli category
  of a strong monad is premonoidal, and is monoidal precisely when the monad
  is commutative.  In a premonoidal category `⊗` is not a bifunctor and
  INTERCHANGE FAILS.  Interchange is `MEq`'s first constructor and the law
  this project calls the law of simultaneity — but it is stated in the base
  category, where it costs nothing.  Two sub-programs that each raise a
  constraint do not compose in the base category; they compose in the
  Kleisli category.  So whether simultaneity survives contact with
  constraints is exactly the question this file leaves open.

  RESULT.  Both verdicts are kernel-checked:

  * REFUTED as a consequence of the present `MEq`.  A countermodel over the
    free monoid on `Bool` separates the two routes, so `MEq (dstL a b)
    (dstR a b)` is not derivable.  Adding it is a real extension, not a
    lemma waiting to be proved.
  * The gap is exactly commutativity of `W`.  In any frame whose `wmul`
    commutes the two routes agree, so the equation is independent rather
    than false — and adding it to `MEq` obliges `Frame` to carry a
    commutativity field.

  Whether independent effects commute (true concurrency) or are
  interleaved hangs on the choice.

  SECOND RESULT: naturality of `copy` and `del`.  `Locus/Core.lean` adds a
  comonoid on every object and deliberately does not make it natural, since
  by Fox's theorem that would force the category to be cartesian.  Both
  omissions are now REFUTED as consequences, in `Locus/RelModel.lean`'s
  relational model, by two different pathologies — see the foot of this
  file.
-/
import Locus.Model
import Locus.RelModel
import Locus.Hyper

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {B : Type}

/-! ### The countermodel

The free monoid on `Bool`: constraints are TRACES, and a trace records the
order in which things were demanded.  That is a perfectly reasonable reading
of a constraint — it is what a diagnostic wants — and it is not commutative. -/

/-- A signature with no primitives.  The separation below owes nothing to
    the boxes, which is the point: it is the structure that separates, not
    some pathological primitive. -/
def emptySig (B : Type) : Sig B := { Box := fun _ _ => Empty }

/-- Constraints as traces: the free monoid on `Bool` under concatenation. -/
def listFrame (B : Type) : Frame B where
  base := fun _ => PUnit
  W := List Bool
  wone := []
  wmul := (· ++ ·)
  wid_l := fun _ => List.nil_append _
  wid_r := fun _ => List.append_nil _
  wassoc := fun u v w => List.append_assoc u v w

def emptyInterp (B : Type) : Interp (emptySig B) (listFrame B) where
  box := fun e => e.elim

/-- The unit type of the empty signature, as an abbreviation. -/
abbrev U : Ty Unit := Ty.unit

/-- Two sub-programs side by side: the left one has demanded `true`, the
    right one `false`. -/
def pt : den (listFrame Unit) (◯U ⊗ ◯U) :=
  (([true], PUnit.unit), ([false], PUnit.unit))

/-- Absorbing the left constraint first records `true` before `false`. -/
theorem dstL_pt : (eval (emptyInterp Unit) (dstL U U) pt).1 = [true, false] := rfl

/-- Absorbing the right constraint first records them the other way round. -/
theorem dstR_pt : (eval (emptyInterp Unit) (dstR U U) pt).1 = [false, true] := rfl

/-- **The two routes are different maps.**  Kernel-checked: the witness is
    `pt`, and the two traces differ. -/
theorem dstL_ne_dstR :
    eval (emptyInterp Unit) (dstL U U) ≠ eval (emptyInterp Unit) (dstR U U) := by
  intro h
  have h2 : ([true, false] : List Bool) = [false, true] :=
    dstL_pt ▸ dstR_pt ▸ congrArg (fun f => (f pt).1) h
  exact absurd h2 (by decide)

/-- **Commutativity is not derivable.**  If `MEq` proved the two routes
    equal, soundness would make them equal in every model, and the
    countermodel says otherwise.

    This is the whole value of having proved soundness: a soundness theorem
    is a tool for showing things are NOT provable, and that is the use it is
    being put to here. -/
theorem comm_not_derivable :
    ¬ MEq (dstL (S := emptySig Unit) U U) (dstR (S := emptySig Unit) U U) := by
  intro h
  exact dstL_ne_dstR (sound (emptyInterp Unit) h)

/-! ### What the gap is, exactly -/

variable {S : Sig B} {M : Frame B} (I : Interp S M)

/-- **The two routes agree iff the constraints commute.**  One direction,
    the useful one: commutativity of `wmul` is enough.  So the equation is
    INDEPENDENT of the present `MEq`, not false — and the price of adding it
    is a commutativity field on `Frame`, which is a claim about what a
    constraint IS, not a technical convenience. -/
theorem dst_agree_of_comm (hcomm : ∀ u v : M.W, M.wmul u v = M.wmul v u)
    (a b : Ty B) : eval I (dstL a b) = eval I (dstR a b) := by
  funext x
  show (M.wmul x.1.1 x.2.1, (x.1.2, x.2.2))
     = (M.wmul x.2.1 x.1.1, (x.1.2, x.2.2))
  rw [hcomm]

/-- The converse direction, read off the same normal form: if the two
    routes agree at a frame, its constraints commute.  Stated for
    `Ty.unit`, where the values carry no information and only the
    constraints can differ. -/
theorem comm_of_dst_agree
    (h : eval I (dstL Ty.unit Ty.unit) = eval I (dstR Ty.unit Ty.unit))
    (u v : M.W) : M.wmul u v = M.wmul v u :=
  congrArg Prod.fst (congrFun h ((u, PUnit.unit), (v, PUnit.unit)))

/-! ### Naturality of copy and discard

`Locus/Model.lean` cannot settle these: its morphisms are functions, every
function commutes with the diagonal and with the map to a point, and so the
writer model validates both naturality laws regardless of what `MEq` says.
That is recorded there as `copyNat_holds_in_model` and
`delNat_holds_in_model`.

The relational model can.  What follows uses the same signature and frame
for both, and differs only in how `box` is read.  The two pathologies are
worth keeping apart, because they are the two halves of a familiar
distinction:

* `copy` is natural exactly for morphisms that are DETERMINISTIC.  A
  relation sending one input to two outputs breaks it — running the thing
  once and forking the answer is not running it twice.
* `del` is natural exactly for morphisms that are TOTAL.  A relation
  sending some input nowhere breaks it — discarding a computation that
  might not deliver is not the same as never running it.

For locus that is the whole reason the omission was made.  A locus is a
wire established once and pointed back at many times; `copy` on the wire is
free. `copy` on the COMPUTATION is not, and the distinction survives only
while naturality is absent. -/

/-- Base types denote `Bool`, so there are two values to be separated by.
    Constraints are trivial here: this has nothing to do with the
    modality. -/
def boolFrame : Frame Unit where
  base := fun _ => Bool
  W := PUnit
  wone := PUnit.unit
  wmul := fun _ _ => PUnit.unit
  wid_l := fun _ => rfl
  wid_r := fun _ => rfl
  wassoc := fun _ _ _ => rfl

/-- One primitive at every pair of types.  Its reading is what varies. -/
def oneSig : Sig Unit := { Box := fun _ _ => Unit }

abbrev A : Ty Unit := Ty.base ()

/-- The primitive, as a morphism. -/
def bx : Mor oneSig A A := Mor.box ()

/-- Read the primitive as the TOTAL relation: maximally non-deterministic,
    every input related to every output. -/
def topInterp : RInterp oneSig boolFrame := { box := fun _ => fun _ _ => True }

/-- Read the primitive as the EMPTY relation: maximally partial, no input
    related to anything. -/
def botInterp : RInterp oneSig boolFrame := { box := fun _ => fun _ _ => False }

/-- **Naturality of `copy` is not derivable.**  Under the total reading,
    running `bx` and forking the result can only produce a pair of EQUAL
    values, while forking first and running `bx` on each prong produces any
    pair at all.  The witness is `(true, false)`, which the right-hand side
    reaches and the left-hand side cannot.

    So copying a computation is not copying its result, and `MEq` does not
    claim otherwise. -/
theorem copyNat_not_derivable :
    ¬ MEq (Mor.comp bx (Mor.copy A)) (Mor.comp (Mor.copy A) (Mor.tens bx bx)) := by
  intro h
  have heq := soundRel topInterp h
  have hR : evalRel topInterp (Mor.comp (Mor.copy A) (Mor.tens bx bx)) true (true, false) :=
    ⟨(true, true), rfl, trivial, trivial⟩
  rw [← heq] at hR
  simp only [evalRel, rcomp, gr] at hR
  obtain ⟨y, _, hy⟩ := hR
  have h1 : y = true := congrArg Prod.fst hy
  have h2 : y = false := congrArg Prod.snd hy
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- **Naturality of `del` is not derivable.**  Under the empty reading,
    running `bx` and then discarding relates nothing to anything, while
    discarding directly relates everything to the point.

    So discarding a computation is not the same as never having run it, and
    `MEq` does not claim otherwise.  Note this needs the opposite pathology
    from the previous theorem: `copy` fails on too MANY outputs, `del` on
    too few. -/
theorem delNat_not_derivable :
    ¬ MEq (Mor.comp bx (Mor.del A)) (Mor.del A) := by
  intro h
  have heq := soundRel botInterp h
  have hR : evalRel botInterp (Mor.del A) true PUnit.unit := rfl
  rw [← heq] at hR
  simp only [evalRel, rcomp] at hR
  obtain ⟨_, hb, _⟩ := hR
  exact hb

/-- **The category is not cartesian.**  Fox's theorem makes a symmetric
    monoidal category with a uniform comonoid cartesian exactly when every
    morphism is a comonoid homomorphism.  The two theorems above say `MEq`
    does not prove that of `bx`, so the syntax is a copy-discard category
    and not a cartesian one — which is the position `Core.lean` takes and
    this is its certificate. -/
theorem not_cartesian :
    (¬ MEq (Mor.comp bx (Mor.copy A)) (Mor.comp (Mor.copy A) (Mor.tens bx bx)))
      ∧ (¬ MEq (Mor.comp bx (Mor.del A)) (Mor.del A)) :=
  ⟨copyNat_not_derivable, delNat_not_derivable⟩

/-! ### The hypergraph layer has no function model

`Locus/Hyper.lean` adjoins `merge` and `create` and states the Frobenius
axioms, and `soundRelH` shows relations satisfy all of them.  The writer
model does not, and `frobenius_forces_subsingleton` says why in general:
any interpretation into FUNCTIONS validating both Frobenius laws collapses
every denotation to at most one element.

Here that general fact is made concrete against a frame with a two-element
base type, which turns "the model would go trivial" into a flat
contradiction.  It is the reason the hypergraph structure is a layer over
the signature rather than an edit to `Mor`: putting it in the core would
have cost `Locus/Model.lean`, and with it the writer reading of `◯` that
carries the whole constraint semantics. -/

/-- **No sound interpretation of the hypergraph layer into functions**, once
    a base type has two elements.  `boolFrame`'s base type is `Bool`, so
    `true ≠ false` finishes it.

    Set is not a hypergraph category, and this is that fact in the form the
    development can use. -/
theorem no_sound_function_model
    (J : Interp (hyperSig oneSig) boolFrame)
    (hs : ∀ {x y : Ty Unit} {f g : Mor (hyperSig oneSig) x y},
            HMEq f g → eval J f = eval J g) :
    False :=
  Bool.noConfusion
    (frobenius_forces_subsingleton J A (hs (HMEq.frobLaw A)) (hs (HMEq.frobLaw' A)) true false)

/-! ### Lax scope is not general scope

General scope — the parentheses of a term representation — is already in
this calculus, and it is already handled.  It is the ASSOCIATOR, and Mac
Lane coherence (the pentagon and triangle, both stated in `MEq` and both
proved sound) says it is INVISIBLE: any two bracketings of the same tensor
agree, so `((e))` and `(e)` are the same morphism and nothing distinguishes
them.

`◯` is not like that.  It is a type former, so `◯a` and `a` are different
types to begin with, and the nesting does not collapse: `μ ; η` is not the
identity on `◯◯a`.  The two theorems below make that precise, and together
they say something sharper than either alone — **`◯` is general scope
exactly when it carries nothing.**

The distinction matters because a third thing is wanted and is not here
yet.  A discourse frame, or a locus in force over a region, should be
IDEMPOTENT — entering a frame twice is entering it once — while still
carrying content, namely which frame.  Neither row above does that:
bracketing is idempotent and empty, `◯` carries content and is not
idempotent. -/

/-- The two layers of a doubly-constrained value, in the trace frame. -/
def pt2 : den (listFrame Unit) ◯◯U := ([true], ([], PUnit.unit))

theorem etaMu_lhs : eval (emptyInterp Unit) (Mor.comp (Mor.mu U) (Mor.eta ◯U)) pt2
    = ([], ([true], PUnit.unit)) := rfl

theorem etaMu_rhs : eval (emptyInterp Unit) (Mor.id ◯◯U) pt2
    = ([true], ([], PUnit.unit)) := rfl

/-- **`◯` is not idempotent.**  Collapsing two layers and then re-wrapping
    moves the accumulated constraint from the outer layer to the inner one,
    which is visible as soon as the constraint is not trivial. -/
theorem circ_not_idempotent :
    eval (emptyInterp Unit) (Mor.comp (Mor.mu U) (Mor.eta ◯U))
      ≠ eval (emptyInterp Unit) (Mor.id ◯◯U) := by
  intro h
  have h2 : (([], ([true], PUnit.unit)) : List Bool × (List Bool × PUnit))
          = ([true], ([], PUnit.unit)) :=
    etaMu_lhs ▸ etaMu_rhs ▸ congrArg (fun f => f pt2) h
  exact absurd (congrArg Prod.fst h2) (by decide)

/-- **And `MEq` does not prove it idempotent.**  So the non-collapse is a
    property of the presentation, not an artefact of one model. -/
theorem etaMu_not_derivable :
    ¬ MEq (Mor.comp (Mor.mu (S := emptySig Unit) U) (Mor.eta ◯U)) (Mor.id ◯◯U) := by
  intro h
  exact circ_not_idempotent (sound (emptyInterp Unit) h)

/-- **Idempotence would force the constraints to be trivial.**  If `◯` were
    general scope — if wrapping twice were wrapping once — then every
    element of `W` would be the empty constraint, and the modality would be
    carrying nothing at all.

    This is the precise form of the observation that the lax modality has a
    scope but not the scope that brackets have.  Needs one inhabitant of the
    underlying type to witness with, which is what `x` supplies. -/
theorem trivial_of_circ_idempotent {B : Type} {S : Sig B} {M : Frame B}
    (I : Interp S M) (a : Ty B) (x : den M a)
    (h : eval I (Mor.comp (Mor.mu a) (Mor.eta ◯a)) = eval I (Mor.id ◯◯a)) :
    ∀ u : M.W, u = M.wone := fun u =>
  (congrArg Prod.fst (congrFun h (u, (M.wone, x)))).symm

/-! ### The skin is one-way, and that is forced

`str : a ⊗ ◯b ⟶ ◯(a ⊗ b)` is the calculus's picture of something outside a
scope reaching in: `a` sits beside a bubble containing `b`, and afterwards
there is one bubble containing both.  The bubble was there first; the wire
came to it.

The converse map, COSTRENGTH `◯(a ⊗ b) ⟶ a ⊗ ◯b`, would let `a` come back
out.  It is deliberately absent, and the reason is not taste: adjoining it
makes `◯a ⟶ a` definable, so the constraint evaporates and the modality
says nothing.

    ◯a --cmap runit'--> ◯(a ⊗ I) --costr--> a ⊗ ◯I --id ⊗ del--> a ⊗ I --runit--> a

No equations are needed.  Mere definability does it, which is why this is
shown as a term rather than proved as a theorem.

Note what the derivation consumes: `del`.  Before `copy` and `del` were
added, costrength alone gave only `◯a ⟶ a ⊗ ◯I`, which discharges nothing.
Adding discard RAISED the price of ever adding costrength, which is the kind
of interaction a feature list does not show. -/

/-- Costrength, adjoined to a signature so the consequence can be exhibited
    without disturbing the core. -/
inductive CostrBox (S : Sig B) : Ty B → Ty B → Type where
  | costr (a b : Ty B) : CostrBox S ◯(a ⊗ b) (a ⊗ ◯b)
  | prim  {a b : Ty B} : S.Box a b → CostrBox S a b

def costrSig (S : Sig B) : Sig B := { Box := CostrBox S }

/-- **With costrength, the modality can be discharged for free.**  A term,
    not a theorem: it typechecks, and that is the whole argument. -/
def discharge {S : Sig B} (a : Ty B) : Mor (costrSig S) ◯a a :=
  Mor.comp (Mor.cmap (Mor.runit' a))
    (Mor.comp (Mor.box (CostrBox.costr a Ty.unit))
      (Mor.comp (Mor.tens (Mor.id a) (Mor.del ◯Ty.unit)) (Mor.runit a)))

end Locus
