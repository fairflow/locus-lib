/-
  locus — the hypergraph layer.

  WHAT THIS IS.  `Locus/Core.lean` gives every object a cocommutative
  comonoid — `copy` and `del` — and deliberately stops there.  This file
  adds the other half, `merge` and `create`, together with the Frobenius
  and special laws, making every object carry a SPECIAL COMMUTATIVE
  FROBENIUS ALGEBRA.  That is the definition of a hypergraph category
  (Fong and Spivak 2019, after Carboni and Walters).

  WHY IT IS A LAYER AND NOT AN EDIT TO `Mor`.  Because adding these
  generators to the core would destroy the writer model, and not by
  accident.  `frobenius_forces_subsingleton` below proves it: in ANY model
  whose morphisms are functions, the two Frobenius laws force

      x = merge (x, y) = y

  for all `x y`, so every denotation collapses to at most one element.
  That is the cartesian/hypergraph collapse, machine-checked — the same
  shape of result as "cartesian and compact closed forces triviality", and
  the reason `Locus/Model.lean` could not simply be extended.

  So the generators go into the SIGNATURE instead.  `hyperSig S` is `S`
  with `merge` and `create` adjoined as primitives, `Mor (hyperSig S)` is
  the ordinary morphism syntax over it, and `HMEq` is `MEq` plus the
  Frobenius axioms.  Nothing in `Core.lean`, `Model.lean`, `RelModel.lean`
  or their gates changes, and the locus core remains a copy-discard
  category with its constraint semantics intact.

  WHAT IS PROVED.  `soundRelH`: every one of `HMEq`'s twenty constructors
  holds in the relational model, with `merge` and `create` read as the
  CONVERSES of `copy` and `del`.  So the axioms are consistent, and
  relations with that structure are a hypergraph category.

  WHAT IS NOT PROVED.  That `HMEq` is COMPLETE for hypergraph categories,
  and the spider theorem — that every connected diagram with m legs in and
  n out equals one canonical morphism.  Those are the results that make the
  normal form a normal form, and neither is mechanised here.  What is here
  is the presentation and a model of it.
-/
import Locus.RelModel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {B : Type}

/-! ### The generators, adjoined to a signature

Keeping them in `Sig` rather than in `Mor` is what lets the core calculus
and this one share every definition, every model and every gate. -/

inductive FrobBox (S : Sig B) : Ty B → Ty B → Type where
  | merge  (a : Ty B) : FrobBox S (a ⊗ a) a
  | create (a : Ty B) : FrobBox S Ty.unit a
  | prim   {a b : Ty B} : S.Box a b → FrobBox S a b

def hyperSig (S : Sig B) : Sig B := { Box := FrobBox S }

variable {S : Sig B}
def mrg (a : Ty B) : Mor (hyperSig S) (a ⊗ a) a := Mor.box (FrobBox.merge a)
def crt (a : Ty B) : Mor (hyperSig S) Ty.unit a := Mor.box (FrobBox.create a)

def mrgCopy (a : Ty B) : Mor (hyperSig S) (a ⊗ a) (a ⊗ a) :=
  Mor.comp (mrg a) (Mor.copy a)
def frobL (a : Ty B) : Mor (hyperSig S) (a ⊗ a) (a ⊗ a) :=
  Mor.comp (Mor.tens (Mor.copy a) (Mor.id a))
    (Mor.comp (Mor.assoc a a a) (Mor.tens (Mor.id a) (mrg a)))
def frobR (a : Ty B) : Mor (hyperSig S) (a ⊗ a) (a ⊗ a) :=
  Mor.comp (Mor.tens (Mor.id a) (Mor.copy a))
    (Mor.comp (Mor.assoc' a a a) (Mor.tens (mrg a) (Mor.id a)))

inductive HMEq {S : Sig B} : {a b : Ty B} → Mor (hyperSig S) a b → Mor (hyperSig S) a b → Prop where
  | ofMEq {a b} {f g : Mor (hyperSig S) a b} : MEq f g → HMEq f g
  | mergeAssoc (a) :
      HMEq (Mor.comp (Mor.tens (mrg a) (Mor.id a)) (mrg a))
           (Mor.comp (Mor.assoc a a a) (Mor.comp (Mor.tens (Mor.id a) (mrg a)) (mrg a)))
  | mergeUnitL (a) :
      HMEq (Mor.comp (Mor.tens (crt a) (Mor.id a)) (mrg a)) (Mor.lunit a)
  | mergeUnitR (a) :
      HMEq (Mor.comp (Mor.tens (Mor.id a) (crt a)) (mrg a)) (Mor.runit a)
  | mergeComm (a) : HMEq (Mor.comp (Mor.swap a a) (mrg a)) (mrg a)
  | frobLaw  (a) : HMEq (frobL a) (mrgCopy a)
  | frobLaw' (a) : HMEq (frobR a) (mrgCopy a)
  | special  (a) : HMEq (Mor.comp (Mor.copy a) (mrg a)) (Mor.id a)
  | mergeTens (a b) :
      HMEq (mrg (a ⊗ b)) (Mor.comp (mix a b a b) (Mor.tens (mrg a) (mrg b)))
  | createTens (a b) :
      HMEq (crt (a ⊗ b)) (Mor.comp (Mor.lunit' Ty.unit) (Mor.tens (crt a) (crt b)))
  | mergeUnitTy  : HMEq (mrg (B := B) (S := S) Ty.unit) (Mor.lunit Ty.unit)
  | createUnitTy : HMEq (crt (B := B) (S := S) Ty.unit) (Mor.id Ty.unit)
  | refl {a b} (f : Mor (hyperSig S) a b) : HMEq f f
  | symm {a b} {f g : Mor (hyperSig S) a b} : HMEq f g → HMEq g f
  | trans {a b} {f g h : Mor (hyperSig S) a b} : HMEq f g → HMEq g h → HMEq f h
  | congComp {a b c} {f f' : Mor (hyperSig S) a b} {g g' : Mor (hyperSig S) b c} :
      HMEq f f' → HMEq g g' → HMEq (Mor.comp f g) (Mor.comp f' g')
  | congTens {a b c d} {f f' : Mor (hyperSig S) a b} {g g' : Mor (hyperSig S) c d} :
      HMEq f f' → HMEq g g' → HMEq (Mor.tens f g) (Mor.tens f' g')
  | congCmap {a b} {f f' : Mor (hyperSig S) a b} :
      HMEq f f' → HMEq (Mor.cmap f) (Mor.cmap f')

def rmerge {α : Type} : Rel (α × α) α := fun p y => p.1 = y ∧ p.2 = y
def rcreate {α : Type} : Rel PUnit α := fun _ _ => True

def hyperRInterp {M : Frame B} (I : RInterp S M) : RInterp (hyperSig S) M where
  box := fun {a b} f => match a, b, f with
    | _, _, .merge _  => rmerge
    | _, _, .create _ => rcreate
    | _, _, .prim p   => I.box p

theorem soundRelH {M : Frame B} (I : RInterp S M) {a b : Ty B}
    {f g : Mor (hyperSig S) a b} (h : HMEq f g) :
    evalRel (hyperRInterp I) f = evalRel (hyperRInterp I) g := by
  induction h with
  | ofMEq h'          => exact soundRel _ h'
  | mergeAssoc a      => funext p q; simp only [evalRel, den, hyperRInterp, mrg, rcomp, rtens, gr,
                           rid, rmerge, Prod.mk.injEq, Prod.exists]; apply propext
                         constructor <;> intro hh <;>
                           simp_all [and_assoc, exists_and_left] <;>
                           try rfl
  | mergeUnitL a      => funext p q; simp only [evalRel, den, hyperRInterp, mrg, crt, rcomp, rtens,
                           gr, rid, rmerge, rcreate, Prod.exists]; apply propext
                         constructor <;> intro hh <;>
                           simp_all <;>
                           try rfl
  | mergeUnitR a      => funext p q; simp only [evalRel, den, hyperRInterp, mrg, crt, rcomp, rtens,
                           gr, rid, rmerge, rcreate, Prod.exists]; apply propext
                         constructor <;> intro hh <;>
                           simp_all [exists_and_left] <;>
                           try rfl
  | mergeComm a       => funext p q; simp only [evalRel, den, hyperRInterp, mrg, rcomp, gr,
                           rmerge, Prod.mk.injEq, Prod.exists]; apply propext
                         constructor <;> intro hh <;>
                           simp_all [and_assoc, exists_and_left] <;>
                           try rfl
  | frobLaw a         => funext p q
                         obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
                         simp only [evalRel, den, hyperRInterp, mrg, mrgCopy, frobL,
                           rcomp, rtens, gr, rid, rmerge, Prod.mk.injEq, Prod.exists]
                         apply propext
                         constructor <;> intro hh <;>
                           simp_all [and_assoc, exists_and_left] <;>
                           try rfl
                         all_goals first
                           | exact ⟨hh.2.1.symm.trans hh.1, hh.1.symm.trans hh.2.1⟩
                           | exact hh.2.1.symm.trans hh.2.2
                           | exact hh.2.2.symm.trans hh.2.1
  | frobLaw' a        => funext p q
                         obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
                         simp only [evalRel, den, hyperRInterp, mrg, mrgCopy, frobR,
                           rcomp, rtens, gr, rid, rmerge, Prod.mk.injEq, Prod.exists]
                         apply propext
                         constructor <;> intro hh <;>
                           simp_all [and_assoc, exists_and_left] <;>
                           try rfl
                         all_goals first
                           | exact ⟨hh.2.1.symm.trans hh.1, hh.1.symm.trans hh.2.1⟩
                           | exact hh.2.1.symm.trans hh.2.2
                           | exact hh.2.2.symm.trans hh.2.1
  | special a         => funext p q; simp only [evalRel, den, hyperRInterp, mrg, rcomp, gr, rid,
                           rmerge, Prod.mk.injEq, Prod.exists]; apply propext
                         constructor <;> intro hh <;>
                           simp_all [and_assoc, exists_and_left] <;>
                           try rfl
  | mergeTens a b     => funext p q
                         obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ := p; obtain ⟨q1, q2⟩ := q
                         simp only [evalRel, den, hyperRInterp, mrg, evalRel_mix, rcomp_gr_l,
                           rtens, rmerge, Prod.mk.injEq]
                         apply propext
                         constructor <;> intro hh <;>
                           simp_all [and_assoc] <;>
                           try rfl
  | createTens a b    => funext p q
                         obtain ⟨q1, q2⟩ := q
                         simp only [evalRel, den, hyperRInterp, crt, rcomp, rtens, gr,
                           rcreate, Prod.exists]
                         apply propext
                         exact ⟨fun _ => ⟨PUnit.unit, PUnit.unit, rfl, trivial, trivial⟩,
                                fun _ => trivial⟩
  | mergeUnitTy       => funext p q
                         simp only [evalRel, den, hyperRInterp, mrg, gr, rmerge]
                         apply propext
                         constructor <;> intro hh <;>
                           simp_all <;>
                           try rfl
                         exact ⟨rfl, rfl⟩
  | createUnitTy      => funext p q
                         simp only [evalRel, den, hyperRInterp, crt, rid, rcreate]
                         exact propext ⟨fun _ => rfl, fun _ => trivial⟩
  | refl f            => rfl
  | symm _ ih         => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congComp _ _ ih1 ih2 => simp only [evalRel, ih1, ih2]
  | congTens _ _ ih1 ih2 => simp only [evalRel, den, ih1, ih2]
  | congCmap _ ih        => simp only [evalRel, den, ih]

/-! ### Why this is a layer: the cartesian/hypergraph collapse

The theorem below is the reason `merge` and `create` are adjoined to the
signature rather than added to `Mor`.  It says the Frobenius laws are
incompatible with ANY interpretation into functions, on any type with two
distinct elements — so extending `Locus/Model.lean` was never an option,
and the writer reading of `◯` survives precisely because this file does not
touch the core.

The argument is three lines and worth reading rather than citing.  The two
Frobenius laws say the same map `a ⊗ a ⟶ a ⊗ a` is computed two ways:

    (copy ⊗ id) ; assoc ; (id ⊗ merge)   sends (x, y) ↦ (x, merge (x, y))
    (id ⊗ copy) ; assoc' ; (merge ⊗ id)  sends (x, y) ↦ (merge (x, y), y)
    merge ; copy                         sends (x, y) ↦ (m, m), m = merge (x, y)

Take first components of the first pair and second components of the
second: `x = merge (x, y)` and `y = merge (x, y)`.  Hence `x = y`. -/

/-- **A function model of the Frobenius laws has subsingleton denotations.**
    Stated for an arbitrary interpretation into the writer model, so that it
    covers every `Frame` at once rather than a chosen one. -/
theorem frobenius_forces_subsingleton {M : Frame B} (J : Interp (hyperSig S) M) (a : Ty B)
    (hL : eval J (frobL a) = eval J (mrgCopy a))
    (hR : eval J (frobR a) = eval J (mrgCopy a)) :
    ∀ x y : den M a, x = y := by
  intro x y
  have h1 := congrFun hL (x, y)
  have h2 := congrFun hR (x, y)
  have e1 : x = J.box (FrobBox.merge a) (x, y) := congrArg Prod.fst h1
  have e2 : y = J.box (FrobBox.merge a) (x, y) := congrArg Prod.snd h2
  exact e1.trans e2.symm

/-! ### What `merge` does to a constraint

The hypergraph layer and the modality both offer a way to bring two things
together, and they are NOT the same operation.  This matters more than the
abstract nonsense, so both are stated.

`dstL` and `dstR` in `Locus/Core.lean` combine two constrained values by
MULTIPLYING the constraints in `W` — that is the Kock double strength, and
`dstL_accumulates` in `Locus/Model.lean` pins its shape.

`merge` does something else entirely: it demands the two constraints be
EQUAL.  Joining two wires is unification, not accumulation.  Two
sub-programs whose wires meet must have raised the same constraint, not
constraints that combine.

So adopting the hypergraph structure does not give a way to combine
constraints, and adopting the monad's does not give a way to join wires.
They answer different questions and neither subsumes the other. -/

/-- **`merge` at a modal type unifies the constraints.**  If two constrained
    wires merge, the constraints they carry were already equal — nothing is
    combined, and nothing is discharged. -/
theorem merge_on_circ_unifies {M : Frame B} (I : RInterp S M) (a : Ty B)
    (p : den M (◯a ⊗ ◯a)) (q : den M ◯a)
    (h : evalRel (hyperRInterp I) (mrg ◯a) p q) : p.1.1 = p.2.1 := by
  simp only [evalRel, hyperRInterp, mrg, rmerge] at h
  exact congrArg Prod.fst (h.1.trans h.2.symm)

end Locus
