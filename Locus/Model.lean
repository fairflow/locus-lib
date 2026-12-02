/-
  locus — a model for the core syntax, and soundness of the two equations.

  WHY.  `Core.lean`'s `MEq` ASSERTS interchange and the swap involution as
  constructors.  Nothing there says they are true of anything; a relation
  can be posited and be nonsense.  This file builds a concrete model,
  interprets the syntax into it, and proves that both equations hold there.

  THE MODEL.  Types become Lean types, `⊗` becomes the product, `I` becomes
  `PUnit`, and `◯` becomes the WRITER monad over a monoid of constraints —
  `◯A = W × A`.  That is not an arbitrary choice: it is the construction the
  CLP development already uses to extract a constraint from an abstract
  proof, so the modality is being read here exactly as it is read there.

  WHAT THIS DOES AND DOES NOT ESTABLISH.  It shows the two stated equations
  are SOUND: they cannot be inconsistent, because a structure satisfying
  them exists.  It does NOT show they are complete, and it does NOT prove
  the monad laws, the coherence conditions, or the rest of the symmetric
  monoidal axioms — those are not stated in `MEq` yet.  A model validating
  two equations is a floor, not a certificate.

  RESULT, 2026-09-19, Lean 4.33.0: `MEq` now carries **twenty** equations
  plus **six structural rules** — reflexivity, symmetry, transitivity, and
  congruence for `∘`, `⊗` and `◯` — and all twenty-six are proved sound.

  The structural rules were missing, and their absence was a real defect:
  `MEq f f` was NOT derivable (`exact?` found nothing), `MEq f g` did not
  give `MEq g f`, and nothing could be rewritten inside a composition.  A
  presentation without them is a flat list of axiom instances, not the
  equality of a category.  With them, derivations chain: `idr` then
  `swapswap` now composes through `trans` to a fact neither states.

  Soundness accordingly became an *induction* rather than a case analysis,
  since `symm`, `trans` and the three congruences carry `MEq` premises and
  need their induction hypotheses.  Seventeen hold by `rfl`; the three
  monad laws need `funext` and the monoid laws.

  The relationship to the earlier Python prototype has reversed.  That prototype
  tests eight equational cells extensionally; all eight now have `MEq`
  counterparts, and twelve further equations besides — the associator and
  unitor isomorphisms, Mac Lane's pentagon and triangle, and the monad
  laws.  The Lean now exceeds the Python on the equational side, and the
  prototype's remaining value is its four *completeness* cells, which are
  non-equations and cannot be stated as `MEq` constructors at all.

  AXIOM PIN: `propext`, `Quot.sound`.  Both standard; `funext` and `simp`
  bring them in.  Recorded, not remarked on.

  The model discriminates, which is what makes those `rfl`s worth having: a
  well-typed falsehood, `eval I (Mor.swap a a) = eval I (Mor.id (a ⊗ a))`,
  is rejected as not definitionally equal.  Were the interpretation
  degenerate, every equation would go through and none would mean anything.

  And the monoid laws are load-bearing, not decoration: replacing
  `rw [M.wassoc]` with `rfl` in `sound_muAssoc` fails, so `◯` is a monad
  here *because* `W` is a monoid, and would stop being one if it were not.

  BUILD:  `lake build`  from the repo root.  The two-step `LEAN_PATH`
  invocation this file used to carry is gone; the layout is a package now.
-/
import Locus.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {B : Type}

/-- A frame: what the base types denote, and the monoid of constraints the
    modality accumulates.  The monoid laws are carried because a genuine
    writer monad needs them — though, as noted below, neither of the two
    theorems here uses them. -/
structure Frame (B : Type) where
  base : B → Type
  W    : Type
  wone : W
  wmul : W → W → W
  wid_l : ∀ w, wmul wone w = w
  wid_r : ∀ w, wmul w wone = w
  wassoc : ∀ u v w, wmul (wmul u v) w = wmul u (wmul v w)

/-- Denotation of types.  `⊗` is the product, `I` is `PUnit`, and `◯A` is
    `W × A` — a value paired with the constraint it was obtained under. -/
def den (M : Frame B) : Ty B → Type
  | .base b     => M.base b
  | .unit       => PUnit
  | .tensor a b => den M a × den M b
  | .circ a     => M.W × den M a

/-- An interpretation of the primitive boxes. -/
structure Interp (S : Sig B) (M : Frame B) where
  box : {a b : Ty B} → S.Box a b → (den M a → den M b)

/-- Denotation of morphisms.  `∘` is composition, `⊗` is the pairwise map,
    `swap` is the twist, and the modality's operations are the writer
    monad's: `eta` attaches the empty constraint, `mu` multiplies two
    accumulated constraints, `str` carries a value past the boundary. -/
def eval {S : Sig B} {M : Frame B} (I : Interp S M) :
    {a b : Ty B} → Mor S a b → (den M a → den M b)
  | _, _, .box f      => I.box f
  | _, _, .id _       => fun x => x
  | _, _, .comp f g   => fun x => eval I g (eval I f x)
  | _, _, .tens f g   => fun p => (eval I f p.1, eval I g p.2)
  | _, _, .swap _ _   => fun p => (p.2, p.1)
  | _, _, .assoc _ _ _  => fun p => (p.1.1, (p.1.2, p.2))
  | _, _, .assoc' _ _ _ => fun p => ((p.1, p.2.1), p.2.2)
  | _, _, .lunit _    => fun p => p.2
  | _, _, .lunit' _   => fun x => (PUnit.unit, x)
  | _, _, .runit _    => fun p => p.1
  | _, _, .runit' _   => fun x => (x, PUnit.unit)
  | _, _, .eta _      => fun x => (M.wone, x)
  | _, _, .mu _       => fun p => (M.wmul p.1 p.2.1, p.2.2)
  | _, _, .cmap f     => fun p => (p.1, eval I f p.2)
  | _, _, .str _ _    => fun p => (p.2.1, (p.1, p.2.2))
  | _, _, .copy _     => fun x => (x, x)
  | _, _, .del _      => fun _ => PUnit.unit

variable {S : Sig B} {M : Frame B} (I : Interp S M)

/-- **Interchange holds in the model.**  Doing `p` then `q` beside doing `r`
    then `s` denotes the same function as doing `p` beside `r`, then `q`
    beside `s`.  The law of simultaneity, discharged. -/
theorem sound_interchange {a b c d e f' : Ty B}
    (p : Mor S a b) (q : Mor S b c) (r : Mor S d e) (s : Mor S e f') :
    eval I (Mor.tens (Mor.comp p q) (Mor.comp r s))
      = eval I (Mor.comp (Mor.tens p r) (Mor.tens q s)) := rfl

/-- **The swap involution holds in the model.**  Two crossings undo each
    other.  Relies on definitional eta for products: `(x.2, x.1)` twisted
    again is `(x.1, x.2)`, which *is* `x`. -/
theorem sound_swapswap (a b : Ty B) :
    eval I (Mor.comp (Mor.swap a b) (Mor.swap b a)) = eval I (Mor.id (a ⊗ b)) := rfl

/-! ### The monad laws

These are the only three that need more than `rfl`, and they are the only
place `Frame`'s monoid laws are used.  That is the check on the writer
reading: if `W` were not a monoid, `◯` would not be a monad, and the failure
would show up exactly here. -/

/-- `η` then `μ` is the identity — the empty constraint is a left unit. -/
theorem sound_muEtaL (a : Ty B) :
    eval I (Mor.comp (Mor.eta ◯a) (Mor.mu a)) = eval I (Mor.id ◯a) := by
  funext x
  show (M.wmul M.wone x.1, x.2) = x
  rw [M.wid_l]
  rfl

/-- `◯η` then `μ` is the identity — the empty constraint is a right unit. -/
theorem sound_muEtaR (a : Ty B) :
    eval I (Mor.comp (Mor.cmap (Mor.eta a)) (Mor.mu a)) = eval I (Mor.id ◯a) := by
  funext x
  show (M.wmul x.1 M.wone, x.2) = x
  rw [M.wid_r]
  rfl

/-- The two ways of collapsing three layers agree — constraint
    accumulation is associative. -/
theorem sound_muAssoc (a : Ty B) :
    eval I (Mor.comp (Mor.mu ◯a) (Mor.mu a))
      = eval I (Mor.comp (Mor.cmap (Mor.mu a)) (Mor.mu a)) := by
  funext x
  show (M.wmul (M.wmul x.1 x.2.1) x.2.2.1, x.2.2.2)
     = (M.wmul x.1 (M.wmul x.2.1 x.2.2.1), x.2.2.2)
  rw [M.wassoc]

/-- **Soundness.**  Every equation `MEq` asserts is true in the model.

    Stated over `MEq` as a whole rather than as loose lemmas, so that adding
    a constructor without a matching argument breaks this proof.  That has
    already earned its keep once: extending `MEq` from two equations to
    twenty failed here with eighteen "alternative has not been provided"
    errors, which is the obligation working. -/
theorem sound {a b : Ty B} {f g : Mor S a b} (h : MEq f g) :
    eval I f = eval I g := by
  induction h with
  | interchange p q r s => exact sound_interchange I p q r s
  | swapswap a b       => exact sound_swapswap I a b
  | idl f              => rfl
  | idr f              => rfl
  | compAssoc f g h    => rfl
  | tensId a b         => rfl
  | swapNat f g        => rfl
  | assocIso a b c     => rfl
  | assocIso' a b c    => rfl
  | lunitIso a         => rfl
  | lunitIso' a        => rfl
  | runitIso a         => rfl
  | runitIso' a        => rfl
  | pentagon a b c d   => rfl
  | triangle a b       => rfl
  | hexagon a b c      => rfl
  | assocNat f g h     => rfl
  | lunitNat f         => rfl
  | runitNat f         => rfl
  | strNat f g         => rfl
  | strUnit b          => rfl
  | strAssoc a b c     => rfl
  | strEta a b         => rfl
  | strMu a b          => rfl
  | copyDelL a         => rfl
  | copyDelR a         => rfl
  | copyAssoc a        => rfl
  | copyComm a         => rfl
  | copyTens a b hm    => subst hm; rfl
  | delTens a b        => rfl
  | copyUnit           => rfl
  | delUnit            => rfl
  | cmapId a           => rfl
  | cmapComp f g       => rfl
  | muEtaL a           => exact sound_muEtaL I a
  | muEtaR a           => exact sound_muEtaR I a
  | muAssoc a          => exact sound_muAssoc I a
  | refl f             => rfl
  | symm _ ih          => exact ih.symm
  | trans _ _ ih1 ih2  => exact ih1.trans ih2
  | congComp _ _ ih1 ih2 => funext x; show _ = _; simp only [eval, ih1, ih2]; try rfl
  | congTens _ _ ih1 ih2 => funext x; show _ = _; simp only [eval, ih1, ih2]; try rfl
  | congCmap _ ih        => funext x; show _ = _; simp only [eval, ih]; try rfl

/-! ### What this model cannot witness

Soundness says the model validates everything `MEq` states.  It does not say
the model validates ONLY that, and here it does not: the two theorems below
hold in the model and are deliberately absent from `MEq`.

That is not a defect in the model, it is a limit on what the model can be
used for.  A soundness theorem refutes an equation by exhibiting a model
where it fails (this is how `Locus/Independence.lean` disposes of Kock
commutativity).  For naturality of `copy` and `del` that route is closed
here, and closed for a structural reason rather than an accidental one:
morphisms denote FUNCTIONS, and every function commutes with the diagonal
and with the map to a point.  Any model built from functions is cartesian.

Refuting naturality therefore needs a model whose morphisms are not
functions.  That model now exists: `Locus/RelModel.lean` interprets a
morphism as a relation and proves all 43 equations sound there, and
`Locus/Independence.lean` uses it to refute both naturality laws.  The two
theorems below are what made the second model necessary, and they stay here
as the record of why. -/

/-- **The model validates naturality of `copy`**, which `MEq` does not
    state.  Recorded so that the gap is visible from both sides. -/
theorem copyNat_holds_in_model {a b : Ty B} (f : Mor S a b) :
    eval I (Mor.comp f (Mor.copy b)) = eval I (Mor.comp (Mor.copy a) (Mor.tens f f)) :=
  rfl

/-- **The model validates naturality of `del`**, likewise unstated.  With
    the previous theorem and Fox's theorem, the model is a cartesian
    category — strictly more than the syntax commits to. -/
theorem delNat_holds_in_model {a b : Ty B} (f : Mor S a b) :
    eval I (Mor.comp f (Mor.del b)) = eval I (Mor.del a) :=
  rfl

/-- **The double strength accumulates.**  Bringing two constrained values
    together through the modality multiplies their constraints in `W`.  Set
    beside `merge_on_circ_unifies` in `Locus/Hyper.lean`, which demands they
    be equal instead: the two ways of joining are different operations. -/
theorem dstL_accumulates (a b : Ty B) :
    eval I (dstL a b) = fun x => (M.wmul x.1.1 x.2.1, (x.1.2, x.2.2)) := rfl

/-- A witness that a frame exists at all, so the soundness result is not
    vacuous: base types all `PUnit`, constraints the natural numbers under
    addition — an honest writer, counting steps. -/
def trivialFrame : Frame B where
  base := fun _ => PUnit
  W := Nat
  wone := 0
  wmul := (· + ·)
  wid_l := fun _ => Nat.zero_add _
  wid_r := fun _ => Nat.add_zero _
  wassoc := fun u v w => Nat.add_assoc u v w

/-- `⟦f⟧[I]`: the denotation of `f` under the interpretation `I` (`eval`). -/
scoped notation:max "⟦" f "⟧[" I "]" => eval I f

end Locus
