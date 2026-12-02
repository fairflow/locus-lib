/-
  locus — the modality's dynamics as RULES.

  A proposal, in two halves.

  THE PRAGMATIC HALF, built here: incorporate `◯` features by extending the
  rule set rather than the syntax.  Now that a rule can carry a parameter
  (`Locus/Match.lean`) this is possible, and the example is the one that
  matters — CONSTRAINT ACCUMULATION.

  A signature with `raise c : A ⟶ ◯A` for each `c`, and one parametric rule:

      raise c ; ◯(raise d) ; μ   ⟶   raise (c · d)

  Nothing is added to `BMor`, `BMEq` or `Reacts`.  The modality already has
  `η`, `μ`, `cmap` and `str` as term formers and the monad laws as
  equations; what it did not have was anything that HAPPENS.  This supplies
  that, as data, and `reacts_valid` certifies it: in a frame whose writer
  monoid is `(W, ·)` and where `raise c` means `x ↦ (c, x)`, every step
  preserves meaning, by computation.

  And the order survives.  With the free monoid on `ℕ`, `raise [1]` then
  `raise [2]` reduces to `raise [1,2]` and not to `raise [2,1]` —
  `merge_records_order` below.  That is `comm_not_derivable` showing up
  operationally: the dynamics of the modality is non-commutative because
  the monoid is, and the rule set is where that now lives.

  THE IDEAL HALF, not built here, and worth stating precisely because the
  gap is smaller than it looks.  "Freely added independent monad" asks for
  two things:

  FREE — `◯` satisfies the monad laws and nothing more.  Largely already
  the case, and by construction: `BMor` is a free term algebra and `BMEq`
  lists its equations.  The non-derivability results say so from the other
  side, each with a kernel-checked countermodel:
    * `comm_not_derivable` — Kock's commutativity is not forced;
    * `etaMu_not_derivable` — `η ; μ = id` at the outer level is not;
    * `trivial_of_circ_idempotent` — assuming `◯◯ = ◯` collapses everything;
    * `no_sound_function_model` — `◯` is not the function monad.

  INDEPENDENT — `◯` is CONSERVATIVE over the `◯`-free fragment.  **Now
  proved**, in `Locus/ModalConservativity.lean`: `modal_conservative`.  An
  equation between `◯`-free terms that `MEq` proves, the `◯`-free fragment
  `MEqP` already proves.  The content is `erase_sound`, which is
  axiom-free: all eleven modal equations become derivable without them.
-/
import Locus.Match
import Locus.Steps

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
namespace Modal

/-! ## A signature whose only primitive raises a constraint -/

abbrev MTy : BTy Unit Unit := .base ()

inductive MBox (W : Type) : BTy Unit Unit → BTy Unit Unit → Type where
  | raise : W → MBox W MTy (.circ MTy)

abbrev mSig (W : Type) : BSig Unit Unit := { Box := MBox W }

/-- **The accumulation rule.**  Two constraints raised in sequence and
    joined are one constraint, their product.  Type-preserving, so it fits
    the rule format; parametric in both constraints, so it is one rule and
    not a family written out. -/
def mergeRule (W : Type) (mul : W → W → W) : PRule (mSig W) where
  Par     := W × W
  dom     := MTy
  cod     := .circ MTy
  redex   := fun t => .comp (.box (.raise t.1)) (.comp (.cmap (.box (.raise t.2))) (.mu MTy))
  reactum := fun t => .box (.raise (mul t.1 t.2))

def mRules (W : Type) (mul : W → W → W) : Unit → PRule (mSig W) := fun _ => mergeRule W mul

/-- No controls are used, so activity is vacuous here. -/
def mAct : Unit → Bool := fun _ => true

/-! ## The matcher, proof-carrying -/

def mFire' (W : Type) (mul : W → W → W) :
    {x y : BTy Unit Unit} → (m : BMor (mSig W) x y) →
      List { g : BMor (mSig W) x y // (ruleSetOf (mRules W mul)).Rule m g }
  | _, _, .comp (.box (.raise c)) (.comp (.cmap (.box (.raise d))) (.mu _)) =>
      [⟨.box (.raise (mul c d)), ⟨(), @PFires.fire _ _ _ (mRules W mul ()) _ _ (c, d) rfl rfl⟩⟩]
  | _, _, _ => []

def mFire (W : Type) (mul : W → W → W) {x y : BTy Unit Unit}
    (m : BMor (mSig W) x y) : List (BMor (mSig W) x y) :=
  (mFire' W mul m).map Subtype.val

/-- **Sound**: nothing the matcher offers is outside the rule. -/
theorem mFire_sound {W : Type} {mul : W → W → W} {x y : BTy Unit Unit}
    {m g : BMor (mSig W) x y} (h : g ∈ mFire W mul m) :
    (ruleSetOf (mRules W mul)).Rule m g := by
  obtain ⟨⟨g', hg'⟩, _, rfl⟩ := List.mem_map.mp h
  exact hg'

/-- **Complete**: every instance is found. -/
theorem mFire_merge (W : Type) (mul : W → W → W) (c d : W) :
    mFire W mul ((mergeRule W mul).redex (c, d)) = [.box (.raise (mul c d))] := rfl

/-! ## A model in which the rule holds -/

def mFrame (W : Type) (one : W) (mul : W → W → W)
    (hl : ∀ w, mul one w = w) (hr : ∀ w, mul w one = w)
    (ha : ∀ u v w, mul (mul u v) w = mul u (mul v w)) : BFrame Unit Unit :=
  writerFrame (fun _ => Unit) (fun _ => Unit) W one mul hl hr ha

def mInterp (W : Type) (one : W) (mul : W → W → W) (hl hr ha) :
    BInterp (mSig W) (mFrame W one mul hl hr ha) where
  box := fun {_ _} f => match f with | .raise w => fun x => (w, x)

/-- **The rule holds in the model**, by computation: `μ` already denotes
    the monoid multiplication, so accumulation is what the writer monad
    was going to do anyway. -/
theorem mergeValid (W : Type) (one : W) (mul : W → W → W) (hl hr ha) :
    ∀ {a b : BTy Unit Unit} {f g : BMor (mSig W) a b},
      (ruleSetOf (mRules W mul)).Rule f g →
        beval (mInterp W one mul hl hr ha) f = beval (mInterp W one mul hl hr ha) g := by
  rintro a b f g ⟨_, h⟩
  cases h with
  | fire t hf hg => subst hf; subst hg; funext x; rfl

/-- **Every step preserves meaning.** -/
theorem mStepsPreserveMeaning (W : Type) (one : W) (mul : W → W → W) (hl hr ha)
    {a b : BTy Unit Unit} {f g : BMor (mSig W) a b}
    (h : Reacts (ruleSetOf (mRules W mul)) (fun k => mAct k = true) f g) :
    beval (mInterp W one mul hl hr ha) f = beval (mInterp W one mul hl hr ha) g :=
  reacts_valid _ (mergeValid W one mul hl hr ha) h

/-! ## The order is observable

The free monoid on `ℕ`, where nothing is identified that need not be. -/

abbrev FW := List Nat
def fmul : FW → FW → FW := fun a b => a ++ b

def raiseF (w : FW) : BMor (mSig FW) MTy (.circ MTy) := .box (.raise w)

/-- `raise [1]` then `raise [2]`. -/
def twoRaises : BMor (mSig FW) MTy (.circ MTy) :=
  .comp (raiseF [1]) (.comp (.cmap (raiseF [2])) (.mu MTy))

/-- info: 1 -/
#guard_msgs in #eval (steps (mFire FW fmul) mAct twoRaises).length

/-- **The dynamics records the order.**  `[1,2]`, not `[2,1]`: the
    modality's reaction relation is non-commutative because its monoid is,
    and `comm_not_derivable` is what says the calculus never forced them
    together. -/
theorem merge_records_order :
    steps (mFire FW fmul) mAct twoRaises = [raiseF [1, 2]] := rfl

/-- And that is a reaction, not just a computation. -/
theorem merge_reacts :
    Reacts (ruleSetOf (mRules FW fmul)) (fun k => mAct k = true) twoRaises (raiseF [1, 2]) :=
  .rule ⟨(), @PFires.fire _ _ _ (mRules FW fmul ()) _ _ ([1], [2]) rfl rfl⟩

end Modal
end Locus
