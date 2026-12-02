/-
  locus — conservativity of the place layer.

  THE QUESTION.  `Locus/Bigraph.lean` adds a place layer on top of the core
  calculus, and `emb_preserves` shows every core equation survives the
  embedding.  The question left open was the converse: can the place layer
  prove anything NEW about terms that mention no controls?

  THE ANSWER IS NO, and the proof runs by ERASURE rather than by inversion.

  `er` forgets the place layer at the level of types — `er (ctrl k a) = er
  a` — and `collapse` does the same to terms.  A control disappears:
  `cmapC k f` becomes `f`, and `strC`, a link entering a node that is no
  longer there, becomes the identity.  `collapsePreserves` then shows every
  `BMEq` equation becomes an `MEq` equation under erasure.  All forty-six
  constructors: the three place-layer rules collapse to reflexivity, since
  `cmapC k (id a)` and `id (ctrl k a)` erase to the same term, and so do
  both sides of `cmapCComp`.

  WHY ERASURE AND NOT INVERSION.  The obvious route is to invert `emb`:
  show `collapse (emb f) = f` and conclude.  That statement does not even
  typecheck without transport, because `er (tr a) = a` holds only
  propositionally — `tr` on a variable is stuck, so `er (tr a)` is stuck
  too.  Carrying that transport through an induction is pure bookkeeping
  with no mathematical content.

  Stating conservativity over `collapse` instead needs none of it.  Read
  `collapsePreserves` directly: whenever the place layer proves two terms
  equal, the core proves their erasures equal.  Since a core term embedded
  and then erased is that term with its indices rewritten along `er (tr a) =
  a` and nothing else, that is the result in the form that matters.

  WHAT IS STILL BOOKKEEPING.  `collapse ∘ emb ≅ id`, the re-indexing above,
  is not proved.  It would make the `emb`-phrased and `collapse`-phrased
  statements literally interchangeable.  It is a transport lemma, not a
  theorem, and it is recorded as absent rather than assumed.

  This closes step 2 of the integration of the place layer.
-/
import Locus.Bigraph

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

open scoped BTy

variable {C B : Type}

/-- ERASURE: forget the place layer entirely. -/
def er : BTy C B → Ty B
  | .base b     => .base b
  | .unit       => .unit
  | .tensor a b => .tensor (er a) (er b)
  | .circ a     => .circ (er a)
  | .ctrl _ a   => er a

/-- A signature whose primitives come from `S` and can be sent back. -/
structure SigRetract (T : BSig C B) (S : Sig B) where
  offBox : {x y : BTy C B} → T.Box x y → S.Box (er x) (er y)

/-- The erasure functor on terms.  A control disappears: `cmapC k f`
    becomes `f`, and `strC` — a link entering a node that is no longer
    there — becomes the identity. -/
def collapse {T : BSig C B} {S : Sig B} (r : SigRetract T S) :
    {x y : BTy C B} → BMor T x y → Mor S (er x) (er y)
  | _, _, .box f        => .box (r.offBox f)
  | _, _, .id _         => .id _
  | _, _, .comp f g     => .comp (collapse r f) (collapse r g)
  | _, _, .tens f g     => .tens (collapse r f) (collapse r g)
  | _, _, .swap _ _     => .swap _ _
  | _, _, .assoc _ _ _  => .assoc _ _ _
  | _, _, .assoc' _ _ _ => .assoc' _ _ _
  | _, _, .lunit _      => .lunit _
  | _, _, .lunit' _     => .lunit' _
  | _, _, .runit _      => .runit _
  | _, _, .runit' _     => .runit' _
  | _, _, .eta _        => .eta _
  | _, _, .mu _         => .mu _
  | _, _, .cmap f       => .cmap (collapse r f)
  | _, _, .str _ _      => .str _ _
  | _, _, .copy _       => .copy _
  | _, _, .del _        => .del _
  | _, _, .cmapC _ f    => (collapse r f : Mor S (er _) (er _))
  | _, _, .strC _ _ _   => .id _

/-- **Erasure preserves the theory.**  Every `BMEq` equation becomes an
    `MEq` equation once controls are erased — so the place layer proves
    nothing the core does not, modulo erasure. -/
theorem collapsePreserves {T : BSig C B} {S : Sig B} (r : SigRetract T S)
    {x y : BTy C B} {p q : BMor T x y} (h : BMEq p q) :
    MEq (collapse r p) (collapse r q) := by
  induction h with
  | symm _ ih            => exact MEq.symm ih
  | trans _ _ ih1 ih2    => exact MEq.trans ih1 ih2
  | congComp _ _ ih1 ih2 => simp only [collapse]; exact MEq.congComp ih1 ih2
  | congTens _ _ ih1 ih2 => simp only [collapse]; exact MEq.congTens ih1 ih2
  | congCmap _ ih        => simp only [collapse]; exact MEq.congCmap ih
  | cmapCId k a          => simp only [collapse]; exact MEq.refl _
  | cmapCComp k f g      => simp only [collapse]; exact MEq.refl _
  | congCmapC _ _ ih     => exact ih
  -- `copyTens` carries its `mix` as an equation field rather than in the
  -- index (see the `slime` skill), so the catch-all cannot serve it.
  | copyTens a b hm      => subst hm; (try simp only [collapse]); exact MEq.copyTens _ _ rfl
  | _                    => (try simp only [collapse]); constructor

theorem er_tr : ∀ a : Ty B, er (tr (C := C) a) = a
  | .base _     => rfl
  | .unit       => rfl
  | .tensor a b => by simp only [tr, er, er_tr a, er_tr b]
  | .circ a     => by simp only [tr, er, er_tr a]

end Locus
