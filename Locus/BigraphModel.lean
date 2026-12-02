/-
  locus — a model for the three-layer calculus.

  `Locus/Model.lean` with one field and two clauses added.  A `BFrame`
  carries, beside the constraint monoid, a carrier for each CONTROL, and a
  place node denotes a pair: which region you are in, and what is inside.

      bden (ctrl k a) = region k × bden a
      bden (circ a)   = W × bden a

  The symmetry is deliberate and is the point of the three-layer reading.
  Both are "something carried alongside", and they differ in what can be
  done with it: the constraint accumulates under `mu`, while the region is
  inert — a control has `cmapC` and nothing else, so its carrier is only
  ever passed through.

  THE MODALITY IS NOW A PARAMETER.  `bden (circ a) = M.mon.T (bden a)` for
  a `LaxMonad` carried by the frame, so `◯` may be the writer, or state,
  or partiality, or continuations — see `Locus/Monad.lean`.  The eleven
  modal cases of `soundB` that used to be `rfl` (because the writer made
  them definitional) are now appeals to named laws, one apiece, which is
  what exhibits the interface as exactly sufficient.

  RESULT: all forty-six `BMEq` constructors are sound, which is step 1 of
  integrating the place layer with the core calculus.  The three new ones —
  functoriality of `cmapC` and its congruence — hold by `rfl`.

  BUILD: `lake build`.
-/
import Locus.Bigraph
import Locus.Model
import Locus.Monad

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

open scoped BTy

variable {C B : Type}

/-- A frame for the three-layer calculus: a carrier for each base type, a
    carrier for each control, and — the parameter this structure exists to
    carry — WHICH MONAD `◯` is.

    It used to be a monoid, and `◯` was the writer built from it.  That
    made every model of the calculus a writer model.  `Locus/Monad.lean`
    has seven readings; `writerFrame` below recovers the old one. -/
structure BFrame (C B : Type) where
  base   : B → Type
  region : C → Type
  mon    : LaxMonad

/-- The frame the development used to have: `◯` is the writer on `(W, ·)`. -/
def writerFrame (base : B → Type) (region : C → Type)
    (W : Type) (one : W) (mul : W → W → W)
    (hl : ∀ w, mul one w = w) (hr : ∀ w, mul w one = w)
    (ha : ∀ u v w, mul (mul u v) w = mul u (mul v w)) : BFrame C B where
  base   := base
  region := region
  mon    := writer W one mul hl hr ha

def bden (M : BFrame C B) : BTy C B → Type
  | .base b     => M.base b
  | .unit       => PUnit
  | .tensor a b => bden M a × bden M b
  | .circ a     => M.mon.T (bden M a)
  | .ctrl k a   => M.region k × bden M a

structure BInterp (S : BSig C B) (M : BFrame C B) where
  box : {a b : BTy C B} → S.Box a b → (bden M a → bden M b)

def beval {S : BSig C B} {M : BFrame C B} (I : BInterp S M) :
    {a b : BTy C B} → BMor S a b → (bden M a → bden M b)
  | _, _, .box f        => I.box f
  | _, _, .id _         => fun x => x
  | _, _, .comp f g     => fun x => beval I g (beval I f x)
  | _, _, .tens f g     => fun p => (beval I f p.1, beval I g p.2)
  | _, _, .swap _ _     => fun p => (p.2, p.1)
  | _, _, .assoc _ _ _  => fun p => (p.1.1, (p.1.2, p.2))
  | _, _, .assoc' _ _ _ => fun p => ((p.1, p.2.1), p.2.2)
  | _, _, .lunit _      => fun p => p.2
  | _, _, .lunit' _     => fun x => (PUnit.unit, x)
  | _, _, .runit _      => fun p => p.1
  | _, _, .runit' _     => fun x => (x, PUnit.unit)
  | _, _, .eta _        => M.mon.eta
  | _, _, .mu _         => M.mon.mu
  | _, _, .cmap f       => M.mon.map (beval I f)
  | _, _, .str _ _      => M.mon.str
  | _, _, .copy _       => fun x => (x, x)
  | _, _, .del _        => fun _ => PUnit.unit
  /- the place layer: the region tag is carried through, never combined -/
  | _, _, .cmapC _ f    => fun p => (p.1, beval I f p.2)
  | _, _, .strC _ _ _   => fun p => (p.2.1, (p.1, p.2.2))

variable {S : BSig C B} {M : BFrame C B} (I : BInterp S M)

theorem bsound_interchange {a b c d e f' : BTy C B}
    (p : BMor S a b) (q : BMor S b c) (r : BMor S d e) (s : BMor S e f') :
    beval I (BMor.tens (BMor.comp p q) (BMor.comp r s))
      = beval I (BMor.comp (BMor.tens p r) (BMor.tens q s)) := rfl

theorem bsound_swapswap (a b : BTy C B) :
    beval I (BMor.comp (BMor.swap a b) (BMor.swap b a))
      = beval I (BMor.id (a ⊗ᵦ b)) := rfl

/-! ### The eleven cases that are not `rfl`

Each one is a modal equation, and each consumes exactly one law of
`M.mon`.  Nothing else in `soundB` looks at the modality, which is what
makes `LaxMonad`'s field list the right one rather than a guess. -/

theorem bsound_cmapId (a : BTy C B) :
    beval I (BMor.cmap (BMor.id a)) = beval I (BMor.id ◯ᵦa) :=
  funext fun t => M.mon.map_id t

theorem bsound_cmapComp {a b c : BTy C B} (f : BMor S a b) (g : BMor S b c) :
    beval I (BMor.cmap (BMor.comp f g))
      = beval I (BMor.comp (BMor.cmap f) (BMor.cmap g)) :=
  funext fun t => M.mon.map_comp (beval I f) (beval I g) t

theorem bsound_muEtaL (a : BTy C B) :
    beval I (BMor.comp (BMor.eta ◯ᵦa) (BMor.mu a)) = beval I (BMor.id ◯ᵦa) :=
  funext fun t => M.mon.mu_eta_l t

theorem bsound_muEtaR (a : BTy C B) :
    beval I (BMor.comp (BMor.cmap (BMor.eta a)) (BMor.mu a))
      = beval I (BMor.id ◯ᵦa) :=
  funext fun t => M.mon.mu_eta_r t

theorem bsound_muAssoc (a : BTy C B) :
    beval I (BMor.comp (BMor.mu ◯ᵦa) (BMor.mu a))
      = beval I (BMor.comp (BMor.cmap (BMor.mu a)) (BMor.mu a)) :=
  funext fun t => M.mon.mu_assoc t

theorem bsound_strNat {a a' b b' : BTy C B} (f : BMor S a a') (g : BMor S b b') :
    beval I (BMor.comp (BMor.tens f (BMor.cmap g)) (BMor.str a' b'))
      = beval I (BMor.comp (BMor.str a b) (BMor.cmap (BMor.tens f g))) :=
  funext fun p => M.mon.str_nat (beval I f) (beval I g) p

theorem bsound_strUnit (b : BTy C B) :
    beval I (BMor.comp (BMor.str BTy.unit b) (BMor.cmap (BMor.lunit b)))
      = beval I (BMor.lunit ◯ᵦb) :=
  funext fun p => M.mon.str_unit p

theorem bsound_strAssoc (a b c : BTy C B) :
    beval I (BMor.comp (BMor.assoc a b ◯ᵦc)
              (BMor.comp (BMor.tens (BMor.id a) (BMor.str b c)) (BMor.str a (b ⊗ᵦ c))))
      = beval I (BMor.comp (BMor.str (a ⊗ᵦ b) c) (BMor.cmap (BMor.assoc a b c))) :=
  funext fun p => M.mon.str_assoc p

theorem bsound_strEta (a b : BTy C B) :
    beval I (BMor.comp (BMor.tens (BMor.id a) (BMor.eta b)) (BMor.str a b))
      = beval I (BMor.eta (a ⊗ᵦ b)) :=
  funext fun p => M.mon.str_eta p

theorem bsound_strMu (a b : BTy C B) :
    beval I (BMor.comp (BMor.tens (BMor.id a) (BMor.mu b)) (BMor.str a b))
      = beval I (BMor.comp (BMor.str a ◯ᵦb)
          (BMor.comp (BMor.cmap (BMor.str a b)) (BMor.mu (a ⊗ᵦ b)))) :=
  funext fun p => M.mon.str_mu p

/-- **Soundness for the three-layer calculus.**  All forty-six `BMEq`
    constructors hold in the model, the three place-layer rules included.

    This is step 1 of the integration of the place layer: it now has
    equational content and that content is consistent. -/
theorem soundB {a b : BTy C B} {f g : BMor S a b} (h : BMEq f g) :
    beval I f = beval I g := by
  induction h with
  | interchange p q r s => exact bsound_interchange I p q r s
  | swapswap a b       => exact bsound_swapswap I a b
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
  | strNat f g         => exact bsound_strNat I f g
  | strUnit b          => exact bsound_strUnit I b
  | strAssoc a b c     => exact bsound_strAssoc I a b c
  | strEta a b         => exact bsound_strEta I a b
  | strMu a b          => exact bsound_strMu I a b
  | copyDelL a         => rfl
  | copyDelR a         => rfl
  | copyAssoc a        => rfl
  | copyComm a         => rfl
  | copyTens a b hm    => subst hm; rfl
  | delTens a b        => rfl
  | copyUnit           => rfl
  | delUnit            => rfl
  | cmapId a           => exact bsound_cmapId I a
  | cmapComp f g       => exact bsound_cmapComp I f g
  | muEtaL a           => exact bsound_muEtaL I a
  | muEtaR a           => exact bsound_muEtaR I a
  | muAssoc a          => exact bsound_muAssoc I a
  | refl f             => rfl
  | symm _ ih          => exact ih.symm
  | trans _ _ ih1 ih2  => exact ih1.trans ih2
  | congComp _ _ ih1 ih2 => funext x; show _ = _; simp only [beval, ih1, ih2]; try rfl
  | congTens _ _ ih1 ih2 => funext x; show _ = _; simp only [beval, ih1, ih2]; try rfl
  | congCmap _ ih        => show M.mon.map _ = M.mon.map _; rw [ih]
  | cmapCId k a          => rfl
  | cmapCComp k f g      => rfl
  | congCmapC _ _ ih     => funext x; show _ = _; simp only [beval, ih]; try rfl

end Locus
