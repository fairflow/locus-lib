/-
  locus — bigraphical form as the syntax.

  THE ARCHITECTURE.  Milner's bigraphs carry a place graph (a forest: who
  contains whom) and a link graph (a hypergraph: what connects to what),
  held orthogonal.  Integrating that with locus gives THREE layers, not two,
  and the third one is forced:

      place   `ctrl k a` — a node of control `k` with interior `a`.
              Pure containment.  A functorial box and nothing else.
      link    tensor and the wires, with the hypergraph structure of
              `Locus/Hyper.lean`.
      type    `circ` — the modality, on the types the links carry.

  WHY `◯` IS NOT A CONTROL.  A bigraph's link graph takes no notice of the
  place graph, so a faithful control would be TRANSPARENT to links —
  crossable in both directions.  `dischargeC` below shows such a control can
  be erased: `ctrl k a ⟶ a` is definable, so anything inside gets back out
  and the boundary constrains nothing.  Typing alone does it, no equations,
  exactly as for `discharge` in `Locus/Independence.lean`.

  So a control gets `cmapC` and NOTHING else.  It is opaque to links, which
  is what stops it collapsing, and `◯` stays where it has always been — at
  the type level, carrying the constraint semantics and Theorem 9.7 with it.

  TWO COSTS THAT DISSOLVE.  Both of the objections raised against this
  integration turn out to be artefacts of bigraphs being untyped and
  name-indexed, not mathematics:

  * **The partial tensor.**  Milner's `⊗` is defined only on disjoint name
    sets, because names sit in the interfaces.  Presented instead as a
    hypergraph category — cospans of finite sets, where tensor is the
    COPRODUCT — it is total.  That is the presentation `Locus/Hyper.lean`
    already uses, so the partiality never arises here.
  * **Numbered sites.**  Milner needs them because a bigraph is untyped and
    something must say which hole takes which region.  `ctrl k a` says it in
    the type.  Typing does the place graph's bookkeeping.

  WHAT IS PROVED HERE.  `emb`: the current calculus embeds, so the place
  layer disturbs nothing syntactically.  NOT proved: conservativity (that it
  proves nothing new about place-free terms — that needs a model), the
  functoriality equations for `cmapC`, and orthogonality of place and link
  composition, which is the actual bigraph content.  These are steps 1
  and 2 of the integration (`Locus/BigraphModel.lean`,
  `Locus/Conservativity.lean`).
-/
import Locus.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

/-- Three layers in one type former set: `circ` is the MODALITY (type
    layer), `ctrl k` is a PLACE node (place layer), and tensor/base carry
    the link layer as before. -/
inductive BTy (C B : Type) where
  | base   : B → BTy C B
  | unit   : BTy C B
  | tensor : BTy C B → BTy C B → BTy C B
  | circ   : BTy C B → BTy C B
  | ctrl   : C → BTy C B → BTy C B
deriving DecidableEq

structure BSig (C B : Type) where
  Box : BTy C B → BTy C B → Type

/-- Every `Ty` is a `BTy` with no place nodes. -/
def tr {C B : Type} : Ty B → BTy C B
  | .base b     => .base b
  | .unit       => .unit
  | .tensor a b => .tensor (tr a) (tr b)
  | .circ a     => .circ (tr a)

inductive BMor {C B : Type} (S : BSig C B) : BTy C B → BTy C B → Type where
  | box    {a b}     : S.Box a b → BMor S a b
  | id     (a)       : BMor S a a
  | comp   {a b c}   : BMor S a b → BMor S b c → BMor S a c
  | tens   {a b c d} : BMor S a b → BMor S c d → BMor S (.tensor a c) (.tensor b d)
  | swap   (a b)     : BMor S (.tensor a b) (.tensor b a)
  | assoc  (a b c)   : BMor S (.tensor (.tensor a b) c) (.tensor a (.tensor b c))
  | assoc' (a b c)   : BMor S (.tensor a (.tensor b c)) (.tensor (.tensor a b) c)
  | lunit  (a)       : BMor S (.tensor .unit a) a
  | lunit' (a)       : BMor S a (.tensor .unit a)
  | runit  (a)       : BMor S (.tensor a .unit) a
  | runit' (a)       : BMor S a (.tensor a .unit)
  | eta    (a)       : BMor S a (.circ a)
  | mu     (a)       : BMor S (.circ (.circ a)) (.circ a)
  | cmap   {a b}     : BMor S a b → BMor S (.circ a) (.circ b)
  | str    (a b)     : BMor S (.tensor a (.circ b)) (.circ (.tensor a b))
  | copy   (a)       : BMor S a (.tensor a a)
  | del    (a)       : BMor S a .unit
  /- the place layer: a functorial box and NOTHING else.  No strength, no
     costrength: a control is opaque to links, which is what stops it
     collapsing. -/
  | cmapC  (k) {a b} : BMor S a b → BMor S (.ctrl k a) (.ctrl k b)
  /- links may enter a node — the context comes in.  Safe: see
     `no_discharge_without_costrength`.  It is only the OUTWARD direction
     that collapses a control, which is exactly the locality discipline of
     Jensen and Milner's BINDING bigraphs. -/
  | strC   (k) (a b) : BMor S (.tensor a (.ctrl k b)) (.ctrl k (.tensor a b))

/-- Whatever interprets `S`'s primitives at translated types. -/
structure SigMap {C B : Type} (S : Sig B) (T : BSig C B) where
  onBox : {a b : Ty B} → S.Box a b → T.Box (tr a) (tr b)

/-- **The current calculus embeds.**  Adding a place layer disturbs
    nothing: every `Mor` is a `BMor` at translated types. -/
def emb {C B : Type} {S : Sig B} {T : BSig C B} (m : SigMap S T) :
    {a b : Ty B} → Mor S a b → BMor T (tr a) (tr b)
  | _, _, .box f        => .box (m.onBox f)
  | _, _, .id _         => .id _
  | _, _, .comp f g     => .comp (emb m f) (emb m g)
  | _, _, .tens f g     => .tens (emb m f) (emb m g)
  | _, _, .swap _ _     => .swap _ _
  | _, _, .assoc _ _ _  => .assoc _ _ _
  | _, _, .assoc' _ _ _ => .assoc' _ _ _
  | _, _, .lunit _      => .lunit _
  | _, _, .lunit' _     => .lunit' _
  | _, _, .runit _      => .runit _
  | _, _, .runit' _     => .runit' _
  | _, _, .eta _        => .eta _
  | _, _, .mu _         => .mu _
  | _, _, .cmap f       => .cmap (emb m f)
  | _, _, .str _ _      => .str _ _
  | _, _, .copy _       => .copy _
  | _, _, .del _        => .del _

/-! ### Why a control must be opaque to links

Adjoin costrength for a control — a link leaving the node, which is what a
bigraph's orthogonality would require — and the node can be erased. -/

/-- Costrength for controls, adjoined to a signature. -/
inductive TransparentBox {C B : Type} (S : BSig C B) : BTy C B → BTy C B → Type where
  | costr (k : C) (a b : BTy C B) :
      TransparentBox S (.ctrl k (.tensor a b)) (.tensor a (.ctrl k b))
  | prim  {a b : BTy C B} : S.Box a b → TransparentBox S a b

def transparentSig {C B : Type} (S : BSig C B) : BSig C B := { Box := TransparentBox S }

/-- **A link-transparent control can be erased.**  `ctrl k a ⟶ a` is
    definable, so the boundary carries nothing.  This is why `cmapC` above
    is the only operation a control gets. -/
def dischargeC {C B : Type} {S : BSig C B} (k : C) (a : BTy C B) :
    BMor (transparentSig S) (.ctrl k a) a :=
  .comp (.cmapC k (.runit' a))
    (.comp (.box (TransparentBox.costr k a .unit))
      (.comp (.tens (.id a) (.del (.ctrl k .unit))) (.runit a)))


/-! ### Inward links are safe; only outward links collapse a control

This is the positive counterpart to `dischargeC`, and together they are a
matched pair:

| links may… | control | discipline |
|---|---|---|
| leave the node | **erasable** — `dischargeC` | pure bigraphs: names are global |
| only enter | **survives** — the theorem below | binding bigraphs: names are located |

Jensen and Milner's BINDING bigraphs (*Bigraphs and mobile processes
(revised)*, UCAM-CL-TR-580, Cambridge 2004) give an interface `⟨n, X, ℓ⟩`
with a locality map `ℓ : X → n + {⊥}`: a name located at region `i` is not
visible outside it, while `⊥` names are global.  A located name is exactly a
link that cannot leave its region.

And that is `◯`'s asymmetry, already in `Locus/Core.lean`: `str` lets the
context come IN, nothing takes the interior OUT.  The interior is local; the
context is global.  So the modality this project has been building all along
carries the binding-bigraph scoping discipline, and `dischargeC` — which
looked like a refutation of the bigraph reading — is evidence for the
binding variant specifically.

A correspondence, by the ledger's test, until a theorem crosses.  But it was
arrived at from the Lean rather than from the literature, which is the
direction that counts for evidence. -/

/-- A model in which a control denotes a POINT and a base type denotes the
    EMPTY type.  Deliberately crude: it exists to separate one pair of
    terms, not to be a semantics. -/
def pointDen {C B : Type} : BTy C B → Type
  | .base _     => Empty
  | .unit       => PUnit
  | .tensor a b => pointDen a × pointDen b
  | .circ a     => pointDen a
  | .ctrl _ _   => PUnit

def emptyBSig (C B : Type) : BSig C B := { Box := fun _ _ => Empty }

def pointEval {C B : Type} : {a b : BTy C B} → BMor (emptyBSig C B) a b → (pointDen a → pointDen b)
  | _, _, .box f        => f.elim
  | _, _, .id _         => fun x => x
  | _, _, .comp f g     => fun x => pointEval g (pointEval f x)
  | _, _, .tens f g     => fun p => (pointEval f p.1, pointEval g p.2)
  | _, _, .swap _ _     => fun p => (p.2, p.1)
  | _, _, .assoc _ _ _  => fun p => (p.1.1, (p.1.2, p.2))
  | _, _, .assoc' _ _ _ => fun p => ((p.1, p.2.1), p.2.2)
  | _, _, .lunit _      => fun p => p.2
  | _, _, .lunit' _     => fun x => (PUnit.unit, x)
  | _, _, .runit _      => fun p => p.1
  | _, _, .runit' _     => fun x => (x, PUnit.unit)
  | _, _, .eta _        => fun x => x
  | _, _, .mu _         => fun x => x
  | _, _, .cmap f       => fun x => (pointEval f : pointDen _ → pointDen _) x
  | _, _, .str _ _      => fun p => p
  | _, _, .copy _       => fun x => (x, x)
  | _, _, .del _        => fun _ => PUnit.unit
  | _, _, .cmapC _ _    => fun _ => PUnit.unit
  | _, _, .strC _ _ _   => fun _ => PUnit.unit

/-- **A control admitting links INWARD but not outward cannot be erased.**
    With `strC` present and costrength absent, there is no term
    `ctrl k a ⟶ a` at all. -/
theorem no_discharge_without_costrength (k : Unit) :
    BMor (emptyBSig Unit Unit) (.ctrl k (.base ())) (.base ()) → False :=
  fun f => (pointEval f PUnit.unit).elim

/-! ### Notation for `BTy`, and the equational theory

`⊗ᵦ` and `◯ᵦ` are the `BTy` counterparts of `⊗` and `◯`, kept distinct so
the two type languages never have to be disambiguated by context. -/

scoped infixr:70 " ⊗ᵦ " => BTy.tensor
scoped prefix:max "◯ᵦ" => BTy.circ

/-- The middle-four interchange at `BTy`. -/
def bmix {C B : Type} {S : BSig C B} (a b c d : BTy C B) :
    BMor S ((a ⊗ᵦ b) ⊗ᵦ (c ⊗ᵦ d)) ((a ⊗ᵦ c) ⊗ᵦ (b ⊗ᵦ d)) :=
  BMor.comp (BMor.assoc a b (c ⊗ᵦ d))
    (BMor.comp (BMor.tens (BMor.id a) (BMor.assoc' b c d))
      (BMor.comp (BMor.tens (BMor.id a) (BMor.tens (BMor.swap b c) (BMor.id d)))
        (BMor.comp (BMor.tens (BMor.id a) (BMor.assoc c b d))
          (BMor.assoc' a c (b ⊗ᵦ d)))))

/-- The equational theory: every law of `MEq`, carried over to `BMor`, plus
    the three that govern a control.

    NOT STATED, deliberately and in the same spirit as `Locus/Core.lean`:
    any law relating `strC` to the rest.  A control admits links inward
    (`no_discharge_without_costrength` shows that is safe) but what that
    admission must satisfy is the next question, not this one. -/
inductive BMEq {C B : Type} {S : BSig C B} :
    {a b : BTy C B} → BMor S a b → BMor S a b → Prop where
  
  | interchange {a b c d e f'}
      (p : BMor S a b) (q : BMor S b c) (r : BMor S d e) (s : BMor S e f') :
      BMEq (BMor.tens (BMor.comp p q) (BMor.comp r s))
          (BMor.comp (BMor.tens p r) (BMor.tens q s))
  | swapswap (a b) :
      BMEq (BMor.comp (BMor.swap a b) (BMor.swap b a)) (BMor.id (a ⊗ᵦ b))
  
  | idl {a b} (f : BMor S a b) : BMEq (BMor.comp (BMor.id a) f) f
  | idr {a b} (f : BMor S a b) : BMEq (BMor.comp f (BMor.id b)) f
  | compAssoc {a b c d} (f : BMor S a b) (g : BMor S b c) (h : BMor S c d) :
      BMEq (BMor.comp (BMor.comp f g) h) (BMor.comp f (BMor.comp g h))
  
  | tensId (a b) : BMEq (BMor.tens (BMor.id a) (BMor.id b)) (BMor.id (a ⊗ᵦ b))
  
  | swapNat {a b c d} (f : BMor S a b) (g : BMor S c d) :
      BMEq (BMor.comp (BMor.tens f g) (BMor.swap b d))
          (BMor.comp (BMor.swap a c) (BMor.tens g f))
  
  | assocIso (a b c) :
      BMEq (BMor.comp (BMor.assoc a b c) (BMor.assoc' a b c)) (BMor.id ((a ⊗ᵦ b) ⊗ᵦ c))
  | assocIso' (a b c) :
      BMEq (BMor.comp (BMor.assoc' a b c) (BMor.assoc a b c)) (BMor.id (a ⊗ᵦ (b ⊗ᵦ c)))
  | lunitIso (a) :
      BMEq (BMor.comp (BMor.lunit a) (BMor.lunit' a)) (BMor.id (BTy.unit ⊗ᵦ a))
  | lunitIso' (a) :
      BMEq (BMor.comp (BMor.lunit' a) (BMor.lunit a)) (BMor.id a)
  | runitIso (a) :
      BMEq (BMor.comp (BMor.runit a) (BMor.runit' a)) (BMor.id (a ⊗ᵦ BTy.unit))
  | runitIso' (a) :
      BMEq (BMor.comp (BMor.runit' a) (BMor.runit a)) (BMor.id a)
  
  | pentagon (a b c d) :
      BMEq (BMor.comp (BMor.assoc (a ⊗ᵦ b) c d) (BMor.assoc a b (c ⊗ᵦ d)))
          (BMor.comp (BMor.comp (BMor.tens (BMor.assoc a b c) (BMor.id d))
                              (BMor.assoc a (b ⊗ᵦ c) d))
                    (BMor.tens (BMor.id a) (BMor.assoc b c d)))
  
  | triangle (a b) :
      BMEq (BMor.comp (BMor.assoc a BTy.unit b) (BMor.tens (BMor.id a) (BMor.lunit b)))
          (BMor.tens (BMor.runit a) (BMor.id b))
  
  | cmapId (a) : BMEq (BMor.cmap (BMor.id a)) (BMor.id ◯ᵦa)
  | cmapComp {a b c} (f : BMor S a b) (g : BMor S b c) :
      BMEq (BMor.cmap (BMor.comp f g)) (BMor.comp (BMor.cmap f) (BMor.cmap g))
  | muEtaL (a) : BMEq (BMor.comp (BMor.eta ◯ᵦa) (BMor.mu a)) (BMor.id ◯ᵦa)
  | muEtaR (a) : BMEq (BMor.comp (BMor.cmap (BMor.eta a)) (BMor.mu a)) (BMor.id ◯ᵦa)
  | muAssoc (a) :
      BMEq (BMor.comp (BMor.mu ◯ᵦa) (BMor.mu a))
          (BMor.comp (BMor.cmap (BMor.mu a)) (BMor.mu a))
  
  | hexagon (a b c) :
      BMEq (BMor.comp (BMor.assoc a b c)
                    (BMor.comp (BMor.swap a (b ⊗ᵦ c)) (BMor.assoc b c a)))
          (BMor.comp (BMor.tens (BMor.swap a b) (BMor.id c))
                    (BMor.comp (BMor.assoc b a c)
                              (BMor.tens (BMor.id b) (BMor.swap a c))))
  
  | assocNat {a a' b b' c c'}
      (f : BMor S a a') (g : BMor S b b') (h : BMor S c c') :
      BMEq (BMor.comp (BMor.tens (BMor.tens f g) h) (BMor.assoc a' b' c'))
          (BMor.comp (BMor.assoc a b c) (BMor.tens f (BMor.tens g h)))
  | lunitNat {a b} (f : BMor S a b) :
      BMEq (BMor.comp (BMor.tens (BMor.id BTy.unit) f) (BMor.lunit b))
          (BMor.comp (BMor.lunit a) f)
  | runitNat {a b} (f : BMor S a b) :
      BMEq (BMor.comp (BMor.tens f (BMor.id BTy.unit)) (BMor.runit b))
          (BMor.comp (BMor.runit a) f)
  
  | strNat {a a' b b'} (f : BMor S a a') (g : BMor S b b') :
      BMEq (BMor.comp (BMor.tens f (BMor.cmap g)) (BMor.str a' b'))
          (BMor.comp (BMor.str a b) (BMor.cmap (BMor.tens f g)))
  | strUnit (b) :
      BMEq (BMor.comp (BMor.str BTy.unit b) (BMor.cmap (BMor.lunit b)))
          (BMor.lunit ◯ᵦb)
  | strAssoc (a b c) :
      BMEq (BMor.comp (BMor.assoc a b ◯ᵦc)
                    (BMor.comp (BMor.tens (BMor.id a) (BMor.str b c))
                              (BMor.str a (b ⊗ᵦ c))))
          (BMor.comp (BMor.str (a ⊗ᵦ b) c) (BMor.cmap (BMor.assoc a b c)))
  | strEta (a b) :
      BMEq (BMor.comp (BMor.tens (BMor.id a) (BMor.eta b)) (BMor.str a b))
          (BMor.eta (a ⊗ᵦ b))
  | strMu (a b) :
      BMEq (BMor.comp (BMor.tens (BMor.id a) (BMor.mu b)) (BMor.str a b))
          (BMor.comp (BMor.str a ◯ᵦb)
                    (BMor.comp (BMor.cmap (BMor.str a b)) (BMor.mu (a ⊗ᵦ b))))
  
  | copyDelL (a) :
      BMEq (BMor.comp (BMor.copy a)
                    (BMor.comp (BMor.tens (BMor.del a) (BMor.id a)) (BMor.lunit a)))
          (BMor.id a)
  | copyDelR (a) :
      BMEq (BMor.comp (BMor.copy a)
                    (BMor.comp (BMor.tens (BMor.id a) (BMor.del a)) (BMor.runit a)))
          (BMor.id a)
  | copyAssoc (a) :
      BMEq (BMor.comp (BMor.copy a)
                    (BMor.comp (BMor.tens (BMor.copy a) (BMor.id a))
                              (BMor.assoc a a a)))
          (BMor.comp (BMor.copy a) (BMor.tens (BMor.id a) (BMor.copy a)))
  | copyComm (a) :
      BMEq (BMor.comp (BMor.copy a) (BMor.swap a a)) (BMor.copy a)
  
  | copyTens (a b) {m : BMor S ((a ⊗ᵦ a) ⊗ᵦ (b ⊗ᵦ b)) ((a ⊗ᵦ b) ⊗ᵦ (a ⊗ᵦ b))}
      (hm : m = bmix a a b b) :
      BMEq (BMor.copy (a ⊗ᵦ b))
          (BMor.comp (BMor.tens (BMor.copy a) (BMor.copy b)) m)
  | delTens (a b) :
      BMEq (BMor.del (a ⊗ᵦ b))
          (BMor.comp (BMor.tens (BMor.del a) (BMor.del b)) (BMor.lunit BTy.unit))
  | copyUnit : BMEq (BMor.copy (B := B) (S := S) BTy.unit) (BMor.lunit' BTy.unit)
  | delUnit  : BMEq (BMor.del (B := B) (S := S) BTy.unit) (BMor.id BTy.unit)
  
  | refl {a b} (f : BMor S a b) : BMEq f f
  | symm {a b} {f g : BMor S a b} : BMEq f g → BMEq g f
  | trans {a b} {f g h : BMor S a b} : BMEq f g → BMEq g h → BMEq f h
  | congComp {a b c} {f f' : BMor S a b} {g g' : BMor S b c} :
      BMEq f f' → BMEq g g' → BMEq (BMor.comp f g) (BMor.comp f' g')
  | congTens {a b c d} {f f' : BMor S a b} {g g' : BMor S c d} :
      BMEq f f' → BMEq g g' → BMEq (BMor.tens f g) (BMor.tens f' g')
  | congCmap {a b} {f f' : BMor S a b} :
      BMEq f f' → BMEq (BMor.cmap f) (BMor.cmap f')
  /- **The place layer.**  A control is a functorial box and nothing more:
     it preserves identities and composition, and respects equality of its
     contents.  Three rules, and they are the whole equational content of
     `ctrl`. -/
  | cmapCId (k) (a) : BMEq (BMor.cmapC k (BMor.id a)) (BMor.id (.ctrl k a))
  | cmapCComp (k) {a b c} (f : BMor S a b) (g : BMor S b c) :
      BMEq (BMor.cmapC k (BMor.comp f g))
           (BMor.comp (BMor.cmapC k f) (BMor.cmapC k g))
  | congCmapC (k) {a b} {f f' : BMor S a b} :
      BMEq f f' → BMEq (BMor.cmapC k f) (BMor.cmapC k f')

/-- **The embedding preserves the theory, not just the terms.**  Every
    equation of `MEq` becomes an equation of `BMEq` under `emb`, so the
    place layer is a morphism of equational theories rather than a
    syntactic coincidence.

    This is the FORWARD half of conservativity.  The converse — that
    `BMEq (emb f) (emb g)` implies `MEq f g`, so the place layer proves
    nothing new about place-free terms — is the harder half and is not done.
    It needs an inversion argument: with only a lifted signature, nothing
    constructs a `ctrl` type from a place-free one, so a term between
    translated types can never mention a control.  That is believable and
    unproved, and it is step 2 of the integration of the place layer. -/
theorem emb_preserves {C B : Type} {S : Sig B} {T : BSig C B} (m : SigMap S T)
    {a b : Ty B} {f g : Mor S a b} (h : MEq f g) :
    BMEq (emb m f) (emb m g) := by
  induction h with
  | symm _ ih            => exact BMEq.symm ih
  | trans _ _ ih1 ih2    => exact BMEq.trans ih1 ih2
  | congComp _ _ ih1 ih2 => exact BMEq.congComp ih1 ih2
  | congTens _ _ ih1 ih2 => exact BMEq.congTens ih1 ih2
  | congCmap _ ih        => exact BMEq.congCmap ih
  -- `copyTens` carries its `mix` as an equation field rather than in the
  -- index (see the `slime` skill), so the catch-all cannot serve it.
  | copyTens a b hm      => subst hm; exact BMEq.copyTens _ _ rfl
  | _                    => constructor


end Locus
