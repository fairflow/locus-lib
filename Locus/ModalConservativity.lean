/-
  locus — `◯` is a CONSERVATIVE extension.

  The claim: `◯` is a freely added INDEPENDENT monad.
  Freeness was already on the record, from the other side, by countermodel
  — `comm_not_derivable`, `etaMu_not_derivable`,
  `trivial_of_circ_idempotent`, `no_sound_function_model`.  Independence is
  this file: an equation between `◯`-free terms that `MEq` proves, the
  `◯`-free fragment already proved.  `◯` lets you say new things.  It does
  not let you prove old ones.

  THE METHOD is `collapsePreserves`'s, which does the same job for the
  PLACE layer in `Locus/Conservativity.lean`: erase the layer and show
  every equation survives the erasure.  Here the erasure sends `◯a` to `a`,
  `η` and `μ` to identities, `cmap f` to `f`, and `str` to an identity —
  the trivial monad — and the content is that all ten of the modal
  equations become derivable without them.

  THREE DESIGN CHOICES, each forced.

  NO NEW TERM SYNTAX.  The `◯`-free fragment is `MEqP`: the same `Mor`,
  with the eleven modal constructors of `MEq` deleted and nothing else
  changed.  A separate `Mor₀` would have needed an inclusion back into
  `Mor`, and the inclusion is not definable — a signature box lives at
  whatever types the signature gave it, and erasure moves those types.
  Keeping one term syntax removes the problem rather than solving it.  The
  32 kept constructors are extracted from `MEq` mechanically, not retyped.

  THE SIGNATURE SAYS HOW ITS BOXES ERASE.  `erM` takes the box case as a
  parameter `eb`.  For a signature whose boxes sit at `◯`-free types that
  is the identity; for the empty signature it is vacuous; and a signature
  with a box at `◯A` has to say what it means, which is right — nothing
  else can know.

  PURITY IS A PREDICATE ON TERMS, not a second syntax.  `PureT` and `PureM`
  say a type and a term use no `◯`, and `erT_pure`/`erM_pure` say erasure
  fixes them.  That is where the retraction lives, and it is the only place
  a transport is needed.
-/
import Locus.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

open scoped Ty

variable {B : Type} {S : Sig B}

/-! ## The `◯`-free fragment of the theory

`MEq` with its eleven modal constructors deleted: `cmapId`, `cmapComp`,
`muEtaL`, `muEtaR`, `muAssoc`, `strNat`, `strUnit`, `strAssoc`, `strEta`,
`strMu`, `congCmap`.  Everything else is verbatim. -/

inductive MEqP {S : Sig B} : {a b : Ty B} → Mor S a b → Mor S a b → Prop where
  | interchange {a b c d e f'}
      (p : Mor S a b) (q : Mor S b c) (r : Mor S d e) (s : Mor S e f') :
      MEqP (Mor.tens (Mor.comp p q) (Mor.comp r s))
          (Mor.comp (Mor.tens p r) (Mor.tens q s))
  | swapswap (a b) :
      MEqP (Mor.comp (Mor.swap a b) (Mor.swap b a)) (Mor.id (a ⊗ b))

  /- category laws -/
  | idl {a b} (f : Mor S a b) : MEqP (Mor.comp (Mor.id a) f) f
  | idr {a b} (f : Mor S a b) : MEqP (Mor.comp f (Mor.id b)) f
  | compAssoc {a b c d} (f : Mor S a b) (g : Mor S b c) (h : Mor S c d) :
      MEqP (Mor.comp (Mor.comp f g) h) (Mor.comp f (Mor.comp g h))

  /- `⊗` is a functor: it preserves identities, and `interchange` above is
     the other half (it preserves composition). -/
  | tensId (a b) : MEqP (Mor.tens (Mor.id a) (Mor.id b)) (Mor.id (a ⊗ b))
  | swapNat {a b c d} (f : Mor S a b) (g : Mor S c d) :
      MEqP (Mor.comp (Mor.tens f g) (Mor.swap b d))
          (Mor.comp (Mor.swap a c) (Mor.tens g f))

  /- the associator and unitors are isomorphisms -/
  | assocIso (a b c) :
      MEqP (Mor.comp (Mor.assoc a b c) (Mor.assoc' a b c)) (Mor.id ((a ⊗ b) ⊗ c))
  | assocIso' (a b c) :
      MEqP (Mor.comp (Mor.assoc' a b c) (Mor.assoc a b c)) (Mor.id (a ⊗ (b ⊗ c)))
  | lunitIso (a) :
      MEqP (Mor.comp (Mor.lunit a) (Mor.lunit' a)) (Mor.id (Ty.unit ⊗ a))
  | lunitIso' (a) :
      MEqP (Mor.comp (Mor.lunit' a) (Mor.lunit a)) (Mor.id a)
  | runitIso (a) :
      MEqP (Mor.comp (Mor.runit a) (Mor.runit' a)) (Mor.id (a ⊗ Ty.unit))
  | runitIso' (a) :
      MEqP (Mor.comp (Mor.runit' a) (Mor.runit a)) (Mor.id a)
  | pentagon (a b c d) :
      MEqP (Mor.comp (Mor.assoc (a ⊗ b) c d) (Mor.assoc a b (c ⊗ d)))
          (Mor.comp (Mor.comp (Mor.tens (Mor.assoc a b c) (Mor.id d))
                              (Mor.assoc a (b ⊗ c) d))
                    (Mor.tens (Mor.id a) (Mor.assoc b c d)))
  | triangle (a b) :
      MEqP (Mor.comp (Mor.assoc a Ty.unit b) (Mor.tens (Mor.id a) (Mor.lunit b)))
          (Mor.tens (Mor.runit a) (Mor.id b))

  /- the modality is a monad.  `cmap` is functorial; `eta` is its unit and
     `mu` its multiplication, subject to the two unit laws and
     associativity. -/
  | hexagon (a b c) :
      MEqP (Mor.comp (Mor.assoc a b c)
                    (Mor.comp (Mor.swap a (b ⊗ c)) (Mor.assoc b c a)))
          (Mor.comp (Mor.tens (Mor.swap a b) (Mor.id c))
                    (Mor.comp (Mor.assoc b a c)
                              (Mor.tens (Mor.id b) (Mor.swap a c))))

  /- **Naturality of the associator and the unitors.**  Without these the
     structural isomorphisms are constants that happen to be invertible;
     with them they commute with everything, which is what lets a proof
     reassociate under a context instead of only at the top. -/
  | assocNat {a a' b b' c c'}
      (f : Mor S a a') (g : Mor S b b') (h : Mor S c c') :
      MEqP (Mor.comp (Mor.tens (Mor.tens f g) h) (Mor.assoc a' b' c'))
          (Mor.comp (Mor.assoc a b c) (Mor.tens f (Mor.tens g h)))
  | lunitNat {a b} (f : Mor S a b) :
      MEqP (Mor.comp (Mor.tens (Mor.id Ty.unit) f) (Mor.lunit b))
          (Mor.comp (Mor.lunit a) f)
  | runitNat {a b} (f : Mor S a b) :
      MEqP (Mor.comp (Mor.tens f (Mor.id Ty.unit)) (Mor.runit b))
          (Mor.comp (Mor.runit a) f)

  /- **The strength laws.**  `str : a ⊗ ◯b ⟶ ◯(a ⊗ b)` is what lets a
     constraint raised inside one factor be seen by the pair.  Without
     these four laws plus naturality it is an arbitrary family of maps of
     the right type; with them `◯` is a STRONG monad in Kock's sense
     (Archiv der Mathematik 23, 1972), which is the structure Moggi's
     semantics of effects needs in order to evaluate a term under a
     context at all. -/
  | copyDelL (a) :
      MEqP (Mor.comp (Mor.copy a)
                    (Mor.comp (Mor.tens (Mor.del a) (Mor.id a)) (Mor.lunit a)))
          (Mor.id a)
  | copyDelR (a) :
      MEqP (Mor.comp (Mor.copy a)
                    (Mor.comp (Mor.tens (Mor.id a) (Mor.del a)) (Mor.runit a)))
          (Mor.id a)
  | copyAssoc (a) :
      MEqP (Mor.comp (Mor.copy a)
                    (Mor.comp (Mor.tens (Mor.copy a) (Mor.id a))
                              (Mor.assoc a a a)))
          (Mor.comp (Mor.copy a) (Mor.tens (Mor.id a) (Mor.copy a)))
  | copyComm (a) :
      MEqP (Mor.comp (Mor.copy a) (Mor.swap a a)) (Mor.copy a)

  /- **Uniformity.**  The comonoid on a compound is built from the comonoids
     on its parts, and the one on `I` is trivial.  Without these clauses
     each object carries an unrelated comonoid and `copy` says nothing about
     structure; with them there is ONE copying discipline, which is Fox's
     "uniform". -/
  | copyTens (a b) {m : Mor S ((a ⊗ a) ⊗ (b ⊗ b)) ((a ⊗ b) ⊗ (a ⊗ b))}
      (hm : m = mix a a b b) :
      MEqP (Mor.copy (a ⊗ b))
          (Mor.comp (Mor.tens (Mor.copy a) (Mor.copy b)) m)
  | delTens (a b) :
      MEqP (Mor.del (a ⊗ b))
          (Mor.comp (Mor.tens (Mor.del a) (Mor.del b)) (Mor.lunit Ty.unit))
  | copyUnit : MEqP (Mor.copy (B := B) (S := S) Ty.unit) (Mor.lunit' Ty.unit)
  | delUnit  : MEqP (Mor.del (B := B) (S := S) Ty.unit) (Mor.id Ty.unit)

  /- **Equivalence and congruence.**  Without these `MEqP` is a flat list of
     axiom instances, not an equality: `MEqP f f` is not derivable, `MEqP f g`
     does not give `MEqP g f`, and nothing can be rewritten inside a
     composition.  A presentation missing them cannot be the equality of a
     category. -/
  | refl {a b} (f : Mor S a b) : MEqP f f
  | symm {a b} {f g : Mor S a b} : MEqP f g → MEqP g f
  | trans {a b} {f g h : Mor S a b} : MEqP f g → MEqP g h → MEqP f h
  | congComp {a b c} {f f' : Mor S a b} {g g' : Mor S b c} :
      MEqP f f' → MEqP g g' → MEqP (Mor.comp f g) (Mor.comp f' g')
  | congTens {a b c d} {f f' : Mor S a b} {g g' : Mor S c d} :
      MEqP f f' → MEqP g g' → MEqP (Mor.tens f g) (Mor.tens f' g')

/-- The fragment is a SUB-theory: anything it proves, `MEq` proves. -/
theorem MEqP.toMEq {a b : Ty B} {f g : Mor S a b} (h : MEqP f g) : MEq f g := by
  induction h with
  | interchange p q r s => exact .interchange p q r s
  | swapswap a b        => exact .swapswap a b
  | idl f               => exact .idl f
  | idr f               => exact .idr f
  | compAssoc f g h     => exact .compAssoc f g h
  | tensId a b          => exact .tensId a b
  | swapNat f g         => exact .swapNat f g
  | assocIso a b c      => exact .assocIso a b c
  | assocIso' a b c     => exact .assocIso' a b c
  | lunitIso a          => exact .lunitIso a
  | lunitIso' a         => exact .lunitIso' a
  | runitIso a          => exact .runitIso a
  | runitIso' a         => exact .runitIso' a
  | pentagon a b c d    => exact .pentagon a b c d
  | triangle a b        => exact .triangle a b
  | hexagon a b c       => exact .hexagon a b c
  | assocNat f g h      => exact .assocNat f g h
  | lunitNat f          => exact .lunitNat f
  | runitNat f          => exact .runitNat f
  | copyDelL a          => exact .copyDelL a
  | copyDelR a          => exact .copyDelR a
  | copyAssoc a         => exact .copyAssoc a
  | copyComm a          => exact .copyComm a
  | copyTens a b hm     => subst hm; exact .copyTens a b rfl
  | delTens a b         => exact .delTens a b
  | copyUnit            => exact .copyUnit
  | delUnit             => exact .delUnit
  | refl f              => exact .refl f
  | symm _ ih           => exact .symm ih
  | trans _ _ ih1 ih2   => exact .trans ih1 ih2
  | congComp _ _ i1 i2  => exact .congComp i1 i2
  | congTens _ _ i1 i2  => exact .congTens i1 i2


/-! ## The erasure

`◯a ↦ a`, `η, μ ↦ id`, `cmap f ↦ f`, `str ↦ id`: the trivial monad.  The
box case is a parameter, because only the signature can say what a box at
a `◯` type erases to. -/

def erT : Ty B → Ty B
  | .base b     => .base b
  | .unit       => .unit
  | .tensor a b => .tensor (erT a) (erT b)
  | .circ a     => erT a

def erM (eb : {x y : Ty B} → S.Box x y → Mor S (erT x) (erT y)) :
    {a b : Ty B} → Mor S a b → Mor S (erT a) (erT b)
  | _, _, .box f        => eb f
  | _, _, .id a         => .id (erT a)
  | _, _, .comp f g     => .comp (erM eb f) (erM eb g)
  | _, _, .tens f g     => .tens (erM eb f) (erM eb g)
  | _, _, .swap a b     => .swap (erT a) (erT b)
  | _, _, .assoc a b c  => .assoc (erT a) (erT b) (erT c)
  | _, _, .assoc' a b c => .assoc' (erT a) (erT b) (erT c)
  | _, _, .lunit a      => .lunit (erT a)
  | _, _, .lunit' a     => .lunit' (erT a)
  | _, _, .runit a      => .runit (erT a)
  | _, _, .runit' a     => .runit' (erT a)
  | _, _, .eta a        => .id (erT a)
  | _, _, .mu a         => .id (erT a)
  | _, _, @Mor.cmap _ _ x y f => (erM eb f : Mor S (erT x) (erT y))
  | _, _, .str a b      => .id (.tensor (erT a) (erT b))
  | _, _, .copy a       => .copy (erT a)
  | _, _, .del a        => .del (erT a)

private theorem idSwap {a b : Ty B} (f : Mor S a b) :
    MEqP (Mor.comp f (Mor.id b)) (Mor.comp (Mor.id a) f) :=
  .trans (.idr f) (.symm (.idl f))

/-- **Every equation survives the erasure.**  The thirty-two structural
    cases go across unchanged; the eleven modal ones are the content, and
    each becomes a unit or functoriality law of the fragment. -/
theorem erase_sound (eb : {x y : Ty B} → S.Box x y → Mor S (erT x) (erT y))
    {a b : Ty B} {f g : Mor S a b} (h : MEq f g) : MEqP (erM eb f) (erM eb g) := by
  induction h with
  | interchange p q r s => simp only [erM, erT]; exact .interchange _ _ _ _
  | swapswap a b        => simp only [erM, erT]; exact .swapswap _ _
  | idl f               => simp only [erM, erT]; exact .idl _
  | idr f               => simp only [erM, erT]; exact .idr _
  | compAssoc f g h     => simp only [erM, erT]; exact .compAssoc _ _ _
  | tensId a b          => simp only [erM, erT]; exact .tensId _ _
  | swapNat f g         => simp only [erM, erT]; exact .swapNat _ _
  | assocIso a b c      => simp only [erM, erT]; exact .assocIso _ _ _
  | assocIso' a b c     => simp only [erM, erT]; exact .assocIso' _ _ _
  | lunitIso a          => simp only [erM, erT]; exact .lunitIso _
  | lunitIso' a         => simp only [erM, erT]; exact .lunitIso' _
  | runitIso a          => simp only [erM, erT]; exact .runitIso _
  | runitIso' a         => simp only [erM, erT]; exact .runitIso' _
  | pentagon a b c d    => simp only [erM, erT]; exact .pentagon _ _ _ _
  | triangle a b        => simp only [erM, erT]; exact .triangle _ _
  | hexagon a b c       => simp only [erM, erT]; exact .hexagon _ _ _
  | assocNat f g h      => simp only [erM, erT]; exact .assocNat _ _ _
  | lunitNat f          => simp only [erM, erT]; exact .lunitNat _
  | runitNat f          => simp only [erM, erT]; exact .runitNat _
  | copyDelL a          => simp only [erM, erT]; exact .copyDelL _
  | copyDelR a          => simp only [erM, erT]; exact .copyDelR _
  | copyAssoc a         => simp only [erM, erT]; exact .copyAssoc _
  | copyComm a          => simp only [erM, erT]; exact .copyComm _
  | copyTens a b hm     => subst hm; simp only [erM, erT]; exact .copyTens _ _ rfl
  | delTens a b         => simp only [erM, erT]; exact .delTens _ _
  | copyUnit            => simp only [erM, erT]; exact .copyUnit
  | delUnit             => simp only [erM, erT]; exact .delUnit
  | refl f => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2
  | congComp _ _ i1 i2  => simp only [erM, erT]; exact .congComp i1 i2
  | congTens _ _ i1 i2  => simp only [erM, erT]; exact .congTens i1 i2
  -- the modal eleven
  | cmapId a            => simp only [erM, erT]; exact .refl _
  | cmapComp f g        => simp only [erM, erT]; exact .refl _
  | muEtaL a            => simp only [erM, erT]; exact .idl _
  | muEtaR a            => simp only [erM, erT]; exact .idl _
  | muAssoc a           => simp only [erM, erT]; exact .refl _
  | congCmap _ ih       => simp only [erM, erT]; exact ih
  | strNat f g          => simp only [erM, erT]; exact idSwap _
  | strUnit b           => simp only [erM, erT]; exact .idl _
  | strEta a b          => simp only [erM, erT]; exact .trans (.congComp (.tensId _ _) (.refl _)) (.idl _)
  | strAssoc a b c =>
      simp only [erM, erT]
      exact .trans
        (.congComp (.refl _) (.trans (.congComp (.tensId _ _) (.refl _)) (.idl _)))
        (.trans (.idr _) (.symm (.idl _)))
  | strMu a b =>
      simp only [erM, erT]
      exact .trans (.trans (.congComp (.tensId _ _) (.refl _)) (.idl _))
        (.symm (.trans (.idl _) (.idl _)))


/-! ## Purity, and the retraction

The only place a transport is needed.  `PureT` and `PureM` say a type and a
term use no `◯`; erasure fixes both, and `MEqP.ofHEq` moves an equation
along the resulting type identifications. -/

inductive PureT : Ty B → Prop where
  | base (b : B) : PureT (.base b)
  | unit : PureT (.unit : Ty B)
  | tensor {a b : Ty B} : PureT a → PureT b → PureT (.tensor a b)

theorem erT_pure {a : Ty B} (h : PureT a) : erT a = a := by
  induction h with
  | base b => rfl
  | unit => rfl
  | tensor _ _ i1 i2 => simp only [erT, i1, i2]

/-- A term that uses no `◯` former. -/
inductive PureM {S : Sig B} : {a b : Ty B} → Mor S a b → Prop where
  | box {a b} (f : S.Box a b) : PureT a → PureT b → PureM (Mor.box f)
  | id {a} : PureT a → PureM (Mor.id (S := S) a)
  | comp {a b c} {f : Mor S a b} {g : Mor S b c} : PureM f → PureM g → PureM (.comp f g)
  | tens {a b c d} {f : Mor S a b} {g : Mor S c d} : PureM f → PureM g → PureM (.tens f g)
  | swap {a b} : PureT a → PureT b → PureM (Mor.swap (S := S) a b)
  | assoc {a b c} : PureT a → PureT b → PureT c → PureM (Mor.assoc (S := S) a b c)
  | assoc' {a b c} : PureT a → PureT b → PureT c → PureM (Mor.assoc' (S := S) a b c)
  | lunit {a} : PureT a → PureM (Mor.lunit (S := S) a)
  | lunit' {a} : PureT a → PureM (Mor.lunit' (S := S) a)
  | runit {a} : PureT a → PureM (Mor.runit (S := S) a)
  | runit' {a} : PureT a → PureM (Mor.runit' (S := S) a)
  | copy {a} : PureT a → PureM (Mor.copy (S := S) a)
  | del {a} : PureT a → PureM (Mor.del (S := S) a)

/-- A pure term sits at pure types. -/
theorem PureM.types {a b : Ty B} {f : Mor S a b} (h : PureM f) : PureT a ∧ PureT b := by
  induction h with
  | box _ ha hb => exact ⟨ha, hb⟩
  | id ha => exact ⟨ha, ha⟩
  | comp _ _ i1 i2 => exact ⟨i1.1, i2.2⟩
  | tens _ _ i1 i2 => exact ⟨.tensor i1.1 i2.1, .tensor i1.2 i2.2⟩
  | swap ha hb => exact ⟨.tensor ha hb, .tensor hb ha⟩
  | assoc ha hb hc => exact ⟨.tensor (.tensor ha hb) hc, .tensor ha (.tensor hb hc)⟩
  | assoc' ha hb hc => exact ⟨.tensor ha (.tensor hb hc), .tensor (.tensor ha hb) hc⟩
  | lunit ha => exact ⟨.tensor .unit ha, ha⟩
  | lunit' ha => exact ⟨ha, .tensor .unit ha⟩
  | runit ha => exact ⟨.tensor ha .unit, ha⟩
  | runit' ha => exact ⟨ha, .tensor ha .unit⟩
  | copy ha => exact ⟨ha, .tensor ha ha⟩
  | del ha => exact ⟨ha, .unit⟩

private theorem comp_heq {a a' b b' c c' : Ty B} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : Mor S a b} {f' : Mor S a' b'} {g : Mor S b c} {g' : Mor S b' c'}
    (hf : HEq f f') (hg : HEq g g') : HEq (Mor.comp f g) (Mor.comp f' g') := by
  subst ha; subst hb; subst hc; cases hf; cases hg; rfl

private theorem tens_heq {a a' b b' c c' d d' : Ty B}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : Mor S a b} {f' : Mor S a' b'} {g : Mor S c d} {g' : Mor S c' d'}
    (hf : HEq f f') (hg : HEq g g') : HEq (Mor.tens f g) (Mor.tens f' g') := by
  subst ha; subst hb; subst hc; subst hd; cases hf; cases hg; rfl

private theorem swap_heq {a a' b b' : Ty B} (ha : a = a') (hb : b = b') :
    HEq (Mor.swap (S := S) a b) (Mor.swap (S := S) a' b') := by
  subst ha; subst hb; rfl

private theorem assoc_heq {a a' b b' c c' : Ty B} (ha : a = a') (hb : b = b') (hc : c = c') :
    HEq (Mor.assoc (S := S) a b c) (Mor.assoc (S := S) a' b' c') := by
  subst ha; subst hb; subst hc; rfl

private theorem assoc'_heq {a a' b b' c c' : Ty B} (ha : a = a') (hb : b = b') (hc : c = c') :
    HEq (Mor.assoc' (S := S) a b c) (Mor.assoc' (S := S) a' b' c') := by
  subst ha; subst hb; subst hc; rfl

private theorem lunit_heq {a a' : Ty B} (ha : a = a') :
    HEq (Mor.lunit (S := S) a) (Mor.lunit (S := S) a') := by subst ha; rfl
private theorem lunit'_heq {a a' : Ty B} (ha : a = a') :
    HEq (Mor.lunit' (S := S) a) (Mor.lunit' (S := S) a') := by subst ha; rfl
private theorem runit_heq {a a' : Ty B} (ha : a = a') :
    HEq (Mor.runit (S := S) a) (Mor.runit (S := S) a') := by subst ha; rfl
private theorem runit'_heq {a a' : Ty B} (ha : a = a') :
    HEq (Mor.runit' (S := S) a) (Mor.runit' (S := S) a') := by subst ha; rfl
private theorem copy_heq {a a' : Ty B} (ha : a = a') :
    HEq (Mor.copy (S := S) a) (Mor.copy (S := S) a') := by subst ha; rfl
private theorem del_heq {a a' : Ty B} (ha : a = a') :
    HEq (Mor.del (S := S) a) (Mor.del (S := S) a') := by subst ha; rfl

/-- Erasure fixes a pure term. -/
theorem erase_pure (eb : {x y : Ty B} → S.Box x y → Mor S (erT x) (erT y))
    (heb : ∀ {x y : Ty B} (f : S.Box x y), PureT x → PureT y → HEq (eb f) (Mor.box f)) :
    ∀ {a b : Ty B} {f : Mor S a b}, PureM f → HEq (erM eb f) f := by
  intro a b f h
  induction h with
  | box f ha hb => exact heb f ha hb
  | @id a ha => simp only [erM]; rw [erT_pure ha]
  | @comp a b c f g hf hg i1 i2 =>
      exact comp_heq (erT_pure hf.types.1) (erT_pure hf.types.2) (erT_pure hg.types.2) i1 i2
  | @tens a b c d f g hf hg i1 i2 =>
      exact tens_heq (erT_pure hf.types.1) (erT_pure hf.types.2)
        (erT_pure hg.types.1) (erT_pure hg.types.2) i1 i2
  | @swap a b ha hb => exact swap_heq (erT_pure ha) (erT_pure hb)
  | @assoc a b c ha hb hc => exact assoc_heq (erT_pure ha) (erT_pure hb) (erT_pure hc)
  | @assoc' a b c ha hb hc => exact assoc'_heq (erT_pure ha) (erT_pure hb) (erT_pure hc)
  | @lunit a ha => exact lunit_heq (erT_pure ha)
  | @lunit' a ha => exact lunit'_heq (erT_pure ha)
  | @runit a ha => exact runit_heq (erT_pure ha)
  | @runit' a ha => exact runit'_heq (erT_pure ha)
  | @copy a ha => exact copy_heq (erT_pure ha)
  | @del a ha => exact del_heq (erT_pure ha)

/-- Move an equation of the fragment along type identifications. -/
private theorem MEqP.ofHEq {a b a' b' : Ty B} (ha : a = a') (hb : b = b')
    {f g : Mor S a b} {f' g' : Mor S a' b'} (hf : HEq f f') (hg : HEq g g')
    (h : MEqP f g) : MEqP f' g' := by
  subst ha; subst hb; cases hf; cases hg; exact h

/-- **CONSERVATIVITY.**  An equation between `◯`-free terms that the full
    theory proves, the `◯`-free fragment already proves.  `◯` is a freely
    added INDEPENDENT monad: it lets you say new things, and it does not
    let you prove old ones. -/
theorem modal_conservative (eb : {x y : Ty B} → S.Box x y → Mor S (erT x) (erT y))
    (heb : ∀ {x y : Ty B} (f : S.Box x y), PureT x → PureT y → HEq (eb f) (Mor.box f))
    {a b : Ty B} {f g : Mor S a b}
    (hf : PureM f) (hg : PureM g) (h : MEq f g) : MEqP f g :=
  MEqP.ofHEq (erT_pure hf.types.1) (erT_pure hf.types.2)
    (erase_pure eb heb hf) (erase_pure eb heb hg) (erase_sound eb h)

/-- A signature with no primitives.  (`Locus.Independence` has the same
    thing, but importing it here would pull in the model layer.) -/
def noSig (B : Type) : Sig B := { Box := fun _ _ => Empty }

/-- At the empty signature the hypothesis on boxes is vacuous: there is
    nothing to say about primitives because there are none.  This is the
    structural fragment, where coherence lives, and where "does `◯` prove
    new equations" is a real question. -/
theorem modal_conservative_empty {a b : Ty B} {f g : Mor (noSig B) a b}
    (hf : PureM f) (hg : PureM g) (h : MEq f g) : MEqP f g :=
  modal_conservative (fun bx => Empty.elim bx) (fun bx _ _ => Empty.elim bx) hf hg h

/-- Not vacuous: there are pure terms, and the fragment proves things about
    them.  `swap` twice is the identity, with no `◯` anywhere. -/
example {B : Type} (x : B) :
    MEqP (S := noSig B)
      (Mor.comp (Mor.swap (.base x) (.base x)) (Mor.swap (.base x) (.base x)))
      (Mor.id (.tensor (.base x) (.base x))) :=
  modal_conservative_empty
    (.comp (.swap (.base x) (.base x)) (.swap (.base x) (.base x)))
    (.id (.tensor (.base x) (.base x)))
    (.swapswap _ _)

/-! ## Why a fragment, and not a hypothesis

The natural question is whether the lax-logic repository's conservativity
proof already did this without a second calculus.  It does not define one, and
that is worth being exact about, because two different results live there.

`LaxLogic/Obligation/Conservativity.lean` is conservativity **over Lean's
own logic**, for the `postponing theorem` metaprogramming: the lax
connectives there are ordinary Lean definitions and the rules ordinary
theorems, so nothing is added to the logic and the certificate is an axiom
audit.  No second calculus, correctly — a definitional extension needs no
conservativity proof.  But `LaxLogic/Obligation/Modality.lean` says in
terms that Fairtlough–Mendler–Cheng's Theorem 1, conservativity of the
modality itself, is *"not addressed: a meta-theoretical result about a
different base logic, deliberately left for later work."*

The closest real precedent is `FRJ/Erase.lean` and `FRJ/Minimal.lean`, and
there the technique is exactly the one asked about: `erase` collapses `◯`,
`noCirc` is a Boolean predicate on the EXISTING syntax, and the `◯`-free
results are the same `Provable` under a hypothesis `hcf` quantified over
the goal's SUBFORMULA CLOSURE.  No second calculus.

**That works there because the calculus has the subformula property.**  A
circ-free goal forces every formula in every derivation to be circ-free,
so a hypothesis on the endpoints reaches the whole derivation.

`MEq` has no such property.  It has `trans`, which is a cut: a derivation
between two terms may route through any third term at the same type, and
`◯`-using terms at `◯`-free types exist — `detour` below is one.  A
hypothesis on the endpoints says nothing about the middle, so the `◯`-free
fragment has to be a fragment.

If `MEq` ever gets a cut-elimination result — `trans` admissible — the
hypothesis route opens and `MEqP` becomes unnecessary.  That is the precise
condition, and it is not met today. -/

/-- A `◯`-USING term at `◯`-free types: raise the constraint, then discard
    it.  `del` is what lets a `◯` be entered and left, since `◯a ⟶ a` is
    not definable.  This is the detour a hypothesis on the endpoints would
    not see. -/
def detour (a : Ty B) : Mor S a .unit := .comp (.eta a) (.del (.circ a))

theorem detour_not_pure {a : Ty B} : ¬ PureM (detour (S := S) a) := by
  intro h; cases h with | comp hf _ => cases hf

end Locus
