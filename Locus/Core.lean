/-
  locus — core syntax sketch: the free symmetric monoidal category over a
  signature, with the lax modality as a region former.

  STATUS: **CHECKED**, 2026-09-19, Lean 4.33.0 (commit d8b1897).  Compiles
  clean, no errors, no `sorry`, and it carries no `import` line — only
  Lean's implicit `Init`.  No Mathlib, no dependencies; `lake build` from
  the repo root is the whole build.

  The gate was watched failing before being trusted.  Replacing `Mor.str`'s
  type with `Mor S (a ⊗ ◯b) (a ⊗ ◯b)` is rejected:

      Type mismatch: Mor.str a b has type Mor ?m (a ⊗ ◯b) ◯(a ⊗ b)
                     but is expected to have type Mor S (a ⊗ ◯b) (a ⊗ ◯b)

  What that establishes is still modest, and worth stating exactly.  The
  design is COHERENT: the indexed family is well founded, both sides of
  interchange land on the same interface, and the modality's unit,
  multiplication, functorial action and strength are expressible at these
  types.  It establishes nothing about whether the design is RIGHT.  No
  theorem is proved here; `MEq` states two equations and proves neither.

  `autoImplicit` is off deliberately.  On, an unknown identifier becomes an
  implicitly bound variable of unknown type — a mechanism for turning a typo
  into a well-formed definition.  In a development whose characteristic
  hazard is something well-formed but not what was meant, that setting is a
  liability.  The file compiles without it; keep it that way.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

/-- Types.

    `tensor` and `unit` give the monoidal structure at the level of types
    rather than at the level of objects, which is what lets `circ` apply to
    a tensor.  (Listing objects and taking `⊗` to be append would strictify
    the monoidal structure and kill the coherence obligations, but then
    `◯(A ⊗ B)` is not expressible and the monad's monoidal structure map
    has nowhere to live.  Strictification is a decision still to be taken.)

    `circ` is the lax modality ◯: *holds up to a constraint left unstated*,
    read here as a zoom boundary with the detail suppressed. -/
inductive Ty (B : Type) where
  | base   : B → Ty B
  | unit   : Ty B
  | tensor : Ty B → Ty B → Ty B
  | circ   : Ty B → Ty B
  deriving DecidableEq

infixr:70 " ⊗ " => Ty.tensor
prefix:max "◯" => Ty.circ

/-- A signature is the set of primitive boxes, indexed by interface. -/
structure Sig (B : Type) where
  Box : Ty B → Ty B → Type

variable {B : Type}

/-- Morphisms.  The diagram reading: `comp` is vertical juxtaposition,
    `tens` horizontal, `id` a bare wire, `swap` a crossing, and `circ` a
    bubble drawn round a sub-diagram whose interior is not shown at this
    zoom level.

    Associators and unitors are explicit because the structure here is NOT
    strict; `Mac Lane` coherence says they may be suppressed, but that is a
    theorem to prove, not an assumption to help oneself to. -/
inductive Mor (S : Sig B) : Ty B → Ty B → Type where
  | box    {a b}     : S.Box a b → Mor S a b
  | id     (a)       : Mor S a a
  | comp   {a b c}   : Mor S a b → Mor S b c → Mor S a c
  | tens   {a b c d} : Mor S a b → Mor S c d → Mor S (a ⊗ c) (b ⊗ d)
  | swap   (a b)     : Mor S (a ⊗ b) (b ⊗ a)
  | assoc  (a b c)   : Mor S ((a ⊗ b) ⊗ c) (a ⊗ (b ⊗ c))
  | assoc' (a b c)   : Mor S (a ⊗ (b ⊗ c)) ((a ⊗ b) ⊗ c)
  | lunit  (a)       : Mor S (Ty.unit ⊗ a) a
  | lunit' (a)       : Mor S a (Ty.unit ⊗ a)
  | runit  (a)       : Mor S (a ⊗ Ty.unit) a
  | runit' (a)       : Mor S a (a ⊗ Ty.unit)
  /- the lax modality, as a strong monoidal monad -/
  | eta    (a)       : Mor S a ◯a
  | mu     (a)       : Mor S ◯◯a ◯a
  | cmap   {a b}     : Mor S a b → Mor S ◯a ◯b
  | str    (a b)     : Mor S (a ⊗ ◯b) ◯(a ⊗ b)
  /- **copy and discard.**  A wire that forks, and a wire that stops.

     NOT spiders.  A spider is a specific thing — the normal form of a
     SPECIAL FROBENIUS algebra, a node with m legs in and n legs out, in
     which only connectivity is recorded.  That needs the monoid half as
     well, which is exactly what is not here.  Iterating `copy` under
     coassociativity and cocommutativity gives the one-leg-in family and
     nothing else, so these diagrams are trees with a root, not spiders.
     That distinction is the whole point of `copy` and `del` here. -/
  | copy   (a)       : Mor S a (a ⊗ a)
  | del    (a)       : Mor S a Ty.unit

/-! ### Derived maps

`str` is the RIGHT strength: it absorbs a constraint sitting on the second
factor.  In a symmetric monoidal category the left one is not a separate
primitive — conjugating by the crossing gives it — so it is a definition,
not a constructor, and anything proved about `str` transports to it. -/

/-- Left strength, derived from the right one by conjugating with `swap`. -/
def strL {S : Sig B} (a b : Ty B) : Mor S (◯a ⊗ b) ◯(a ⊗ b) :=
  Mor.comp (Mor.swap ◯a b) (Mor.comp (Mor.str b a) (Mor.cmap (Mor.swap b a)))

/-- The middle-four interchange, `(a ⊗ b) ⊗ (c ⊗ d) ⟶ (a ⊗ c) ⊗ (b ⊗ d)`.
    Built from the associator and one crossing; it is the map that says how
    to regroup two pairs into two pairs the other way.  Needed to state that
    copying a pair is copying each component. -/
def mix {S : Sig B} (a b c d : Ty B) :
    Mor S ((a ⊗ b) ⊗ (c ⊗ d)) ((a ⊗ c) ⊗ (b ⊗ d)) :=
  Mor.comp (Mor.assoc a b (c ⊗ d))
    (Mor.comp (Mor.tens (Mor.id a) (Mor.assoc' b c d))
      (Mor.comp (Mor.tens (Mor.id a) (Mor.tens (Mor.swap b c) (Mor.id d)))
        (Mor.comp (Mor.tens (Mor.id a) (Mor.assoc c b d))
          (Mor.assoc' a c (b ⊗ d)))))

/-! With both strengths there are two routes from `◯a ⊗ b` — two sub-programs
side by side, each carrying its own constraint — to `◯(a ⊗ b)`, a single
constraint on the pair.  They differ only in which side is absorbed first.

This is the formal content of a question the design has to answer: when two
things happen SIMULTANEOUSLY and each raises a constraint, does the
combined constraint depend on an arbitrary choice of order?  If the two
routes agree, no; if they do not, every simultaneous composition carries a
sequencing decision that nothing in the notation records.

They are defined here and deliberately NOT equated in `MEq`.  See
`Locus/Independence.lean`. -/

/-- Absorb the LEFT factor's constraint first. -/
def dstL {S : Sig B} (a b : Ty B) : Mor S (◯a ⊗ ◯b) ◯(a ⊗ b) :=
  Mor.comp (strL a ◯b) (Mor.comp (Mor.cmap (Mor.str a b)) (Mor.mu (a ⊗ b)))

/-- Absorb the RIGHT factor's constraint first. -/
def dstR {S : Sig B} (a b : Ty B) : Mor S (◯a ⊗ ◯b) ◯(a ⊗ b) :=
  Mor.comp (Mor.str ◯a b) (Mor.comp (Mor.cmap (strL a b)) (Mor.mu (a ⊗ b)))

/-- Equality of morphisms, carried as an inductive relation rather than by
    quotienting — the technique proved out in `fairflow/lax-logic-in-lean`,
    and the one chosen here.  What is NOT
    stated is listed at the foot of this file, so that the denominator
    stays visible. -/
inductive MEq {S : Sig B} : {a b : Ty B} → Mor S a b → Mor S a b → Prop where
  /-- Interchange.  THE law of simultaneity: doing `f` then `h` beside
      doing `g` then `k` is the same as doing `f` beside `g`, then `h`
      beside `k`.  Note it is an EQUATION here, where Concurrent Kleene
      Algebra has only an inequation. -/
  | interchange {a b c d e f'}
      (p : Mor S a b) (q : Mor S b c) (r : Mor S d e) (s : Mor S e f') :
      MEq (Mor.tens (Mor.comp p q) (Mor.comp r s))
          (Mor.comp (Mor.tens p r) (Mor.tens q s))
  /-- Symmetry is an involution: two crossings undo each other. -/
  | swapswap (a b) :
      MEq (Mor.comp (Mor.swap a b) (Mor.swap b a)) (Mor.id (a ⊗ b))

  /- category laws -/
  | idl {a b} (f : Mor S a b) : MEq (Mor.comp (Mor.id a) f) f
  | idr {a b} (f : Mor S a b) : MEq (Mor.comp f (Mor.id b)) f
  | compAssoc {a b c d} (f : Mor S a b) (g : Mor S b c) (h : Mor S c d) :
      MEq (Mor.comp (Mor.comp f g) h) (Mor.comp f (Mor.comp g h))

  /- `⊗` is a functor: it preserves identities, and `interchange` above is
     the other half (it preserves composition). -/
  | tensId (a b) : MEq (Mor.tens (Mor.id a) (Mor.id b)) (Mor.id (a ⊗ b))

  /-- The symmetry is natural: sliding a crossing past a pair of morphisms
      swaps which side each acts on. -/
  | swapNat {a b c d} (f : Mor S a b) (g : Mor S c d) :
      MEq (Mor.comp (Mor.tens f g) (Mor.swap b d))
          (Mor.comp (Mor.swap a c) (Mor.tens g f))

  /- the associator and unitors are isomorphisms -/
  | assocIso (a b c) :
      MEq (Mor.comp (Mor.assoc a b c) (Mor.assoc' a b c)) (Mor.id ((a ⊗ b) ⊗ c))
  | assocIso' (a b c) :
      MEq (Mor.comp (Mor.assoc' a b c) (Mor.assoc a b c)) (Mor.id (a ⊗ (b ⊗ c)))
  | lunitIso (a) :
      MEq (Mor.comp (Mor.lunit a) (Mor.lunit' a)) (Mor.id (Ty.unit ⊗ a))
  | lunitIso' (a) :
      MEq (Mor.comp (Mor.lunit' a) (Mor.lunit a)) (Mor.id a)
  | runitIso (a) :
      MEq (Mor.comp (Mor.runit a) (Mor.runit' a)) (Mor.id (a ⊗ Ty.unit))
  | runitIso' (a) :
      MEq (Mor.comp (Mor.runit' a) (Mor.runit a)) (Mor.id a)

  /-- Mac Lane's pentagon: the two ways of reassociating four objects
      agree. -/
  | pentagon (a b c d) :
      MEq (Mor.comp (Mor.assoc (a ⊗ b) c d) (Mor.assoc a b (c ⊗ d)))
          (Mor.comp (Mor.comp (Mor.tens (Mor.assoc a b c) (Mor.id d))
                              (Mor.assoc a (b ⊗ c) d))
                    (Mor.tens (Mor.id a) (Mor.assoc b c d)))

  /-- Mac Lane's triangle: the unit is coherent with the associator. -/
  | triangle (a b) :
      MEq (Mor.comp (Mor.assoc a Ty.unit b) (Mor.tens (Mor.id a) (Mor.lunit b)))
          (Mor.tens (Mor.runit a) (Mor.id b))

  /- the modality is a monad.  `cmap` is functorial; `eta` is its unit and
     `mu` its multiplication, subject to the two unit laws and
     associativity. -/
  | cmapId (a) : MEq (Mor.cmap (Mor.id a)) (Mor.id ◯a)
  | cmapComp {a b c} (f : Mor S a b) (g : Mor S b c) :
      MEq (Mor.cmap (Mor.comp f g)) (Mor.comp (Mor.cmap f) (Mor.cmap g))
  | muEtaL (a) : MEq (Mor.comp (Mor.eta ◯a) (Mor.mu a)) (Mor.id ◯a)
  | muEtaR (a) : MEq (Mor.comp (Mor.cmap (Mor.eta a)) (Mor.mu a)) (Mor.id ◯a)
  | muAssoc (a) :
      MEq (Mor.comp (Mor.mu ◯a) (Mor.mu a))
          (Mor.comp (Mor.cmap (Mor.mu a)) (Mor.mu a))

  /- **Coherence of the symmetry with the associator.**  The hexagon.  With
     `swapswap` it is what makes the category SYMMETRIC rather than merely
     braided: in a braided category the two hexagons are independent and
     crossings remember over from under.  Here they do not, which is the
     precise sense in which two simultaneous things have no order. -/
  | hexagon (a b c) :
      MEq (Mor.comp (Mor.assoc a b c)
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
      MEq (Mor.comp (Mor.tens (Mor.tens f g) h) (Mor.assoc a' b' c'))
          (Mor.comp (Mor.assoc a b c) (Mor.tens f (Mor.tens g h)))
  | lunitNat {a b} (f : Mor S a b) :
      MEq (Mor.comp (Mor.tens (Mor.id Ty.unit) f) (Mor.lunit b))
          (Mor.comp (Mor.lunit a) f)
  | runitNat {a b} (f : Mor S a b) :
      MEq (Mor.comp (Mor.tens f (Mor.id Ty.unit)) (Mor.runit b))
          (Mor.comp (Mor.runit a) f)

  /- **The strength laws.**  `str : a ⊗ ◯b ⟶ ◯(a ⊗ b)` is what lets a
     constraint raised inside one factor be seen by the pair.  Without
     these five laws it is an arbitrary family of maps of the right type.
     With them, and with naturality of `η` and `μ`, which is NOT among the
     laws here, `◯` would be a strong monad in Kock's sense (Archiv der
     Mathematik 23, 1972), the structure Moggi's semantics of effects
     needs in order to evaluate a term under a context at all. -/
  | strNat {a a' b b'} (f : Mor S a a') (g : Mor S b b') :
      MEq (Mor.comp (Mor.tens f (Mor.cmap g)) (Mor.str a' b'))
          (Mor.comp (Mor.str a b) (Mor.cmap (Mor.tens f g)))
  /-- Strength over the unit is the unitor: nothing to carry, nothing
      carried. -/
  | strUnit (b) :
      MEq (Mor.comp (Mor.str Ty.unit b) (Mor.cmap (Mor.lunit b)))
          (Mor.lunit ◯b)
  /-- Strength is compatible with reassociation: absorbing a constraint
      into a pair and then regrouping is absorbing it into the regrouped
      pair. -/
  | strAssoc (a b c) :
      MEq (Mor.comp (Mor.assoc a b ◯c)
                    (Mor.comp (Mor.tens (Mor.id a) (Mor.str b c))
                              (Mor.str a (b ⊗ c))))
          (Mor.comp (Mor.str (a ⊗ b) c) (Mor.cmap (Mor.assoc a b c)))
  /-- Strength over a trivially-constrained factor is trivial. -/
  | strEta (a b) :
      MEq (Mor.comp (Mor.tens (Mor.id a) (Mor.eta b)) (Mor.str a b))
          (Mor.eta (a ⊗ b))
  /-- Strength commutes with collapsing two layers of constraint. -/
  | strMu (a b) :
      MEq (Mor.comp (Mor.tens (Mor.id a) (Mor.mu b)) (Mor.str a b))
          (Mor.comp (Mor.str a ◯b)
                    (Mor.comp (Mor.cmap (Mor.str a b)) (Mor.mu (a ⊗ b))))

  /- **The comonoid laws.**  `copy` and `del` make every object a
     COCOMMUTATIVE COMONOID: forking a wire and then stopping one prong
     is doing nothing; forking twice associates; and the two prongs are
     interchangeable.

     Stating these and stopping is a deliberate position.  Fox's theorem
     (1976) says a symmetric monoidal category is CARTESIAN exactly when
     every object carries such a comonoid uniformly AND every morphism is
     a comonoid homomorphism.  That last clause — naturality of `copy` —
     is the one not stated here, and the omission is the whole design
     content: see the foot of this file. -/
  | copyDelL (a) :
      MEq (Mor.comp (Mor.copy a)
                    (Mor.comp (Mor.tens (Mor.del a) (Mor.id a)) (Mor.lunit a)))
          (Mor.id a)
  | copyDelR (a) :
      MEq (Mor.comp (Mor.copy a)
                    (Mor.comp (Mor.tens (Mor.id a) (Mor.del a)) (Mor.runit a)))
          (Mor.id a)
  /-- Coassociativity: forking then forking the left prong is forking then
      forking the right one, up to reassociation. -/
  | copyAssoc (a) :
      MEq (Mor.comp (Mor.copy a)
                    (Mor.comp (Mor.tens (Mor.copy a) (Mor.id a))
                              (Mor.assoc a a a)))
          (Mor.comp (Mor.copy a) (Mor.tens (Mor.id a) (Mor.copy a)))
  /-- Cocommutativity: the two prongs of a fork are interchangeable.  This
      is what makes a locus a locus and not a pair of distinct positions —
      the second reference to a referent is not a different thing from the
      first. -/
  | copyComm (a) :
      MEq (Mor.comp (Mor.copy a) (Mor.swap a a)) (Mor.copy a)

  /- **Uniformity.**  The comonoid on a compound is built from the comonoids
     on its parts, and the one on `I` is trivial.  Without these clauses
     each object carries an unrelated comonoid and `copy` says nothing about
     structure; with them there is ONE copying discipline, which is Fox's
     "uniform". -/
  | copyTens (a b) {m : Mor S ((a ⊗ a) ⊗ (b ⊗ b)) ((a ⊗ b) ⊗ (a ⊗ b))}
      (hm : m = mix a a b b) :
      MEq (Mor.copy (a ⊗ b))
          (Mor.comp (Mor.tens (Mor.copy a) (Mor.copy b)) m)
  | delTens (a b) :
      MEq (Mor.del (a ⊗ b))
          (Mor.comp (Mor.tens (Mor.del a) (Mor.del b)) (Mor.lunit Ty.unit))
  | copyUnit : MEq (Mor.copy (B := B) (S := S) Ty.unit) (Mor.lunit' Ty.unit)
  | delUnit  : MEq (Mor.del (B := B) (S := S) Ty.unit) (Mor.id Ty.unit)

  /- **Equivalence and congruence.**  Without these `MEq` is a flat list of
     axiom instances, not an equality: `MEq f f` is not derivable, `MEq f g`
     does not give `MEq g f`, and nothing can be rewritten inside a
     composition.  A presentation missing them cannot be the equality of a
     category. -/
  | refl {a b} (f : Mor S a b) : MEq f f
  | symm {a b} {f g : Mor S a b} : MEq f g → MEq g f
  | trans {a b} {f g h : Mor S a b} : MEq f g → MEq g h → MEq f h
  | congComp {a b c} {f f' : Mor S a b} {g g' : Mor S b c} :
      MEq f f' → MEq g g' → MEq (Mor.comp f g) (Mor.comp f' g')
  | congTens {a b c d} {f f' : Mor S a b} {g g' : Mor S c d} :
      MEq f f' → MEq g g' → MEq (Mor.tens f g) (Mor.tens f' g')
  | congCmap {a b} {f f' : Mor S a b} :
      MEq f f' → MEq (Mor.cmap f) (Mor.cmap f')

/-
  NOT STATED, so that the denominator stays visible.

  * **Commutativity**, `MEq (dstL a b) (dstR a b)`.  This is Kock's
    condition, and its absence is a decision rather than an oversight:
    `Locus/Independence.lean` shows it is NOT derivable from what is here,
    by a countermodel.  Whether independent effects commute (true
    concurrency) or are interleaved hangs on it.

  * **Naturality of `copy` and `del`**, i.e. that every morphism is a
    comonoid homomorphism.  NOT stated, and this is the single most
    consequential omission in the file.

    By Fox's theorem stating it would make the category cartesian, `⊗` the
    categorical product, and every program freely duplicable and
    discardable.  That is true of pure VALUES and false of the things this
    language is about: duplicating a sub-program that raises a constraint
    duplicates the constraint, and discarding one discards its obligation
    silently.  A locus is established once and referred to many times —
    which is `copy` on the wire, not `copy` on the computation.

    Withholding naturality is what keeps those two apart.  It leaves the
    category a copy-discard category rather than a cartesian one, and
    leaves room for the distinction between a morphism that may be
    duplicated and one that may not.

    This is no longer only a stated intention.  `Locus/Independence.lean`
    REFUTES both naturality laws as consequences of `MEq`, in the
    relational model of `Locus/RelModel.lean`: `copy` fails for a relation
    with too many outputs, `del` for one with too few.  `not_cartesian` is
    the certificate that this category is a copy-discard category and not a
    cartesian one.

  * **Costrength**, `◯(a ⊗ b) ⟶ a ⊗ ◯b`.  Absent on purpose, and the
    absence is load-bearing rather than stylistic: with it and `del`,
    `◯a ⟶ a` becomes definable and the constraint evaporates.  `discharge`
    in `Locus/Independence.lean` exhibits the term.  `str` lets a wire come
    INTO a scope; nothing takes one out, which is what makes the modality
    lax.

  * **`box` is opaque.**  Nothing is said about the primitives, and nothing
    should be until there are some.  Note there is no congruence rule for
    `box` either, and none is needed: `box` takes an element of `S.Box`,
    not a morphism, so there is no sub-derivation to rewrite under.

  * The second hexagon.  Derivable from `hexagon` and `swapswap` in any
    symmetric monoidal category; not yet derived here, so OPEN as a
    mechanised fact even though it is textbook as a mathematical one.

  * Naturality of `assoc'`, `lunit'` and `runit'`.  Each follows from the
    naturality of its partner and the iso laws.  Same status: textbook,
    not yet mechanised.

  `MEq` is a presentation under construction, not a complete axiomatisation,
  and the list above is the part of the gap that is known.
-/

/-! ### Notation (scoped: `open Locus`) -/

/-- `f ≡ g`: equality of morphisms (`MEq`). -/
scoped infix:50 " ≡ " => MEq

/-- `f ≫ g`: `f`, then `g` (`Mor.comp`, diagrammatic order). -/
scoped infixl:80 " ≫ " => Mor.comp

/-- Print `Mor.tens f g` as `f ⊗ g`, with the symbol of `Ty.tensor`. -/
@[scoped app_unexpander Mor.tens]
def unexpandTens : Lean.PrettyPrinter.Unexpander
  | `($_ $f $g) => `($f ⊗ $g)
  | _ => throw ()

end Locus
