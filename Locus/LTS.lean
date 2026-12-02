/-
  locus — labelled transitions, and bisimilarity.

  `Locus/Reaction.lean` gave reduction: a term steps to a term.  That is
  enough to run a program and not enough to compare two.  For comparison you
  need to know what a term does *when put somewhere*, which is what a
  labelled transition system records.

  THE LABELS ARE CONTEXTS, following Leifer and Milner's design for
  reactive systems: `p --F--> q` means that in context `F`, the term `p`
  reacts to `q`.  A `Ctx S a b c d` is a term with a hole of type `a ⟶ b`
  producing one of type `c ⟶ d`, and `plug` fills it.  Every reaction is a
  transition at the empty context, so reduction is the silent fragment.

  WHAT IS PROVED.

  * `plug_after` — contexts compose, and plugging respects that.  This is
    the lemma the whole file turns on.
  * `bisim_refl`, `bisim_symm`, `bisim_trans` — bisimilarity is an
    equivalence.
  * **`bisim_cong`** — bisimilarity is a CONGRUENCE.  Bisimilar terms stay
    bisimilar in any context, which is the property that makes a behavioural
    equivalence usable for reasoning: you may replace a component by an
    equivalent one without re-examining the whole.
  * `trans_sound` — with equational rules, a transition preserves
    denotation.

  AND THE HONEST LIMIT, because the congruence result is cheaper than it
  looks.  Here EVERY context is a label.  Congruence then follows almost by
  construction — the proof is exactly `plug_after`, repackaging a transition
  of `G[p]` as a transition of `p` at the composed context — and the price
  is that the LTS is far too fine to compute with.  Milner's point in
  introducing relative pushouts was to cut the labels down to MINIMAL ones,
  so the derived bisimilarity is both a congruence and tractable.  That
  machinery is not here, and the congruence proved below should be read as
  the easy half of what an RPO construction would give.

  Getting the easy half first is still worth having: it fixes the
  definitions, and it means an RPO construction later has a statement to
  refine rather than to invent.
-/
import Locus.Reaction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

open scoped BTy

variable {C B : Type}

/-- A context: a term with a hole of type `a ⟶ b`, producing `c ⟶ d`. -/
inductive Ctx {C B : Type} (S : BSig C B) (a b : BTy C B) : BTy C B → BTy C B → Type where
  | hole : Ctx S a b a b
  | precomp  {c d e : BTy C B} (f : BMor S e c) : Ctx S a b c d → Ctx S a b e d
  | postcomp {c d e : BTy C B} (g : BMor S d e) : Ctx S a b c d → Ctx S a b c e
  | tensL {c d e f' : BTy C B} (g : BMor S e f') :
      Ctx S a b c d → Ctx S a b (.tensor e c) (.tensor f' d)
  | tensR {c d e f' : BTy C B} (g : BMor S e f') :
      Ctx S a b c d → Ctx S a b (.tensor c e) (.tensor d f')
  | ctrl (k : C) {c d : BTy C B} : Ctx S a b c d → Ctx S a b (.ctrl k c) (.ctrl k d)
  | cmap {c d : BTy C B} : Ctx S a b c d → Ctx S a b (.circ c) (.circ d)

variable {S : BSig C B} {a b : BTy C B}

def plug : {c d : BTy C B} → Ctx S a b c d → BMor S a b → BMor S c d
  | _, _, .hole,        p => p
  | _, _, .precomp f K,  p => .comp f (plug K p)
  | _, _, .postcomp g K, p => .comp (plug K p) g
  | _, _, .tensL g K,    p => .tens g (plug K p)
  | _, _, .tensR g K,    p => .tens (plug K p) g
  | _, _, .ctrl k K,     p => .cmapC k (plug K p)
  | _, _, .cmap K,       p => .cmap (plug K p)

/-- Context composition: `G` inside `F`. -/
def after {c d : BTy C B} (G : Ctx S a b c d) :
    {e f : BTy C B} → Ctx S c d e f → Ctx S a b e f
  | _, _, .hole          => G
  | _, _, .precomp f K   => .precomp f (after G K)
  | _, _, .postcomp g K  => .postcomp g (after G K)
  | _, _, .tensL g K     => .tensL g (after G K)
  | _, _, .tensR g K     => .tensR g (after G K)
  | _, _, .ctrl k K      => .ctrl k (after G K)
  | _, _, .cmap K        => .cmap (after G K)

theorem plug_after {c d : BTy C B} (G : Ctx S a b c d) :
    ∀ {e f : BTy C B} (F : Ctx S c d e f) (p : BMor S a b),
      plug (after G F) p = plug F (plug G p)
  | _, _, .hole,        _ => rfl
  | _, _, .precomp f K,  p => by simp only [after, plug, plug_after G K p]
  | _, _, .postcomp g K, p => by simp only [after, plug, plug_after G K p]
  | _, _, .tensL g K,    p => by simp only [after, plug, plug_after G K p]
  | _, _, .tensR g K,    p => by simp only [after, plug, plug_after G K p]
  | _, _, .ctrl k K,     p => by simp only [after, plug, plug_after G K p]
  | _, _, .cmap K,       p => by simp only [after, plug, plug_after G K p]

/-! ### The bridge: this reaction relation IS the contextual one

Milner defines reaction in a bigraphical reactive system contextually: `a`
reacts to `a'` when `a = C[r]` and `a' = C[r']` for a rule `r → r'` and an
ACTIVE context `C`.  `Reacts` in `Locus/Reaction.lean` is instead an
inductive closure over the term formers, because that is what one can induct
on.  Those are supposed to be the same relation, and until this section
nobody had checked.

Checking found a real discrepancy.  `Reacts` has a `cmap` case — reduction
goes under `◯` — and `Ctx` had no constructor for a `◯`-context, so the two
formulations could not have agreed.  `Ctx.cmap` is added above.  Whether
reduction SHOULD go under `◯` is a separate question, still open; the point
here is that the syntactic closure and the contextual definition now say
the same thing, so the transitions are the theory's and not an artefact of
this file. -/

/-- A context is ACTIVE when every control on the path to its hole is.
    This is Milner's activity condition, read off the spine. -/
def ActiveC (act : C → Prop) : {c d : BTy C B} → Ctx S a b c d → Prop
  | _, _, .hole         => True
  | _, _, .precomp _ K  => ActiveC act K
  | _, _, .postcomp _ K => ActiveC act K
  | _, _, .tensL _ K    => ActiveC act K
  | _, _, .tensR _ K    => ActiveC act K
  | _, _, .cmap K       => ActiveC act K
  | _, _, .ctrl k K     => act k ∧ ActiveC act K

variable (R : RuleSet S) (act : C → Prop)

/-- **The two definitions of reaction agree.**  Left to right: the inductive
    closure builds an active context.  Right to left: an active context
    unwinds into the closure. -/
theorem reacts_iff_context {c d : BTy C B} (f g : BMor S c d) :
    Reacts R act f g ↔
      ∃ (x y : BTy C B) (K : Ctx S x y c d) (r r' : BMor S x y),
        ActiveC act K ∧ R.Rule r r' ∧ f = plug K r ∧ g = plug K r' := by
  constructor
  · intro h
    induction h with
    | @rule x y r r' hr => exact ⟨x, y, .hole, r, r', trivial, hr, rfl, rfl⟩
    | compL g _ ih =>
        obtain ⟨x, y, K, r, r', hA, hr, rfl, rfl⟩ := ih
        exact ⟨x, y, .postcomp g K, r, r', hA, hr, rfl, rfl⟩
    | compR f _ ih =>
        obtain ⟨x, y, K, r, r', hA, hr, rfl, rfl⟩ := ih
        exact ⟨x, y, .precomp f K, r, r', hA, hr, rfl, rfl⟩
    | tensL g _ ih =>
        obtain ⟨x, y, K, r, r', hA, hr, rfl, rfl⟩ := ih
        exact ⟨x, y, .tensR g K, r, r', hA, hr, rfl, rfl⟩
    | tensR f _ ih =>
        obtain ⟨x, y, K, r, r', hA, hr, rfl, rfl⟩ := ih
        exact ⟨x, y, .tensL f K, r, r', hA, hr, rfl, rfl⟩
    | cmap _ ih =>
        obtain ⟨x, y, K, r, r', hA, hr, rfl, rfl⟩ := ih
        exact ⟨x, y, .cmap K, r, r', hA, hr, rfl, rfl⟩
    | @ctrl k _ _ _ _ hact _ ih =>
        obtain ⟨x, y, K, r, r', hA, hr, rfl, rfl⟩ := ih
        exact ⟨x, y, .ctrl k K, r, r', ⟨hact, hA⟩, hr, rfl, rfl⟩
  · rintro ⟨x, y, K, r, r', hA, hr, rfl, rfl⟩

    induction K with
    | hole => exact .rule hr
    | precomp f K ih => exact .compR f (ih hA)
    | postcomp g K ih => exact .compL g (ih hA)
    | tensL g K ih => exact .tensR g (ih hA)
    | tensR g K ih => exact .tensL g (ih hA)
    | cmap K ih => exact .cmap (ih hA)
    | ctrl k K ih => exact .ctrl k hA.1 (ih hA.2)



/-- `p --F--> q`: in context `F`, the term `p` reacts to `q`. -/
def Trans (p : BMor S a b) {c d : BTy C B} (F : Ctx S a b c d) (q : BMor S c d) : Prop :=
  Reacts R act (plug F p) q

/-- `p ─[F]→ q`: the transition in context `F`, the rules and activity left
    implicit. -/
scoped notation:50 p:51 " ─[" F "]→ " q:51 => Trans _ _ p F q

@[scoped app_unexpander Trans]
def unexpandTrans : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $_ $p $F $q) => `($p ─[$F]→ $q)
  | _ => throw ()

/-- Every reaction is a transition at the empty context. -/
theorem trans_of_reacts {p q : BMor S a b} (h : Reacts R act p q) :
    Trans R act p Ctx.hole q := h

def BRel (S : BSig C B) := (a b : BTy C B) → BMor S a b → BMor S a b → Prop

def IsBisim (Rel : BRel S) : Prop :=
  ∀ (x y : BTy C B) (p q : BMor S x y), Rel x y p q →
    (∀ (c d : BTy C B) (F : Ctx S x y c d) (p' : BMor S c d), Trans R act p F p' →
        ∃ q', Trans R act q F q' ∧ Rel c d p' q') ∧
    (∀ (c d : BTy C B) (F : Ctx S x y c d) (q' : BMor S c d), Trans R act q F q' →
        ∃ p', Trans R act p F p' ∧ Rel c d p' q')

def Bisim (p q : BMor S a b) : Prop :=
  ∃ Rel : BRel S, IsBisim R act Rel ∧ Rel a b p q

/-- `p ∼ q`: bisimilarity, the rules and activity left implicit. -/
scoped notation:50 p:51 " ∼ " q:51 => Bisim _ _ p q

@[scoped app_unexpander Bisim]
def unexpandBisim : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $_ $p $q) => `($p ∼ $q)
  | _ => throw ()

theorem bisim_refl (p : BMor S a b) : Bisim R act p p :=
  ⟨fun _ _ x y => x = y, by
     intro x y p q h
     subst h
     exact ⟨fun _ _ _ p' hp => ⟨p', hp, rfl⟩, fun _ _ _ q' hq => ⟨q', hq, rfl⟩⟩, rfl⟩

theorem bisim_symm {p q : BMor S a b} (h : Bisim R act p q) : Bisim R act q p := by
  obtain ⟨Rel, hB, hpq⟩ := h
  refine ⟨fun x y u v => Rel x y v u, ?_, hpq⟩
  intro x y u v huv
  obtain ⟨f1, f2⟩ := hB x y v u huv
  exact ⟨f2, f1⟩


theorem bisim_trans {p q r : BMor S a b} (h1 : Bisim R act p q) (h2 : Bisim R act q r) :
    Bisim R act p r := by
  obtain ⟨Rel1, hB1, h1'⟩ := h1
  obtain ⟨Rel2, hB2, h2'⟩ := h2
  refine ⟨fun x y u v => ∃ w, Rel1 x y u w ∧ Rel2 x y w v, ?_, ⟨q, h1', h2'⟩⟩
  intro x y u v huv
  obtain ⟨w, hw1, hw2⟩ := huv
  obtain ⟨f1, b1⟩ := hB1 x y u w hw1
  obtain ⟨f2, b2⟩ := hB2 x y w v hw2
  constructor
  · intro c d F u' hu
    obtain ⟨w', hw', hr1⟩ := f1 c d F u' hu
    obtain ⟨v', hv', hr2⟩ := f2 c d F w' hw'
    exact ⟨v', hv', w', hr1, hr2⟩
  · intro c d F v' hv
    obtain ⟨w', hw', hr2⟩ := b2 c d F v' hv
    obtain ⟨u', hu', hr1⟩ := b1 c d F w' hw'
    exact ⟨u', hu', w', hr1, hr2⟩

/-- A transition preserves denotation when the rules are equations: the
    label is a context, and the step happens inside it. -/
theorem trans_sound {M : BFrame C B} (I : BInterp S M)
    (hR : ∀ {x y : BTy C B} {f g : BMor S x y}, R.Rule f g → BMEq f g)
    {p : BMor S a b} {c d : BTy C B} {F : Ctx S a b c d} {q : BMor S c d}
    (h : Trans R act p F q) : beval I (plug F p) = beval I q :=
  reacts_sound I hR h

/-- **Contextual bisimilarity is a congruence.** -/
theorem bisim_cong {c d : BTy C B} (G : Ctx S a b c d) {p q : BMor S a b}
    (h : Bisim R act p q) : Bisim R act (plug G p) (plug G q) := by
  obtain ⟨Rel, hB, hpq⟩ := h
  refine ⟨fun x y u v => ∃ (a₀ b₀ : BTy C B) (K : Ctx S a₀ b₀ x y) (p₀ q₀ : BMor S a₀ b₀),
            Rel a₀ b₀ p₀ q₀ ∧ u = plug K p₀ ∧ v = plug K q₀, ?_, ?_⟩
  · intro x y u v huv
    obtain ⟨a₀, b₀, K, p₀, q₀, hr, hu, hv⟩ := huv
    subst hu; subst hv
    obtain ⟨fwd, bwd⟩ := hB a₀ b₀ p₀ q₀ hr
    constructor
    · intro e f F u' ht
      have ht' : Trans R act p₀ (after K F) u' := by
        show Reacts R act (plug (after K F) p₀) u'
        rw [plug_after]; exact ht
      obtain ⟨v', hv', hrel⟩ := fwd e f (after K F) u' ht'
      refine ⟨v', ?_, e, f, Ctx.hole, u', v', hrel, rfl, rfl⟩
      show Reacts R act (plug F (plug K q₀)) v'
      rw [← plug_after]; exact hv'
    · intro e f F v' ht
      have ht' : Trans R act q₀ (after K F) v' := by
        show Reacts R act (plug (after K F) q₀) v'
        rw [plug_after]; exact ht
      obtain ⟨u', hu', hrel⟩ := bwd e f (after K F) v' ht'
      refine ⟨u', ?_, e, f, Ctx.hole, u', v', hrel, rfl, rfl⟩
      show Reacts R act (plug F (plug K p₀)) u'
      rw [← plug_after]; exact hu'
  · exact ⟨a, b, G, p, q, hpq, rfl, rfl⟩


/-! ### Contexts as the constraint the modality carries

An observation worth following: the label on a transition is a context, and
this project reads `◯` as carrying a context.  If those are the same thing,
the two halves of the development are one.

They can be made the same thing, and below is the construction rather than
the analogy.  Contexts compose (`after`), composition is associative
(`after_assoc`) with `hole` as a unit (`after_hole`), so the ENDO-CONTEXTS
at a fixed interface form a monoid — which is exactly what a `BFrame`'s `W`
must be.  `ctxFrame` instantiates the writer model with it, so `◯A` denotes
a value together with the context that was needed to obtain it.

`ctx_not_comm` is the consequence, and it is not the comfortable one.
Contexts do not commute, so under this reading `◯` is non-commutative and
the ORDER in which contexts were entered is observable.  That is the
interleaving answer to the Kock question (do independent effects
commute?), not the true-concurrency one.  A reading that decides an open
question is more useful than one that flatters it, whichever way it
decides.

In the literature this is graded-monad and coeffect territory, and that
connection is also the route out of the cost problem. -/

theorem after_hole : ∀ {c d : BTy C B} (F : Ctx S a b c d),
    after (Ctx.hole (S := S) (a := a) (b := b)) F = F
  | _, _, .hole         => rfl
  | _, _, .precomp f K  => by simp only [after, after_hole K]
  | _, _, .postcomp g K => by simp only [after, after_hole K]
  | _, _, .tensL g K    => by simp only [after, after_hole K]
  | _, _, .tensR g K    => by simp only [after, after_hole K]
  | _, _, .ctrl k K     => by simp only [after, after_hole K]
  | _, _, .cmap K       => by simp only [after, after_hole K]

theorem after_assoc {c d e f : BTy C B} (G : Ctx S a b c d) (H : Ctx S c d e f) :
    ∀ {g h : BTy C B} (F : Ctx S e f g h), after (after G H) F = after G (after H F)
  | _, _, .hole         => rfl
  | _, _, .precomp p K  => by simp only [after, after_assoc G H K]
  | _, _, .postcomp p K => by simp only [after, after_assoc G H K]
  | _, _, .tensL p K    => by simp only [after, after_assoc G H K]
  | _, _, .tensR p K    => by simp only [after, after_assoc G H K]
  | _, _, .ctrl k K     => by simp only [after, after_assoc G H K]
  | _, _, .cmap K       => by simp only [after, after_assoc G H K]

/-- Endo-contexts at a fixed interface: a hole of type `a₀ ⟶ b₀` yielding
    a term of type `a₀ ⟶ b₀`.  These are what compose into a MONOID. -/
abbrev Endo (S : BSig C B) (a₀ b₀ : BTy C B) := Ctx S a₀ b₀ a₀ b₀

def endoComp {a₀ b₀ : BTy C B} (u v : Endo S a₀ b₀) : Endo S a₀ b₀ := after u v

theorem endoComp_id_l {a₀ b₀ : BTy C B} (w : Endo S a₀ b₀) :
    endoComp Ctx.hole w = w := after_hole w
theorem endoComp_id_r {a₀ b₀ : BTy C B} (w : Endo S a₀ b₀) :
    endoComp w Ctx.hole = w := rfl
theorem endoComp_assoc {a₀ b₀ : BTy C B} (u v w : Endo S a₀ b₀) :
    endoComp (endoComp u v) w = endoComp u (endoComp v w) := after_assoc u v w

/-- **The lax modality, carrying contexts.**  A frame whose constraint
    monoid is the endo-contexts at a chosen interface: `hole` is the empty
    constraint and context composition is accumulation.  `◯A` then denotes
    a value together with the context that was needed to get it. -/
def ctxFrame (S : BSig C B) (a₀ b₀ : BTy C B) : BFrame C B :=
  writerFrame (fun _ => PUnit) (fun _ => PUnit)
    (Endo S a₀ b₀) Ctx.hole endoComp endoComp_id_l endoComp_id_r endoComp_assoc

/-- Contexts do not commute, so this reading makes the ORDER in which
    contexts were entered observable. -/
theorem ctx_not_comm (T : BTy C B) (f g : BMor S T T) :
    after (Ctx.precomp f (Ctx.hole (S := S) (a := T) (b := T))) (Ctx.postcomp g Ctx.hole)
      ≠ after (Ctx.postcomp g (Ctx.hole (S := S) (a := T) (b := T))) (Ctx.precomp f Ctx.hole) := by
  simp only [after]
  exact fun h => by cases h


/-! ### There is no commutative core

`ctx_not_comm` exhibits two contexts that do not commute.  This is the
stronger statement: **nothing does**, bar the empty context.

The proof is one observation.  Composition recurses on its SECOND argument,
so `after u (postcomp g hole)` has head constructor `postcomp` whatever `u`
is, while `after (postcomp g hole) u` keeps `u`'s own head.  Different
heads, so they differ — unless `u` is `hole`.  When `u` is itself headed by
`postcomp`, test with `precomp` instead.

What this rules out and what it does not.  It rules out a non-trivial
CENTRE: there is no sub-monoid of well-behaved contexts that commute with
everything, so no commutative core to retreat to.  It does not rule out a
commutative QUOTIENT — an abelianisation always exists — but with a trivial
centre such a quotient is identifying a great deal, and what it would be
identifying is the nesting, which is the information the place layer exists
to carry.  Conjecture, not result.

The consequence is a fork (taken up in `Locus/Coreader.lean`): the
simultaneity bet wants order unobservable, and this reading makes it
observable.  They cannot both stand. -/

/-- **The centre of the context monoid is trivial.**  Only the empty
    context commutes with everything, so there is no non-trivial
    commutative core to retreat to. -/
theorem centre_trivial (T : BTy C B) (u : Endo S T T)
    (h : ∀ v : Endo S T T, endoComp u v = endoComp v u) : u = Ctx.hole := by
  cases u with
  | hole => rfl
  | postcomp g K =>
      have := h (Ctx.precomp (BMor.id _) Ctx.hole)
      simp only [endoComp, after] at this
      cases this
  | precomp f K =>
      have := h (Ctx.postcomp (BMor.id _) Ctx.hole)
      simp only [endoComp, after] at this
      cases this
  | tensL g K =>
      have := h (Ctx.postcomp (BMor.id _) Ctx.hole)
      simp only [endoComp, after] at this
      cases this
  | tensR g K =>
      have := h (Ctx.postcomp (BMor.id _) Ctx.hole)
      simp only [endoComp, after] at this
      cases this
  | ctrl k K =>
      have := h (Ctx.postcomp (BMor.id _) Ctx.hole)
      simp only [endoComp, after] at this
      cases this
  | cmap K =>
      have := h (Ctx.postcomp (BMor.id _) Ctx.hole)
      simp only [endoComp, after] at this
      cases this

end Locus
