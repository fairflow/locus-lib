/-
  locus — WHICH monad `◯` is, as a parameter.

  THE PROBLEM.  `Frame` and `BFrame` do not have a modality in them; they
  have a MONOID in them, and `◯` is wired to the writer built from it:

      den M ◯a  =  M.W × den M a
      η         =  fun x => (wone, x)
      μ         =  fun p => (wmul p.1 p.2.1, p.2.2)

  So every model in this development is a writer model, every countermodel
  is a writer countermodel, and "◯ is a freely added independent monad" is
  a claim about a calculus whose only semantics is one particular monad.
  That is not enough for a programming language.  Cost, state, partiality,
  nondeterminism and continuations are all things a `◯` region should be
  able to MEAN, and none of them is a writer.

  WHAT REPLACES IT.  `LaxMonad`: a functor on `Type` with unit,
  multiplication and strength, carrying exactly the laws the soundness proof
  consumes and no others (naturality of the unit and multiplication is not
  among them, so every strong monad on `Type` is one, not conversely).  The list was not
  chosen; it was READ OFF.  Each field below is named for the `BMEq`
  constructor that needs it, and a law is here only because a case of
  `soundB` stopped being `rfl` without it.  Eleven laws, eleven modal
  equations:

      map_id, map_comp        cmapId, cmapComp
      mu_eta_l, mu_eta_r      muEtaL, muEtaR
      mu_assoc                muAssoc
      str_nat, str_unit       strNat, strUnit
      str_assoc, str_eta      strAssoc, strEta
      str_mu                  strMu

  The writer is then ONE LINE (`writer`), and the frames take a `LaxMonad`
  where they used to take a monoid.

  WHAT THIS BUYS BEYOND GENERALITY.  Independence results become readable
  as statements about monads rather than about one model.  `Commutative`
  below is Kock's condition, and `comm_not_derivable` in
  `Locus/Independence.lean` says `MEq` does not force it.  With a supply of
  monads that is no longer a bare non-derivability: `reader` and `identity`
  satisfy it, `state`, `cont`, `nondet` and the free `writer` refute it, so
  the calculus sits strictly between.  Same for what a `◯` region can say:
  `identity` makes it transparent, and `trivial_of_circ_idempotent` says
  the calculus may not assume that.

  NOT DONE HERE.  Nothing yet makes `◯` a monad whose laws hold only up to
  REACTION rather than up to equality — `Locus/Modal.lean`'s merge rule is
  the one instance of that idea and it remains writer-shaped.  A graded
  family `◯_m` indexed by a monoid, which is what `Locus/Steps.lean`'s
  cost readings and the semiring-graded coeffect literature want, is the
  natural next parameter and is not here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

/-! ## The interface

A strong monad on `Type`, in the elementwise form the model uses.  `map`,
`eta`, `mu` and `str` are exactly the four clauses of `beval` that mention
the modality, so an instance of this structure is precisely a reading of
`◯`. -/

structure LaxMonad where
  T   : Type → Type
  map : {X Y : Type} → (X → Y) → T X → T Y
  eta : {X : Type} → X → T X
  mu  : {X : Type} → T (T X) → T X
  str : {X Y : Type} → X × T Y → T (X × Y)
  /- functoriality — `cmapId`, `cmapComp` -/
  map_id   : ∀ {X : Type} (t : T X), map (fun x => x) t = t
  map_comp : ∀ {X Y Z : Type} (f : X → Y) (g : Y → Z) (t : T X),
      map (fun x => g (f x)) t = map g (map f t)
  /- the monad laws — `muEtaL`, `muEtaR`, `muAssoc` -/
  mu_eta_l : ∀ {X : Type} (t : T X), mu (eta t) = t
  mu_eta_r : ∀ {X : Type} (t : T X), mu (map eta t) = t
  mu_assoc : ∀ {X : Type} (t : T (T (T X))), mu (mu t) = mu (map mu t)
  /- the strength laws — `strNat`, `strUnit`, `strAssoc`, `strEta`, `strMu` -/
  str_nat : ∀ {X X' Y Y' : Type} (f : X → X') (g : Y → Y') (p : X × T Y),
      str (f p.1, map g p.2) = map (fun q => (f q.1, g q.2)) (str p)
  str_unit : ∀ {Y : Type} (p : PUnit × T Y),
      map (fun q => q.2) (str p) = p.2
  str_assoc : ∀ {X Y Z : Type} (p : (X × Y) × T Z),
      str (p.1.1, str (p.1.2, p.2)) = map (fun q => (q.1.1, (q.1.2, q.2))) (str p)
  str_eta : ∀ {X Y : Type} (p : X × Y), str (p.1, eta p.2) = eta p
  str_mu : ∀ {X Y : Type} (p : X × T (T Y)),
      str (p.1, mu p.2) = mu (map str (str p))

namespace LaxMonad

variable (M : LaxMonad)

/-! ### The strength is forced

A `LaxMonad` does not get to choose its strength.  `str_nat` and
`str_unit` between them pin it to the canonical one for a cartesian base,
and the derivation is three lines.  This matters for `Locus/Term.lean`:
without it, a `bind` elaborated through `str` would not obviously agree
with the Kleisli `bind` an interpreter writes, and "monad-general" would
be a claim about syntax with no semantic force. -/

theorem str_eq {X Y : Type} (x : X) (u : M.T Y) :
    M.str (x, u) = M.map (fun y => (x, y)) u := by
  have h : M.str (x, M.map (fun y => y) u)
      = M.map (fun q => (x, q.2)) (M.str ((PUnit.unit, u) : PUnit × M.T Y)) :=
    M.str_nat (fun _ => x) (fun y => y) (PUnit.unit, u)
  rw [M.map_id] at h
  refine h.trans ?_
  refine (M.map_comp (fun q : PUnit × Y => q.2) (fun y => (x, y))
    (M.str ((PUnit.unit, u) : PUnit × M.T Y))).trans ?_
  exact congrArg (M.map (fun y => (x, y))) (M.str_unit ((PUnit.unit, u) : PUnit × M.T Y))

/-- In particular the second component survives, which is the half a
    reader of the laws would check first. -/
theorem map_snd_str {X Y : Type} (x : X) (u : M.T Y) :
    M.map (fun q => q.2) (M.str (x, u)) = u := by
  rw [str_eq]
  exact (M.map_comp (fun y => (x, y)) (fun q : X × Y => q.2) u).symm.trans (M.map_id u)

/-- Kleisli extension, for stating Kock's condition. -/
def bind {X Y : Type} (t : M.T X) (f : X → M.T Y) : M.T Y := M.mu (M.map f t)

/-- Pair two effects, the LEFT one first. -/
def dblL {X Y : Type} (p : M.T X × M.T Y) : M.T (X × Y) :=
  M.bind p.1 (fun x => M.str (x, p.2))

/-- Pair two effects, the RIGHT one first. -/
def dblR {X Y : Type} (p : M.T X × M.T Y) : M.T (X × Y) :=
  M.bind p.2 (fun y => M.map (fun x => (x, y)) p.1)

/-- **Kock commutativity**: the order in which two independent effects are
    performed does not matter.  `Locus/Independence.lean` shows `MEq` does
    not prove this; the instances below show it is not refutable either. -/
def Commutative : Prop := ∀ {X Y : Type} (p : M.T X × M.T Y), M.dblL p = M.dblR p

/-- `◯` is TRANSPARENT in `M` when its unit is invertible in the strongest
    sense — the modality carries nothing.  `identity` is the only instance
    below with this property, and `trivial_of_circ_idempotent` is why the
    calculus may not assume it. -/
def Transparent : Prop := ∀ {X : Type} (t : M.T X), ∃ x : X, t = M.eta x

end LaxMonad

/-! ## Instances

Seven readings of `◯`.  Only the first is what the development had. -/

/-! ### Writer — a constraint accumulated

The incumbent.  `◯a` is "an `a` together with the constraint under which
it was obtained", and `μ` is the monoid multiplication: this is the
reading of lax logic's `◯A = ∃c. c ⊃ A` that the whole development has
been using. -/

def writer (W : Type) (one : W) (mul : W → W → W)
    (hl : ∀ w, mul one w = w) (hr : ∀ w, mul w one = w)
    (ha : ∀ u v w, mul (mul u v) w = mul u (mul v w)) : LaxMonad where
  T   := fun X => W × X
  map := fun f t => (t.1, f t.2)
  eta := fun x => (one, x)
  mu  := fun t => (mul t.1 t.2.1, t.2.2)
  str := fun p => (p.2.1, (p.1, p.2.2))
  map_id   := fun _ => rfl
  map_comp := fun _ _ _ => rfl
  mu_eta_l := fun t => by show (mul one t.1, t.2) = t; rw [hl]
  mu_eta_r := fun t => by show (mul t.1 one, t.2) = t; rw [hr]
  mu_assoc := fun t => by
    show (mul (mul t.1 t.2.1) t.2.2.1, t.2.2.2) = (mul t.1 (mul t.2.1 t.2.2.1), t.2.2.2)
    rw [ha]
  str_nat   := fun _ _ _ => rfl
  str_unit  := fun _ => rfl
  str_assoc := fun _ => rfl
  str_eta   := fun _ => rfl
  str_mu    := fun _ => rfl

/-! ### Identity — the modality says nothing

`◯a = a`.  Useful precisely because it is degenerate: it is the model in
which a `◯` boundary is a comment. -/

def identity : LaxMonad where
  T   := fun X => X
  map := fun f t => f t
  eta := fun x => x
  mu  := fun t => t
  str := fun p => p
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl
  mu_eta_l := fun _ => rfl
  mu_eta_r := fun _ => rfl
  mu_assoc := fun _ => rfl
  str_nat := fun _ _ _ => rfl
  str_unit := fun _ => rfl
  str_assoc := fun _ => rfl
  str_eta := fun _ => rfl
  str_mu := fun _ => rfl

/-! ### Reader — a constraint SUPPLIED rather than recorded

`◯a = E → a`.  The other half of lax logic's reading: `◯A` as "`A`, given
the ambient constraint".  Note that the development's `Locus/Coreader.lean`
argues the context belongs in a COMONAD; this is the monad that pairs with
it, and having both nameable is the point of the parameter. -/

def reader (E : Type) : LaxMonad where
  T   := fun X => E → X
  map := fun f t => fun e => f (t e)
  eta := fun x => fun _ => x
  mu  := fun t => fun e => t e e
  str := fun p => fun e => (p.1, p.2 e)
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl
  mu_eta_l := fun _ => rfl
  mu_eta_r := fun _ => rfl
  mu_assoc := fun _ => rfl
  str_nat := fun _ _ _ => rfl
  str_unit := fun _ => rfl
  str_assoc := fun _ => rfl
  str_eta := fun _ => rfl
  str_mu := fun _ => rfl

/-! ### State — the one a real language needs

`◯a = S → S × a`.  Not a writer: the constraint is read as well as
written, so the region's effect depends on what earlier regions did. -/

def state (S : Type) : LaxMonad where
  T   := fun X => S → S × X
  map := fun f t => fun s => ((t s).1, f (t s).2)
  eta := fun x => fun s => (s, x)
  mu  := fun t => fun s => (t s).2 (t s).1
  str := fun p => fun s => ((p.2 s).1, (p.1, (p.2 s).2))
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl
  mu_eta_l := fun _ => rfl
  mu_eta_r := fun _ => rfl
  mu_assoc := fun _ => rfl
  str_nat := fun _ _ _ => rfl
  str_unit := fun _ => rfl
  str_assoc := fun _ => rfl
  str_eta := fun _ => rfl
  str_mu := fun _ => rfl

/-! ### Partiality — the region may fail to hold at all

`◯a = Option a`.  The constraint reading here is the honest one for a
LAX system: `◯A` asserts `A` under a constraint that may be unsatisfiable,
and then there is nothing to hand back. -/

def partial' : LaxMonad where
  T   := Option
  map := fun f t => t.map f
  eta := some
  mu  := fun t => match t with | none => none | some u => u
  str := fun p => match p.2 with | none => none | some y => some (p.1, y)
  map_id := fun t => by cases t <;> rfl
  map_comp := fun _ _ t => by cases t <;> rfl
  mu_eta_l := fun _ => rfl
  mu_eta_r := fun t => by cases t <;> rfl
  mu_assoc := fun t => by
    cases t with
    | none => rfl
    | some u => cases u <;> rfl
  str_nat := fun _ _ p => by cases p.2 <;> simp [Option.map]
  str_unit := fun p => by cases p.2 <;> simp [Option.map]
  str_assoc := fun p => by cases p.2 <;> simp [Option.map]
  str_eta := fun _ => rfl
  str_mu := fun p => by
    cases h : p.2 with
    | none => simp [Option.map]
    | some u => cases u <;> simp [Option.map]

/-! ### Nondeterminism — the region holds in several ways

`◯a = List a`, not a set: the ORDER of the alternatives is kept, which is
what makes this a genuine refutation of commutativity rather than a
bookkeeping artefact. -/

/-- Flatten, defined here rather than imported, so the induction lemmas
    below are local and the file keeps its no-dependency property. -/
def lflat {X : Type} : List (List X) → List X
  | []      => []
  | t :: ts => t ++ lflat ts

theorem lmap_id {X : Type} (t : List X) : t.map (fun x => x) = t := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [List.map, ih]

theorem lmap_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) (t : List X) :
    t.map (fun x => g (f x)) = (t.map f).map g := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [List.map, ih]

theorem lflat_append {X : Type} (a b : List (List X)) :
    lflat (a ++ b) = lflat a ++ lflat b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp [lflat, ih, List.append_assoc]

theorem lmap_append {X Y : Type} (f : X → Y) (a b : List X) :
    (a ++ b).map f = a.map f ++ b.map f := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [List.map, ih]

theorem lflat_map_eta {X : Type} (t : List X) : lflat (t.map (fun x => [x])) = t := by
  induction t with
  | nil => rfl
  | cons x xs ih => simp [List.map, lflat, ih]

theorem lflat_lflat {X : Type} (t : List (List (List X))) :
    lflat (lflat t) = lflat (t.map lflat) := by
  induction t with
  | nil => rfl
  | cons u us ih => simp [lflat, List.map, lflat_append, ih]

def nondet : LaxMonad where
  T   := List
  map := fun f t => t.map f
  eta := fun x => [x]
  mu  := lflat
  str := fun p => p.2.map (fun y => (p.1, y))
  map_id := lmap_id
  map_comp := fun f g t => lmap_comp f g t
  mu_eta_l := fun t => by simp [lflat]
  mu_eta_r := lflat_map_eta
  mu_assoc := lflat_lflat
  str_nat := fun f g p => by
    show (p.2.map g).map _ = (p.2.map _).map _
    rw [← lmap_comp, ← lmap_comp]
  str_unit := fun p => by
    show (p.2.map (fun y => (p.1, y))).map (fun q => q.2) = p.2
    rw [← lmap_comp]; exact lmap_id p.2
  str_assoc := fun p => by
    show (p.2.map _).map _ = (p.2.map _).map _
    rw [← lmap_comp, ← lmap_comp]
  str_eta := fun _ => rfl
  str_mu := fun p => by
    show (lflat p.2).map (fun y => (p.1, y))
        = lflat ((p.2.map (fun u => (p.1, u))).map (fun q => q.2.map (fun y => (q.1, y))))
    rw [← lmap_comp]
    induction p.2 with
    | nil => rfl
    | cons u us ih => simp [lflat, List.map, ih]

/-! ### Continuations — the region is a context that will be handed a value

`◯a = (a → R) → R`.  The extreme case: nothing is carried alongside at
all, and the modality is a change of control.  It satisfies every law and
refutes commutativity, which is the cleanest demonstration that the
interface is not secretly asking for a writer. -/

def cont (R : Type) : LaxMonad where
  T   := fun X => (X → R) → R
  map := fun f t => fun k => t (fun x => k (f x))
  eta := fun x => fun k => k x
  mu  := fun t => fun k => t (fun h => h k)
  str := fun p => fun k => p.2 (fun y => k (p.1, y))
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl
  mu_eta_l := fun _ => rfl
  mu_eta_r := fun _ => rfl
  mu_assoc := fun _ => rfl
  str_nat := fun _ _ _ => rfl
  str_unit := fun _ => rfl
  str_assoc := fun _ => rfl
  str_eta := fun _ => rfl
  str_mu := fun _ => rfl

/-! ## The instances are genuinely different

Without this section `LaxMonad` would be a generalisation with nothing to
show for it.  Kock's commutativity separates the seven, and that is the
same equation `Locus/Independence.lean` proves `MEq` does not derive.  Put
together: the calculus neither proves nor refutes it, and a model may go
either way — which is what "independent" is supposed to mean. -/

/-- The writer is commutative exactly as far as its monoid is. -/
theorem writer_commutative (W : Type) (one : W) (mul : W → W → W) (hl hr ha)
    (hc : ∀ u v, mul u v = mul v u) :
    (writer W one mul hl hr ha).Commutative := by
  intro X Y p
  show (mul p.1.1 p.2.1, (p.1.2, p.2.2)) = (mul p.2.1 p.1.1, (p.1.2, p.2.2))
  rw [hc]

theorem identity_commutative : identity.Commutative := fun _ => rfl

theorem reader_commutative (E : Type) : (reader E).Commutative := fun _ => rfl

theorem partial_commutative : partial'.Commutative := by
  intro X Y p
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> rfl

/-- **State is not.**  Increment then double, against double then
    increment: `(1+1)*2 = 4` and `1*2+1 = 3`. -/
theorem state_not_commutative : ¬ (state Nat).Commutative := by
  intro h
  have e := h (X := PUnit) (Y := PUnit)
      ((fun s => (s + 1, PUnit.unit)), (fun s => (s * 2, PUnit.unit)))
  exact absurd (congrArg (fun f => (f 1).1) e) (by decide)

/-- **Nor is nondeterminism**, because the alternatives are a list: the two
    orders enumerate the same pairs in different sequences. -/
theorem nondet_not_commutative : ¬ nondet.Commutative := by
  intro h
  have e : ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Nat × Nat))
         = [(0, 0), (1, 0), (0, 1), (1, 1)] := h (X := Nat) (Y := Nat) ([0, 1], [0, 1])
  exact absurd e (by decide)

/-- **Nor are continuations.**  With answers in `List ℕ`, the two orders
    emit `[1,2]` and `[2,1]`. -/
theorem cont_not_commutative : ¬ (cont (List Nat)).Commutative := by
  intro h
  have e := h (X := PUnit) (Y := PUnit)
      ((fun k => 1 :: k PUnit.unit), (fun k => 2 :: k PUnit.unit))
  exact absurd (congrArg (fun f => f (fun _ => ([] : List Nat))) e) (by decide)

/-- **Nor is the free writer** — which is `merge_records_order` in
    `Locus/Modal.lean` seen from the model side: the dynamics records the
    order because the monoid does. -/
theorem freeWriter_not_commutative :
    ¬ (writer (List Nat) [] (fun a b => a ++ b)
        (fun _ => rfl) List.append_nil List.append_assoc).Commutative := by
  intro h
  exact absurd (congrArg Prod.fst
    (h (X := PUnit) (Y := PUnit) ((([1], PUnit.unit)), (([2], PUnit.unit))))) (by decide)

/-- **Commutativity is a choice the calculus leaves open**, and now that is
    two models rather than one non-derivability proof. -/
theorem commutativity_is_a_choice :
    (reader Bool).Commutative ∧ ¬ (state Nat).Commutative :=
  ⟨reader_commutative Bool, state_not_commutative⟩

/-! ### A property no writer model can refute

The sharpest justification for the parameter.  `str : X × ◯Y ⟶ ◯(X ⊗ Y)`
is INJECTIVE in every writer model — it is `(x, (w, y)) ↦ (w, (x, y))`, a
relabelling — so as long as `◯` was the writer, "`str` is monic" could not
be refuted by any model the development could build.  It is not derivable
either, and `partial'` says so: `str` throws away the `X` when the
modality carries nothing to pair it with. -/

/-- `str` is injective. -/
def StrMonic (M : LaxMonad) : Prop :=
  ∀ {X Y : Type} (p q : X × M.T Y), M.str p = M.str q → p = q

theorem writer_strMonic (W : Type) (one : W) (mul : W → W → W) (hl hr ha) :
    StrMonic (writer W one mul hl hr ha) := by
  intro X Y p q h
  obtain ⟨x, w, y⟩ := p
  obtain ⟨x', w', y'⟩ := q
  have h1 : w = w' := congrArg Prod.fst h
  have h2 : x = x' := congrArg (fun r => r.2.1) h
  have h3 : y = y' := congrArg (fun r => r.2.2) h
  rw [h1, h2, h3]

/-- **Partiality refutes it.**  `str (x, none) = none` whatever `x` is, so
    the two arguments `(true, none)` and `(false, none)` are identified. -/
theorem partial_not_strMonic : ¬ StrMonic partial' := by
  intro h
  have e : ((true, none) : Bool × Option PUnit) = (false, none) := h _ _ rfl
  exact absurd (congrArg Prod.fst e) (by decide)

/-- **So the generalisation is not cosmetic.**  Every writer validates
    `str`-monicity; a non-writer refutes it.  Before `LaxMonad` this was a
    property of `◯` the semantics could not discuss, because there was no
    model in which it could fail. -/
theorem strMonic_needs_a_non_writer :
    (∀ (W : Type) (one : W) (mul : W → W → W) hl hr ha,
        StrMonic (writer W one mul hl hr ha))
      ∧ ¬ StrMonic partial' :=
  ⟨writer_strMonic, partial_not_strMonic⟩

/-- `identity` makes a `◯` boundary a comment. -/
theorem identity_transparent : identity.Transparent := fun t => ⟨t, rfl⟩

/-- Nothing else does, once the modality has room to carry something: the
    free writer's `[1]` is not anyone's `η`. -/
theorem freeWriter_not_transparent :
    ¬ (writer (List Nat) [] (fun a b => a ++ b)
        (fun _ => rfl) List.append_nil List.append_assoc).Transparent := by
  intro h
  obtain ⟨x, hx⟩ := h (X := PUnit) ([1], PUnit.unit)
  have e : ([1] : List Nat) = [] := congrArg Prod.fst hx
  exact absurd e (by decide)

end Locus
