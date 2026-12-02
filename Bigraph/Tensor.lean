/-
  ROUND 1 PLAN — link-graph composition and the tensor products.

  Statements first, bodies `sorry`, per the campaign discipline: a plan is
  checkable only if it elaborates, and the statements are surfaced before
  any proof effort is spent on them.  **Every `sorry` below is an
  assertion.**  Any statement screening refutes is DELETED, not left
  sorried.

  Sources, all in [JM04]:

  * **Def 8.3** (link composition): `A₁◦A₀ : X₀→X₂` exists only if the
    node sets are disjoint and the edge sets are disjoint; it then has
    nodes `V₀⨄V₁`, edges `E₀⨄E₁`, controls `ctrl₀⨄ctrl₁`, and link map
    `(Id_{E₀} ⨄ link₁) ◦ (link₀ ⨄ Id_{P₁})`.

  * **Def 9.3** (tensor): on interfaces `⟨m,X⟩⊗⟨n,Y⟩ ≝ ⟨m+n, X⨄Y⟩`,
    **only for disjoint `X` and `Y`**; on bigraphs `Gᵢ : Iᵢ→Jᵢ`,
    `G₀⊗G₁ ≝ ⟨G₀ᴾ⊗G₁ᴾ, G₀ᴸ⊗G₁ᴸ⟩ : I₀⊗I₁ → J₀⊗J₁`, **only when both
    interface tensors exist and the node sets are disjoint**.

  * **§7**, on the place half: the tensor is made partial, defined only
    for disjoint node sets, so that `A⊗B` never identifies a node of `A`
    with a node of `B`.

  THE ASYMMETRY THIS ROUND IS ABOUT.  TR-580's tensor is partial for two
  different reasons and they do not survive equally.

  - **Node disjointness** is discharged by the representation, exactly as
    it was for composition: the node set of a tensor is `V₀ ⊕ V₁`.  So the
    PLACE tensor below is total.
  - **Name disjointness** is not, and cannot be.  In §8 the names of an
    interface are identified **by name, not by position**, and for that
    reason the tensor needs disjoint interfaces.
    Names are data the user chooses; two interfaces can genuinely collide.
    So the LINK tensor below takes disjointness proofs as arguments, and
    the partiality is real.

  That asymmetry is the sharpest thing the port has turned up so far, and
  it is worth stating plainly: **half of TR-580's partiality is an
  artefact of its representation and half of it is intrinsic.**  Only the
  second half has to be paid for.
-/
import Bigraph.Compose

namespace Bigraph

/-! ## Name sets: disjoint union

Needed for the interface half of Def 9.3. -/

namespace NameSet

variable {Name : Type}

/-- `X ⨄ Y`, defined when the two are disjoint — the interface half of
    Def 9.3.  The disjointness proof is what makes the result a set. -/
def dunion (X Y : NameSet Name) (h : Disjoint X Y) : NameSet Name where
  names := X.names ++ Y.names
  nodup := List.nodup_append.mpr
    ⟨X.nodup, Y.nodup, fun a ha b hb heq => h a ha (by rw [heq]; exact hb)⟩

/-- An element of either side is an element of the union. -/
def inlElt {X Y : NameSet Name} {h : Disjoint X Y} (x : X.Elt) : (dunion X Y h).Elt :=
  ⟨x.val, List.mem_append_left _ x.property⟩

/-- …and likewise on the right. -/
def inrElt {X Y : NameSet Name} {h : Disjoint X Y} (y : Y.Elt) : (dunion X Y h).Elt :=
  ⟨y.val, List.mem_append_right _ y.property⟩

/-- **The union splits.**  Every element of a disjoint union came from
    exactly one side — the eliminator the tensor's link map needs.

    **A type-theoretic obstacle, and its resolution.**  `List.mem_append`
    gives a `Prop`-valued disjunction, which cannot be eliminated into an
    arbitrary `Sort u` without choice.  The fix is not choice but
    `DecidableEq Name`, which is what *alphabetical* names have: names are
    drawn from an alphabet one can compare.  BiCoq's `NoDupList` is over an
    `eqType` for the same reason.  So decidability is supplied as a
    hypothesis and the split is computed, keeping the pin. -/
def elimElt [DecidableEq Name] {X Y : NameSet Name} {h : Disjoint X Y}
    {motive : Sort u} (l : X.Elt → motive) (r : Y.Elt → motive) :
    (dunion X Y h).Elt → motive := fun a =>
  if hx : a.val ∈ X.names then l ⟨a.val, hx⟩
  else r ⟨a.val, (List.mem_append.mp a.property).resolve_left hx⟩

end NameSet

/-! ## Ports of a composite node set

`P ≝ Σ_{v∈V} ar(ctrl(v))`, so when `V = V₀ ⊕ V₁` and the control map is
`ctrl₀ ⨄ ctrl₁`, the ports split as `P₀ ⊕ P₁`.  Both composition and
tensor need this, and it is the one place the dependent sum has to be
taken apart. -/

section Ports
variable {Ctrl : Type} {S : Sig Ctrl} {V₀ V₁ : Type}
  {c₀ : V₀ → Ctrl} {c₁ : V₁ → Ctrl}

/-- A port of the left factor is a port of the sum.

    Typechecks with no coercion: `Sum.elim c₀ c₁ (.inl v)` REDUCES to
    `c₀ v`, so `Fin (S.ar (c₀ v))` and `Fin (S.ar (Sum.elim c₀ c₁ (.inl v)))`
    are definitionally the same type.  This is the payoff of writing the
    control map of a composite as `Sum.elim` rather than as a case
    analysis. -/
def portInl : Port S V₀ c₀ → Port S (V₀ ⊕ V₁) (Sum.elim c₀ c₁)
  | ⟨v, i⟩ => ⟨.inl v, i⟩

/-- A port of the right factor is a port of the sum. -/
def portInr : Port S V₁ c₁ → Port S (V₀ ⊕ V₁) (Sum.elim c₀ c₁)
  | ⟨v, i⟩ => ⟨.inr v, i⟩

/-- **Ports of a sum split.**  The eliminator; `P = P₀ ⨄ P₁`.  No
    decidability needed here — unlike names, the node set's sum is
    structural. -/
def portElim {motive : Sort u}
    (l : Port S V₀ c₀ → motive) (r : Port S V₁ c₁ → motive) :
    Port S (V₀ ⊕ V₁) (Sum.elim c₀ c₁) → motive
  | ⟨.inl v, i⟩ => l ⟨v, i⟩
  | ⟨.inr v, i⟩ => r ⟨v, i⟩

end Ports

/-! ## Link-graph composition (Def 8.3) -/

namespace LinkGraph

variable {Ctrl Name : Type} {S : Sig Ctrl} {X Y Z : NameSet Name}

/-- `link = (Id_{E₀} ⨄ link₁) ◦ (link₀ ⨄ Id_{P₁})` (Def 8.3).

    Note the shape it shares with `PlaceGraph.compPrnt`: a point of the
    composite goes through `A₀` first, and an OUTER NAME of `A₀` — which is
    an INNER NAME of `A₁` — carries it on into `A₁`.  Names do for the link
    graph exactly what roots and sites do for the place graph. -/
def liftE1 {E₀ : Type} (A₁ : LinkGraph S Y Z) : A₁.E ⊕ Z.Elt → (E₀ ⊕ A₁.E) ⊕ Z.Elt
  | .inl e₁ => .inl (.inr e₁)
  | .inr z  => .inr z

/-- A link of `A₀` is a link of the composite — unless it is an OUTER NAME
    of `A₀`, in which case it is an inner name of `A₁` and the point
    carries on into `A₁`.  Exactly `PlaceGraph.liftL`, with names in the
    role of roots and sites. -/
def liftE0 {E₀ : Type} (A₁ : LinkGraph S Y Z) : E₀ ⊕ Y.Elt → (E₀ ⊕ A₁.E) ⊕ Z.Elt
  | .inl e₀ => .inl (.inl e₀)
  | .inr y  => liftE1 A₁ (A₁.link (.inl y))

def comp (A₁ : LinkGraph S Y Z) (A₀ : LinkGraph S X Y) : LinkGraph S X Z where
  V := A₀.V ⊕ A₁.V
  E := A₀.E ⊕ A₁.E
  finV := A₀.finV.sum A₁.finV
  finE := A₀.finE.sum A₁.finE
  ctrl := Sum.elim A₀.ctrl A₁.ctrl
  link := fun
    | .inl x => liftE0 A₁ (A₀.link (.inl x))
    | .inr p =>
        portElim (fun p₀ => liftE0 A₁ (A₀.link (.inr p₀)))
                 (fun p₁ => liftE1 A₁ (A₁.link (.inr p₁))) p

/-- `id_X ≝ (∅, ∅, ∅_K, Id_X) : X→X` (Def 8.3). -/
def id' (S : Sig Ctrl) (X : NameSet Name) : LinkGraph S X X where
  V := Empty
  E := Empty
  finV := PlaceGraph.emptyFin
  finE := PlaceGraph.emptyFin
  ctrl := fun v => v.elim
  link := fun
    | .inl x => .inr x
    | .inr ⟨v, _⟩ => v.elim

/-- An isomorphism of link graphs: bijections of BOTH node and edge sets,
    commuting with the control and link maps.  TR-580 tracks edge identity
    as well as node identity (footnote 5 to §8), so support equivalence
    has to move both. -/
structure Iso (A B : LinkGraph S X Y) where
  nodeTo   : A.V → B.V
  nodeFrom : B.V → A.V
  edgeTo   : A.E → B.E
  edgeFrom : B.E → A.E
  node_left  : ∀ v, nodeFrom (nodeTo v) = v
  node_right : ∀ v, nodeTo (nodeFrom v) = v
  edge_left  : ∀ e, edgeFrom (edgeTo e) = e
  edge_right : ∀ e, edgeTo (edgeFrom e) = e
  ctrl_eq    : ∀ v, B.ctrl (nodeTo v) = A.ctrl v

/-- **`id ◦ A ≅ A`**. -/
def compIdLeft (A : LinkGraph S X Y) : Iso (comp (id' S Y) A) A where
  nodeTo := Sum.elim id Empty.elim
  nodeFrom := .inl
  edgeTo := Sum.elim id Empty.elim
  edgeFrom := .inl
  node_left := by intro v; cases v with | inl _ => rfl | inr e => exact e.elim
  node_right := by intro _; rfl
  edge_left := by intro e; cases e with | inl _ => rfl | inr e => exact e.elim
  edge_right := by intro _; rfl
  ctrl_eq := by intro v; cases v with | inl _ => rfl | inr e => exact e.elim

/-- **`A ◦ id ≅ A`**. -/
def compIdRight (A : LinkGraph S X Y) : Iso (comp A (id' S X)) A where
  nodeTo := Sum.elim Empty.elim id
  nodeFrom := .inr
  edgeTo := Sum.elim Empty.elim id
  edgeFrom := .inr
  node_left := by intro v; cases v with | inl e => exact e.elim | inr _ => rfl
  node_right := by intro _; rfl
  edge_left := by intro e; cases e with | inl e => exact e.elim | inr _ => rfl
  edge_right := by intro _; rfl
  ctrl_eq := by intro v; cases v with | inl e => exact e.elim | inr _ => rfl

/-! ### Leanness is not preserved by composition

§8 remarks that idle edges are useless **but can arise from composition**.
TR-580 says it in a sentence; here it is a witness.

**How the witness was found, because the shape is the content.**  An edge
of `A₀` keeps its preimage in the composite — its points are still points.
An edge of `A₁` need not: if its only preimage was an INNER NAME of `A₁`,
that name is an OUTER NAME of `A₀` in the composite, and is a point only if
something of `A₀` links to it.  §8 also allows idle names, noting that
they are sometimes needed.  So: let `A₀` have an idle outer name,
and let `A₁` hang its only edge off that name. -/

/-- A signature with no controls at all; nothing here turns on controls. -/
def noCtrlSig : Sig Empty where
  ar := fun k => k.elim
  atomic := fun k => k.elim
  active := fun k => k.elim

/-- `Unit` is finite — the edge set of `A₁`. -/
def unitFin : Finite Unit where
  elems := [()]
  complete := by intro v; cases v; simp
  nodup := by simp
  decEq := inferInstance

/-- The empty name set, and the one-name set `{0}`. -/
def noNames : NameSet Nat := NameSet.empty
def oneName : NameSet Nat := ⟨[0], by simp⟩

/-- `A₀ : ∅ → {0}` — no nodes, no edges, and **an idle outer name**, which
    §8 explicitly permits. -/
def idleNameGraph : LinkGraph noCtrlSig noNames oneName where
  V := Empty
  E := Empty
  finV := PlaceGraph.emptyFin
  finE := PlaceGraph.emptyFin
  ctrl := fun v => v.elim
  link := fun
    | .inl x => absurd x.property (by simp [noNames, NameSet.empty])
    | .inr ⟨v, _⟩ => v.elim

/-- `A₁ : {0} → ∅` — one edge, whose only preimage is the inner name `0`. -/
def hangEdgeGraph : LinkGraph noCtrlSig oneName noNames where
  V := Empty
  E := Unit
  finV := PlaceGraph.emptyFin
  finE := unitFin
  ctrl := fun v => v.elim
  link := fun
    | .inl _ => .inl ()
    | .inr ⟨v, _⟩ => v.elim

theorem idleNameGraph_lean : idleNameGraph.Lean := fun e => e.elim

theorem hangEdgeGraph_lean : hangEdgeGraph.Lean := by
  intro _ hidle
  exact hidle (.inl ⟨0, by simp [oneName]⟩) rfl

/-- **And the composite is not lean.**  Its points are empty — `A₀` has no
    inner names and neither graph has a node — so the edge `A₁` contributed
    has nothing left pointing at it. -/
theorem comp_not_lean : ¬ (comp hangEdgeGraph idleNameGraph).Lean := by
  intro hLean
  refine hLean (.inr ()) ?_
  intro p
  match p with
  | .inl x => exact absurd x.property (by simp [noNames, NameSet.empty])
  | .inr ⟨.inl v, _⟩ => exact v.elim
  | .inr ⟨.inr v, _⟩ => exact v.elim

/-- **Leanness is not preserved by composition** — TR-580's sentence, as a
    theorem with a witness. -/
theorem lean_not_preserved :
    ∃ (C : Type) (S : Sig C) (N : Type) (X Y Z : NameSet N)
      (A₀ : LinkGraph S X Y) (A₁ : LinkGraph S Y Z),
      A₀.Lean ∧ A₁.Lean ∧ ¬ (comp A₁ A₀).Lean :=
  ⟨Empty, noCtrlSig, Nat, noNames, oneName, noNames,
   idleNameGraph, hangEdgeGraph,
   idleNameGraph_lean, hangEdgeGraph_lean, comp_not_lean⟩

end LinkGraph

/-! ## The tensor products (Def 9.3) -/

namespace PlaceGraph

variable {Ctrl : Type} {S : Sig Ctrl}

/-- The middle-four interchange on sums — the bijection (M3) needs, and the
    thing round 1 identified as missing. -/
def shuffle4 {A B C D : Type} : (A ⊕ B) ⊕ (C ⊕ D) → (A ⊕ C) ⊕ (B ⊕ D)
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr b) => .inr (.inl b)
  | .inr (.inl c) => .inl (.inr c)
  | .inr (.inr d) => .inr (.inr d)

def unshuffle4 {A B C D : Type} : (A ⊕ C) ⊕ (B ⊕ D) → (A ⊕ B) ⊕ (C ⊕ D)
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr c) => .inr (.inl c)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr d) => .inr (.inr d)

theorem unshuffle4_shuffle4 {A B C D : Type} (x : (A ⊕ B) ⊕ (C ⊕ D)) :
    unshuffle4 (shuffle4 x) = x := by
  cases x with
  | inl y => cases y <;> rfl
  | inr y => cases y <;> rfl

theorem shuffle4_unshuffle4 {A B C D : Type} (x : (A ⊕ C) ⊕ (B ⊕ D)) :
    shuffle4 (unshuffle4 x) = x := by
  cases x with
  | inl y => cases y <;> rfl
  | inr y => cases y <;> rfl

/-- `A₀ ⊗ A₁ : m₀+m₁ → n₀+n₁`.

    **Total.**  TR-580's side condition here is node disjointness only
    (§7), and the node set is `V₀ ⊕ V₁`, so there is nothing to require —
    the same discharge as for composition.  Sites and roots are split with
    `Fin.addCases`. -/
def liftT0 {V₀ V₁ : Type} {n₀ : Nat} (n₁ : Nat) :
    Parent V₀ n₀ → Parent (V₀ ⊕ V₁) (n₀ + n₁)
  | .inl v => .inl (.inl v)
  | .inr r => .inr (Fin.castAdd n₁ r)

def liftT1 {V₀ V₁ : Type} (n₀ : Nat) {n₁ : Nat} :
    Parent V₁ n₁ → Parent (V₀ ⊕ V₁) (n₀ + n₁)
  | .inl v => .inl (.inr v)
  | .inr r => .inr (Fin.natAdd n₀ r)

/-- The parent map of a tensor: the two forests side by side, with sites
    and roots renumbered.  `Fin.addCases` splits an index of `m₀ + m₁`,
    `Fin.castAdd` and `Fin.natAdd` place a root — all in Lean core, so the
    positional half of Def 9.3 costs no dependency. -/
def tensorPrnt {m₀ n₀ m₁ n₁ : Nat}
    (A₀ : PlaceGraph S m₀ n₀) (A₁ : PlaceGraph S m₁ n₁) :
    Place (m₀ + m₁) (A₀.V ⊕ A₁.V) → Parent (A₀.V ⊕ A₁.V) (n₀ + n₁)
  | .inl s =>
      Fin.addCases (motive := fun _ => Parent (A₀.V ⊕ A₁.V) (n₀ + n₁))
        (fun s₀ => liftT0 n₁ (A₀.prnt (.inl s₀)))
        (fun s₁ => liftT1 n₀ (A₁.prnt (.inl s₁))) s
  | .inr (.inl v₀) => liftT0 n₁ (A₀.prnt (.inr v₀))
  | .inr (.inr v₁) => liftT1 n₀ (A₁.prnt (.inr v₁))

/-- **Nodes of the left factor are accessible.**  Unlike composition, a
    tensor's two factors never talk: a chain that starts in `V₀` stays in
    `V₀`.  So this is `A₀.acyclic` transported, with no crossing case. -/
theorem acc_tensor_inl {m₀ n₀ m₁ n₁ : Nat}
    (A₀ : PlaceGraph S m₀ n₀) (A₁ : PlaceGraph S m₁ n₁) (v₀ : A₀.V) :
    Acc (Above (tensorPrnt A₀ A₁)) (.inl v₀) := by
  induction A₀.acyclic v₀ with
  | intro x _ ih =>
      refine Acc.intro _ (fun p hp => ?_)
      have hp' : liftT0 n₁ (A₀.prnt (.inr x)) = .inl p := hp
      cases hx : A₀.prnt (.inr x) with
      | inl y => rw [hx] at hp'; simp only [liftT0] at hp'; cases hp'; exact ih y hx
      | inr r => rw [hx] at hp'; exact absurd hp' (by simp [liftT0])

/-- …and likewise on the right. -/
theorem acc_tensor_inr {m₀ n₀ m₁ n₁ : Nat}
    (A₀ : PlaceGraph S m₀ n₀) (A₁ : PlaceGraph S m₁ n₁) (v₁ : A₁.V) :
    Acc (Above (tensorPrnt A₀ A₁)) (.inr v₁) := by
  induction A₁.acyclic v₁ with
  | intro x _ ih =>
      refine Acc.intro _ (fun p hp => ?_)
      have hp' : liftT1 (V₀ := A₀.V) n₀ (A₁.prnt (.inr x)) = .inl p := hp
      cases hx : A₁.prnt (.inr x) with
      | inl y => rw [hx] at hp'; simp only [liftT1] at hp'; cases hp'; exact ih y hx
      | inr r => rw [hx] at hp'; exact absurd hp' (by simp [liftT1])

/-- `A₀ ⊗ A₁`.  Total, as promised. -/
def tensor {m₀ n₀ m₁ n₁ : Nat}
    (A₀ : PlaceGraph S m₀ n₀) (A₁ : PlaceGraph S m₁ n₁) :
    PlaceGraph S (m₀ + m₁) (n₀ + n₁) where
  V := A₀.V ⊕ A₁.V
  fin := A₀.fin.sum A₁.fin
  ctrl := Sum.elim A₀.ctrl A₁.ctrl
  prnt := tensorPrnt A₀ A₁
  acyclic := by
    intro v
    cases v with
    | inl v₀ => exact acc_tensor_inl A₀ A₁ v₀
    | inr v₁ => exact acc_tensor_inr A₀ A₁ v₁
  atomic_childless := by
    intro v w h
    cases w with
    | inl s =>
        refine Fin.addCases (motive := fun t =>
            tensorPrnt A₀ A₁ (.inl t) = .inl v →
            S.atomic (Sum.elim A₀.ctrl A₁.ctrl v) = false) ?_ ?_ s h
        · intro s₀ hs
          simp only [tensorPrnt, Fin.addCases_left] at hs
          exact tensor_ac0 A₀ A₁ (.inl s₀) v hs
        · intro s₁ hs
          simp only [tensorPrnt, Fin.addCases_right] at hs
          exact tensor_ac1 A₀ A₁ (.inl s₁) v hs
    | inr u =>
        cases u with
        | inl v₀ => exact tensor_ac0 A₀ A₁ (.inr v₀) v h
        | inr v₁ => exact tensor_ac1 A₀ A₁ (.inr v₁) v h
where
  /-- The left factor's side of `atomic_childless`. -/
  tensor_ac0 {m₀ n₀ m₁ n₁ : Nat}
      (A₀ : PlaceGraph S m₀ n₀) (A₁ : PlaceGraph S m₁ n₁)
      (w : Place m₀ A₀.V) (v : A₀.V ⊕ A₁.V)
      (h : liftT0 (V₁ := A₁.V) n₁ (A₀.prnt w) = .inl v) :
      S.atomic (Sum.elim A₀.ctrl A₁.ctrl v) = false := by
    cases hx : A₀.prnt w with
    | inl y =>
        rw [hx] at h; simp only [liftT0] at h; cases h
        exact A₀.atomic_childless y w hx
    | inr r => rw [hx] at h; exact absurd h (by simp [liftT0])
  /-- The right factor's side. -/
  tensor_ac1 {m₀ n₀ m₁ n₁ : Nat}
      (A₀ : PlaceGraph S m₀ n₀) (A₁ : PlaceGraph S m₁ n₁)
      (w : Place m₁ A₁.V) (v : A₀.V ⊕ A₁.V)
      (h : liftT1 (V₀ := A₀.V) n₀ (A₁.prnt w) = .inl v) :
      S.atomic (Sum.elim A₀.ctrl A₁.ctrl v) = false := by
    cases hx : A₁.prnt w with
    | inl y =>
        rw [hx] at h; simp only [liftT1] at h; cases h
        exact A₁.atomic_childless y w hx
    | inr r => rw [hx] at h; exact absurd h (by simp [liftT1])

/-- **The tensor is a bifunctor on the place layer** — the interchange law,
    which is what `⊗` has and `‖` (§8) does not: TR-580 notes that the
    parallel product is algebraically weaker than the tensor, and in
    particular is not a bifunctor. -/
def tensor_comp_interchange {m₀ m₁ m₂ n₀ n₁ n₂ : Nat}
    (B₀ : PlaceGraph S m₁ m₂) (A₀ : PlaceGraph S m₀ m₁)
    (B₁ : PlaceGraph S n₁ n₂) (A₁ : PlaceGraph S n₀ n₁) :
    Iso (tensor (comp B₀ A₀) (comp B₁ A₁))
        (comp (tensor B₀ B₁) (tensor A₀ A₁)) where
  toFun := shuffle4
  invFun := unshuffle4
  left_inv := unshuffle4_shuffle4
  right_inv := shuffle4_unshuffle4
  ctrl_eq := by
    intro v
    cases v with
    | inl y => cases y <;> rfl
    | inr y => cases y <;> rfl
  prnt_eq := by
    intro w
    simp only [comp, compPrnt, tensor, tensorPrnt, liftL, liftR, liftT0, liftT1,
      mapPlace, mapParent, shuffle4, Fin.addCases_left, Fin.addCases_right]
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left s₀ =>
            simp only [Fin.addCases_left]
            cases hA : A₀.prnt (.inl s₀) with
            | inl _ => simp [hA]
            | inr r => cases hB : B₀.prnt (.inl r) <;> simp [hA, hB]
        | right s₁ =>
            simp only [Fin.addCases_right]
            cases hA : A₁.prnt (.inl s₁) with
            | inl _ => simp [hA]
            | inr r => cases hB : B₁.prnt (.inl r) <;> simp [hA, hB]
    | inr v =>
        cases v with
        | inl y =>
            cases y with
            | inl vA =>
                cases hA : A₀.prnt (.inr vA) with
                | inl _ => simp [hA]
                | inr r => cases hB : B₀.prnt (.inl r) <;> simp [hA, hB]
            | inr vB => cases hB : B₀.prnt (.inr vB) <;> simp [hB]
        | inr y =>
            cases y with
            | inl vA =>
                cases hA : A₁.prnt (.inr vA) with
                | inl _ => simp [hA]
                | inr r => cases hB : B₁.prnt (.inl r) <;> simp [hA, hB]
            | inr vB => cases hB : B₁.prnt (.inr vB) <;> simp [hB]

end PlaceGraph

namespace LinkGraph

variable {Ctrl Name : Type} {S : Sig Ctrl}

/-- `A₀ ⊗ A₁ : X₀⨄X₁ → Y₀⨄Y₁`.

    **Partial, and the partiality is real.**  Two disjointness proofs, one
    per face, because names are alphabetical: two link graphs can genuinely
    want the same name.  No representation choice removes this. -/
def liftTL {E₀ E₁ : Type} {Y₀ Y₁ : NameSet Name} {hY : NameSet.Disjoint Y₀ Y₁} :
    E₀ ⊕ Y₀.Elt → (E₀ ⊕ E₁) ⊕ (NameSet.dunion Y₀ Y₁ hY).Elt
  | .inl e => .inl (.inl e)
  | .inr y => .inr (NameSet.inlElt y)

def liftTR {E₀ E₁ : Type} {Y₀ Y₁ : NameSet Name} {hY : NameSet.Disjoint Y₀ Y₁} :
    E₁ ⊕ Y₁.Elt → (E₀ ⊕ E₁) ⊕ (NameSet.dunion Y₀ Y₁ hY).Elt
  | .inl e => .inl (.inr e)
  | .inr y => .inr (NameSet.inrElt y)

/-- `A₀ ⊗ A₁`.  The two disjointness proofs are load-bearing: `hX` is what
    makes the inner face a set and lets `elimElt` route an inner name to the
    factor it came from; `hY` does the same on the outer face.  Remove
    either and the definition does not typecheck — which is Def 9.3's
    partiality, enforced rather than remarked. -/
def tensor [DecidableEq Name] {X₀ Y₀ X₁ Y₁ : NameSet Name}
    (A₀ : LinkGraph S X₀ Y₀) (A₁ : LinkGraph S X₁ Y₁)
    (hX : NameSet.Disjoint X₀ X₁) (hY : NameSet.Disjoint Y₀ Y₁) :
    LinkGraph S (NameSet.dunion X₀ X₁ hX) (NameSet.dunion Y₀ Y₁ hY) where
  V := A₀.V ⊕ A₁.V
  E := A₀.E ⊕ A₁.E
  finV := A₀.finV.sum A₁.finV
  finE := A₀.finE.sum A₁.finE
  ctrl := Sum.elim A₀.ctrl A₁.ctrl
  link := fun
    | .inl x =>
        NameSet.elimElt (h := hX)
          (fun x₀ => liftTL (hY := hY) (A₀.link (.inl x₀)))
          (fun x₁ => liftTR (hY := hY) (A₁.link (.inl x₁))) x
    | .inr p =>
        portElim (fun p₀ => liftTL (hY := hY) (A₀.link (.inr p₀)))
                 (fun p₁ => liftTR (hY := hY) (A₁.link (.inr p₁))) p

end LinkGraph

/-! ## The tensor on bigraphs -/

namespace Iface

variable {Name : Type}

/-- `⟨m,X⟩⊗⟨n,Y⟩ ≝ ⟨m+n, X⨄Y⟩`, **for disjoint `X` and `Y` only** (Def 9.3). -/
def tensor (I J : Iface Name) (h : NameSet.Disjoint I.names J.names) : Iface Name :=
  ⟨I.width + J.width, NameSet.dunion I.names J.names h⟩

end Iface

namespace Bg

variable {Ctrl Name : Type} {S : Sig Ctrl}

/-- `G₀⊗G₁ ≝ ⟨G₀ᴾ⊗G₁ᴾ, G₀ᴸ⊗G₁ᴸ⟩ : I₀⊗I₁ → J₀⊗J₁` (Def 9.3) — the two
    constituents tensored, sharing the node set as §6 requires. -/
def tensor [DecidableEq Name] {I₀ J₀ I₁ J₁ : Iface Name}
    (G₀ : Bg S I₀ J₀) (G₁ : Bg S I₁ J₁)
    (hI : NameSet.Disjoint I₀.names I₁.names)
    (hJ : NameSet.Disjoint J₀.names J₁.names) :
    Bg S (I₀.tensor I₁ hI) (J₀.tensor J₁ hJ) where
  V := G₀.V ⊕ G₁.V
  E := G₀.E ⊕ G₁.E
  finV := G₀.finV.sum G₁.finV
  finE := G₀.finE.sum G₁.finE
  ctrl := Sum.elim G₀.ctrl G₁.ctrl
  prnt := PlaceGraph.tensorPrnt G₀.toPlace G₁.toPlace
  link := (LinkGraph.tensor G₀.toLink G₁.toLink hI hJ).link
  acyclic := (PlaceGraph.tensor G₀.toPlace G₁.toPlace).acyclic
  atomic_childless := (PlaceGraph.tensor G₀.toPlace G₁.toPlace).atomic_childless

end Bg

end Bigraph
