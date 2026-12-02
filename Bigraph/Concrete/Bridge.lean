/-
  **From concrete place graphs to the library's**.
  A concrete place graph (`Bigraph/Concrete/Place.lean`, nodes drawn from
  one supply) gives a place graph of the library (`Bigraph/Basic.lean`,
  nodes a type of their own): its nodes are the members of the supply below
  the bound that have a control.  The map preserves composition up to
  isomorphism and forgets support translation, so it is TR-580's support
  quotient functor read into the library's representation; with no ports,
  the place graph is a bigraph, which is how the pages draw concrete ones.
-/
import Bigraph.Concrete.PlaceWide
import Bigraph.Compose

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

namespace PlG

/-- The nodes of `A`, as a type. -/
def Node {m n : Nat} (A : PlG S m n) : Type := {v : Fin A.bound // (A.ctrl v.val).isSome = true}

/-- A node, read as a member of `Node`. -/
def node {m n : Nat} (A : PlG S m n) (u : Nat) (hu : A.ctrl u ≠ none) : A.Node :=
  ⟨⟨u, Nat.lt_of_not_le fun h => hu (A.bound_spec u h)⟩, Option.isSome_iff_ne_none.mpr hu⟩

/-- The parent of a place, read in `Node`. -/
def toParent {m n : Nat} (A : PlG S m n) (w : Fin m ⊕ Nat)
    (hw : ∀ v, w = .inr v → A.ctrl v ≠ none) : A.Node ⊕ Fin n :=
  match h : A.prnt w with
  | .inl u => .inl (A.node u (A.closed w u hw h))
  | .inr r => .inr r

/-- Two nodes of `A` with the same number are equal. -/
theorem node_ext {m n : Nat} (A : PlG S m n) {x y : A.Node} (h : x.1.val = y.1.val) : x = y :=
  Subtype.ext (Fin.ext h)

/-- A member of `Node` is a node: `A.ctrl x ≠ none`. -/
theorem node_ctrl {m n : Nat} (A : PlG S m n) (x : A.Node) : A.ctrl x.1.val ≠ none :=
  Option.isSome_iff_ne_none.mp x.2

/-- `toParent`, read back in `Nat`, is the parent:
    `mapParent val (toParent w) = prnt w`. -/
theorem toParent_val {m n : Nat} (A : PlG S m n) (w : Fin m ⊕ Nat)
    (hw : ∀ v, w = .inr v → A.ctrl v ≠ none) :
    PlaceGraph.mapParent (fun x : A.Node => x.1.val) (A.toParent w hw) = A.prnt w := by
  unfold toParent
  split
  · next u h => exact h.symm
  · next r h => exact h.symm

/-- A node parent in `Node` is the parent in `Nat`:
    `toParent w = inl x → prnt w = inl x`. -/
theorem prnt_of_toParent {m n : Nat} (A : PlG S m n) (w : Fin m ⊕ Nat)
    (hw : ∀ v, w = .inr v → A.ctrl v ≠ none) {x : A.Node} (h : A.toParent w hw = .inl x) :
    A.prnt w = .inl x.1.val :=
  (A.toParent_val w hw).symm.trans (congrArg (PlaceGraph.mapParent _) h)

/-- A node parent in `Node` is not atomic. -/
theorem toParent_atomic {m n : Nat} (A : PlG S m n) (w : Fin m ⊕ Nat)
    (hw : ∀ v, w = .inr v → A.ctrl v ≠ none) {x : A.Node} (h : A.toParent w hw = .inl x) :
    S.atomic ((A.ctrl x.1.val).get x.2) = false :=
  A.atomic w x.1.val _ hw (A.prnt_of_toParent w hw h) (Option.some_get x.2).symm

/-- **The library's place graph of `A`.** -/
def toPlace {m n : Nat} (A : PlG S m n) : PlaceGraph S m n where
  V := A.Node
  fin := PlaceRPO.finTest (Finite.ofFin A.bound) (fun v => (A.ctrl v.val).isSome)
  ctrl := fun v => (A.ctrl v.1.val).get v.2
  prnt := fun
    | .inl s => A.toParent (.inl s) (fun _ h => nomatch h)
    | .inr v => A.toParent (.inr v.1.val) (fun u h => by
        cases h; exact Option.isSome_iff_ne_none.mp v.2)
  acyclic := by
    obtain ⟨d, hd⟩ := A.acyclic
    refine acc_of_rank _ (fun v : A.Node => d v.1.val) (fun p c hpc => ?_)
    exact hd c.1.val p.1.val (A.node_ctrl c) (A.prnt_of_toParent (.inr c.1.val) _ hpc)
  atomic_childless := by
    intro v w h
    cases w with
    | inl s => exact A.toParent_atomic (.inl s) (fun _ h => nomatch h) h
    | inr x => exact A.toParent_atomic (.inr x.1.val) (fun u h => by
        cases h; exact A.node_ctrl x) h

/-- The parent map of `toPlace`, read back in `Nat`:
    `mapParent val (prnt w) = A.prnt (mapPlace val w)`. -/
theorem toPlace_prnt_val {m n : Nat} (A : PlG S m n) (w : Place m A.toPlace.V) :
    PlaceGraph.mapParent (fun x : A.Node => x.1.val) (A.toPlace.prnt w) =
      A.prnt (PlaceGraph.mapPlace (fun x : A.Node => x.1.val) w) := by
  cases w with
  | inl s => exact A.toParent_val (.inl s) (fun _ h => nomatch h)
  | inr x => exact A.toParent_val (.inr x.1.val) (fun u h => by cases h; exact A.node_ctrl x)

/-- `mapParent` along an injective map is injective. -/
theorem mapParent_inj {k : Nat} {V W : Type} {f : V → W} (hf : ∀ a b, f a = f b → a = b)
    {p q : Parent V k} (h : PlaceGraph.mapParent f p = PlaceGraph.mapParent f q) : p = q := by
  cases p with
  | inl a =>
      cases q with
      | inl b => exact congrArg Sum.inl (hf a b (Sum.inl.inj h))
      | inr r =>
          have h' : Sum.inl (f a) = (Sum.inr r : W ⊕ Fin k) := h
          cases h'
  | inr r =>
      cases q with
      | inl b =>
          have h' : Sum.inr r = (Sum.inl (f b) : W ⊕ Fin k) := h
          cases h'
      | inr r' => exact congrArg Sum.inr (Sum.inr.inj h)

/-- `Option.get` of equal options. -/
theorem get_congr {α : Type} {o o' : Option α} (e : o = o') (h : o.isSome = true)
    (h' : o'.isSome = true) : o.get h = o'.get h' := by
  subst e; rfl

/-! ## Composition -/

/-- In a composite, a node of `A` keeps `A`'s control:
    `A.ctrl v ≠ none → compCtrl B A v = A.ctrl v`. -/
theorem compCtrl_of_ne_none {m n p : Nat} (B : PlG S n p) (A : PlG S m n) {v : Nat}
    (hA : A.ctrl v ≠ none) : compCtrl B A v = A.ctrl v := by
  cases hc : A.ctrl v with
  | none => exact absurd hc hA
  | some c => exact compCtrl_of_some B A hc

/-- A node of `B` is not a node of `A`, for disjoint `A`, `B`. -/
theorem ctrl_none_of_disjoint {m n p : Nat} (B : PlG S n p) (A : PlG S m n)
    (hd : A.Disjoint B) {v : Nat} (hB : B.ctrl v ≠ none) : A.ctrl v = none := by
  cases hc : A.ctrl v with
  | none => rfl
  | some c =>
      exact absurd ⟨(by show A.ctrl v ≠ none; rw [hc]; exact fun h' => nomatch h'), hB⟩ (hd v)

/-- A node of `B ∘ A` that is not a node of `A` is a node of `B`. -/
theorem compCtrl_B {m n p : Nat} (B : PlG S n p) (A : PlG S m n) {v : Nat}
    (hv : compCtrl B A v ≠ none) (hA : A.ctrl v = none) : B.ctrl v ≠ none := by
  rw [compCtrl_of_none B A hA] at hv; exact hv

/-- A node of `A` is a node of `B ∘ A`. -/
theorem compCtrl_ne_none_of_A {m n p : Nat} (B : PlG S n p) (A : PlG S m n) {v : Nat}
    (hA : A.ctrl v ≠ none) : compCtrl B A v ≠ none := by
  rw [compCtrl_of_ne_none B A hA]; exact hA

/-- A node of `B` is a node of `B ∘ A`, for disjoint `A`, `B`. -/
theorem compCtrl_ne_none_of_B {m n p : Nat} (B : PlG S n p) (A : PlG S m n)
    (hd : A.Disjoint B) {v : Nat} (hB : B.ctrl v ≠ none) : compCtrl B A v ≠ none := by
  rw [compCtrl_of_none B A (ctrl_none_of_disjoint B A hd hB)]; exact hB

/-- A node of `B ∘ A`, read as a node of `A` (if `A` gives it a control) or
    of `B`. -/
def compSplit {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (h : A.Disjoint B)
    (x : (B.comp A h).Node) : A.Node ⊕ B.Node :=
  if hA : (A.ctrl x.1.val).isSome = true then
    .inl (A.node x.1.val (Option.isSome_iff_ne_none.mp hA))
  else .inr (B.node x.1.val (compCtrl_B B A (Option.isSome_iff_ne_none.mp x.2) (by
    cases hc : A.ctrl x.1.val with
    | none => rfl
    | some c => rw [hc] at hA; exact absurd rfl hA)))

/-- A node of `A` or of `B`, read as a node of `B ∘ A`. -/
def compJoin {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (h : A.Disjoint B) :
    A.Node ⊕ B.Node → (B.comp A h).Node
  | .inl a => (B.comp A h).node a.1.val (compCtrl_ne_none_of_A B A (A.node_ctrl a))
  | .inr b => (B.comp A h).node b.1.val (compCtrl_ne_none_of_B B A h (B.node_ctrl b))

/-- The number of a node of `A ⊕ B`. -/
def sumVal {m n p : Nat} (B : PlG S n p) (A : PlG S m n) : A.Node ⊕ B.Node → Nat :=
  Sum.elim (fun x => x.1.val) (fun x => x.1.val)

/-- `sumVal` is injective, for disjoint `A`, `B`. -/
theorem sumVal_inj {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (hd : A.Disjoint B) :
    ∀ a b : A.Node ⊕ B.Node, sumVal B A a = sumVal B A b → a = b
  | .inl a, .inl b, e => congrArg Sum.inl (A.node_ext e)
  | .inl a, .inr b, e => by
      have e' : a.1.val = b.1.val := e
      exact absurd ⟨A.node_ctrl a, by rw [e']; exact B.node_ctrl b⟩ (hd a.1.val)
  | .inr a, .inl b, e => by
      have e' : a.1.val = b.1.val := e
      exact absurd ⟨A.node_ctrl b, by rw [← e']; exact B.node_ctrl a⟩ (hd b.1.val)
  | .inr a, .inr b, e => congrArg Sum.inr (B.node_ext e)

/-- `compSplit` keeps the number of a node. -/
theorem compSplit_val {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (h : A.Disjoint B)
    (x : (B.comp A h).Node) : sumVal B A (compSplit B A h x) = x.1.val := by
  unfold compSplit
  split <;> rfl

/-- `compJoin` keeps the number of a node. -/
theorem compJoin_val {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (h : A.Disjoint B)
    (y : A.Node ⊕ B.Node) : (compJoin B A h y).1.val = sumVal B A y := by
  cases y <;> rfl

/-- `compSplit` of a node of `A`. -/
theorem compSplit_of_some {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (h : A.Disjoint B)
    (x : (B.comp A h).Node) {c : Ctrl} (hc : A.ctrl x.1.val = some c) :
    compSplit B A h x = .inl (A.node x.1.val (by rw [hc]; exact fun h' => nomatch h')) :=
  dif_pos (by rw [hc]; rfl)

/-- `compSplit` of a node that is not a node of `A`. -/
theorem compSplit_of_none {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (h : A.Disjoint B)
    (x : (B.comp A h).Node) (hc : A.ctrl x.1.val = none) :
    compSplit B A h x =
      .inr (B.node x.1.val (compCtrl_B B A (Option.isSome_iff_ne_none.mp x.2) hc)) :=
  dif_neg (by rw [hc]; exact Bool.false_ne_true)

/-- The library's `liftR`, read back in `Nat`. -/
theorem liftR_val {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (q : Parent B.toPlace.V p) :
    PlaceGraph.mapParent (sumVal B A) (PlaceGraph.liftR A.toPlace.V q) =
      PlaceGraph.mapParent (fun x : B.Node => x.1.val) q := by
  cases q <;> rfl

/-- `lift`, read back in `Nat`, against the library's `liftL`. -/
theorem liftL_val {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (q : Parent A.toPlace.V n) :
    PlaceGraph.mapParent (sumVal B A) (PlaceGraph.liftL B.toPlace q) =
      lift B (PlaceGraph.mapParent (fun x : A.Node => x.1.val) q) := by
  cases q with
  | inl a => rfl
  | inr r => exact (liftR_val B A _).trans (B.toPlace_prnt_val (.inl r))

/-- **Composition is preserved**, up to isomorphism of the library's place
    graphs (`PlaceGraph.Iso`, a bijection of nodes keeping controls and
    parents). -/
theorem toPlace_comp {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (h : A.Disjoint B) :
    Nonempty (PlaceGraph.Iso (B.comp A h).toPlace (PlaceGraph.comp B.toPlace A.toPlace)) := by
  refine ⟨{
    toFun := compSplit B A h
    invFun := compJoin B A h
    left_inv := ?_
    right_inv := ?_
    ctrl_eq := ?_
    prnt_eq := ?_ }⟩
  · intro x
    apply node_ext
    exact (compJoin_val B A h _).trans (compSplit_val B A h x)
  · intro y
    apply sumVal_inj B A h
    exact (compSplit_val B A h _).trans (compJoin_val B A h y)
  · intro x
    cases hc : A.ctrl x.1.val with
    | some c =>
        rw [compSplit_of_some B A h x hc]
        show (A.ctrl x.1.val).get _ = (compCtrl B A x.1.val).get _
        exact get_congr (hc.trans (compCtrl_of_some B A hc).symm) _ _
    | none =>
        rw [compSplit_of_none B A h x hc]
        show (B.ctrl x.1.val).get _ = (compCtrl B A x.1.val).get _
        exact get_congr (compCtrl_of_none B A hc).symm _ _
  · intro w
    apply mapParent_inj (sumVal_inj B A h)
    have hR : PlaceGraph.mapParent (sumVal B A)
        (PlaceGraph.mapParent (compSplit B A h) ((B.comp A h).toPlace.prnt w)) =
        (B.comp A h).prnt (PlaceGraph.mapPlace (fun x : (B.comp A h).Node => x.1.val) w) := by
      refine (PlaceGraph.mapParent_comp _ _ _).trans ?_
      refine (PlaceGraph.mapParent_congr (fun x => compSplit_val B A h x) _).trans ?_
      exact (B.comp A h).toPlace_prnt_val w
    refine Eq.trans ?_ hR.symm
    cases w with
    | inl s =>
        show PlaceGraph.mapParent (sumVal B A)
            (PlaceGraph.liftL B.toPlace (A.toPlace.prnt (.inl s))) = lift B (A.prnt (.inl s))
        rw [liftL_val]
        exact congrArg (lift B) (A.toPlace_prnt_val (.inl s))
    | inr x =>
        show PlaceGraph.mapParent (sumVal B A)
            ((PlaceGraph.comp B.toPlace A.toPlace).prnt (.inr (compSplit B A h x))) =
          compPrnt B A (.inr x.1.val)
        cases hc : A.ctrl x.1.val with
        | some c =>
            rw [compSplit_of_some B A h x hc, compPrnt_of_some B A hc]
            show PlaceGraph.mapParent (sumVal B A)
                (PlaceGraph.liftL B.toPlace (A.toPlace.prnt (.inr (A.node x.1.val _)))) =
              lift B (A.prnt (.inr x.1.val))
            rw [liftL_val]
            exact congrArg (lift B) (A.toPlace_prnt_val (.inr (A.node x.1.val _)))
        | none =>
            rw [compSplit_of_none B A h x hc, compPrnt_of_none B A hc]
            show PlaceGraph.mapParent (sumVal B A)
                (PlaceGraph.liftR A.toPlace.V (B.toPlace.prnt (.inr (B.node x.1.val _)))) =
              B.prnt (.inr x.1.val)
            rw [liftR_val]
            exact B.toPlace_prnt_val (.inr (B.node x.1.val _))

/-! ## Support translation -/

/-- `rename π` undone by `π.g`. -/
theorem mapParent_g_rename {n : Nat} (π : Perm) (q : Nat ⊕ Fin n) :
    PlaceGraph.mapParent π.g (rename π q) = q := by
  cases q with
  | inl u => exact congrArg Sum.inl (π.gf u)
  | inr r => rfl

/-- A node of `A.tr π`, read as a node of `A`: `v ↦ π.g v`. -/
def trOut (π : Perm) {m n : Nat} (A : PlG S m n) (x : (A.tr π).Node) : A.Node :=
  A.node (π.g x.1.val) ((A.tr π).node_ctrl x)

/-- A node of `A`, read as a node of `A.tr π`: `v ↦ π.f v`. -/
def trIn (π : Perm) {m n : Nat} (A : PlG S m n) (y : A.Node) : (A.tr π).Node :=
  (A.tr π).node (π.f y.1.val) (by
    show A.ctrl (π.g (π.f y.1.val)) ≠ none
    rw [π.gf]; exact A.node_ctrl y)

/-- **Support translation is forgotten**: support-equivalent concrete place
    graphs have isomorphic library place graphs. -/
theorem toPlace_tr {m n : Nat} (π : Perm) (A : PlG S m n) :
    Nonempty (PlaceGraph.Iso (A.tr π).toPlace A.toPlace) := by
  refine ⟨{
    toFun := trOut π A
    invFun := trIn π A
    left_inv := ?_
    right_inv := ?_
    ctrl_eq := ?_
    prnt_eq := ?_ }⟩
  · intro x
    exact (A.tr π).node_ext (π.fg x.1.val)
  · intro y
    exact A.node_ext (π.gf y.1.val)
  · intro x
    rfl
  · intro w
    apply mapParent_inj (fun a b e => A.node_ext e)
    refine (A.toPlace_prnt_val _).trans ?_
    have e : ∀ q : Parent (A.tr π).toPlace.V n,
        PlaceGraph.mapParent (fun x : A.Node => x.1.val) (PlaceGraph.mapParent (trOut π A) q) =
          PlaceGraph.mapParent π.g
            (PlaceGraph.mapParent (fun x : (A.tr π).Node => x.1.val) q) := by
      intro q; cases q <;> rfl
    refine Eq.trans ?_ (e _).symm
    refine Eq.trans ?_ (congrArg (PlaceGraph.mapParent π.g) ((A.tr π).toPlace_prnt_val w).symm)
    cases w with
    | inl s => exact (mapParent_g_rename π _).symm
    | inr x => exact (mapParent_g_rename π _).symm

/-! ## Bigraphs -/

/-- **With no ports, a bigraph** of the library, to be drawn. -/
def toBg {m n : Nat} (A : PlG S m n) (har : ∀ c, S.ar c = 0) :
    Bg S (Iface.ofWidth m : Iface Nat) (Iface.ofWidth n) where
  V := A.Node
  E := Empty
  finV := A.toPlace.fin
  finE := PlaceGraph.emptyFin
  ctrl := A.toPlace.ctrl
  prnt := A.toPlace.prnt
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨_, i⟩ => (Fin.cast (har _) i).elim0
  acyclic := A.toPlace.acyclic
  atomic_childless := A.toPlace.atomic_childless

/-- The bigraph's place graph is `toPlace`. -/
theorem toBg_place {m n : Nat} (A : PlG S m n) (har : ∀ c, S.ar c = 0) :
    (A.toBg har).toPlace = A.toPlace := rfl

end PlG

end Bigraph.Concrete

