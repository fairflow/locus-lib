/-
  **Concrete link graphs and their precategory ´LIG** (TR-580 Defs 8.1–8.3).

  Names, nodes and edges are numbers.  An interface is a finite set of names,
  `NSet`: its membership test with its least bound, so that two interfaces
  with the same members are equal (`NSet.ext`).  A link graph `X → Y` gives
  every `v` a control or none (the nodes), says which `v` are edges, and
  links every point, an inner name in `X` or a port `(v, i)` of a node, to a
  link, an edge or a name in `Y`.  A non-point has no link (`none`), so two
  link graphs are equal iff they have the same nodes, controls, edges and
  links (`LiG.ext`).

  **One departure from TR-580**, which keeps nodes and edges apart: here
  they are drawn from ONE supply, and no number is both a node and an edge
  of the same link graph.  The support of a link graph is then a single set
  of numbers, its nodes and edges together, as the supported precategories
  of `Support.lean` expect, and two link graphs compose exactly when their
  supports are disjoint.  TR-580's composition asks only that the node sets
  and the edge sets be disjoint, so a few of its composites (a node of one
  numbered as an edge of the other) are undefined here; a translation of
  the supply makes them defined again.
-/
import Bigraph.Concrete.Place

set_option autoImplicit false

namespace Bigraph.Concrete

/-! ## Bounds for boolean tests -/

/-- A boolean test as an option, for `tightBound`. -/
def optB (c : Nat → Bool) (v : Nat) : Option Unit := if c v = true then some () else none

theorem optB_none (c : Nat → Bool) (v : Nat) : optB c v = none ↔ c v = false := by
  show (if c v = true then some () else none) = none ↔ c v = false
  cases c v with
  | true => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | false => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The least bound beyond which `c` is `false`, given that it is beyond `N`. -/
def tightB (c : Nat → Bool) (N : Nat) : Nat := tightBound (optB c) N

theorem tightB_spec (c : Nat → Bool) (N : Nat) (hN : ∀ v, N ≤ v → c v = false) :
    ∀ v, tightB c N ≤ v → c v = false :=
  fun v hv => (optB_none c v).mp
    (tightBound_spec (optB c) N (fun u hu => (optB_none c u).mpr (hN u hu)) v hv)

theorem tightB_tight (c : Nat → Bool) (N : Nat) : tightB c N = 0 ∨ c (tightB c N - 1) = true := by
  rcases tightBound_tight (optB c) N with h | h
  · exact .inl h
  · right
    cases e : c (tightB c N - 1) with
    | true => rfl
    | false => exact absurd ((optB_none c _).mpr e) h

/-- Two tight bounds of one test agree. -/
theorem boundB_unique {c : Nat → Bool} {B B' : Nat} (h : ∀ v, B ≤ v → c v = false)
    (ht : B = 0 ∨ c (B - 1) = true) (h' : ∀ v, B' ≤ v → c v = false)
    (ht' : B' = 0 ∨ c (B' - 1) = true) : B = B' := by
  have conv : ∀ {B : Nat}, (B = 0 ∨ c (B - 1) = true) → B = 0 ∨ optB c (B - 1) ≠ none :=
    fun ht => ht.imp id (fun e hn => nomatch e.symm.trans ((optB_none c _).mp hn))
  exact bound_unique (c := optB c) (fun v hv => (optB_none c v).mpr (h v hv)) (conv ht)
    (fun v hv => (optB_none c v).mpr (h' v hv)) (conv ht')

/-- `(a || b) = false` splits. -/
theorem bor_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b
  · exact ⟨rfl, rfl⟩
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h

/-- `(a || b) = true` splits. -/
theorem bor_true {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b
  · exact ⟨(fun h => nomatch h), (fun h => h.elim (fun h => nomatch h) (fun h => nomatch h))⟩
  · exact ⟨fun _ => .inr rfl, fun _ => rfl⟩
  · exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  · exact ⟨fun _ => .inl rfl, fun _ => rfl⟩

/-- An option whose test is `false` is `none`. -/
theorem none_of_isSome_false {α : Type} {o : Option α} (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some _ => exact nomatch h

/-! ## Finite sets of names -/

/-- **A finite set of names**: its membership test, with the least bound
    beyond which nothing is a member. -/
structure NSet where
  mem : Nat → Bool
  bound : Nat
  bound_spec : ∀ x, bound ≤ x → mem x = false
  bound_tight : bound = 0 ∨ mem (bound - 1) = true

namespace NSet

/-- **The same members: the same set.** -/
theorem ext {X Y : NSet} (h : X.mem = Y.mem) : X = Y := by
  have hb : X.bound = Y.bound :=
    boundB_unique X.bound_spec X.bound_tight (by rw [h]; exact Y.bound_spec)
      (by rw [h]; exact Y.bound_tight)
  cases X; cases Y
  cases h
  simp only at hb
  subst hb
  rfl

/-- The set of members of a test, given a bound on it. -/
def ofTest (c : Nat → Bool) (N : Nat) (hN : ∀ x, N ≤ x → c x = false) : NSet :=
  ⟨c, tightB c N, tightB_spec c N hN, tightB_tight c N⟩

/-- The empty set. -/
def empty : NSet := ⟨fun _ => false, 0, fun _ _ => rfl, .inl rfl⟩

end NSet

/-! ## Points and links -/

/-- **A point**: an inner name `x`, or the port `i` of the node `v`. -/
inductive Pt where
  | name (x : Nat)
  | port (v i : Nat)
deriving DecidableEq

/-- **A link**: an edge `e`, or an outer name `y`. -/
inductive Lk where
  | edge (e : Nat)
  | name (y : Nat)
deriving DecidableEq

variable {Ctrl : Type} (S : Sig Ctrl)

/-- `(v, i)` is a port: `v` is a node and `i` is below its arity. -/
def portB (ctrl : Nat → Option Ctrl) (v i : Nat) : Bool :=
  match ctrl v with
  | some c => decide (i < S.ar c)
  | none => false

/-- **A concrete link graph** `X → Y` (TR-580 Def 8.1). -/
structure LiG (X Y : NSet) where
  ctrl : Nat → Option Ctrl
  edge : Nat → Bool
  link : Pt → Option Lk
  /-- Finitely many nodes and edges: none at or beyond `bound`… -/
  bound : Nat
  bound_spec : ∀ v, bound ≤ v → ((ctrl v).isSome || edge v) = false
  /-- …and `bound` is the least such, so it is determined by them. -/
  bound_tight : bound = 0 ∨ ((ctrl (bound - 1)).isSome || edge (bound - 1)) = true
  /-- One supply: no number is both a node and an edge. -/
  node_edge : ∀ v, ctrl v ≠ none → edge v = false
  /-- An inner name is linked iff it is in `X`… -/
  dom_name : ∀ x, (link (.name x)).isSome = X.mem x
  /-- …and a port iff it is one. -/
  dom_port : ∀ v i, (link (.port v i)).isSome = portB S ctrl v i
  /-- A point is linked to an edge… -/
  cod_edge : ∀ p e, link p = some (.edge e) → edge e = true
  /-- …or to a name in `Y`. -/
  cod_name : ∀ p y, link p = some (.name y) → Y.mem y = true

namespace LiG

variable {S}

/-- The support: the nodes and the edges. -/
def supp {X Y : NSet} (A : LiG S X Y) (v : Nat) : Bool := (A.ctrl v).isSome || A.edge v

/-- No node or edge in common. -/
def Disjoint {X Y X' Y' : NSet} (A : LiG S X Y) (B : LiG S X' Y') : Prop :=
  ∀ v, ¬ (A.supp v = true ∧ B.supp v = true)

/-- Finitely many nodes and edges. -/
theorem finite {X Y : NSet} (A : LiG S X Y) : ∃ N, ∀ v, N ≤ v → A.supp v = false :=
  ⟨A.bound, A.bound_spec⟩

/-- **Equal nodes, controls, edges and links: equal link graphs.** -/
theorem ext {X Y : NSet} {A B : LiG S X Y} (hc : A.ctrl = B.ctrl) (he : A.edge = B.edge)
    (hl : A.link = B.link) : A = B := by
  have hb : A.bound = B.bound := by
    refine boundB_unique (c := fun v => (A.ctrl v).isSome || A.edge v) A.bound_spec
      A.bound_tight ?_ ?_
    · rw [hc, he]; exact B.bound_spec
    · rw [hc, he]; exact B.bound_tight
  cases A; cases B
  cases hc; cases he; cases hl
  simp only at hb
  subst hb
  rfl

/-- A node is in the support. -/
theorem supp_of_node {X Y : NSet} (A : LiG S X Y) {v : Nat} (h : A.ctrl v ≠ none) :
    A.supp v = true := by
  show ((A.ctrl v).isSome || A.edge v) = true
  rw [Option.isSome_iff_ne_none.mpr h]
  rfl

/-- An edge is in the support. -/
theorem supp_of_edge {X Y : NSet} (A : LiG S X Y) {v : Nat} (h : A.edge v = true) :
    A.supp v = true := by
  show ((A.ctrl v).isSome || A.edge v) = true
  rw [h]
  cases (A.ctrl v).isSome <;> rfl

/-- A non-node has no ports. -/
theorem link_port_none {X Y : NSet} (A : LiG S X Y) {v : Nat} (h : A.ctrl v = none) (i : Nat) :
    A.link (.port v i) = none := by
  have e := A.dom_port v i
  have : portB S A.ctrl v i = false := by unfold portB; rw [h]
  exact none_of_isSome_false (e.trans this)

/-- A name outside `X` has no link. -/
theorem link_name_none {X Y : NSet} (A : LiG S X Y) {x : Nat} (h : X.mem x = false) :
    A.link (.name x) = none :=
  none_of_isSome_false ((A.dom_name x).trans h)

/-- `portB` reads the control of `v` only. -/
theorem portB_congr {c c' : Nat → Option Ctrl} {v : Nat} (h : c v = c' v) (i : Nat) :
    portB S c v i = portB S c' v i := by
  unfold portB; rw [h]

/-! ## The identity -/

/-- `if b then some a else none = some l` gives `b` and `a = l`. -/
theorem ite_some {α : Type} {b : Bool} {a l : α}
    (h : (if b = true then some a else none) = some l) : b = true ∧ a = l := by
  cases b with
  | true => exact ⟨rfl, Option.some.inj h⟩
  | false => exact nomatch h

/-- **The identity** `id_X` (Def 8.3): no nodes or edges, each name linked
    to itself. -/
def id (X : NSet) : LiG S X X where
  ctrl := fun _ => none
  edge := fun _ => false
  link := fun
    | .name x => if X.mem x = true then some (.name x) else none
    | .port _ _ => none
  bound := 0
  bound_spec := fun _ _ => rfl
  bound_tight := .inl rfl
  node_edge := fun _ _ => rfl
  dom_name := fun x => by
    show (if X.mem x = true then some (Lk.name x) else none).isSome = X.mem x
    cases X.mem x <;> rfl
  dom_port := fun _ _ => rfl
  cod_edge := fun
    | .name _, _, h => nomatch (ite_some h).2
    | .port _ _, _, h => nomatch h
  cod_name := fun
    | .name x, y, h => by
        obtain ⟨hx, e⟩ := ite_some h
        cases e; exact hx
    | .port _ _, _, h => nomatch h

theorem id_link_name (X : NSet) {y : Nat} (h : X.mem y = true) :
    (id (S := S) X).link (.name y) = some (.name y) := by
  show (if X.mem y = true then some (Lk.name y) else none) = _
  rw [if_pos h]

/-! ## Composition -/

/-- A link of `A`, read in `B ∘ A`: a name of `A`'s outer face is an inner
    name of `B`. -/
def liftL {Y Z : NSet} (B : LiG S Y Z) : Lk → Option Lk
  | .edge e => some (.edge e)
  | .name y => B.link (.name y)

/-- The controls of `B ∘ A`: `A`'s, then `B`'s. -/
def compCtrl {X Y Z : NSet} (B : LiG S Y Z) (A : LiG S X Y) (v : Nat) : Option Ctrl :=
  match A.ctrl v with
  | some c => some c
  | none => B.ctrl v

/-- The edges of `B ∘ A`: `E₀ ⊎ E₁`. -/
def compEdge {X Y Z : NSet} (B : LiG S Y Z) (A : LiG S X Y) (v : Nat) : Bool :=
  A.edge v || B.edge v

/-- The links of `B ∘ A`: `link = (Id_{E₀} ⊎ link₁) ∘ (link₀ ⊎ Id_{P₁})`. -/
def compLink {X Y Z : NSet} (B : LiG S Y Z) (A : LiG S X Y) : Pt → Option Lk
  | .name x => (A.link (.name x)).bind (liftL B)
  | .port v i => match A.ctrl v with
    | some _ => (A.link (.port v i)).bind (liftL B)
    | none => B.link (.port v i)

section CompFacts

variable {X Y Z : NSet} (B : LiG S Y Z) (A : LiG S X Y)

theorem compCtrl_of_some {v : Nat} {c : Ctrl} (h : A.ctrl v = some c) :
    compCtrl B A v = some c := by
  unfold compCtrl; rw [h]

theorem compCtrl_of_none {v : Nat} (h : A.ctrl v = none) : compCtrl B A v = B.ctrl v := by
  unfold compCtrl; rw [h]

theorem compLink_port_of_some {v : Nat} {c : Ctrl} (h : A.ctrl v = some c) (i : Nat) :
    compLink B A (.port v i) = (A.link (.port v i)).bind (liftL B) := by
  show (match A.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem compLink_port_of_none {v : Nat} (h : A.ctrl v = none) (i : Nat) :
    compLink B A (.port v i) = B.link (.port v i) := by
  show (match A.ctrl v with | some _ => _ | none => _) = _
  rw [h]

/-- A point of `A`, linked through `B`: its link in `A` is an edge, or a
    name that `B` links on. -/
theorem bind_liftL_some {o : Option Lk} {l : Lk} (h : o.bind (liftL B) = some l) :
    o = some l ∧ (∃ e, l = .edge e) ∨ ∃ y, o = some (.name y) ∧ B.link (.name y) = some l := by
  cases o with
  | none => exact nomatch h
  | some l' =>
      cases l' with
      | edge e => exact .inl ⟨h, e, (Option.some.inj h).symm⟩
      | name y => exact .inr ⟨y, rfl, h⟩

/-- A point of `A` linked to a name of `Y` is linked on by `B`. -/
theorem bind_liftL_isSome {o : Option Lk} (ho : ∀ y, o = some (.name y) → Y.mem y = true) :
    (o.bind (liftL B)).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some l =>
      cases l with
      | edge e => rfl
      | name y =>
          show (B.link (.name y)).isSome = true
          rw [B.dom_name y]; exact ho y rfl

end CompFacts

/-- **Composition** `B ∘ A` (Def 8.3), for disjoint supports. -/
def comp {X Y Z : NSet} (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) : LiG S X Z where
  ctrl := compCtrl B A
  edge := compEdge B A
  link := compLink B A
  bound := tightB (fun v => (compCtrl B A v).isSome || compEdge B A v) (A.bound + B.bound)
  bound_spec := tightB_spec _ _ (fun v hv => by
    have hA := bor_false (A.bound_spec v (Nat.le_trans (Nat.le_add_right _ _) hv))
    have hB := bor_false (B.bound_spec v (Nat.le_trans (Nat.le_add_left _ _) hv))
    show ((compCtrl B A v).isSome || (A.edge v || B.edge v)) = false
    rw [compCtrl_of_none B A (none_of_isSome_false hA.1), hB.1, hA.2, hB.2]
    rfl)
  bound_tight := tightB_tight _ _
  node_edge := by
    intro v hv
    show (A.edge v || B.edge v) = false
    cases hA : A.ctrl v with
    | some c =>
        have hAn : A.ctrl v ≠ none := by rw [hA]; exact fun h => nomatch h
        rw [A.node_edge v hAn]
        cases hBe : B.edge v with
        | false => rfl
        | true => exact absurd ⟨A.supp_of_node hAn, B.supp_of_edge hBe⟩ (hd v)
    | none =>
        rw [compCtrl_of_none B A hA] at hv
        rw [B.node_edge v hv]
        cases hAe : A.edge v with
        | false => rfl
        | true => exact absurd ⟨A.supp_of_edge hAe, B.supp_of_node hv⟩ (hd v)
  dom_name := by
    intro x
    show ((A.link (.name x)).bind (liftL B)).isSome = X.mem x
    rw [bind_liftL_isSome B (fun y h => A.cod_name _ y h), A.dom_name x]
  dom_port := by
    intro v i
    cases hA : A.ctrl v with
    | some c =>
        rw [compLink_port_of_some B A hA, bind_liftL_isSome B (fun y h => A.cod_name _ y h),
          A.dom_port v i]
        exact portB_congr (S := S) ((compCtrl_of_some B A hA).trans hA.symm).symm i
    | none =>
        rw [compLink_port_of_none B A hA, B.dom_port v i]
        exact portB_congr (S := S) (compCtrl_of_none B A hA).symm i
  cod_edge := by
    have viaA : ∀ (o : Option Lk) e, (∀ e', o = some (.edge e') → A.edge e' = true) →
        o.bind (liftL B) = some (.edge e) → (A.edge e || B.edge e) = true := by
      intro o e ho h
      rcases bind_liftL_some B h with ⟨h1, _⟩ | ⟨y, _, h2⟩
      · rw [ho e h1]; rfl
      · rw [B.cod_edge _ e h2]; cases A.edge e <;> rfl
    intro p e h
    show (A.edge e || B.edge e) = true
    cases p with
    | name x => exact viaA _ e (fun e' h' => A.cod_edge _ e' h') h
    | port v i =>
        cases hA : A.ctrl v with
        | some c =>
            rw [compLink_port_of_some B A hA] at h
            exact viaA _ e (fun e' h' => A.cod_edge _ e' h') h
        | none =>
            rw [compLink_port_of_none B A hA] at h
            rw [B.cod_edge _ e h]; cases A.edge e <;> rfl
  cod_name := by
    have viaA : ∀ (o : Option Lk) y, o.bind (liftL B) = some (.name y) → Z.mem y = true := by
      intro o y h
      rcases bind_liftL_some B h with ⟨_, e, he⟩ | ⟨y', _, h2⟩
      · exact nomatch he
      · exact B.cod_name _ y h2
    intro p y h
    cases p with
    | name x => exact viaA _ y h
    | port v i =>
        cases hA : A.ctrl v with
        | some c =>
            rw [compLink_port_of_some B A hA] at h
            exact viaA _ y h
        | none =>
            rw [compLink_port_of_none B A hA] at h
            exact B.cod_name _ y h

/-- `|B ∘ A| = |A| ∪ |B|`. -/
theorem supp_comp {X Y Z : NSet} (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) (v : Nat) :
    (B.comp A hd).supp v = (A.supp v || B.supp v) := by
  show ((compCtrl B A v).isSome || (A.edge v || B.edge v)) =
    (((A.ctrl v).isSome || A.edge v) || ((B.ctrl v).isSome || B.edge v))
  cases hA : A.ctrl v with
  | some c =>
      rw [compCtrl_of_some B A hA]
      cases A.edge v <;> cases B.edge v <;> cases (B.ctrl v).isSome <;> rfl
  | none =>
      rw [compCtrl_of_none B A hA]
      cases A.edge v <;> cases B.edge v <;> cases (B.ctrl v).isSome <;> rfl

/-! ## The precategory laws -/

theorem disjoint_id_left {X Y : NSet} (A : LiG S X Y) : A.Disjoint (id Y) :=
  fun _ h => nomatch h.2

theorem disjoint_id_right {X Y : NSet} (A : LiG S X Y) : (id X).Disjoint A :=
  fun _ h => nomatch h.1

theorem comp_id_left {X Y : NSet} (A : LiG S X Y) (h : A.Disjoint (id Y)) :
    (id Y).comp A h = A := by
  apply ext
  · funext v
    show compCtrl (id Y) A v = A.ctrl v
    cases hA : A.ctrl v with
    | some c => exact compCtrl_of_some _ A hA
    | none => exact compCtrl_of_none _ A hA
  · funext v
    show (A.edge v || false) = A.edge v
    cases A.edge v <;> rfl
  · have hl : ∀ o : Option Lk, (∀ y, o = some (.name y) → Y.mem y = true) →
        o.bind (liftL (id (S := S) Y)) = o := by
      intro o ho
      cases o with
      | none => rfl
      | some l =>
          cases l with
          | edge e => rfl
          | name y => exact id_link_name Y (ho y rfl)
    funext p
    show compLink (id Y) A p = A.link p
    cases p with
    | name x => exact hl _ (fun y h => A.cod_name _ y h)
    | port v i =>
        cases hA : A.ctrl v with
        | some c =>
            rw [compLink_port_of_some _ A hA]
            exact hl _ (fun y h => A.cod_name _ y h)
        | none =>
            rw [compLink_port_of_none _ A hA, A.link_port_none hA]
            rfl

theorem comp_id_right {X Y : NSet} (B : LiG S X Y) (h : (id X).Disjoint B) :
    B.comp (id X) h = B := by
  apply ext
  · funext v
    exact compCtrl_of_none B (id X) rfl
  · funext v
    rfl
  · funext p
    show compLink B (id X) p = B.link p
    cases p with
    | name x =>
        show ((if X.mem x = true then some (Lk.name x) else none).bind (liftL B)) = _
        cases hx : X.mem x with
        | true => rfl
        | false => exact (B.link_name_none hx).symm
    | port v i => exact compLink_port_of_none B (id X) rfl i

/-- Disjoint from a composite iff from both parts. -/
theorem disjoint_comp_left {X Y Z W : NSet} (B : LiG S Y Z) (A : LiG S X Y) (h : A.Disjoint B)
    (C : LiG S Z W) : (B.comp A h).Disjoint C ↔ A.Disjoint C ∧ B.Disjoint C := by
  constructor
  · intro hc
    refine ⟨fun v ⟨hA, hC⟩ => hc v ⟨?_, hC⟩, fun v ⟨hB, hC⟩ => hc v ⟨?_, hC⟩⟩
    · rw [supp_comp, hA]; rfl
    · rw [supp_comp, hB]; cases A.supp v <;> rfl
  · intro ⟨hA, hB⟩ v ⟨hv, hC⟩
    rw [supp_comp] at hv
    rcases bor_true.mp hv with h' | h'
    · exact hA v ⟨h', hC⟩
    · exact hB v ⟨h', hC⟩

theorem disjoint_comp_right {X Y Z W : NSet} (C : LiG S Z W) (B : LiG S Y Z) (h : B.Disjoint C)
    (A : LiG S X Y) : A.Disjoint (C.comp B h) ↔ A.Disjoint B ∧ A.Disjoint C := by
  constructor
  · intro hc
    refine ⟨fun v ⟨hA, hB⟩ => hc v ⟨hA, ?_⟩, fun v ⟨hA, hC⟩ => hc v ⟨hA, ?_⟩⟩
    · rw [supp_comp, hB]; rfl
    · rw [supp_comp, hC]; cases B.supp v <;> rfl
  · intro ⟨hB, hC⟩ v ⟨hA, hv⟩
    rw [supp_comp] at hv
    rcases bor_true.mp hv with h' | h'
    · exact hB v ⟨hA, h'⟩
    · exact hC v ⟨hA, h'⟩

theorem comp_assoc {X Y Z W : NSet} (A : LiG S X Y) (B : LiG S Y Z) (C : LiG S Z W)
    (hAB : A.Disjoint B) (hABC : (B.comp A hAB).Disjoint C) (hBC : B.Disjoint C)
    (hA_BC : A.Disjoint (C.comp B hBC)) :
    C.comp (B.comp A hAB) hABC = (C.comp B hBC).comp A hA_BC := by
  have hl : ∀ o : Option Lk,
      (o.bind (liftL B)).bind (liftL C) = o.bind (liftL (C.comp B hBC)) := by
    intro o
    cases o with
    | none => rfl
    | some l =>
        cases l with
        | edge e => rfl
        | name y => rfl
  apply ext
  · funext v
    show compCtrl C (B.comp A hAB) v = compCtrl (C.comp B hBC) A v
    cases hA : A.ctrl v with
    | some c =>
        rw [compCtrl_of_some _ A hA]
        exact compCtrl_of_some C (B.comp A hAB) (compCtrl_of_some B A hA)
    | none =>
        rw [compCtrl_of_none _ A hA]
        show compCtrl C (B.comp A hAB) v = compCtrl C B v
        cases hB : B.ctrl v with
        | some c =>
            rw [compCtrl_of_some C B hB]
            exact compCtrl_of_some C (B.comp A hAB) ((compCtrl_of_none B A hA).trans hB)
        | none =>
            rw [compCtrl_of_none C B hB]
            exact compCtrl_of_none C (B.comp A hAB) ((compCtrl_of_none B A hA).trans hB)
  · funext v
    show ((A.edge v || B.edge v) || C.edge v) = (A.edge v || (B.edge v || C.edge v))
    cases A.edge v <;> cases B.edge v <;> cases C.edge v <;> rfl
  · funext p
    show compLink C (B.comp A hAB) p = compLink (C.comp B hBC) A p
    cases p with
    | name x => exact hl _
    | port v i =>
        cases hA : A.ctrl v with
        | some c =>
            rw [compLink_port_of_some _ A hA,
              compLink_port_of_some C (B.comp A hAB) (compCtrl_of_some B A hA)]
            show (compLink B A (.port v i)).bind (liftL C) = _
            rw [compLink_port_of_some B A hA]
            exact hl _
        | none =>
            rw [compLink_port_of_none _ A hA]
            show compLink C (B.comp A hAB) (.port v i) = compLink C B (.port v i)
            cases hB : B.ctrl v with
            | some c =>
                rw [compLink_port_of_some C B hB,
                  compLink_port_of_some C (B.comp A hAB) ((compCtrl_of_none B A hA).trans hB)]
                show (compLink B A (.port v i)).bind (liftL C) = _
                rw [compLink_port_of_none B A hA]
            | none =>
                rw [compLink_port_of_none C B hB,
                  compLink_port_of_none C (B.comp A hAB) ((compCtrl_of_none B A hA).trans hB)]

end LiG

/-- **The precategory ´LIG** (TR-580 Def 8.3): finite sets of names,
    concrete link graphs, composition defined iff the supports are
    disjoint. -/
def LIG : PreCat.{0, 0} where
  Obj := NSet
  Hom := LiG S
  id := LiG.id
  Comp := fun B A C => ∃ h : A.Disjoint B, C = B.comp A h
  comp_fun := fun ⟨_, h⟩ ⟨_, h'⟩ => h.trans h'.symm
  id_left := fun A => ⟨LiG.disjoint_id_left A, (LiG.comp_id_left A _).symm⟩
  id_right := fun B => ⟨LiG.disjoint_id_right B, (LiG.comp_id_right B _).symm⟩
  assoc := by
    intro a b c d A B C X
    constructor
    · rintro ⟨BA, ⟨hAB, rfl⟩, ⟨hABC, rfl⟩⟩
      have ⟨hAC, hBC⟩ := (LiG.disjoint_comp_left B A hAB C).mp hABC
      have hA_BC := (LiG.disjoint_comp_right C B hBC A).mpr ⟨hAB, hAC⟩
      exact ⟨C.comp B hBC, ⟨hBC, rfl⟩, ⟨hA_BC, LiG.comp_assoc A B C hAB hABC hBC hA_BC⟩⟩
    · rintro ⟨CB, ⟨hBC, rfl⟩, ⟨hA_BC, rfl⟩⟩
      have ⟨hAB, hAC⟩ := (LiG.disjoint_comp_right C B hBC A).mp hA_BC
      have hABC := (LiG.disjoint_comp_left B A hAB C).mpr ⟨hAC, hBC⟩
      exact ⟨B.comp A hAB, ⟨hAB, rfl⟩, ⟨hABC, (LiG.comp_assoc A B C hAB hABC hBC hA_BC).symm⟩⟩

end Bigraph.Concrete

