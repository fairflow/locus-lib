/-
  The worked examples of the bigraph tutorial (Chapter I), kernel-checked.

  Documentation is derived from the Lean, never kept beside it.  Every
  equation the tutorial draws is a theorem below, named
  in the figure that draws it, and `office_obeys_every_law` is the one
  scene on which all of them hold at once.
-/
import Bigraph.Laws
import Bigraph.Render

namespace Bigraph.Tutorial

open Bigraph Bg Laws

/-! ## The cast -/

/-- Three names: two calls and a network, say. -/
inductive Nm | x | y | z
deriving DecidableEq, Repr

/-- A name prints as its constructor: `Nm.x` is `x`.  Written out rather
    than cut from `repr`, because the core string functions depend on
    `Classical.choice`; the `#guard` below checks it against `repr`. -/
instance : ToString Nm := ⟨fun | .x => "x" | .y => "y" | .z => "z"⟩

#guard [Nm.x, .y, .z].all fun a => toString a == ((repr a).pretty.splitOn ".").getLast!

/-- Four controls.  `building` and `room` contain things; `agent` and
    `laptop` are atomic, with one port each. -/
inductive Ctl | building | room | agent | laptop
deriving DecidableEq, Repr

/-- A control prints as its constructor: `Ctl.room` is `room`, checked
    against `repr` as for `Nm`. -/
instance : ToString Ctl :=
  ⟨fun | .building => "building" | .room => "room" | .agent => "agent" | .laptop => "laptop"⟩

#guard [Ctl.building, .room, .agent, .laptop].all fun c =>
  toString c == ((repr c).pretty.splitOn ".").getLast!

abbrev Office : Sig Ctl where
  ar := fun | .building => 0 | .room => 0 | .agent => 1 | .laptop => 1
  atomic := fun | .building => false | .room => false | .agent => true | .laptop => true
  active := fun _ _ => true

/-! ## Two elementary shapes (TR-580 §9)

An **ion** `K : 1 → 1` is one node with one site inside it; an **atom**
`K_y : ε → ⟨1,{y}⟩` is one node with no site and every port on `y`. -/

section Shapes
variable {Ctrl Name : Type} (S : Sig Ctrl)

def ion (K : Ctrl) (h0 : S.ar K = 0) (hK : S.atomic K = false) :
    Bg S (Iface.ofWidth (Name := Name) 1) (Iface.ofWidth 1) where
  V := Unit
  E := Empty
  finV := LinkGraph.unitFin
  finE := PlaceGraph.emptyFin
  ctrl := fun _ => K
  prnt := fun
    | .inl _ => .inl ()
    | .inr _ => .inr ⟨0, Nat.one_pos⟩
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨_, i⟩ => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt h0)).elim
  acyclic := fun v => ⟨v, fun _ h => nomatch h⟩
  atomic_childless := fun _ _ _ => hK

def atom (K : Ctrl) (y : Name) : Bg S Iface.origin ⟨1, NameSet.singleton y⟩ where
  V := Unit
  E := Empty
  finV := LinkGraph.unitFin
  finE := PlaceGraph.emptyFin
  ctrl := fun _ => K
  prnt := fun
    | .inl s => s.elim0
    | .inr _ => .inr ⟨0, Nat.one_pos⟩
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr _ => .inr ⟨y, List.mem_singleton_self y⟩
  acyclic := fun v => ⟨v, fun _ h => nomatch h⟩
  atomic_childless := fun _ w h => match w, h with
    | .inl s, _ => s.elim0

end Shapes

abbrev building : Bg Office (Iface.ofWidth (Name := Nm) 1) (Iface.ofWidth 1) :=
  ion Office .building rfl rfl
abbrev room : Bg Office (Iface.ofWidth (Name := Nm) 1) (Iface.ofWidth 1) :=
  ion Office .room rfl rfl
abbrev agent (a : Nm) : Bg Office Iface.origin ⟨1, NameSet.singleton a⟩ := atom Office .agent a
abbrev laptop (a : Nm) : Bg Office Iface.origin ⟨1, NameSet.singleton a⟩ := atom Office .laptop a

/-- `⟨0,{a}⟩` — the name `a` alone, no region. -/
abbrev nm (a : Nm) : Iface Nm := ⟨0, NameSet.singleton a⟩
/-- `⟨1,{a}⟩` — one region, and the name `a`. -/
abbrev reg (a : Nm) : Iface Nm := ⟨1, NameSet.singleton a⟩

/-- A room the name `a` passes through: TR-580's `K ⊗ id_Y`, the context
    a discrete molecule is made with. -/
abbrev roomOn (a : Nm) := room ⊗ 𝟙 (nm a)
abbrev buildingOn (a : Nm) := building ⊗ 𝟙 (nm a)

/-! Distinct names are `Apart`; search does the rest. -/

class Distinct (a b : Nm) : Prop where
  ne : a ≠ b

instance : Distinct .x .y := ⟨by decide⟩
instance : Distinct .y .x := ⟨by decide⟩
instance : Distinct .x .z := ⟨by decide⟩
instance : Distinct .z .x := ⟨by decide⟩
instance : Distinct .y .z := ⟨by decide⟩
instance : Distinct .z .y := ⟨by decide⟩

instance {a b : Nm} {m n : Nat} [h : Distinct a b] :
    Apart (⟨m, NameSet.singleton a⟩ : Iface Nm) ⟨n, NameSet.singleton b⟩ :=
  ⟨fun _ ha hb => h.ne ((List.mem_singleton.mp ha).symm.trans (List.mem_singleton.mp hb))⟩

/-! ## How names meet in a composition

In `H ◦ G` each outer name of `G` is glued to the inner name of `H` with
the same spelling, and `H` decides where it goes from there: straight up
(an identity), onto another name (a substitution), or into an edge (a
closure). -/

/-- The names `x` and `y`, as one set. -/
abbrev xy : NameSet Nm := ⟨[.x, .y], by decide⟩

/-- The identity on two regions and the names `x`, `y`. -/
abbrev id2 : Bg Office ⟨2, xy⟩ ⟨2, xy⟩ := 𝟙 ⟨2, xy⟩

/-- Two names joined: the agent's `x` and the laptop's `y` both become `z`. -/
abbrev joined := (𝟙 (Iface.ofWidth 2) ⊗ subst Office Nm.z xy) ◦ (agent .x ⊗ laptop .y)

/-- A name closed: the agent's call `x` becomes private, an edge. -/
abbrev hidden := (𝟙 (Iface.ofWidth 1) ⊗ closure Office Nm.x) ◦ agent .x

/-! ## Composition and nesting -/

/-- **Nesting is composition**, by definition: `G₁ ⋅ G₂` is
    `(G₁ ∥ 𝟙 ⟨0, o₂⟩) ◦ G₂`, where `o₂` is the outer names of `G₂`. -/
theorem nesting_is_composition {C N : Type} [DecidableEq N] {S : Sig C} {I J K : Iface N}
    (G₁ : Bg S ⟨J.width, ∅⟩ K) (G₂ : Bg S I J) :
    G₁ ⋅ G₂ = (G₁ ∥ 𝟙 (Iface.ofNames J.names)) ◦ G₂ := rfl

/-- **Composition is not nesting**: `hidden` closes the name `x`, and no
    nesting of `agent x` can, because nesting passes `x` up. -/
theorem nesting_cannot_close {K : Iface Nm} (G₁ : Bg Office ⟨1, ∅⟩ K) :
    ⟪G₁ ⋅ agent .x⟫ ≠ ⟪hidden⟫ := by
  intro h
  have hx := ((LeanSetEquiv.outer (Quotient.exact h)).2 .x).mp
    (NameSet.mem_union_right (List.mem_singleton_self _))
  simp [Iface.tensor', Iface.tensor, NameSet.dunion, Iface.ofWidth, Iface.origin,
    NameSet.empty] at hx

/-! ## What an abstract bigraph forgets, and what it keeps

`⟪G⟫` forgets the identities of nodes and edges, and idle edges.  It keeps
both interfaces, names included, and that is what makes abstract
composition definable. -/

/-- Faces that meet: the abstract composite is the class of the composite. -/
theorem ex_meet : ⟪roomOn .x⟫ ⊚ ⟪agent .x⟫ = some ⟪roomOn .x ◦ agent .x⟫ :=
  Abstract.comp_mk _ _

/-- Faces that do not meet: undefined. -/
theorem ex_no_meet : ⟪roomOn .x⟫ ⊚ ⟪agent .y⟫ = none := by decide

/-- An abstract bigraph keeps its names. -/
theorem ex_names_kept : ⟪agent .x⟫ ≠ ⟪agent .y⟫ := by
  intro h
  have hx := ((LeanSetEquiv.outer (Quotient.exact h)).2 .x).mp (List.mem_singleton_self _)
  exact absurd hx (by decide)

/-! ## Name order is in the types, not in the bigraphs -/

/-- `γ` on two names is the identity: its faces list `x`, `y` in two
    orders, which abstractly are one set. -/
theorem ex_gamma_names : ⟪γ (nm .x) (nm .y)⟫ = (⟪𝟙 (nm .x ⊗ᵢ nm .y)⟫ : Abstract Office Nm) :=
  Quotient.sound (setEquiv_symmetry_id Office (NameSet.singleton Nm.x) (NameSet.singleton Nm.y) _ _).toLean

/-- So abstractly they compose, although concretely the two orders do not
    (`LocusGate/Bigraph.lean`). -/
theorem ex_gamma_compose :
    (⟪𝟙 (nm .x ⊗ᵢ nm .y)⟫ ⊚ ⟪γ (nm .x) (nm .y)⟫ : Option (Abstract Office Nm))
      = some ⟪𝟙 (nm .x ⊗ᵢ nm .y)⟫ := by
  rw [ex_gamma_names, Abstract.comp_mk, Abstract.id_comp]

/-! ## Idle edges -/

/-- TR-580's link axiom on the office's names: close the call `x` with
    nobody on it, and nothing is left. -/
theorem ex_close_idle :
    ⟪closure Office Nm.x ◦ subst Office Nm.x ∅⟫ = (⟪𝟙 ε⟫ : Abstract Office Nm) :=
  close_idle _

/-- …which BiCoq's ≏, counting the idle edge, does not identify. -/
theorem ex_close_idle_bicoq :
    ¬ SetEquiv ⟨_, _, closure Office Nm.x ◦ subst Office Nm.x ∅⟩ ⟨_, _, (𝟙 ε : Bg Office ε ε)⟩ :=
  not_setEquiv_closure_idle _

/-! ## One example per law -/

/-- (C2) an agent, in a room, in a building — grouped two ways. -/
theorem ex_C2 :
    ⟪buildingOn .x ◦ (roomOn .x ◦ agent .x)⟫ = ⟪(buildingOn .x ◦ roomOn .x) ◦ agent .x⟫ :=
  C2 _ _ _

/-- (C3) the identity changes nothing, on either side. -/
theorem ex_C3_left : ⟪𝟙 (reg .x) ◦ agent .x⟫ = ⟪agent .x⟫ := C3_left _
theorem ex_C3_right : ⟪agent .x ◦ 𝟙 ε⟫ = ⟪agent .x⟫ := C3_right _

/-- (M1) three things side by side — bracketed two ways. -/
theorem ex_M1 : ⟪(agent .x ⊗ laptop .y) ⊗ agent .z⟫ = ⟪agent .x ⊗ (laptop .y ⊗ agent .z)⟫ :=
  M1 _ _ _

/-- (M2) nothing, beside something. -/
theorem ex_M2_left : ⟪𝟙 ε ⊗ agent .x⟫ = ⟪agent .x⟫ := M2_left _
theorem ex_M2_right : ⟪agent .x ⊗ 𝟙 ε⟫ = ⟪agent .x⟫ := M2_right _

/-- (M3) fill two rooms then set them side by side, or set them side by
    side then fill both. -/
theorem ex_M3 :
    ⟪(roomOn .x ◦ agent .x) ⊗ (roomOn .y ◦ laptop .y)⟫
      = ⟪(roomOn .x ⊗ roomOn .y) ◦ (agent .x ⊗ laptop .y)⟫ :=
  M3 _ _ _ _

/-- (S1) swapping a region with nothing does nothing. -/
theorem ex_S1 : ⟪γ (reg .x) ε⟫ = (⟪𝟙 (reg .x)⟫ : Abstract Office Nm) := S1

/-- (S2) swapping twice is not swapping. -/
theorem ex_S2 : ⟪γ (reg .y) (reg .x) ◦ γ (reg .x) (reg .y)⟫
    = (⟪𝟙 (reg .x ⊗ᵢ reg .y)⟫ : Abstract Office Nm) := S2

/-- (S3) make two things then swap them, or swap the (empty) places first. -/
theorem ex_S3 : ⟪γ (reg .x) (reg .y) ◦ (agent .x ⊗ laptop .y)⟫
    = ⟪(laptop .y ⊗ agent .x) ◦ γ ε ε⟫ := S3 _ _

/-- (S4) moving the third region past the first two at once, or past one
    at a time. -/
theorem ex_S4 :
    (⟪γ (reg .x) (reg .z) ⊗ 𝟙 (reg .y)⟫ ⊚ ⟪𝟙 (reg .x) ⊗ γ (reg .y) (reg .z)⟫
      : Option (Abstract Office Nm)) = some ⟪γ (reg .x ⊗ᵢ reg .y) (reg .z)⟫ := S4

/-- (∥ is ⊗) when the names are disjoint, parallel product is the tensor. -/
theorem ex_par_tensor : ⟪agent .x ∥ laptop .y⟫ = ⟪agent .x ⊗ laptop .y⟫ := par_tensor _ _

/-- (∥ unit) nothing, in parallel. -/
theorem ex_par_unit_left : ⟪𝟙 ε ∥ agent .x⟫ = ⟪agent .x⟫ := par_unit_left _
theorem ex_par_unit_right : ⟪agent .x ∥ 𝟙 ε⟫ = ⟪agent .x⟫ := par_unit_right _

/-- (∥ assoc) two agents SHARING the call `x` — which `⊗` would refuse. -/
theorem ex_par_assoc :
    ⟪(agent .x ∥ agent .x) ∥ laptop .y⟫ = ⟪agent .x ∥ (agent .x ∥ laptop .y)⟫ :=
  par_assoc _ _ _

/-- The meeting: a room with two agents on one call. -/
abbrev meeting := room ⋅ (agent .x ∣ agent .x)

/-- (∣ unit) an empty region, merged in, adds nothing. -/
theorem ex_merge_unit_left : ⟪𝟏 ∣ meeting⟫ = ⟪meeting⟫ := merge_unit_left _
theorem ex_merge_unit_right : ⟪meeting ∣ 𝟏⟫ = ⟪meeting⟫ := merge_unit_right _

/-- (∣ assoc) siblings in one region, gathered two ways. -/
theorem ex_merge_assoc :
    ⟪(agent .x ∣ agent .x) ∣ laptop .y⟫ = ⟪agent .x ∣ (agent .x ∣ laptop .y)⟫ :=
  merge_assoc _ _ _

/-- (⋅ unit) nesting in an empty wrapper, or nesting nothing. -/
theorem ex_nest_unit_left : ⟪𝟙 (Iface.ofWidth 1) ⋅ agent .x⟫ = ⟪agent .x⟫ :=
  nest_unit_left _
theorem ex_nest_unit_right : ⟪room ⋅ 𝟙 (Iface.ofWidth 1)⟫ = ⟪room⟫ := nest_unit_right _

/-- (⋅ assoc) an agent in a room in a building — and the agent's call `x`
    reaches the top either way. -/
theorem ex_nest_assoc : ⟪(building ⋅ room) ⋅ agent .x⟫ = ⟪building ⋅ (room ⋅ agent .x)⟫ :=
  nest_assoc _ _ _

/-! ## One scene, every law

The office: a building with three rooms — a meeting (two agents on call
`x`), a study (a laptop on network `y`), a lobby (an agent on call `z`).
Every example above is about this cast, and the conjunction below is all
twenty-one laws holding on it at once. -/

abbrev study := room ⋅ laptop .y
abbrev lobby := room ⋅ agent .z
abbrev office := building ⋅ ((meeting ∣ study) ∣ lobby)

theorem office_obeys_every_law :
    -- the category
    ⟪buildingOn .x ◦ (roomOn .x ◦ agent .x)⟫ = ⟪(buildingOn .x ◦ roomOn .x) ◦ agent .x⟫ ∧
    ⟪𝟙 (reg .x) ◦ agent .x⟫ = ⟪agent .x⟫ ∧ ⟪agent .x ◦ 𝟙 ε⟫ = ⟪agent .x⟫ ∧
    -- the tensor
    ⟪(agent .x ⊗ laptop .y) ⊗ agent .z⟫ = ⟪agent .x ⊗ (laptop .y ⊗ agent .z)⟫ ∧
    ⟪𝟙 ε ⊗ agent .x⟫ = ⟪agent .x⟫ ∧ ⟪agent .x ⊗ 𝟙 ε⟫ = ⟪agent .x⟫ ∧
    ⟪(roomOn .x ◦ agent .x) ⊗ (roomOn .y ◦ laptop .y)⟫
      = ⟪(roomOn .x ⊗ roomOn .y) ◦ (agent .x ⊗ laptop .y)⟫ ∧
    -- the symmetry
    ⟪γ (reg .x) ε⟫ = (⟪𝟙 (reg .x)⟫ : Abstract Office Nm) ∧
    ⟪γ (reg .y) (reg .x) ◦ γ (reg .x) (reg .y)⟫ = (⟪𝟙 (reg .x ⊗ᵢ reg .y)⟫ : Abstract Office Nm) ∧
    ⟪γ (reg .x) (reg .y) ◦ (agent .x ⊗ laptop .y)⟫ = ⟪(laptop .y ⊗ agent .x) ◦ γ ε ε⟫ ∧
    (⟪γ (reg .x) (reg .z) ⊗ 𝟙 (reg .y)⟫ ⊚ ⟪𝟙 (reg .x) ⊗ γ (reg .y) (reg .z)⟫
      : Option (Abstract Office Nm)) = some ⟪γ (reg .x ⊗ᵢ reg .y) (reg .z)⟫ ∧
    -- parallel, merge, nest
    ⟪agent .x ∥ laptop .y⟫ = ⟪agent .x ⊗ laptop .y⟫ ∧
    ⟪𝟙 ε ∥ agent .x⟫ = ⟪agent .x⟫ ∧ ⟪agent .x ∥ 𝟙 ε⟫ = ⟪agent .x⟫ ∧
    ⟪(agent .x ∥ agent .x) ∥ laptop .y⟫ = ⟪agent .x ∥ (agent .x ∥ laptop .y)⟫ ∧
    ⟪𝟏 ∣ meeting⟫ = ⟪meeting⟫ ∧ ⟪meeting ∣ 𝟏⟫ = ⟪meeting⟫ ∧
    ⟪(agent .x ∣ agent .x) ∣ laptop .y⟫ = ⟪agent .x ∣ (agent .x ∣ laptop .y)⟫ ∧
    ⟪𝟙 (Iface.ofWidth 1) ⋅ agent .x⟫ = ⟪agent .x⟫ ∧ ⟪room ⋅ 𝟙 (Iface.ofWidth 1)⟫ = ⟪room⟫ ∧
    ⟪(building ⋅ room) ⋅ agent .x⟫ = ⟪building ⋅ (room ⋅ agent .x)⟫ :=
  ⟨ex_C2, ex_C3_left, ex_C3_right, ex_M1, ex_M2_left, ex_M2_right, ex_M3,
   ex_S1, ex_S2, ex_S3, ex_S4,
   ex_par_tensor, ex_par_unit_left, ex_par_unit_right, ex_par_assoc,
   ex_merge_unit_left, ex_merge_unit_right, ex_merge_assoc,
   ex_nest_unit_left, ex_nest_unit_right, ex_nest_assoc⟩

end Bigraph.Tutorial
