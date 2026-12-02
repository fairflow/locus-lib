/-
  **Problems for Chapter I (Rooms, Wires and Laws): the Lean side.**

  Every answer in the problem book for Chapter I that is a fact is a
  theorem here, and every Lean problem has its solution here.  The
  problem book's page is generated from a template by a drawing tool,
  which cuts its Lean excerpts from this file by
  name and draws its figures from the terms defined here.
-/
import Bigraph.Tutorial
import Bigraph.Problems.Check
import Meta.Audit

set_option autoImplicit false

namespace Bigraph.Problems.ChI

open Bigraph Bg Bigraph.Tutorial Laws Check

/-! ## Problem I.1: decomposing the office (after Milner, Exercise 1.1) -/

/-- The names the atoms carry: `x` (twice, joined into one), `y` and `z`. -/
abbrev atomNames : NameSet Nm :=
  (((NameSet.singleton Nm.x).union (NameSet.singleton Nm.x)).union (NameSet.singleton Nm.y)).union
    (NameSet.singleton Nm.z)

/-- **The atoms**: the four nodes inside the office's rooms, each in its
    own region.  `∥`, not `⊗`, because the two agents share `x`. -/
abbrev atoms : Bg Office ε ⟨4, atomNames⟩ := ((agent .x ∥ agent .x) ∥ laptop .y) ∥ agent .z

/-- **The rooms, with holes**: the meeting room merges sites 0 and 1, the
    study holds site 2 and the lobby site 3. -/
abbrev rooms4 : Bg Office (Iface.ofWidth (Name := Nm) 4) (Iface.ofWidth 1) :=
  ((room ⋅ merge Office 2) ∣ room) ∣ room

/-- **The host**: the building around the rooms, beside the names of the
    atoms passing straight through. -/
abbrev host : Bg Office ⟨4, atomNames⟩ ⟨1, atomNames⟩ :=
  (building ⋅ rooms4 : Bg Office (Iface.ofWidth (Name := Nm) 4) (Iface.ofWidth 1)) ∥ 𝟙 (Iface.ofNames atomNames)

/-- The face the host and the atoms share lists the names `x`, `y`, `z`. -/
theorem atomNames_list : atomNames.names = [.x, .y, .z] := rfl

/-- **Theorem 4 at work**: the host on the atoms is a nesting. -/
theorem host_comp_atoms : host ◦ atoms = (building ⋅ rooms4) ⋅ atoms := rfl

/-- **Problem I.1.**  The office is the host on the atoms, as abstract
    bigraphs.  The certificate pairs the office's eight nodes with those of
    `host ◦ atoms` (positions in the two node lists); there are no edges. -/
theorem office_decomposed : ⟪office⟫ = ⟪host ◦ atoms⟫ :=
  same_of_check _ _ ⟨rfl, fun _ => Iff.rfl⟩ ⟨rfl, fun a => by cases a <;> decide⟩
    ⟨[0, 1, 4, 2, 5, 3, 6, 7], [0, 1, 3, 5, 2, 4, 6, 7], [], []⟩ (by decide)

/-- **The remark**: the two agents merged into one region, three regions
    in all. -/
abbrev atoms₃ := ((agent .x ∣ agent .x) ∥ laptop .y) ∥ agent .z

/-- Three rooms with a hole each, and no merge. -/
abbrev rooms₃ : Bg Office (Iface.ofWidth (Name := Nm) 3) (Iface.ofWidth 1) := (room ∣ room) ∣ room

/-- **The decomposition is not unique**: the office is also the building
    and three rooms nested around the three-region atoms. -/
theorem office_decomposed₃ : ⟪office⟫ = ⟪(building ⋅ rooms₃) ⋅ atoms₃⟫ :=
  same_of_check _ _ ⟨rfl, fun _ => Iff.rfl⟩ ⟨rfl, fun a => by cases a <;> decide⟩
    ⟨[0, 1, 4, 2, 5, 3, 6, 7], [0, 1, 3, 5, 2, 4, 6, 7], [], []⟩ (by decide)

/-! ## Problem I.2: composition is associative (after Milner, Exercise 2.1)

The problem's solution is the proof on paper; the law it proves is Law I.1
(`Laws.C2`), which the library proves from the concrete support
equivalence `Bg.comp_assoc`. -/

/-! ## Problem I.3: every linking is a substitution followed by closures
(after Milner, Exercise 3.1) -/

instance : Apart (Iface.ofNames xy) (Iface.ofNames (NameSet.singleton Nm.z)) := ⟨by decide⟩
instance : Apart (Iface.ofNames (NameSet.singleton Nm.y)) (Iface.ofNames (NameSet.singleton Nm.z)) :=
  ⟨by decide⟩
instance : Apart (Iface.ofNames (NameSet.singleton Nm.y)) (nm .z) := ⟨by decide⟩

/-- **The substitution** `σ = y/{x, y} ⊗ z/{z}`: `x` and `y` onto `y`, and
    `z` onto itself. -/
abbrev sigma3 := subst Office Nm.y xy ⊗ subst Office Nm.z (NameSet.singleton Nm.z)

/-- **The linking** `λ = (/y ⊗ 𝟙 ⟨0, {z}⟩) ◦ σ`: `x` and `y` closed into one
    edge, and `z` passed through. -/
abbrev link3 := (closure Office Nm.y ⊗ 𝟙 (nm .z)) ◦ sigma3

/-- `λ` has no nodes and exactly one edge. -/
theorem link3_shape : link3.finV.elems.length = 0 ∧ link3.finE.elems.length = 1 := by decide

/-- The inner names `x` and `y` are linked to the same place, and it is an
    edge; `z` is linked to an outer name. -/
theorem link3_links :
    link3.link (.inl ⟨.x, by decide⟩) = link3.link (.inl ⟨.y, by decide⟩) ∧
    (link3.link (.inl ⟨.x, by decide⟩)).isLeft = true ∧
    (link3.link (.inl ⟨.z, by decide⟩)).isRight = true := ⟨rfl, rfl, rfl⟩

/-! ## Problem I.4: nesting is associative (after Milner, Exercise 3.3)

The law is Law I.16 (`Laws.nest_assoc`); the solution is the proof on paper,
following places and links through Theorem I.4. -/

/-! ## Problem I.5: nesting never hides a name -/

/-- **Nesting keeps every outer name of what is nested.**  If `y` is an outer
    name of `G₂`, then no nesting `G₁ ⋅ G₂` is the same abstract bigraph as
    any `H` that lacks `y`: abstract bigraphs keep their names
    (`LeanSetEquiv.outer`). -/
theorem nest_ne_of_name {Ctrl Name : Type} [DecidableEq Name] {S : Sig Ctrl}
    {I J K I' L : Iface Name} (G₁ : Bg S ⟨J.width, ∅⟩ K) (G₂ : Bg S I J) (H : Bg S I' L)
    (y : Name) (hy : y ∈ J.names.names) (hL : y ∉ L.names.names) : ⟪G₁ ⋅ G₂⟫ ≠ ⟪H⟫ := by
  intro h
  exact hL (((LeanSetEquiv.outer (Quotient.exact h)).2 y).mp (NameSet.mem_union_right hy))

/-- **Theorem I.5 again**, for every container at once. -/
theorem no_nesting_hides {K : Iface Nm} (G₁ : Bg Office ⟨1, ∅⟩ K) : ⟪G₁ ⋅ agent .x⟫ ≠ ⟪hidden⟫ :=
  nest_ne_of_name G₁ (agent .x) hidden .x (by decide) (by decide)

/-! ## Problem I.6: one agent and the name `x` -/

/-- **The second answer**: the agent's link closed, beside the name `x`
    linked to nothing. -/
abbrev idleX := hidden ⊗ subst Office Nm.x ∅

/-- **The two answers differ.**  An abstract bigraph forgets idle edges but
    keeps used ones, and a support equivalence is a bijection of edges:
    `agent x` has no edge, while `idleX` has one, used by the agent's port. -/
theorem agent_ne_idleX : ⟪agent .x⟫ ≠ ⟪idleX⟫ := by
  intro h
  obtain ⟨_, _, ⟨e⟩⟩ := Quotient.exact h
  have hpos : 0 < (Bg.lean idleX).finE.elems.length := by decide
  obtain ⟨u, -⟩ := List.exists_mem_of_length_pos hpos
  have hu := (Bg.lean (agent Nm.x)).finE.complete (e.edgeFrom u)
  have h0 : (Bg.lean (agent Nm.x)).finE.elems.length = 0 := by decide
  rw [List.length_eq_zero_iff] at h0
  rw [h0] at hu
  exact List.not_mem_nil hu

/-! ## Problem I.7: a context is a composition (after Milner, Exercise 2.2) -/

/-- **An instance**: the context `laptop y ⊗ (roomOn x ◦ [·])` applied to the
    agent is the composition of `laptop y ⊗ roomOn x` with it.  Search and
    check in one step. -/
theorem context_is_comp :
    ⟪laptop .y ⊗ (roomOn .x ◦ agent .x)⟫ = ⟪(laptop .y ⊗ roomOn .x) ◦ agent .x⟫ :=
  same_of_search _ _ (by decide) (by decide) (by decide)

/-! ## Problem I.8: occurrence (after Milner, Exercise 3.2) -/

/-- The names of the other three atoms. -/
abbrev xxy : NameSet Nm :=
  ((NameSet.singleton Nm.x).union (NameSet.singleton Nm.x)).union (NameSet.singleton Nm.y)

/-- `C₀`: the other three atoms, the two agents on `x` and the laptop. -/
abbrev occC0 : Bg Office ε ⟨3, xxy⟩ := (agent .x ∥ agent .x) ∥ laptop .y

instance : Apart (⟨1, NameSet.singleton Nm.z⟩ : Iface Nm) ⟨3, xxy⟩ := ⟨by decide⟩

/-- The rooms with holes, the lobby first: site 0 in the lobby, sites 1 and
    2 merged in the meeting room, site 3 in the study. -/
abbrev rooms4' : Bg Office (Iface.ofWidth (Name := Nm) 4) (Iface.ofWidth 1) :=
  (room ∣ (room ⋅ merge Office 2)) ∣ room

/-- The names of `agent z ⊗ 𝟙 ⟨3, {x, y}⟩`. -/
abbrev occN : NameSet Nm := ((⟨1, NameSet.singleton Nm.z⟩ : Iface Nm) ⊗ᵢ ⟨3, xxy⟩).names

/-- `C₁`: the building around the rooms, beside the names. -/
abbrev occC1 : Bg Office ((⟨1, NameSet.singleton Nm.z⟩ : Iface Nm) ⊗ᵢ ⟨3, xxy⟩) ⟨1, occN⟩ :=
  (building ⋅ rooms4' : Bg Office (Iface.ofWidth (Name := Nm) 4) (Iface.ofWidth 1)) ∥
    𝟙 (Iface.ofNames occN)

/-- **The lobby's agent occurs in the office**:
    `office = C₁ ◦ (agent z ⊗ 𝟙 ⟨3, {x, y}⟩) ◦ C₀`. -/
theorem agent_z_occurs :
    ⟪office⟫ = ⟪occC1 ◦ (agent .z ⊗ 𝟙 (⟨3, xxy⟩ : Iface Nm)) ◦ occC0⟫ :=
  same_of_search _ _ (by decide) (by decide) (by decide)

/-- `D`: the office with a hole in the lobby, `C₁ ◦ (𝟙 ⟨1, {z}⟩ ⊗ C₀)`, as
    Problem I.8(b) builds it from a ground occurrence. -/
abbrev occD := occC1 ◦ (𝟙 (reg .z) ⊗ occC0)

/-- **Problem I.8(d)**: the agent and the office are ground, so no identity
    is needed: `office = D ◦ agent z`. -/
theorem office_ground : ⟪office⟫ = ⟪occD ◦ agent .z⟫ :=
  same_of_search _ _ (by decide) (by decide) (by decide)

/-- **Problem I.8(e)**: the room occurs in the meeting room with
    `I = ⟨0, {x}⟩`; the identity carries `x` past the room. -/
theorem room_in_meeting :
    ⟪meeting⟫ = ⟪𝟙 (Iface.ofWidth 1 ⊗ᵢ nm .x) ◦ (room ⊗ 𝟙 (nm .x)) ◦ (agent .x ∣ agent .x)⟫ :=
  same_of_search _ _ (by decide) (by decide) (by decide)

/-! ## Supplementary problems: the answers Lean checks -/

/-- Problem I.9(a): `agent x ⊗ laptop y : ε → ⟨2, {x, y}⟩`. -/
abbrev ans9a : Bg Office ε ⟨2, xy⟩ := agent .x ⊗ laptop .y

/-- Problem I.9(b): refused, because the outer names overlap. -/
theorem ans9b : ¬ NameSet.Disjoint (NameSet.singleton Nm.x) (NameSet.singleton Nm.x) := by decide

/-- Problem I.9(c): refused, because the faces differ: the room has no
    inner names, and the agent has the outer name `x`. -/
theorem ans9c : (Iface.ofWidth 1 : Iface Nm) ≠ ⟨1, NameSet.singleton Nm.x⟩ :=
  fun h => absurd (congrArg (fun I => I.names.names) h) (by decide)

/-- Problem I.9(d): `roomOn x ◦ agent x : ε → ⟨1, {x}⟩`. -/
abbrev ans9d : Bg Office ε (reg .x) := roomOn .x ◦ agent .x

/-- Problem I.9(e): `agent x ∥ laptop x : ε → ⟨2, {x}⟩`, one name shared. -/
abbrev ans9e : Bg Office ε ⟨2, NameSet.singleton Nm.x⟩ := agent .x ∥ laptop .x

/-- Problem I.11: Law I.2 on the agent.  The search finds the bijection the
    problem asks for: node 0 to node 0, and no edges. -/
theorem id_agent : ⟪𝟙 (reg .x) ◦ agent .x⟫ = ⟪agent .x⟫ :=
  same_of_search _ _ (by decide) (by decide) (by decide)

/-- Problem I.12: `joined` has no edge; `hidden` has one, and it is used. -/
theorem joined_hidden_edges :
    joined.finE.elems.length = 0 ∧ (Bg.lean hidden).finE.elems.length = 1 := by decide

/-- Problem I.13(a): `γ ⟨2, ∅⟩ ⟨1, ∅⟩` puts sites 0 and 1 in regions 1 and 2,
    and site 2 in region 0. -/
theorem gamma21 :
    (γ (Iface.ofWidth (Name := Nm) 2) (Iface.ofWidth 1) : Bg Office _ _).prnt (.inl ⟨0, by decide⟩)
      = .inr ⟨1, by decide⟩ ∧
    (γ (Iface.ofWidth (Name := Nm) 2) (Iface.ofWidth 1) : Bg Office _ _).prnt (.inl ⟨1, by decide⟩)
      = .inr ⟨2, by decide⟩ ∧
    (γ (Iface.ofWidth (Name := Nm) 2) (Iface.ofWidth 1) : Bg Office _ _).prnt (.inl ⟨2, by decide⟩)
      = .inr ⟨0, by decide⟩ := ⟨rfl, rfl, rfl⟩

/-- Problem I.14(a): the name a closed link was closed under does not matter. -/
theorem hidden_rename : ⟪hidden⟫ = ⟪(𝟙 (Iface.ofWidth 1) ⊗ closure Office Nm.y) ◦ agent .y⟫ :=
  same_of_search _ _ (by decide) (by decide) (by decide)

/-- Problem I.14(b): an idle edge beside `hidden` changes nothing. -/
theorem hidden_idle : ⟪hidden⟫ = ⟪hidden ⊗ (closure Office Nm.x ◦ subst Office Nm.x ∅)⟫ :=
  same_of_search_lean _ _ (by decide) (by decide) (by decide)

/-- Problem I.16: three of the four placings `⟨2, ∅⟩ → ⟨2, ∅⟩`, by where
    they put their sites; the fourth is the identity. -/
theorem placings :
    (merge Office 2 ⊗ (𝟏 : Bg Office (Iface.ofWidth (Name := Nm) 0) _)).prnt (.inl ⟨0, by decide⟩)
      = .inr ⟨0, by decide⟩ ∧
    (merge Office 2 ⊗ (𝟏 : Bg Office (Iface.ofWidth (Name := Nm) 0) _)).prnt (.inl ⟨1, by decide⟩)
      = .inr ⟨0, by decide⟩ ∧
    ((𝟏 : Bg Office (Iface.ofWidth (Name := Nm) 0) _) ⊗ merge Office 2).prnt (.inl ⟨0, by decide⟩)
      = .inr ⟨1, by decide⟩ ∧
    ((𝟏 : Bg Office (Iface.ofWidth (Name := Nm) 0) _) ⊗ merge Office 2).prnt (.inl ⟨1, by decide⟩)
      = .inr ⟨1, by decide⟩ ∧
    (γ (Iface.ofWidth (Name := Nm) 1) (Iface.ofWidth 1) : Bg Office _ _).prnt (.inl ⟨0, by decide⟩)
      = .inr ⟨1, by decide⟩ ∧
    (γ (Iface.ofWidth (Name := Nm) 1) (Iface.ofWidth 1) : Bg Office _ _).prnt (.inl ⟨1, by decide⟩)
      = .inr ⟨0, by decide⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Problem I.17(a): two agents on one name, in parallel. -/
abbrev twoAgents := agent .x ∥ agent .x

/-- Problem I.16(b): `y/{x} ∥ z/{x}` is refused.  The two share the inner
    name `x` and link it to different outer names, so the side condition of
    `∥` fails. -/
theorem par_refused :
    ¬ ITO (subst Office Nm.y (NameSet.singleton Nm.x)) (subst Office Nm.z (NameSet.singleton Nm.x)) := by
  intro h
  obtain ⟨y₁, y₂, he, -, -⟩ := h ⟨.x, by decide⟩ ⟨.x, by decide⟩ rfl
  have h1 := List.mem_singleton.mp y₁.property
  have h2 := List.mem_singleton.mp y₂.property
  rw [h1, h2] at he
  exact absurd he (by decide)

/-- Problem I.17: the study and the lobby without nesting (Theorem I.4). -/
theorem study_lobby_comp :
    study = (room ∥ 𝟙 (nm .y)) ◦ laptop .y ∧ lobby = (room ∥ 𝟙 (nm .z)) ◦ agent .z := ⟨rfl, rfl⟩

/-- Problem I.18(a): interchange read from left to right.  This composite is
    defined, because `⟨1, {x}⟩ ⊗ᵢ ⟨1, ∅⟩` and `⟨1, ∅⟩ ⊗ᵢ ⟨1, {x}⟩` are one
    interface; but `room ◦ agent x` is not (`ans9c`). -/
abbrev swapTensor := (room ⊗ roomOn .x) ◦ (agent .x ⊗ hidden)

/-- Problem I.18(b): the same for `∥`; here `room ◦ laptop x` is the factor
    that is not defined. -/
abbrev swapPar := (roomOn .x ∥ room) ◦ (agent .x ∥ laptop .x)

/-- Problem I.19(b): the study, with a room that carries `y` through. -/
theorem study_roomOn : ⟪study⟫ = ⟪roomOn .y ◦ laptop .y⟫ :=
  same_of_search _ _ (by decide) (by decide) (by decide)

/-- Problem I.20: the closure's edge is used, but in `/x ◦ x` the same edge
    is idle, so leaning discards it. -/
theorem idle_by_composition :
    (Bg.lean (closure Office Nm.x)).finE.elems.length = 1 ∧
    (closure Office Nm.x ◦ subst Office Nm.x ∅).finE.elems.length = 1 ∧
    (Bg.lean (closure Office Nm.x ◦ subst Office Nm.x ∅)).finE.elems.length = 0 := by decide

/-- Problem I.23: a symmetry turns `agent x ∥ laptop y` into
    `laptop y ∥ agent x`. -/
theorem gamma_par : ⟪γ (reg .x) (reg .y) ◦ (agent .x ∥ laptop .y)⟫ = ⟪laptop .y ∥ agent .x⟫ :=
  same_of_search _ _ (by decide) (by decide) (by decide)

/-- Problem I.26: merging three sites in two stages is merging them at once. -/
theorem merge_stages :
    ⟪merge Office 2 ◦ (merge Office 2 ⊗ 𝟙 (Iface.ofWidth (Name := Nm) 1))⟫
      = ⟪(merge Office 3 : Bg Office (Iface.ofWidth (Name := Nm) 3) _)⟫ ∧
    ⟪merge Office 2 ◦ (𝟙 (Iface.ofWidth (Name := Nm) 1) ⊗ merge Office 2)⟫
      = ⟪(merge Office 3 : Bg Office (Iface.ofWidth (Name := Nm) 3) _)⟫ :=
  ⟨same_of_search _ _ (by decide) (by decide) (by decide),
   same_of_search _ _ (by decide) (by decide) (by decide)⟩

/-- Problem I.27: one site, so the two must first share a region. -/
abbrev nestMerged := room ⋅ (agent .x ∣ laptop .x)

/-- Problem I.28: the meeting room with nesting and the merge product
    unfolded: a room carrying `x`, a merge, and two agents in parallel. -/
theorem meeting_unfolded :
    ⟪meeting⟫ = ⟪roomOn .x ◦ (merge Office 2 ⊗ 𝟙 (nm .x)) ◦ (agent .x ∥ agent .x)⟫ :=
  same_of_search _ _ (by decide) (by decide) (by decide)

/-- Problem I.28: which abstract composites are defined. -/
theorem meets :
    ⟪room⟫ ⊚ ⟪laptop .y⟫ = none ∧ ⟪roomOn .x⟫ ⊚ ⟪laptop .y⟫ = none ∧
    ⟪roomOn .y⟫ ⊚ ⟪laptop .y⟫ = some ⟪roomOn .y ◦ laptop .y⟫ :=
  ⟨by decide, by decide, Abstract.comp_mk _ _⟩

end Bigraph.Problems.ChI

#axioms_within Bigraph.Problems.ChI.office_decomposed [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.office_decomposed₃ [propext, Quot.sound]
#axioms_within Bigraph.Bg.Check.same_of_check [propext, Quot.sound]
#axioms_within Bigraph.Bg.Check.same_of_check_lean [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.link3_shape [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.link3_links [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.nest_ne_of_name [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.no_nesting_hides [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.agent_ne_idleX [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.context_is_comp [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.agent_z_occurs [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.office_ground [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.room_in_meeting [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.id_agent [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.placings [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.study_roomOn [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.meeting_unfolded [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.ans9b [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.ans9c [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.joined_hidden_edges [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.gamma21 [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.hidden_rename [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.hidden_idle [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.par_refused [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.study_lobby_comp [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.idle_by_composition [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.gamma_par [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.merge_stages [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.meets [propext, Quot.sound]
