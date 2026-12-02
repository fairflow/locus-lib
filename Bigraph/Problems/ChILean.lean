/-
  **Problems in Lean for Chapter I** (Problems I.29–I.36 of
  the problem book for Chapter I): the solutions.

  Each theorem below is a problem of the book, with its solution.  The
  exercise file `Bigraph/Problems/Exercises/ChI.lean`, which students work
  in, is cut from this one by `scripts/blank_exercises.py`: every theorem
  keeps its statement and loses its proof to `sorry`, and nothing else
  changes.  So the statements a student sees are these, checked here.
-/
import Bigraph.Problems.ChI
import Meta.Audit

set_option autoImplicit false

namespace Bigraph.Problems.ChI

open Bigraph Bg Bigraph.Tutorial Laws Check

/-- **Problem I.29 (Controls are kept).** An agent is not a laptop, even on
    the same name. -/
theorem agent_ne_laptop : ⟪agent .x⟫ ≠ ⟪laptop .x⟫ := by
  -- The node bijection of an equivalence preserves controls.
  intro h
  obtain ⟨_, _, ⟨e⟩⟩ := Quotient.exact h
  have := e.ctrl_eq ()
  revert this
  generalize e.nodeTo () = v
  intro hv
  cases v
  exact absurd hv (by decide)

/-- **Problem I.30 (Idle names are kept).** The second answer to Problem I.6
    is not `hidden`. -/
theorem idleX_ne_hidden : ⟪idleX⟫ ≠ ⟪hidden⟫ := by
  -- Its idle outer name `x` is part of its face, and the face is kept.
  intro h
  have hx := ((LeanSetEquiv.outer (Quotient.exact h)).2 .x).mp (by decide)
  exact absurd hx (by decide)

/-- **Problem I.31 (Which rooms take which laptops).** The room carrying `a`
    takes the laptop on `b` exactly when `a = b`. -/
theorem roomOn_takes_laptop (a b : Nm) : (⟪roomOn a⟫ ⊚ ⟪laptop b⟫).isSome ↔ a = b := by
  cases a <;> cases b <;> decide

/-- **Problem I.32(a) (A certificate by hand).** Problem I.11's equation, by
    `same_of_check` with a certificate written by hand. -/
theorem cert_id_agent : ⟪𝟙 (reg .x) ◦ agent .x⟫ = ⟪agent .x⟫ :=
  -- Node 0 to node 0, and no edges: Problem I.11's bijection.
  same_of_check _ _ (by decide) (by decide) ⟨[0], [0], [], []⟩ (by decide)

/-- **Problem I.32(b).** Problem I.24(a)'s equation, likewise. -/
theorem cert_gamma_par : ⟪γ (reg .x) (reg .y) ◦ (agent .x ∥ laptop .y)⟫ = ⟪laptop .y ∥ agent .x⟫ :=
  -- The agent, node 0 on the left, is node 1 on the right; the laptop the
  -- other way round.
  same_of_check _ _ (by decide) (by decide) ⟨[1, 0], [1, 0], [], []⟩ (by decide)

/-- **Problem I.33 (Places are kept).** The symmetry on two regions is not
    the identity, even abstractly. -/
theorem gamma_ne_id : ⟪γ (reg .x) (reg .y)⟫ ≠ (⟪𝟙 (reg .x ⊗ᵢ reg .y)⟫ : Abstract Office Nm) := by
  -- Site 0 lies in region 1 on one side and in region 0 on the other, and
  -- the equivalences keep place numbers.
  intro h
  obtain ⟨hI, hJ, ⟨e⟩⟩ := Quotient.exact h
  have h0 := e.prnt_eq (.inl ⟨0, by decide⟩)
  change Sum.inr (⟨0, by decide⟩ : Fin 2) = Sum.inr ⟨1, by decide⟩ at h0
  exact absurd (congrArg Fin.val (Sum.inr.inj h0)) (by decide)

/-- The idle edge of Theorem I.3, as a bigraph `ε → ε`. -/
abbrev idleEdge : Bg Office (ε : Iface Nm) ε := closure Office Nm.x ◦ subst Office Nm.x ∅

/-- **Problem I.34 (Idle edges vanish beside anything).** For every `G`,
    `G ⊗ (/x ◦ x)` is `G`. -/
theorem idle_beside {I J : Iface Nm} (G : Bg Office I J) : ⟪G ⊗ idleEdge⟫ = ⟪G⟫ := by
  -- Theorem I.3, the congruence of `≎` for `⊗`, and Law I.4.
  have h : LeanSetEquiv ⟨ε, ε, idleEdge⟩ ⟨ε, ε, 𝟙 ε⟩ := Quotient.exact (close_idle Nm.x)
  rw [← M2_right G]
  exact Quotient.sound (leanTensor_congr (LeanSetEquiv.refl _) h _ _ _ _)

/-- **Problem I.35 (No region, no nodes).** A bigraph whose outer face has
    width 0 has no nodes and no sites. -/
theorem no_place {Ctrl Name : Type} {S : Sig Ctrl} {I J : Iface Name} (G : Bg S I J)
    (hJ : J.width = 0) : (G.V → False) ∧ I.width = 0 := by
  -- A node's parent is a node or a region, and following parents up must
  -- stop, by acyclicity, at a region; there is none.
  have hv : G.V → False := by
    intro v
    induction (G.acyclic v) with
    | intro _ _ ih =>
      rename_i v _
      match h : G.prnt (.inr v) with
      | .inl u => exact ih u h
      | .inr r => exact (Fin.cast hJ r).elim0
  refine ⟨hv, ?_⟩
  cases hw : I.width with
  | zero => rfl
  | succ n =>
    match G.prnt (.inl (hw ▸ (0 : Fin (n + 1)))) with
    | .inl u => exact (hv u).elim
    | .inr r => exact (Fin.cast hJ r).elim0

/-- **Problem I.10(a)**, the instance of Problem I.35 at `ε`: a bigraph into
    the origin has no nodes and no sites. -/
theorem into_origin {Ctrl Name : Type} {S : Sig Ctrl} {I : Iface Name} (G : Bg S I ε) :
    (G.V → False) ∧ I.width = 0 :=
  no_place G rfl

/-- **Problem I.36 (One name, no edges: the identity).** A linking
    `⟨0, {x}⟩ → ⟨0, {x}⟩` with no edges is the identity. -/
theorem edgeless_linking (G : Bg Office (nm .x) (nm .x)) (hE : G.E → False) :
    ⟪G⟫ = ⟪𝟙 (nm .x)⟫ := by
  -- It has no nodes (Problem I.35), and its one inner name can only go to
  -- `x`; build the support equivalence field by field.
  have hV := (no_place G rfl).1
  have hl : G.link (.inl ⟨.x, by decide⟩) = .inr ⟨.x, by decide⟩ := by
    match G.link (.inl ⟨.x, by decide⟩) with
    | .inl e => exact (hE e).elim
    | .inr ⟨b, hb⟩ => exact congrArg Sum.inr (Subtype.ext (List.mem_singleton.mp hb))
  refine Quotient.sound (SetEquiv.toLean (StrictEquiv.toSetEquiv (.mk ⟨?_⟩)))
  exact {
    nodeTo := fun v => (hV v).elim
    nodeFrom := fun v => nomatch v
    edgeTo := fun e => (hE e).elim
    edgeFrom := fun e => nomatch e
    node_left := fun v => (hV v).elim
    node_right := fun v => nomatch v
    edge_left := fun e => (hE e).elim
    edge_right := fun e => nomatch e
    ctrl_eq := fun v => (hV v).elim
    prnt_eq := fun
      | .inl s => s.elim0
      | .inr v => (hV v).elim
    link_eq := fun p q hpq => by
      cases hpq with
      | name a b hab =>
        subst hab
        obtain ⟨a, ha⟩ := a
        obtain rfl := List.mem_singleton.mp ha
        rw [hl]; rfl
      | port v _ _ _ _ _ => exact (hV v).elim }

end Bigraph.Problems.ChI

#axioms_within Bigraph.Problems.ChI.agent_ne_laptop [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.idleX_ne_hidden [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.roomOn_takes_laptop [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.cert_id_agent [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.cert_gamma_par [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.gamma_ne_id [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.idle_beside [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.no_place [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.into_origin [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChI.edgeless_linking [propext, Quot.sound]
