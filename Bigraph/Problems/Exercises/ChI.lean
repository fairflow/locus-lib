/-
  GENERATED from `Bigraph/Problems/ChILean.lean` by `scripts/blank_exercises.py`;
  do not edit.  Replace each `sorry` by a proof.  The solutions are in
  `Bigraph/Problems/ChILean.lean`, and the problems in the problem book for
  Chapter I.
-/
import Bigraph.Problems.ChI

set_option autoImplicit false

namespace Bigraph.Problems.ChI

open Bigraph Bg Bigraph.Tutorial Laws Check

/-- **Problem I.29 (Controls are kept).** An agent is not a laptop, even on
    the same name. -/
theorem agent_ne_laptop : ⟪agent .x⟫ ≠ ⟪laptop .x⟫ := sorry

/-- **Problem I.30 (Idle names are kept).** The second answer to Problem I.6
    is not `hidden`. -/
theorem idleX_ne_hidden : ⟪idleX⟫ ≠ ⟪hidden⟫ := sorry

/-- **Problem I.31 (Which rooms take which laptops).** The room carrying `a`
    takes the laptop on `b` exactly when `a = b`. -/
theorem roomOn_takes_laptop (a b : Nm) : (⟪roomOn a⟫ ⊚ ⟪laptop b⟫).isSome ↔ a = b := sorry

/-- **Problem I.32(a) (A certificate by hand).** Problem I.11's equation, by
    `same_of_check` with a certificate written by hand. -/
theorem cert_id_agent : ⟪𝟙 (reg .x) ◦ agent .x⟫ = ⟪agent .x⟫ := sorry

/-- **Problem I.32(b).** Problem I.24(a)'s equation, likewise. -/
theorem cert_gamma_par : ⟪γ (reg .x) (reg .y) ◦ (agent .x ∥ laptop .y)⟫ = ⟪laptop .y ∥ agent .x⟫ := sorry

/-- **Problem I.33 (Places are kept).** The symmetry on two regions is not
    the identity, even abstractly. -/
theorem gamma_ne_id : ⟪γ (reg .x) (reg .y)⟫ ≠ (⟪𝟙 (reg .x ⊗ᵢ reg .y)⟫ : Abstract Office Nm) := sorry

/-- The idle edge of Theorem I.3, as a bigraph `ε → ε`. -/
abbrev idleEdge : Bg Office (ε : Iface Nm) ε := closure Office Nm.x ◦ subst Office Nm.x ∅

/-- **Problem I.34 (Idle edges vanish beside anything).** For every `G`,
    `G ⊗ (/x ◦ x)` is `G`. -/
theorem idle_beside {I J : Iface Nm} (G : Bg Office I J) : ⟪G ⊗ idleEdge⟫ = ⟪G⟫ := sorry

/-- **Problem I.35 (No region, no nodes).** A bigraph whose outer face has
    width 0 has no nodes and no sites. -/
theorem no_place {Ctrl Name : Type} {S : Sig Ctrl} {I J : Iface Name} (G : Bg S I J)
    (hJ : J.width = 0) : (G.V → False) ∧ I.width = 0 := sorry

/-- **Problem I.10(a)**, the instance of Problem I.35 at `ε`: a bigraph into
    the origin has no nodes and no sites. -/
theorem into_origin {Ctrl Name : Type} {S : Sig Ctrl} {I : Iface Name} (G : Bg S I ε) :
    (G.V → False) ∧ I.width = 0 := sorry

/-- **Problem I.36 (One name, no edges: the identity).** A linking
    `⟨0, {x}⟩ → ⟨0, {x}⟩` with no edges is the identity. -/
theorem edgeless_linking (G : Bg Office (nm .x) (nm .x)) (hE : G.E → False) :
    ⟪G⟫ = ⟪𝟙 (nm .x)⟫ := sorry

end Bigraph.Problems.ChI
