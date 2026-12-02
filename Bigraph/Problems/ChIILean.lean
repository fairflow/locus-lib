/-
  **Problems in Lean for Chapter II** (Problems II.23–II.26 of
  the problem book for Chapter II): the solutions.

  The exercise file `Bigraph/Problems/Exercises/ChII.lean` is cut from this
  one by `scripts/blank_exercises.py`: every theorem keeps its statement and
  loses its proof to `sorry`, and nothing else changes.  Docstrings state
  the problem only; notes on the solution are comments inside the proofs,
  which the blanking removes.
-/
import Bigraph.Problems.ChII
import Meta.Audit

set_option autoImplicit false

namespace Bigraph.Problems.ChII

open Bigraph Bg Bigraph.CCSFull Bigraph.Dynamics
open Locus.CCSFull (Chan Act Proc Sum SC Red InSum co NamesIn)

/-- **Problem II.23(a) (Milner's Exercise 7.1, in Lean).** `G` is not active:
    its second site lies inside the passive `B`. -/
theorem G_not_active : ¬ G.Active := by
  -- The node `B` of `G` is the parent of site 1.  The nodes of `A ⊗ B`
  -- come first in `G`, the `B` second among them.
  intro h
  have := h ⟨1, by decide⟩ (.inl (.inr ())) (.parent rfl)
  cases this

/-- **Problem II.23(b) ⋆.** `G ◦ F` is active. -/
theorem GF_active : (G ◦ F).Active := by
  -- The passive `B` has no children in `G ◦ F` (the second region of `F`
  -- is empty), so it is above nothing; every other node is active.
  have hB : ∀ w, ¬ (G ◦ F).Anc (.inr (.inl (.inr ()))) w := by
    intro w h
    induction h with
    | parent hp =>
      rename_i w
      rcases w with s | v
      · match s with
        | ⟨0, _⟩ => cases hp
      · rcases v with (u | u) | ((u | u) | u)
        all_goals first | exact u.elim | cases hp
    | up _ _ ih => exact ih
  intro s v hv
  rcases v with (u | u) | ((u | u) | u)
  · rfl
  · exact u.elim
  · rfl
  · exact (hB _ hv).elim
  · exact u.elim

/-- **Problem II.24 (A rule in two active contexts).** A rule in the context
    `D`, then in `E`, reacts: Theorem II.1 for contexts that compose on the
    nose. -/
theorem react_two_contexts {Ctrl Name : Type} {S : Sig Ctrl} [DecidableEq Name]
    {R : Rules S Name} {ρ : GroundRule S Name} (h : R ρ) {K L : Iface Name}
    (D : Bg S ρ.J K) (E : Bg S K L) (hD : D.Active) (hE : E.Active) :
    React R ⟪E ◦ (D ◦ ρ.redex)⟫ ⟪E ◦ (D ◦ ρ.reactum)⟫ := by
  -- Regroup by Law I.1; `E ◦ D` is active (Problem II.1(a)).
  rw [Abstract.comp_assoc E D ρ.redex, Abstract.comp_assoc E D ρ.reactum]
  exact React.in_context h (E ◦ D) (hE.comp hD)

/-- `(ā.0 | b̄.0) | a.0`: the partners are not side by side. -/
def pApart : Proc := .par (.par (pre0 (.snd a)) (pre0 (.snd b))) (pre0 (.rcv a))

/-- The reduct, `(0 | 0) | b̄.0`. -/
def qApart : Proc := .par (.par .nil .nil) (pre0 (.snd b))

/-- **Problem II.25(a) (A reduction that needs congruence).**
    `(ā.0 | b̄.0) | a.0` reduces to `(0 | 0) | b̄.0`. -/
theorem red_apart : Red pApart qApart :=
  -- Bring `ā.0` and `a.0` together: commute inside, reassociate, commute.
  .struct (.trans (.parCong (.parComm _ _) (.refl _)) (.trans (.parAssoc _ _ _) (.parComm _ _)))
    (.parL _ (.comm .here .here rfl)) (.refl _)

/-- **Problem II.25(b).** So its agent reacts. -/
theorem react_apart :
    React ccsRules (agent Xabc ρ0 pApart (by decide)) (agent Xabc ρ0 qApart (by decide)) :=
  -- Soundness (Theorem II.7), with the fragment checked by unfolding.
  red_sound red_apart Xabc ρ0 (by simp [pApart]; wf) (by decide)

/-- `ȳ.0`, a send on the innermost binder, with no binder around it. -/
def pDangling : Proc := pre0 (.snd y)

/-- **Problem II.26 (Not closed).** A process whose channel is a dangling
    index is not closed (Definition II.9). -/
theorem dangling_not_closed : ¬ Bigraph.CCSFull.Closed pDangling := by
  -- Two environments name the index differently.
  intro h
  have := h (fun _ => 0) (fun _ => 1) 0 (by decide)
  exact absurd this (by decide)

end Bigraph.Problems.ChII

#axioms_within Bigraph.Problems.ChII.G_not_active [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.GF_active [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.react_two_contexts [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.red_apart [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.react_apart [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.dangling_not_closed [propext, Quot.sound]
