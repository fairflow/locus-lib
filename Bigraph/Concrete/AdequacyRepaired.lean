/-
  **The round-9 countermodel, repaired** (round 10).

  `AdequacyCounter.lean` kernel-checks Jensen's counterexample to TR-580
  Theorem 13.7 (Milner's book, Example 8.17), with the rule
  `dup : A.(p) —▷ p | p`, which copies its parameter twice, and the agents
  `a₀ = /e K_e` and `a₁ = W`: they are FPE-bisimilar but not bisimilar.
  Replace `dup` by a LINEAR rule, `unwrap : A.(p) —▷ p` (the parameter
  copied once) or `drop : A.(p) —▷ W` (discarded), keep `link2`, and the
  same two agents are bisimilar. Neither agent has an engaged transition
  under these rules either (`relBisim_of`), so `adequacy_of_linear` gives
  `a₀ ∼ a₁` at once. That rules copying no parameter twice repair the
  theorem is Jensen's (2006, Thm 5.30(2)) and Milner's (book, Thm 8.19).
-/
import Bigraph.Concrete.AdequacyCounter
import Bigraph.Concrete.AdequacyLinear

set_option autoImplicit false

namespace Bigraph.Concrete

namespace AdequacyCounter

/-- **`dup` is not linear**: it copies its parameter twice. -/
theorem dup_not_linear : ¬ dup.Linear := fun h =>
  absurd (h ⟨0, by decide⟩ ⟨1, by decide⟩ rfl) (by decide)

/-- **`unwrap` is linear**: its instantiation is the identity. -/
theorem unwrap_linear : unwrap.Linear := fun _ _ h => h

/-- **`drop` is linear**: it has no copy to make. -/
theorem drop_linear : drop.Linear := fun i => i.elim0

/-- The rules `unwrap` and `link2`. -/
def rulesU : PRule sig → Prop := fun ρ => ρ = unwrap ∨ ρ = link2

/-- The rules `drop` and `link2`. -/
def rulesD : PRule sig → Prop := fun ρ => ρ = drop ∨ ρ = link2

theorem rulesU_all : ∀ ρ, rulesU ρ → allRules ρ :=
  fun _ h => h.elim (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inl h))

theorem rulesD_all : ∀ ρ, rulesD ρ → allRules ρ :=
  fun _ h => h.elim (fun h => .inr (.inr (.inr h))) (fun h => .inr (.inl h))

/-- **With `dup` made linear by `unwrap`, `/e K_e ∼ W`.** -/
theorem repaired_unwrap : (BRS rulesU).Bisim a₀ a₁ :=
  (adequacy_of_linear (fun ρ h => allRules_simple ρ (rulesU_all ρ h))
    (fun _ h => h.elim (fun e => e ▸ unwrap_linear) (fun e => e ▸ PRule.linear_of_m rfl))
    rfl a₀ a₁).1 (relBisim_of rulesU_all)

/-- **With `dup` made linear by `drop`, `/e K_e ∼ W`.** -/
theorem repaired_drop : (BRS rulesD).Bisim a₀ a₁ :=
  (adequacy_of_linear (fun ρ h => allRules_simple ρ (rulesD_all ρ h))
    (fun _ h => h.elim (fun e => e ▸ drop_linear) (fun e => e ▸ PRule.linear_of_m rfl))
    rfl a₀ a₁).1 (relBisim_of rulesD_all)

end AdequacyCounter

end Bigraph.Concrete

