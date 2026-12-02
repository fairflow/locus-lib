/-
  locus — NORMALITY IS DECIDABLE, and the confluence theorem lands on a
  program.

  `Locus/Lang.lean` proves `lFire_agrees`: the matcher finds exactly the
  rules of `lRuleSet`, both directions.  That was the last gap between the
  search and the relation, and closing it turns three kinds of claim from
  facts about a search into theorems about the language:

    l_steps_iff      `steps` is the one-step reduct set, exactly.
    l_normal_iff     a term is an `lRuleSet` NORMAL FORM exactly when the
                     matcher returns nothing — so normality is DECIDED by
                     computation, and `rfl` settles it.
    l_nf_unique      and with `l_unique_normal_form`, whatever order a
                     program is reduced in, if it stops it stops in the
                     same place.

  Until this file, `Locus/L2.lean`'s `note_stuck`, `data_takes_two` and
  `lax_then_stuck` said "the matcher found nothing".  They now say the term
  is irreducible.
-/
import Locus.L2
import Locus.LocalConfluence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
namespace L

/-- The activity predicate the language's reduction runs under. -/
abbrev lActP : String → Prop := fun k => lAct k = true

/-- **`steps` is the one-step reduct set of `lRuleSet`, exactly.**  Sound by
    `lFire_sound`, complete by `lFire_complete`; the activity side is the
    identity both ways. -/
theorem l_steps_iff {x y : BTy String Unit} {m n : BMor lSig x y} :
    n ∈ steps lFire lAct m ↔ Reacts lRuleSet lActP m n :=
  ⟨steps_sound (fun h => lFire_sound h) (fun _ hk => hk),
   steps_complete (fun h => lFire_complete h) (fun _ hk => hk)⟩

/-- **Normality is decidable.**  A term is an `lRuleSet` normal form exactly
    when the matcher returns nothing — and the matcher is computable, so
    every "this is as far as it goes" in the development is now settled by
    `rfl`. -/
theorem l_normal_iff {x y : BTy String Unit} {m : BMor lSig x y} :
    NormalForm lRuleSet lActP m ↔ steps lFire lAct m = [] := by
  constructor
  · intro h
    cases hs : steps lFire lAct m with
    | nil => rfl
    | cons c cs =>
        have hc : c ∈ steps lFire lAct m := by rw [hs]; exact List.Mem.head _
        exact absurd (l_steps_iff.mp hc) (h c)
  · intro h g hr
    have hm := l_steps_iff.mpr hr
    rw [h] at hm
    exact absurd hm List.not_mem_nil

/-- **THE THEOREM LANDS ON A PROGRAM.**  Two reduction sequences out of one
    term that both stop — stopping being decided by the matcher — end at
    the SAME term.  `l_unique_normal_form` supplied the uniqueness;
    `l_normal_iff` is what lets a computation discharge its hypotheses. -/
theorem l_nf_unique {x y : BTy String Unit} {f n₁ n₂ : BMor lSig x y}
    (h1 : RTC lRuleSet lActP f n₁) (h2 : RTC lRuleSet lActP f n₂)
    (s1 : steps lFire lAct n₁ = []) (s2 : steps lFire lAct n₂ = []) : n₁ = n₂ :=
  l_unique_normal_form h1 h2 (l_normal_iff.mpr s1) (l_normal_iff.mpr s2)

/-! ## The programs, and what they now say

Each of these was a computation about `lFire`.  Each is now a statement
about `lRuleSet`: nothing reduces the term, and by `l_nf_unique` no other
schedule could have reached a different one. -/

/-- The compiled `Locus/Lang.lean` program reaches an irreducible term. -/
theorem prog_normal : NormalForm lRuleSet lActP progNF :=
  l_normal_iff.mpr prog_normalises

/-- L2's sealed node: reduction stops OUTSIDE the boundary and cannot enter,
    so what is left is irreducible — which is the whole point of the
    passive control and was, until now, a fact about the search. -/
theorem l2_note_normal :
    NormalForm lRuleSet lActP (L2.noteTrace.getLast (by decide)) :=
  l_normal_iff.mpr L2.note_stuck

/-- L2's data node, after δ and pairing have run. -/
theorem l2_data_normal : NormalForm lRuleSet lActP L2.dataC :=
  l_normal_iff.mpr L2.data_takes_two

/-- L2's lax redex, after the monad law has fired. -/
theorem l2_lax_normal : NormalForm lRuleSet lActP L2.laxB :=
  l_normal_iff.mpr L2.lax_then_stuck

end L
end Locus
