/-
  locus — TERMINATION, as general theory and as a fact about the language.

  There was no termination argument anywhere in this development.  `steps`
  is the one-step reduct set and nothing decided whether iterating it
  stops; `Locus/L2.lean`'s `lIter` takes a fuel bound because it had to.

  THE GENERAL THEOREM.  A rule set terminates if every rule strictly
  decreases a measure that the congruence cases are monotone in.  `size`
  — the number of constructors — is such a measure, because every
  congruence case of `Reacts` rebuilds the term around a strictly smaller
  piece.  So:

      reacts_size   every rule decreases size  ⟹  every REACTION does
      reacts_wf     and therefore reaction is well founded
      no_infinite   and therefore there is no infinite reduction sequence

  All three are stated for an arbitrary rule set, activity assignment and
  signature.  Nothing about locus enters.

  APPLIED.  Every rule of `lRuleSet` decreases `size`, by inspection of
  eight cases, so **the language terminates**.  That is the first
  termination result in the repository and it is what makes `lIter`'s
  fuel a convenience rather than a necessity.

  WHY SIZE IS ENOUGH HERE, AND WHEN IT WOULD NOT BE.  Every rule locus
  has is a contraction: δ replaces an operation applied to a literal by a
  literal, the pairing rule replaces a copy of two literals by one, the
  modal rules cancel `η` against `μ` or fuse two `◯`s, and the
  administrative rules delete an identity.  A rule that DUPLICATED —
  `copy`'s naturality, say, or a recursion rule whose reactum rebuilds
  its redex — would break this immediately, and then the measure would
  have to be a multiset or a lexicographic order.  So this theorem is
  cheap now and will not stay cheap; recording why is the point.
-/
import Locus.Theory

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus

variable {C B : Type}

/-! ## The measure -/

/-- Number of constructors.  Every leaf is one; the two binary formers
    and the two boxes add their parts. -/
def size {S : BSig C B} : {a b : BTy C B} → BMor S a b → Nat
  | _, _, .box _        => 1
  | _, _, .id _         => 1
  | _, _, .comp f g     => size f + size g + 1
  | _, _, .tens f g     => size f + size g + 1
  | _, _, .swap _ _     => 1
  | _, _, .assoc _ _ _  => 1
  | _, _, .assoc' _ _ _ => 1
  | _, _, .lunit _      => 1
  | _, _, .lunit' _     => 1
  | _, _, .runit _      => 1
  | _, _, .runit' _     => 1
  | _, _, .eta _        => 1
  | _, _, .mu _         => 1
  | _, _, .cmap f       => size f + 1
  | _, _, .str _ _      => 1
  | _, _, .copy _       => 1
  | _, _, .del _        => 1
  | _, _, .cmapC _ f    => size f + 1
  | _, _, .strC _ _ _   => 1

/-- Renaming primitives does not change the shape, so it does not change
    the measure.  Needed because the language's data rules are rules of
    `Locus/Data.lean` transported along an injection. -/
theorem size_mapM {S T : BSig C B} (h : BSigHom S T) :
    ∀ {a b : BTy C B} (f : BMor S a b), size (mapM h f) = size f := by
  intro a b f
  induction f with
  | comp f g ihf ihg => show size (mapM h f) + size (mapM h g) + 1 = _; rw [ihf, ihg]; rfl
  | tens f g ihf ihg => show size (mapM h f) + size (mapM h g) + 1 = _; rw [ihf, ihg]; rfl
  | cmap f ihf       => show size (mapM h f) + 1 = _; rw [ihf]; rfl
  | cmapC k f ihf    => show size (mapM h f) + 1 = _; rw [ihf]; rfl
  | _ => rfl

/-! ## The general theorem

A rule set whose every rule contracts the measure has no infinite
reduction, whatever the signature, the rules or the activity. -/

/-- Every rule strictly decreases the measure. -/
def Contracting {S : BSig C B} (R : RuleSet S) : Prop :=
  ∀ {a b : BTy C B} {f g : BMor S a b}, R.Rule f g → size g < size f

/-- **A contracting rule set contracts under every context.**  The
    congruence cases rebuild the term around a strictly smaller piece, so
    the measure falls by the same amount however deep the redex was. -/
theorem reacts_size {S : BSig C B} {R : RuleSet S} {act : C → Prop} (hR : Contracting R) :
    ∀ {a b : BTy C B} {f g : BMor S a b}, Reacts R act f g → size g < size f := by
  intro a b f g hr
  induction hr with
  | rule hh        => exact hR hh
  | compL g _ ih   => exact Nat.add_lt_add_right (Nat.add_lt_add_right ih _) 1
  | compR f _ ih   => exact Nat.add_lt_add_right (Nat.add_lt_add_left ih _) 1
  | tensL g _ ih   => exact Nat.add_lt_add_right (Nat.add_lt_add_right ih _) 1
  | tensR f _ ih   => exact Nat.add_lt_add_right (Nat.add_lt_add_left ih _) 1
  | cmap _ ih      => exact Nat.add_lt_add_right ih 1
  | ctrl _ _ _ ih  => exact Nat.add_lt_add_right ih 1

/-- **Reaction is well founded**, so every term has a normal form and
    induction on reduction is available. -/
theorem reacts_wf {S : BSig C B} {R : RuleSet S} {act : C → Prop} (hR : Contracting R)
    (a b : BTy C B) : WellFounded (fun (g f : BMor S a b) => Reacts R act f g) :=
  Subrelation.wf (fun h => reacts_size hR h) (InvImage.wf size Nat.lt_wfRel.wf)

/-- **No infinite reduction sequence**, stated so it needs no
    well-foundedness vocabulary to read: a stream of reductions would
    drive the measure below zero. -/
theorem no_infinite {S : BSig C B} {R : RuleSet S} {act : C → Prop} (hR : Contracting R)
    {a b : BTy C B} (seq : Nat → BMor S a b)
    (h : ∀ n, Reacts R act (seq n) (seq (n + 1))) : False := by
  have key : ∀ n, size (seq n) + n ≤ size (seq 0) := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
        have : size (seq (n + 1)) < size (seq n) := reacts_size hR (h n)
        omega
  have := key (size (seq 0) + 1)
  omega

/-! ## Applied: the language terminates

Eight rules, eight contractions.  Each is arithmetic on `size` once the
shapes are unfolded. -/

namespace L

theorem data_contracting : Contracting (ruleSetOf lPRules) := by
  rintro a b f g ⟨i, hf⟩
  cases i with
  | inl p =>
      cases hf with
      | fire q h₁ h₂ =>
          subst h₁; subst h₂
          show size (mapM _ (dlit nsp _ _)) < size (mapM _ (dapp nsp _ (dlit nsp _ _)))
          rw [size_mapM, size_mapM]
          simp [size]
  | inr p =>
      cases hf with
      | fire q h₁ h₂ =>
          subst h₁; subst h₂
          show size (mapM _ (dlit nsp _ _)) < size (mapM _ (dtup nsp _ _))
          rw [size_mapM, size_mapM]
          simp [size]

theorem monad_contracting : Contracting (monadRules lSig) := by
  rintro a b f g h
  cases h with
  | etaMu a      => simp [size]
  | cmapEtaMu a  => simp [size]
  | cmapId a     => simp [size]
  | cmapFuse f g => simp [size] <;> omega
  | retBind f    => simp [size] <;> omega

theorem admin_contracting : Contracting (adminRules lSig) := by
  rintro a b f g h
  cases h with
  | idL f => simp [size] <;> omega
  | idR f => simp [size] <;> omega

/-- **The language's rules all contract.** -/
theorem l_contracting : Contracting lRuleSet := by
  rintro a b f g (h | h | h)
  · exact data_contracting h
  · exact monad_contracting h
  · exact admin_contracting h

/-- **THE LANGUAGE TERMINATES.**  No program has an infinite reduction,
    under any activity assignment. -/
theorem l_terminates {act : String → Prop} {a b : BTy String Unit}
    (seq : Nat → BMor lSig a b) (h : ∀ n, Reacts lRuleSet act (seq n) (seq (n + 1))) :
    False :=
  no_infinite l_contracting seq h

/-- And reduction is well founded, which is what `newman` will want. -/
theorem l_wf {act : String → Prop} (a b : BTy String Unit) :
    WellFounded (fun (g f : BMor lSig a b) => Reacts lRuleSet act f g) :=
  reacts_wf l_contracting a b

end L

end Locus
