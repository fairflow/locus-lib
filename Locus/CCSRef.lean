/-
  locus — CCS on its own terms: the referent.

  Finite CCS (nil, prefix, parallel), its structural congruence and its
  reduction, with nothing else.  Moved verbatim out of `Locus/CCS.lean`
  (2026-10-01) so that a check against it can import the referent without
  the locus calculus and its notation: `Bigraph/CCS.lean` does, and the
  bigraph library's `⊗` must not meet locus's.  `Locus/CCS.lean` imports
  this file and is otherwise unchanged.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Locus
namespace CCS

/-! ## CCS, on its own terms

Nothing in this section mentions `BMor`.  It is the referent. -/

abbrev Name := Nat

inductive Act where
  | snd : Name → Act
  | rcv : Name → Act
deriving DecidableEq

def co : Act → Act
  | .snd n => .rcv n
  | .rcv n => .snd n

theorem co_co (α : Act) : co (co α) = α := by cases α <;> rfl

inductive Proc where
  | nil : Proc
  | pre : Act → Proc → Proc
  | par : Proc → Proc → Proc
deriving DecidableEq

/-- Structural congruence: parallel is a commutative monoid with `nil` as
    unit.  CCS reduction is defined up to this, and that is not a
    convenience — without it `(a.p | r) | ā.q` has no redex, because the two
    partners are not siblings. -/
inductive SC : Proc → Proc → Prop where
  | refl (p) : SC p p
  | symm {p q} : SC p q → SC q p
  | trans {p q r} : SC p q → SC q r → SC p r
  | parNil (p) : SC (.par p .nil) p
  | parComm (p q) : SC (.par p q) (.par q p)
  | parAssoc (p q r) : SC (.par (.par p q) r) (.par p (.par q r))
  | parCong {p p' q q'} : SC p p' → SC q q' → SC (.par p q) (.par p' q')

/-- Reduction.

    **No green slime.**  The obvious spelling puts `co α` in the redex
    index, and `co` is defined by cases on its argument, so `co ?α` does not
    reduce and the unifier cannot invert it: `cases` on a `Red` could not
    recover the action.  The co-action is therefore a free index `β` with
    `β = co α` as a field — see the `slime` skill. -/
inductive Red : Proc → Proc → Prop where
  | comm (α p q) {β} (hβ : β = co α) : Red (.par (.pre α p) (.pre β q)) (.par p q)
  | parL {p p'} (q) : Red p p' → Red (.par p q) (.par p' q)
  | parR (p) {q q'} : Red q q' → Red (.par p q) (.par p q')
  | struct {p p' q' q} : SC p p' → Red p' q' → SC q' q → Red p q

/-- `P ≡ Q`: structural congruence. -/
scoped infix:50 " ≡ " => SC

/-- `P ⟶ Q`: reduction. -/
scoped infix:50 " ⟶ " => Red

/-- Reduction WITHOUT the structural rule.  The encoding below matches this
    exactly; the gap between it and `Red` is the finding. -/
inductive RedRigid : Proc → Proc → Prop where
  | comm (α p q) {β} (hβ : β = co α) :
      RedRigid (.par (.pre α p) (.pre β q)) (.par p q)
  | parL {p p'} (q) : RedRigid p p' → RedRigid (.par p q) (.par p' q)
  | parR (p) {q q'} : RedRigid q q' → RedRigid (.par p q) (.par p q')

theorem red_of_rigid {p q : Proc} (h : RedRigid p q) : Red p q := by
  induction h with
  | comm α p q hβ => subst hβ; exact .comm α p q rfl
  | parL q _ ih => exact .parL q ih
  | parR p _ ih => exact .parR p ih

end CCS

end Locus
