/-
  **The second CCS encoding obeys Jensen's scope rule** (Mobile Processes
  in Bigraphs, 2006, Def 4.20; `Bigraph/Scope.lean`).  Its one binder is the
  `nu` node's port, which binds outward: the scope of a restriction is the
  place where it is written, and every port on its edge lies there.
-/
import Bigraph.CCSBind
import Bigraph.Shapes.Scope

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-- **CCS's binding signature**: the port of `nu` binds outward; nothing
    binds inward. -/
def ccsBind : BindSig sig where
  inward := fun _ _ => false
  outward := fun
    | .nu, _ => true
    | _, _ => false
  exclusive := fun _ _ h => absurd h Bool.false_ne_true

mutual
theorem scope_shapeB : ∀ p : Proc, ScopeOK ccsBind (shapeB p)
  | .nil => ScopeOK.empty _
  | .par p q => (scope_shapeB p).par (scope_shapeB q)
  | .res p => (scope_shapeB p).resNu (fun _ => rfl)
  | .sum m => (scope_shapeBS m).node Lab.alt.lab (fun i => i.elim0)
  | .rep α p => (scope_shapeB p).node (Lab.rep α).lab (fun _ => by cases α <;> rfl)
theorem scope_shapeBS : ∀ m : Sum, ScopeOK ccsBind (shapeBS m)
  | .pre α p => (scope_shapeB p).node (Lab.pre α).lab (fun _ => by cases α <;> rfl)
  | .plus m n => (scope_shapeBS m).par (scope_shapeBS n)
end

/-- **Every agent of the second encoding obeys the scope rule.** -/
theorem agentB_scope (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (hp : NamesIn X.names ρ p) :
    Abstract.ScopeRule ccsBind (agentB X ρ p hp) :=
  (scope_shapeB p).abstract X ρ (namesB_of X ρ p hp)

end Bigraph.CCSFull

