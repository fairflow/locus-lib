/-
  **Lean-support equivalence for concrete bigraphs** (TR-580 Def 9.12 and
  p. 57).

  A bigraph is lean when its link graph has no idle edge.  `A.lean`
  discards the idle edges, `A.addE E` adds fresh idle edges (TR-580's
  `A^E`), and two bigraphs are lean-support equivalent, `A ≎ B`, when their
  lean parts are support equivalent: one is a translation of the other.
  The abstract bigraphs of TR-580 (Def 9.12) are the classes of `≎`.
-/
import Bigraph.Concrete.Big
import Bigraph.Concrete.LinkLean

set_option autoImplicit false

namespace Bigraph.Concrete

namespace Big

variable {Ctrl : Type} {S : Sig Ctrl} {I J : Face}

/-- **`A` without its idle edges.** -/
def lean (A : Big S I J) : Big S I J := ⟨A.P, A.L.lean, A.ctrl_eq⟩

/-- **`A` with the fresh idle edges `E` added**, `A^E`. -/
def addE (A : Big S I J) (E : NSet) (hE : ∀ v, E.mem v = true → A.L.supp v = false) :
    Big S I J :=
  ⟨A.P, A.L.addE E hE, A.ctrl_eq⟩

/-- **`A` is lean**: no idle edge (TR-580 p. 57). -/
def IsLean (A : Big S I J) : Prop := A.L.IsLean

/-- **`A` has no idle names**: every name of its outer face is linked to
    (Milner's condition on redexes, *The space and motion of communicating
    agents*, Def 8.5). -/
def NoIdleNames (A : Big S I J) : Prop := A.L.NoIdleNames

/-- **Lean-support equivalence** `A ≎ B` (TR-580 Def 9.12): after discarding
    idle edges, one is a translation of the other. -/
def LeanEquiv (A B : Big S I J) : Prop := ∃ π, A.lean.tr π = B.lean

/-- A bigraph is its lean part with its idle edges added back. -/
theorem eq_addE_lean (A : Big S I J) : A = A.lean.addE A.L.idleSet A.L.idleSet_fresh :=
  ext rfl A.L.eq_addE_lean

/-- Adding fresh idle edges and discarding them again gives the lean part. -/
theorem lean_addE (A : Big S I J) (E : NSet) (hE : ∀ v, E.mem v = true → A.L.supp v = false) :
    (A.addE E hE).lean = A.lean :=
  ext rfl (A.L.lean_addE E hE)

/-- Adding fresh idle edges keeps the lean-support class. -/
theorem leanEquiv_addE (A : Big S I J) (E : NSet)
    (hE : ∀ v, E.mem v = true → A.L.supp v = false) : LeanEquiv (A.addE E hE) A := by
  refine ⟨Perm.one, ?_⟩
  rw [lean_addE]
  exact tr_fix_eq Perm.one _ (fun _ _ => rfl)

end Big

/-- `A ≎ B`: lean-support equivalence of concrete bigraphs (`Big.LeanEquiv`),
    the symbol of `Bg.LeanSupportEquiv`. -/
scoped syntax:50 term:51 " ≎ " term:51 : term

scoped macro_rules
  | `($A ≎ $B) => `(Big.LeanEquiv $A $B)

@[scoped app_unexpander Big.LeanEquiv]
def unexpandLeanEquiv : Lean.PrettyPrinter.Unexpander
  | `($_ $A $B) => `($A ≎ $B)
  | _ => throw ()

end Bigraph.Concrete

