/-
  **Scoped notation for the simulator** (2026-10-10). Active only under
  `open BigraphSim.Notation`; nothing here changes how any other file
  parses. The symbol table is kept in the project's blueprint.

  | Lean | notation |
  |---|---|
  | `BD.toBigAt I J d h hf` | `⟦d⟧` |

  The faces `I`, `J` are read from the expected type; the two proofs (`d`
  is checked, `d` fits `I → J`) are taken from the hypotheses in scope.
-/
import BigraphSim.Data

set_option autoImplicit false

namespace BigraphSim.Notation

open BigraphSim Lean.PrettyPrinter

/-- **The builder**: the library's bigraph of a checked description. -/
scoped notation "⟦" d "⟧" => BD.toBigAt _ _ d ‹_› ‹_›

@[scoped app_unexpander BD.toBigAt] def unexpToBigAt : Unexpander
  | `($_ $_ $_ $d $_ $_) => `(⟦$d⟧) | _ => throw ()

end BigraphSim.Notation

/-! ## Tests: the notation parses and prints -/

namespace BigraphSim.Test

open BigraphSim BigraphSim.Notation Bigraph Bigraph.Concrete

/-- info: ∀ {Ctrl : Type} {S : Sig Ctrl} {I J : Face} {d : BD Ctrl} (h : d.check S = true) (hf : d.Fits I J),
  ⟦d⟧.big.P.ctrl = d.ctrl : Prop -/
#guard_msgs in
#check ∀ {Ctrl : Type} {S : Sig Ctrl} {I J : Face} {d : BD Ctrl} (h : d.check S = true)
    (hf : d.Fits I J), (⟦d⟧ : BigH S I J).big.P.ctrl = d.ctrl

end BigraphSim.Test
