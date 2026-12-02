/-
  **The same link graph or bigraph at differently presented faces** (moved
  from the project's logic library, 2026-10-10; `LiG.Same`,
  `Big.Same`: new, with no counterpart in the sources).

  Laws whose two sides have faces such as `∅ ∪ Y` and `Y` (equal as sets of
  names, not the same Lean expression) are stated with `Same` instead of
  `=`, so that no transport appears in a statement. Between graphs of the
  same faces `Same` is equality (`same_iff_eq`).
-/
import Bigraph.Concrete.Tensor

set_option autoImplicit false

namespace Bigraph.Concrete.LiG

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **The same link graph, at possibly differently presented faces**: the
    faces have the same names, and the controls, edges and link maps are
    equal. Between link graphs of the SAME faces this is equality
    (`LiG.ext`). It is used where the two sides of a law have faces such as
    `∅ ∪ Y` and `Y`, which are equal as sets but are not the same Lean
    expression; stating the law with `=` would need a transport, which is
    avoided. -/
def Same {X Y X' Y' : NSet} (A : LiG S X Y) (B : LiG S X' Y') : Prop :=
  X.mem = X'.mem ∧ Y.mem = Y'.mem ∧ A.ctrl = B.ctrl ∧ A.edge = B.edge ∧ A.link = B.link

theorem Same.refl {X Y : NSet} (A : LiG S X Y) : Same A A := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Same.symm {X Y X' Y' : NSet} {A : LiG S X Y} {B : LiG S X' Y'} (h : Same A B) :
    Same B A :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem Same.trans {X Y X' Y' X'' Y'' : NSet} {A : LiG S X Y} {B : LiG S X' Y'}
    {C : LiG S X'' Y''} (h : Same A B) (h' : Same B C) : Same A C :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.trans h'.2.2.2.2⟩

/-- **`Same` identifies nothing**: between link graphs of the same faces it
    is equality. -/
theorem same_iff_eq {X Y : NSet} (A B : LiG S X Y) : Same A B ↔ A = B :=
  ⟨fun h => LiG.ext h.2.2.1 h.2.2.2.1 h.2.2.2.2, fun h => by rw [h]; exact Same.refl B⟩

/-- Link graphs that are `Same` have equal faces (as sets of names). -/
theorem Same.faces {X Y X' Y' : NSet} {A : LiG S X Y} {B : LiG S X' Y'} (h : Same A B) :
    X = X' ∧ Y = Y' :=
  ⟨NSet.ext h.1, NSet.ext h.2.1⟩

end Bigraph.Concrete.LiG

namespace Bigraph.Concrete.Big

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **The same bigraph, at possibly differently presented names**: equal
    widths (the same Lean expressions `m`, `n`), equal place graphs, and
    link graphs that are `LiG.Same`. Between bigraphs of the same faces this
    is equality (`same_iff_eq`). -/
def Same {m n : Nat} {X Y X' Y' : NSet} (A : Big S ⟨m, X⟩ ⟨n, Y⟩) (B : Big S ⟨m, X'⟩ ⟨n, Y'⟩) :
    Prop :=
  A.P = B.P ∧ LiG.Same A.L B.L

/-- `Big.Same` identifies nothing. -/
theorem same_iff_eq {m n : Nat} {X Y : NSet} (A B : Big S ⟨m, X⟩ ⟨n, Y⟩) : Same A B ↔ A = B :=
  ⟨fun h => Big.ext h.1 ((LiG.same_iff_eq A.L B.L).mp h.2),
    fun h => by rw [h]; exact ⟨rfl, LiG.Same.refl B.L⟩⟩

end Bigraph.Concrete.Big

