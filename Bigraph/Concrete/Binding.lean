/-
  **Concrete binding bigraphs: interfaces and the scope rule** (TR-580
  Defs 11.1–11.3, and Jensen's
  dissertation [Jen06, Def 4.20]).

  A binding interface `⟨m, loc, X⟩` is a face with a locality map: a name of
  `X` is local to a site `s < m`, or global (`none`).  A binding signature
  says which ports bind; the library's `BindSig` is used, and as in TR-580
  only its inward-binding ports are binders (a port's scope is the contents
  of its node).  The binders of a bigraph `G : I → J` are its binding ports
  and the local names of `J`; a point is located at a place: a port at its
  node, a local inner name at its site, a global inner name nowhere.

  **The scope rule** (TR-580 Def 11.3): every peer of a binder located at a
  node or root `w` is located at a place strictly below `w`.

  **The rule as stated is not preserved by composition**, though TR-580
  (Def 11.3) and Jensen (Def 4.20) both say it is: a binding port linked to
  a GLOBAL outer name has no peers, so the rule holds, but a context can
  close that name into an edge shared with a port outside the binder's
  node (`ScopeRuleCounter.lean`).  The repair used here (`PortsClosed`):
  a binding port's link is an edge.  Ions, the π-calculus's inputs and the
  discrete binding bigraphs of TR-580 §11 all satisfy it; with it, every
  link has at most one binder, as both sources say the rule ensures.
-/
import Bigraph.Concrete.Big
import Bigraph.Scope

set_option autoImplicit false

namespace Bigraph.Concrete

/-- **A binding interface** `⟨m, loc, X⟩` (TR-580 Def 11.2): a face, and for
    each name the site it is local to, if any. -/
structure BFace where
  /-- The underlying pure interface `⟨m, X⟩`. -/
  face : Face
  /-- The locality map: `some s` for a name local to the site `s`, `none`
      for a global name or a non-name. -/
  loc : Nat → Option Nat
  /-- Only names are local. -/
  loc_name : ∀ x s, loc x = some s → face.names.mem x = true
  /-- A name is local to a site of the interface. -/
  loc_site : ∀ x s, loc x = some s → s < face.width

namespace BFace

/-- **The same face and localities: the same binding interface.** -/
theorem ext {I J : BFace} (hf : I.face = J.face) (hl : I.loc = J.loc) : I = J := by
  cases I; cases J
  cases hf; cases hl
  rfl

/-- The origin `ε = ⟨0, ∅, ∅⟩`. -/
def origin : BFace := ⟨Face.origin, fun _ => none, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

/-- A global interface: every name global. -/
def global (F : Face) : BFace := ⟨F, fun _ => none, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

/-- The place a point of a bigraph with inner face `I` is located at: a
    port at its node, a local inner name at its site, a global inner name
    nowhere. -/
def ptLoc (I : BFace) : Pt → Option (Fin I.face.width ⊕ Nat)
  | .port u _ => some (.inr u)
  | .name x => match I.loc x with
    | some s => if h : s < I.face.width then some (.inl ⟨s, h⟩) else none
    | none => none

end BFace

variable {Ctrl : Type} {S : Sig Ctrl}

/-- `(v, i)` is a binding port: `v` is a node and its control's port `i`
    binds inward. -/
def bindB (B : Bg.BindSig S) (ctrl : Nat → Option Ctrl) (v i : Nat) : Bool :=
  match ctrl v with
  | some c => if h : i < S.ar c then B.inward c ⟨i, h⟩ else false
  | none => false

/-- **The scope rule** (TR-580 Def 11.3): every peer of a binding port lies
    strictly inside the port's node, and every point linked to a local
    outer name lies inside that name's region. -/
def ScopeRule (B : Bg.BindSig S) {I J : BFace} (A : Big S I.face J.face) : Prop :=
  (∀ v i l, bindB B A.L.ctrl v i = true → A.L.link (.port v i) = some l →
    ∀ p, p ≠ .port v i → A.L.link p = some l → ∃ w, I.ptLoc p = some w ∧ A.P.Above w v) ∧
  (∀ y r (hr : r < J.face.width), J.loc y = some r → ∀ p, A.L.link p = some (.name y) →
    ∃ w, I.ptLoc p = some w ∧ A.P.RootOf w ⟨r, hr⟩)

/-- **Binding ports are linked to edges**: the repair of the scope rule
    under which composition preserves it. -/
def PortsClosed (B : Bg.BindSig S) {I J : Face} (A : Big S I J) : Prop :=
  ∀ v i y, bindB B A.L.ctrl v i = true → A.L.link (.port v i) ≠ some (.name y)

/-- **A concrete binding bigraph** `I → J` (TR-580 Def 11.3, with the
    repair): a pure bigraph obeying the scope rule, whose binding ports are
    linked to edges. -/
structure BBig (B : Bg.BindSig S) (I J : BFace) where
  /-- The underlying pure bigraph `G^u`. -/
  big : Big S I.face J.face
  /-- The scope rule. -/
  scope : ScopeRule B big
  /-- Binding ports are linked to edges. -/
  closed : PortsClosed B big

namespace BBig

variable {B : Bg.BindSig S} {I J : BFace}

/-- **Equal underlying bigraphs: equal binding bigraphs** (the forgetful
    functor is faithful). -/
theorem ext {A A' : BBig B I J} (h : A.big = A'.big) : A = A' := by
  cases A; cases A'
  cases h
  rfl

end BBig

end Bigraph.Concrete
