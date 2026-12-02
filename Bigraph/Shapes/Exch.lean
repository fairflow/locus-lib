/-
  **Exchanging two restrictions.**  `νxνy P` and `νyνx P` have isomorphic
  shapes: the two binder nodes and their edges change places, and nothing
  else moves.  With de Bruijn indices the second is `νν` of `P` with
  indices `0` and `1` swapped (`Shape.swap 0`).  Jensen's structural
  congruence has this law ([Jen06, Thm 7.18]); the encodings here
  validate it whether or not a calculus states it.
-/
import Bigraph.Shapes.Bind

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

variable {C : Type} {S : Sig C}

/-- Indices `k` and `k + 1` exchanged. -/
def Ref.swap {E : Type} (k : Nat) : Ref E → Ref E
  | .edge e => .edge e
  | .free n => .free n
  | .dang i => .dang (swapN k i)

/-- A shape with its dangling indices `k` and `k + 1` exchanged. -/
def Shape.swap (k : Nat) (s : Shape S) : Shape S where
  V := s.V
  E := s.E
  finV := s.finV
  finE := s.finE
  ctl := s.ctl
  up := s.up
  depth := s.depth
  up_depth := s.up_depth
  port := fun v i => (s.port v i).swap k

theorem Ref.swap_dang {E : Type} (k i : Nat) : (Ref.dang i : Ref E).swap k = .dang (swapN k i) := rfl

theorem Chan.swap_bound (k i : Nat) : (Chan.bound i).swap k = .bound (swapN k i) := rfl

theorem Ref.swap_mapE {E F : Type} (f : E → F) (k : Nat) :
    ∀ r : Ref E, (r.mapE f).swap k = (r.swap k).mapE f
  | .edge _ => rfl
  | .free _ => rfl
  | .dang i => by
      show (Ref.dang i : Ref F).swap k = ((Ref.dang i : Ref E).swap k).mapE f
      rw [Ref.swap_dang, Ref.swap_dang]; rfl

theorem Ref.res_swap {E : Type} (k : Nat) : ∀ r : Ref E, (r.swap (k + 1)).res = r.res.swap k
  | .edge _ => rfl
  | .free _ => rfl
  | .dang 0 => by rw [Ref.swap_dang, swapN_zero]; rfl
  | .dang (i + 1) => by
      rw [Ref.swap_dang, swapN_succ]
      show (Ref.dang (swapN k i) : Ref (Option E)) = (Ref.dang i).swap k
      rw [Ref.swap_dang]

theorem Ref.ofChan_swap {E : Type} (k : Nat) :
    ∀ c : Chan, (Ref.ofChan (c.swap k) : Ref E) = (Ref.ofChan c).swap k
  | .free _ => rfl
  | .bound i => by
      show (Ref.ofChan ((Chan.bound i).swap k) : Ref E) = (Ref.dang i).swap k
      rw [Chan.swap_bound, Ref.swap_dang]; rfl

/-- A label with its channels exchanged. -/
def Lab.swap (k : Nat) (l : Lab S) : Lab S := ⟨l.ctl, fun i => (l.chan i).swap k⟩

namespace Iso

def emptySwap (k : Nat) : Iso (Shape.empty (S := S)) ((Shape.empty (S := S)).swap k) where
  to := fun v => v.elim
  fro := fun v => v.elim
  left := fun v => v.elim
  right := fun v => v.elim
  eto := fun e => e.elim
  efro := fun e => e.elim
  eleft := fun e => e.elim
  eright := fun e => e.elim
  ctl_eq := fun v => v.elim
  up_eq := fun v => v.elim
  port_eq := fun v => v.elim

def parSwap (k : Nat) (s t : Shape S) : Iso ((s.swap k).par (t.swap k)) ((s.par t).swap k) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := id
  efro := id
  eleft := fun _ => rfl
  eright := fun _ => rfl
  ctl_eq := fun
    | .inl _ => rfl
    | .inr _ => rfl
  up_eq := fun
    | .inl v => by
        show (s.up v).map Sum.inl = ((s.up v).map Sum.inl).map id
        cases s.up v <;> rfl
    | .inr v => by
        show (t.up v).map Sum.inr = ((t.up v).map Sum.inr).map id
        cases t.up v <;> rfl
  port_eq := fun
    | .inl v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show ((s.port v i).mapE Sum.inl).swap k = (((s.port v i).swap k).mapE Sum.inl).mapE id
        rw [Ref.swap_mapE]; exact (Ref.mapE_id _).symm
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show ((t.port v i).mapE Sum.inr).swap k = (((t.port v i).swap k).mapE Sum.inr).mapE id
        rw [Ref.swap_mapE]; exact (Ref.mapE_id _).symm

def resSwap (k : Nat) (s : Shape S) : Iso (s.swap (k + 1)).res (s.res.swap k) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := id
  efro := id
  eleft := fun _ => rfl
  eright := fun _ => rfl
  ctl_eq := fun _ => rfl
  up_eq := fun v => by
    show s.up v = (s.up v).map id
    cases s.up v <;> rfl
  port_eq := fun v i j hij => by
    have : i = j := Fin.ext hij
    subst this
    exact (Ref.res_swap k (s.port v i)).symm.trans (Ref.mapE_id _).symm

def nodeSwap (k : Nat) (l : Lab S) (s : Shape S) :
    Iso ((s.swap k).node (l.swap k)) ((s.node l).swap k) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := id
  efro := id
  eleft := fun _ => rfl
  eright := fun _ => rfl
  ctl_eq := fun
    | none => rfl
    | some _ => rfl
  up_eq := fun
    | none => rfl
    | some v => by
        show some (s.up v) = (some (s.up v)).map id
        rfl
  port_eq := fun
    | none, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        exact (Ref.ofChan_swap k (l.chan i)).symm.trans (Ref.mapE_id _).symm
    | some v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        exact (Ref.mapE_id _).symm

/-- A two-port label with its channels exchanged is the label exchanged. -/
def twoSwap (k : Nat) (c : C) (x y : Chan) {s t : Shape S} (e : Iso s t) :
    Iso (s.node (Lab.two c (x.swap k) (y.swap k))) (t.node ((Lab.two c x y).swap k)) :=
  Iso.node rfl (fun i j hij => by
    show (if j.val = 0 then x else y).swap k = (if i.val = 0 then x.swap k else y.swap k)
    rw [hij]
    by_cases h : j.val = 0 <;> simp [h]) e

end Iso

variable [NoAtomic S] [Binder S]

/-- The two binders' edges exchanged, every other edge kept. -/
def exchE {E : Type} : Option (Option (E ⊕ Empty) ⊕ Empty) → Option (Option (E ⊕ Empty) ⊕ Empty)
  | none => some (.inl none)
  | some (.inl none) => none
  | some (.inl (some x)) => some (.inl (some x))
  | some (.inr z) => z.elim

theorem exchE_exchE {E : Type} : ∀ x : Option (Option (E ⊕ Empty) ⊕ Empty), exchE (exchE x) = x
  | none => rfl
  | some (.inl none) => rfl
  | some (.inl (some _)) => rfl
  | some (.inr z) => z.elim

/-- The two binder nodes exchanged, every other node kept. -/
def exchV {V : Type} : (V ⊕ Option Empty) ⊕ Option Empty → (V ⊕ Option Empty) ⊕ Option Empty
  | .inl (.inl v) => .inl (.inl v)
  | .inl (.inr n) => .inr n
  | .inr n => .inl (.inr n)

theorem exchV_exchV {V : Type} : ∀ x : (V ⊕ Option Empty) ⊕ Option Empty, exchV (exchV x) = x
  | .inl (.inl _) => rfl
  | .inl (.inr _) => rfl
  | .inr _ => rfl

/-- A reference of the body, under the two restrictions, before and after
    the exchange. -/
theorem Ref.exch {E : Type} : ∀ r : Ref E,
    ((((r.swap 0).mapE (Sum.inl (β := Empty))).res).mapE (Sum.inl (β := Empty))).res =
      ((((r.mapE (Sum.inl (β := Empty))).res).mapE (Sum.inl (β := Empty))).res).mapE exchE
  | .edge _ => rfl
  | .free _ => rfl
  | .dang 0 => rfl
  | .dang 1 => rfl
  | .dang (_ + 2) => rfl

/-- **`νν s ≅ νν (s with 0 and 1 exchanged)`**, each restriction with its
    binder node. -/
def Iso.exch (s : Shape S) :
    Iso ((((s.par nuS).res).par nuS).res) (((((s.swap 0).par nuS).res).par nuS).res) where
  to := exchV
  fro := exchV
  left := exchV_exchV
  right := exchV_exchV
  eto := exchE
  efro := exchE
  eleft := exchE_exchE
  eright := exchE_exchE
  ctl_eq := fun
    | .inl (.inl _) => rfl
    | .inl (.inr none) => rfl
    | .inr none => rfl
  up_eq := fun
    | .inl (.inl v) => by
        show ((s.up v).map Sum.inl).map Sum.inl = (((s.up v).map Sum.inl).map Sum.inl).map exchV
        cases s.up v <;> rfl
    | .inl (.inr none) => rfl
    | .inr none => rfl
  port_eq := fun
    | .inl (.inl v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        exact Ref.exch (s.port v i)
    | .inl (.inr none), _, _, _ => rfl
    | .inr none, _, _, _ => rfl

/-- The binder node is untouched by an exchange above its index. -/
def Iso.nuSwap (k : Nat) : Iso (nuS (S := S)) ((nuS (S := S)).swap (k + 1)) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := id
  efro := id
  eleft := fun _ => rfl
  eright := fun _ => rfl
  ctl_eq := fun _ => rfl
  up_eq := fun
    | none => rfl
  port_eq := fun
    | none, i, j, hij => by
        show (Ref.dang 0 : Ref Empty).swap (k + 1) = (Ref.dang 0).mapE id
        rw [Ref.swap_dang, swapN_zero]; rfl

end Bigraph.Shapes
