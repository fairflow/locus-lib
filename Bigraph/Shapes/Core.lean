/-
  **Shapes: terms with de Bruijn binders, read as bigraphs**, generic in
  the signature.  A `Shape` is a forest of nodes with a set of edges and,
  for each port, a reference: an edge, a free name, or a dangling index.
  Each former of a calculus is an operation on shapes (`Shape.par`,
  `Shape.res`, `Shape.node`), and an isomorphism of shapes (`Iso`) is a
  support equivalence of the bigraphs they give, so structural congruence is
  a matter of isomorphisms between shape operations, proved once.

  Written for the CCS encodings (`Bigraph/CCSFull.lean`) and made generic
  for the π-calculus (`Pi/`): the signature is a parameter, with no atomic
  control (`NoAtomic`), and a node's label is its control and the channel of
  each port.
-/
import Bigraph.Binding
import Bigraph.Shapes.Chan

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

/-- A signature with no atomic control: a shape's nodes may hold others. -/
class NoAtomic {C : Type} (S : Sig C) : Prop where
  noAtomic : ∀ c, S.atomic c = false

/-- `Option A` is finite when `A` is. -/
def finOption {A : Type} (a : Finite A) : Finite (Option A) where
  elems := none :: a.elems.map some
  complete := by
    intro v
    cases v with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, a.complete x, rfl⟩)
  nodup := by
    refine List.nodup_cons.mpr ⟨?_, a.nodup.map some (fun x y hne h => hne (Option.some.inj h))⟩
    intro h
    obtain ⟨_, _, h⟩ := List.mem_map.mp h
    cases h
  decEq := letI := a.decEq; inferInstance

variable {C : Type} {S : Sig C}

/-! ## Labels -/

/-- What a node is: its control, and the channel of each of its ports. -/
structure Lab (S : Sig C) where
  ctl : C
  chan : Fin (S.ar ctl) → Chan

def Lab.shift (k : Nat) (l : Lab S) : Lab S := ⟨l.ctl, fun i => (l.chan i).shift k⟩

theorem Lab.ctl_shift (k : Nat) (l : Lab S) : (l.shift k).ctl = l.ctl := rfl

/-- A label whose port 0 is on `x` and every other port on `y`. -/
def Lab.two (c : C) (x y : Chan) : Lab S := ⟨c, fun i => if i.val = 0 then x else y⟩

theorem Lab.chan_shift (k : Nat) (l : Lab S) (i : Fin (S.ar (l.shift k).ctl))
    (j : Fin (S.ar l.ctl)) (h : i.val = j.val) : (l.shift k).chan i = (l.chan j).shift k := by
  show (l.chan i).shift k = _
  exact congrArg (Chan.shift k) (congrArg l.chan (Fin.ext h))

/-! ## References

Where a port points: an edge of the shape, a free name, or the `i`-th
binder above the shape (a dangling index). -/

inductive Ref (E : Type) where
  | edge (e : E)
  | free (n : Nat)
  | dang (i : Nat)

namespace Ref

variable {E F G : Type}

def mapE (f : E → F) : Ref E → Ref F
  | .edge e => .edge (f e)
  | .free n => .free n
  | .dang i => .dang i

/-- Crossing a `ν` upwards: the binder's index 0 becomes its edge. -/
def res : Ref E → Ref (Option E)
  | .edge e => .edge (some e)
  | .free n => .free n
  | .dang 0 => .edge none
  | .dang (i + 1) => .dang i

/-- Dangling indices at or above `k` move up by one. -/
def shift (k : Nat) : Ref E → Ref E
  | .edge e => .edge e
  | .free n => .free n
  | .dang i => if i < k then .dang i else .dang (i + 1)

/-- A channel, as seen from where it is written. -/
def ofChan : Chan → Ref E
  | .free n => .free n
  | .bound i => .dang i

/-- The free names of a reference, under `k` binders, `ρ` naming the rest. -/
def fv (ρ : Nat → Nat) (k : Nat) : Ref E → List Nat
  | .edge _ => []
  | .free n => [n]
  | .dang i => if i < k then [] else [ρ (i - k)]

theorem mapE_mapE (f : E → F) (g : F → G) :
    ∀ r : Ref E, (r.mapE f).mapE g = r.mapE (fun e => g (f e))
  | .edge _ => rfl
  | .free _ => rfl
  | .dang _ => rfl

theorem mapE_id : ∀ r : Ref E, r.mapE id = r
  | .edge _ => rfl
  | .free _ => rfl
  | .dang _ => rfl

theorem mapE_inv {f : E → F} {g : F → E} (h : ∀ e, g (f e) = e) :
    ∀ r : Ref E, (r.mapE f).mapE g = r
  | .edge e => congrArg Ref.edge (h e)
  | .free _ => rfl
  | .dang _ => rfl

theorem ofChan_mapE (f : E → F) : ∀ c : Chan, (ofChan c : Ref E).mapE f = ofChan c
  | .free _ => rfl
  | .bound _ => rfl

theorem res_mapE (f : E → F) : ∀ r : Ref E, (r.mapE f).res = r.res.mapE (Option.map f)
  | .edge _ => rfl
  | .free _ => rfl
  | .dang 0 => rfl
  | .dang (_ + 1) => rfl

theorem shift_mapE (f : E → F) (k : Nat) : ∀ r : Ref E, (r.mapE f).shift k = (r.shift k).mapE f
  | .edge _ => rfl
  | .free _ => rfl
  | .dang i => by
      show (if i < k then dang i else dang (i + 1)) = (if i < k then dang i else dang (i + 1)).mapE f
      by_cases h : i < k
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl

theorem res_shift (k : Nat) : ∀ r : Ref E, (r.shift (k + 1)).res = r.res.shift k
  | .edge _ => rfl
  | .free _ => rfl
  | .dang 0 => by
      show (if 0 < k + 1 then dang 0 else dang 1).res = (edge none : Ref (Option E))
      rw [if_pos (Nat.succ_pos k)]; rfl
  | .dang (i + 1) => by
      show (if i + 1 < k + 1 then dang (i + 1) else dang (i + 1 + 1)).res =
        (if i < k then dang i else dang (i + 1) : Ref (Option E))
      by_cases h : i < k
      · rw [if_pos (Nat.succ_lt_succ h), if_pos h]; rfl
      · rw [if_neg (fun h' => h (Nat.lt_of_succ_lt_succ h')), if_neg h]; rfl

theorem ofChan_shift (k : Nat) : ∀ c : Chan, (ofChan (c.shift k) : Ref E) = (ofChan c).shift k
  | .free _ => rfl
  | .bound i => by
      show ofChan (if i < k then Chan.bound i else Chan.bound (i + 1)) =
        (if i < k then dang i else dang (i + 1) : Ref E)
      by_cases h : i < k
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl

theorem fv_mapE (f : E → F) (ρ : Nat → Nat) (k : Nat) :
    ∀ r : Ref E, (r.mapE f).fv ρ k = r.fv ρ k
  | .edge _ => rfl
  | .free _ => rfl
  | .dang _ => rfl

theorem fv_res (ρ : Nat → Nat) (k : Nat) : ∀ r : Ref E, r.res.fv ρ k = r.fv ρ (k + 1)
  | .edge _ => rfl
  | .free _ => rfl
  | .dang 0 => by
      show [] = (if 0 < k + 1 then [] else [ρ (0 - (k + 1))])
      rw [if_pos (Nat.succ_pos k)]
  | .dang (i + 1) => by
      show (if i < k then [] else [ρ (i - k)]) =
        (if i + 1 < k + 1 then [] else [ρ (i + 1 - (k + 1))])
      by_cases h : i < k
      · rw [if_pos h, if_pos (Nat.succ_lt_succ h)]
      · rw [if_neg h, if_neg (fun h' => h (Nat.lt_of_succ_lt_succ h')), Nat.add_sub_add_right]

theorem fv_ofChan (ρ : Nat → Nat) (k : Nat) : ∀ c : Chan, (ofChan c : Ref E).fv ρ k = c.fv ρ k
  | .free _ => rfl
  | .bound _ => rfl

theorem mem_fv_dang (ρ : Nat → Nat) (i : Nat) : ρ i ∈ (dang i : Ref E).fv ρ 0 := by
  show ρ i ∈ (if i < 0 then [] else [ρ (i - 0)])
  rw [if_neg (Nat.not_lt_zero i), Nat.sub_zero]
  exact List.mem_singleton_self _

/-- The link a reference gives, when its names are outer names. -/
def link (X : NameSet Nat) (ρ : Nat → Nat) :
    (r : Ref E) → (∀ n ∈ r.fv ρ 0, n ∈ X.names) → E ⊕ X.Elt
  | .edge e, _ => .inl e
  | .free n, h => .inr ⟨n, h n (List.mem_singleton_self n)⟩
  | .dang i, h => .inr ⟨ρ i, h _ (mem_fv_dang ρ i)⟩

theorem link_mapE (X : NameSet Nat) (ρ : Nat → Nat) (f : E → F) :
    ∀ (r : Ref E) (r' : Ref F) (_ : r' = r.mapE f) h h',
      r'.link X ρ h' = mapLink f (r.link X ρ h)
  | .edge _, _, rfl, _, _ => rfl
  | .free _, _, rfl, _, _ => rfl
  | .dang _, _, rfl, _, _ => rfl

end Ref

/-! ## Shapes -/

/-- A forest of nodes with edges, each port pointing somewhere. -/
structure Shape (S : Sig C) where
  V : Type
  E : Type
  finV : Finite V
  finE : Finite E
  ctl : V → C
  /-- The node a node sits in, or `none` at the top. -/
  up : V → Option V
  depth : V → Nat
  up_depth : ∀ {v u}, up v = some u → depth u < depth v
  port : (v : V) → Fin (S.ar (ctl v)) → Ref E

namespace Shape

def empty : Shape S where
  V := Empty
  E := Empty
  finV := PlaceGraph.emptyFin
  finE := PlaceGraph.emptyFin
  ctl := fun v => v.elim
  up := fun v => v.elim
  depth := fun v => v.elim
  up_depth := fun {v} => v.elim
  port := fun v => v.elim

/-- Side by side. -/
def par (s t : Shape S) : Shape S where
  V := s.V ⊕ t.V
  E := s.E ⊕ t.E
  finV := s.finV.sum t.finV
  finE := s.finE.sum t.finE
  ctl := fun
    | .inl v => s.ctl v
    | .inr v => t.ctl v
  up := fun
    | .inl v => (s.up v).map .inl
    | .inr v => (t.up v).map .inr
  depth := fun
    | .inl v => s.depth v
    | .inr v => t.depth v
  up_depth := by
    intro v u h
    cases v with
    | inl v =>
        change (s.up v).map Sum.inl = some u at h
        cases hv : s.up v with
        | none => rw [hv] at h; cases h
        | some u' => rw [hv] at h; cases h; exact s.up_depth hv
    | inr v =>
        change (t.up v).map Sum.inr = some u at h
        cases hv : t.up v with
        | none => rw [hv] at h; cases h
        | some u' => rw [hv] at h; cases h; exact t.up_depth hv
  port := fun
    | .inl v => fun i => (s.port v i).mapE .inl
    | .inr v => fun i => (t.port v i).mapE .inr

/-- Under a `ν`: one more edge, the binder's. -/
def res (s : Shape S) : Shape S where
  V := s.V
  E := Option s.E
  finV := s.finV
  finE := finOption s.finE
  ctl := s.ctl
  up := s.up
  depth := s.depth
  up_depth := s.up_depth
  port := fun v i => (s.port v i).res

/-- A node labelled `l` holding `s`. -/
def node (l : Lab S) (s : Shape S) : Shape S where
  V := Option s.V
  E := s.E
  finV := finOption s.finV
  finE := s.finE
  ctl := fun
    | none => l.ctl
    | some v => s.ctl v
  up := fun
    | none => none
    | some v => some (s.up v)
  depth := fun
    | none => 0
    | some v => s.depth v + 1
  up_depth := by
    intro v u h
    cases v with
    | none => cases h
    | some v =>
        cases h
        cases hv : s.up v with
        | none => exact Nat.succ_pos _
        | some u' => exact Nat.succ_lt_succ (s.up_depth hv)
  port := fun
    | none => fun i => Ref.ofChan (l.chan i)
    | some v => s.port v

/-- Dangling indices at or above `k` move up by one. -/
def shift (k : Nat) (s : Shape S) : Shape S where
  V := s.V
  E := s.E
  finV := s.finV
  finE := s.finE
  ctl := s.ctl
  up := s.up
  depth := s.depth
  up_depth := s.up_depth
  port := fun v i => (s.port v i).shift k

/-! ### The bigraph of a shape -/

/-- Parents: the top nodes go to the regions `top` assigns. -/
def prntR {n : Nat} (s : Shape S) (top : s.V → Fin n) : Place 0 s.V → Parent s.V n
  | .inl i => i.elim0
  | .inr v => match s.up v with
    | none => .inr (top v)
    | some u => .inl u

theorem prntR_up {n : Nat} (s : Shape S) (top : s.V → Fin n) {v u : s.V}
    (h : s.prntR top (.inr v) = .inl u) : s.up v = some u := by
  change (match s.up v with | none => .inr (top v) | some u => .inl u) = (Sum.inl u : Parent s.V n) at h
  cases hv : s.up v with
  | none => rw [hv] at h; cases h
  | some u' => rw [hv] at h; cases h; rfl

theorem acyclicR {n : Nat} (s : Shape S) (top : s.V → Fin n) : ∀ v, Acc (Above (s.prntR top)) v := by
  have step : ∀ v u, Above (s.prntR top) u v → s.depth u < s.depth v :=
    fun v u h => s.up_depth (s.prntR_up top h)
  have key : ∀ n, ∀ v : s.V, s.depth v < n → Acc (Above (s.prntR top)) v := by
    intro n
    induction n with
    | zero => intro v hv; exact absurd hv (Nat.not_lt_zero _)
    | succ n ih =>
        intro v hv
        constructor
        intro u hu
        exact ih u (Nat.lt_of_lt_of_le (step v u hu) (Nat.le_of_lt_succ hv))
  exact fun v => key _ v (Nat.lt_succ_self _)

/-- Every free name of every port is an outer name. -/
def Names (X : NameSet Nat) (ρ : Nat → Nat) (s : Shape S) : Prop :=
  ∀ v i, ∀ n ∈ (s.port v i).fv ρ 0, n ∈ X.names

/-- **The bigraph of a shape**, with outer face `J`, the top nodes in the
    regions `top` assigns. -/
def bgR [NoAtomic S] (J : Iface Nat) (ρ : Nat → Nat) (s : Shape S) (top : s.V → Fin J.width)
    (h : s.Names J.names ρ) : Bg S Iface.origin J where
  V := s.V
  E := s.E
  finV := s.finV
  finE := s.finE
  ctrl := s.ctl
  prnt := s.prntR top
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨v, i⟩ => (s.port v i).link J.names ρ (h v i)
  acyclic := s.acyclicR top
  atomic_childless := fun _ _ _ => NoAtomic.noAtomic _

/-- **The bigraph of a shape**, in one region, over the outer names `X`. -/
abbrev bg [NoAtomic S] (X : NameSet Nat) (ρ : Nat → Nat) (s : Shape S) (h : s.Names X ρ) :
    Bg S Iface.origin ⟨1, X⟩ :=
  s.bgR ⟨1, X⟩ ρ (fun _ => 0) h

end Shape

/-! ## Isomorphisms of shapes -/

theorem omap_inv {A B : Type} {f : A → B} {g : B → A} (h : ∀ a, g (f a) = a) :
    ∀ o : Option A, (o.map f).map g = o
  | none => rfl
  | some a => congrArg some (h a)

/-- Bijections of nodes and edges keeping controls, parents and ports. -/
structure Iso (s t : Shape S) where
  to : s.V → t.V
  fro : t.V → s.V
  left : ∀ v, fro (to v) = v
  right : ∀ v, to (fro v) = v
  eto : s.E → t.E
  efro : t.E → s.E
  eleft : ∀ e, efro (eto e) = e
  eright : ∀ e, eto (efro e) = e
  ctl_eq : ∀ v, t.ctl (to v) = s.ctl v
  up_eq : ∀ v, t.up (to v) = (s.up v).map to
  port_eq : ∀ v (i : Fin (S.ar (s.ctl v))) (j : Fin (S.ar (t.ctl (to v)))),
    i.val = j.val → t.port (to v) j = (s.port v i).mapE eto

namespace Iso

/-- An isomorphism of shapes is a support equivalence of their bigraphs. -/
def equivR [NoAtomic S] {J : Iface Nat} {ρ : Nat → Nat} {s t : Shape S} (e : Iso s t)
    {stop : s.V → Fin J.width} {ttop : t.V → Fin J.width} (htop : ∀ v, ttop (e.to v) = stop v)
    (hs : s.Names J.names ρ) (ht : t.Names J.names ρ) :
    s.bgR J ρ stop hs ≏ t.bgR J ρ ttop ht where
  nodeTo := e.to
  nodeFrom := e.fro
  edgeTo := e.eto
  edgeFrom := e.efro
  node_left := e.left
  node_right := e.right
  edge_left := e.eleft
  edge_right := e.eright
  ctrl_eq := e.ctl_eq
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact s.elim0
    | inr v =>
        show t.prntR ttop (.inr (e.to v)) = PlaceGraph.mapParent e.to (s.prntR stop (.inr v))
        simp only [Shape.prntR, e.up_eq v, htop v]
        cases s.up v <;> rfl
  link_eq := by
    intro x y hxy
    cases hxy with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port v w hvw i j hij =>
        subst hvw
        exact Ref.link_mapE J.names ρ e.eto _ _ (e.port_eq v i j hij) _ _

def equiv [NoAtomic S] {X : NameSet Nat} {ρ : Nat → Nat} {s t : Shape S} (e : Iso s t) (hs : s.Names X ρ)
    (ht : t.Names X ρ) : s.bg X ρ hs ≏ t.bg X ρ ht :=
  e.equivR (J := ⟨1, X⟩) (stop := fun _ => 0) (ttop := fun _ => 0) (fun _ => rfl) hs ht

def refl (s : Shape S) : Iso s s where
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
    exact (Ref.mapE_id _).symm

def symm {s t : Shape S} (e : Iso s t) : Iso t s where
  to := e.fro
  fro := e.to
  left := e.right
  right := e.left
  eto := e.efro
  efro := e.eto
  eleft := e.eright
  eright := e.eleft
  ctl_eq := fun v => by
    have h := e.ctl_eq (e.fro v)
    rw [e.right v] at h
    exact h.symm
  up_eq := fun v => by
    have h := e.up_eq (e.fro v)
    rw [e.right v] at h
    rw [h, omap_inv e.left]
  port_eq := fun v i j hij => by
    have key : ∀ w (hw : e.to (e.fro v) = w) (i' : Fin (S.ar (t.ctl w))),
        j.val = i'.val → t.port w i' = (s.port (e.fro v) j).mapE e.eto := by
      intro w hw i' hi'
      subst hw
      exact e.port_eq _ j i' hi'
    rw [key v (e.right v) i hij.symm, Ref.mapE_inv e.eleft]

def trans {s t u : Shape S} (e : Iso s t) (f : Iso t u) : Iso s u where
  to := fun v => f.to (e.to v)
  fro := fun v => e.fro (f.fro v)
  left := fun v => by rw [f.left, e.left]
  right := fun v => by rw [e.right, f.right]
  eto := fun x => f.eto (e.eto x)
  efro := fun x => e.efro (f.efro x)
  eleft := fun x => by rw [f.eleft, e.eleft]
  eright := fun x => by rw [e.eright, f.eright]
  ctl_eq := fun v => (f.ctl_eq (e.to v)).trans (e.ctl_eq v)
  up_eq := fun v => by
    rw [f.up_eq, e.up_eq]
    cases s.up v <;> rfl
  port_eq := fun v i k hik => by
    have hj : i.val < S.ar (t.ctl (e.to v)) := by rw [e.ctl_eq v]; exact i.isLt
    rw [f.port_eq (e.to v) ⟨i.val, hj⟩ k hik, e.port_eq v i ⟨i.val, hj⟩ rfl, Ref.mapE_mapE]

/-! ### Congruence -/

def par {s s' t t' : Shape S} (e : Iso s s') (f : Iso t t') : Iso (s.par t) (s'.par t') where
  to := Sum.map e.to f.to
  fro := Sum.map e.fro f.fro
  left := fun
    | .inl v => congrArg Sum.inl (e.left v)
    | .inr v => congrArg Sum.inr (f.left v)
  right := fun
    | .inl v => congrArg Sum.inl (e.right v)
    | .inr v => congrArg Sum.inr (f.right v)
  eto := Sum.map e.eto f.eto
  efro := Sum.map e.efro f.efro
  eleft := fun
    | .inl x => congrArg Sum.inl (e.eleft x)
    | .inr x => congrArg Sum.inr (f.eleft x)
  eright := fun
    | .inl x => congrArg Sum.inl (e.eright x)
    | .inr x => congrArg Sum.inr (f.eright x)
  ctl_eq := fun
    | .inl v => e.ctl_eq v
    | .inr v => f.ctl_eq v
  up_eq := fun
    | .inl v => by
        show (s'.up (e.to v)).map Sum.inl = ((s.up v).map Sum.inl).map (Sum.map e.to f.to)
        rw [e.up_eq]; cases s.up v <;> rfl
    | .inr v => by
        show (t'.up (f.to v)).map Sum.inr = ((t.up v).map Sum.inr).map (Sum.map e.to f.to)
        rw [f.up_eq]; cases t.up v <;> rfl
  port_eq := fun
    | .inl v, i, j, hij => by
        show (s'.port (e.to v) j).mapE Sum.inl = ((s.port v i).mapE Sum.inl).mapE (Sum.map e.eto f.eto)
        rw [e.port_eq v i j hij, Ref.mapE_mapE, Ref.mapE_mapE]; rfl
    | .inr v, i, j, hij => by
        show (t'.port (f.to v) j).mapE Sum.inr = ((t.port v i).mapE Sum.inr).mapE (Sum.map e.eto f.eto)
        rw [f.port_eq v i j hij, Ref.mapE_mapE, Ref.mapE_mapE]; rfl

def res {s t : Shape S} (e : Iso s t) : Iso s.res t.res where
  to := e.to
  fro := e.fro
  left := e.left
  right := e.right
  eto := Option.map e.eto
  efro := Option.map e.efro
  eleft := omap_inv e.eleft
  eright := omap_inv e.eright
  ctl_eq := e.ctl_eq
  up_eq := e.up_eq
  port_eq := fun v i j hij => by
    show (t.port (e.to v) j).res = (s.port v i).res.mapE (Option.map e.eto)
    rw [e.port_eq v i j hij, Ref.res_mapE]

def node {l l' : Lab S} {s t : Shape S} (hl : l'.ctl = l.ctl)
    (hc : ∀ (i : Fin (S.ar l.ctl)) (j : Fin (S.ar l'.ctl)), i.val = j.val → l'.chan j = l.chan i)
    (e : Iso s t) : Iso (s.node l) (t.node l') where
  to := Option.map e.to
  fro := Option.map e.fro
  left := omap_inv e.left
  right := omap_inv e.right
  eto := e.eto
  efro := e.efro
  eleft := e.eleft
  eright := e.eright
  ctl_eq := fun
    | none => hl
    | some v => e.ctl_eq v
  up_eq := fun
    | none => rfl
    | some v => congrArg some (e.up_eq v)
  port_eq := fun
    | none, i, j, hij => by
        show Ref.ofChan (l'.chan j) = (Ref.ofChan (l.chan i)).mapE e.eto
        rw [hc i j hij, Ref.ofChan_mapE]
    | some v, i, j, hij => e.port_eq v i j hij

/-- The same label on both sides. -/
def node' (l : Lab S) {s t : Shape S} (e : Iso s t) : Iso (s.node l) (t.node l) :=
  node rfl (fun _ _ hij => congrArg l.chan (Fin.ext hij.symm)) e


/-! ### The laws of structural congruence, on shapes -/

def parComm (s t : Shape S) : Iso (s.par t) (t.par s) where
  to := Sum.swap
  fro := Sum.swap
  left := fun
    | .inl _ => rfl
    | .inr _ => rfl
  right := fun
    | .inl _ => rfl
    | .inr _ => rfl
  eto := Sum.swap
  efro := Sum.swap
  eleft := fun
    | .inl _ => rfl
    | .inr _ => rfl
  eright := fun
    | .inl _ => rfl
    | .inr _ => rfl
  ctl_eq := fun
    | .inl _ => rfl
    | .inr _ => rfl
  up_eq := fun
    | .inl v => by
        show (s.up v).map Sum.inr = ((s.up v).map Sum.inl).map Sum.swap
        cases s.up v <;> rfl
    | .inr v => by
        show (t.up v).map Sum.inl = ((t.up v).map Sum.inr).map Sum.swap
        cases t.up v <;> rfl
  port_eq := fun
    | .inl v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        exact (Ref.mapE_mapE Sum.inl Sum.swap (s.port v i)).symm
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        exact (Ref.mapE_mapE Sum.inr Sum.swap (t.port v i)).symm

def assocTo {A B C : Type} : (A ⊕ B) ⊕ C → A ⊕ (B ⊕ C)
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr c => .inr (.inr c)

def assocFro {A B C : Type} : A ⊕ (B ⊕ C) → (A ⊕ B) ⊕ C
  | .inl a => .inl (.inl a)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr c) => .inr c

theorem assoc_left {A B C : Type} : ∀ x : (A ⊕ B) ⊕ C, assocFro (assocTo x) = x
  | .inl (.inl _) => rfl
  | .inl (.inr _) => rfl
  | .inr _ => rfl

theorem assoc_right {A B C : Type} : ∀ x : A ⊕ (B ⊕ C), assocTo (assocFro x) = x
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

def parAssoc (s t u : Shape S) : Iso ((s.par t).par u) (s.par (t.par u)) where
  to := assocTo
  fro := assocFro
  left := assoc_left
  right := assoc_right
  eto := assocTo
  efro := assocFro
  eleft := assoc_left
  eright := assoc_right
  ctl_eq := fun
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  up_eq := fun
    | .inl (.inl v) => by
        show (s.up v).map Sum.inl = (((s.up v).map Sum.inl).map Sum.inl).map assocTo
        cases s.up v <;> rfl
    | .inl (.inr v) => by
        show ((t.up v).map Sum.inl).map Sum.inr = (((t.up v).map Sum.inr).map Sum.inl).map assocTo
        cases t.up v <;> rfl
    | .inr v => by
        show ((u.up v).map Sum.inr).map Sum.inr = ((u.up v).map Sum.inr).map assocTo
        cases u.up v <;> rfl
  port_eq := fun
    | .inl (.inl v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show (s.port v i).mapE Sum.inl = (((s.port v i).mapE Sum.inl).mapE Sum.inl).mapE assocTo
        rw [Ref.mapE_mapE, Ref.mapE_mapE]; rfl
    | .inl (.inr v), i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show ((t.port v i).mapE Sum.inl).mapE Sum.inr =
          (((t.port v i).mapE Sum.inr).mapE Sum.inl).mapE assocTo
        rw [Ref.mapE_mapE, Ref.mapE_mapE, Ref.mapE_mapE]; rfl
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show ((u.port v i).mapE Sum.inr).mapE Sum.inr = ((u.port v i).mapE Sum.inr).mapE assocTo
        rw [Ref.mapE_mapE, Ref.mapE_mapE]; rfl

def nilTo {A : Type} : A ⊕ Empty → A
  | .inl a => a
  | .inr x => x.elim

def parNil (s : Shape S) : Iso (s.par Shape.empty) s where
  to := nilTo
  fro := Sum.inl
  left := fun
    | .inl _ => rfl
    | .inr x => x.elim
  right := fun _ => rfl
  eto := nilTo
  efro := Sum.inl
  eleft := fun
    | .inl _ => rfl
    | .inr x => x.elim
  eright := fun _ => rfl
  ctl_eq := fun
    | .inl _ => rfl
    | .inr x => x.elim
  up_eq := fun
    | .inl v => by
        show s.up v = ((s.up v).map Sum.inl).map nilTo
        cases s.up v <;> rfl
    | .inr x => x.elim
  port_eq := fun
    | .inl v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show s.port v i = ((s.port v i).mapE Sum.inl).mapE nilTo
        rw [Ref.mapE_mapE]; exact (Ref.mapE_id _).symm
    | .inr x, _, _, _ => x.elim

/-! ### Scope extrusion -/

def extrTo {A B : Type} : A ⊕ Option B → Option (A ⊕ B)
  | .inl a => some (.inl a)
  | .inr none => none
  | .inr (some b) => some (.inr b)

def extrFro {A B : Type} : Option (A ⊕ B) → A ⊕ Option B
  | none => .inr none
  | some (.inl a) => .inl a
  | some (.inr b) => .inr (some b)

theorem extr_left {A B : Type} : ∀ x : A ⊕ Option B, extrFro (extrTo x) = x
  | .inl _ => rfl
  | .inr none => rfl
  | .inr (some _) => rfl

theorem extr_right {A B : Type} : ∀ x : Option (A ⊕ B), extrTo (extrFro x) = x
  | none => rfl
  | some (.inl _) => rfl
  | some (.inr _) => rfl

theorem extr_port_l {A B : Type} : ∀ r : Ref A,
    ((r.shift 0).mapE (Sum.inl (β := B))).res = (r.mapE Sum.inl).mapE extrTo
  | .edge _ => rfl
  | .free _ => rfl
  | .dang i => by
      show ((if i < 0 then Ref.dang i else Ref.dang (i + 1)).mapE (Sum.inl (β := B))).res = _
      rw [if_neg (Nat.not_lt_zero i)]; rfl

theorem extr_port_r {A B : Type} : ∀ r : Ref B,
    (r.mapE (Sum.inr (α := A))).res = (r.res.mapE Sum.inr).mapE extrTo
  | .edge _ => rfl
  | .free _ => rfl
  | .dang 0 => rfl
  | .dang (_ + 1) => rfl

/-- **Scope extrusion** on shapes: `s | νt ≅ ν(s↑ | t)`.  The nodes stay
    where they are; the binder's edge moves out. -/
def resPar (s t : Shape S) : Iso (s.par t.res) ((s.shift 0).par t).res where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := extrTo
  efro := extrFro
  eleft := extr_left
  eright := extr_right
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
        exact extr_port_l _
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        exact extr_port_r _

/-! ### Shifting commutes with the shape operations -/

def emptyShift (k : Nat) : Iso (Shape.empty (S := S)) ((Shape.empty (S := S)).shift k) where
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

def parShift (k : Nat) (s t : Shape S) : Iso ((s.shift k).par (t.shift k)) ((s.par t).shift k) where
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
        show ((s.port v i).mapE Sum.inl).shift k = (((s.port v i).shift k).mapE Sum.inl).mapE id
        rw [Ref.shift_mapE]; exact (Ref.mapE_id _).symm
    | .inr v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show ((t.port v i).mapE Sum.inr).shift k = (((t.port v i).shift k).mapE Sum.inr).mapE id
        rw [Ref.shift_mapE]; exact (Ref.mapE_id _).symm

def resShift (k : Nat) (s : Shape S) : Iso (s.shift (k + 1)).res (s.res.shift k) where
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
    exact (Ref.res_shift k (s.port v i)).symm.trans (Ref.mapE_id _).symm

def nodeShift (k : Nat) (l : Lab S) (s : Shape S) :
    Iso ((s.shift k).node (l.shift k)) ((s.node l).shift k) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := id
  efro := id
  eleft := fun _ => rfl
  eright := fun _ => rfl
  ctl_eq := fun
    | none => (Lab.ctl_shift k l).symm
    | some _ => rfl
  up_eq := fun
    | none => rfl
    | some _ => rfl
  port_eq := fun
    | none, i, j, hij => by
        exact ((congrArg Ref.ofChan (Lab.chan_shift k l i j hij)).trans
          (Ref.ofChan_shift k _)).symm.trans (Ref.mapE_id _).symm
    | some v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        exact (Ref.mapE_id _).symm

/-- A two-port label with its channels shifted is the label shifted. -/
def twoShift (k : Nat) (c : C) (x y : Chan) {s t : Shape S} (e : Iso s t) :
    Iso (s.node (Lab.two c (x.shift k) (y.shift k))) (t.node ((Lab.two c x y).shift k)) :=
  Iso.node rfl (fun i j hij => by
    show (if j.val = 0 then x else y).shift k = (if i.val = 0 then x.shift k else y.shift k)
    rw [hij]
    by_cases h : j.val = 0 <;> simp [h]) e

end Iso

theorem Ref.mem_fv_mapE {E F : Type} {f : E → F} {ρ : Nat → Nat} {k n : Nat} {r : Ref E}
    (h : n ∈ (r.mapE f).fv ρ k) : n ∈ r.fv ρ k := by
  rw [Ref.fv_mapE] at h; exact h

theorem Ref.mem_fv_res {E : Type} {ρ : Nat → Nat} {k n : Nat} {r : Ref E}
    (h : n ∈ r.res.fv ρ k) : n ∈ r.fv ρ (k + 1) := by
  rw [Ref.fv_res] at h; exact h

theorem Ref.mem_fv_ofChan {E : Type} {ρ : Nat → Nat} {k n : Nat} {c : Chan}
    (h : n ∈ (Ref.ofChan c : Ref E).fv ρ k) : n ∈ c.fv ρ k := by
  rw [Ref.fv_ofChan] at h; exact h

end Bigraph.Shapes
