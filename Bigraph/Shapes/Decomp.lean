/-
  **Taking an isomorphism of shapes apart.**  An isomorphism of `ν`-shapes
  that sends a binder to a binder restricts to the bodies (`Iso.unres`);
  one that sends a node to a node restricts to the contents and fixes the
  label (`Iso.unnode`, `Iso.unnode_lab`); one between two juxtapositions
  that keeps each side on its side splits (`Iso.splitL`, `Iso.splitR`),
  and a tree goes wherever its root goes (`Iso.to_inl_of_root`).  And equal
  agents with no idle edge and no dangling index have isomorphic shapes
  (`Iso.of_mk_eq`).  These are the converse direction of `Bigraph/Shapes/Core.lean`'s
  constructions, used for the converse of congruence soundness.
-/
import Bigraph.Shapes.Canon
import Bigraph.Shapes.Scope

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

variable {C : Type} {S : Sig C}

/-- Every edge is reached by a port. -/
def Shape.Used (s : Shape S) : Prop := ∀ x : s.E, ∃ v i, s.port v i = .edge x

/-- No port reaches past the shape's own binders. -/
def Shape.NoDang (s : Shape S) : Prop := ∀ v i j, s.port v i ≠ .dang j

/-! ## Reading a value back -/

/-- The value of an option known not to be `none`. -/
def fromSome {A : Type} : (o : Option A) → o ≠ none → A
  | none, h => absurd rfl h
  | some a, _ => a

theorem fromSome_spec {A : Type} : ∀ (o : Option A) (h : o ≠ none), some (fromSome o h) = o
  | none, h => absurd rfl h
  | some _, _ => rfl

/-- The left component of a sum known not to be a right one. -/
def fromInl {A B : Type} : (w : A ⊕ B) → (∀ b, w ≠ .inr b) → A
  | .inl a, _ => a
  | .inr b, h => absurd rfl (h b)

theorem fromInl_spec {A B : Type} : ∀ (w : A ⊕ B) (h : ∀ b, w ≠ .inr b), Sum.inl (fromInl w h) = w
  | .inl _, _ => rfl
  | .inr b, h => absurd rfl (h b)

/-- A sum that is not a left one is, swapped, not a right one. -/
theorem swap_ne_inr {A B : Type} : ∀ {w : A ⊕ B}, (∀ a, w ≠ .inl a) → ∀ b, Sum.swap w ≠ .inr b
  | .inl a, h, _, _ => h a rfl
  | .inr _, _, _, hb => nomatch hb

theorem swap_swap {A B : Type} : ∀ w : A ⊕ B, Sum.swap (Sum.swap w) = w
  | .inl _ => rfl
  | .inr _ => rfl

/-- An inverse pair of maps on options, one fixing `none`: so does the other. -/
theorem inv_none {A B : Type} {f : Option A → Option B} {g : Option B → Option A}
    (hl : ∀ a, g (f a) = a) (h : f none = none) : g none = none := by
  have h1 := hl none
  rw [h] at h1
  exact h1

/-- …and then neither sends a `some` to `none`. -/
theorem some_ne_none_of_inv {A B : Type} {f : Option A → Option B} {g : Option B → Option A}
    (hl : ∀ a, g (f a) = a) (hg : g none = none) (a : A) : f (some a) ≠ none := by
  intro ha
  have h1 := hl (some a)
  rw [ha, hg] at h1
  cases h1

theorem omap_inl_inj {A B : Type} : ∀ {o o' : Option A},
    o.map (Sum.inl (β := B)) = o'.map Sum.inl → o = o'
  | none, none, _ => rfl
  | some _, some _, h => congrArg some (Sum.inl.inj (Option.some.inj h))
  | none, some _, h => nomatch h
  | some _, none, h => nomatch h

/-! ## References read back -/

theorem Ref.mapE_congr {E F : Type} {f g : E → F} (h : ∀ x, f x = g x) :
    ∀ r : Ref E, r.mapE f = r.mapE g
  | .edge x => congrArg Ref.edge (h x)
  | .free _ => rfl
  | .dang _ => rfl

theorem Ref.mapE_inl_inj {A B : Type} : ∀ {r r' : Ref A},
    r.mapE (Sum.inl (β := B)) = r'.mapE Sum.inl → r = r'
  | .edge _, .edge _, h => congrArg Ref.edge (Sum.inl.inj (Ref.edge.inj h))
  | .free _, .free _, h => congrArg Ref.free (Ref.free.inj h)
  | .dang _, .dang _, h => congrArg Ref.dang (Ref.dang.inj h)
  | .edge _, .free _, h => nomatch h
  | .edge _, .dang _, h => nomatch h
  | .free _, .edge _, h => nomatch h
  | .free _, .dang _, h => nomatch h
  | .dang _, .edge _, h => nomatch h
  | .dang _, .free _, h => nomatch h

/-- A left reference never reaches a right edge. -/
theorem Ref.mapE_inl_ne_edge_inr {A B : Type} :
    ∀ (q : Ref A) (b : B), q.mapE (Sum.inl (β := B)) ≠ Ref.edge (Sum.inr b)
  | .edge _, _, h => nomatch h
  | .free _, _, h => nomatch h
  | .dang _, _, h => nomatch h

theorem Ref.ofChan_inj {E : Type} : ∀ {c c' : Chan}, (Ref.ofChan c : Ref E) = Ref.ofChan c' → c = c'
  | .free _, .free _, h => congrArg Chan.free (Ref.free.inj h)
  | .bound _, .bound _, h => congrArg Chan.bound (Ref.dang.inj h)
  | .free _, .bound _, h => nomatch h
  | .bound _, .free _, h => nomatch h

/-- **Crossing a `ν` upwards, undone**: along an edge map that keeps the
    binder's edge, the references below agree. -/
theorem Ref.eq_of_res {A B : Type} {f : Option A → Option B} {g : A → B} (hf0 : f none = none)
    (hf : ∀ a, f (some a) = some (g a)) :
    ∀ (r : Ref A) (r' : Ref B), r'.res = r.res.mapE f → r' = r.mapE g := by
  intro r r' h
  cases r with
  | edge a =>
      have h1 : r'.res = Ref.edge (some (g a)) := h.trans (congrArg Ref.edge (hf a))
      cases r' with
      | edge b =>
          have h2 : some b = some (g a) := Ref.edge.inj h1
          exact congrArg Ref.edge (Option.some.inj h2)
      | free _ => exact nomatch h1
      | dang k =>
          cases k with
          | zero =>
              have h2 : (none : Option B) = some (g a) := Ref.edge.inj h1
              exact nomatch h2
          | succ _ => exact nomatch h1
  | free n =>
      cases r' with
      | edge _ => exact nomatch h
      | free m => exact congrArg Ref.free (Ref.free.inj h)
      | dang k =>
          cases k with
          | zero => exact nomatch h
          | succ _ => exact nomatch h
  | dang k =>
      cases k with
      | zero =>
          have h1 : r'.res = Ref.edge none := h.trans (congrArg Ref.edge hf0)
          cases r' with
          | edge b =>
              have h2 : some b = none := Ref.edge.inj h1
              exact nomatch h2
          | free _ => exact nomatch h1
          | dang m =>
              cases m with
              | zero => rfl
              | succ _ => exact nomatch h1
      | succ k =>
          cases r' with
          | edge _ => exact nomatch h
          | free _ => exact nomatch h
          | dang m =>
              cases m with
              | zero => exact nomatch h
              | succ m =>
                  have h2 : m = k := Ref.dang.inj h
                  exact congrArg (fun n => Ref.dang (n + 1)) h2

/-- **A reference with no dangling index is read back from its link**, the
    outer names kept by the interface isomorphism. -/
theorem Ref.eq_of_link {E F : Type} {X : NameSet Nat} {ρ : Nat → Nat}
    {κ : IfaceIso (⟨1, X⟩ : Iface Nat) ⟨1, X⟩} (hκ : ∀ a, (κ.nameTo a).val = a.val) (f : E → F) :
    ∀ (r : Ref E) (r' : Ref F), (∀ k, r ≠ .dang k) → (∀ k, r' ≠ .dang k) →
      ∀ h h', r'.link X ρ h' = mapLinkI κ f (r.link X ρ h) → r' = r.mapE f := by
  intro r r' hr hr' h h' hl
  cases r with
  | dang k => exact absurd rfl (hr k)
  | edge x =>
      cases r' with
      | dang k => exact absurd rfl (hr' k)
      | edge y =>
          have h1 : (Sum.inl y : F ⊕ X.Elt) = Sum.inl (f x) := hl
          exact congrArg Ref.edge (Sum.inl.inj h1)
      | free m =>
          have h1 : (Sum.inr ⟨m, h' m (List.mem_singleton_self m)⟩ : F ⊕ X.Elt) = Sum.inl (f x) := hl
          exact nomatch h1
  | free n =>
      cases r' with
      | dang k => exact absurd rfl (hr' k)
      | edge y =>
          have h1 : (Sum.inl y : F ⊕ X.Elt) =
              Sum.inr (κ.nameTo ⟨n, h n (List.mem_singleton_self n)⟩) := hl
          exact nomatch h1
      | free m =>
          have h1 : (Sum.inr ⟨m, h' m (List.mem_singleton_self m)⟩ : F ⊕ X.Elt) =
              Sum.inr (κ.nameTo ⟨n, h n (List.mem_singleton_self n)⟩) := hl
          exact congrArg Ref.free ((congrArg Subtype.val (Sum.inr.inj h1)).trans (hκ _))

/-! ## An isomorphism at a given image -/


theorem Iso.ctl_at {s t : Shape S} (e : Iso s t) (v : s.V) (w : t.V) (hw : e.to v = w) :
    t.ctl w = s.ctl v := by
  subst hw
  exact e.ctl_eq v

theorem Iso.up_at {s t : Shape S} (e : Iso s t) (v : s.V) (w : t.V) (hw : e.to v = w) :
    t.up w = (s.up v).map e.to := by
  subst hw
  exact e.up_eq v

theorem Iso.port_at {s t : Shape S} (e : Iso s t) (v : s.V) (w : t.V) (hw : e.to v = w)
    (i : Fin (S.ar (s.ctl v))) (j : Fin (S.ar (t.ctl w))) (hij : i.val = j.val) :
    t.port w j = (s.port v i).mapE e.eto := by
  subst hw
  exact e.port_eq v i j hij

theorem Iso.lt_ar_at {s t : Shape S} (e : Iso s t) {v : s.V} {w : t.V} (hw : e.to v = w)
    (i : Fin (S.ar (s.ctl v))) : i.val < S.ar (t.ctl w) := by
  rw [e.ctl_at v w hw]
  exact i.isLt

/-! ## Under a restriction -/

theorem Iso.res_eto_some {s t : Shape S} (e : Iso s.res t.res) (h : e.eto none = none) (x : s.E) :
    e.eto (some x) ≠ none :=
  some_ne_none_of_inv e.eleft (inv_none e.eleft h) x

theorem Iso.res_efro_some {s t : Shape S} (e : Iso s.res t.res) (h : e.eto none = none) (y : t.E) :
    e.efro (some y) ≠ none :=
  some_ne_none_of_inv e.eright h y

/-- The edge map of the bodies. -/
def Iso.unresE {s t : Shape S} (e : Iso s.res t.res) (h : e.eto none = none) (x : s.E) : t.E :=
  fromSome (e.eto (some x)) (e.res_eto_some h x)

theorem Iso.unresE_spec {s t : Shape S} (e : Iso s.res t.res) (h : e.eto none = none) (x : s.E) :
    some (e.unresE h x) = e.eto (some x) :=
  fromSome_spec _ _

/-- A restriction removed, when its edge goes to the other's. -/
def Iso.unres {s t : Shape S} (e : Iso s.res t.res) (h : e.eto none = none) : Iso s t where
  to := e.to
  fro := e.fro
  left := e.left
  right := e.right
  eto := e.unresE h
  efro := e.symm.unresE (inv_none e.eleft h)
  eleft := fun x => Option.some.inj ((e.symm.unresE_spec (inv_none e.eleft h) (e.unresE h x)).trans
    ((congrArg e.efro (e.unresE_spec h x)).trans (e.eleft (some x))))
  eright := fun y => Option.some.inj ((e.unresE_spec h (e.symm.unresE (inv_none e.eleft h) y)).trans
    ((congrArg e.eto (e.symm.unresE_spec (inv_none e.eleft h) y)).trans (e.eright (some y))))
  ctl_eq := e.ctl_eq
  up_eq := e.up_eq
  port_eq := fun v i j hij =>
    Ref.eq_of_res h (fun x => (e.unresE_spec h x).symm) _ _ (e.port_eq v i j hij)

theorem Iso.unres_to {s t : Shape S} (e : Iso s.res t.res) (h : e.eto none = none) :
    (Iso.unres e h).to = e.to := rfl

/-! ## Under a node -/

/-- The node map of the contents. -/
def Iso.unnodeTo {l l' : Lab S} {s t : Shape S} (e : Iso (s.node l) (t.node l'))
    (h : e.to none = none) (v : s.V) : t.V :=
  fromSome (e.to (some v)) (some_ne_none_of_inv e.left (inv_none e.left h) v)

theorem Iso.unnodeTo_spec {l l' : Lab S} {s t : Shape S} (e : Iso (s.node l) (t.node l'))
    (h : e.to none = none) (v : s.V) : some (e.unnodeTo h v) = e.to (some v) :=
  fromSome_spec _ _

/-- A node removed, when it goes to the other's. -/
def Iso.unnode {l l' : Lab S} {s t : Shape S} (e : Iso (s.node l) (t.node l'))
    (h : e.to none = none) : Iso s t where
  to := e.unnodeTo h
  fro := e.symm.unnodeTo (inv_none e.left h)
  left := fun v => Option.some.inj ((e.symm.unnodeTo_spec (inv_none e.left h) (e.unnodeTo h v)).trans
    ((congrArg e.fro (e.unnodeTo_spec h v)).trans (e.left (some v))))
  right := fun w => Option.some.inj ((e.unnodeTo_spec h (e.symm.unnodeTo (inv_none e.left h) w)).trans
    ((congrArg e.to (e.symm.unnodeTo_spec (inv_none e.left h) w)).trans (e.right (some w))))
  eto := e.eto
  efro := e.efro
  eleft := e.eleft
  eright := e.eright
  ctl_eq := fun v => e.ctl_at (some v) (some (e.unnodeTo h v)) (e.unnodeTo_spec h v).symm
  up_eq := fun v => by
    have h1 : some (t.up (e.unnodeTo h v)) = some (e.to (s.up v)) :=
      e.up_at (some v) (some (e.unnodeTo h v)) (e.unnodeTo_spec h v).symm
    rw [Option.some.inj h1]
    cases s.up v with
    | none => exact h
    | some u => exact (e.unnodeTo_spec h u).symm
  port_eq := fun v i j hij =>
    e.port_at (some v) (some (e.unnodeTo h v)) (e.unnodeTo_spec h v).symm i j hij

theorem Iso.unnode_to {l l' : Lab S} {s t : Shape S} (e : Iso (s.node l) (t.node l'))
    (h : e.to none = none) (v : s.V) : some ((Iso.unnode e h).to v) = e.to (some v) :=
  e.unnodeTo_spec h v

/-- …and then the two labels agree. -/
theorem Iso.unnode_lab {l l' : Lab S} {s t : Shape S} (e : Iso (s.node l) (t.node l'))
    (h : e.to none = none) :
    l'.ctl = l.ctl ∧ ∀ (i : Fin (S.ar l.ctl)) (j : Fin (S.ar l'.ctl)), i.val = j.val →
      l'.chan j = l.chan i :=
  ⟨e.ctl_at none none h, fun i j hij =>
    Ref.ofChan_inj (E := t.E) ((e.port_at none none h i j hij).trans (Ref.ofChan_mapE e.eto _))⟩

/-! ## Juxtapositions -/

/-- A tree goes to the left if its root does. -/
theorem Iso.to_inl_of_root {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    {r : s.V} {r' : s'.V} (hr : ∀ v, s.up v = none → v = r) (he : e.to (.inl r) = .inl r') :
    ∀ v b, e.to (.inl v) ≠ .inr b := by
  have key : ∀ n, ∀ v : s.V, s.depth v < n → ∀ b, e.to (.inl v) ≠ .inr b := by
    intro n
    induction n with
    | zero => intro v hv; exact absurd hv (Nat.not_lt_zero _)
    | succ n ih =>
        intro v hv b hb
        cases hu : s.up v with
        | none =>
            rw [hr v hu, he] at hb
            cases hb
        | some u =>
            have hu' : s.depth u < n :=
              Nat.lt_of_lt_of_le (s.up_depth hu) (Nat.le_of_lt_succ hv)
            have hup := e.up_at (.inl v) (.inr b) hb
            change (t'.up b).map Sum.inr = ((s.up v).map Sum.inl).map e.to at hup
            rw [hu] at hup
            change (t'.up b).map Sum.inr = some (e.to (.inl u)) at hup
            cases hx : e.to (.inl u) with
            | inl u' =>
                rw [hx] at hup
                cases hb' : t'.up b with
                | none => rw [hb'] at hup; cases hup
                | some w => rw [hb'] at hup; cases hup
            | inr b' => exact ih u hu' b' hx
  exact fun v => key _ v (Nat.lt_succ_self _)

/-- An edge of the left side used by a port goes to the left, when the
    nodes on the left stay on the left. -/
theorem Iso.eto_inl {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    (hl : ∀ v b, e.to (.inl v) ≠ .inr b) (us : s.Used) : ∀ x b, e.eto (.inl x) ≠ .inr b := by
  intro x b hb
  obtain ⟨v, i, hvi⟩ := us x
  have hw : e.to (.inl v) = .inl (fromInl (e.to (.inl v)) (hl v)) :=
    (fromInl_spec (e.to (.inl v)) (hl v)).symm
  have hp := e.port_at (.inl v) _ hw i ⟨i.val, e.lt_ar_at hw i⟩ rfl
  have h2 : ((s.port v i).mapE Sum.inl).mapE e.eto = Ref.edge (.inr b) := by
    rw [hvi]
    exact congrArg Ref.edge hb
  exact Ref.mapE_inl_ne_edge_inr _ b (hp.trans h2)

/-- The node map of the left parts. -/
def Iso.splitLTo {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    (hl : ∀ v b, e.to (.inl v) ≠ .inr b) (v : s.V) : s'.V :=
  fromInl (e.to (.inl v)) (hl v)

theorem Iso.splitLTo_spec {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    (hl : ∀ v b, e.to (.inl v) ≠ .inr b) (v : s.V) :
    (Sum.inl (e.splitLTo hl v) : s'.V ⊕ t'.V) = e.to (.inl v) :=
  fromInl_spec _ _

/-- The edge map of the left parts. -/
def Iso.splitLE {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    (hl : ∀ v b, e.to (.inl v) ≠ .inr b) (us : s.Used) (x : s.E) : s'.E :=
  fromInl (e.eto (.inl x)) (e.eto_inl hl us x)

theorem Iso.splitLE_spec {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    (hl : ∀ v b, e.to (.inl v) ≠ .inr b) (us : s.Used) (x : s.E) :
    (Sum.inl (e.splitLE hl us x) : s'.E ⊕ t'.E) = e.eto (.inl x) :=
  fromInl_spec _ _

/-- The left parts, when the nodes on the left stay on the left. -/
def Iso.splitL {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    (hl : ∀ v b, e.to (.inl v) ≠ .inr b) (hl' : ∀ v b, e.fro (.inl v) ≠ .inr b)
    (us : s.Used) (us' : s'.Used) : Iso s s' where
  to := e.splitLTo hl
  fro := e.symm.splitLTo hl'
  left := fun v => Sum.inl.inj ((e.symm.splitLTo_spec hl' (e.splitLTo hl v)).trans
    ((congrArg e.fro (e.splitLTo_spec hl v)).trans (e.left (.inl v))))
  right := fun w => Sum.inl.inj ((e.splitLTo_spec hl (e.symm.splitLTo hl' w)).trans
    ((congrArg e.to (e.symm.splitLTo_spec hl' w)).trans (e.right (.inl w))))
  eto := e.splitLE hl us
  efro := e.symm.splitLE hl' us'
  eleft := fun x => Sum.inl.inj ((e.symm.splitLE_spec hl' us' (e.splitLE hl us x)).trans
    ((congrArg e.efro (e.splitLE_spec hl us x)).trans (e.eleft (.inl x))))
  eright := fun y => Sum.inl.inj ((e.splitLE_spec hl us (e.symm.splitLE hl' us' y)).trans
    ((congrArg e.eto (e.symm.splitLE_spec hl' us' y)).trans (e.eright (.inl y))))
  ctl_eq := fun v => e.ctl_at (.inl v) (.inl (e.splitLTo hl v)) (e.splitLTo_spec hl v).symm
  up_eq := fun v => omap_inl_inj (B := t'.V) (by
    refine (e.up_at (.inl v) (.inl (e.splitLTo hl v)) (e.splitLTo_spec hl v).symm).trans ?_
    show ((s.up v).map Sum.inl).map e.to = _
    cases s.up v with
    | none => rfl
    | some u => exact congrArg some (e.splitLTo_spec hl u).symm)
  port_eq := fun v i j hij => Ref.mapE_inl_inj (B := t'.E)
    ((e.port_at (.inl v) (.inl (e.splitLTo hl v)) (e.splitLTo_spec hl v).symm i j hij).trans
      ((Ref.mapE_mapE (Sum.inl (β := t.E)) e.eto (s.port v i)).trans
        ((Ref.mapE_congr (fun x => (e.splitLE_spec hl us x).symm) (s.port v i)).trans
          (Ref.mapE_mapE (e.splitLE hl us) (Sum.inl (β := t'.E)) (s.port v i)).symm)))

theorem Iso.splitL_to {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    (hl : ∀ v b, e.to (.inl v) ≠ .inr b) (hl' : ∀ v b, e.fro (.inl v) ≠ .inr b)
    (us : s.Used) (us' : s'.Used) (v : s.V) :
    (Sum.inl ((Iso.splitL e hl hl' us us').to v) : s'.V ⊕ t'.V) = e.to (.inl v) :=
  e.splitLTo_spec hl v

/-- The two sides exchanged on both ends. -/
def Iso.swapSides {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t')) : Iso (t.par s) (t'.par s') :=
  (Iso.parComm t s).trans (e.trans (Iso.parComm s' t'))

/-- …and the right parts. -/
def Iso.splitR {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    (hr : ∀ v b, e.to (.inr v) ≠ .inl b) (hr' : ∀ v b, e.fro (.inr v) ≠ .inl b)
    (ut : t.Used) (ut' : t'.Used) : Iso t t' :=
  Iso.splitL e.swapSides (fun v => swap_ne_inr (w := e.to (.inr v)) (hr v))
    (fun v => swap_ne_inr (w := e.fro (.inr v)) (hr' v)) ut ut'

theorem Iso.splitR_to {s t s' t' : Shape S} (e : Iso (s.par t) (s'.par t'))
    (hr : ∀ v b, e.to (.inr v) ≠ .inl b) (hr' : ∀ v b, e.fro (.inr v) ≠ .inl b)
    (ut : t.Used) (ut' : t'.Used) (v : t.V) :
    (Sum.inr ((Iso.splitR e hr hr' ut ut').to v) : s'.V ⊕ t'.V) = e.to (.inr v) := by
  have h1 := congrArg Sum.swap (e.swapSides.splitLTo_spec
    (fun v => swap_ne_inr (w := e.to (.inr v)) (hr v)) v)
  exact h1.trans (swap_swap (e.to (.inr v)))


/-! ## Equal agents -/

theorem Shape.prntR_of_none {n : Nat} (s : Shape S) (top : s.V → Fin n) {v : s.V}
    (h : s.up v = none) : s.prntR top (.inr v) = .inr (top v) := by
  show (match s.up v with | none => .inr (top v) | some u => .inl u) = (Sum.inr (top v) : Parent s.V n)
  rw [h]

theorem Shape.prntR_of_some {n : Nat} (s : Shape S) (top : s.V → Fin n) {v u : s.V}
    (h : s.up v = some u) : s.prntR top (.inr v) = .inl u := by
  show (match s.up v with | none => .inr (top v) | some u => .inl u) = (Sum.inl u : Parent s.V n)
  rw [h]

section Agents

variable [NoAtomic S]

/-- A used edge of a shape is used in its bigraph. -/
theorem Shape.edgeUsed_bg {X : NameSet Nat} {ρ : Nat → Nat} {s : Shape S} (hs : s.Names X ρ)
    (us : s.Used) (x : s.E) : (s.bg X ρ hs).EdgeUsed x := by
  obtain ⟨v, i, hvi⟩ := us x
  exact ⟨.inr ⟨v, i⟩, Ref.link_of_edge (hs v i) hvi⟩

theorem mapLink_val_mapLinkI {E F : Type} {P : E → Prop} {Q : F → Prop} {J J' : Iface Nat}
    (κ : IfaceIso J J') (g : {e // P e} → {f // Q f}) (g' : E → F) (hg : ∀ x, (g x).val = g' x.val) :
    ∀ l : {e // P e} ⊕ J.names.Elt,
      mapLink Subtype.val (mapLinkI κ g l) = mapLinkI κ g' (mapLink Subtype.val l)
  | .inl x => congrArg Sum.inl (hg x)
  | .inr _ => rfl

/-- **A port read back through a support equivalence of the leaned bigraphs.** -/
theorem port_of_lean {X : NameSet Nat} {ρ : Nat → Nat} {s t : Shape S}
    {hs : s.Names X ρ} {ht : t.Names X ρ} {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
    {κ : IfaceIso (⟨1, X⟩ : Iface Nat) ⟨1, X⟩} (hκ : ∀ a, (κ.nameTo a).val = a.val)
    (ds : s.NoDang) (dt : t.NoDang)
    (e : SupportEquivI ι κ (s.bg X ρ hs).lean (t.bg X ρ ht).lean) (f : s.E → t.E)
    (hf : ∀ x : (s.bg X ρ hs).Used, (e.edgeTo x).val = f x.val)
    (v : s.V) (i : Fin (S.ar (s.ctl v))) (j : Fin (S.ar (t.ctl (e.nodeTo v))))
    (hij : i.val = j.val) : t.port (e.nodeTo v) j = (s.port v i).mapE f := by
  have hl := e.link_eq (.inr ⟨v, i⟩) (.inr ⟨e.nodeTo v, j⟩)
    (SamePointI.port (G := (s.bg X ρ hs).lean) (H := (t.bg X ρ ht).lean) (ι := ι) (f := e.nodeTo)
      v (e.nodeTo v) rfl i j hij)
  have h3 : (t.bg X ρ ht).link (.inr ⟨e.nodeTo v, j⟩) =
      mapLinkI κ f ((s.bg X ρ hs).link (.inr ⟨v, i⟩)) :=
    (Bg.leanLink_val (t.bg X ρ ht) (.inr ⟨e.nodeTo v, j⟩)).symm.trans
      ((congrArg (mapLink Subtype.val) hl).trans
        ((mapLink_val_mapLinkI κ e.edgeTo f hf _).trans
          (congrArg (mapLinkI κ f) (Bg.leanLink_val (s.bg X ρ hs) (.inr ⟨v, i⟩)))))
  exact Ref.eq_of_link hκ f (s.port v i) (t.port (e.nodeTo v) j) (ds v i) (dt (e.nodeTo v) j)
    (hs v i) (ht (e.nodeTo v) j) h3

/-- **An isomorphism of shapes from a support equivalence of their leaned
    bigraphs**, when every edge is used and no index dangles. -/
def Iso.ofLean {X : NameSet Nat} {ρ : Nat → Nat} {s t : Shape S}
    {hs : s.Names X ρ} {ht : t.Names X ρ} (us : s.Used) (ut : t.Used)
    (ds : s.NoDang) (dt : t.NoDang) {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
    {κ : IfaceIso (⟨1, X⟩ : Iface Nat) ⟨1, X⟩} (hκ : ∀ a, (κ.nameTo a).val = a.val)
    (e : SupportEquivI ι κ (s.bg X ρ hs).lean (t.bg X ρ ht).lean) : Iso s t where
  to := e.nodeTo
  fro := e.nodeFrom
  left := e.node_left
  right := e.node_right
  eto := fun x => (e.edgeTo ⟨x, Shape.edgeUsed_bg hs us x⟩).val
  efro := fun y => (e.edgeFrom ⟨y, Shape.edgeUsed_bg ht ut y⟩).val
  eleft := fun x => congrArg Subtype.val (e.edge_left ⟨x, Shape.edgeUsed_bg hs us x⟩)
  eright := fun y => congrArg Subtype.val (e.edge_right ⟨y, Shape.edgeUsed_bg ht ut y⟩)
  ctl_eq := e.ctrl_eq
  up_eq := fun v => by
    have hp : t.prntR (fun _ => (0 : Fin 1)) (.inr (e.nodeTo v)) =
        mapParentI κ e.nodeTo (s.prntR (fun _ => (0 : Fin 1)) (.inr v)) := e.prnt_eq (.inr v)
    cases hsv : s.up v with
    | none =>
        rw [Shape.prntR_of_none s _ hsv] at hp
        cases htv : t.up (e.nodeTo v) with
        | none => rfl
        | some u' => rw [Shape.prntR_of_some t _ htv] at hp; cases hp
    | some u =>
        rw [Shape.prntR_of_some s _ hsv] at hp
        cases htv : t.up (e.nodeTo v) with
        | none => rw [Shape.prntR_of_none t _ htv] at hp; cases hp
        | some u' =>
            rw [Shape.prntR_of_some t _ htv] at hp
            cases hp
            rfl
  port_eq := fun v i j hij =>
    port_of_lean hκ ds dt e (fun x => (e.edgeTo ⟨x, Shape.edgeUsed_bg hs us x⟩).val)
      (fun _ => rfl) v i j hij

end Agents

/-- **One agent, and no idle edge or dangling index on either side, gives
    isomorphic shapes.** -/
theorem Iso.of_mk_eq [NoAtomic S] {X : NameSet Nat} {ρ : Nat → Nat} {s t : Shape S}
    (hs : s.Names X ρ) (ht : t.Names X ρ) (us : s.Used) (ut : t.Used)
    (ds : s.NoDang) (dt : t.NoDang)
    (h : Abstract.mk (s.bg X ρ hs) = Abstract.mk (t.bg X ρ ht)) : Nonempty (Iso s t) := by
  have h' : LeanSetEquiv ⟨_, _, s.bg X ρ hs⟩ ⟨_, _, t.bg X ρ ht⟩ := Quotient.exact h
  cases h' with
  | mk hI hJ e =>
      obtain ⟨e⟩ := e
      exact ⟨Iso.ofLean us ut ds dt (fun _ => rfl) e⟩


end Bigraph.Shapes

