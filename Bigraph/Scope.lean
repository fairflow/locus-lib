/-
  **Jensen's scope rule** ([Jen06, Defs 4.19 and 4.20]), for pure bigraphs
  whose names are all global.

  A binding signature says which ports of each control bind, and how: an
  INWARD-binding port's scope is the contents of its node, an
  OUTWARD-binding port's is the contents of its node's parent.  The scope
  rule ([Jen06, Def. 4.20]): when a binder `p` has scope `w` (a node or a
  root), each peer of `p` must lie at a place `u` (a site or a node) with
  `w >_A u`, where `w >_A u` is `w = prntᵏ(u)` for some `k > 0` (TR-580
  Def 7.1).  A peer is another point of the same link.  Here every name is
  global, so an inner name has no location and is never within a scope:
  the rule forbids a bound link to contain one, in line with Jensen's
  remark that global inner names are always free.  Local names, Jensen's
  other binders, do not arise.

  The rule is a property of abstract bigraphs: it is kept by support
  equivalence and by discarding idle edges (`ScopeRule.of_equiv`,
  `ScopeRule.lean_iff`), so `Abstract.ScopeRule` is well defined.

  `Bigraph/Binding.lean` checks less: that a parameter's edges are bound
  and lie in one region, the part of the rule that copying needs.  This
  file is the whole rule, so that an encoding can be checked against it.
-/
import Bigraph.Abstract

set_option autoImplicit false

namespace Bigraph.Bg

variable {Ctrl Name : Type} {S : Sig Ctrl}

/-- **A binding signature** (Jensen, Def 4.19) over the pure signature `S`:
    which ports of each control bind inward (scope: the contents of the
    node) and which bind outward (scope: the contents of the node's
    parent).  A port binds in at most one way.  Jensen numbers the inward
    ports first, then the outward, then the free; here the ports keep `S`'s
    numbering and the two maps say which is which. -/
structure BindSig (S : Sig Ctrl) where
  inward : (c : Ctrl) → Fin (S.ar c) → Bool
  outward : (c : Ctrl) → Fin (S.ar c) → Bool
  exclusive : ∀ c i, inward c i = true → outward c i = false

/-- Whether a port binds, either way. -/
def BindSig.binds (B : BindSig S) (c : Ctrl) (i : Fin (S.ar c)) : Bool :=
  B.inward c i || B.outward c i

/-- Whether a port binds depends on its control and its index only. -/
theorem BindSig.congr (B : BindSig S) {c c' : Ctrl} (h : c = c') (i : Fin (S.ar c))
    (j : Fin (S.ar c')) (hij : i.val = j.val) :
    B.inward c i = B.inward c' j ∧ B.outward c i = B.outward c' j := by
  subst h
  cases Fin.ext hij
  exact ⟨rfl, rfl⟩

variable {I J : Iface Name}

/-- **`w >_G u`** (TR-580 Def 7.1): the parent `w` is `prntᵏ(u)` for
    some `k > 0`. -/
inductive Below (G : Bg S I J) (w : Parent G.V J.width) : G.V → Prop
  | parent {u : G.V} : G.prnt (.inr u) = w → Below G w u
  | up {u u' : G.V} : G.prnt (.inr u) = .inl u' → Below G w u' → Below G w u

/-- **The scope of a binding port** at `v`: `v` itself if it binds inward,
    `v`'s parent if outward (Jensen, Def 4.20). -/
def scope (B : BindSig S) (G : Bg S I J) (v : G.V) (i : Fin (S.ar (G.ctrl v))) :
    Parent G.V J.width :=
  if B.inward (G.ctrl v) i = true then .inl v else G.prnt (.inr v)

/-- **The scope rule** (Jensen, Def 4.20), every name global: no inner name
    is a peer of a binder, and every port that is a peer of a binder lies
    strictly below the binder's scope. -/
def ScopeRule (B : BindSig S) (G : Bg S I J) : Prop :=
  ∀ (v : G.V) (i : Fin (S.ar (G.ctrl v))), B.binds (G.ctrl v) i = true →
    (∀ x, G.link (.inl x) ≠ G.link (.inr ⟨v, i⟩)) ∧
    ∀ (u : G.V) (j : Fin (S.ar (G.ctrl u))), G.link (.inr ⟨u, j⟩) = G.link (.inr ⟨v, i⟩) →
      (⟨u, j⟩ : Port S G.V G.ctrl) ≠ ⟨v, i⟩ → Below G (scope B G v i) u

/-! ## The rule is a property of abstract bigraphs -/

section Invariance

variable {I' J' : Iface Name} {ι : IfaceIso I I'} {κ : IfaceIso J J'}
  {G : Bg S I J} {H : Bg S I' J'}

theorem mapParentI_inj (κ : IfaceIso J J') {V W : Type} {f : V → W}
    (hf : ∀ a b, f a = f b → a = b) :
    ∀ {p q : Parent V J.width}, mapParentI κ f p = mapParentI κ f q → p = q
  | .inl a, .inl b, h => congrArg Sum.inl (hf a b (Sum.inl.inj h))
  | .inr r, .inr t, h => by
      have h' : κ.siteTo r = κ.siteTo t := Sum.inr.inj h
      exact congrArg Sum.inr ((κ.site_left r).symm.trans ((congrArg κ.siteFrom h').trans (κ.site_left t)))
  | .inl _, .inr _, h => by cases h
  | .inr _, .inl _, h => by cases h

theorem SupportEquivI.nodeTo_inj (e : SupportEquivI ι κ G H) (a b : G.V)
    (h : e.nodeTo a = e.nodeTo b) : a = b :=
  (e.node_left a).symm.trans ((congrArg e.nodeFrom h).trans (e.node_left b))

/-- `>` read back across a support equivalence. -/
theorem below_of_equiv (e : SupportEquivI ι κ G H) {P : Parent G.V J.width} :
    ∀ {x : H.V}, Below H (mapParentI κ e.nodeTo P) x → ∀ u, e.nodeTo u = x → Below G P u := by
  intro x hx
  induction hx with
  | parent hp =>
      intro u hu
      subst hu
      refine .parent (mapParentI_inj κ e.nodeTo_inj ?_)
      exact (e.prnt_eq (.inr u)).symm.trans hp
  | @up x x' hp _ ih =>
      intro u hu
      subst hu
      have h := (e.prnt_eq (.inr u)).symm.trans hp
      cases hg : G.prnt (.inr u) with
      | inl g =>
          rw [hg] at h
          exact .up hg (ih g (Sum.inl.inj h))
      | inr r =>
          rw [hg] at h
          cases h

/-- The scope of a binder, across a support equivalence. -/
theorem scope_equiv (e : SupportEquivI ι κ G H) (B : BindSig S) (v : G.V)
    (i : Fin (S.ar (G.ctrl v))) (j : Fin (S.ar (H.ctrl (e.nodeTo v)))) (hij : i.val = j.val) :
    scope B H (e.nodeTo v) j = mapParentI κ e.nodeTo (scope B G v i) := by
  have hc := (B.congr (e.ctrl_eq v).symm i j hij).1
  unfold scope
  rw [← hc]
  split
  · rfl
  · exact e.prnt_eq (.inr v)

/-- **Support equivalence keeps the scope rule.** -/
theorem ScopeRule.of_equiv (e : SupportEquivI ι κ G H) {B : BindSig S} (hH : ScopeRule B H) :
    ScopeRule B G := by
  intro v i hb
  let j : Fin (S.ar (H.ctrl (e.nodeTo v))) := Fin.cast (congrArg S.ar (e.ctrl_eq v)).symm i
  have hcj := B.congr (e.ctrl_eq v).symm i j rfl
  have hbH : B.binds (H.ctrl (e.nodeTo v)) j = true := by
    unfold BindSig.binds at hb ⊢
    rw [← hcj.1, ← hcj.2]
    exact hb
  obtain ⟨hx, hp⟩ := hH (e.nodeTo v) j hbH
  have lv := e.link_eq (.inr ⟨v, i⟩) (.inr ⟨e.nodeTo v, j⟩) (.port v _ rfl i j rfl)
  refine ⟨fun x hxv => hx (ι.nameTo x) ?_, fun u k huv hne => ?_⟩
  · rw [lv, e.link_eq (.inl x) (.inl (ι.nameTo x)) (.name x _ rfl), hxv]
  · let k' : Fin (S.ar (H.ctrl (e.nodeTo u))) := Fin.cast (congrArg S.ar (e.ctrl_eq u)).symm k
    have lu := e.link_eq (.inr ⟨u, k⟩) (.inr ⟨e.nodeTo u, k'⟩) (.port u _ rfl k k' rfl)
    have hne' : (⟨e.nodeTo u, k'⟩ : Port S H.V H.ctrl) ≠ ⟨e.nodeTo v, j⟩ := by
      intro heq
      obtain ⟨h1, h2⟩ := Sigma.mk.inj heq
      have huv' : u = v := e.nodeTo_inj u v h1
      subst huv'
      have hk : k' = j := eq_of_heq h2
      have hkv : k = i := by
        have hv := congrArg Fin.val hk
        exact Fin.ext hv
      exact hne (by rw [hkv])
    have hb' := hp (e.nodeTo u) k' (by rw [lu, lv, huv]) hne'
    rw [scope_equiv e B v i j rfl] at hb'
    exact below_of_equiv e hb' u rfl

theorem lean_link_eq_iff (G : Bg S I J) (p q : I.names.Elt ⊕ Port S G.V G.ctrl) :
    G.lean.link p = G.lean.link q ↔ G.link p = G.link q := by
  constructor
  · intro h
    rw [← G.lean_link_val p, ← G.lean_link_val q, h]
  · intro h
    exact mapLink_val_injective (by rw [G.lean_link_val p, G.lean_link_val q, h])

theorem below_lean_iff (G : Bg S I J) (w : Parent G.V J.width) (u : G.V) :
    Below G.lean w u ↔ Below G w u :=
  ⟨fun h => Below.rec (G := G.lean) (w := w) (motive := fun u _ => Below G w u)
      (fun hp => .parent hp) (fun hp _ ih => .up hp ih) h,
   fun h => Below.rec (G := G) (w := w) (motive := fun u _ => Below G.lean w u)
      (fun hp => .parent hp) (fun hp _ ih => .up hp ih) h⟩

/-- **Discarding idle edges keeps the scope rule**, both ways: an idle edge
    has no points, so no binder and no peer. -/
theorem ScopeRule.lean_iff (B : BindSig S) (G : Bg S I J) :
    ScopeRule B G.lean ↔ ScopeRule B G := by
  constructor
  · intro h v i hb
    obtain ⟨hx, hp⟩ := h v i hb
    exact ⟨fun x hxv => hx x ((lean_link_eq_iff G _ _).mpr hxv),
      fun u j huv hne => (below_lean_iff G _ u).mp (hp u j ((lean_link_eq_iff G _ _).mpr huv) hne)⟩
  · intro h v i hb
    obtain ⟨hx, hp⟩ := h v i hb
    exact ⟨fun x hxv => hx x ((lean_link_eq_iff G _ _).mp hxv),
      fun u j huv hne => (below_lean_iff G _ u).mpr (hp u j ((lean_link_eq_iff G _ _).mp huv) hne)⟩

end Invariance

/-- **The scope rule for abstract bigraphs**: it holds of a class when it
    holds of a representative, and then of every representative. -/
def Abstract.ScopeRule (B : BindSig S) : Abstract S Name → Prop :=
  Quotient.lift (fun P : Packed S Name => Bg.ScopeRule B P.bg) (by
    intro P Q h
    cases h with
    | mk hI hJ e =>
        obtain ⟨e⟩ := e
        exact propext ⟨fun hP => (ScopeRule.lean_iff B _).mp
            (ScopeRule.of_equiv e.symm ((ScopeRule.lean_iff B _).mpr hP)),
          fun hQ => (ScopeRule.lean_iff B _).mp
            (ScopeRule.of_equiv e ((ScopeRule.lean_iff B _).mpr hQ))⟩)

theorem Abstract.scopeRule_mk (B : BindSig S) (G : Bg S I J) :
    Abstract.ScopeRule B (Abstract.mk G) ↔ Bg.ScopeRule B G := Iff.rfl

end Bigraph.Bg
