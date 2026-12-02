/-
  **Agents of shapes**, generic in the signature: support equivalences that
  embed one agent in another (idle edges forgotten), the closure context,
  parameters as shapes with regions (`MShape`) and their instances, rule
  shapes with sites (`SShape`) and a parameter plugged into one, fresh
  names, the context `− | s`, and the agents of `s | t` and of `νs`.
  Written for the CCS encoding (`Bigraph/CCSFullSound.lean`) and made
  generic for the π-calculus (`Pi/`).
-/
import Bigraph.Shapes.Core

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

variable {C : Type} {S : Sig C} [NoAtomic S]

/-! ## Agents equal up to idle edges -/

section Embed

variable {Ctrl : Type} {S : Sig Ctrl}

/-- An element of a list with a given image. -/
def pickPre {A B : Type} [DecidableEq B] (f : A → B) (b : B) :
    (l : List A) → (∃ a ∈ l, f a = b) → A
  | [], h => False.elim (let ⟨_, ha, _⟩ := h; List.not_mem_nil ha)
  | a :: l, h =>
      if hb : f a = b then a
      else pickPre f b l (let ⟨a', ha', h'⟩ := h
        match List.mem_cons.mp ha' with
        | .inl he => absurd (he ▸ h') hb
        | .inr hl => ⟨a', hl, h'⟩)

theorem pickPre_spec {A B : Type} [DecidableEq B] (f : A → B) (b : B) :
    ∀ (l : List A) (h : ∃ a ∈ l, f a = b), f (pickPre f b l h) = b
  | [], h => False.elim (let ⟨_, ha, _⟩ := h; List.not_mem_nil ha)
  | a :: l, h => by
      unfold pickPre
      split
      · assumption
      · exact pickPre_spec f b l _

/-- **Agents equal up to idle edges**, as an equivalence of the leaned agents.  A bijection of nodes and an
    injection of edges, commuting with controls, parents and links, make
    two agents the same abstract bigraph: every used edge of the target is
    hit, and the rest are idle. -/
def embedEquiv {J J' : Iface Nat} {G : Bg S Iface.origin J} {H : Bg S Iface.origin J'}
    (hw : J.width = J'.width) (hn : ∀ a, a ∈ J.names.names ↔ a ∈ J'.names.names)
    (to : G.V → H.V) (fro : H.V → G.V) (left : ∀ v, fro (to v) = v)
    (right : ∀ v, to (fro v) = v)
    (eto : G.E → H.E) (einj : ∀ e e', eto e = eto e' → e = e')
    (ctrl : ∀ v, H.ctrl (to v) = G.ctrl v)
    (prnt : ∀ v, H.prnt (.inr (to v)) = mapParentI (IfaceIso.ofMem hw hn) to (G.prnt (.inr v)))
    (link : ∀ v (i : Fin (S.ar (G.ctrl v))) (j : Fin (S.ar (H.ctrl (to v)))), i.val = j.val →
      H.link (.inr ⟨to v, j⟩) = mapLinkI (IfaceIso.ofMem hw hn) eto (G.link (.inr ⟨v, i⟩))) :
    SupportEquivI (IfaceIso.ofMem (I := Iface.origin) (J := Iface.origin) rfl (fun _ => Iff.rfl))
      (IfaceIso.ofMem hw hn) G.lean H.lean := by
  letI := H.finE.decEq
  have used_to : ∀ e, G.EdgeUsed e → H.EdgeUsed (eto e) := by
    rintro e ⟨p, hp⟩
    rcases p with x | ⟨v, i⟩
    · exact absurd x.property List.not_mem_nil
    · refine ⟨.inr ⟨to v, Fin.cast (congrArg S.ar (ctrl v).symm) i⟩, ?_⟩
      rw [link v i _ rfl, hp]
      rfl
  have pre : ∀ e', H.EdgeUsed e' → ∃ e, G.EdgeUsed e ∧ eto e = e' := by
    rintro e' ⟨p, hp⟩
    rcases p with x | ⟨w, j⟩
    · exact absurd x.property List.not_mem_nil
    · obtain ⟨v, rfl⟩ : ∃ v, to v = w := ⟨fro w, right w⟩
      have hl := link v (Fin.cast (congrArg S.ar (ctrl v)) j) j rfl
      rw [hp] at hl
      cases hg : G.link (.inr ⟨v, Fin.cast (congrArg S.ar (ctrl v)) j⟩) with
      | inl e =>
          rw [hg] at hl
          exact ⟨e, ⟨_, hg⟩, (Sum.inl.inj hl).symm⟩
      | inr y => rw [hg] at hl; cases hl
  have pre' : ∀ e', H.EdgeUsed e' → ∃ e ∈ G.finE.elems, eto e = e' := fun e' h =>
    let ⟨e, _, he⟩ := pre e' h
    ⟨e, G.finE.complete e, he⟩
  have pick_used : ∀ e' (h : H.EdgeUsed e'), G.EdgeUsed (pickPre eto e' G.finE.elems (pre' e' h)) := by
    intro e' h
    obtain ⟨e, he, hee⟩ := pre e' h
    have : pickPre eto e' G.finE.elems (pre' e' h) = e :=
      einj _ _ ((pickPre_spec eto e' _ _).trans hee.symm)
    rw [this]; exact he
  let e : SupportEquivI (IfaceIso.ofMem (I := Iface.origin) (J := Iface.origin) rfl (fun _ => Iff.rfl))
      (IfaceIso.ofMem hw hn) G.lean H.lean :=
    { nodeTo := to
      nodeFrom := fro
      edgeTo := fun x => ⟨eto x.val, used_to x.val x.property⟩
      edgeFrom := fun x => ⟨pickPre eto x.val G.finE.elems (pre' x.val x.property),
        pick_used x.val x.property⟩
      node_left := left
      node_right := right
      edge_left := fun x => Subtype.ext (einj _ _ (pickPre_spec eto _ _ _))
      edge_right := fun x => Subtype.ext (pickPre_spec eto _ _ _)
      ctrl_eq := ctrl
      prnt_eq := by
        intro w
        cases w with
        | inl s => exact s.elim0
        | inr v => exact prnt v
      link_eq := by
        intro p q hpq
        cases hpq with
        | name x _ _ => exact absurd x.property List.not_mem_nil
        | port v w hvw i j hij =>
            subst hvw
            have hl := link v i j hij
            cases hg : G.link (.inr ⟨v, i⟩) with
            | inl a =>
                rw [hg] at hl
                exact (H.lean_link_of_inl (a := eto a) hl).trans
                  (congrArg (mapLinkI (IfaceIso.ofMem hw hn)
                    (fun x : G.Used => (⟨eto x.val, used_to x.val x.property⟩ : H.Used)))
                    (G.lean_link_of_inl hg)).symm
            | inr y =>
                rw [hg] at hl
                exact (H.lean_link_of_inr hl).trans
                  (congrArg (mapLinkI (IfaceIso.ofMem hw hn)
                    (fun x : G.Used => (⟨eto x.val, used_to x.val x.property⟩ : H.Used)))
                    (G.lean_link_of_inr hg)).symm }
  exact e

/-- **Agents equal up to idle edges.**  A bijection of nodes and an
    injection of edges, commuting with controls, parents and links, make
    two agents the same abstract bigraph: every used edge of the target is
    hit, and the rest are idle. -/
theorem mk_eq_of_embed {J J' : Iface Nat} {G : Bg S Iface.origin J} {H : Bg S Iface.origin J'}
    (hw : J.width = J'.width) (hn : ∀ a, a ∈ J.names.names ↔ a ∈ J'.names.names)
    (to : G.V → H.V) (fro : H.V → G.V) (left : ∀ v, fro (to v) = v)
    (right : ∀ v, to (fro v) = v)
    (eto : G.E → H.E) (einj : ∀ e e', eto e = eto e' → e = e')
    (ctrl : ∀ v, H.ctrl (to v) = G.ctrl v)
    (prnt : ∀ v, H.prnt (.inr (to v)) = mapParentI (IfaceIso.ofMem hw hn) to (G.prnt (.inr v)))
    (link : ∀ v (i : Fin (S.ar (G.ctrl v))) (j : Fin (S.ar (H.ctrl (to v)))), i.val = j.val →
      H.link (.inr ⟨to v, j⟩) = mapLinkI (IfaceIso.ofMem hw hn) eto (G.link (.inr ⟨v, i⟩))) :
    Abstract.mk G = Abstract.mk H :=
  Quotient.sound (SetEquiv.of_iso
    (embedEquiv hw hn to fro left right eto einj ctrl prnt link))

/-- **A support equivalence of agents**, from node and edge bijections,
    with the parent and link conditions in the form `embedEquiv` takes. -/
def agentEquiv {J : Iface Nat} {G H : Bg S Iface.origin J}
    (to : G.V → H.V) (fro : H.V → G.V) (left : ∀ v, fro (to v) = v)
    (right : ∀ v, to (fro v) = v)
    (eto : G.E → H.E) (efro : H.E → G.E) (eleft : ∀ e, efro (eto e) = e)
    (eright : ∀ e, eto (efro e) = e)
    (ctrl : ∀ v, H.ctrl (to v) = G.ctrl v)
    (prnt : ∀ v, H.prnt (.inr (to v)) =
      mapParentI (IfaceIso.ofMem (I := J) (J := J) rfl (fun _ => Iff.rfl)) to (G.prnt (.inr v)))
    (link : ∀ v (i : Fin (S.ar (G.ctrl v))) (j : Fin (S.ar (H.ctrl (to v)))), i.val = j.val →
      H.link (.inr ⟨to v, j⟩) =
        mapLinkI (IfaceIso.ofMem (I := J) (J := J) rfl (fun _ => Iff.rfl)) eto (G.link (.inr ⟨v, i⟩))) :
    G ≏ H where
  nodeTo := to
  nodeFrom := fro
  edgeTo := eto
  edgeFrom := efro
  node_left := left
  node_right := right
  edge_left := eleft
  edge_right := eright
  ctrl_eq := ctrl
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact s.elim0
    | inr v =>
        refine (prnt v).trans ?_
        cases G.prnt (.inr v) <;> rfl
  link_eq := by
    intro x y hxy
    cases hxy with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port v w hvw i j hij =>
        subst hvw
        refine (link v i j hij).trans ?_
        cases G.link (.inr ⟨v, i⟩) <;> rfl

end Embed

/-! ## Finite types we need -/

/-- The elements of a name set. -/
def finElt (X : NameSet Nat) : Finite X.Elt where
  elems := X.names.attach
  complete := fun x => List.mem_attach _ x
  nodup := List.Pairwise.of_map Subtype.val (fun _ _ h hab => h (congrArg Subtype.val hab))
    ((List.attach_map_subtype_val X.names).symm ▸ X.nodup)
  decEq := inferInstance

/-- A decidable part of a finite type. -/
def finSub {A : Type} (a : Finite A) (P : A → Prop) [DecidablePred P] : Finite {x // P x} where
  elems := a.elems.filterMap fun x => if h : P x then some ⟨x, h⟩ else none
  complete := by
    intro x
    refine List.mem_filterMap.mpr ⟨x.val, a.complete x.val, ?_⟩
    rw [dif_pos x.property]
  nodup := by
    have key : ∀ (x : A) (y : {x // P x}),
        (if h : P x then some ⟨x, h⟩ else none) = some y → y.val = x := by
      intro x y hx
      by_cases h : P x
      · rw [dif_pos h] at hx; cases hx; rfl
      · rw [dif_neg h] at hx; cases hx
    exact List.Pairwise.filterMap _
      (fun x x' hne y hy y' hy' heq => hne ((key x y hy).symm.trans
        ((congrArg Subtype.val heq).trans (key x' y' hy')))) a.nodup
  decEq := fun x y =>
    letI := a.decEq
    decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

/-- The copies of an instantiation: for each `j`, the elements over `ϱ j`. -/
def finSigma {A : Type} {m m' : Nat} (ϱ : Fin m' → Fin m) (a : Finite A) (f : A → Fin m) :
    Finite ((j : Fin m') × {x : A // f x = ϱ j}) :=
  letI := a.decEq
  { elems := (List.finRange m').flatMap fun j =>
      a.elems.filterMap fun x => if h : f x = ϱ j then some ⟨j, ⟨x, h⟩⟩ else none
    complete := by
      rintro ⟨j, ⟨x, h⟩⟩
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
      refine List.mem_filterMap.mpr ⟨x, a.complete x, ?_⟩
      rw [dif_pos h]
    nodup := by
      refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
      · intro j _
        refine List.Pairwise.filterMap _ ?_ a.nodup
        intro x x' hne b hb b' hb' heq
        by_cases hx : f x = ϱ j
        · by_cases hx' : f x' = ϱ j
          · rw [dif_pos hx] at hb; rw [dif_pos hx'] at hb'
            cases hb; cases hb'
            exact hne (congrArg (fun z : (j : Fin m') × {x : A // f x = ϱ j} => z.2.val) heq)
          · rw [dif_neg hx'] at hb'; cases hb'
        · rw [dif_neg hx] at hb; cases hb
      · refine (List.nodup_finRange m').imp ?_
        intro j j' hne y hy z hz heq
        subst heq
        obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp hy
        obtain ⟨x', _, hx'⟩ := List.mem_filterMap.mp hz
        by_cases h : f x = ϱ j
        · by_cases h' : f x' = ϱ j'
          · rw [dif_pos h] at hx; rw [dif_pos h'] at hx'
            exact hne ((congrArg Sigma.fst (Option.some.inj hx)).trans
              (congrArg Sigma.fst (Option.some.inj hx')).symm)
          · rw [dif_neg h'] at hx'; cases hx'
        · rw [dif_neg h] at hx; cases hx
    decEq := fun x y =>
      decidable_of_iff (x.1 = y.1 ∧ x.2.val = y.2.val) (by
        obtain ⟨j, x, hx⟩ := x
        obtain ⟨j', x', hx'⟩ := y
        constructor
        · rintro ⟨rfl, h⟩
          simp only at h
          subst h
          rfl
        · intro h
          cases h
          exact ⟨rfl, rfl⟩) }

/-! ## Opening edges into names -/

namespace Ref

variable {E F : Type}

/-- Every reference a name: an edge by `σ`, a dangling index by `ρ`. -/
def opn (σ : E → Nat) (ρ : Nat → Nat) : Ref E → Ref Empty
  | .edge e => .free (σ e)
  | .free n => .free n
  | .dang i => .free (ρ i)

theorem opn_mapE (f : E → F) (σ : F → Nat) (ρ : Nat → Nat) :
    ∀ r : Ref E, (r.mapE f).opn σ ρ = r.opn (fun e => σ (f e)) ρ
  | .edge _ => rfl
  | .free _ => rfl
  | .dang _ => rfl

/-- The name a channel denotes, under `ρ`. -/
theorem opn_ofChan (σ : E → Nat) (ρ : Nat → Nat) :
    ∀ c : Chan, (ofChan c : Ref E).opn σ ρ = .free (c.name ρ)
  | .free _ => rfl
  | .bound _ => rfl

theorem fv_opn (σ : E → Nat) (ρ ρ' : Nat → Nat) (k : Nat) (r : Ref E) :
    ∃ n, (r.opn σ ρ).fv ρ' k = [n] := by
  cases r <;> exact ⟨_, rfl⟩

end Ref

namespace Shape

/-- A shape with its edges opened into names. -/
def opn (s : Shape S) (σ : s.E → Nat) (ρ : Nat → Nat) : Shape S where
  V := s.V
  E := Empty
  finV := s.finV
  finE := PlaceGraph.emptyFin
  ctl := s.ctl
  up := s.up
  depth := s.depth
  up_depth := s.up_depth
  port := fun v i => (s.port v i).opn σ ρ

end Shape

namespace Iso

/-- Opening is invariant under isomorphism. -/
def opn {s t : Shape S} (e : Iso s t) (σ : t.E → Nat) (ρ : Nat → Nat) :
    Iso (s.opn (fun x => σ (e.eto x)) ρ) (t.opn σ ρ) where
  to := e.to
  fro := e.fro
  left := e.left
  right := e.right
  eto := id
  efro := id
  eleft := fun _ => rfl
  eright := fun _ => rfl
  ctl_eq := e.ctl_eq
  up_eq := e.up_eq
  port_eq := fun v i j hij => by
    show (t.port (e.to v) j).opn σ ρ = ((s.port v i).opn (fun x => σ (e.eto x)) ρ).mapE id
    rw [e.port_eq v i j hij, Ref.opn_mapE, Ref.mapE_id]

end Iso

/-! ## Closing names into edges -/

/-- **The closure context**: one region holding the one site; the names of
    `X` pass through and every other name of `J` is closed into an edge.
    No nodes, so it is active. -/
def closeCtx (J : Iface Nat) (X : NameSet Nat) : Bg S J ⟨1, X⟩ where
  V := Empty
  E := {x : J.names.Elt // x.val ∉ X.names}
  finV := PlaceGraph.emptyFin
  finE := finSub (finElt J.names) _
  ctrl := fun v => v.elim
  prnt := fun
    | .inl _ => .inr 0
    | .inr v => v.elim
  link := fun
    | .inl x => if h : x.val ∈ X.names then .inr ⟨x.val, h⟩ else .inl ⟨x, h⟩
    | .inr ⟨v, _⟩ => v.elim
  acyclic := fun v => v.elim
  atomic_childless := fun v => v.elim

omit [NoAtomic S] in
theorem closeCtx_active (J : Iface Nat) (X : NameSet Nat) : (closeCtx (S := S) J X).Active :=
  active_of_flat _ (fun _ => ⟨0, rfl⟩)

omit [NoAtomic S] in
theorem closeCtx_link_open (J : Iface Nat) (X : NameSet Nat) (x : J.names.Elt)
    (h : x.val ∈ X.names) : (closeCtx (S := S) J X).link (.inl x) = .inr ⟨x.val, h⟩ := dif_pos h

omit [NoAtomic S] in
theorem closeCtx_link_closed (J : Iface Nat) (X : NameSet Nat) (x : J.names.Elt)
    (h : x.val ∉ X.names) : (closeCtx (S := S) J X).link (.inl x) = .inl ⟨x, h⟩ := dif_neg h

omit [NoAtomic S] in
/-- What a reference of a shape becomes, opened and then closed. -/
theorem close_opn_link {E : Type} (J : Iface Nat) (X : NameSet Nat) (ρ : Nat → Nat)
    (σ : E → Nat) (hσJ : ∀ e, σ e ∈ J.names.names) (hσX : ∀ e, σ e ∉ X.names) :
    ∀ (r : Ref E) (h : ∀ n ∈ r.fv ρ 0, n ∈ X.names) (h' : ∀ n ∈ (r.opn σ ρ).fv ρ 0, n ∈ J.names.names),
      LinkGraph.liftE0 (E₀ := Empty) (closeCtx (S := S) J X).toLink ((r.opn σ ρ).link J.names ρ h')
        = mapLinkI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl))
            (fun e => Sum.inr ⟨⟨σ e, hσJ e⟩, hσX e⟩) (r.link X ρ h)
  | .edge e, _, _ => by
      show LinkGraph.liftE1 (closeCtx (S := S) J X).toLink ((closeCtx (S := S) J X).link (.inl ⟨σ e, _⟩)) = _
      rw [closeCtx_link_closed J X _ (hσX e)]
      rfl
  | .free n, h, _ => by
      show LinkGraph.liftE1 (closeCtx (S := S) J X).toLink ((closeCtx (S := S) J X).link (.inl ⟨n, _⟩)) = _
      rw [closeCtx_link_open J X _ (h n (List.mem_singleton_self n))]
      rfl
  | .dang i, h, _ => by
      show LinkGraph.liftE1 (closeCtx (S := S) J X).toLink ((closeCtx (S := S) J X).link (.inl ⟨ρ i, _⟩)) = _
      rw [closeCtx_link_open J X _ (h _ (Ref.mem_fv_dang ρ i))]
      rfl

/-- **Open, then close**, as an equivalence of the leaned agents: the node
    map puts each node in the closed composite as itself. -/
def closeOpnEquiv (s : Shape S) (X : NameSet Nat) (ρ : Nat → Nat) (h : s.Names X ρ)
    (J : Iface Nat) (r₀ : Fin J.width) (σ : s.E → Nat) (hinj : ∀ e e', σ e = σ e' → e = e')
    (hσJ : ∀ e, σ e ∈ J.names.names) (hσX : ∀ e, σ e ∉ X.names)
    (h' : (s.opn σ ρ).Names J.names ρ) :
    SupportEquivI (IfaceIso.ofMem (I := Iface.origin) (J := Iface.origin) rfl (fun _ => Iff.rfl))
      (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl)) (s.bg X ρ h).lean
      (comp (closeCtx (S := S) J X) ((s.opn σ ρ).bgR J ρ (fun _ => r₀) h')).lean :=
  embedEquiv (G := s.bg X ρ h)
    (H := comp (closeCtx (S := S) J X) ((s.opn σ ρ).bgR J ρ (fun _ => r₀) h')) rfl (fun _ => Iff.rfl)
    (fun v => .inl v)
    (fun
      | .inl v => v
      | .inr x => x.elim)
    (fun _ => rfl)
    (fun
      | .inl _ => rfl
      | .inr x => x.elim)
    (fun e => .inr ⟨⟨σ e, hσJ e⟩, hσX e⟩)
    (fun e e' he => hinj e e' (congrArg (fun x : Empty ⊕ (closeCtx (S := S) J X).E => match x with
      | .inl z => z.elim
      | .inr z => z.val.val) he))
    (fun _ => rfl)
    (by
      intro v
      show PlaceGraph.liftL (closeCtx (S := S) J X).toPlace ((s.opn σ ρ).prntR (fun _ => r₀) (.inr v)) =
        mapParentI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl))
          (fun v => Sum.inl v) (s.prntR (fun _ => (0 : Fin 1)) (.inr v))
      simp only [Shape.prntR, Shape.opn]
      cases s.up v <;> rfl)
    (by
      intro v i j hij
      have : i = j := Fin.ext hij
      subst this
      exact close_opn_link J X ρ σ hσJ hσX (s.port v i) (h v i) (h' v i))

/-- **Open, then close: the same agent.**  The edges of `s` are opened by an
    injective `σ` into names of `J` outside `X`, and the closure context
    closes them again; names of `J` that `σ` misses become idle edges. -/
theorem close_opn (s : Shape S) (X : NameSet Nat) (ρ : Nat → Nat) (h : s.Names X ρ)
    (J : Iface Nat) (r₀ : Fin J.width) (σ : s.E → Nat) (hinj : ∀ e e', σ e = σ e' → e = e')
    (hσJ : ∀ e, σ e ∈ J.names.names) (hσX : ∀ e, σ e ∉ X.names)
    (h' : (s.opn σ ρ).Names J.names ρ) :
    Abstract.mk (s.bg X ρ h) =
      Abstract.mk (comp (closeCtx (S := S) J X) ((s.opn σ ρ).bgR J ρ (fun _ => r₀) h')) :=
  Quotient.sound (SetEquiv.of_iso (closeOpnEquiv s X ρ h J r₀ σ hinj hσJ hσX h'))

theorem Shape.bgR_prnt_top (J : Iface Nat) (ρ : Nat → Nat) (s : Shape S) (top : s.V → Fin J.width)
    (h : s.Names J.names ρ) {v : s.V} (hu : s.up v = none) :
    (s.bgR J ρ top h).prnt (.inr v) = .inr (top v) := by
  show s.prntR top (.inr v) = _
  simp only [Shape.prntR, hu]
  rfl

theorem Shape.bgR_prnt_node (J : Iface Nat) (ρ : Nat → Nat) (s : Shape S) (top : s.V → Fin J.width)
    (h : s.Names J.names ρ) {v u : s.V} (hu : s.up v = some u) :
    (s.bgR J ρ top h).prnt (.inr v) = .inl u := by
  show s.prntR top (.inr v) = _
  simp only [Shape.prntR, hu]
  rfl

/-! ## Parameters: shapes over several regions -/

/-- A shape whose nodes lie in `m` regions, a node in its parent's. -/
structure MShape (S : Sig C) (m : Nat) where
  s : Shape S
  reg : s.V → Fin m
  reg_up : ∀ {v u}, s.up v = some u → reg u = reg v

namespace MShape

variable {m m' : Nat}

/-- The parameter bigraph of `M`, over the names `X`. -/
abbrev bg (X : NameSet Nat) (ρ : Nat → Nat) (M : MShape S m) (h : M.s.Names X ρ) :
    Bg S Iface.origin ⟨m, X⟩ :=
  M.s.bgR ⟨m, X⟩ ρ M.reg h

theorem bg_prnt_top (X : NameSet Nat) (ρ : Nat → Nat) (M : MShape S m) (h : M.s.Names X ρ)
    {v : M.s.V} (hu : M.s.up v = none) : (M.bg X ρ h).prnt (.inr v) = .inr (M.reg v) :=
  Shape.bgR_prnt_top _ _ _ _ _ hu

theorem bg_prnt_node (X : NameSet Nat) (ρ : Nat → Nat) (M : MShape S m) (h : M.s.Names X ρ)
    {v u : M.s.V} (hu : M.s.up v = some u) : (M.bg X ρ h).prnt (.inr v) = .inl u :=
  Shape.bgR_prnt_node _ _ _ _ _ hu

/-- **A node lies in its region.** -/
theorem root_bg (X : NameSet Nat) (ρ : Nat → Nat) (M : MShape S m) (h : M.s.Names X ρ)
    (v : M.s.V) : (M.bg X ρ h).root v = M.reg v := by
  induction (M.bg X ρ h).acyclic v with
  | intro v _ ih =>
      cases hu : M.s.up v with
      | none => exact root_top _ (bg_prnt_top X ρ M h hu)
      | some u =>
          have hp := bg_prnt_node X ρ M h hu
          rw [← root_parent _ hp, ih u hp]
          exact M.reg_up hu

/-- The parent of a copy: the copy of the parent. -/
def liftUp (M : MShape S m) (ϱ : Fin m' → Fin m) (j : Fin m') (v : M.s.V) (h : M.reg v = ϱ j) :
    Option ((j : Fin m') × {v : M.s.V // M.reg v = ϱ j}) :=
  match hu : M.s.up v with
  | none => none
  | some u => some ⟨j, u, (M.reg_up hu).trans h⟩

omit [NoAtomic S] in
theorem liftUp_none (M : MShape S m) (ϱ : Fin m' → Fin m) (j : Fin m') {v : M.s.V}
    (h : M.reg v = ϱ j) (hu : M.s.up v = none) : M.liftUp ϱ j v h = none := by
  unfold liftUp
  split
  · rfl
  · next u' h' => rw [hu] at h'; cases h'

omit [NoAtomic S] in
theorem liftUp_some (M : MShape S m) (ϱ : Fin m' → Fin m) (j : Fin m') {v u : M.s.V}
    (h : M.reg v = ϱ j) (hu : M.s.up v = some u) :
    M.liftUp ϱ j v h = some ⟨j, u, (M.reg_up hu).trans h⟩ := by
  unfold liftUp
  split
  · next h' => rw [hu] at h'; cases h'
  · next u' h' => rw [hu] at h'; cases h'; rfl

/-- **Copying a parameter**: region `j` holds a copy of region `ϱ j`. -/
def copy (ϱ : Fin m' → Fin m) (M : MShape S m) : MShape S m' where
  s :=
    { V := (j : Fin m') × {v : M.s.V // M.reg v = ϱ j}
      E := M.s.E
      finV := finSigma ϱ M.s.finV M.reg
      finE := M.s.finE
      ctl := fun x => M.s.ctl x.2.val
      up := fun x => M.liftUp ϱ x.1 x.2.val x.2.property
      depth := fun x => M.s.depth x.2.val
      up_depth := by
        rintro ⟨j, v, hv⟩ ⟨j', u, hu'⟩ h
        cases hu : M.s.up v with
        | none =>
            have := M.liftUp_none ϱ j hv hu
            simp only at h
            rw [this] at h; cases h
        | some u'' =>
            have := M.liftUp_some ϱ j hv hu
            simp only at h
            rw [this] at h; cases h
            exact M.s.up_depth hu
      port := fun x i => M.s.port x.2.val i }
  reg := fun x => x.1
  reg_up := by
    rintro ⟨j, v, hv⟩ ⟨j', u, hu'⟩ h
    cases hu : M.s.up v with
    | none =>
        have := M.liftUp_none ϱ j hv hu
        simp only at h
        rw [this] at h; cases h
    | some u'' =>
        have := M.liftUp_some ϱ j hv hu
        simp only at h
        rw [this] at h; cases h
        rfl

/-- **Instantiation is copying**: `ϱ(d)` of the parameter of `M` is the
    parameter of `M` copied by `ϱ`. -/
theorem inst_mk (ϱ : Fin m' → Fin m) (M : MShape S m) (X : NameSet Nat) (ρ : Nat → Nat)
    (h : M.s.Names X ρ) (hE : M.s.E → False) :
    Abstract.mk (inst ϱ (M.bg X ρ h) (fun e _ => hE e)) =
      Abstract.mk ((M.copy ϱ).bg X ρ (fun x i => h x.2.val i)) := by
  refine mk_eq_of_embed (G := inst ϱ (M.bg X ρ h) (fun e _ => hE e))
    (H := (M.copy ϱ).bg X ρ (fun x i => h x.2.val i)) rfl (fun _ => Iff.rfl)
    (fun x => ⟨x.1, x.2.val, (root_bg X ρ M h x.2.val).symm.trans x.2.property⟩)
    (fun x => ⟨x.1, x.2.val, (root_bg X ρ M h x.2.val).trans x.2.property⟩)
    (fun _ => rfl) (fun _ => rfl) (fun e => e.elim) (fun e => e.elim) (fun _ => rfl) ?_ ?_
  · rintro ⟨j, v, hv⟩
    have hv' : M.reg v = ϱ j := (root_bg X ρ M h v).symm.trans hv
    cases hu : M.s.up v with
    | none =>
        have h1 := inst_prnt_top ϱ (M.bg X ρ h) (fun e _ => hE e) hv (bg_prnt_top X ρ M h hu)
        have h2 := Shape.bgR_prnt_top ⟨m', X⟩ ρ (M.copy ϱ).s (M.copy ϱ).reg (fun x i => h x.2.val i)
          (v := ⟨j, v, hv'⟩) (M.liftUp_none ϱ j hv' hu)
        exact h2.trans (congrArg (mapParentI (IfaceIso.ofMem (I := ⟨m', X⟩) (J := ⟨m', X⟩) rfl
          (fun _ => Iff.rfl)) (fun x : InstV ϱ (M.bg X ρ h) =>
            (⟨x.1, x.2.val, (root_bg X ρ M h x.2.val).symm.trans x.2.property⟩ :
              (M.copy ϱ).s.V))) h1).symm
    | some u =>
        have h1 := inst_prnt_node ϱ (M.bg X ρ h) (fun e _ => hE e) hv (bg_prnt_node X ρ M h hu)
        have h2 := Shape.bgR_prnt_node ⟨m', X⟩ ρ (M.copy ϱ).s (M.copy ϱ).reg (fun x i => h x.2.val i)
          (v := ⟨j, v, hv'⟩) (M.liftUp_some ϱ j hv' hu)
        exact h2.trans (congrArg (mapParentI (IfaceIso.ofMem (I := ⟨m', X⟩) (J := ⟨m', X⟩) rfl
          (fun _ => Iff.rfl)) (fun x : InstV ϱ (M.bg X ρ h) =>
            (⟨x.1, x.2.val, (root_bg X ρ M h x.2.val).symm.trans x.2.property⟩ :
              (M.copy ϱ).s.V))) h1).symm
  · rintro ⟨j, v, hv⟩ i i' hii
    have : i = i' := Fin.ext hii
    subst this
    cases hl : (M.bg X ρ h).link (.inr ⟨v, i⟩) with
    | inl e => exact (hE e).elim
    | inr y =>
        have h1 := inst_link ϱ (M.bg X ρ h) (fun e _ => hE e) hv i hl
        exact hl.trans (congrArg (mapLinkI (IfaceIso.ofMem (I := ⟨m', X⟩) (J := ⟨m', X⟩) rfl
          (fun _ => Iff.rfl)) (fun e : Empty => e.elim)) h1).symm

end MShape

/-! ## Rules: shapes with sites -/

/-- A rule's redex or reactum: nodes in one region, `m` sites among them,
    every port on the one channel. -/
structure SShape (S : Sig C) (m : Nat) where
  V : Type
  finV : Finite V
  ctl : V → C
  up : V → Option V
  depth : V → Nat
  up_depth : ∀ {v u}, up v = some u → depth u < depth v
  bound : Nat
  depth_lt : ∀ v, depth v < bound
  site : Fin m → Option V

namespace SShape

variable {m : Nat}

def prnt (R : SShape S m) : Place m R.V → Parent R.V 1
  | .inl s => match R.site s with
    | none => .inr 0
    | some r => .inl r
  | .inr v => match R.up v with
    | none => .inr 0
    | some u => .inl u

omit [NoAtomic S] in
theorem acyclic (R : SShape S m) : ∀ v, Acc (Above R.prnt) v := by
  have step : ∀ v u, Above R.prnt u v → R.depth u < R.depth v := by
    intro v u h
    unfold Above at h
    change (match R.up v with | none => .inr 0 | some u => .inl u) = (Sum.inl u : Parent R.V 1) at h
    cases hv : R.up v with
    | none => rw [hv] at h; cases h
    | some u' => rw [hv] at h; cases h; exact R.up_depth hv
  have key : ∀ n, ∀ v : R.V, R.depth v < n → Acc (Above R.prnt) v := by
    intro n
    induction n with
    | zero => intro v hv; exact absurd hv (Nat.not_lt_zero _)
    | succ n ih =>
        intro v hv
        constructor
        intro u hu
        exact ih u (Nat.lt_of_lt_of_le (step v u hu) (Nat.le_of_lt_succ hv))
  exact fun v => key _ v (Nat.lt_succ_self _)

/-- The bigraph of a rule on channel `a`. -/
def bg (a : Nat) (R : SShape S m) : Bg S (Iface.ofWidth m) ⟨1, NameSet.singleton a⟩ where
  V := R.V
  E := Empty
  finV := R.finV
  finE := PlaceGraph.emptyFin
  ctrl := R.ctl
  prnt := R.prnt
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr _ => .inr ⟨a, List.mem_singleton_self a⟩
  acyclic := R.acyclic
  atomic_childless := fun _ _ _ => NoAtomic.noAtomic _

end SShape

/-- **A rule with its sites filled by a parameter**, as a shape. -/
def plug {m : Nat} (a : Nat) (R : SShape S m) (M : MShape S m) : Shape S where
  V := M.s.V ⊕ R.V
  E := M.s.E
  finV := M.s.finV.sum R.finV
  finE := M.s.finE
  ctl := fun
    | .inl v => M.s.ctl v
    | .inr r => R.ctl r
  up := fun
    | .inl v => match M.s.up v with
      | none => (R.site (M.reg v)).map .inr
      | some u => some (.inl u)
    | .inr r => (R.up r).map .inr
  depth := fun
    | .inl v => M.s.depth v + R.bound
    | .inr r => R.depth r
  up_depth := by
    intro v u h
    cases v with
    | inl v =>
        change (match M.s.up v with
          | none => (R.site (M.reg v)).map Sum.inr
          | some u => some (Sum.inl u)) = some u at h
        cases hu : M.s.up v with
        | none =>
            rw [hu] at h
            cases hs : R.site (M.reg v) with
            | none => rw [hs] at h; cases h
            | some r =>
                rw [hs] at h; cases h
                exact Nat.lt_of_lt_of_le (R.depth_lt r) (Nat.le_add_left _ _)
        | some u' =>
            rw [hu] at h; cases h
            exact Nat.add_lt_add_right (M.s.up_depth hu) _
    | inr r =>
        change (R.up r).map Sum.inr = some u at h
        cases hr : R.up r with
        | none => rw [hr] at h; cases h
        | some u' => rw [hr] at h; cases h; exact R.up_depth hr
  port := fun
    | .inl v => M.s.port v
    | .inr _ => fun _ => .free a

/-- The interface of a ground rule over the parameter names `X`. -/
abbrev ruleFace (a : Nat) (X : NameSet Nat) : Iface Nat :=
  Iface.par ⟨1, NameSet.singleton a⟩ (Iface.ofNames X)

omit [NoAtomic S] in
/-- The disjointness every ground rule carries. -/
theorem ruleITO {m : Nat} (a : Nat) (X : NameSet Nat) (R : Bg S (Iface.ofWidth m) ⟨1, NameSet.singleton a⟩) :
    ITO R (id' S (Iface.ofNames X)) :=
  ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil)

theorem SShape.bg_site_none {m : Nat} (a : Nat) (R : SShape S m) {s : Fin m} (hs : R.site s = none) :
    (R.bg a).prnt (.inl s) = .inr 0 := by
  show R.prnt (.inl s) = _
  simp only [SShape.prnt, hs]
  rfl

theorem SShape.bg_site_some {m : Nat} (a : Nat) (R : SShape S m) {s : Fin m} {r : R.V}
    (hs : R.site s = some r) : (R.bg a).prnt (.inl s) = .inl r := by
  show R.prnt (.inl s) = _
  simp only [SShape.prnt, hs]
  rfl

theorem SShape.bg_up_none {m : Nat} (a : Nat) (R : SShape S m) {r : R.V} (hr : R.up r = none) :
    (R.bg a).prnt (.inr r) = .inr 0 := by
  show R.prnt (.inr r) = _
  simp only [SShape.prnt, hr]
  rfl

theorem SShape.bg_up_some {m : Nat} (a : Nat) (R : SShape S m) {r u : R.V} (hr : R.up r = some u) :
    (R.bg a).prnt (.inr r) = .inl u := by
  show R.prnt (.inr r) = _
  simp only [SShape.prnt, hr]
  rfl

/-- The edges of a rule instance: the parameter's; the rule and the
    identity have none. -/
def ruleEdge {E : Type} : E ⊕ (Empty ⊕ Empty) → E
  | .inl e => e
  | .inr (.inl z) => z.elim
  | .inr (.inr z) => z.elim

theorem plug_link_param {m : Nat} (a : Nat) (R : SShape S m) (X : NameSet Nat) (ρ : Nat → Nat)
    {E : Type} :
    ∀ (r : Ref E) (h : ∀ n ∈ r.fv ρ 0, n ∈ X.names) (h' : ∀ n ∈ r.fv ρ 0, n ∈ (ruleFace a X).names.names),
      r.link (ruleFace a X).names ρ h' =
        mapLinkI (IfaceIso.ofMem (I := ruleFace a X) (J := ruleFace a X) rfl (fun _ => Iff.rfl))
          ruleEdge
          (LinkGraph.liftE0 (par (R.bg a) (id' S (Iface.ofNames X)) (ruleITO a X _)).toLink
            (r.link X ρ h))
  | .edge _, _, _ => rfl
  | .free n, h, _ => by
      have e := par_link_inl_neg (R.bg a) (id' S (Iface.ofNames X)) (ruleITO a X _)
        ⟨n, NameSet.mem_union_right (h n (List.mem_singleton_self n))⟩ List.not_mem_nil
      refine Eq.trans ?_ (congrArg (fun z => mapLinkI
        (IfaceIso.ofMem (I := ruleFace a X) (J := ruleFace a X) rfl (fun _ => Iff.rfl))
        ruleEdge
        (LinkGraph.liftE1 (E₀ := E) (par (R.bg a) (id' S (Iface.ofNames X)) (ruleITO a X _)).toLink z))
        e).symm
      rfl
  | .dang i, h, _ => by
      have e := par_link_inl_neg (R.bg a) (id' S (Iface.ofNames X)) (ruleITO a X _)
        ⟨ρ i, NameSet.mem_union_right (h _ (Ref.mem_fv_dang ρ i))⟩ List.not_mem_nil
      refine Eq.trans ?_ (congrArg (fun z => mapLinkI
        (IfaceIso.ofMem (I := ruleFace a X) (J := ruleFace a X) rfl (fun _ => Iff.rfl))
        ruleEdge
        (LinkGraph.liftE1 (E₀ := E) (par (R.bg a) (id' S (Iface.ofNames X)) (ruleITO a X _)).toLink z))
        e).symm
      rfl

section Plug

variable {m : Nat} (a : Nat) (R : SShape S m) (M : MShape S m) (X : NameSet Nat) (ρ : Nat → Nat)
  (hM : M.s.Names X ρ)

/-- The rule beside the identity on the parameter's names. -/
abbrev ruleCtx : Bg S (Iface.ofWidth m |>.par (Iface.ofNames X)) (ruleFace a X) :=
  par (R.bg a) (id' S (Iface.ofNames X)) (ruleITO a X _)

theorem ruleCtx_site (s : Fin m) :
    (ruleCtx a R X).prnt (.inl s) = PlaceGraph.liftT0 0 ((R.bg a).prnt (.inl s)) :=
  par_prnt_site_left (R.bg a) (id' S (Iface.ofNames X)) (ruleITO a X _) s

/-- Where a parameter node's parent lands in the composite. -/
theorem comp_prnt_param (v : M.s.V) :
    (comp (ruleCtx a R X) (M.bg X ρ hM)).prnt (.inr (.inl v)) =
      match M.s.up v with
      | some u => .inl (.inl u)
      | none => PlaceGraph.liftR M.s.V (PlaceGraph.liftT0 0 ((R.bg a).prnt (.inl (M.reg v)))) := by
  cases hu : M.s.up v with
  | none =>
      exact (congrArg (PlaceGraph.liftL (ruleCtx a R X).toPlace) (MShape.bg_prnt_top X ρ M hM hu)).trans
        (congrArg (PlaceGraph.liftR M.s.V) (ruleCtx_site a R X (M.reg v)))
  | some u =>
      exact congrArg (PlaceGraph.liftL (ruleCtx a R X).toPlace) (MShape.bg_prnt_node X ρ M hM hu)

/-- …and a rule node's. -/
theorem comp_prnt_rule (r : R.V) :
    (comp (ruleCtx a R X) (M.bg X ρ hM)).prnt (.inr (.inr (.inl r))) =
      PlaceGraph.liftR M.s.V (PlaceGraph.liftT0 0 ((R.bg a).prnt (.inr r))) := rfl

end Plug

/-- **A rule instance is the plugged shape**, as a support equivalence: `(R ∥ id_X) ◦ d`, for the
    parameter `d` of `M`, is the bigraph of `plug a R M`. -/
def plugEquiv {m : Nat} (a : Nat) (R : SShape S m) (M : MShape S m) (X : NameSet Nat)
    (ρ : Nat → Nat) (hM : M.s.Names X ρ) (hP : (plug a R M).Names (ruleFace a X).names ρ) :
    comp (par (R.bg a) (id' S (Iface.ofNames X)) (ruleITO a X _)) (M.bg X ρ hM) ≏
      (plug a R M).bgR (ruleFace a X) ρ (fun _ => ⟨0, Nat.one_pos⟩) hP := by
  let κ := IfaceIso.ofMem (I := ruleFace a X) (J := ruleFace a X) rfl (fun _ => Iff.rfl)
  let to : (comp (ruleCtx a R X) (M.bg X ρ hM)).V → (plug a R M).V := fun
    | .inl v => .inl v
    | .inr (.inl r) => .inr r
    | .inr (.inr x) => x.elim
  refine agentEquiv (H := (plug a R M).bgR (ruleFace a X) ρ (fun _ => ⟨0, Nat.one_pos⟩) hP)
    to
    (fun
      | .inl v => .inl v
      | .inr r => .inr (.inl r))
    (fun
      | .inl _ => rfl
      | .inr (.inl _) => rfl
      | .inr (.inr x) => x.elim)
    (fun
      | .inl _ => rfl
      | .inr _ => rfl)
    ruleEdge Sum.inl
    (fun
      | .inl _ => rfl
      | .inr (.inl z) => z.elim
      | .inr (.inr z) => z.elim)
    (fun _ => rfl)
    (fun
      | .inl _ => rfl
      | .inr (.inl _) => rfl
      | .inr (.inr x) => x.elim) ?_ ?_
  · rintro (v | r | x)
    · have hc := comp_prnt_param a R M X ρ hM v
      cases hu : M.s.up v with
      | none =>
          rw [hu] at hc
          cases hs : R.site (M.reg v) with
          | none =>
              rw [SShape.bg_site_none a R hs] at hc
              have hH := Shape.bgR_prnt_top (ruleFace a X) ρ (plug a R M) (fun _ => ⟨0, Nat.one_pos⟩) hP
                (v := .inl v) (show (match M.s.up v with
                  | none => (R.site (M.reg v)).map Sum.inr
                  | some u => some (Sum.inl u)) = none by rw [hu, hs]; rfl)
              exact hH.trans (congrArg (mapParentI κ to) hc).symm
          | some r =>
              rw [SShape.bg_site_some a R hs] at hc
              have hH := Shape.bgR_prnt_node (ruleFace a X) ρ (plug a R M) (fun _ => ⟨0, Nat.one_pos⟩) hP
                (v := .inl v) (u := .inr r) (show (match M.s.up v with
                  | none => (R.site (M.reg v)).map Sum.inr
                  | some u => some (Sum.inl u)) = some (.inr r) by rw [hu, hs]; rfl)
              exact hH.trans (congrArg (mapParentI κ to) hc).symm
      | some u =>
          rw [hu] at hc
          have hH := Shape.bgR_prnt_node (ruleFace a X) ρ (plug a R M) (fun _ => ⟨0, Nat.one_pos⟩) hP
            (v := .inl v) (u := .inl u) (show (match M.s.up v with
              | none => (R.site (M.reg v)).map Sum.inr
              | some u => some (Sum.inl u)) = some (.inl u) by rw [hu])
          exact hH.trans (congrArg (mapParentI κ to) hc).symm
    · have hc := comp_prnt_rule a R M X ρ hM r
      cases hr : R.up r with
      | none =>
          rw [SShape.bg_up_none a R hr] at hc
          have hH := Shape.bgR_prnt_top (ruleFace a X) ρ (plug a R M) (fun _ => ⟨0, Nat.one_pos⟩) hP
            (v := .inr r) (show (R.up r).map Sum.inr = none by rw [hr]; rfl)
          exact hH.trans (congrArg (mapParentI κ to) hc).symm
      | some u =>
          rw [SShape.bg_up_some a R hr] at hc
          have hH := Shape.bgR_prnt_node (ruleFace a X) ρ (plug a R M) (fun _ => ⟨0, Nat.one_pos⟩) hP
            (v := .inr r) (u := .inr u) (show (R.up r).map Sum.inr = some (.inr u) by rw [hr]; rfl)
          exact hH.trans (congrArg (mapParentI κ to) hc).symm
    · exact x.elim
  · rintro (v | r | x) i j hij
    · have : i = j := Fin.ext hij
      subst this
      exact plug_link_param a R X ρ (M.s.port v i) (hM v i) (hP (.inl v) i)
    · rfl
    · exact x.elim


/-- **A rule instance is the plugged shape**: `(R ∥ id_X) ◦ d`, for the
    parameter `d` of `M`, is the bigraph of `plug a R M`. -/
theorem plug_mk {m : Nat} (a : Nat) (R : SShape S m) (M : MShape S m) (X : NameSet Nat)
    (ρ : Nat → Nat) (hM : M.s.Names X ρ) (hP : (plug a R M).Names (ruleFace a X).names ρ) :
    Abstract.mk (comp (par (R.bg a) (id' S (Iface.ofNames X)) (ruleITO a X _)) (M.bg X ρ hM)) =
      Abstract.mk ((plug a R M).bgR (ruleFace a X) ρ (fun _ => ⟨0, Nat.one_pos⟩) hP) :=
  Abstract.sound (plugEquiv a R M X ρ hM hP)

/-! ## Names -/

namespace Shape

omit [NoAtomic S] in
theorem opn_names {s : Shape S} {X Y : NameSet Nat} {ρ : Nat → Nat} (h : s.Names X ρ)
    (hXY : ∀ x ∈ X.names, x ∈ Y.names) (σ : s.E → Nat) (hσ : ∀ e, σ e ∈ Y.names)
    (ρ' : Nat → Nat) : (s.opn σ ρ).Names Y ρ' := by
  intro v i n hn
  have key : ∀ (r : Ref s.E), (∀ n ∈ r.fv ρ 0, n ∈ X.names) → ∀ n ∈ (r.opn σ ρ).fv ρ' 0, n ∈ Y.names
    | .edge e, _, n, hn => by
        rw [List.mem_singleton.mp hn]; exact hσ e
    | .free m, h, n, hn => by
        rw [List.mem_singleton.mp hn]; exact hXY _ (h m (List.mem_singleton_self m))
    | .dang j, h, n, hn => by
        rw [List.mem_singleton.mp hn]; exact hXY _ (h _ (Ref.mem_fv_dang ρ j))
  exact key (s.port v i) (h v i) n hn

omit [NoAtomic S] in
theorem names_mono {s : Shape S} {X Y : NameSet Nat} {ρ : Nat → Nat} (h : s.Names X ρ)
    (hXY : ∀ x ∈ X.names, x ∈ Y.names) : s.Names Y ρ :=
  fun v i n hn => hXY n (h v i n hn)

end Shape

omit [NoAtomic S] in
theorem Iso.names {s t : Shape S} (e : Iso s t) {X : NameSet Nat} {ρ : Nat → Nat}
    (h : s.Names X ρ) : t.Names X ρ := by
  intro w j n hn
  obtain ⟨v, rfl⟩ : ∃ v, e.to v = w := ⟨e.fro w, e.right w⟩
  have hc : S.ar (s.ctl v) = S.ar (t.ctl (e.to v)) := congrArg S.ar (e.ctl_eq v).symm
  rw [e.port_eq v (Fin.cast hc.symm j) j rfl, Ref.fv_mapE] at hn
  exact h v _ n hn

/-! ## Fresh names -/

/-- A number above every element of a list. -/
def above : List Nat → Nat
  | [] => 0
  | x :: l => x + above l + 1

theorem lt_above : ∀ {l : List Nat} {x : Nat}, x ∈ l → x < above l
  | x :: l, _, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      · exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (lt_above h) (Nat.le_add_left _ _))

/-- The position of an element in a list. -/
def posIn {A : Type} [DecidableEq A] : List A → A → Nat
  | [], _ => 0
  | a :: l, x => if a = x then 0 else posIn l x + 1

theorem posIn_inj {A : Type} [DecidableEq A] :
    ∀ {l : List A} {x y : A}, x ∈ l → y ∈ l → posIn l x = posIn l y → x = y
  | a :: l, x, y, hx, hy, h => by
      unfold posIn at h
      by_cases hax : a = x
      · by_cases hay : a = y
        · exact hax.symm.trans hay
        · rw [if_pos hax, if_neg hay] at h; cases h
      · by_cases hay : a = y
        · rw [if_neg hax, if_pos hay] at h; cases h
        · rw [if_neg hax, if_neg hay] at h
          exact posIn_inj ((List.mem_cons.mp hx).resolve_left (Ne.symm hax))
            ((List.mem_cons.mp hy).resolve_left (Ne.symm hay)) (Nat.succ.inj h)

/-- **Fresh names for the edges of a shape**, above every name of `X`. -/
def fresh (X : NameSet Nat) (s : Shape S) (e : s.E) : Nat :=
  letI := s.finE.decEq
  above X.names + posIn s.finE.elems e

omit [NoAtomic S] in
theorem fresh_inj (X : NameSet Nat) (s : Shape S) (e e' : s.E) (h : fresh X s e = fresh X s e') :
    e = e' :=
  letI := s.finE.decEq
  posIn_inj (s.finE.complete e) (s.finE.complete e') (Nat.add_left_cancel h)

omit [NoAtomic S] in
theorem fresh_not_mem (X : NameSet Nat) (s : Shape S) (e : s.E) : fresh X s e ∉ X.names :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (lt_above h) (Nat.le_add_right _ _))

/-- The fresh names, as a name set. -/
def freshSet (X : NameSet Nat) (s : Shape S) : NameSet Nat where
  names := s.finE.elems.map (fresh X s)
  nodup := s.finE.nodup.map (fresh X s) (fun a b hne h => hne (fresh_inj X s a b h))

omit [NoAtomic S] in
theorem fresh_mem (X : NameSet Nat) (s : Shape S) (e : s.E) : fresh X s e ∈ (freshSet X s).names :=
  List.mem_map.mpr ⟨e, s.finE.complete e, rfl⟩

/-! ## The contexts a reduction happens in -/

namespace Shape

omit [NoAtomic S] in
theorem acc_of {k n : Nat} (s : Shape S) (f : Place k s.V → Parent s.V n)
    (hf : ∀ v u, f (.inr v) = .inl u → s.up v = some u) : ∀ v, Acc (Above f) v := by
  have key : ∀ n, ∀ v : s.V, s.depth v < n → Acc (Above f) v := by
    intro n
    induction n with
    | zero => intro v hv; exact absurd hv (Nat.not_lt_zero _)
    | succ n ih =>
        intro v hv
        constructor
        intro u hu
        exact ih u (Nat.lt_of_lt_of_le (s.up_depth (hf v u hu)) (Nat.le_of_lt_succ hv))
  exact fun v => key _ v (Nat.lt_succ_self _)

/-- **The context `− | q`**: the site beside the nodes of `s`, in the one
    region; names pass straight through. -/
def ctx (X : NameSet Nat) (ρ : Nat → Nat) (s : Shape S) (h : s.Names X ρ) :
    Bg S ⟨1, X⟩ ⟨1, X⟩ where
  V := s.V
  E := s.E
  finV := s.finV
  finE := s.finE
  ctrl := s.ctl
  prnt := fun
    | .inl _ => .inr 0
    | .inr v => s.prntR (fun _ => 0) (.inr v)
  link := fun
    | .inl x => .inr x
    | .inr ⟨v, i⟩ => (s.port v i).link X ρ (h v i)
  acyclic := s.acc_of _ (fun _ _ hu => s.prntR_up _ hu)
  atomic_childless := fun _ _ _ => NoAtomic.noAtomic _

theorem ctx_active (X : NameSet Nat) (ρ : Nat → Nat) (s : Shape S) (h : s.Names X ρ) :
    (s.ctx X ρ h).Active :=
  active_of_flat _ (fun _ => ⟨0, rfl⟩)

end Shape

omit [NoAtomic S] in
theorem par_names {s t : Shape S} {X : NameSet Nat} {ρ : Nat → Nat} (hs : s.Names X ρ)
    (ht : t.Names X ρ) : (s.par t).Names X ρ
  | .inl v, i, n, hn => hs v i n (Ref.mem_fv_mapE hn)
  | .inr v, i, n, hn => ht v i n (Ref.mem_fv_mapE hn)

/-- **`s | t` is `s` in the context `− | t`.** -/
theorem par_mk (X : NameSet Nat) (ρ : Nat → Nat) (s t : Shape S) (hs : s.Names X ρ)
    (ht : t.Names X ρ) :
    Abstract.mk ((s.par t).bg X ρ (par_names hs ht)) =
      Abstract.mk (comp (t.ctx X ρ ht) (s.bg X ρ hs)) := by
  refine mk_eq_of_embed (H := comp (t.ctx X ρ ht) (s.bg X ρ hs)) rfl (fun _ => Iff.rfl)
    id id (fun _ => rfl) (fun _ => rfl) id (fun _ _ h => h)
    (fun
      | .inl _ => rfl
      | .inr _ => rfl) ?_ ?_
  · rintro (v | v)
    · show PlaceGraph.liftL (t.ctx X ρ ht).toPlace (s.prntR (fun _ => 0) (.inr v)) =
        mapParentI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl)) id
          ((s.par t).prntR (fun _ => 0) (.inr (.inl v)))
      simp only [Shape.prntR, Shape.par]
      cases s.up v <;> rfl
    · show PlaceGraph.liftR s.V (t.prntR (fun _ => 0) (.inr v)) =
        mapParentI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl)) id
          ((s.par t).prntR (fun _ => 0) (.inr (.inr v)))
      simp only [Shape.prntR, Shape.par]
      cases t.up v <;> rfl
  · rintro (v | v) i j hij <;> (have : i = j := Fin.ext hij) <;> subst this
    · show LinkGraph.liftE0 (t.ctx X ρ ht).toLink ((s.port v i).link X ρ (hs v i)) = _
      have key : ∀ (r : Ref s.E) h h', LinkGraph.liftE0 (E₀ := s.E) (t.ctx X ρ ht).toLink (r.link X ρ h) =
          mapLinkI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl)) id
            ((r.mapE Sum.inl).link X ρ h')
        | .edge _, _, _ => rfl
        | .free _, _, _ => rfl
        | .dang _, _, _ => rfl
      exact key _ _ _
    · show LinkGraph.liftE1 (t.ctx X ρ ht).toLink ((t.port v i).link X ρ (ht v i)) = _
      have key : ∀ (r : Ref t.E) h h', LinkGraph.liftE1 (E₀ := s.E) (t.ctx X ρ ht).toLink (r.link X ρ h) =
          mapLinkI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl)) id
            ((r.mapE Sum.inr).link X ρ h')
        | .edge _, _, _ => rfl
        | .free _, _, _ => rfl
        | .dang _, _, _ => rfl
      exact key _ _ _

/-- An environment with one more name in front: the binder's. -/
def consEnv (y : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => y
  | i + 1 => ρ i

/-- **`νs` is `s`, its binder named `y`, closed.** -/
theorem res_mk (X : NameSet Nat) (ρ : Nat → Nat) (s : Shape S) (y : Nat) (hy : y ∉ X.names)
    (h : s.res.Names X ρ) (h' : s.Names (NameSet.union X (NameSet.singleton y)) (consEnv y ρ)) :
    Abstract.mk (s.res.bg X ρ h) =
      Abstract.mk (comp (closeCtx (S := S) ⟨1, NameSet.union X (NameSet.singleton y)⟩ X)
        (s.bg (NameSet.union X (NameSet.singleton y)) (consEnv y ρ) h')) := by
  let Y := NameSet.union X (NameSet.singleton y)
  have hyY : y ∈ Y.names := NameSet.mem_union_right (List.mem_singleton_self y)
  let eto : Option s.E → s.E ⊕ (closeCtx (S := S) ⟨1, Y⟩ X).E := fun
    | none => .inr ⟨⟨y, hyY⟩, hy⟩
    | some e => .inl e
  refine mk_eq_of_embed (H := comp (closeCtx (S := S) ⟨1, Y⟩ X) (s.bg Y (consEnv y ρ) h')) rfl (fun _ => Iff.rfl)
    (fun v => .inl v)
    (fun
      | .inl v => v
      | .inr x => x.elim)
    (fun _ => rfl)
    (fun
      | .inl _ => rfl
      | .inr x => x.elim)
    eto
    (fun
      | none, none, _ => rfl
      | some _, some _, h => congrArg some (Sum.inl.inj h)
      | none, some _, h => by cases h
      | some _, none, h => by cases h)
    (fun _ => rfl) ?_ ?_
  · intro v
    show PlaceGraph.liftL (closeCtx (S := S) ⟨1, Y⟩ X).toPlace (s.prntR (fun _ => 0) (.inr v)) =
      mapParentI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl)) (fun v => Sum.inl v)
        (s.res.prntR (fun _ => 0) (.inr v))
    simp only [Shape.prntR, Shape.res]
    cases s.up v <;> rfl
  · intro v i j hij
    have : i = j := Fin.ext hij
    subst this
    show LinkGraph.liftE0 (closeCtx (S := S) ⟨1, Y⟩ X).toLink ((s.port v i).link Y (consEnv y ρ) (h' v i)) =
      mapLinkI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl)) eto
        ((s.port v i).res.link X ρ (h v i))
    have key : ∀ (r : Ref s.E) (hr : ∀ n ∈ r.res.fv ρ 0, n ∈ X.names) hr',
        LinkGraph.liftE0 (E₀ := s.E) (closeCtx (S := S) ⟨1, Y⟩ X).toLink (r.link Y (consEnv y ρ) hr') =
          mapLinkI (IfaceIso.ofMem (I := ⟨1, X⟩) (J := ⟨1, X⟩) rfl (fun _ => Iff.rfl)) eto
            (r.res.link X ρ hr)
      | .edge _, _, _ => rfl
      | .free n, hr, _ => by
          show LinkGraph.liftE1 (closeCtx (S := S) ⟨1, Y⟩ X).toLink ((closeCtx (S := S) ⟨1, Y⟩ X).link (.inl ⟨n, _⟩)) = _
          rw [closeCtx_link_open _ X _ (hr n (List.mem_singleton_self n))]
          rfl
      | .dang 0, _, _ => by
          show LinkGraph.liftE1 (closeCtx (S := S) ⟨1, Y⟩ X).toLink ((closeCtx (S := S) ⟨1, Y⟩ X).link (.inl ⟨y, _⟩)) = _
          rw [closeCtx_link_closed _ X _ hy]
          rfl
      | .dang (k + 1), hr, _ => by
          show LinkGraph.liftE1 (closeCtx (S := S) ⟨1, Y⟩ X).toLink ((closeCtx (S := S) ⟨1, Y⟩ X).link (.inl ⟨ρ k, _⟩)) = _
          rw [closeCtx_link_open _ X _ (hr _ (Ref.mem_fv_dang ρ k))]
          rfl
    exact key _ _ _

/-! ## Parameters region by region -/

namespace MShape

variable {m : Nat}

/-- No regions. -/
def nil : MShape S 0 where
  s := Shape.empty
  reg := fun v => v.elim
  reg_up := fun {v} => v.elim

/-- A first region `s` before the regions of `M`. -/
def cons (s : Shape S) (M : MShape S m) : MShape S (m + 1) where
  s := s.par M.s
  reg := fun
    | .inl _ => 0
    | .inr v => (M.reg v).succ
  reg_up := by
    intro v u h
    cases v with
    | inl v =>
        change (s.up v).map Sum.inl = some u at h
        cases hv : s.up v with
        | none => rw [hv] at h; cases h
        | some u' => rw [hv] at h; cases h; rfl
    | inr v =>
        change (M.s.up v).map Sum.inr = some u at h
        cases hv : M.s.up v with
        | none => rw [hv] at h; cases h
        | some u' => rw [hv] at h; cases h; exact congrArg Fin.succ (M.reg_up hv)

omit [NoAtomic S] in
theorem cons_names {s : Shape S} {M : MShape S m} {X : NameSet Nat} {ρ : Nat → Nat}
    (hs : s.Names X ρ) (hM : M.s.Names X ρ) : (cons s M).s.Names X ρ :=
  par_names hs hM

omit [NoAtomic S] in
theorem nil_names (X : NameSet Nat) (ρ : Nat → Nat) : (nil (S := S)).s.Names X ρ := fun v => v.elim

/-- An isomorphism of parameters keeps regions. -/
structure Iso (M M' : MShape S m) where
  iso : Bigraph.Shapes.Iso M.s M'.s
  reg_eq : ∀ v, M'.reg (iso.to v) = M.reg v

end MShape

/-- Isomorphic parameters plug into the same rule isomorphically. -/
def Iso.plug {m : Nat} (a : Nat) (R : SShape S m) {M M' : MShape S m} (e : MShape.Iso M M') :
    Iso (plug a R M) (plug a R M') where
  to := Sum.map e.iso.to id
  fro := Sum.map e.iso.fro id
  left := fun
    | .inl v => congrArg Sum.inl (e.iso.left v)
    | .inr _ => rfl
  right := fun
    | .inl v => congrArg Sum.inl (e.iso.right v)
    | .inr _ => rfl
  eto := e.iso.eto
  efro := e.iso.efro
  eleft := e.iso.eleft
  eright := e.iso.eright
  ctl_eq := fun
    | .inl v => e.iso.ctl_eq v
    | .inr _ => rfl
  up_eq := fun
    | .inl v => by
        show (match M'.s.up (e.iso.to v) with
          | none => (R.site (M'.reg (e.iso.to v))).map Sum.inr
          | some u => some (Sum.inl u)) =
          (match M.s.up v with
          | none => (R.site (M.reg v)).map Sum.inr
          | some u => some (Sum.inl u)).map (Sum.map e.iso.to id)
        rw [e.iso.up_eq v, e.reg_eq v]
        cases M.s.up v with
        | none => cases R.site (M.reg v) <;> rfl
        | some u => rfl
    | .inr r => by
        show (R.up r).map Sum.inr = ((R.up r).map Sum.inr).map (Sum.map e.iso.to id)
        cases R.up r <;> rfl
  port_eq := fun
    | .inl v, i, j, hij => e.iso.port_eq v i j hij
    | .inr _, _, _, _ => rfl


section PlugCopy

variable {m m' : Nat} (a : Nat) (R : SShape S m') (M : MShape S m) (ϱ : Fin m' → Fin m)

omit [NoAtomic S] in
theorem plug_copy_up_none (j : Fin m') (x : M.s.V) (h : M.reg x = ϱ j) (hu : M.s.up x = none) :
    (plug a R (M.copy ϱ)).up (.inl ⟨j, x, h⟩) = (R.site j).map .inr := by
  dsimp only [plug]
  rw [show (M.copy ϱ).s.up ⟨j, x, h⟩ = none from M.liftUp_none ϱ j h hu]
  rfl

omit [NoAtomic S] in
theorem plug_copy_up_some (j : Fin m') (x : M.s.V) (h : M.reg x = ϱ j) {u : M.s.V}
    (hu : M.s.up x = some u) :
    (plug a R (M.copy ϱ)).up (.inl ⟨j, x, h⟩) = some (.inl ⟨j, u, (M.reg_up hu).trans h⟩) := by
  dsimp only [plug]
  rw [show (M.copy ϱ).s.up ⟨j, x, h⟩ = some ⟨j, u, (M.reg_up hu).trans h⟩ from M.liftUp_some ϱ j h hu]

end PlugCopy
theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | n, hj⟩
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd hj (Nat.not_lt_of_le (Nat.le_add_left 2 n))


/-! ## Names of the parts -/

namespace Shape

omit [NoAtomic S] in
theorem names_par_left {s t : Shape S} {X : NameSet Nat} {ρ : Nat → Nat} (h : (s.par t).Names X ρ) :
    s.Names X ρ := by
  intro v i n hn
  apply h (.inl v) i n
  show n ∈ ((s.port v i).mapE Sum.inl).fv ρ 0
  rw [Ref.fv_mapE]
  exact hn

omit [NoAtomic S] in
theorem names_par_right {s t : Shape S} {X : NameSet Nat} {ρ : Nat → Nat} (h : (s.par t).Names X ρ) :
    t.Names X ρ := by
  intro v i n hn
  apply h (.inr v) i n
  show n ∈ ((t.port v i).mapE Sum.inr).fv ρ 0
  rw [Ref.fv_mapE]
  exact hn

omit [NoAtomic S] in
theorem names_node {s : Shape S} {l : Lab S} {X : NameSet Nat} {ρ : Nat → Nat} (h : (s.node l).Names X ρ) :
    s.Names X ρ :=
  fun v i => h (some v) i

omit [NoAtomic S] in
theorem names_top {s : Shape S} {l : Lab S} {X : NameSet Nat} {ρ : Nat → Nat} (h : (s.node l).Names X ρ)
    (i : Fin (S.ar l.ctl)) : (l.chan i).name ρ ∈ X.names := by
  apply h none i
  show _ ∈ (Ref.ofChan (l.chan i) : Ref s.E).fv ρ 0
  rw [Ref.fv_ofChan]
  cases l.chan i with
  | free n => exact List.mem_singleton_self n
  | bound j =>
      show ρ j ∈ (if j < 0 then [] else [ρ (j - 0)])
      rw [if_neg (Nat.not_lt_zero j), Nat.sub_zero]
      exact List.mem_singleton_self _

end Shape


/-- The edges of a shape, opened: the fresh names over `X`, and the
    parameter names `X` with them. -/
abbrev paramNames (X : NameSet Nat) (T : Shape S) : NameSet Nat := NameSet.union X (freshSet X T)

omit [NoAtomic S] in
theorem fresh_mem_face (a : Nat) (X : NameSet Nat) (T : Shape S) (e : T.E) :
    fresh X T e ∈ (ruleFace a (paramNames X T)).names.names :=
  NameSet.mem_union_right (NameSet.mem_union_right (fresh_mem X T e))

omit [NoAtomic S] in
theorem mem_face (a : Nat) (X : NameSet Nat) (T : Shape S) {x : Nat} (hx : x ∈ X.names) :
    x ∈ (ruleFace a (paramNames X T)).names.names :=
  NameSet.mem_union_right (NameSet.mem_union_left hx)

omit [NoAtomic S] in
theorem mem_param (X : NameSet Nat) (T : Shape S) {x : Nat} (hx : x ∈ X.names) :
    x ∈ (paramNames X T).names :=
  NameSet.mem_union_left hx

omit [NoAtomic S] in
theorem fresh_mem_param (X : NameSet Nat) (T : Shape S) (e : T.E) :
    fresh X T e ∈ (paramNames X T).names :=
  NameSet.mem_union_right (fresh_mem X T e)


theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨_ | _ | _ | n, hj⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact absurd hj (Nat.not_lt_of_le (Nat.le_add_left 3 n))


theorem Chan.fv_cons (y : Nat) (ρ : Nat → Nat) (k n : Nat) (c : Chan)
    (h : n ∈ c.fv (consEnv y ρ) k) : n = y ∨ n ∈ c.fv ρ (k + 1) := by
  cases c with
  | free m => exact .inr h
  | bound i =>
      show n = y ∨ n ∈ (if i < k + 1 then [] else [ρ (i - (k + 1))])
      have h' : n ∈ (if i < k then [] else [consEnv y ρ (i - k)]) := h
      by_cases hik : i < k
      · rw [if_pos hik] at h'; exact absurd h' List.not_mem_nil
      · rw [if_neg hik] at h'
        have hn := List.mem_singleton.mp h'
        cases hd : i - k with
        | zero => rw [hd] at hn; exact .inl hn
        | succ j =>
            rw [hd] at hn
            have hlt : ¬ i < k + 1 := fun hl =>
              Nat.succ_ne_zero j (hd.symm.trans (Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ hl)))
            rw [if_neg hlt, Nat.sub_succ, hd]
            exact .inr (List.mem_singleton.mpr hn)


theorem above_not_mem (X : NameSet Nat) : above X.names ∉ X.names :=
  fun h => Nat.lt_irrefl _ (lt_above h)

end Bigraph.Shapes
