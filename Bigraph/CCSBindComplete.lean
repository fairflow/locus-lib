/-
  **The CCS check, stage 2, completeness: occurrence determinacy with
  bound edges.**  As in `Bigraph/CCSFullComplete.lean`, two rule instances
  in context, equivalent by a map that fixes the rule's nodes, have
  equivalent reactums; here the parameters carry bound edges and the
  reactum copies them (`instB`).

  The nodes are told apart exactly as before (the classification there
  does not look at edges, and is reused).  The edges are new: an edge of
  the parameter is bound by a node of the parameter, so it goes where its
  binder's port goes, to an edge of the other parameter; an edge of the
  context goes to an edge of the other context, since the inverse sends
  parameter edges back to parameter edges.
-/
import Bigraph.CCSBindSound
import Bigraph.CCSFullComplete

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-! ## The reactum instance, edges copied -/

section ReactumB

variable {m m' : Nat} (R' : SShape sig m') (ϱ : Fin m' → Fin m) (a : Nat) {X' : NameSet Nat}
  (d : Bg sig Iface.origin ⟨m, X'⟩) (hb : BDiscrete ob d) {K : Iface Nat}
  (D : Bg sig (ruleFace a X') K)

/-- `D ◦ (R′ ∥ id) ◦ ϱ(d)`, the instance copying bound edges. -/
noncomputable abbrev GyB : Bg sig Iface.origin K :=
  comp D (comp (ruleBg R' a (X' := X')) (instB ϱ d hb))

noncomputable abbrev iNB (x : InstV ϱ d) : (GyB R' ϱ a d hb D).V := .inl (.inl x)
noncomputable abbrev rNB (r : R'.V) : (GyB R' ϱ a d hb D).V := .inl (.inr (.inl r))
noncomputable abbrev cNB (y : D.V) : (GyB R' ϱ a d hb D).V := .inr y

theorem GyB_prnt_in_node {j : Fin m'} {v u : d.V} (hv : d.root v = ϱ j)
    (h : d.prnt (.inr v) = .inl u) :
    (GyB R' ϱ a d hb D).prnt (.inr (iNB R' ϱ a d hb D ⟨j, v, hv⟩)) =
      .inl (iNB R' ϱ a d hb D ⟨j, u, (d.root_parent h).trans hv⟩) := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftL (ruleBg R' a (X' := X')).toPlace
    ((instB ϱ d hb).prnt (.inr ⟨j, v, hv⟩))) = _
  rw [instB_prnt_node ϱ d hb hv h]
  rfl

theorem GyB_prnt_in_top_some {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) {k : Fin m} {r : R'.V}
    (h : d.prnt (.inr v) = .inr k) (hs : R'.site j = some r) :
    (GyB R' ϱ a d hb D).prnt (.inr (iNB R' ϱ a d hb D ⟨j, v, hv⟩)) = .inl (rNB R' ϱ a d hb D r) := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftL (ruleBg R' a (X' := X')).toPlace
    ((instB ϱ d hb).prnt (.inr ⟨j, v, hv⟩))) = _
  rw [instB_prnt_top ϱ d hb hv h]
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ ((ruleBg R' a (X' := X')).prnt (.inl j))) = _
  rw [ruleCtx_site a R' X' j, SShape.bg_site_some a R' hs]
  rfl

theorem GyB_prnt_in_top_none {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) {k : Fin m}
    (h : d.prnt (.inr v) = .inr k) (hs : R'.site j = none) :
    (GyB R' ϱ a d hb D).prnt (.inr (iNB R' ϱ a d hb D ⟨j, v, hv⟩)) = topOf a D := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftL (ruleBg R' a (X' := X')).toPlace
    ((instB ϱ d hb).prnt (.inr ⟨j, v, hv⟩))) = _
  rw [instB_prnt_top ϱ d hb hv h]
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ ((ruleBg R' a (X' := X')).prnt (.inl j))) = _
  rw [ruleCtx_site a R' X' j, SShape.bg_site_none a R' hs]
  rfl

theorem GyB_prnt_rn_some {r u : R'.V} (h : R'.up r = some u) :
    (GyB R' ϱ a d hb D).prnt (.inr (rNB R' ϱ a d hb D r)) = .inl (rNB R' ϱ a d hb D u) := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ (PlaceGraph.liftT0 0 ((R'.bg a).prnt (.inr r)))) = _
  rw [SShape.bg_up_some a R' h]
  rfl

theorem GyB_prnt_rn_none {r : R'.V} (h : R'.up r = none) :
    (GyB R' ϱ a d hb D).prnt (.inr (rNB R' ϱ a d hb D r)) = topOf a D := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ (PlaceGraph.liftT0 0 ((R'.bg a).prnt (.inr r)))) = _
  rw [SShape.bg_up_none a R' h]
  rfl

theorem GyB_prnt_cn (y : D.V) :
    (GyB R' ϱ a d hb D).prnt (.inr (cNB R' ϱ a d hb D y)) = PlaceGraph.liftR _ (D.prnt (.inr y)) := rfl

theorem GyB_link_in_name {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) (i : Fin (sig.ar (d.ctrl v)))
    {x : X'.Elt} (h : d.link (.inr ⟨v, i⟩) = .inr x) :
    (GyB R' ϱ a d hb D).link (.inr ⟨iNB R' ϱ a d hb D ⟨j, v, hv⟩, i⟩) =
      LinkGraph.liftE1 D.toLink (D.link (.inl (pName a x))) := by
  show LinkGraph.liftE0 D.toLink (LinkGraph.liftE0 (ruleBg R' a (X' := X')).toLink
    ((instB ϱ d hb).link (.inr ⟨⟨j, v, hv⟩, i⟩))) = _
  rw [instB_link_name ϱ d hb hv i h]
  have e := par_link_inl_neg (R'.bg a) (id' sig (Iface.ofNames X')) (ruleITO a X' _)
    x List.not_mem_nil
  exact (congrArg (fun z => LinkGraph.liftE0 (E₀ := InstE ϱ d hb ⊕ (ruleBg R' a (X' := X')).E) D.toLink
    (LinkGraph.liftE1 (ruleBg R' a (X' := X')).toLink z)) e)

theorem GyB_link_in_edge {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) (i : Fin (sig.ar (d.ctrl v)))
    {e : d.E} (h : d.link (.inr ⟨v, i⟩) = .inl e) :
    (GyB R' ϱ a d hb D).link (.inr ⟨iNB R' ϱ a d hb D ⟨j, v, hv⟩, i⟩) =
      .inl (.inl (.inl ⟨j, e, (hb.loc v i e h).symm.trans hv⟩)) := by
  show LinkGraph.liftE0 D.toLink (LinkGraph.liftE0 (ruleBg R' a (X' := X')).toLink
    ((instB ϱ d hb).link (.inr ⟨⟨j, v, hv⟩, i⟩))) = _
  rw [instB_link_edge ϱ d hb hv i h]
  rfl

theorem GyB_link_rn (r : R'.V) (i : Fin (sig.ar (R'.ctl r))) :
    (GyB R' ϱ a d hb D).link (.inr ⟨rNB R' ϱ a d hb D r, i⟩) =
      LinkGraph.liftE1 D.toLink (D.link (.inl (aName a (X' := X')))) := rfl

theorem GyB_link_cn (y : D.V) (i : Fin (sig.ar (D.ctrl y))) :
    (GyB R' ϱ a d hb D).link (.inr ⟨cNB R' ϱ a d hb D y, i⟩) =
      LinkGraph.liftE1 D.toLink (D.link (.inr ⟨y, i⟩)) := rfl

end ReactumB

/-! ## The redex instance: links of parameter ports -/

theorem Gx_link_dn_edge {m : Nat} (R : SShape sig m) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨m, X'⟩) {K : Iface Nat} (D : Bg sig (ruleFace a X') K)
    (v : d.V) (i : Fin (sig.ar (d.ctrl v))) {e : d.E} (h : d.link (.inr ⟨v, i⟩) = .inl e) :
    (Gx R a d D).link (.inr ⟨dN R a d D v, i⟩) = .inl (.inl (.inl e)) := by
  show LinkGraph.liftE0 D.toLink (LinkGraph.liftE0 (ruleBg R a (X' := X')).toLink
    (d.link (.inr ⟨v, i⟩))) = _
  rw [h]
  rfl

/-- A parameter edge the composite uses, the parameter uses. -/
theorem d_used {m : Nat} (R : SShape sig m) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨m, X'⟩) {K : Iface Nat} (D : Bg sig (ruleFace a X') K) (e : d.E)
    (hu : (Gx R a d D).EdgeUsed (.inl (.inl e))) :
    ∃ (v : d.V) (i : Fin (sig.ar (d.ctrl v))), d.link (.inr ⟨v, i⟩) = .inl e := by
  obtain ⟨p, hp⟩ := hu
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (v | r | z) | y
    · refine ⟨v, i, ?_⟩
      cases hl : d.link (.inr ⟨v, i⟩) with
      | inl e' =>
          rw [Gx_link_dn_edge R a d D v i hl] at hp
          cases hp; rfl
      | inr x =>
          rw [Gx_link_dn R a d D v i hl] at hp
          cases hD : D.link (.inl (pName a x)) <;> rw [hD] at hp <;> cases hp
    · rw [Gx_link_rn R a d D r i] at hp
      cases hl : D.link (.inl (aName a (X' := X'))) <;> rw [hl] at hp <;> cases hp
    · exact z.elim
    · rw [Gx_link_cn R a d D y i] at hp
      cases hl : D.link (.inr ⟨y, i⟩) <;> rw [hl] at hp <;> cases hp

/-! ## Telling the edges apart -/

section EdgeClass

variable {m : Nat} (R : SShape sig m) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  {a a₀ : Nat} {X' X₀' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩) (hb : BDiscrete ob d)
  (d₀ : Bg sig Iface.origin ⟨m, X₀'⟩) (hb₀ : BDiscrete ob d₀) {K K₀ : Iface Nat}
  (D : Bg sig (ruleFace a X') K) (D₀ : Bg sig (ruleFace a₀ X₀') K₀)
  {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso K K₀} (ψ : SupportEquivI ι κ (Gx R a d D).lean (Gx R a₀ d₀ D₀).lean)
  (hψ : ∀ r, ψ.nodeTo (rN R a d D r) = rN R a₀ d₀ D₀ r)

/-- **Ports linked to a parameter edge correspond to ports linked to
    the image of that edge.** -/
theorem port_edge_corr (v : d.V) (i : Fin (sig.ar (d.ctrl v)))
    (i₀ : Fin (sig.ar (d₀.ctrl (dmap R hsite hinj d d₀ D D₀ ψ hψ v)))) (hi : i.val = i₀.val)
    {e : d.E} (hl : d.link (.inr ⟨v, i⟩) = .inl e) :
    (Gx R a₀ d₀ D₀).link (.inr ⟨dN R a₀ d₀ D₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v), i₀⟩) =
      .inl (ψ.edgeTo ⟨.inl (.inl e), ⟨_, Gx_link_dn_edge R a d D v i hl⟩⟩).val := by
  have h := ψ.link_eq (.inr ⟨dN R a d D v, i⟩)
    (.inr ⟨dN R a₀ d₀ D₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v), i₀⟩)
    (SamePointI.port (ι := ι) (f := ψ.nodeTo) (dN R a d D v)
      (dN R a₀ d₀ D₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v))
      (dmap_spec R hsite hinj d d₀ D D₀ ψ hψ v).symm i i₀ hi)
  have h0 := (Gx R a d D).lean_link_of_inl (p := .inr ⟨dN R a d D v, i⟩)
    (Gx_link_dn_edge R a d D v i hl)
  have h3 := h.trans (congrArg (mapLinkI κ ψ.edgeTo) h0)
  have h' := (Gx R a₀ d₀ D₀).lean_link_val (.inr ⟨dN R a₀ d₀ D₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v), i₀⟩)
  rw [h3] at h'
  exact h'.symm

include hsite hinj hψ hb hb₀ in
/-- **A parameter edge goes to a parameter edge.** -/
theorem dedge_class (e : d.E) (hu : (Gx R a d D).EdgeUsed (.inl (.inl e))) :
    ∃ e₀, (ψ.edgeTo ⟨.inl (.inl e), hu⟩).val = .inl (.inl e₀) := by
  obtain ⟨v₁, i₁, hl₁⟩ := d_used R a d D e hu
  obtain ⟨v, i, hob, hl⟩ := hb.bound e ⟨_, hl₁⟩
  let v₀ := dmap R hsite hinj d d₀ D D₀ ψ hψ v
  let i₀ : Fin (sig.ar (d₀.ctrl v₀)) :=
    Fin.cast (congrArg sig.ar (dmap_ctrl R hsite hinj d d₀ D D₀ ψ hψ v).symm) i
  obtain ⟨e₀, hl₀⟩ := hb₀.binds v₀ i₀
    ((ob_congr (dmap_ctrl R hsite hinj d d₀ D D₀ ψ hψ v) i₀ i).trans hob)
  refine ⟨e₀, ?_⟩
  have h1 := port_edge_corr R hsite hinj d d₀ D D₀ ψ hψ v i i₀ rfl hl
  rw [Gx_link_dn_edge R a₀ d₀ D₀ v₀ i₀ hl₀] at h1
  have h2 : (⟨.inl (.inl e), hu⟩ : (Gx R a d D).Used) = ⟨.inl (.inl e), ⟨_, Gx_link_dn_edge R a d D v i hl⟩⟩ :=
    Subtype.ext rfl
  rw [h2]
  exact (Sum.inl.inj h1).symm

/-- The parameter edge a used parameter edge goes to. -/
noncomputable def emapD (e : d.E) (hu : (Gx R a d D).EdgeUsed (.inl (.inl e))) : d₀.E :=
  getDE (ψ.edgeTo ⟨.inl (.inl e), hu⟩).val (dedge_class R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)

theorem emapD_spec (e : d.E) (hu : (Gx R a d D).EdgeUsed (.inl (.inl e))) :
    Sum.inl (Sum.inl (emapD R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)) =
      (ψ.edgeTo ⟨.inl (.inl e), hu⟩).val :=
  getDE_spec _ _

/-- **Parameter links correspond**: a port of the parameter linked to an
    edge goes to a port linked to that edge's image. -/
theorem dlink_corr (v : d.V) (i : Fin (sig.ar (d.ctrl v)))
    (i₀ : Fin (sig.ar (d₀.ctrl (dmap R hsite hinj d d₀ D D₀ ψ hψ v)))) (hi : i.val = i₀.val)
    {e : d.E} (hl : d.link (.inr ⟨v, i⟩) = .inl e) (hu) :
    d₀.link (.inr ⟨dmap R hsite hinj d d₀ D D₀ ψ hψ v, i₀⟩) =
      .inl (emapD R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu) := by
  have h1 := port_edge_corr R hsite hinj d d₀ D D₀ ψ hψ v i i₀ hi hl
  have h2 : (⟨.inl (.inl e), ⟨_, Gx_link_dn_edge R a d D v i hl⟩⟩ : (Gx R a d D).Used) =
      ⟨.inl (.inl e), hu⟩ := Subtype.ext rfl
  rw [h2, ← emapD_spec R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu] at h1
  cases hl₀ : d₀.link (.inr ⟨dmap R hsite hinj d d₀ D D₀ ψ hψ v, i₀⟩) with
  | inl e₀ =>
      rw [Gx_link_dn_edge R a₀ d₀ D₀ _ i₀ hl₀] at h1
      cases h1; rfl
  | inr x =>
      rw [Gx_link_dn R a₀ d₀ D₀ _ i₀ hl₀] at h1
      cases hD : D₀.link (.inl (pName a₀ x)) <;> rw [hD] at h1 <;> cases h1

/-- Its image keeps the edge's region. -/
theorem emapD_reg (e : d.E) (hu : (Gx R a d D).EdgeUsed (.inl (.inl e))) :
    hb₀.reg (emapD R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu) = hb.reg e := by
  obtain ⟨v, i, hl⟩ := d_used R a d D e hu
  let i₀ : Fin (sig.ar (d₀.ctrl (dmap R hsite hinj d d₀ D D₀ ψ hψ v))) :=
    Fin.cast (congrArg sig.ar (dmap_ctrl R hsite hinj d d₀ D D₀ ψ hψ v).symm) i
  have h := dlink_corr R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ v i i₀ rfl hl hu
  rw [← hb₀.loc _ _ _ h, dmap_root, hb.loc v i e hl]

end EdgeClass

/-! ## Context edges, and the links through the context -/

section CtxEdges

variable {m : Nat} (R : SShape sig m) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  {a a₀ : Nat} {X' X₀' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩) (hb : BDiscrete ob d)
  (d₀ : Bg sig Iface.origin ⟨m, X₀'⟩) (hb₀ : BDiscrete ob d₀) {K K₀ : Iface Nat}
  (D : Bg sig (ruleFace a X') K) (D₀ : Bg sig (ruleFace a₀ X₀') K₀)
  {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso K K₀} (ψ : SupportEquivI ι κ (Gx R a d D).lean (Gx R a₀ d₀ D₀).lean)
  (hψ : ∀ r, ψ.nodeTo (rN R a d D r) = rN R a₀ d₀ D₀ r)

include hsite hinj hψ hb hb₀ in
/-- **A context edge goes to a context edge**: the inverse sends
    parameter edges to parameter edges. -/
theorem Dedge_class (e : D.E) (hu : (Gx R a d D).EdgeUsed (.inr e)) :
    ∃ e₀, (ψ.edgeTo ⟨.inr e, hu⟩).val = .inr e₀ := by
  generalize hw : ψ.edgeTo ⟨.inr e, hu⟩ = w
  obtain ⟨x, hx⟩ := w
  rcases x with (e₀ | z) | e₀
  · exfalso
    obtain ⟨e', he'⟩ := dedge_class R hsite hinj d₀ hb₀ d hb D₀ D ψ.symm
      (hψ_symm R d d₀ D D₀ ψ hψ) e₀ hx
    have h1 : ψ.symm.edgeTo ⟨.inl (.inl e₀), hx⟩ = ⟨.inr e, hu⟩ := by
      show ψ.edgeFrom _ = _
      rw [← hw]; exact ψ.edge_left _
    rw [h1] at he'
    cases he'
  · rcases z with z | z <;> exact z.elim
  · exact ⟨e₀, rfl⟩

/-- The context edge a used context edge goes to. -/
noncomputable def emapC (e : D.E) (hu : (Gx R a d D).EdgeUsed (.inr e)) : D₀.E :=
  getC (ψ.edgeTo ⟨.inr e, hu⟩).val (Dedge_class R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)

theorem emapC_spec (e : D.E) (hu : (Gx R a d D).EdgeUsed (.inr e)) :
    Sum.inr (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu) = (ψ.edgeTo ⟨.inr e, hu⟩).val :=
  getC_spec _ _

/-- **Corresponding ports reach corresponding links of the contexts.** -/
theorem link_corrB {p : (Iface.origin : Iface Nat).names.Elt ⊕ Port sig (Gx R a d D).V (Gx R a d D).ctrl}
    {q : (Iface.origin : Iface Nat).names.Elt ⊕ Port sig (Gx R a₀ d₀ D₀).V (Gx R a₀ d₀ D₀).ctrl}
    (hpq : SamePointI ι ψ.nodeTo p q) {ζ : (ruleFace a X').names.Elt ⊕ Port sig D.V D.ctrl}
    {ζ₀ : (ruleFace a₀ X₀').names.Elt ⊕ Port sig D₀.V D₀.ctrl}
    (hp : (Gx R a d D).link p = LinkGraph.liftE1 D.toLink (D.link ζ))
    (hq : (Gx R a₀ d₀ D₀).link q = LinkGraph.liftE1 D₀.toLink (D₀.link ζ₀)) :
    (∀ z, D.link ζ = .inr z → D₀.link ζ₀ = .inr (κ.nameTo z)) ∧
      (∀ e, D.link ζ = .inl e → ∃ hu,
        D₀.link ζ₀ = .inl (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)) := by
  have h := ψ.link_eq p q hpq
  constructor
  · intro z hz
    rw [hz] at hp
    rw [(Gx R a d D).lean_link_of_inr hp] at h
    have h' := (Gx R a₀ d₀ D₀).lean_link_val q
    rw [h, hq] at h'
    cases hl : D₀.link ζ₀ with
    | inl e => rw [hl] at h'; cases h'
    | inr z' => rw [hl] at h'; cases h'; rfl
  · intro e he
    rw [he] at hp
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [(Gx R a d D).lean_link_of_inl hp] at h
    have h' := (Gx R a₀ d₀ D₀).lean_link_val q
    rw [h, hq] at h'
    have h'' : (LinkGraph.liftE1 (E₀ := (comp (ruleBg R a₀ (X' := X₀')) d₀).E) D₀.toLink
        (D₀.link ζ₀) : (Gx R a₀ d₀ D₀).E ⊕ K₀.names.Elt) =
        Sum.inl (Sum.inr (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e ⟨p, hp⟩)) :=
      h'.symm.trans (congrArg Sum.inl (emapC_spec R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e ⟨p, hp⟩).symm)
    cases hl : D₀.link ζ₀ with
    | inl e' => rw [hl] at h''; cases h''; rfl
    | inr z => rw [hl] at h''; cases h''

/-- **A parameter port linked to a name goes to one linked to a name**,
    and the context links of the two names correspond. -/
theorem corr_dB (v : d.V) (i : Fin (sig.ar (d.ctrl v)))
    (i₀ : Fin (sig.ar (d₀.ctrl (dmap R hsite hinj d d₀ D D₀ ψ hψ v)))) (hi : i.val = i₀.val)
    {x : X'.Elt} (hx : d.link (.inr ⟨v, i⟩) = .inr x) :
    ∃ x₀, d₀.link (.inr ⟨dmap R hsite hinj d d₀ D D₀ ψ hψ v, i₀⟩) = .inr x₀ ∧
      (∀ z, D.link (.inl (pName a x)) = .inr z → D₀.link (.inl (pName a₀ x₀)) = .inr (κ.nameTo z)) ∧
      (∀ e, D.link (.inl (pName a x)) = .inl e → ∃ hu,
        D₀.link (.inl (pName a₀ x₀)) = .inl (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)) := by
  have hpq := SamePointI.port (ι := ι) (f := ψ.nodeTo) (dN R a d D v)
    (dN R a₀ d₀ D₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v))
    (dmap_spec R hsite hinj d d₀ D D₀ ψ hψ v).symm i i₀ hi
  cases hl₀ : d₀.link (.inr ⟨dmap R hsite hinj d d₀ D D₀ ψ hψ v, i₀⟩) with
  | inr x₀ =>
      exact ⟨x₀, rfl, link_corrB R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ hpq
        (Gx_link_dn R a d D v i hx) (Gx_link_dn R a₀ d₀ D₀ _ i₀ hl₀)⟩
  | inl e₀ =>
      exfalso
      have h := ψ.link_eq _ _ hpq
      have hq := Gx_link_dn_edge R a₀ d₀ D₀ _ i₀ hl₀
      have h' := (Gx R a₀ d₀ D₀).lean_link_val (.inr ⟨dN R a₀ d₀ D₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v), i₀⟩)
      have hp := Gx_link_dn R a d D v i hx
      cases hD : D.link (.inl (pName a x)) with
      | inr z =>
          rw [hD] at hp
          have h3 := h.trans (congrArg (mapLinkI κ ψ.edgeTo)
            ((Gx R a d D).lean_link_of_inr (p := .inr ⟨dN R a d D v, i⟩) hp))
          rw [h3] at h'
          have h4 := h'.trans hq
          cases h4
      | inl eD =>
          rw [hD] at hp
          have h3 := h.trans (congrArg (mapLinkI κ ψ.edgeTo)
            ((Gx R a d D).lean_link_of_inl (p := .inr ⟨dN R a d D v, i⟩) hp))
          rw [h3] at h'
          have h4 := Sum.inl.inj (h'.trans hq)
          have h'' := (emapC_spec R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ eD ⟨_, hp⟩).trans h4
          cases h''

include hψ in
theorem corr_rB (r : R.V) (i : Fin (sig.ar (R.ctl r))) :
    (∀ z, D.link (.inl (aName a (X' := X'))) = .inr z →
      D₀.link (.inl (aName a₀ (X' := X₀'))) = .inr (κ.nameTo z)) ∧
    (∀ e, D.link (.inl (aName a (X' := X'))) = .inl e → ∃ hu,
      D₀.link (.inl (aName a₀ (X' := X₀'))) = .inl (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)) :=
  link_corrB R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ
    (SamePointI.port (ι := ι) (f := ψ.nodeTo) (rN R a d D r) (rN R a₀ d₀ D₀ r) (hψ r) i i rfl)
    (Gx_link_rn R a d D r i) (Gx_link_rn R a₀ d₀ D₀ r i)

theorem corr_cB (y : D.V) (i : Fin (sig.ar (D.ctrl y)))
    (i₀ : Fin (sig.ar (D₀.ctrl (cmap R hsite d d₀ D D₀ ψ hψ y)))) (hi : i.val = i₀.val) :
    (∀ z, D.link (.inr ⟨y, i⟩) = .inr z →
      D₀.link (.inr ⟨cmap R hsite d d₀ D D₀ ψ hψ y, i₀⟩) = .inr (κ.nameTo z)) ∧
    (∀ e, D.link (.inr ⟨y, i⟩) = .inl e → ∃ hu,
      D₀.link (.inr ⟨cmap R hsite d d₀ D D₀ ψ hψ y, i₀⟩) =
        .inl (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)) :=
  link_corrB R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ
    (SamePointI.port (ι := ι) (f := ψ.nodeTo) (cN R a d D y)
      (cN R a₀ d₀ D₀ (cmap R hsite d d₀ D D₀ ψ hψ y))
      (cmap_spec R hsite d d₀ D D₀ ψ hψ y).symm i i₀ hi)
    (Gx_link_cn R a d D y i) (Gx_link_cn R a₀ d₀ D₀ _ i₀)

theorem emapD_inv (e : d.E) (hu : (Gx R a d D).EdgeUsed (.inl (.inl e))) (hu') :
    emapD R hsite hinj d₀ hb₀ d hb D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ)
      (emapD R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu) hu' = e := by
  have h1 := emapD_spec R hsite hinj d₀ hb₀ d hb D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ)
    (emapD R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu) hu'
  have h2 : (⟨.inl (.inl (emapD R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)), hu'⟩ : (Gx R a₀ d₀ D₀).Used) =
      ψ.edgeTo ⟨.inl (.inl e), hu⟩ := Subtype.ext (emapD_spec R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)
  have h3 : ψ.symm.edgeTo ⟨.inl (.inl (emapD R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)), hu'⟩ =
      ⟨.inl (.inl e), hu⟩ := by
    show ψ.edgeFrom _ = _
    rw [h2]
    exact ψ.edge_left _
  rw [h3] at h1
  exact Sum.inl.inj (Sum.inl.inj h1)

theorem emapC_inv (e : D.E) (hu : (Gx R a d D).EdgeUsed (.inr e)) (hu') :
    emapC R hsite hinj d₀ hb₀ d hb D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ)
      (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu) hu' = e := by
  have h1 := emapC_spec R hsite hinj d₀ hb₀ d hb D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ)
    (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu) hu'
  have h2 : (⟨.inr (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu), hu'⟩ : (Gx R a₀ d₀ D₀).Used) =
      ψ.edgeTo ⟨.inr e, hu⟩ := Subtype.ext (emapC_spec R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)
  have h3 : ψ.symm.edgeTo ⟨.inr (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu), hu'⟩ =
      ⟨.inr e, hu⟩ := by
    show ψ.edgeFrom _ = _
    rw [h2]
    exact ψ.edge_left _
  rw [h3] at h1
  exact Sum.inr.inj h1

end CtxEdges

/-! ## Occurrence determinacy, edges copied -/

section OccB

variable {m m' : Nat} (R : SShape sig m) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  (R' : SShape sig m') (ϱ : Fin m' → Fin m)
  {a a₀ : Nat} {X' X₀' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩) (hb : BDiscrete ob d)
  (d₀ : Bg sig Iface.origin ⟨m, X₀'⟩) (hb₀ : BDiscrete ob d₀) {K K₀ : Iface Nat}
  (D : Bg sig (ruleFace a X') K) (D₀ : Bg sig (ruleFace a₀ X₀') K₀)
  {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso K K₀} (ψ : SupportEquivI ι κ (Gx R a d D).lean (Gx R a₀ d₀ D₀).lean)
  (hψ : ∀ r, ψ.nodeTo (rN R a d D r) = rN R a₀ d₀ D₀ r)

/-- The reactum's nodes, carried across. -/
noncomputable def occToB : (GyB R' ϱ a d hb D).V → (GyB R' ϱ a₀ d₀ hb₀ D₀).V
  | .inl (.inl ⟨j, v, hv⟩) => .inl (.inl ⟨j, dmap R hsite hinj d d₀ D D₀ ψ hψ v,
      (dmap_root R hsite hinj d d₀ D D₀ ψ hψ v).trans hv⟩)
  | .inl (.inr (.inl r)) => .inl (.inr (.inl r))
  | .inl (.inr (.inr x)) => x.elim
  | .inr y => .inr (cmap R hsite d d₀ D D₀ ψ hψ y)

/-- **A copied edge the reactum uses has a copied port on it.** -/
theorem copy_point (c : InstE ϱ d hb) (h : (GyB R' ϱ a d hb D).EdgeUsed (.inl (.inl c))) :
    ∃ (v : d.V) (_ : d.root v = ϱ c.1) (i : Fin (sig.ar (d.ctrl v))),
      d.link (.inr ⟨v, i⟩) = .inl c.2.val := by
  obtain ⟨p, hp⟩ := h
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (⟨j, v, hv⟩ | r | z) | y
    · cases hl : d.link (.inr ⟨v, i⟩) with
      | inl e =>
          replace hp := (GyB_link_in_edge R' ϱ a d hb D hv i hl).symm.trans hp
          have hc := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hp))
          subst hc
          exact ⟨v, hv, i, hl⟩
      | inr x =>
          replace hp := (GyB_link_in_name R' ϱ a d hb D hv i hl).symm.trans hp
          cases hD : D.link (.inl (pName a x)) <;> rw [hD] at hp <;> cases hp
    · replace hp := (GyB_link_rn R' ϱ a d hb D r i).symm.trans hp
      cases hD : D.link (.inl (aName a (X' := X'))) <;> rw [hD] at hp <;> cases hp
    · exact z.elim
    · replace hp := (GyB_link_cn R' ϱ a d hb D y i).symm.trans hp
      cases hD : D.link (.inr ⟨y, i⟩) <;> rw [hD] at hp <;> cases hp

theorem copy_gx_used (c : InstE ϱ d hb) (h : (GyB R' ϱ a d hb D).EdgeUsed (.inl (.inl c))) :
    (Gx R a d D).EdgeUsed (.inl (.inl c.2.val)) := by
  obtain ⟨v, _, i, hl⟩ := copy_point R' ϱ d hb D c h
  exact ⟨_, Gx_link_dn_edge R a d D v i hl⟩

theorem copy_used₀ (c : InstE ϱ d hb) (h : (GyB R' ϱ a d hb D).EdgeUsed (.inl (.inl c))) (hu) (h') :
    (GyB R' ϱ a₀ d₀ hb₀ D₀).EdgeUsed
      (.inl (.inl ⟨c.1, emapD R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ c.2.val hu, h'⟩)) := by
  obtain ⟨v, hv, i, hl⟩ := copy_point R' ϱ d hb D c h
  let i₀ : Fin (sig.ar (d₀.ctrl (dmap R hsite hinj d d₀ D D₀ ψ hψ v))) :=
    Fin.cast (congrArg sig.ar (dmap_ctrl R hsite hinj d d₀ D D₀ ψ hψ v).symm) i
  have hl₀ := dlink_corr R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ v i i₀ rfl hl hu
  exact ⟨_, GyB_link_in_edge R' ϱ a₀ d₀ hb₀ D₀ ((dmap_root R hsite hinj d d₀ D D₀ ψ hψ v).trans hv) i₀ hl₀⟩

variable (rport : R.V) (iport : Fin (sig.ar (R.ctl rport)))

include rport iport in
/-- A context edge the reactum uses, the redex uses. -/
theorem gx_usedB (e : D.E) (h : (GyB R' ϱ a d hb D).EdgeUsed (.inr e)) :
    (Gx R a d D).EdgeUsed (.inr e) := by
  obtain ⟨p, hp⟩ := h
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (⟨j, v, hv⟩ | r | z) | y
    · cases hl : d.link (.inr ⟨v, i⟩) with
      | inl e' =>
          have h' := (GyB_link_in_edge R' ϱ a d hb D hv i hl).symm.trans hp
          cases h'
      | inr x =>
          replace hp := (GyB_link_in_name R' ϱ a d hb D hv i hl).symm.trans hp
          refine ⟨.inr ⟨dN R a d D v, i⟩, (Gx_link_dn R a d D v i hl).trans ?_⟩
          rw [liftE1_inl_inr _ hp]; rfl
    · replace hp := (GyB_link_rn R' ϱ a d hb D r i).symm.trans hp
      refine ⟨.inr ⟨rN R a d D rport, iport⟩, (Gx_link_rn R a d D rport iport).trans ?_⟩
      rw [liftE1_inl_inr _ hp]; rfl
    · exact z.elim
    · replace hp := (GyB_link_cn R' ϱ a d hb D y i).symm.trans hp
      refine ⟨.inr ⟨cN R a d D y, i⟩, (Gx_link_cn R a d D y i).trans ?_⟩
      rw [liftE1_inl_inr _ hp]; rfl

include rport iport in
/-- …and its image the other reactum uses. -/
theorem gy₀_usedB (e : D.E) (hu : (Gx R a d D).EdgeUsed (.inr e))
    (h : (GyB R' ϱ a d hb D).EdgeUsed (.inr e)) :
    (GyB R' ϱ a₀ d₀ hb₀ D₀).EdgeUsed (.inr (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)) := by
  obtain ⟨p, hp⟩ := h
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (⟨j, v, hv⟩ | r | z) | y
    · cases hl : d.link (.inr ⟨v, i⟩) with
      | inl e' =>
          have h' := (GyB_link_in_edge R' ϱ a d hb D hv i hl).symm.trans hp
          cases h'
      | inr x =>
          replace hp := (GyB_link_in_name R' ϱ a d hb D hv i hl).symm.trans hp
          let i₀ : Fin (sig.ar (d₀.ctrl (dmap R hsite hinj d d₀ D D₀ ψ hψ v))) :=
            Fin.cast (congrArg sig.ar (dmap_ctrl R hsite hinj d d₀ D D₀ ψ hψ v).symm) i
          obtain ⟨x₀, hx₀, _, hc⟩ := corr_dB R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ v i i₀ rfl hl
          obtain ⟨_, h₀⟩ := hc e (liftE1_inl_inr _ hp)
          refine ⟨.inr ⟨iNB R' ϱ a₀ d₀ hb₀ D₀ ⟨j, dmap R hsite hinj d d₀ D D₀ ψ hψ v,
            (dmap_root R hsite hinj d d₀ D D₀ ψ hψ v).trans hv⟩, i₀⟩, ?_⟩
          exact (GyB_link_in_name R' ϱ a₀ d₀ hb₀ D₀ _ i₀ hx₀).trans (by rw [h₀]; rfl)
    · replace hp := (GyB_link_rn R' ϱ a d hb D r i).symm.trans hp
      obtain ⟨_, h₀⟩ := (corr_rB R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ rport iport).2 e
        (liftE1_inl_inr _ hp)
      refine ⟨.inr ⟨rNB R' ϱ a₀ d₀ hb₀ D₀ r, i⟩, ?_⟩
      exact (GyB_link_rn R' ϱ a₀ d₀ hb₀ D₀ r i).trans (by rw [h₀]; rfl)
    · exact z.elim
    · replace hp := (GyB_link_cn R' ϱ a d hb D y i).symm.trans hp
      let i₀ : Fin (sig.ar (D₀.ctrl (cmap R hsite d d₀ D D₀ ψ hψ y))) :=
        Fin.cast (congrArg sig.ar (cmap_ctrl R hsite d d₀ D D₀ ψ hψ y).symm) i
      obtain ⟨_, h₀⟩ := (corr_cB R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ y i i₀ rfl).2 e
        (liftE1_inl_inr _ hp)
      refine ⟨.inr ⟨cNB R' ϱ a₀ d₀ hb₀ D₀ (cmap R hsite d d₀ D D₀ ψ hψ y), i₀⟩, ?_⟩
      exact (GyB_link_cn R' ϱ a₀ d₀ hb₀ D₀ _ i₀).trans (by rw [h₀]; rfl)

/-- **The reactum's used edges, carried across**: a copy of a parameter
    edge to the same copy of its image, a context edge to its image. -/
noncomputable def occEdgeB : (GyB R' ϱ a d hb D).Used → (GyB R' ϱ a₀ d₀ hb₀ D₀).Used
  | ⟨.inl (.inl c), hu⟩ =>
      ⟨.inl (.inl ⟨c.1, emapD R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ c.2.val
          (copy_gx_used R R' ϱ d hb D c hu),
          (emapD_reg R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ _ _).trans c.2.property⟩),
        copy_used₀ R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ c hu _ _⟩
  | ⟨.inl (.inr z), _⟩ => False.elim (by rcases z with z | z <;> exact z.elim)
  | ⟨.inr e, hu⟩ =>
      ⟨.inr (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e (gx_usedB R R' ϱ d hb D rport iport e hu)),
        gy₀_usedB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rport iport e _ hu⟩

/-- **Links transfer** through the contexts. -/
theorem transferB {p : (Iface.origin : Iface Nat).names.Elt ⊕ Port sig (GyB R' ϱ a d hb D).V (GyB R' ϱ a d hb D).ctrl}
    {q : (Iface.origin : Iface Nat).names.Elt ⊕ Port sig (GyB R' ϱ a₀ d₀ hb₀ D₀).V (GyB R' ϱ a₀ d₀ hb₀ D₀).ctrl}
    {ζ : (ruleFace a X').names.Elt ⊕ Port sig D.V D.ctrl}
    {ζ₀ : (ruleFace a₀ X₀').names.Elt ⊕ Port sig D₀.V D₀.ctrl}
    (hp : (GyB R' ϱ a d hb D).link p = LinkGraph.liftE1 D.toLink (D.link ζ))
    (hq : (GyB R' ϱ a₀ d₀ hb₀ D₀).link q = LinkGraph.liftE1 D₀.toLink (D₀.link ζ₀))
    (hc : (∀ z, D.link ζ = .inr z → D₀.link ζ₀ = .inr (κ.nameTo z)) ∧
      (∀ e, D.link ζ = .inl e → ∃ hu, D₀.link ζ₀ = .inl (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu))) :
    (GyB R' ϱ a₀ d₀ hb₀ D₀).lean.link q =
      mapLinkI κ (occEdgeB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rport iport)
        ((GyB R' ϱ a d hb D).lean.link p) := by
  cases hl : D.link ζ with
  | inr z =>
      have h1 : (GyB R' ϱ a d hb D).link p = .inr z := hp.trans (by rw [hl]; rfl)
      have h2 : (GyB R' ϱ a₀ d₀ hb₀ D₀).link q = .inr (κ.nameTo z) :=
        hq.trans (by rw [hc.1 z hl]; rfl)
      exact ((GyB R' ϱ a₀ d₀ hb₀ D₀).lean_link_of_inr h2).trans
        (congrArg (mapLinkI κ (occEdgeB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rport iport))
          ((GyB R' ϱ a d hb D).lean_link_of_inr h1)).symm
  | inl e =>
      obtain ⟨hu, h0⟩ := hc.2 e hl
      have h1 : (GyB R' ϱ a d hb D).link p = .inl (.inr e) := hp.trans (by rw [hl]; rfl)
      have h2 : (GyB R' ϱ a₀ d₀ hb₀ D₀).link q =
          .inl (.inr (emapC R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e hu)) :=
        hq.trans (by rw [h0]; rfl)
      exact ((GyB R' ϱ a₀ d₀ hb₀ D₀).lean_link_of_inl h2).trans
        (congrArg (mapLinkI κ (occEdgeB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rport iport))
          ((GyB R' ϱ a d hb D).lean_link_of_inl h1)).symm

variable (rtop : R.V) (htop : R.up rtop = none)

include htop in
theorem top_corrB :
    (topOf a₀ D₀ : Parent (GyB R' ϱ a₀ d₀ hb₀ D₀).V K₀.width) =
      mapParentI κ (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ)
        (topOf a D : Parent (GyB R' ϱ a d hb D).V K.width) := by
  cases h : D.prnt (.inl ⟨0, Nat.one_pos⟩) with
  | inl y =>
      show PlaceGraph.liftR _ (D₀.prnt _) = mapParentI κ _ (PlaceGraph.liftR _ (D.prnt _))
      rw [h, site_node R hsite d d₀ D D₀ ψ hψ htop h]
      rfl
  | inr k =>
      show PlaceGraph.liftR _ (D₀.prnt _) = mapParentI κ _ (PlaceGraph.liftR _ (D.prnt _))
      rw [h, site_root R d d₀ D D₀ ψ hψ htop h]
      rfl

include hsite hinj hψ rport iport rtop htop in
/-- **Occurrence determinacy, bound edges copied**: the reactums of two
    equivalent rule instances, the equivalence fixing the rule's nodes,
    are equivalent. -/
noncomputable def occEquivB :
    SupportEquivI ι κ (GyB R' ϱ a d hb D).lean (GyB R' ϱ a₀ d₀ hb₀ D₀).lean where
  nodeTo := occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ
  nodeFrom := occToB R hsite hinj R' ϱ d₀ hb₀ d hb D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ)
  edgeTo := occEdgeB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rport iport
  edgeFrom := occEdgeB R hsite hinj R' ϱ d₀ hb₀ d hb D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ) rport iport
  node_left := fun
    | .inl (.inl ⟨j, v, hv⟩) => congrArg (fun z => (Sum.inl (Sum.inl z) : (GyB R' ϱ a d hb D).V))
        (instV_eq ϱ d _ _ (dmap_inv R hsite hinj d d₀ D D₀ ψ hψ v))
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
    | .inr y => congrArg Sum.inr (cmap_inv R hsite d d₀ D D₀ ψ hψ y)
  node_right := fun
    | .inl (.inl ⟨j, v, hv⟩) => congrArg (fun z => (Sum.inl (Sum.inl z) : (GyB R' ϱ a₀ d₀ hb₀ D₀).V))
        (instV_eq ϱ d₀ _ _ (dmap_inv R hsite hinj d₀ d D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ) v))
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
    | .inr y => congrArg Sum.inr (cmap_inv R hsite d₀ d D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ) y)
  edge_left := fun
    | ⟨.inl (.inl ⟨j, e, h⟩), _⟩ => Subtype.ext (congrArg (fun z => (Sum.inl (Sum.inl z) : (GyB R' ϱ a d hb D).E))
        (instE_eq ϱ d hb _ _ (emapD_inv R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e _ _)))
    | ⟨.inl (.inr z), _⟩ => by rcases z with z | z <;> exact z.elim
    | ⟨.inr e, _⟩ => Subtype.ext (congrArg Sum.inr (emapC_inv R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ e _ _))
  edge_right := fun
    | ⟨.inl (.inl ⟨j, e, h⟩), _⟩ => Subtype.ext (congrArg (fun z => (Sum.inl (Sum.inl z) : (GyB R' ϱ a₀ d₀ hb₀ D₀).E))
        (instE_eq ϱ d₀ hb₀ _ _ (emapD_inv R hsite hinj d₀ hb₀ d hb D₀ D ψ.symm
          (hψ_symm R d d₀ D D₀ ψ hψ) e _ _)))
    | ⟨.inl (.inr z), _⟩ => by rcases z with z | z <;> exact z.elim
    | ⟨.inr e, _⟩ => Subtype.ext (congrArg Sum.inr (emapC_inv R hsite hinj d₀ hb₀ d hb D₀ D ψ.symm
        (hψ_symm R d d₀ D D₀ ψ hψ) e _ _))
  ctrl_eq := fun
    | .inl (.inl ⟨_, v, _⟩) => dmap_ctrl R hsite hinj d d₀ D D₀ ψ hψ v
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
    | .inr y => cmap_ctrl R hsite d d₀ D D₀ ψ hψ y
  prnt_eq := by
    intro w
    rcases w with s | x
    · exact s.elim0
    · show (GyB R' ϱ a₀ d₀ hb₀ D₀).prnt (.inr (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ x)) =
        mapParentI κ (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ) ((GyB R' ϱ a d hb D).prnt (.inr x))
      rcases x with (⟨j, v, hv⟩ | r | z) | y
      · have hv₀ := (dmap_root R hsite hinj d d₀ D D₀ ψ hψ v).trans hv
        cases h : d.prnt (.inr v) with
        | inl u =>
            exact (GyB_prnt_in_node R' ϱ a₀ d₀ hb₀ D₀ hv₀
              (dmap_prnt_node R hsite hinj d d₀ D D₀ ψ hψ h)).trans
              (congrArg (mapParentI κ (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ))
                (GyB_prnt_in_node R' ϱ a d hb D hv h)).symm
        | inr k =>
            cases hs : R'.site j with
            | some r' =>
                exact (GyB_prnt_in_top_some R' ϱ a₀ d₀ hb₀ D₀ hv₀
                  (dmap_prnt_top R hsite hinj d d₀ D D₀ ψ hψ h) hs).trans
                  (congrArg (mapParentI κ (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ))
                    (GyB_prnt_in_top_some R' ϱ a d hb D hv h hs)).symm
            | none =>
                exact (GyB_prnt_in_top_none R' ϱ a₀ d₀ hb₀ D₀ hv₀
                  (dmap_prnt_top R hsite hinj d d₀ D D₀ ψ hψ h) hs).trans
                  ((top_corrB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rtop htop).trans
                  (congrArg (mapParentI κ (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ))
                    (GyB_prnt_in_top_none R' ϱ a d hb D hv h hs)).symm)
      · cases hr : R'.up r with
        | some u =>
            exact (GyB_prnt_rn_some R' ϱ a₀ d₀ hb₀ D₀ hr).trans
              (congrArg (mapParentI κ (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ))
                (GyB_prnt_rn_some R' ϱ a d hb D hr)).symm
        | none =>
            exact (GyB_prnt_rn_none R' ϱ a₀ d₀ hb₀ D₀ hr).trans
              ((top_corrB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rtop htop).trans
              (congrArg (mapParentI κ (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ))
                (GyB_prnt_rn_none R' ϱ a d hb D hr)).symm)
      · exact z.elim
      · cases h : D.prnt (.inr y) with
        | inl y₁ =>
            exact ((GyB_prnt_cn R' ϱ a₀ d₀ hb₀ D₀ _).trans (congrArg (PlaceGraph.liftR _)
              (cmap_prnt_node R hsite d d₀ D D₀ ψ hψ h))).trans
              (congrArg (mapParentI κ (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ))
                ((GyB_prnt_cn R' ϱ a d hb D y).trans (congrArg (PlaceGraph.liftR _) h))).symm
        | inr k =>
            exact ((GyB_prnt_cn R' ϱ a₀ d₀ hb₀ D₀ _).trans (congrArg (PlaceGraph.liftR _)
              (cmap_prnt_root R hsite d d₀ D D₀ ψ hψ h))).trans
              (congrArg (mapParentI κ (occToB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ))
                ((GyB_prnt_cn R' ϱ a d hb D y).trans (congrArg (PlaceGraph.liftR _) h))).symm
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port w w' hww i i' hii =>
        subst hww
        rcases w with (⟨j, v, hv⟩ | r | z) | y
        · cases hl : d.link (.inr ⟨v, i⟩) with
          | inr x =>
              obtain ⟨x₀, hx₀, hc⟩ := corr_dB R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ v i i' hii hl
              exact transferB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rport iport
                (GyB_link_in_name R' ϱ a d hb D hv i hl)
                (GyB_link_in_name R' ϱ a₀ d₀ hb₀ D₀ _ i' hx₀) hc
          | inl e =>
              have hu : (Gx R a d D).EdgeUsed (.inl (.inl e)) := ⟨_, Gx_link_dn_edge R a d D v i hl⟩
              have hl₀ := dlink_corr R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ v i i' hii hl hu
              have h1 := GyB_link_in_edge R' ϱ a d hb D hv i hl
              have h2 := GyB_link_in_edge R' ϱ a₀ d₀ hb₀ D₀
                ((dmap_root R hsite hinj d d₀ D D₀ ψ hψ v).trans hv) i' hl₀
              exact ((GyB R' ϱ a₀ d₀ hb₀ D₀).lean_link_of_inl h2).trans
                (congrArg (mapLinkI κ (occEdgeB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rport iport))
                  ((GyB R' ϱ a d hb D).lean_link_of_inl h1)).symm
        · exact transferB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rport iport
            (GyB_link_rn R' ϱ a d hb D r i) (GyB_link_rn R' ϱ a₀ d₀ hb₀ D₀ r i')
            (corr_rB R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ rport iport)
        · exact z.elim
        · exact transferB R hsite hinj R' ϱ d hb d₀ hb₀ D D₀ ψ hψ rport iport
            (GyB_link_cn R' ϱ a d hb D y i) (GyB_link_cn R' ϱ a₀ d₀ hb₀ D₀ _ i')
            (corr_cB R hsite hinj d hb d₀ hb₀ D D₀ ψ hψ y i i' hii)

end OccB

end Bigraph.CCSFull

/-! ## Axiom bounds -/

