/-
  **Occurrence determinacy for rules that pass names** (the π-calculus plan,
  round 5).  As in `Bigraph/CCSBindComplete.lean`: two instances of a
  name-passing rule in context, equivalent by a map that fixes the rule's
  nodes, have equivalent reactums.  The nodes are told apart exactly as
  there; the edges and links are new in three ways:

  * the redex has edges of its own; each is reached by a port of the rule
    (`hre`), so the equivalence sends it to itself, and the reactum's own
    edges are carried as themselves;
  * a parameter port linked to an inner name of the rule reaches a rule
    edge (`hinE`), different inner names different edges (`hinI`), so the
    corresponding port of the other instance is linked to the same inner
    name; in the reactum both are renamed alike (`η`) and reach the same
    link of the reactum;
  * the rule's outer names are slots, each reached by a port of the rule
    (`hrt`), so the contexts' links of corresponding slots correspond.
-/
import Bigraph.Shapes.Canon
import Bigraph.Shapes.NameRules

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

variable {C : Type} {S : Sig C} [NoAtomic S] [Binder S]

/-! ## An occurrence of a name-passing rule, bundled -/

/-- **The data of a ground rule instance in context**: the rule's outer
    names, its inner names and the reactum's, the parameter's global names,
    a binding-discrete parameter and a context. -/
structure OccN {m k l : Nat} (R : RShape S m k l) (l' : Nat) where
  nm : Fin k → Nat
  zn : Fin l → Nat
  hz : ∀ s t, zn s = zn t → s = t
  zn' : Fin l' → Nat
  hz' : ∀ s t, zn' s = zn' t → s = t
  X : NameSet Nat
  hX : ∀ s, zn s ∉ X.names
  hX' : ∀ s, zn' s ∉ X.names
  d : Bg S Iface.origin ⟨m, NameSet.union (innN zn hz) X⟩
  hb : BDiscrete ob d
  K : Iface Nat
  D : Bg S (nFace nm X) K

omit [Binder S] in
/-- The link of an inner name of the rule, beside the identity. -/
theorem ruleBgN_link_inner {m k l : Nat} (R : RShape S m k l) (nm : Fin k → Nat) (zn : Fin l → Nat)
    (hz : ∀ s t, zn s = zn t → s = t) (X : NameSet Nat) (hX : ∀ s, zn s ∉ X.names) (s : Fin l)
    (hn : zn s ∈ (NameSet.union (innN zn hz) X).names) :
    (ruleBgN R nm zn hz X hX).link (.inl ⟨zn s, hn⟩) =
      liftPL (J₂ := (Iface.ofNames X : Iface Nat)) (E₂ := Empty) (R.slotLink nm (R.inner s)) := by
  have hin : zn s ∈ (innN zn hz).names := (mem_innN (hinj := hz)).mpr ⟨s, rfl⟩
  rw [par_link_inl_pos (R.bg nm zn hz) (id' S (Iface.ofNames X)) (innITO R nm zn hz X hX)
    ⟨zn s, hn⟩ hin, RShape.bg_link_inner R nm zn hz s hin]
  rfl

theorem renN_eq_none {l l' m' : Nat} {zn : Fin l → Nat} (zn' : Fin l' → Nat)
    (η : Fin m' → Fin l → Fin l') (j : Fin m') {n : Nat} (h : slotOf zn n = none) :
    renN zn zn' η j n = n := by
  unfold renN; rw [h]

theorem renN_eq_some {l l' m' : Nat} {zn : Fin l → Nat} (zn' : Fin l' → Nat)
    (η : Fin m' → Fin l → Fin l') (j : Fin m') {n : Nat} {s : Fin l} (h : slotOf zn n = some s) :
    renN zn zn' η j n = zn' (η j s) := by
  unfold renN; rw [h]

theorem slotOf_none_of_not_mem {l : Nat} {zn : Fin l → Nat} {hz : ∀ s t, zn s = zn t → s = t}
    {n : Nat} (h : n ∉ (innN zn hz).names) : slotOf zn n = none := by
  cases hs : slotOf zn n with
  | none => rfl
  | some s => exact absurd ((mem_innN (hinj := hz)).mpr ⟨s, slotOf_some hs⟩) h

namespace OccN

variable {m k l l' : Nat} {R : RShape S m k l} (o : OccN R l')

/-- The context's link of a global name of the parameter. -/
def xName (x : o.X.Elt) : (nFace o.nm o.X).names.Elt :=
  ⟨x.val, NameSet.mem_union_right x.property⟩

/-- …and of a slot of the rule. -/
def sName (t : Fin k) : (nFace o.nm o.X).names.Elt :=
  ⟨o.nm t, NameSet.mem_union_left (slot_mem_outN o.nm t)⟩

/-- `D ◦ (R ∥ id_X) ◦ d`. -/
abbrev Gx : Bg S Iface.origin o.K := comp o.D (comp (ruleBgN R o.nm o.zn o.hz o.X o.hX) o.d)

abbrev dN (v : o.d.V) : o.Gx.V := .inl (.inl v)
abbrev rN (r : R.V) : o.Gx.V := .inl (.inr (.inl r))
abbrev cN (y : o.D.V) : o.Gx.V := .inr y

/-- Where the context puts its site, as a parent in a composite. -/
abbrev topOf {W : Type} : Parent (W ⊕ o.D.V) o.K.width :=
  PlaceGraph.liftR W (o.D.prnt (.inl ⟨0, Nat.one_pos⟩))

/-- A global name of the parameter, not an inner name of the rule. -/
def gName (y : (NameSet.union (innN o.zn o.hz) o.X).Elt) (hy : y.val ∉ (innN o.zn o.hz).names) :
    o.X.Elt :=
  ⟨y.val, NameSet.mem_right_of_not_left y.property hy⟩

/-! ### Places of the redex instance -/

theorem Gx_prnt_dn {v u : o.d.V} (h : o.d.prnt (.inr v) = .inl u) :
    o.Gx.prnt (.inr (o.dN v)) = .inl (o.dN u) := by
  show PlaceGraph.liftL o.D.toPlace (PlaceGraph.liftL (ruleBgN R o.nm o.zn o.hz o.X o.hX).toPlace
    (o.d.prnt (.inr v))) = _
  rw [h]; rfl

theorem Gx_prnt_dt {v : o.d.V} {j : Fin m} {r : R.V} (h : o.d.prnt (.inr v) = .inr j)
    (hs : R.site j = some r) : o.Gx.prnt (.inr (o.dN v)) = .inl (o.rN r) := by
  show PlaceGraph.liftL o.D.toPlace (PlaceGraph.liftL (ruleBgN R o.nm o.zn o.hz o.X o.hX).toPlace
    (o.d.prnt (.inr v))) = _
  rw [h]
  show PlaceGraph.liftL o.D.toPlace
    (PlaceGraph.liftR _ ((ruleBgN R o.nm o.zn o.hz o.X o.hX).prnt (.inl j))) = _
  rw [ruleBgN_site R o.nm o.zn o.hz o.X o.hX j, RShape.bg_site_some R o.nm o.zn o.hz hs]
  rfl

theorem Gx_prnt_rn_some {r u : R.V} (h : R.up r = some u) :
    o.Gx.prnt (.inr (o.rN r)) = .inl (o.rN u) := by
  show PlaceGraph.liftL o.D.toPlace (PlaceGraph.liftR _
    (PlaceGraph.liftT0 0 ((R.bg o.nm o.zn o.hz).prnt (.inr r)))) = _
  rw [RShape.bg_up_some R o.nm o.zn o.hz h]
  rfl

theorem Gx_prnt_rn_none {r : R.V} (h : R.up r = none) :
    o.Gx.prnt (.inr (o.rN r)) = o.topOf := by
  show PlaceGraph.liftL o.D.toPlace (PlaceGraph.liftR _
    (PlaceGraph.liftT0 0 ((R.bg o.nm o.zn o.hz).prnt (.inr r)))) = _
  rw [RShape.bg_up_none R o.nm o.zn o.hz h]
  rfl

theorem Gx_prnt_cn (y : o.D.V) :
    o.Gx.prnt (.inr (o.cN y)) = PlaceGraph.liftR _ (o.D.prnt (.inr y)) := rfl

/-! ### Links of the redex instance -/

theorem Gx_link_dn_edge (v : o.d.V) (i : Fin (S.ar (o.d.ctrl v))) {e : o.d.E}
    (h : o.d.link (.inr ⟨v, i⟩) = .inl e) :
    o.Gx.link (.inr ⟨o.dN v, i⟩) = .inl (.inl (.inl e)) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE0 (ruleBgN R o.nm o.zn o.hz o.X o.hX).toLink
    (o.d.link (.inr ⟨v, i⟩))) = _
  rw [h]
  rfl

theorem Gx_link_dn_name (v : o.d.V) (i : Fin (S.ar (o.d.ctrl v)))
    {y : (NameSet.union (innN o.zn o.hz) o.X).Elt} (h : o.d.link (.inr ⟨v, i⟩) = .inr y)
    (hy : y.val ∉ (innN o.zn o.hz).names) :
    o.Gx.link (.inr ⟨o.dN v, i⟩) =
      LinkGraph.liftE1 o.D.toLink (o.D.link (.inl (o.xName (o.gName y hy)))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE0 (ruleBgN R o.nm o.zn o.hz o.X o.hX).toLink
    (o.d.link (.inr ⟨v, i⟩))) = _
  rw [h]
  have e := par_link_inl_neg (R.bg o.nm o.zn o.hz) (id' S (Iface.ofNames o.X))
    (innITO R o.nm o.zn o.hz o.X o.hX) y hy
  exact (congrArg (fun z => LinkGraph.liftE0
    (E₀ := o.d.E ⊕ (ruleBgN R o.nm o.zn o.hz o.X o.hX).E) o.D.toLink
    (LinkGraph.liftE1 (ruleBgN R o.nm o.zn o.hz o.X o.hX).toLink z)) e)

theorem Gx_link_dn_inner_edge (v : o.d.V) (i : Fin (S.ar (o.d.ctrl v)))
    {y : (NameSet.union (innN o.zn o.hz) o.X).Elt} (h : o.d.link (.inr ⟨v, i⟩) = .inr y)
    {s : Fin l} (hs : y.val = o.zn s) {e : R.E} (hin : R.inner s = .inl e) :
    o.Gx.link (.inr ⟨o.dN v, i⟩) = .inl (.inl (.inr (.inl e))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE0 (ruleBgN R o.nm o.zn o.hz o.X o.hX).toLink
    (o.d.link (.inr ⟨v, i⟩))) = _
  rw [h]
  obtain ⟨y, hy⟩ := y
  simp only at hs
  subst hs
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE1 (ruleBgN R o.nm o.zn o.hz o.X o.hX).toLink
    ((ruleBgN R o.nm o.zn o.hz o.X o.hX).link (.inl ⟨o.zn s, hy⟩))) = _
  rw [ruleBgN_link_inner R o.nm o.zn o.hz o.X o.hX s hy, hin]
  rfl

theorem Gx_link_dn_inner_slot (v : o.d.V) (i : Fin (S.ar (o.d.ctrl v)))
    {y : (NameSet.union (innN o.zn o.hz) o.X).Elt} (h : o.d.link (.inr ⟨v, i⟩) = .inr y)
    {s : Fin l} (hs : y.val = o.zn s) {t : Fin k} (hin : R.inner s = .inr t) :
    o.Gx.link (.inr ⟨o.dN v, i⟩) = LinkGraph.liftE1 o.D.toLink (o.D.link (.inl (o.sName t))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE0 (ruleBgN R o.nm o.zn o.hz o.X o.hX).toLink
    (o.d.link (.inr ⟨v, i⟩))) = _
  rw [h]
  obtain ⟨y, hy⟩ := y
  simp only at hs
  subst hs
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE1 (ruleBgN R o.nm o.zn o.hz o.X o.hX).toLink
    ((ruleBgN R o.nm o.zn o.hz o.X o.hX).link (.inl ⟨o.zn s, hy⟩))) = _
  rw [ruleBgN_link_inner R o.nm o.zn o.hz o.X o.hX s hy, hin]
  rfl

theorem Gx_link_rn_edge (r : R.V) (i : Fin (S.ar (R.ctl r))) {e : R.E}
    (h : R.port r i = .inl e) : o.Gx.link (.inr ⟨o.rN r, i⟩) = .inl (.inl (.inr (.inl e))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE1 (ruleBgN R o.nm o.zn o.hz o.X o.hX).toLink
    (liftPL (J₂ := (Iface.ofNames o.X : Iface Nat)) (E₂ := Empty) (R.slotLink o.nm (R.port r i)))) = _
  rw [h]
  rfl

theorem Gx_link_rn_slot (r : R.V) (i : Fin (S.ar (R.ctl r))) {t : Fin k}
    (h : R.port r i = .inr t) :
    o.Gx.link (.inr ⟨o.rN r, i⟩) = LinkGraph.liftE1 o.D.toLink (o.D.link (.inl (o.sName t))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE1 (ruleBgN R o.nm o.zn o.hz o.X o.hX).toLink
    (liftPL (J₂ := (Iface.ofNames o.X : Iface Nat)) (E₂ := Empty) (R.slotLink o.nm (R.port r i)))) = _
  rw [h]
  rfl

theorem Gx_link_cn (y : o.D.V) (i : Fin (S.ar (o.D.ctrl y))) :
    o.Gx.link (.inr ⟨o.cN y, i⟩) = LinkGraph.liftE1 o.D.toLink (o.D.link (.inr ⟨y, i⟩)) := rfl

/-! ### The reactum instance -/

section Reactum

variable {m' : Nat} (R' : RShape S m' k l') (ϱ : Fin m' → Fin m) (η : Fin m' → Fin l → Fin l')

/-- The instance's renaming of the parameter's names. -/
def rnF (j : Fin m') (y : (NameSet.union (innN o.zn o.hz) o.X).Elt) :
    (NameSet.union (innN o.zn' o.hz') o.X).Elt :=
  ⟨renN o.zn o.zn' η j y.val, renN_mem o.zn o.hz o.zn' o.hz' η o.X j y.val y.property⟩

/-- `D ◦ (R′ ∥ id_X) ◦ η(d)`. -/
noncomputable abbrev Gy : Bg S Iface.origin o.K :=
  comp o.D (comp (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX') (instR ϱ o.d o.hb (o.rnF η)))

noncomputable abbrev iN (x : InstV ϱ o.d) : (o.Gy R' ϱ η).V := .inl (.inl x)
noncomputable abbrev rN' (r : R'.V) : (o.Gy R' ϱ η).V := .inl (.inr (.inl r))
noncomputable abbrev cN' (y : o.D.V) : (o.Gy R' ϱ η).V := .inr y

theorem Gy_prnt_in_node {j : Fin m'} {v u : o.d.V} (hv : o.d.root v = ϱ j)
    (h : o.d.prnt (.inr v) = .inl u) :
    (o.Gy R' ϱ η).prnt (.inr (o.iN R' ϱ η ⟨j, v, hv⟩)) =
      .inl (o.iN R' ϱ η ⟨j, u, (o.d.root_parent h).trans hv⟩) := by
  show PlaceGraph.liftL o.D.toPlace (PlaceGraph.liftL
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toPlace
    ((instR ϱ o.d o.hb (o.rnF η)).prnt (.inr ⟨j, v, hv⟩))) = _
  rw [instR_prnt_node ϱ o.d o.hb (o.rnF η) hv h]
  rfl

theorem Gy_prnt_in_top_some {j : Fin m'} {v : o.d.V} (hv : o.d.root v = ϱ j) {r₀ : Fin m}
    {r : R'.V} (h : o.d.prnt (.inr v) = .inr r₀) (hs : R'.site j = some r) :
    (o.Gy R' ϱ η).prnt (.inr (o.iN R' ϱ η ⟨j, v, hv⟩)) = .inl (o.rN' R' ϱ η r) := by
  show PlaceGraph.liftL o.D.toPlace (PlaceGraph.liftL
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toPlace
    ((instR ϱ o.d o.hb (o.rnF η)).prnt (.inr ⟨j, v, hv⟩))) = _
  rw [instR_prnt_top ϱ o.d o.hb (o.rnF η) hv h]
  show PlaceGraph.liftL o.D.toPlace
    (PlaceGraph.liftR _ ((ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').prnt (.inl j))) = _
  rw [ruleBgN_site R' o.nm o.zn' o.hz' o.X o.hX' j, RShape.bg_site_some R' o.nm o.zn' o.hz' hs]
  rfl

theorem Gy_prnt_in_top_none {j : Fin m'} {v : o.d.V} (hv : o.d.root v = ϱ j) {r₀ : Fin m}
    (h : o.d.prnt (.inr v) = .inr r₀) (hs : R'.site j = none) :
    (o.Gy R' ϱ η).prnt (.inr (o.iN R' ϱ η ⟨j, v, hv⟩)) = o.topOf := by
  show PlaceGraph.liftL o.D.toPlace (PlaceGraph.liftL
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toPlace
    ((instR ϱ o.d o.hb (o.rnF η)).prnt (.inr ⟨j, v, hv⟩))) = _
  rw [instR_prnt_top ϱ o.d o.hb (o.rnF η) hv h]
  show PlaceGraph.liftL o.D.toPlace
    (PlaceGraph.liftR _ ((ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').prnt (.inl j))) = _
  rw [ruleBgN_site R' o.nm o.zn' o.hz' o.X o.hX' j, RShape.bg_site_none R' o.nm o.zn' o.hz' hs]
  rfl

theorem Gy_prnt_rn_some {r u : R'.V} (h : R'.up r = some u) :
    (o.Gy R' ϱ η).prnt (.inr (o.rN' R' ϱ η r)) = .inl (o.rN' R' ϱ η u) := by
  show PlaceGraph.liftL o.D.toPlace (PlaceGraph.liftR _
    (PlaceGraph.liftT0 0 ((R'.bg o.nm o.zn' o.hz').prnt (.inr r)))) = _
  rw [RShape.bg_up_some R' o.nm o.zn' o.hz' h]
  rfl

theorem Gy_prnt_rn_none {r : R'.V} (h : R'.up r = none) :
    (o.Gy R' ϱ η).prnt (.inr (o.rN' R' ϱ η r)) = o.topOf := by
  show PlaceGraph.liftL o.D.toPlace (PlaceGraph.liftR _
    (PlaceGraph.liftT0 0 ((R'.bg o.nm o.zn' o.hz').prnt (.inr r)))) = _
  rw [RShape.bg_up_none R' o.nm o.zn' o.hz' h]
  rfl

theorem Gy_prnt_cn (y : o.D.V) :
    (o.Gy R' ϱ η).prnt (.inr (o.cN' R' ϱ η y)) = PlaceGraph.liftR _ (o.D.prnt (.inr y)) := rfl

theorem Gy_link_in_edge {j : Fin m'} {v : o.d.V} (hv : o.d.root v = ϱ j)
    (i : Fin (S.ar (o.d.ctrl v))) {e : o.d.E} (h : o.d.link (.inr ⟨v, i⟩) = .inl e) :
    (o.Gy R' ϱ η).link (.inr ⟨o.iN R' ϱ η ⟨j, v, hv⟩, i⟩) =
      .inl (.inl (.inl ⟨j, e, (o.hb.loc v i e h).symm.trans hv⟩)) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE0
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toLink
    ((instR ϱ o.d o.hb (o.rnF η)).link (.inr ⟨⟨j, v, hv⟩, i⟩))) = _
  rw [instR_link_edge ϱ o.d o.hb (o.rnF η) hv i h]
  rfl

theorem Gy_link_in_name {j : Fin m'} {v : o.d.V} (hv : o.d.root v = ϱ j)
    (i : Fin (S.ar (o.d.ctrl v))) {y : (NameSet.union (innN o.zn o.hz) o.X).Elt}
    (h : o.d.link (.inr ⟨v, i⟩) = .inr y) (hy : y.val ∉ (innN o.zn o.hz).names) :
    (o.Gy R' ϱ η).link (.inr ⟨o.iN R' ϱ η ⟨j, v, hv⟩, i⟩) =
      LinkGraph.liftE1 o.D.toLink (o.D.link (.inl (o.xName (o.gName y hy)))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE0
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toLink
    ((instR ϱ o.d o.hb (o.rnF η)).link (.inr ⟨⟨j, v, hv⟩, i⟩))) = _
  rw [instR_link_name ϱ o.d o.hb (o.rnF η) hv i h]
  have hX : y.val ∈ o.X.names := NameSet.mem_right_of_not_left y.property hy
  have hy' : y.val ∉ (innN o.zn' o.hz').names := fun hm => by
    obtain ⟨s, hs⟩ := (mem_innN (hinj := o.hz')).mp hm
    exact o.hX' s (hs ▸ hX)
  have hr : o.rnF η j y = ⟨y.val, NameSet.mem_union_right hX⟩ :=
    Subtype.ext (renN_eq_none o.zn' η j (slotOf_none_of_not_mem hy))
  rw [hr]
  have e := par_link_inl_neg (R'.bg o.nm o.zn' o.hz') (id' S (Iface.ofNames o.X))
    (innITO R' o.nm o.zn' o.hz' o.X o.hX') ⟨y.val, NameSet.mem_union_right hX⟩ hy'
  exact (congrArg (fun z => LinkGraph.liftE0
    (E₀ := InstE ϱ o.d o.hb ⊕ (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').E) o.D.toLink
    (LinkGraph.liftE1 (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toLink z)) e)

omit [NoAtomic S] in
theorem rnF_inner (j : Fin m') {y : (NameSet.union (innN o.zn o.hz) o.X).Elt} {s : Fin l}
    (hs : y.val = o.zn s) :
    o.rnF η j y = ⟨o.zn' (η j s), NameSet.mem_union_left ((mem_innN (hinj := o.hz')).mpr ⟨_, rfl⟩)⟩ :=
  Subtype.ext (show renN o.zn o.zn' η j y.val = _ by rw [hs]; exact renN_eq_some o.zn' η j (slotOf_self o.hz s))

theorem Gy_link_in_inner_edge {j : Fin m'} {v : o.d.V} (hv : o.d.root v = ϱ j)
    (i : Fin (S.ar (o.d.ctrl v))) {y : (NameSet.union (innN o.zn o.hz) o.X).Elt}
    (h : o.d.link (.inr ⟨v, i⟩) = .inr y) {s : Fin l} (hs : y.val = o.zn s) {e : R'.E}
    (hin : R'.inner (η j s) = .inl e) :
    (o.Gy R' ϱ η).link (.inr ⟨o.iN R' ϱ η ⟨j, v, hv⟩, i⟩) = .inl (.inl (.inr (.inl e))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE0
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toLink
    ((instR ϱ o.d o.hb (o.rnF η)).link (.inr ⟨⟨j, v, hv⟩, i⟩))) = _
  rw [instR_link_name ϱ o.d o.hb (o.rnF η) hv i h, o.rnF_inner η j hs]
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE1
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toLink
    ((ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').link (.inl ⟨o.zn' (η j s), _⟩))) = _
  rw [ruleBgN_link_inner R' o.nm o.zn' o.hz' o.X o.hX' (η j s), hin]
  rfl

theorem Gy_link_in_inner_slot {j : Fin m'} {v : o.d.V} (hv : o.d.root v = ϱ j)
    (i : Fin (S.ar (o.d.ctrl v))) {y : (NameSet.union (innN o.zn o.hz) o.X).Elt}
    (h : o.d.link (.inr ⟨v, i⟩) = .inr y) {s : Fin l} (hs : y.val = o.zn s) {t : Fin k}
    (hin : R'.inner (η j s) = .inr t) :
    (o.Gy R' ϱ η).link (.inr ⟨o.iN R' ϱ η ⟨j, v, hv⟩, i⟩) =
      LinkGraph.liftE1 o.D.toLink (o.D.link (.inl (o.sName t))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE0
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toLink
    ((instR ϱ o.d o.hb (o.rnF η)).link (.inr ⟨⟨j, v, hv⟩, i⟩))) = _
  rw [instR_link_name ϱ o.d o.hb (o.rnF η) hv i h, o.rnF_inner η j hs]
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE1
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toLink
    ((ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').link (.inl ⟨o.zn' (η j s), _⟩))) = _
  rw [ruleBgN_link_inner R' o.nm o.zn' o.hz' o.X o.hX' (η j s), hin]
  rfl

theorem Gy_link_rn_edge (r : R'.V) (i : Fin (S.ar (R'.ctl r))) {e : R'.E}
    (h : R'.port r i = .inl e) :
    (o.Gy R' ϱ η).link (.inr ⟨o.rN' R' ϱ η r, i⟩) = .inl (.inl (.inr (.inl e))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE1
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toLink
    (liftPL (J₂ := (Iface.ofNames o.X : Iface Nat)) (E₂ := Empty)
      (R'.slotLink o.nm (R'.port r i)))) = _
  rw [h]
  rfl

theorem Gy_link_rn_slot (r : R'.V) (i : Fin (S.ar (R'.ctl r))) {t : Fin k}
    (h : R'.port r i = .inr t) :
    (o.Gy R' ϱ η).link (.inr ⟨o.rN' R' ϱ η r, i⟩) =
      LinkGraph.liftE1 o.D.toLink (o.D.link (.inl (o.sName t))) := by
  show LinkGraph.liftE0 o.D.toLink (LinkGraph.liftE1
    (ruleBgN R' o.nm o.zn' o.hz' o.X o.hX').toLink
    (liftPL (J₂ := (Iface.ofNames o.X : Iface Nat)) (E₂ := Empty)
      (R'.slotLink o.nm (R'.port r i)))) = _
  rw [h]
  rfl

theorem Gy_link_cn (y : o.D.V) (i : Fin (S.ar (o.D.ctrl y))) :
    (o.Gy R' ϱ η).link (.inr ⟨o.cN' R' ϱ η y, i⟩) =
      LinkGraph.liftE1 o.D.toLink (o.D.link (.inr ⟨y, i⟩)) := rfl

end Reactum

end OccN

/-! ## Occurrence determinacy: telling the nodes apart -/

section ClassifyN

variable {m k l l' : Nat} (R : RShape S m k l) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  (o o₀ : OccN R l') {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso o.K o₀.K} (ψ : SupportEquivI ι κ o.Gx.lean o₀.Gx.lean)
  (hψ : ∀ r, ψ.nodeTo (o.rN r) = o₀.rN r)

theorem ψ_prntN (x : (o.Gx).V) :
    (o₀.Gx).prnt (.inr (ψ.nodeTo x)) = mapParentI κ ψ.nodeTo ((o.Gx).prnt (.inr x)) :=
  ψ.prnt_eq (.inr x)

include hψ in
theorem ψ_not_rNN {x : (o.Gx).V} {r : R.V} (h : ψ.nodeTo x = o₀.rN r) :
    x = o.rN r :=
  (ψ.node_left x).symm.trans ((congrArg ψ.nodeFrom (h.trans (hψ r).symm)).trans (ψ.node_left _))

include hsite hinj hψ in
/-- **A parameter node goes to a parameter node, in the same region.** -/
theorem classify_dN (v : o.d.V) :
    ∃ v' : o₀.d.V, ψ.nodeTo (o.dN v) = o₀.dN v' ∧ o₀.d.root v' = o.d.root v := by
  induction o.d.acyclic v with
  | intro v _ ih =>
      have hp := ψ_prntN R o o₀ ψ (o.dN v)
      cases h : o.d.prnt (.inr v) with
      | inr j =>
          obtain ⟨r, hs⟩ := hsite j
          rw [o.Gx_prnt_dt h hs] at hp
          change _ = Sum.inl (ψ.nodeTo (o.rN r)) at hp
          rw [hψ r] at hp
          generalize hw : ψ.nodeTo (o.dN v) = w at hp
          rcases w with (v' | r' | x) | y
          · refine ⟨v', rfl, ?_⟩
            cases h' : o₀.d.prnt (.inr v') with
            | inl u' => rw [o₀.Gx_prnt_dn h'] at hp; cases hp
            | inr j' =>
                obtain ⟨r', hs'⟩ := hsite j'
                rw [o₀.Gx_prnt_dt h' hs'] at hp
                have hr : r' = r := by cases hp; rfl
                subst hr
                rw [root_top _ h', root_top _ h, hinj j' j r' hs' hs]
          · have := ψ_not_rNN R o o₀ ψ hψ hw
            cases this
          · exact x.elim
          · change PlaceGraph.liftR _ (o₀.D.prnt (.inr y)) = _ at hp
            cases hD : o₀.D.prnt (.inr y) <;> rw [hD] at hp <;> cases hp
      | inl u =>
          obtain ⟨u', hu', hr⟩ := ih u h
          rw [o.Gx_prnt_dn h] at hp
          change _ = Sum.inl (ψ.nodeTo (o.dN u)) at hp
          rw [hu'] at hp
          generalize hw : ψ.nodeTo (o.dN v) = w at hp
          rcases w with (v' | r' | x) | y
          · refine ⟨v', rfl, ?_⟩
            cases h' : o₀.d.prnt (.inr v') with
            | inl u'' =>
                rw [o₀.Gx_prnt_dn h'] at hp
                have hu : u'' = u' := by cases hp; rfl
                subst hu
                rw [← root_parent _ h', hr, root_parent _ h]
            | inr j' =>
                obtain ⟨r', hs'⟩ := hsite j'
                rw [o₀.Gx_prnt_dt h' hs'] at hp
                cases hp
          · have := ψ_not_rNN R o o₀ ψ hψ hw
            cases this
          · exact x.elim
          · change PlaceGraph.liftR _ (o₀.D.prnt (.inr y)) = _ at hp
            cases hD : o₀.D.prnt (.inr y) <;> rw [hD] at hp <;> cases hp

include hsite hψ in
/-- **A context node goes to a context node.** -/
theorem classify_cN (y : o.D.V) : ∃ y' : o₀.D.V, ψ.nodeTo (o.cN y) = o₀.cN y' := by
  induction o.D.acyclic y with
  | intro y _ ih =>
      have hp := ψ_prntN R o o₀ ψ (o.cN y)
      rw [OccN.Gx_prnt_cn] at hp
      generalize hw : ψ.nodeTo (o.cN y) = w at hp
      rcases w with (v' | r' | x) | y'
      · cases h : o.D.prnt (.inr y) with
        | inl y₁ =>
            obtain ⟨y₁', hy₁'⟩ := ih y₁ h
            rw [h] at hp
            change _ = Sum.inl (ψ.nodeTo (o.cN y₁)) at hp
            rw [hy₁'] at hp
            cases h' : o₀.d.prnt (.inr v') with
            | inl u => rw [o₀.Gx_prnt_dn h'] at hp; cases hp
            | inr j =>
                obtain ⟨r, hs⟩ := hsite j
                rw [o₀.Gx_prnt_dt h' hs] at hp
                cases hp
        | inr k =>
            rw [h] at hp
            cases h' : o₀.d.prnt (.inr v') with
            | inl u => rw [o₀.Gx_prnt_dn h'] at hp; cases hp
            | inr j =>
                obtain ⟨r, hs⟩ := hsite j
                rw [o₀.Gx_prnt_dt h' hs] at hp
                cases hp
      · have := ψ_not_rNN R o o₀ ψ hψ hw
        cases this
      · exact x.elim
      · exact ⟨y', rfl⟩

end ClassifyN

/-! ## Occurrence determinacy: the maps -/

section MapsN

variable {m k l l' : Nat} (R : RShape S m k l) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  (o o₀ : OccN R l') {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso o.K o₀.K} (ψ : SupportEquivI ι κ o.Gx.lean o₀.Gx.lean)
  (hψ : ∀ r, ψ.nodeTo (o.rN r) = o₀.rN r)

/-- The parameter node a parameter node goes to. -/
def dmapN (v : o.d.V) : o₀.d.V :=
  getD (ψ.nodeTo (o.dN v))
    (let ⟨v', h, _⟩ := classify_dN R hsite hinj o o₀ ψ hψ v; ⟨v', h⟩)

/-- The context node a context node goes to. -/
def cmapN (y : o.D.V) : o₀.D.V :=
  getC (ψ.nodeTo (o.cN y)) (classify_cN R hsite o o₀ ψ hψ y)

theorem dmap_specN (v : o.d.V) :
    o₀.dN (dmapN R hsite hinj o o₀ ψ hψ v) = ψ.nodeTo (o.dN v) :=
  getD_spec _ _

theorem cmap_specN (y : o.D.V) :
    o₀.cN (cmapN R hsite o o₀ ψ hψ y) = ψ.nodeTo (o.cN y) :=
  getC_spec _ _

theorem dmap_rootN (v : o.d.V) : o₀.d.root (dmapN R hsite hinj o o₀ ψ hψ v) = o.d.root v := by
  obtain ⟨v', h, hr⟩ := classify_dN R hsite hinj o o₀ ψ hψ v
  unfold dmapN
  rw [getD_eq h]
  exact hr

theorem dmap_prnt_nodeN {v u : o.d.V} (h : o.d.prnt (.inr v) = .inl u) :
    o₀.d.prnt (.inr (dmapN R hsite hinj o o₀ ψ hψ v)) = .inl (dmapN R hsite hinj o o₀ ψ hψ u) := by
  have hp := ψ_prntN R o o₀ ψ (o.dN v)
  rw [o.Gx_prnt_dn h, ← dmap_specN R hsite hinj o o₀ ψ hψ v] at hp
  change _ = Sum.inl (ψ.nodeTo (o.dN u)) at hp
  rw [← dmap_specN R hsite hinj o o₀ ψ hψ u] at hp
  cases h' : o₀.d.prnt (.inr (dmapN R hsite hinj o o₀ ψ hψ v)) with
  | inl u'' => rw [o₀.Gx_prnt_dn h'] at hp; cases hp; rfl
  | inr j =>
      obtain ⟨r, hs⟩ := hsite j
      rw [o₀.Gx_prnt_dt h' hs] at hp; cases hp

theorem dmap_prnt_topN {v : o.d.V} {j : Fin m} (h : o.d.prnt (.inr v) = .inr j) :
    o₀.d.prnt (.inr (dmapN R hsite hinj o o₀ ψ hψ v)) = .inr j := by
  obtain ⟨r, hs⟩ := hsite j
  have hp := ψ_prntN R o o₀ ψ (o.dN v)
  rw [o.Gx_prnt_dt h hs, ← dmap_specN R hsite hinj o o₀ ψ hψ v] at hp
  change _ = Sum.inl (ψ.nodeTo (o.rN r)) at hp
  rw [hψ r] at hp
  cases h' : o₀.d.prnt (.inr (dmapN R hsite hinj o o₀ ψ hψ v)) with
  | inl u'' => rw [o₀.Gx_prnt_dn h'] at hp; cases hp
  | inr j' =>
      obtain ⟨r', hs'⟩ := hsite j'
      rw [o₀.Gx_prnt_dt h' hs'] at hp
      have hr : r' = r := by cases hp; rfl
      subst hr
      rw [hinj j' j r' hs' hs]

theorem cmap_prnt_nodeN {y y₁ : o.D.V} (h : o.D.prnt (.inr y) = .inl y₁) :
    o₀.D.prnt (.inr (cmapN R hsite o o₀ ψ hψ y)) = .inl (cmapN R hsite o o₀ ψ hψ y₁) := by
  have hp := ψ_prntN R o o₀ ψ (o.cN y)
  rw [OccN.Gx_prnt_cn, h, ← cmap_specN R hsite o o₀ ψ hψ y] at hp
  change _ = Sum.inl (ψ.nodeTo (o.cN y₁)) at hp
  rw [← cmap_specN R hsite o o₀ ψ hψ y₁, OccN.Gx_prnt_cn] at hp
  cases h' : o₀.D.prnt (.inr (cmapN R hsite o o₀ ψ hψ y)) with
  | inl z => rw [h'] at hp; cases hp; rfl
  | inr k => rw [h'] at hp; cases hp

theorem cmap_prnt_rootN {y : o.D.V} {k : Fin o.K.width} (h : o.D.prnt (.inr y) = .inr k) :
    o₀.D.prnt (.inr (cmapN R hsite o o₀ ψ hψ y)) = .inr (κ.siteTo k) := by
  have hp := ψ_prntN R o o₀ ψ (o.cN y)
  rw [OccN.Gx_prnt_cn, h, ← cmap_specN R hsite o o₀ ψ hψ y, OccN.Gx_prnt_cn] at hp
  cases h' : o₀.D.prnt (.inr (cmapN R hsite o o₀ ψ hψ y)) with
  | inl z => rw [h'] at hp; cases hp
  | inr k' => rw [h'] at hp; cases hp; rfl

include hψ in
/-- Where the two contexts put their sites correspond. -/
theorem site_nodeN {r : R.V} (hr : R.up r = none) {y : o.D.V}
    (h : o.D.prnt (.inl ⟨0, Nat.one_pos⟩) = .inl y) :
    o₀.D.prnt (.inl ⟨0, Nat.one_pos⟩) = .inl (cmapN R hsite o o₀ ψ hψ y) := by
  have hp := ψ_prntN R o o₀ ψ (o.rN r)
  rw [o.Gx_prnt_rn_none hr, hψ r, o₀.Gx_prnt_rn_none hr] at hp
  change PlaceGraph.liftR _ (o₀.D.prnt _) = mapParentI κ ψ.nodeTo (PlaceGraph.liftR _ (o.D.prnt _)) at hp
  rw [h] at hp
  change _ = Sum.inl (ψ.nodeTo (o.cN y)) at hp
  rw [← cmap_specN R hsite o o₀ ψ hψ y] at hp
  cases h' : o₀.D.prnt (.inl ⟨0, Nat.one_pos⟩) with
  | inl z => rw [h'] at hp; cases hp; rfl
  | inr k => rw [h'] at hp; cases hp

include hψ in
theorem site_rootN {r : R.V} (hr : R.up r = none) {k : Fin o.K.width}
    (h : o.D.prnt (.inl ⟨0, Nat.one_pos⟩) = .inr k) :
    o₀.D.prnt (.inl ⟨0, Nat.one_pos⟩) = .inr (κ.siteTo k) := by
  have hp := ψ_prntN R o o₀ ψ (o.rN r)
  rw [o.Gx_prnt_rn_none hr, hψ r, o₀.Gx_prnt_rn_none hr] at hp
  change PlaceGraph.liftR _ (o₀.D.prnt _) = mapParentI κ ψ.nodeTo (PlaceGraph.liftR _ (o.D.prnt _)) at hp
  rw [h] at hp
  cases h' : o₀.D.prnt (.inl ⟨0, Nat.one_pos⟩) with
  | inl z => rw [h'] at hp; cases hp
  | inr k' => rw [h'] at hp; cases hp; rfl

end MapsN

/-! ## Occurrence determinacy: edges and links -/

section EdgesN

variable {m k l l' : Nat} (R : RShape S m k l) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  (o o₀ : OccN R l') {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso o.K o₀.K} (ψ : SupportEquivI ι κ o.Gx.lean o₀.Gx.lean)
  (hψ : ∀ r, ψ.nodeTo (o.rN r) = o₀.rN r)

include hψ in
theorem hψ_symmN (r : R.V) : ψ.symm.nodeTo (o₀.rN r) = o.rN r :=
  (congrArg ψ.nodeFrom (hψ r).symm).trans (ψ.node_left _)

theorem dmapN_inv (v : o.d.V) :
    dmapN R hsite hinj o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) (dmapN R hsite hinj o o₀ ψ hψ v) = v := by
  have h := dmap_specN R hsite hinj o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ)
    (dmapN R hsite hinj o o₀ ψ hψ v)
  rw [show ψ.symm.nodeTo (o₀.dN (dmapN R hsite hinj o o₀ ψ hψ v)) = o.dN v from
    (congrArg ψ.nodeFrom (dmap_specN R hsite hinj o o₀ ψ hψ v)).trans (ψ.node_left _)] at h
  exact Sum.inl.inj (Sum.inl.inj h)

theorem cmapN_inv (y : o.D.V) :
    cmapN R hsite o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) (cmapN R hsite o o₀ ψ hψ y) = y := by
  have h := cmap_specN R hsite o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) (cmapN R hsite o o₀ ψ hψ y)
  rw [show ψ.symm.nodeTo (o₀.cN (cmapN R hsite o o₀ ψ hψ y)) = o.cN y from
    (congrArg ψ.nodeFrom (cmap_specN R hsite o o₀ ψ hψ y)).trans (ψ.node_left _)] at h
  exact Sum.inr.inj h

theorem dmapN_ctrl (v : o.d.V) : o₀.d.ctrl (dmapN R hsite hinj o o₀ ψ hψ v) = o.d.ctrl v := by
  have h := ψ.ctrl_eq (o.dN v)
  rw [← dmap_specN R hsite hinj o o₀ ψ hψ v] at h
  exact h

theorem cmapN_ctrl (y : o.D.V) : o₀.D.ctrl (cmapN R hsite o o₀ ψ hψ y) = o.D.ctrl y := by
  have h := ψ.ctrl_eq (o.cN y)
  rw [← cmap_specN R hsite o o₀ ψ hψ y] at h
  exact h

/-- Corresponding points: an edge goes to its image. -/
theorem link_edge_corr {p : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o.Gx.V o.Gx.ctrl}
    {q : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o₀.Gx.V o₀.Gx.ctrl}
    (hpq : SamePointI ι ψ.nodeTo p q) {e : o.Gx.E} (h : o.Gx.link p = .inl e) :
    o₀.Gx.link q = .inl (ψ.edgeTo ⟨e, ⟨p, h⟩⟩).val := by
  have h1 := ψ.link_eq p q hpq
  have h3 := h1.trans (congrArg (mapLinkI κ ψ.edgeTo) (o.Gx.lean_link_of_inl h))
  have h' := o₀.Gx.lean_link_val q
  rw [h3] at h'
  exact h'.symm

/-- …and a name to its image. -/
theorem link_name_corr {p : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o.Gx.V o.Gx.ctrl}
    {q : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o₀.Gx.V o₀.Gx.ctrl}
    (hpq : SamePointI ι ψ.nodeTo p q) {z : o.K.names.Elt} (h : o.Gx.link p = .inr z) :
    o₀.Gx.link q = .inr (κ.nameTo z) := by
  have h1 := ψ.link_eq p q hpq
  have h3 := h1.trans (congrArg (mapLinkI κ ψ.edgeTo) (o.Gx.lean_link_of_inr h))
  have h' := o₀.Gx.lean_link_val q
  rw [h3] at h'
  exact h'.symm

/-- The point of a parameter port and of its image. -/
theorem samePoint_d (v : o.d.V) (i : Fin (S.ar (o.d.ctrl v)))
    (i₀ : Fin (S.ar (o₀.d.ctrl (dmapN R hsite hinj o o₀ ψ hψ v)))) (hi : i.val = i₀.val) :
    SamePointI ι ψ.nodeTo (.inr ⟨o.dN v, i⟩ : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o.Gx.V o.Gx.ctrl)
      (.inr ⟨o₀.dN (dmapN R hsite hinj o o₀ ψ hψ v), i₀⟩) :=
  SamePointI.port (ι := ι) (f := ψ.nodeTo) (o.dN v) (o₀.dN (dmapN R hsite hinj o o₀ ψ hψ v))
    (dmap_specN R hsite hinj o o₀ ψ hψ v).symm i i₀ hi

include hψ in
theorem samePoint_r (r : R.V) (i : Fin (S.ar (R.ctl r))) :
    SamePointI ι ψ.nodeTo (.inr ⟨o.rN r, i⟩ : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o.Gx.V o.Gx.ctrl)
      (.inr ⟨o₀.rN r, i⟩) :=
  SamePointI.port (ι := ι) (f := ψ.nodeTo) (o.rN r) (o₀.rN r) (hψ r) i i rfl

theorem samePoint_c (y : o.D.V) (i : Fin (S.ar (o.D.ctrl y)))
    (i₀ : Fin (S.ar (o₀.D.ctrl (cmapN R hsite o o₀ ψ hψ y)))) (hi : i.val = i₀.val) :
    SamePointI ι ψ.nodeTo (.inr ⟨o.cN y, i⟩ : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o.Gx.V o.Gx.ctrl)
      (.inr ⟨o₀.cN (cmapN R hsite o o₀ ψ hψ y), i₀⟩) :=
  SamePointI.port (ι := ι) (f := ψ.nodeTo) (o.cN y) (o₀.cN (cmapN R hsite o o₀ ψ hψ y))
    (cmap_specN R hsite o o₀ ψ hψ y).symm i i₀ hi

/-- A context link, lifted, is never an edge of the parameter or the rule. -/
theorem liftD_ne {o : OccN R l'} (l₀ : o.D.E ⊕ o.K.names.Elt) (w : o.d.E ⊕ (R.E ⊕ Empty)) :
    LinkGraph.liftE1 (E₀ := o.d.E ⊕ (ruleBgN R o.nm o.zn o.hz o.X o.hX).E) o.D.toLink l₀ ≠ .inl (.inl w) := by
  cases l₀ <;> intro h <;> cases h

variable (hre : ∀ e : R.E, ∃ (r : R.V) (i : Fin (S.ar (R.ctl r))), R.port r i = .inl e)

include hψ hre in
/-- **A rule edge goes to itself**: a port of the rule reaches it. -/
theorem redge_fix (e : R.E) (hu : o.Gx.EdgeUsed (.inl (.inr (.inl e)))) :
    (ψ.edgeTo ⟨.inl (.inr (.inl e)), hu⟩).val = .inl (.inr (.inl e)) := by
  obtain ⟨r, i, hri⟩ := hre e
  have h1 := link_edge_corr R o o₀ ψ (samePoint_r R o o₀ ψ hψ r i) (o.Gx_link_rn_edge r i hri)
  have h3 := h1.symm.trans (o₀.Gx_link_rn_edge r i hri)
  have h2 : (⟨.inl (.inr (.inl e)), hu⟩ : o.Gx.Used) =
      ⟨.inl (.inr (.inl e)), ⟨_, o.Gx_link_rn_edge r i hri⟩⟩ := Subtype.ext rfl
  rw [h2]
  exact Sum.inl.inj h3

variable (hinE : ∀ s : Fin l, ∃ e, R.inner s = .inl e)

include hinE in
/-- A parameter port's link in the redex instance is a parameter edge, a
    rule edge (through an inner name), or the context's. -/
theorem d_usedN (e : o.d.E) (hu : o.Gx.EdgeUsed (.inl (.inl e))) :
    ∃ (v : o.d.V) (i : Fin (S.ar (o.d.ctrl v))), o.d.link (.inr ⟨v, i⟩) = .inl e := by
  obtain ⟨p, hp⟩ := hu
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (v | r | z) | y
    · refine ⟨v, i, ?_⟩
      cases hl : o.d.link (.inr ⟨v, i⟩) with
      | inl e' =>
          rw [o.Gx_link_dn_edge v i hl] at hp
          cases hp; rfl
      | inr y =>
          by_cases hy : y.val ∈ (innN o.zn o.hz).names
          · obtain ⟨s, hs⟩ := (mem_innN (hinj := o.hz)).mp hy
            obtain ⟨e', he'⟩ := hinE s
            rw [o.Gx_link_dn_inner_edge v i hl hs.symm he'] at hp
            cases hp
          · rw [o.Gx_link_dn_name v i hl hy] at hp
            exact absurd hp (liftD_ne R _ _)
    · cases hr : R.port r i with
      | inl e' => rw [o.Gx_link_rn_edge r i hr] at hp; cases hp
      | inr t => rw [o.Gx_link_rn_slot r i hr] at hp; exact absurd hp (liftD_ne R _ _)
    · exact z.elim
    · rw [o.Gx_link_cn y i] at hp
      exact absurd hp (liftD_ne R _ _)

include hsite hinj hψ hinE in
/-- **A parameter edge goes to a parameter edge**: its binder's image binds. -/
theorem dedge_classN (e : o.d.E) (hu : o.Gx.EdgeUsed (.inl (.inl e))) :
    ∃ e₀, (ψ.edgeTo ⟨.inl (.inl e), hu⟩).val = .inl (.inl e₀) := by
  obtain ⟨v₁, i₁, hl₁⟩ := d_usedN R o hinE e hu
  obtain ⟨v, i, hob, hl⟩ := o.hb.bound e ⟨_, hl₁⟩
  let v₀ := dmapN R hsite hinj o o₀ ψ hψ v
  let i₀ : Fin (S.ar (o₀.d.ctrl v₀)) :=
    Fin.cast (congrArg S.ar (dmapN_ctrl R hsite hinj o o₀ ψ hψ v).symm) i
  obtain ⟨e₀, hl₀⟩ := o₀.hb.binds v₀ i₀
    ((ob_congr (dmapN_ctrl R hsite hinj o o₀ ψ hψ v) i₀ i rfl).trans hob)
  refine ⟨e₀, ?_⟩
  have h1 := link_edge_corr R o o₀ ψ (samePoint_d R hsite hinj o o₀ ψ hψ v i i₀ rfl)
    (o.Gx_link_dn_edge v i hl)
  have h3 := h1.symm.trans (o₀.Gx_link_dn_edge v₀ i₀ hl₀)
  have h2 : (⟨.inl (.inl e), hu⟩ : o.Gx.Used) = ⟨.inl (.inl e), ⟨_, o.Gx_link_dn_edge v i hl⟩⟩ :=
    Subtype.ext rfl
  rw [h2]
  exact Sum.inl.inj h3

/-- The parameter edge a used parameter edge goes to. -/
noncomputable def emapDN (e : o.d.E) (hu : o.Gx.EdgeUsed (.inl (.inl e))) : o₀.d.E :=
  getDE (ψ.edgeTo ⟨.inl (.inl e), hu⟩).val (dedge_classN R hsite hinj o o₀ ψ hψ hinE e hu)

theorem emapDN_spec (e : o.d.E) (hu : o.Gx.EdgeUsed (.inl (.inl e))) :
    Sum.inl (Sum.inl (emapDN R hsite hinj o o₀ ψ hψ hinE e hu)) = (ψ.edgeTo ⟨.inl (.inl e), hu⟩).val :=
  getDE_spec _ _

include hsite hinj hψ hre hinE in
/-- **A context edge goes to a context edge**: the inverse sends parameter
    edges to parameter edges and fixes the rule's. -/
theorem Dedge_classN (e : o.D.E) (hu : o.Gx.EdgeUsed (.inr e)) :
    ∃ e₀, (ψ.edgeTo ⟨.inr e, hu⟩).val = .inr e₀ := by
  generalize hw : ψ.edgeTo ⟨.inr e, hu⟩ = w
  obtain ⟨x, hx⟩ := w
  have h1 : ψ.symm.edgeTo ⟨x, hx⟩ = ⟨.inr e, hu⟩ := by
    show ψ.edgeFrom _ = _
    rw [← hw]; exact ψ.edge_left _
  rcases x with (e₀ | z) | e₀
  · exfalso
    obtain ⟨e', he'⟩ := dedge_classN R hsite hinj o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) hinE e₀ hx
    rw [h1] at he'
    cases he'
  · rcases z with e' | z
    · exfalso
      have h2 := redge_fix R o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) hre e' hx
      rw [h1] at h2
      cases h2
    · exact z.elim
  · exact ⟨e₀, rfl⟩

/-- The context edge a used context edge goes to. -/
noncomputable def emapCN (e : o.D.E) (hu : o.Gx.EdgeUsed (.inr e)) : o₀.D.E :=
  getC (ψ.edgeTo ⟨.inr e, hu⟩).val (Dedge_classN R hsite hinj o o₀ ψ hψ hre hinE e hu)

theorem emapCN_spec (e : o.D.E) (hu : o.Gx.EdgeUsed (.inr e)) :
    Sum.inr (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu) = (ψ.edgeTo ⟨.inr e, hu⟩).val :=
  getC_spec _ _

/-- **A parameter port linked to a parameter edge goes to one linked to
    that edge's image.** -/
theorem dlink_corrN (v : o.d.V) (i : Fin (S.ar (o.d.ctrl v)))
    (i₀ : Fin (S.ar (o₀.d.ctrl (dmapN R hsite hinj o o₀ ψ hψ v)))) (hi : i.val = i₀.val)
    {e : o.d.E} (hl : o.d.link (.inr ⟨v, i⟩) = .inl e) (hu) :
    o₀.d.link (.inr ⟨dmapN R hsite hinj o o₀ ψ hψ v, i₀⟩) =
      .inl (emapDN R hsite hinj o o₀ ψ hψ hinE e hu) := by
  have h1 := link_edge_corr R o o₀ ψ (samePoint_d R hsite hinj o o₀ ψ hψ v i i₀ hi)
    (o.Gx_link_dn_edge v i hl)
  have h2 : (⟨.inl (.inl e), ⟨_, o.Gx_link_dn_edge v i hl⟩⟩ : o.Gx.Used) = ⟨.inl (.inl e), hu⟩ :=
    Subtype.ext rfl
  rw [h2, ← emapDN_spec R hsite hinj o o₀ ψ hψ hinE e hu] at h1
  cases hl₀ : o₀.d.link (.inr ⟨dmapN R hsite hinj o o₀ ψ hψ v, i₀⟩) with
  | inl e₀ =>
      have h3 := h1.symm.trans (o₀.Gx_link_dn_edge _ i₀ hl₀)
      cases h3; rfl
  | inr y₀ =>
      exfalso
      by_cases hy₀ : y₀.val ∈ (innN o₀.zn o₀.hz).names
      · obtain ⟨s, hs⟩ := (mem_innN (hinj := o₀.hz)).mp hy₀
        obtain ⟨e', he'⟩ := hinE s
        have h3 := h1.symm.trans (o₀.Gx_link_dn_inner_edge _ i₀ hl₀ hs.symm he')
        cases h3
      · have h3 := h1.symm.trans (o₀.Gx_link_dn_name _ i₀ hl₀ hy₀)
        exact liftD_ne R _ _ h3.symm

/-- Its image keeps the edge's region. -/
theorem emapDN_reg (e : o.d.E) (hu : o.Gx.EdgeUsed (.inl (.inl e))) :
    o₀.hb.reg (emapDN R hsite hinj o o₀ ψ hψ hinE e hu) = o.hb.reg e := by
  obtain ⟨v, i, hl⟩ := d_usedN R o hinE e hu
  let i₀ : Fin (S.ar (o₀.d.ctrl (dmapN R hsite hinj o o₀ ψ hψ v))) :=
    Fin.cast (congrArg S.ar (dmapN_ctrl R hsite hinj o o₀ ψ hψ v).symm) i
  have h := dlink_corrN R hsite hinj o o₀ ψ hψ hinE v i i₀ rfl hl hu
  rw [← o₀.hb.loc _ _ _ h, dmap_rootN, o.hb.loc v i e hl]

include hsite hinj hψ hre hinE in
/-- A point linked through the context goes to a point that is not linked
    to an edge of the parameter or of the rule. -/
theorem dlift_corr_ne {p : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o.Gx.V o.Gx.ctrl}
    {q : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o₀.Gx.V o₀.Gx.ctrl}
    (hpq : SamePointI ι ψ.nodeTo p q) {l₀ : o.D.E ⊕ o.K.names.Elt}
    (hp : o.Gx.link p = LinkGraph.liftE1 o.D.toLink l₀) (w : o₀.d.E ⊕ (R.E ⊕ Empty)) :
    o₀.Gx.link q ≠ .inl (.inl w) := by
  cases l₀ with
  | inr z =>
      rw [link_name_corr R o o₀ ψ hpq hp]
      intro h; cases h
  | inl eD =>
      intro h
      have h3 := (link_edge_corr R o o₀ ψ hpq hp).symm.trans h
      have h4 := (emapCN_spec R hsite hinj o o₀ ψ hψ hre hinE eD ⟨p, hp⟩).trans (Sum.inl.inj h3)
      cases h4

/-- **Corresponding ports reach corresponding links of the contexts.** -/
theorem link_corrN {p : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o.Gx.V o.Gx.ctrl}
    {q : (Iface.origin : Iface Nat).names.Elt ⊕ Port S o₀.Gx.V o₀.Gx.ctrl}
    (hpq : SamePointI ι ψ.nodeTo p q) {ζ : (nFace o.nm o.X).names.Elt ⊕ Port S o.D.V o.D.ctrl}
    {ζ₀ : (nFace o₀.nm o₀.X).names.Elt ⊕ Port S o₀.D.V o₀.D.ctrl}
    (hp : o.Gx.link p = LinkGraph.liftE1 o.D.toLink (o.D.link ζ))
    (hq : o₀.Gx.link q = LinkGraph.liftE1 o₀.D.toLink (o₀.D.link ζ₀)) :
    (∀ z, o.D.link ζ = .inr z → o₀.D.link ζ₀ = .inr (κ.nameTo z)) ∧
      (∀ e, o.D.link ζ = .inl e → ∃ hu,
        o₀.D.link ζ₀ = .inl (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu)) := by
  constructor
  · intro z hz
    rw [hz] at hp
    have h' := (link_name_corr R o o₀ ψ hpq hp).symm.trans hq
    cases hl : o₀.D.link ζ₀ with
    | inl e => rw [hl] at h'; cases h'
    | inr z' => rw [hl] at h'; cases h'; rfl
  · intro e he
    rw [he] at hp
    refine ⟨⟨p, hp⟩, ?_⟩
    have h' := (congrArg Sum.inl (emapCN_spec R hsite hinj o o₀ ψ hψ hre hinE e ⟨p, hp⟩)).trans
      ((link_edge_corr R o o₀ ψ hpq hp).symm.trans hq)
    cases hl : o₀.D.link ζ₀ with
    | inl e' => rw [hl] at h'; cases h'; rfl
    | inr z => rw [hl] at h'; cases h'

/-- **A parameter port linked to a global name goes to one linked to a
    global name**, and the contexts' links of the two correspond. -/
theorem corr_globalN (v : o.d.V) (i : Fin (S.ar (o.d.ctrl v)))
    (i₀ : Fin (S.ar (o₀.d.ctrl (dmapN R hsite hinj o o₀ ψ hψ v)))) (hi : i.val = i₀.val)
    {y : (NameSet.union (innN o.zn o.hz) o.X).Elt} (hl : o.d.link (.inr ⟨v, i⟩) = .inr y)
    (hy : y.val ∉ (innN o.zn o.hz).names) :
    ∃ (y₀ : (NameSet.union (innN o₀.zn o₀.hz) o₀.X).Elt) (hy₀ : y₀.val ∉ (innN o₀.zn o₀.hz).names),
      o₀.d.link (.inr ⟨dmapN R hsite hinj o o₀ ψ hψ v, i₀⟩) = .inr y₀ ∧
      (∀ z, o.D.link (.inl (o.xName (o.gName y hy))) = .inr z →
        o₀.D.link (.inl (o₀.xName (o₀.gName y₀ hy₀))) = .inr (κ.nameTo z)) ∧
      (∀ e, o.D.link (.inl (o.xName (o.gName y hy))) = .inl e → ∃ hu,
        o₀.D.link (.inl (o₀.xName (o₀.gName y₀ hy₀))) =
          .inl (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu)) := by
  have hpq := samePoint_d R hsite hinj o o₀ ψ hψ v i i₀ hi
  have hp := o.Gx_link_dn_name v i hl hy
  have hne := dlift_corr_ne R hsite hinj o o₀ ψ hψ hre hinE hpq hp
  cases hl₀ : o₀.d.link (.inr ⟨dmapN R hsite hinj o o₀ ψ hψ v, i₀⟩) with
  | inl e₀ => exact absurd (o₀.Gx_link_dn_edge _ i₀ hl₀) (hne _)
  | inr y₀ =>
      by_cases hy₀ : y₀.val ∈ (innN o₀.zn o₀.hz).names
      · obtain ⟨s, hs⟩ := (mem_innN (hinj := o₀.hz)).mp hy₀
        obtain ⟨e', he'⟩ := hinE s
        exact absurd (o₀.Gx_link_dn_inner_edge _ i₀ hl₀ hs.symm he') (hne _)
      · exact ⟨y₀, hy₀, rfl, link_corrN R hsite hinj o o₀ ψ hψ hre hinE hpq hp
          (o₀.Gx_link_dn_name _ i₀ hl₀ hy₀)⟩

variable (hinI : ∀ s s' : Fin l, R.inner s = R.inner s' → s = s')

include hinE hre hinI in
/-- **A parameter port linked to an inner name of the rule goes to one
    linked to the same inner name.** -/
theorem corr_innerN (v : o.d.V) (i : Fin (S.ar (o.d.ctrl v)))
    (i₀ : Fin (S.ar (o₀.d.ctrl (dmapN R hsite hinj o o₀ ψ hψ v)))) (hi : i.val = i₀.val)
    {y : (NameSet.union (innN o.zn o.hz) o.X).Elt} (hl : o.d.link (.inr ⟨v, i⟩) = .inr y)
    {s : Fin l} (hs : y.val = o.zn s) :
    ∃ y₀ : (NameSet.union (innN o₀.zn o₀.hz) o₀.X).Elt,
      o₀.d.link (.inr ⟨dmapN R hsite hinj o o₀ ψ hψ v, i₀⟩) = .inr y₀ ∧ y₀.val = o₀.zn s := by
  have hpq := samePoint_d R hsite hinj o o₀ ψ hψ v i i₀ hi
  obtain ⟨e, he⟩ := hinE s
  have hp := o.Gx_link_dn_inner_edge v i hl hs he
  have h1 := (link_edge_corr R o o₀ ψ hpq hp).trans
    (congrArg Sum.inl (redge_fix R o o₀ ψ hψ hre e ⟨_, hp⟩))
  cases hl₀ : o₀.d.link (.inr ⟨dmapN R hsite hinj o o₀ ψ hψ v, i₀⟩) with
  | inl e₀ =>
      have h3 := h1.symm.trans (o₀.Gx_link_dn_edge _ i₀ hl₀)
      cases h3
  | inr y₀ =>
      by_cases hy₀ : y₀.val ∈ (innN o₀.zn o₀.hz).names
      · obtain ⟨s₀, hs₀⟩ := (mem_innN (hinj := o₀.hz)).mp hy₀
        obtain ⟨e₀, he₀⟩ := hinE s₀
        have h3 := h1.symm.trans (o₀.Gx_link_dn_inner_edge _ i₀ hl₀ hs₀.symm he₀)
        have hee : e = e₀ := by cases h3; rfl
        subst hee
        exact ⟨y₀, rfl, (hs₀.symm.trans (congrArg o₀.zn (hinI s₀ s (he₀.trans he.symm))))⟩
      · have h3 := h1.symm.trans (o₀.Gx_link_dn_name _ i₀ hl₀ hy₀)
        exact absurd h3.symm (liftD_ne R _ _)

variable (hrt : ∀ t : Fin k, ∃ (r : R.V) (i : Fin (S.ar (R.ctl r))), R.port r i = .inr t)

include hrt in
/-- **The contexts' links of a slot correspond**: a port of the rule
    reaches it. -/
theorem corr_slotN (t : Fin k) :
    (∀ z, o.D.link (.inl (o.sName t)) = .inr z → o₀.D.link (.inl (o₀.sName t)) = .inr (κ.nameTo z)) ∧
    (∀ e, o.D.link (.inl (o.sName t)) = .inl e → ∃ hu,
      o₀.D.link (.inl (o₀.sName t)) = .inl (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu)) := by
  obtain ⟨r, i, hri⟩ := hrt t
  exact link_corrN R hsite hinj o o₀ ψ hψ hre hinE (samePoint_r R o o₀ ψ hψ r i)
    (o.Gx_link_rn_slot r i hri) (o₀.Gx_link_rn_slot r i hri)

theorem corr_cN (y : o.D.V) (i : Fin (S.ar (o.D.ctrl y)))
    (i₀ : Fin (S.ar (o₀.D.ctrl (cmapN R hsite o o₀ ψ hψ y)))) (hi : i.val = i₀.val) :
    (∀ z, o.D.link (.inr ⟨y, i⟩) = .inr z →
      o₀.D.link (.inr ⟨cmapN R hsite o o₀ ψ hψ y, i₀⟩) = .inr (κ.nameTo z)) ∧
    (∀ e, o.D.link (.inr ⟨y, i⟩) = .inl e → ∃ hu,
      o₀.D.link (.inr ⟨cmapN R hsite o o₀ ψ hψ y, i₀⟩) =
        .inl (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu)) :=
  link_corrN R hsite hinj o o₀ ψ hψ hre hinE (samePoint_c R hsite o o₀ ψ hψ y i i₀ hi)
    (o.Gx_link_cn y i) (o₀.Gx_link_cn _ i₀)

theorem emapDN_inv (e : o.d.E) (hu : o.Gx.EdgeUsed (.inl (.inl e))) (hu') :
    emapDN R hsite hinj o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) hinE
      (emapDN R hsite hinj o o₀ ψ hψ hinE e hu) hu' = e := by
  have h1 := emapDN_spec R hsite hinj o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) hinE
    (emapDN R hsite hinj o o₀ ψ hψ hinE e hu) hu'
  have h2 : (⟨.inl (.inl (emapDN R hsite hinj o o₀ ψ hψ hinE e hu)), hu'⟩ : o₀.Gx.Used) =
      ψ.edgeTo ⟨.inl (.inl e), hu⟩ := Subtype.ext (emapDN_spec R hsite hinj o o₀ ψ hψ hinE e hu)
  have h3 : ψ.symm.edgeTo ⟨.inl (.inl (emapDN R hsite hinj o o₀ ψ hψ hinE e hu)), hu'⟩ =
      ⟨.inl (.inl e), hu⟩ := by
    show ψ.edgeFrom _ = _
    rw [h2]
    exact ψ.edge_left _
  rw [h3] at h1
  exact Sum.inl.inj (Sum.inl.inj h1)

theorem emapCN_inv (e : o.D.E) (hu : o.Gx.EdgeUsed (.inr e)) (hu') :
    emapCN R hsite hinj o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) hre hinE
      (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu) hu' = e := by
  have h1 := emapCN_spec R hsite hinj o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) hre hinE
    (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu) hu'
  have h2 : (⟨.inr (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu), hu'⟩ : o₀.Gx.Used) =
      ψ.edgeTo ⟨.inr e, hu⟩ := Subtype.ext (emapCN_spec R hsite hinj o o₀ ψ hψ hre hinE e hu)
  have h3 : ψ.symm.edgeTo ⟨.inr (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu), hu'⟩ =
      ⟨.inr e, hu⟩ := by
    show ψ.edgeFrom _ = _
    rw [h2]
    exact ψ.edge_left _
  rw [h3] at h1
  exact Sum.inr.inj h1

end EdgesN

omit [NoAtomic S] [Binder S] in
theorem liftE1_ne_inl {E₀ : Type} {J K : Iface Nat} (A : LinkGraph S J.names K.names)
    (l₀ : A.E ⊕ K.names.Elt) (w : E₀) : LinkGraph.liftE1 (E₀ := E₀) A l₀ ≠ .inl (.inl w) := by
  cases l₀ <;> intro h <;> cases h

/-! ## Occurrence determinacy for name-passing rules -/

section OccRN

variable {m k l l' m' : Nat} (R : RShape S m k l) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  (R' : RShape S m' k l') (ϱ : Fin m' → Fin m) (η : Fin m' → Fin l → Fin l')
  (o o₀ : OccN R l') {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso o.K o₀.K} (ψ : SupportEquivI ι κ o.Gx.lean o₀.Gx.lean)
  (hψ : ∀ r, ψ.nodeTo (o.rN r) = o₀.rN r)
  (hre : ∀ e : R.E, ∃ (r : R.V) (i : Fin (S.ar (R.ctl r))), R.port r i = .inl e)
  (hinE : ∀ s : Fin l, ∃ e, R.inner s = .inl e)
  (hinI : ∀ s s' : Fin l, R.inner s = R.inner s' → s = s')
  (hrt : ∀ t : Fin k, ∃ (r : R.V) (i : Fin (S.ar (R.ctl r))), R.port r i = .inr t)

/-- The reactum's nodes, carried across. -/
noncomputable def occToN : (o.Gy R' ϱ η).V → (o₀.Gy R' ϱ η).V
  | .inl (.inl ⟨j, v, hv⟩) => .inl (.inl ⟨j, dmapN R hsite hinj o o₀ ψ hψ v,
      (dmap_rootN R hsite hinj o o₀ ψ hψ v).trans hv⟩)
  | .inl (.inr (.inl r)) => .inl (.inr (.inl r))
  | .inl (.inr (.inr x)) => x.elim
  | .inr y => .inr (cmapN R hsite o o₀ ψ hψ y)

/-- **A copied edge the reactum uses has a copied port on it.** -/
theorem copy_pointN (c : InstE ϱ o.d o.hb) (h : (o.Gy R' ϱ η).EdgeUsed (.inl (.inl c))) :
    ∃ (v : o.d.V) (_ : o.d.root v = ϱ c.1) (i : Fin (S.ar (o.d.ctrl v))),
      o.d.link (.inr ⟨v, i⟩) = .inl c.2.val := by
  obtain ⟨p, hp⟩ := h
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (⟨j, v, hv⟩ | r | z) | y
    · cases hl : o.d.link (.inr ⟨v, i⟩) with
      | inl e =>
          replace hp := (o.Gy_link_in_edge R' ϱ η hv i hl).symm.trans hp
          have hc := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hp))
          subst hc
          exact ⟨v, hv, i, hl⟩
      | inr y =>
          exfalso
          by_cases hy : y.val ∈ (innN o.zn o.hz).names
          · obtain ⟨s, hs⟩ := (mem_innN (hinj := o.hz)).mp hy
            cases hR : R'.inner (η j s) with
            | inl e' =>
                have h' := (o.Gy_link_in_inner_edge R' ϱ η hv i hl hs.symm hR).symm.trans hp
                cases h'
            | inr t =>
                exact liftE1_ne_inl _ _ _ ((o.Gy_link_in_inner_slot R' ϱ η hv i hl hs.symm hR).symm.trans hp)
          · exact liftE1_ne_inl _ _ _ ((o.Gy_link_in_name R' ϱ η hv i hl hy).symm.trans hp)
    · exfalso
      cases hR : R'.port r i with
      | inl e' => have h' := (o.Gy_link_rn_edge R' ϱ η r i hR).symm.trans hp; cases h'
      | inr t => exact liftE1_ne_inl _ _ _ ((o.Gy_link_rn_slot R' ϱ η r i hR).symm.trans hp)
    · exact z.elim
    · exact absurd ((o.Gy_link_cn R' ϱ η y i).symm.trans hp) (liftE1_ne_inl _ _ _)

theorem copy_gx_usedN (c : InstE ϱ o.d o.hb) (h : (o.Gy R' ϱ η).EdgeUsed (.inl (.inl c))) :
    o.Gx.EdgeUsed (.inl (.inl c.2.val)) := by
  obtain ⟨v, _, i, hl⟩ := copy_pointN R R' ϱ η o c h
  exact ⟨_, o.Gx_link_dn_edge v i hl⟩

theorem copy_used₀N (c : InstE ϱ o.d o.hb) (h : (o.Gy R' ϱ η).EdgeUsed (.inl (.inl c))) (hu) (h') :
    (o₀.Gy R' ϱ η).EdgeUsed
      (.inl (.inl ⟨c.1, emapDN R hsite hinj o o₀ ψ hψ hinE c.2.val hu, h'⟩)) := by
  obtain ⟨v, hv, i, hl⟩ := copy_pointN R R' ϱ η o c h
  let i₀ : Fin (S.ar (o₀.d.ctrl (dmapN R hsite hinj o o₀ ψ hψ v))) :=
    Fin.cast (congrArg S.ar (dmapN_ctrl R hsite hinj o o₀ ψ hψ v).symm) i
  have hl₀ := dlink_corrN R hsite hinj o o₀ ψ hψ hinE v i i₀ rfl hl hu
  exact ⟨_, o₀.Gy_link_in_edge R' ϱ η ((dmap_rootN R hsite hinj o o₀ ψ hψ v).trans hv) i₀ hl₀⟩

include hsite hinj hψ hre hinE hinI in
/-- **An edge of the reactum the reactum uses, the other reactum uses.** -/
theorem redge_used₀N (e : R'.E) (h : (o.Gy R' ϱ η).EdgeUsed (.inl (.inr (.inl e)))) :
    (o₀.Gy R' ϱ η).EdgeUsed (.inl (.inr (.inl e))) := by
  obtain ⟨p, hp⟩ := h
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (⟨j, v, hv⟩ | r | z) | y
    · cases hl : o.d.link (.inr ⟨v, i⟩) with
      | inl e₁ =>
          have h' := (o.Gy_link_in_edge R' ϱ η hv i hl).symm.trans hp
          cases h'
      | inr y =>
          by_cases hy : y.val ∈ (innN o.zn o.hz).names
          · obtain ⟨s, hs⟩ := (mem_innN (hinj := o.hz)).mp hy
            let i₀ : Fin (S.ar (o₀.d.ctrl (dmapN R hsite hinj o o₀ ψ hψ v))) :=
              Fin.cast (congrArg S.ar (dmapN_ctrl R hsite hinj o o₀ ψ hψ v).symm) i
            obtain ⟨y₀, hl₀, hs₀⟩ :=
              corr_innerN R hsite hinj o o₀ ψ hψ hre hinE hinI v i i₀ rfl hl hs.symm
            cases hR : R'.inner (η j s) with
            | inl e' =>
                have h' := (o.Gy_link_in_inner_edge R' ϱ η hv i hl hs.symm hR).symm.trans hp
                have hee : e' = e := by cases h'; rfl
                subst hee
                exact ⟨_, o₀.Gy_link_in_inner_edge R' ϱ η
                  ((dmap_rootN R hsite hinj o o₀ ψ hψ v).trans hv) i₀ hl₀ hs₀ hR⟩
            | inr t =>
                exact absurd ((o.Gy_link_in_inner_slot R' ϱ η hv i hl hs.symm hR).symm.trans hp)
                  (liftE1_ne_inl _ _ _)
          · exact absurd ((o.Gy_link_in_name R' ϱ η hv i hl hy).symm.trans hp) (liftE1_ne_inl _ _ _)
    · cases hR : R'.port r i with
      | inl e' =>
          have h' := (o.Gy_link_rn_edge R' ϱ η r i hR).symm.trans hp
          have hee : e' = e := by cases h'; rfl
          subst hee
          exact ⟨_, o₀.Gy_link_rn_edge R' ϱ η r i hR⟩
      | inr t => exact absurd ((o.Gy_link_rn_slot R' ϱ η r i hR).symm.trans hp) (liftE1_ne_inl _ _ _)
    · exact z.elim
    · exact absurd ((o.Gy_link_cn R' ϱ η y i).symm.trans hp) (liftE1_ne_inl _ _ _)

include hrt in
/-- A context edge the reactum uses, the redex uses. -/
theorem gx_usedN (e : o.D.E) (h : (o.Gy R' ϱ η).EdgeUsed (.inr e)) : o.Gx.EdgeUsed (.inr e) := by
  obtain ⟨p, hp⟩ := h
  have slot : ∀ t : Fin k, LinkGraph.liftE1 o.D.toLink (o.D.link (.inl (o.sName t))) =
      (.inl (.inr e) : (o.Gy R' ϱ η).E ⊕ o.K.names.Elt) → o.Gx.EdgeUsed (.inr e) := by
    intro t ht
    obtain ⟨r₀, i₀, hr₀⟩ := hrt t
    refine ⟨.inr ⟨o.rN r₀, i₀⟩, (o.Gx_link_rn_slot r₀ i₀ hr₀).trans ?_⟩
    rw [liftE1_inl_inr _ ht]; rfl
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (⟨j, v, hv⟩ | r | z) | y
    · cases hl : o.d.link (.inr ⟨v, i⟩) with
      | inl e₁ =>
          have h' := (o.Gy_link_in_edge R' ϱ η hv i hl).symm.trans hp
          cases h'
      | inr y =>
          by_cases hy : y.val ∈ (innN o.zn o.hz).names
          · obtain ⟨s, hs⟩ := (mem_innN (hinj := o.hz)).mp hy
            cases hR : R'.inner (η j s) with
            | inl e' =>
                have h' := (o.Gy_link_in_inner_edge R' ϱ η hv i hl hs.symm hR).symm.trans hp
                cases h'
            | inr t => exact slot t ((o.Gy_link_in_inner_slot R' ϱ η hv i hl hs.symm hR).symm.trans hp)
          · replace hp := (o.Gy_link_in_name R' ϱ η hv i hl hy).symm.trans hp
            refine ⟨.inr ⟨o.dN v, i⟩, (o.Gx_link_dn_name v i hl hy).trans ?_⟩
            rw [liftE1_inl_inr _ hp]; rfl
    · cases hR : R'.port r i with
      | inl e' =>
          have h' := (o.Gy_link_rn_edge R' ϱ η r i hR).symm.trans hp
          cases h'
      | inr t => exact slot t ((o.Gy_link_rn_slot R' ϱ η r i hR).symm.trans hp)
    · exact z.elim
    · replace hp := (o.Gy_link_cn R' ϱ η y i).symm.trans hp
      refine ⟨.inr ⟨o.cN y, i⟩, (o.Gx_link_cn y i).trans ?_⟩
      rw [liftE1_inl_inr _ hp]; rfl

include hrt hinI in
/-- …and its image the other reactum uses. -/
theorem gy₀_usedN (e : o.D.E) (hu : o.Gx.EdgeUsed (.inr e)) (h : (o.Gy R' ϱ η).EdgeUsed (.inr e)) :
    (o₀.Gy R' ϱ η).EdgeUsed (.inr (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu)) := by
  obtain ⟨p, hp⟩ := h
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (⟨j, v, hv⟩ | r | z) | y
    · have hv₀ := (dmap_rootN R hsite hinj o o₀ ψ hψ v).trans hv
      let i₀ : Fin (S.ar (o₀.d.ctrl (dmapN R hsite hinj o o₀ ψ hψ v))) :=
        Fin.cast (congrArg S.ar (dmapN_ctrl R hsite hinj o o₀ ψ hψ v).symm) i
      cases hl : o.d.link (.inr ⟨v, i⟩) with
      | inl e₁ =>
          have h' := (o.Gy_link_in_edge R' ϱ η hv i hl).symm.trans hp
          cases h'
      | inr y =>
          by_cases hy : y.val ∈ (innN o.zn o.hz).names
          · obtain ⟨s, hs⟩ := (mem_innN (hinj := o.hz)).mp hy
            obtain ⟨y₀, hl₀, hs₀⟩ :=
              corr_innerN R hsite hinj o o₀ ψ hψ hre hinE hinI v i i₀ rfl hl hs.symm
            cases hR : R'.inner (η j s) with
            | inl e' =>
                have h' := (o.Gy_link_in_inner_edge R' ϱ η hv i hl hs.symm hR).symm.trans hp
                cases h'
            | inr t =>
                replace hp := (o.Gy_link_in_inner_slot R' ϱ η hv i hl hs.symm hR).symm.trans hp
                obtain ⟨_, h₀⟩ := (corr_slotN R hsite hinj o o₀ ψ hψ hre hinE hrt t).2 e
                  (liftE1_inl_inr _ hp)
                exact ⟨_, (o₀.Gy_link_in_inner_slot R' ϱ η hv₀ i₀ hl₀ hs₀ hR).trans (by rw [h₀]; rfl)⟩
          · replace hp := (o.Gy_link_in_name R' ϱ η hv i hl hy).symm.trans hp
            obtain ⟨y₀, hy₀, hx₀, _, hc⟩ :=
              corr_globalN R hsite hinj o o₀ ψ hψ hre hinE v i i₀ rfl hl hy
            obtain ⟨_, h₀⟩ := hc e (liftE1_inl_inr _ hp)
            exact ⟨_, (o₀.Gy_link_in_name R' ϱ η hv₀ i₀ hx₀ hy₀).trans (by rw [h₀]; rfl)⟩
    · cases hR : R'.port r i with
      | inl e' =>
          have h' := (o.Gy_link_rn_edge R' ϱ η r i hR).symm.trans hp
          cases h'
      | inr t =>
          replace hp := (o.Gy_link_rn_slot R' ϱ η r i hR).symm.trans hp
          obtain ⟨_, h₀⟩ := (corr_slotN R hsite hinj o o₀ ψ hψ hre hinE hrt t).2 e
            (liftE1_inl_inr _ hp)
          exact ⟨_, (o₀.Gy_link_rn_slot R' ϱ η r i hR).trans (by rw [h₀]; rfl)⟩
    · exact z.elim
    · replace hp := (o.Gy_link_cn R' ϱ η y i).symm.trans hp
      let i₀ : Fin (S.ar (o₀.D.ctrl (cmapN R hsite o o₀ ψ hψ y))) :=
        Fin.cast (congrArg S.ar (cmapN_ctrl R hsite o o₀ ψ hψ y).symm) i
      obtain ⟨_, h₀⟩ := (corr_cN R hsite hinj o o₀ ψ hψ hre hinE y i i₀ rfl).2 e (liftE1_inl_inr _ hp)
      exact ⟨_, (o₀.Gy_link_cn R' ϱ η _ i₀).trans (by rw [h₀]; rfl)⟩

/-- **The reactum's used edges, carried across**: a copy of a parameter
    edge to the same copy of its image, an edge of the reactum to itself, a
    context edge to its image. -/
noncomputable def occEdgeN : (o.Gy R' ϱ η).Used → (o₀.Gy R' ϱ η).Used
  | ⟨.inl (.inl c), hu⟩ =>
      ⟨.inl (.inl ⟨c.1, emapDN R hsite hinj o o₀ ψ hψ hinE c.2.val (copy_gx_usedN R R' ϱ η o c hu),
          (emapDN_reg R hsite hinj o o₀ ψ hψ hinE _ _).trans c.2.property⟩),
        copy_used₀N R hsite hinj R' ϱ η o o₀ ψ hψ hinE c hu _ _⟩
  | ⟨.inl (.inr (.inl e)), hu⟩ =>
      ⟨.inl (.inr (.inl e)), redge_used₀N R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI e hu⟩
  | ⟨.inl (.inr (.inr z)), _⟩ => z.elim
  | ⟨.inr e, hu⟩ =>
      ⟨.inr (emapCN R hsite hinj o o₀ ψ hψ hre hinE e (gx_usedN R R' ϱ η o hrt e hu)),
        gy₀_usedN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt e _ hu⟩

/-- **Links transfer** through the contexts. -/
theorem transferN
    {p : (Iface.origin : Iface Nat).names.Elt ⊕ Port S (o.Gy R' ϱ η).V (o.Gy R' ϱ η).ctrl}
    {q : (Iface.origin : Iface Nat).names.Elt ⊕ Port S (o₀.Gy R' ϱ η).V (o₀.Gy R' ϱ η).ctrl}
    {ζ : (nFace o.nm o.X).names.Elt ⊕ Port S o.D.V o.D.ctrl}
    {ζ₀ : (nFace o₀.nm o₀.X).names.Elt ⊕ Port S o₀.D.V o₀.D.ctrl}
    (hp : (o.Gy R' ϱ η).link p = LinkGraph.liftE1 o.D.toLink (o.D.link ζ))
    (hq : (o₀.Gy R' ϱ η).link q = LinkGraph.liftE1 o₀.D.toLink (o₀.D.link ζ₀))
    (hc : (∀ z, o.D.link ζ = .inr z → o₀.D.link ζ₀ = .inr (κ.nameTo z)) ∧
      (∀ e, o.D.link ζ = .inl e → ∃ hu,
        o₀.D.link ζ₀ = .inl (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu))) :
    (o₀.Gy R' ϱ η).lean.link q =
      mapLinkI κ (occEdgeN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt)
        ((o.Gy R' ϱ η).lean.link p) := by
  cases hl : o.D.link ζ with
  | inr z =>
      have h1 : (o.Gy R' ϱ η).link p = .inr z := hp.trans (by rw [hl]; rfl)
      have h2 : (o₀.Gy R' ϱ η).link q = .inr (κ.nameTo z) := hq.trans (by rw [hc.1 z hl]; rfl)
      exact ((o₀.Gy R' ϱ η).lean_link_of_inr h2).trans
        (congrArg (mapLinkI κ (occEdgeN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt))
          ((o.Gy R' ϱ η).lean_link_of_inr h1)).symm
  | inl e =>
      obtain ⟨hu, h0⟩ := hc.2 e hl
      have h1 : (o.Gy R' ϱ η).link p = .inl (.inr e) := hp.trans (by rw [hl]; rfl)
      have h2 : (o₀.Gy R' ϱ η).link q =
          .inl (.inr (emapCN R hsite hinj o o₀ ψ hψ hre hinE e hu)) := hq.trans (by rw [h0]; rfl)
      exact ((o₀.Gy R' ϱ η).lean_link_of_inl h2).trans
        (congrArg (mapLinkI κ (occEdgeN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt))
          ((o.Gy R' ϱ η).lean_link_of_inl h1)).symm

variable (rtop : R.V) (htop : R.up rtop = none)

include htop in
theorem top_corrN :
    (o₀.topOf : Parent (o₀.Gy R' ϱ η).V o₀.K.width) =
      mapParentI κ (occToN R hsite hinj R' ϱ η o o₀ ψ hψ)
        (o.topOf : Parent (o.Gy R' ϱ η).V o.K.width) := by
  cases h : o.D.prnt (.inl ⟨0, Nat.one_pos⟩) with
  | inl y =>
      show PlaceGraph.liftR _ (o₀.D.prnt _) = mapParentI κ _ (PlaceGraph.liftR _ (o.D.prnt _))
      rw [h, site_nodeN R hsite o o₀ ψ hψ htop h]
      rfl
  | inr k' =>
      show PlaceGraph.liftR _ (o₀.D.prnt _) = mapParentI κ _ (PlaceGraph.liftR _ (o.D.prnt _))
      rw [h, site_rootN R o o₀ ψ hψ htop h]
      rfl

include hsite hinj hψ hre hinE hinI hrt rtop htop in
/-- **Occurrence determinacy for name-passing rules**: the reactums of two
    equivalent instances of a rule that passes names, the equivalence fixing
    the rule's nodes, are equivalent. -/
noncomputable def occEquivN :
    SupportEquivI ι κ (o.Gy R' ϱ η).lean (o₀.Gy R' ϱ η).lean where
  nodeTo := occToN R hsite hinj R' ϱ η o o₀ ψ hψ
  nodeFrom := occToN R hsite hinj R' ϱ η o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ)
  edgeTo := occEdgeN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt
  edgeFrom := occEdgeN R hsite hinj R' ϱ η o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) hre hinE hinI hrt
  node_left := fun
    | .inl (.inl ⟨j, v, hv⟩) => congrArg (fun z => (Sum.inl (Sum.inl z) : (o.Gy R' ϱ η).V))
        (instV_eq ϱ o.d _ _ (dmapN_inv R hsite hinj o o₀ ψ hψ v))
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
    | .inr y => congrArg Sum.inr (cmapN_inv R hsite o o₀ ψ hψ y)
  node_right := fun
    | .inl (.inl ⟨j, v, hv⟩) => congrArg (fun z => (Sum.inl (Sum.inl z) : (o₀.Gy R' ϱ η).V))
        (instV_eq ϱ o₀.d _ _ (dmapN_inv R hsite hinj o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) v))
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
    | .inr y => congrArg Sum.inr (cmapN_inv R hsite o₀ o ψ.symm (hψ_symmN R o o₀ ψ hψ) y)
  edge_left := fun
    | ⟨.inl (.inl ⟨j, e, h⟩), _⟩ => Subtype.ext (congrArg (fun z => (Sum.inl (Sum.inl z) : (o.Gy R' ϱ η).E))
        (instE_eq ϱ o.d o.hb _ _ (emapDN_inv R hsite hinj o o₀ ψ hψ hinE e _ _)))
    | ⟨.inl (.inr (.inl _)), _⟩ => rfl
    | ⟨.inl (.inr (.inr z)), _⟩ => z.elim
    | ⟨.inr e, _⟩ => Subtype.ext (congrArg Sum.inr (emapCN_inv R hsite hinj o o₀ ψ hψ hre hinE e _ _))
  edge_right := fun
    | ⟨.inl (.inl ⟨j, e, h⟩), _⟩ => Subtype.ext (congrArg (fun z => (Sum.inl (Sum.inl z) : (o₀.Gy R' ϱ η).E))
        (instE_eq ϱ o₀.d o₀.hb _ _ (emapDN_inv R hsite hinj o₀ o ψ.symm
          (hψ_symmN R o o₀ ψ hψ) hinE e _ _)))
    | ⟨.inl (.inr (.inl _)), _⟩ => rfl
    | ⟨.inl (.inr (.inr z)), _⟩ => z.elim
    | ⟨.inr e, _⟩ => Subtype.ext (congrArg Sum.inr (emapCN_inv R hsite hinj o₀ o ψ.symm
        (hψ_symmN R o o₀ ψ hψ) hre hinE e _ _))
  ctrl_eq := fun
    | .inl (.inl ⟨_, v, _⟩) => dmapN_ctrl R hsite hinj o o₀ ψ hψ v
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
    | .inr y => cmapN_ctrl R hsite o o₀ ψ hψ y
  prnt_eq := by
    intro w
    rcases w with s | x
    · exact s.elim0
    · show (o₀.Gy R' ϱ η).prnt (.inr (occToN R hsite hinj R' ϱ η o o₀ ψ hψ x)) =
        mapParentI κ (occToN R hsite hinj R' ϱ η o o₀ ψ hψ) ((o.Gy R' ϱ η).prnt (.inr x))
      rcases x with (⟨j, v, hv⟩ | r | z) | y
      · have hv₀ := (dmap_rootN R hsite hinj o o₀ ψ hψ v).trans hv
        cases h : o.d.prnt (.inr v) with
        | inl u =>
            exact (o₀.Gy_prnt_in_node R' ϱ η hv₀
              (dmap_prnt_nodeN R hsite hinj o o₀ ψ hψ h)).trans
              (congrArg (mapParentI κ (occToN R hsite hinj R' ϱ η o o₀ ψ hψ))
                (o.Gy_prnt_in_node R' ϱ η hv h)).symm
        | inr k' =>
            cases hs : R'.site j with
            | some r' =>
                exact (o₀.Gy_prnt_in_top_some R' ϱ η hv₀
                  (dmap_prnt_topN R hsite hinj o o₀ ψ hψ h) hs).trans
                  (congrArg (mapParentI κ (occToN R hsite hinj R' ϱ η o o₀ ψ hψ))
                    (o.Gy_prnt_in_top_some R' ϱ η hv h hs)).symm
            | none =>
                exact (o₀.Gy_prnt_in_top_none R' ϱ η hv₀
                  (dmap_prnt_topN R hsite hinj o o₀ ψ hψ h) hs).trans
                  ((top_corrN R hsite hinj R' ϱ η o o₀ ψ hψ rtop htop).trans
                  (congrArg (mapParentI κ (occToN R hsite hinj R' ϱ η o o₀ ψ hψ))
                    (o.Gy_prnt_in_top_none R' ϱ η hv h hs)).symm)
      · cases hr : R'.up r with
        | some u =>
            exact (o₀.Gy_prnt_rn_some R' ϱ η hr).trans
              (congrArg (mapParentI κ (occToN R hsite hinj R' ϱ η o o₀ ψ hψ))
                (o.Gy_prnt_rn_some R' ϱ η hr)).symm
        | none =>
            exact (o₀.Gy_prnt_rn_none R' ϱ η hr).trans
              ((top_corrN R hsite hinj R' ϱ η o o₀ ψ hψ rtop htop).trans
              (congrArg (mapParentI κ (occToN R hsite hinj R' ϱ η o o₀ ψ hψ))
                (o.Gy_prnt_rn_none R' ϱ η hr)).symm)
      · exact z.elim
      · cases h : o.D.prnt (.inr y) with
        | inl y₁ =>
            exact ((o₀.Gy_prnt_cn R' ϱ η _).trans (congrArg (PlaceGraph.liftR _)
              (cmap_prnt_nodeN R hsite o o₀ ψ hψ h))).trans
              (congrArg (mapParentI κ (occToN R hsite hinj R' ϱ η o o₀ ψ hψ))
                ((o.Gy_prnt_cn R' ϱ η y).trans (congrArg (PlaceGraph.liftR _) h))).symm
        | inr k' =>
            exact ((o₀.Gy_prnt_cn R' ϱ η _).trans (congrArg (PlaceGraph.liftR _)
              (cmap_prnt_rootN R hsite o o₀ ψ hψ h))).trans
              (congrArg (mapParentI κ (occToN R hsite hinj R' ϱ η o o₀ ψ hψ))
                ((o.Gy_prnt_cn R' ϱ η y).trans (congrArg (PlaceGraph.liftR _) h))).symm
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port w w' hww i i' hii =>
        subst hww
        rcases w with (⟨j, v, hv⟩ | r | z) | y
        · have hv₀ := (dmap_rootN R hsite hinj o o₀ ψ hψ v).trans hv
          cases hl : o.d.link (.inr ⟨v, i⟩) with
          | inr x =>
              by_cases hy : x.val ∈ (innN o.zn o.hz).names
              · obtain ⟨s, hs⟩ := (mem_innN (hinj := o.hz)).mp hy
                obtain ⟨x₀, hl₀, hs₀⟩ :=
                  corr_innerN R hsite hinj o o₀ ψ hψ hre hinE hinI v i i' hii hl hs.symm
                cases hR : R'.inner (η j s) with
                | inl e' =>
                    have h1 := o.Gy_link_in_inner_edge R' ϱ η hv i hl hs.symm hR
                    have h2 := o₀.Gy_link_in_inner_edge R' ϱ η hv₀ i' hl₀ hs₀ hR
                    exact ((o₀.Gy R' ϱ η).lean_link_of_inl h2).trans
                      (congrArg (mapLinkI κ (occEdgeN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt))
                        ((o.Gy R' ϱ η).lean_link_of_inl h1)).symm
                | inr t =>
                    exact transferN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt
                      (o.Gy_link_in_inner_slot R' ϱ η hv i hl hs.symm hR)
                      (o₀.Gy_link_in_inner_slot R' ϱ η hv₀ i' hl₀ hs₀ hR)
                      (corr_slotN R hsite hinj o o₀ ψ hψ hre hinE hrt t)
              · obtain ⟨x₀, hy₀, hx₀, hc⟩ :=
                  corr_globalN R hsite hinj o o₀ ψ hψ hre hinE v i i' hii hl hy
                exact transferN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt
                  (o.Gy_link_in_name R' ϱ η hv i hl hy)
                  (o₀.Gy_link_in_name R' ϱ η hv₀ i' hx₀ hy₀) hc
          | inl e =>
              have hu : o.Gx.EdgeUsed (.inl (.inl e)) := ⟨_, o.Gx_link_dn_edge v i hl⟩
              have hl₀ := dlink_corrN R hsite hinj o o₀ ψ hψ hinE v i i' hii hl hu
              have h1 := o.Gy_link_in_edge R' ϱ η hv i hl
              have h2 := o₀.Gy_link_in_edge R' ϱ η hv₀ i' hl₀
              exact ((o₀.Gy R' ϱ η).lean_link_of_inl h2).trans
                (congrArg (mapLinkI κ (occEdgeN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt))
                  ((o.Gy R' ϱ η).lean_link_of_inl h1)).symm
        · obtain rfl : i' = i := Fin.ext hii.symm
          cases hR : R'.port r i' with
          | inl e' =>
              have h1 := o.Gy_link_rn_edge R' ϱ η r i' hR
              have h2 := o₀.Gy_link_rn_edge R' ϱ η r i' hR
              exact ((o₀.Gy R' ϱ η).lean_link_of_inl h2).trans
                (congrArg (mapLinkI κ (occEdgeN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt))
                  ((o.Gy R' ϱ η).lean_link_of_inl h1)).symm
          | inr t =>
              exact transferN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt
                (o.Gy_link_rn_slot R' ϱ η r i' hR) (o₀.Gy_link_rn_slot R' ϱ η r i' hR)
                (corr_slotN R hsite hinj o o₀ ψ hψ hre hinE hrt t)
        · exact z.elim
        · exact transferN R hsite hinj R' ϱ η o o₀ ψ hψ hre hinE hinI hrt
            (o.Gy_link_cn R' ϱ η y i) (o₀.Gy_link_cn R' ϱ η _ i')
            (corr_cN R hsite hinj o o₀ ψ hψ hre hinE y i i' hii)

end OccRN

end Bigraph.Shapes

/-! ## Axiom bounds -/


