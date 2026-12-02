/-
  **The widened CCS check, completeness**: every reaction of an encoded
  closed process of the stage-1 fragment is an encoded reduction
  (`react_complete`, assembled in `Bigraph/CCSFullIff.lean`).

  THE PROOF, in three parts.

  1. **Occurrence determinacy** (generic, for the rules as shapes with
     sites).  Two rule instances in context, `D ◦ (R ∥ id) ◦ d` and
     `D₀ ◦ (R ∥ id) ◦ d₀`, equivalent by a map that fixes the rule's nodes,
     have equivalent reactums.  The parameters and contexts need not be
     equivalent as such: their nodes are told apart inside the equivalence
     (a node below the rule's nodes is the parameter's, any other the
     context's), and so are the edges the reactum uses.
  2. **The occurrence in the process.**  The rule's nodes come back to
     positions of the process; the process is rearranged around them up to
     structural congruence, by explicit isomorphisms that track positions,
     and the CCS reduction is read off.
  3. **A canonical instance.**  For that reduction, the redex is a rule
     instance in an explicit context, by an explicit equivalence that sends
     the positions to the rule's nodes; its reactum is the reduct (as in
     soundness).  Part 1 carries the given reaction to this one.
-/
import Bigraph.CCSFullSound

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-! ## A rule instance in context -/

section Inst

variable {m : Nat} (R : SShape sig m) (a : Nat) {X' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩)
  {K : Iface Nat} (D : Bg sig (ruleFace a X') K)

/-- The rule beside the identity on the parameter's names. -/
abbrev ruleBg : Bg sig ((Iface.ofWidth m).par (Iface.ofNames X')) (ruleFace a X') :=
  par (R.bg a) (id' sig (Iface.ofNames X')) (ruleITO a X' _)

/-- `D ◦ (R ∥ id) ◦ d`. -/
abbrev Gx : Bg sig Iface.origin K := comp D (comp (ruleBg R a (X' := X')) d)

abbrev dN (v : d.V) : (Gx R a d D).V := .inl (.inl v)
abbrev rN (r : R.V) : (Gx R a d D).V := .inl (.inr (.inl r))
abbrev cN (y : D.V) : (Gx R a d D).V := .inr y

/-- Where the context puts its site, as a parent in a composite. -/
abbrev topOf {W : Type} : Parent (W ⊕ D.V) K.width :=
  PlaceGraph.liftR W (D.prnt (.inl ⟨0, Nat.one_pos⟩))

theorem Gx_prnt_dn {v u : d.V} (h : d.prnt (.inr v) = .inl u) :
    (Gx R a d D).prnt (.inr (dN R a d D v)) = .inl (dN R a d D u) := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftL (ruleBg R a (X' := X')).toPlace
    (d.prnt (.inr v))) = _
  rw [h]; rfl

theorem Gx_prnt_dt {v : d.V} {j : Fin m} {r : R.V} (h : d.prnt (.inr v) = .inr j)
    (hs : R.site j = some r) : (Gx R a d D).prnt (.inr (dN R a d D v)) = .inl (rN R a d D r) := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftL (ruleBg R a (X' := X')).toPlace
    (d.prnt (.inr v))) = _
  rw [h]
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ ((ruleBg R a (X' := X')).prnt (.inl j))) = _
  rw [ruleCtx_site a R X' j, SShape.bg_site_some a R hs]
  rfl

theorem Gx_prnt_rn_some {r u : R.V} (h : R.up r = some u) :
    (Gx R a d D).prnt (.inr (rN R a d D r)) = .inl (rN R a d D u) := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ (PlaceGraph.liftT0 0 ((R.bg a).prnt (.inr r)))) = _
  rw [SShape.bg_up_some a R h]
  rfl

theorem Gx_prnt_rn_none {r : R.V} (h : R.up r = none) :
    (Gx R a d D).prnt (.inr (rN R a d D r)) = topOf a D := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ (PlaceGraph.liftT0 0 ((R.bg a).prnt (.inr r)))) = _
  rw [SShape.bg_up_none a R h]
  rfl

theorem Gx_prnt_cn (y : D.V) :
    (Gx R a d D).prnt (.inr (cN R a d D y)) = PlaceGraph.liftR _ (D.prnt (.inr y)) := rfl

/-- The context's link of a parameter name. -/
def pName (x : X'.Elt) : (ruleFace a X').names.Elt :=
  ⟨x.val, NameSet.mem_union_right x.property⟩

/-- …and of the rule's channel. -/
def aName : (ruleFace a X').names.Elt :=
  ⟨a, NameSet.mem_union_left (List.mem_singleton_self a)⟩

theorem Gx_link_dn (v : d.V) (i : Fin (sig.ar (d.ctrl v))) {x : X'.Elt}
    (h : d.link (.inr ⟨v, i⟩) = .inr x) :
    (Gx R a d D).link (.inr ⟨dN R a d D v, i⟩) =
      LinkGraph.liftE1 D.toLink (D.link (.inl (pName a x))) := by
  show LinkGraph.liftE0 D.toLink (LinkGraph.liftE0 (ruleBg R a (X' := X')).toLink
    (d.link (.inr ⟨v, i⟩))) = _
  rw [h]
  have e := par_link_inl_neg (R.bg a) (id' sig (Iface.ofNames X')) (ruleITO a X' _)
    x List.not_mem_nil
  exact (congrArg (fun z => LinkGraph.liftE0 (E₀ := d.E ⊕ (ruleBg R a (X' := X')).E) D.toLink
    (LinkGraph.liftE1 (ruleBg R a (X' := X')).toLink z)) e)

theorem Gx_link_rn (r : R.V) (i : Fin (sig.ar (R.ctl r))) :
    (Gx R a d D).link (.inr ⟨rN R a d D r, i⟩) =
      LinkGraph.liftE1 D.toLink (D.link (.inl (aName a (X' := X')))) := rfl

theorem Gx_link_cn (y : D.V) (i : Fin (sig.ar (D.ctrl y))) :
    (Gx R a d D).link (.inr ⟨cN R a d D y, i⟩) =
      LinkGraph.liftE1 D.toLink (D.link (.inr ⟨y, i⟩)) := rfl

end Inst

/-! ## The reactum instance in context -/

section Reactum

variable {m m' : Nat} (R' : SShape sig m') (ϱ : Fin m' → Fin m) (a : Nat) {X' : NameSet Nat}
  (d : Bg sig Iface.origin ⟨m, X'⟩) (hd : d.NoEdges) {K : Iface Nat} (D : Bg sig (ruleFace a X') K)

/-- `D ◦ (R′ ∥ id) ◦ ϱ(d)`. -/
noncomputable abbrev Gy : Bg sig Iface.origin K := comp D (comp (ruleBg R' a (X' := X')) (inst ϱ d hd))

noncomputable abbrev iN (x : InstV ϱ d) : (Gy R' ϱ a d hd D).V := .inl (.inl x)
noncomputable abbrev rN' (r : R'.V) : (Gy R' ϱ a d hd D).V := .inl (.inr (.inl r))
noncomputable abbrev cN' (y : D.V) : (Gy R' ϱ a d hd D).V := .inr y

theorem Gy_prnt_in_node {j : Fin m'} {v u : d.V} (hv : d.root v = ϱ j)
    (h : d.prnt (.inr v) = .inl u) :
    (Gy R' ϱ a d hd D).prnt (.inr (iN R' ϱ a d hd D ⟨j, v, hv⟩)) =
      .inl (iN R' ϱ a d hd D ⟨j, u, (d.root_parent h).trans hv⟩) := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftL (ruleBg R' a (X' := X')).toPlace
    ((inst ϱ d hd).prnt (.inr ⟨j, v, hv⟩))) = _
  rw [inst_prnt_node ϱ d hd hv h]
  rfl

theorem Gy_prnt_in_top_some {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) {k : Fin m} {r : R'.V}
    (h : d.prnt (.inr v) = .inr k) (hs : R'.site j = some r) :
    (Gy R' ϱ a d hd D).prnt (.inr (iN R' ϱ a d hd D ⟨j, v, hv⟩)) = .inl (rN' R' ϱ a d hd D r) := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftL (ruleBg R' a (X' := X')).toPlace
    ((inst ϱ d hd).prnt (.inr ⟨j, v, hv⟩))) = _
  rw [inst_prnt_top ϱ d hd hv h]
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ ((ruleBg R' a (X' := X')).prnt (.inl j))) = _
  rw [ruleCtx_site a R' X' j, SShape.bg_site_some a R' hs]
  rfl

theorem Gy_prnt_in_top_none {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) {k : Fin m}
    (h : d.prnt (.inr v) = .inr k) (hs : R'.site j = none) :
    (Gy R' ϱ a d hd D).prnt (.inr (iN R' ϱ a d hd D ⟨j, v, hv⟩)) = topOf a D := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftL (ruleBg R' a (X' := X')).toPlace
    ((inst ϱ d hd).prnt (.inr ⟨j, v, hv⟩))) = _
  rw [inst_prnt_top ϱ d hd hv h]
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ ((ruleBg R' a (X' := X')).prnt (.inl j))) = _
  rw [ruleCtx_site a R' X' j, SShape.bg_site_none a R' hs]
  rfl

theorem Gy_prnt_rn_some {r u : R'.V} (h : R'.up r = some u) :
    (Gy R' ϱ a d hd D).prnt (.inr (rN' R' ϱ a d hd D r)) = .inl (rN' R' ϱ a d hd D u) := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ (PlaceGraph.liftT0 0 ((R'.bg a).prnt (.inr r)))) = _
  rw [SShape.bg_up_some a R' h]
  rfl

theorem Gy_prnt_rn_none {r : R'.V} (h : R'.up r = none) :
    (Gy R' ϱ a d hd D).prnt (.inr (rN' R' ϱ a d hd D r)) = topOf a D := by
  show PlaceGraph.liftL D.toPlace (PlaceGraph.liftR _ (PlaceGraph.liftT0 0 ((R'.bg a).prnt (.inr r)))) = _
  rw [SShape.bg_up_none a R' h]
  rfl

theorem Gy_prnt_cn (y : D.V) :
    (Gy R' ϱ a d hd D).prnt (.inr (cN' R' ϱ a d hd D y)) = PlaceGraph.liftR _ (D.prnt (.inr y)) := rfl

theorem Gy_link_in {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) (i : Fin (sig.ar (d.ctrl v)))
    {x : X'.Elt} (h : d.link (.inr ⟨v, i⟩) = .inr x) :
    (Gy R' ϱ a d hd D).link (.inr ⟨iN R' ϱ a d hd D ⟨j, v, hv⟩, i⟩) =
      LinkGraph.liftE1 D.toLink (D.link (.inl (pName a x))) := by
  show LinkGraph.liftE0 D.toLink (LinkGraph.liftE0 (ruleBg R' a (X' := X')).toLink
    ((inst ϱ d hd).link (.inr ⟨⟨j, v, hv⟩, i⟩))) = _
  rw [inst_link ϱ d hd hv i h]
  have e := par_link_inl_neg (R'.bg a) (id' sig (Iface.ofNames X')) (ruleITO a X' _)
    x List.not_mem_nil
  exact (congrArg (fun z => LinkGraph.liftE0 (E₀ := Empty ⊕ (ruleBg R' a (X' := X')).E) D.toLink
    (LinkGraph.liftE1 (ruleBg R' a (X' := X')).toLink z)) e)

theorem Gy_link_rn (r : R'.V) (i : Fin (sig.ar (R'.ctl r))) :
    (Gy R' ϱ a d hd D).link (.inr ⟨rN' R' ϱ a d hd D r, i⟩) =
      LinkGraph.liftE1 D.toLink (D.link (.inl (aName a (X' := X')))) := rfl

theorem Gy_link_cn (y : D.V) (i : Fin (sig.ar (D.ctrl y))) :
    (Gy R' ϱ a d hd D).link (.inr ⟨cN' R' ϱ a d hd D y, i⟩) =
      LinkGraph.liftE1 D.toLink (D.link (.inr ⟨y, i⟩)) := rfl

end Reactum

/-! ## Occurrence determinacy: telling the nodes apart -/

theorem getC_eq {V₁ V₃ : Type} {w : V₁ ⊕ V₃} {y : V₃} (hw : w = .inr y) (h : ∃ y, w = .inr y) :
    getC w h = y := by
  subst hw; rfl

section Classify

variable {m : Nat} (R : SShape sig m) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  {a a₀ : Nat} {X' X₀' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩)
  (d₀ : Bg sig Iface.origin ⟨m, X₀'⟩) {K K₀ : Iface Nat} (D : Bg sig (ruleFace a X') K)
  (D₀ : Bg sig (ruleFace a₀ X₀') K₀) {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso K K₀} (ψ : SupportEquivI ι κ (Gx R a d D).lean (Gx R a₀ d₀ D₀).lean)
  (hψ : ∀ r, ψ.nodeTo (rN R a d D r) = rN R a₀ d₀ D₀ r)

theorem ψ_prnt (x : (Gx R a d D).V) :
    (Gx R a₀ d₀ D₀).prnt (.inr (ψ.nodeTo x)) = mapParentI κ ψ.nodeTo ((Gx R a d D).prnt (.inr x)) :=
  ψ.prnt_eq (.inr x)

include hψ in
theorem ψ_not_rN {x : (Gx R a d D).V} {r : R.V} (h : ψ.nodeTo x = rN R a₀ d₀ D₀ r) :
    x = rN R a d D r :=
  (ψ.node_left x).symm.trans ((congrArg ψ.nodeFrom (h.trans (hψ r).symm)).trans (ψ.node_left _))

include hsite hinj hψ in
/-- **A parameter node goes to a parameter node, in the same region.** -/
theorem classify_d (v : d.V) :
    ∃ v' : d₀.V, ψ.nodeTo (dN R a d D v) = dN R a₀ d₀ D₀ v' ∧ d₀.root v' = d.root v := by
  induction d.acyclic v with
  | intro v _ ih =>
      have hp := ψ_prnt R d d₀ D D₀ ψ (dN R a d D v)
      cases h : d.prnt (.inr v) with
      | inr j =>
          obtain ⟨r, hs⟩ := hsite j
          rw [Gx_prnt_dt R a d D h hs] at hp
          change _ = Sum.inl (ψ.nodeTo (rN R a d D r)) at hp
          rw [hψ r] at hp
          generalize hw : ψ.nodeTo (dN R a d D v) = w at hp
          rcases w with (v' | r' | x) | y
          · refine ⟨v', rfl, ?_⟩
            cases h' : d₀.prnt (.inr v') with
            | inl u' => rw [Gx_prnt_dn R a₀ d₀ D₀ h'] at hp; cases hp
            | inr j' =>
                obtain ⟨r', hs'⟩ := hsite j'
                rw [Gx_prnt_dt R a₀ d₀ D₀ h' hs'] at hp
                have hr : r' = r := by cases hp; rfl
                subst hr
                rw [root_top _ h', root_top _ h, hinj j' j r' hs' hs]
          · have := ψ_not_rN R d d₀ D D₀ ψ hψ hw
            cases this
          · exact x.elim
          · change PlaceGraph.liftR _ (D₀.prnt (.inr y)) = _ at hp
            cases hD : D₀.prnt (.inr y) <;> rw [hD] at hp <;> cases hp
      | inl u =>
          obtain ⟨u', hu', hr⟩ := ih u h
          rw [Gx_prnt_dn R a d D h] at hp
          change _ = Sum.inl (ψ.nodeTo (dN R a d D u)) at hp
          rw [hu'] at hp
          generalize hw : ψ.nodeTo (dN R a d D v) = w at hp
          rcases w with (v' | r' | x) | y
          · refine ⟨v', rfl, ?_⟩
            cases h' : d₀.prnt (.inr v') with
            | inl u'' =>
                rw [Gx_prnt_dn R a₀ d₀ D₀ h'] at hp
                have hu : u'' = u' := by cases hp; rfl
                subst hu
                rw [← root_parent _ h', hr, root_parent _ h]
            | inr j' =>
                obtain ⟨r', hs'⟩ := hsite j'
                rw [Gx_prnt_dt R a₀ d₀ D₀ h' hs'] at hp
                cases hp
          · have := ψ_not_rN R d d₀ D D₀ ψ hψ hw
            cases this
          · exact x.elim
          · change PlaceGraph.liftR _ (D₀.prnt (.inr y)) = _ at hp
            cases hD : D₀.prnt (.inr y) <;> rw [hD] at hp <;> cases hp

include hsite hψ in
/-- **A context node goes to a context node.** -/
theorem classify_c (y : D.V) : ∃ y' : D₀.V, ψ.nodeTo (cN R a d D y) = cN R a₀ d₀ D₀ y' := by
  induction D.acyclic y with
  | intro y _ ih =>
      have hp := ψ_prnt R d d₀ D D₀ ψ (cN R a d D y)
      rw [Gx_prnt_cn] at hp
      generalize hw : ψ.nodeTo (cN R a d D y) = w at hp
      rcases w with (v' | r' | x) | y'
      · cases h : D.prnt (.inr y) with
        | inl y₁ =>
            obtain ⟨y₁', hy₁'⟩ := ih y₁ h
            rw [h] at hp
            change _ = Sum.inl (ψ.nodeTo (cN R a d D y₁)) at hp
            rw [hy₁'] at hp
            cases h' : d₀.prnt (.inr v') with
            | inl u => rw [Gx_prnt_dn R a₀ d₀ D₀ h'] at hp; cases hp
            | inr j =>
                obtain ⟨r, hs⟩ := hsite j
                rw [Gx_prnt_dt R a₀ d₀ D₀ h' hs] at hp
                cases hp
        | inr k =>
            rw [h] at hp
            cases h' : d₀.prnt (.inr v') with
            | inl u => rw [Gx_prnt_dn R a₀ d₀ D₀ h'] at hp; cases hp
            | inr j =>
                obtain ⟨r, hs⟩ := hsite j
                rw [Gx_prnt_dt R a₀ d₀ D₀ h' hs] at hp
                cases hp
      · have := ψ_not_rN R d d₀ D D₀ ψ hψ hw
        cases this
      · exact x.elim
      · exact ⟨y', rfl⟩

end Classify

/-! ## Occurrence determinacy: the maps -/

section Maps

variable {m : Nat} (R : SShape sig m) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  {a a₀ : Nat} {X' X₀' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩)
  (d₀ : Bg sig Iface.origin ⟨m, X₀'⟩) {K K₀ : Iface Nat} (D : Bg sig (ruleFace a X') K)
  (D₀ : Bg sig (ruleFace a₀ X₀') K₀) {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso K K₀} (ψ : SupportEquivI ι κ (Gx R a d D).lean (Gx R a₀ d₀ D₀).lean)
  (hψ : ∀ r, ψ.nodeTo (rN R a d D r) = rN R a₀ d₀ D₀ r)

/-- The parameter node a parameter node goes to. -/
def dmap (v : d.V) : d₀.V :=
  getD (ψ.nodeTo (dN R a d D v))
    (let ⟨v', h, _⟩ := classify_d R hsite hinj d d₀ D D₀ ψ hψ v; ⟨v', h⟩)

/-- The context node a context node goes to. -/
def cmap (y : D.V) : D₀.V :=
  getC (ψ.nodeTo (cN R a d D y)) (classify_c R hsite d d₀ D D₀ ψ hψ y)

theorem dmap_spec (v : d.V) :
    dN R a₀ d₀ D₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v) = ψ.nodeTo (dN R a d D v) :=
  getD_spec _ _

theorem cmap_spec (y : D.V) :
    cN R a₀ d₀ D₀ (cmap R hsite d d₀ D D₀ ψ hψ y) = ψ.nodeTo (cN R a d D y) :=
  getC_spec _ _

theorem dmap_root (v : d.V) : d₀.root (dmap R hsite hinj d d₀ D D₀ ψ hψ v) = d.root v := by
  obtain ⟨v', h, hr⟩ := classify_d R hsite hinj d d₀ D D₀ ψ hψ v
  unfold dmap
  rw [getD_eq h]
  exact hr

theorem dmap_prnt_node {v u : d.V} (h : d.prnt (.inr v) = .inl u) :
    d₀.prnt (.inr (dmap R hsite hinj d d₀ D D₀ ψ hψ v)) = .inl (dmap R hsite hinj d d₀ D D₀ ψ hψ u) := by
  have hp := ψ_prnt R d d₀ D D₀ ψ (dN R a d D v)
  rw [Gx_prnt_dn R a d D h, ← dmap_spec R hsite hinj d d₀ D D₀ ψ hψ v] at hp
  change _ = Sum.inl (ψ.nodeTo (dN R a d D u)) at hp
  rw [← dmap_spec R hsite hinj d d₀ D D₀ ψ hψ u] at hp
  cases h' : d₀.prnt (.inr (dmap R hsite hinj d d₀ D D₀ ψ hψ v)) with
  | inl u'' => rw [Gx_prnt_dn R a₀ d₀ D₀ h'] at hp; cases hp; rfl
  | inr j =>
      obtain ⟨r, hs⟩ := hsite j
      rw [Gx_prnt_dt R a₀ d₀ D₀ h' hs] at hp; cases hp

theorem dmap_prnt_top {v : d.V} {j : Fin m} (h : d.prnt (.inr v) = .inr j) :
    d₀.prnt (.inr (dmap R hsite hinj d d₀ D D₀ ψ hψ v)) = .inr j := by
  obtain ⟨r, hs⟩ := hsite j
  have hp := ψ_prnt R d d₀ D D₀ ψ (dN R a d D v)
  rw [Gx_prnt_dt R a d D h hs, ← dmap_spec R hsite hinj d d₀ D D₀ ψ hψ v] at hp
  change _ = Sum.inl (ψ.nodeTo (rN R a d D r)) at hp
  rw [hψ r] at hp
  cases h' : d₀.prnt (.inr (dmap R hsite hinj d d₀ D D₀ ψ hψ v)) with
  | inl u'' => rw [Gx_prnt_dn R a₀ d₀ D₀ h'] at hp; cases hp
  | inr j' =>
      obtain ⟨r', hs'⟩ := hsite j'
      rw [Gx_prnt_dt R a₀ d₀ D₀ h' hs'] at hp
      have hr : r' = r := by cases hp; rfl
      subst hr
      rw [hinj j' j r' hs' hs]

theorem cmap_prnt_node {y y₁ : D.V} (h : D.prnt (.inr y) = .inl y₁) :
    D₀.prnt (.inr (cmap R hsite d d₀ D D₀ ψ hψ y)) = .inl (cmap R hsite d d₀ D D₀ ψ hψ y₁) := by
  have hp := ψ_prnt R d d₀ D D₀ ψ (cN R a d D y)
  rw [Gx_prnt_cn, h, ← cmap_spec R hsite d d₀ D D₀ ψ hψ y] at hp
  change _ = Sum.inl (ψ.nodeTo (cN R a d D y₁)) at hp
  rw [← cmap_spec R hsite d d₀ D D₀ ψ hψ y₁, Gx_prnt_cn] at hp
  cases h' : D₀.prnt (.inr (cmap R hsite d d₀ D D₀ ψ hψ y)) with
  | inl z => rw [h'] at hp; cases hp; rfl
  | inr k => rw [h'] at hp; cases hp

theorem cmap_prnt_root {y : D.V} {k : Fin K.width} (h : D.prnt (.inr y) = .inr k) :
    D₀.prnt (.inr (cmap R hsite d d₀ D D₀ ψ hψ y)) = .inr (κ.siteTo k) := by
  have hp := ψ_prnt R d d₀ D D₀ ψ (cN R a d D y)
  rw [Gx_prnt_cn, h, ← cmap_spec R hsite d d₀ D D₀ ψ hψ y, Gx_prnt_cn] at hp
  cases h' : D₀.prnt (.inr (cmap R hsite d d₀ D D₀ ψ hψ y)) with
  | inl z => rw [h'] at hp; cases hp
  | inr k' => rw [h'] at hp; cases hp; rfl

include hψ in
/-- Where the two contexts put their sites correspond. -/
theorem site_node {r : R.V} (hr : R.up r = none) {y : D.V}
    (h : D.prnt (.inl ⟨0, Nat.one_pos⟩) = .inl y) :
    D₀.prnt (.inl ⟨0, Nat.one_pos⟩) = .inl (cmap R hsite d d₀ D D₀ ψ hψ y) := by
  have hp := ψ_prnt R d d₀ D D₀ ψ (rN R a d D r)
  rw [Gx_prnt_rn_none R a d D hr, hψ r, Gx_prnt_rn_none R a₀ d₀ D₀ hr] at hp
  change PlaceGraph.liftR _ (D₀.prnt _) = mapParentI κ ψ.nodeTo (PlaceGraph.liftR _ (D.prnt _)) at hp
  rw [h] at hp
  change _ = Sum.inl (ψ.nodeTo (cN R a d D y)) at hp
  rw [← cmap_spec R hsite d d₀ D D₀ ψ hψ y] at hp
  cases h' : D₀.prnt (.inl ⟨0, Nat.one_pos⟩) with
  | inl z => rw [h'] at hp; cases hp; rfl
  | inr k => rw [h'] at hp; cases hp

include hψ in
theorem site_root {r : R.V} (hr : R.up r = none) {k : Fin K.width}
    (h : D.prnt (.inl ⟨0, Nat.one_pos⟩) = .inr k) :
    D₀.prnt (.inl ⟨0, Nat.one_pos⟩) = .inr (κ.siteTo k) := by
  have hp := ψ_prnt R d d₀ D D₀ ψ (rN R a d D r)
  rw [Gx_prnt_rn_none R a d D hr, hψ r, Gx_prnt_rn_none R a₀ d₀ D₀ hr] at hp
  change PlaceGraph.liftR _ (D₀.prnt _) = mapParentI κ ψ.nodeTo (PlaceGraph.liftR _ (D.prnt _)) at hp
  rw [h] at hp
  cases h' : D₀.prnt (.inl ⟨0, Nat.one_pos⟩) with
  | inl z => rw [h'] at hp; cases hp
  | inr k' => rw [h'] at hp; cases hp; rfl

end Maps

/-! ## Occurrence determinacy: links and edges -/

/-- The name a parameter's port links to. -/
def dname {m : Nat} {X' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩) (hd : d.NoEdges)
    (v : d.V) (i : Fin (sig.ar (d.ctrl v))) : X'.Elt :=
  match h : d.link (.inr ⟨v, i⟩) with
  | .inl e => (hd e ⟨_, h⟩).elim
  | .inr x => x

theorem dname_spec {m : Nat} {X' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩) (hd : d.NoEdges)
    (v : d.V) (i : Fin (sig.ar (d.ctrl v))) : d.link (.inr ⟨v, i⟩) = .inr (dname d hd v i) := by
  unfold dname
  split
  · next e h => exact (hd e ⟨_, h⟩).elim
  · next x h => exact h

theorem liftE1_ne_inl_inl {G₀ : Type} {J K : Iface Nat} {E₀ : Type} (A : LinkGraph sig J.names K.names)
    (l : A.E ⊕ K.names.Elt) (e : G₀) :
    LinkGraph.liftE1 (E₀ := G₀ ⊕ E₀) A l ≠ .inl (.inl (.inl e)) := by
  cases l <;> intro h <;> cases h

/-- The edges of a rule instance in context that anything uses are the
    context's: the parameter's are unused and the rule has none. -/
theorem used_inr {m : Nat} (R : SShape sig m) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨m, X'⟩) (hd : d.NoEdges) {K : Iface Nat} (D : Bg sig (ruleFace a X') K) :
    ∀ x : (Gx R a d D).E, (Gx R a d D).EdgeUsed x → ∃ e, x = .inr e
  | .inl (.inl e'), ⟨p, hp⟩ => by
      rcases p with x | ⟨w, i⟩
      · exact absurd x.property List.not_mem_nil
      · rcases w with (v | r | z) | y
        · rw [Gx_link_dn R a d D v i (dname_spec d hd v i)] at hp
          cases hl : D.link (.inl (pName a (dname d hd v i))) <;> rw [hl] at hp <;> cases hp
        · rw [Gx_link_rn R a d D r i] at hp
          cases hl : D.link (.inl (aName a (X' := X'))) <;> rw [hl] at hp <;> cases hp
        · exact z.elim
        · rw [Gx_link_cn R a d D y i] at hp
          cases hl : D.link (.inr ⟨y, i⟩) <;> rw [hl] at hp <;> cases hp
  | .inl (.inr (.inl z)), _ => z.elim
  | .inl (.inr (.inr z)), _ => z.elim
  | .inr e, _ => ⟨e, rfl⟩

section Links

variable {m : Nat} (R : SShape sig m) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  {a a₀ : Nat} {X' X₀' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩)
  (d₀ : Bg sig Iface.origin ⟨m, X₀'⟩) (hd₀ : d₀.NoEdges) {K K₀ : Iface Nat}
  (D : Bg sig (ruleFace a X') K) (D₀ : Bg sig (ruleFace a₀ X₀') K₀)
  {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso K K₀} (ψ : SupportEquivI ι κ (Gx R a d D).lean (Gx R a₀ d₀ D₀).lean)

/-- The context edge a used context edge goes to. -/
def emap (e : D.E) (hu : (Gx R a d D).EdgeUsed (.inr e)) : D₀.E :=
  getC (ψ.edgeTo ⟨.inr e, hu⟩).val (used_inr R a₀ d₀ hd₀ D₀ _ (ψ.edgeTo ⟨.inr e, hu⟩).property)

theorem emap_spec (e : D.E) (hu : (Gx R a d D).EdgeUsed (.inr e)) :
    Sum.inr (emap R d d₀ hd₀ D D₀ ψ e hu) = (ψ.edgeTo ⟨.inr e, hu⟩).val :=
  getC_spec _ _

/-- **Corresponding ports reach corresponding links of the contexts.** -/
theorem link_corr {p : (Iface.origin : Iface Nat).names.Elt ⊕ Port sig (Gx R a d D).V (Gx R a d D).ctrl}
    {q : (Iface.origin : Iface Nat).names.Elt ⊕ Port sig (Gx R a₀ d₀ D₀).V (Gx R a₀ d₀ D₀).ctrl}
    (hpq : SamePointI ι ψ.nodeTo p q) {ζ : (ruleFace a X').names.Elt ⊕ Port sig D.V D.ctrl}
    {ζ₀ : (ruleFace a₀ X₀').names.Elt ⊕ Port sig D₀.V D₀.ctrl}
    (hp : (Gx R a d D).link p = LinkGraph.liftE1 D.toLink (D.link ζ))
    (hq : (Gx R a₀ d₀ D₀).link q = LinkGraph.liftE1 D₀.toLink (D₀.link ζ₀)) :
    (∀ z, D.link ζ = .inr z → D₀.link ζ₀ = .inr (κ.nameTo z)) ∧
      (∀ e, D.link ζ = .inl e → ∃ hu, D₀.link ζ₀ = .inl (emap R d d₀ hd₀ D D₀ ψ e hu)) := by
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
        Sum.inl (Sum.inr (emap R d d₀ hd₀ D D₀ ψ e ⟨p, hp⟩)) :=
      h'.symm.trans (congrArg Sum.inl (emap_spec R d d₀ hd₀ D D₀ ψ e ⟨p, hp⟩).symm)
    cases hl : D₀.link ζ₀ with
    | inl e' => rw [hl] at h''; cases h''; rfl
    | inr z => rw [hl] at h''; cases h''

end Links

/-! ## Occurrence determinacy -/

theorem liftE1_inr {E₀ : Type} {J K : Iface Nat} (A : LinkGraph sig J.names K.names)
    {l : A.E ⊕ K.names.Elt} {z : K.names.Elt} (h : LinkGraph.liftE1 (E₀ := E₀) A l = .inr z) :
    l = .inr z := by
  cases l with
  | inl e' => cases h
  | inr z' => cases h; rfl

section Occ

variable {m m' : Nat} (R : SShape sig m) (hsite : ∀ j, ∃ r, R.site j = some r)
  (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
  (R' : SShape sig m') (ϱ : Fin m' → Fin m)
  {a a₀ : Nat} {X' X₀' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩) (hd : d.NoEdges)
  (d₀ : Bg sig Iface.origin ⟨m, X₀'⟩) (hd₀ : d₀.NoEdges) {K K₀ : Iface Nat}
  (D : Bg sig (ruleFace a X') K) (D₀ : Bg sig (ruleFace a₀ X₀') K₀)
  {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso K K₀} (ψ : SupportEquivI ι κ (Gx R a d D).lean (Gx R a₀ d₀ D₀).lean)
  (hψ : ∀ r, ψ.nodeTo (rN R a d D r) = rN R a₀ d₀ D₀ r)

include hψ in
theorem hψ_symm (r : R.V) : ψ.symm.nodeTo (rN R a₀ d₀ D₀ r) = rN R a d D r :=
  (congrArg ψ.nodeFrom (hψ r).symm).trans (ψ.node_left _)

theorem dmap_inv (v : d.V) :
    dmap R hsite hinj d₀ d D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ)
      (dmap R hsite hinj d d₀ D D₀ ψ hψ v) = v := by
  have h := dmap_spec R hsite hinj d₀ d D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ)
    (dmap R hsite hinj d d₀ D D₀ ψ hψ v)
  rw [show ψ.symm.nodeTo (dN R a₀ d₀ D₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v)) = dN R a d D v from
    (congrArg ψ.nodeFrom (dmap_spec R hsite hinj d d₀ D D₀ ψ hψ v)).trans (ψ.node_left _)] at h
  exact Sum.inl.inj (Sum.inl.inj h)

theorem cmap_inv (y : D.V) :
    cmap R hsite d₀ d D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ) (cmap R hsite d d₀ D D₀ ψ hψ y) = y := by
  have h := cmap_spec R hsite d₀ d D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ)
    (cmap R hsite d d₀ D D₀ ψ hψ y)
  rw [show ψ.symm.nodeTo (cN R a₀ d₀ D₀ (cmap R hsite d d₀ D D₀ ψ hψ y)) = cN R a d D y from
    (congrArg ψ.nodeFrom (cmap_spec R hsite d d₀ D D₀ ψ hψ y)).trans (ψ.node_left _)] at h
  exact Sum.inr.inj h

theorem dmap_ctrl (v : d.V) : d₀.ctrl (dmap R hsite hinj d d₀ D D₀ ψ hψ v) = d.ctrl v := by
  have h := ψ.ctrl_eq (dN R a d D v)
  rw [← dmap_spec R hsite hinj d d₀ D D₀ ψ hψ v] at h
  exact h

theorem cmap_ctrl (y : D.V) : D₀.ctrl (cmap R hsite d d₀ D D₀ ψ hψ y) = D.ctrl y := by
  have h := ψ.ctrl_eq (cN R a d D y)
  rw [← cmap_spec R hsite d d₀ D D₀ ψ hψ y] at h
  exact h

/-- The reactum's nodes, carried across. -/
noncomputable def occTo : (Gy R' ϱ a d hd D).V → (Gy R' ϱ a₀ d₀ hd₀ D₀).V
  | .inl (.inl ⟨j, v, hv⟩) => .inl (.inl ⟨j, dmap R hsite hinj d d₀ D D₀ ψ hψ v,
      (dmap_root R hsite hinj d d₀ D D₀ ψ hψ v).trans hv⟩)
  | .inl (.inr (.inl r)) => .inl (.inr (.inl r))
  | .inl (.inr (.inr x)) => x.elim
  | .inr y => .inr (cmap R hsite d d₀ D D₀ ψ hψ y)

/-- Corresponding parameter ports reach corresponding context links. -/
theorem corr_d (v : d.V) (i : Fin (sig.ar (d.ctrl v)))
    (i₀ : Fin (sig.ar (d₀.ctrl (dmap R hsite hinj d d₀ D D₀ ψ hψ v)))) (hi : i.val = i₀.val) :
    (∀ z, D.link (.inl (pName a (dname d hd v i))) = .inr z →
      D₀.link (.inl (pName a₀ (dname d₀ hd₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v) i₀))) =
        .inr (κ.nameTo z)) ∧
    (∀ e, D.link (.inl (pName a (dname d hd v i))) = .inl e → ∃ hu,
      D₀.link (.inl (pName a₀ (dname d₀ hd₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v) i₀))) =
        .inl (emap R d d₀ hd₀ D D₀ ψ e hu)) :=
  link_corr R d d₀ hd₀ D D₀ ψ
    (SamePointI.port (ι := ι) (f := ψ.nodeTo) (dN R a d D v)
      (dN R a₀ d₀ D₀ (dmap R hsite hinj d d₀ D D₀ ψ hψ v))
      (dmap_spec R hsite hinj d d₀ D D₀ ψ hψ v).symm i i₀ hi)
    (Gx_link_dn R a d D v i (dname_spec d hd v i))
    (Gx_link_dn R a₀ d₀ D₀ _ i₀ (dname_spec d₀ hd₀ _ i₀))

include hψ in
theorem corr_r (r : R.V) (i : Fin (sig.ar (R.ctl r))) :
    (∀ z, D.link (.inl (aName a (X' := X'))) = .inr z →
      D₀.link (.inl (aName a₀ (X' := X₀'))) = .inr (κ.nameTo z)) ∧
    (∀ e, D.link (.inl (aName a (X' := X'))) = .inl e → ∃ hu,
      D₀.link (.inl (aName a₀ (X' := X₀'))) = .inl (emap R d d₀ hd₀ D D₀ ψ e hu)) :=
  link_corr R d d₀ hd₀ D D₀ ψ
    (SamePointI.port (ι := ι) (f := ψ.nodeTo) (rN R a d D r) (rN R a₀ d₀ D₀ r) (hψ r) i i rfl)
    (Gx_link_rn R a d D r i) (Gx_link_rn R a₀ d₀ D₀ r i)

theorem corr_c (y : D.V) (i : Fin (sig.ar (D.ctrl y)))
    (i₀ : Fin (sig.ar (D₀.ctrl (cmap R hsite d d₀ D D₀ ψ hψ y)))) (hi : i.val = i₀.val) :
    (∀ z, D.link (.inr ⟨y, i⟩) = .inr z →
      D₀.link (.inr ⟨cmap R hsite d d₀ D D₀ ψ hψ y, i₀⟩) = .inr (κ.nameTo z)) ∧
    (∀ e, D.link (.inr ⟨y, i⟩) = .inl e → ∃ hu,
      D₀.link (.inr ⟨cmap R hsite d d₀ D D₀ ψ hψ y, i₀⟩) = .inl (emap R d d₀ hd₀ D D₀ ψ e hu)) :=
  link_corr R d d₀ hd₀ D D₀ ψ
    (SamePointI.port (ι := ι) (f := ψ.nodeTo) (cN R a d D y)
      (cN R a₀ d₀ D₀ (cmap R hsite d d₀ D D₀ ψ hψ y))
      (cmap_spec R hsite d d₀ D D₀ ψ hψ y).symm i i₀ hi)
    (Gx_link_cn R a d D y i) (Gx_link_cn R a₀ d₀ D₀ _ i₀)

/-- The reactum's edges are the context's. -/
noncomputable def gyE : (Gy R' ϱ a d hd D).E → D.E
  | .inl (.inl x) => x.elim
  | .inl (.inr (.inl x)) => x.elim
  | .inl (.inr (.inr x)) => x.elim
  | .inr e => e

theorem gy_used_inr : ∀ (x : (Gy R' ϱ a d hd D).E), (Gy R' ϱ a d hd D).EdgeUsed x →
    (Gy R' ϱ a d hd D).EdgeUsed (.inr (gyE R' ϱ d hd D x))
  | .inl (.inl x), _ => x.elim
  | .inl (.inr (.inl x)), _ => x.elim
  | .inl (.inr (.inr x)), _ => x.elim
  | .inr _, h => h

theorem gyE_spec : ∀ (x : (Gy R' ϱ a d hd D).E), Sum.inr (gyE R' ϱ d hd D x) = x
  | .inl (.inl x) => x.elim
  | .inl (.inr (.inl x)) => x.elim
  | .inl (.inr (.inr x)) => x.elim
  | .inr _ => rfl

variable (rport : R.V) (iport : Fin (sig.ar (R.ctl rport)))

include hd rport iport in
/-- An edge the reactum uses, the redex uses. -/
theorem gx_used (e : D.E) (h : (Gy R' ϱ a d hd D).EdgeUsed (.inr e)) :
    (Gx R a d D).EdgeUsed (.inr e) := by
  obtain ⟨p, hp⟩ := h
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (⟨j, v, hv⟩ | r | z) | y
    · replace hp := (Gy_link_in R' ϱ a d hd D hv i (dname_spec d hd v i)).symm.trans hp
      refine ⟨.inr ⟨dN R a d D v, i⟩, (Gx_link_dn R a d D v i (dname_spec d hd v i)).trans ?_⟩
      rw [liftE1_inl_inr _ hp]; rfl
    · replace hp := (Gy_link_rn R' ϱ a d hd D r i).symm.trans hp
      refine ⟨.inr ⟨rN R a d D rport, iport⟩, (Gx_link_rn R a d D rport iport).trans ?_⟩
      rw [liftE1_inl_inr _ hp]; rfl
    · exact z.elim
    · replace hp := (Gy_link_cn R' ϱ a d hd D y i).symm.trans hp
      refine ⟨.inr ⟨cN R a d D y, i⟩, (Gx_link_cn R a d D y i).trans ?_⟩
      rw [liftE1_inl_inr _ hp]; rfl

include hsite hinj hψ rport iport in
/-- …and its image the other reactum uses. -/
theorem gy₀_used (e : D.E) (hu : (Gx R a d D).EdgeUsed (.inr e))
    (h : (Gy R' ϱ a d hd D).EdgeUsed (.inr e)) :
    (Gy R' ϱ a₀ d₀ hd₀ D₀).EdgeUsed (.inr (emap R d d₀ hd₀ D D₀ ψ e hu)) := by
  obtain ⟨p, hp⟩ := h
  rcases p with x | ⟨w, i⟩
  · exact absurd x.property List.not_mem_nil
  · rcases w with (⟨j, v, hv⟩ | r | z) | y
    · replace hp := (Gy_link_in R' ϱ a d hd D hv i (dname_spec d hd v i)).symm.trans hp
      let i₀ : Fin (sig.ar (d₀.ctrl (dmap R hsite hinj d d₀ D D₀ ψ hψ v))) :=
        Fin.cast (congrArg sig.ar (dmap_ctrl R hsite hinj d d₀ D D₀ ψ hψ v).symm) i
      obtain ⟨_, h₀⟩ := (corr_d R hsite hinj d hd d₀ hd₀ D D₀ ψ hψ v i i₀ rfl).2 e
        (liftE1_inl_inr _ hp)
      refine ⟨.inr ⟨iN R' ϱ a₀ d₀ hd₀ D₀ ⟨j, dmap R hsite hinj d d₀ D D₀ ψ hψ v,
        (dmap_root R hsite hinj d d₀ D D₀ ψ hψ v).trans hv⟩, i₀⟩, ?_⟩
      exact (Gy_link_in R' ϱ a₀ d₀ hd₀ D₀ _ i₀ (dname_spec d₀ hd₀ _ i₀)).trans (by rw [h₀]; rfl)
    · replace hp := (Gy_link_rn R' ϱ a d hd D r i).symm.trans hp
      obtain ⟨_, h₀⟩ := (corr_r R d d₀ hd₀ D D₀ ψ hψ rport iport).2 e (liftE1_inl_inr _ hp)
      refine ⟨.inr ⟨rN' R' ϱ a₀ d₀ hd₀ D₀ r, i⟩, ?_⟩
      exact (Gy_link_rn R' ϱ a₀ d₀ hd₀ D₀ r i).trans (by rw [h₀]; rfl)
    · exact z.elim
    · replace hp := (Gy_link_cn R' ϱ a d hd D y i).symm.trans hp
      let i₀ : Fin (sig.ar (D₀.ctrl (cmap R hsite d d₀ D D₀ ψ hψ y))) :=
        Fin.cast (congrArg sig.ar (cmap_ctrl R hsite d d₀ D D₀ ψ hψ y).symm) i
      obtain ⟨_, h₀⟩ := (corr_c R hsite d d₀ hd₀ D D₀ ψ hψ y i i₀ rfl).2 e (liftE1_inl_inr _ hp)
      refine ⟨.inr ⟨cN' R' ϱ a₀ d₀ hd₀ D₀ (cmap R hsite d d₀ D D₀ ψ hψ y), i₀⟩, ?_⟩
      exact (Gy_link_cn R' ϱ a₀ d₀ hd₀ D₀ _ i₀).trans (by rw [h₀]; rfl)

/-- The reactum's used edges, carried across. -/
noncomputable def occEdge (x : (Gy R' ϱ a d hd D).Used) : (Gy R' ϱ a₀ d₀ hd₀ D₀).Used :=
  ⟨.inr (emap R d d₀ hd₀ D D₀ ψ (gyE R' ϱ d hd D x.val)
      (gx_used R R' ϱ d hd D rport iport _ (gy_used_inr R' ϱ d hd D x.val x.property))),
    gy₀_used R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rport iport _ _
      (gy_used_inr R' ϱ d hd D x.val x.property)⟩

theorem emap_inv (e : D.E) (hu : (Gx R a d D).EdgeUsed (.inr e)) (hu') :
    emap R d₀ d hd D₀ D ψ.symm (emap R d d₀ hd₀ D D₀ ψ e hu) hu' = e := by
  have h1 := emap_spec R d₀ d hd D₀ D ψ.symm (emap R d d₀ hd₀ D D₀ ψ e hu) hu'
  have h2 : (⟨.inr (emap R d d₀ hd₀ D D₀ ψ e hu), hu'⟩ : (Gx R a₀ d₀ D₀).Used) =
      ψ.edgeTo ⟨.inr e, hu⟩ := Subtype.ext (emap_spec R d d₀ hd₀ D D₀ ψ e hu)
  have h3 : ψ.symm.edgeTo ⟨.inr (emap R d d₀ hd₀ D D₀ ψ e hu), hu'⟩ = ⟨.inr e, hu⟩ := by
    show ψ.edgeFrom _ = _
    rw [h2]
    exact ψ.edge_left _
  rw [h3] at h1
  exact Sum.inr.inj h1

/-- **Links transfer**: ports whose context links correspond link
    correspondingly in the reactums. -/
theorem transfer {p : (Iface.origin : Iface Nat).names.Elt ⊕ Port sig (Gy R' ϱ a d hd D).V (Gy R' ϱ a d hd D).ctrl}
    {q : (Iface.origin : Iface Nat).names.Elt ⊕ Port sig (Gy R' ϱ a₀ d₀ hd₀ D₀).V (Gy R' ϱ a₀ d₀ hd₀ D₀).ctrl}
    {ζ : (ruleFace a X').names.Elt ⊕ Port sig D.V D.ctrl}
    {ζ₀ : (ruleFace a₀ X₀').names.Elt ⊕ Port sig D₀.V D₀.ctrl}
    (hp : (Gy R' ϱ a d hd D).link p = LinkGraph.liftE1 D.toLink (D.link ζ))
    (hq : (Gy R' ϱ a₀ d₀ hd₀ D₀).link q = LinkGraph.liftE1 D₀.toLink (D₀.link ζ₀))
    (hc : (∀ z, D.link ζ = .inr z → D₀.link ζ₀ = .inr (κ.nameTo z)) ∧
      (∀ e, D.link ζ = .inl e → ∃ hu, D₀.link ζ₀ = .inl (emap R d d₀ hd₀ D D₀ ψ e hu))) :
    (Gy R' ϱ a₀ d₀ hd₀ D₀).lean.link q =
      mapLinkI κ (occEdge R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rport iport)
        ((Gy R' ϱ a d hd D).lean.link p) := by
  cases hl : D.link ζ with
  | inr z =>
      have h1 : (Gy R' ϱ a d hd D).link p = .inr z := hp.trans (by rw [hl]; rfl)
      have h2 : (Gy R' ϱ a₀ d₀ hd₀ D₀).link q = .inr (κ.nameTo z) :=
        hq.trans (by rw [hc.1 z hl]; rfl)
      exact ((Gy R' ϱ a₀ d₀ hd₀ D₀).lean_link_of_inr h2).trans
        (congrArg (mapLinkI κ (occEdge R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rport iport))
          ((Gy R' ϱ a d hd D).lean_link_of_inr h1)).symm
  | inl e =>
      obtain ⟨hu, h0⟩ := hc.2 e hl
      have h1 : (Gy R' ϱ a d hd D).link p = .inl (.inr e) := hp.trans (by rw [hl]; rfl)
      have h2 : (Gy R' ϱ a₀ d₀ hd₀ D₀).link q = .inl (.inr (emap R d d₀ hd₀ D D₀ ψ e hu)) :=
        hq.trans (by rw [h0]; rfl)
      exact ((Gy R' ϱ a₀ d₀ hd₀ D₀).lean_link_of_inl h2).trans
        (congrArg (mapLinkI κ (occEdge R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rport iport))
          ((Gy R' ϱ a d hd D).lean_link_of_inl h1)).symm

variable (rtop : R.V) (htop : R.up rtop = none)

include htop in
/-- The two contexts' sites, read in the reactums. -/
theorem top_corr :
    (topOf a₀ D₀ : Parent (Gy R' ϱ a₀ d₀ hd₀ D₀).V K₀.width) =
      mapParentI κ (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ)
        (topOf a D : Parent (Gy R' ϱ a d hd D).V K.width) := by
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
/-- **Occurrence determinacy**: the reactums of two equivalent rule
    instances, the equivalence fixing the rule's nodes, are equivalent. -/
noncomputable def occEquiv : SupportEquivI ι κ (Gy R' ϱ a d hd D).lean (Gy R' ϱ a₀ d₀ hd₀ D₀).lean where
  nodeTo := occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ
  nodeFrom := occTo R hsite hinj R' ϱ d₀ hd₀ d hd D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ)
  edgeTo := occEdge R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rport iport
  edgeFrom := occEdge R hsite hinj R' ϱ d₀ hd₀ d hd D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ) rport iport
  node_left := fun
    | .inl (.inl ⟨j, v, hv⟩) => congrArg (fun z => (Sum.inl (Sum.inl z) : (Gy R' ϱ a d hd D).V))
        (instV_eq ϱ d _ _ (dmap_inv R hsite hinj d d₀ D D₀ ψ hψ v))
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
    | .inr y => congrArg Sum.inr (cmap_inv R hsite d d₀ D D₀ ψ hψ y)
  node_right := fun
    | .inl (.inl ⟨j, v, hv⟩) => congrArg (fun z => (Sum.inl (Sum.inl z) : (Gy R' ϱ a₀ d₀ hd₀ D₀).V))
        (instV_eq ϱ d₀ _ _ (dmap_inv R hsite hinj d₀ d D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ) v))
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
    | .inr y => congrArg Sum.inr (cmap_inv R hsite d₀ d D₀ D ψ.symm (hψ_symm R d d₀ D D₀ ψ hψ) y)
  edge_left := fun x => by
    apply Subtype.ext
    exact (congrArg Sum.inr (emap_inv R d hd d₀ hd₀ D D₀ ψ _ _ _)).trans (gyE_spec R' ϱ d hd D x.val)
  edge_right := fun x => by
    apply Subtype.ext
    exact (congrArg Sum.inr (emap_inv R d₀ hd₀ d hd D₀ D ψ.symm _ _ _)).trans
      (gyE_spec R' ϱ d₀ hd₀ D₀ x.val)
  ctrl_eq := fun
    | .inl (.inl ⟨_, v, _⟩) => dmap_ctrl R hsite hinj d d₀ D D₀ ψ hψ v
    | .inl (.inr (.inl _)) => rfl
    | .inl (.inr (.inr x)) => x.elim
    | .inr y => cmap_ctrl R hsite d d₀ D D₀ ψ hψ y
  prnt_eq := by
    intro w
    rcases w with s | x
    · exact s.elim0
    · show (Gy R' ϱ a₀ d₀ hd₀ D₀).prnt (.inr (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ x)) =
        mapParentI κ (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ) ((Gy R' ϱ a d hd D).prnt (.inr x))
      rcases x with (⟨j, v, hv⟩ | r | z) | y
      · have hv₀ := (dmap_root R hsite hinj d d₀ D D₀ ψ hψ v).trans hv
        cases h : d.prnt (.inr v) with
        | inl u =>
            exact (Gy_prnt_in_node R' ϱ a₀ d₀ hd₀ D₀ hv₀
              (dmap_prnt_node R hsite hinj d d₀ D D₀ ψ hψ h)).trans
              (congrArg (mapParentI κ (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ)) (Gy_prnt_in_node R' ϱ a d hd D hv h)).symm
        | inr k =>
            cases hs : R'.site j with
            | some r' =>
                exact (Gy_prnt_in_top_some R' ϱ a₀ d₀ hd₀ D₀ hv₀
                  (dmap_prnt_top R hsite hinj d d₀ D D₀ ψ hψ h) hs).trans
                  (congrArg (mapParentI κ (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ)) (Gy_prnt_in_top_some R' ϱ a d hd D hv h hs)).symm
            | none =>
                exact (Gy_prnt_in_top_none R' ϱ a₀ d₀ hd₀ D₀ hv₀
                  (dmap_prnt_top R hsite hinj d d₀ D D₀ ψ hψ h) hs).trans
                  ((top_corr R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rtop htop).trans
                  (congrArg (mapParentI κ (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ)) (Gy_prnt_in_top_none R' ϱ a d hd D hv h hs)).symm)
      · cases hr : R'.up r with
        | some u =>
            exact (Gy_prnt_rn_some R' ϱ a₀ d₀ hd₀ D₀ hr).trans
              (congrArg (mapParentI κ (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ)) (Gy_prnt_rn_some R' ϱ a d hd D hr)).symm
        | none =>
            exact (Gy_prnt_rn_none R' ϱ a₀ d₀ hd₀ D₀ hr).trans
              ((top_corr R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rtop htop).trans
              (congrArg (mapParentI κ (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ)) (Gy_prnt_rn_none R' ϱ a d hd D hr)).symm)
      · exact z.elim
      · cases h : D.prnt (.inr y) with
        | inl y₁ =>
            exact ((Gy_prnt_cn R' ϱ a₀ d₀ hd₀ D₀ _).trans (congrArg (PlaceGraph.liftR _)
              (cmap_prnt_node R hsite d d₀ D D₀ ψ hψ h))).trans
              (congrArg (mapParentI κ (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ))
                ((Gy_prnt_cn R' ϱ a d hd D y).trans (congrArg (PlaceGraph.liftR _) h))).symm
        | inr k =>
            exact ((Gy_prnt_cn R' ϱ a₀ d₀ hd₀ D₀ _).trans (congrArg (PlaceGraph.liftR _)
              (cmap_prnt_root R hsite d d₀ D D₀ ψ hψ h))).trans
              (congrArg (mapParentI κ (occTo R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ))
                ((Gy_prnt_cn R' ϱ a d hd D y).trans (congrArg (PlaceGraph.liftR _) h))).symm
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port w w' hww i i' hii =>
        subst hww
        rcases w with (⟨j, v, hv⟩ | r | z) | y
        · exact transfer R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rport iport
            (Gy_link_in R' ϱ a d hd D hv i (dname_spec d hd v i))
            (Gy_link_in R' ϱ a₀ d₀ hd₀ D₀ _ i' (dname_spec d₀ hd₀ _ i'))
            (corr_d R hsite hinj d hd d₀ hd₀ D D₀ ψ hψ v i i' hii)
        · exact transfer R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rport iport
            (Gy_link_rn R' ϱ a d hd D r i) (Gy_link_rn R' ϱ a₀ d₀ hd₀ D₀ r i')
            (corr_r R d d₀ hd₀ D D₀ ψ hψ rport iport)
        · exact z.elim
        · exact transfer R hsite hinj R' ϱ d hd d₀ hd₀ D D₀ ψ hψ rport iport
            (Gy_link_cn R' ϱ a d hd D y i) (Gy_link_cn R' ϱ a₀ d₀ hd₀ D₀ _ i')
            (corr_c R hsite d d₀ hd₀ D D₀ ψ hψ y i i' hii)

end Occ

end Bigraph.CCSFull

/-! ## Axiom bounds -/

