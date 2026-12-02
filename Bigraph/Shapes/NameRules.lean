/-
  **Rules that pass names** — the generic layer the π-calculus check needs,
  in the form of Jensen's parametric reaction
  ([Jen06, Defs 5.2 and 5.5]).

  The rule shapes of `Bigraph/Shapes/Agent.lean` (`SShape`), the CCS
  rules' kind, have no edges and no inner names: every port is on the one
  channel.  A rule that passes a name needs three things more:

  * its own EDGES: the received name, bound by the input's datum port;
  * LOCAL INNER NAMES: a site's parameter reaches the rule's binder through
    an inner name of the rule (written `[2⟨z⟩]`);
  * an instance that RENAMES: a copy of a region has its local names
    renamed to the reactum's, which may wire them to the name received
    (Jensen's isos `η_j`).

  Names enter by SLOTS: a rule shape links each port and each inner name to
  an edge of its own or to an outer-name slot, and a family of rules is the
  one shape with names put in the slots (`RShape.bg`).  So two instances of
  a rule differ only in their names, as the CCS rules differ only in their
  channel.

  Names are global, with the parameter's local names kept apart from its
  global ones (`X'` disjoint from the inner names), as the second CCS
  encoding keeps bound edges in one region: Jensen's binding interfaces
  are not used (a design decision).
-/
import Bigraph.Shapes.Bind

set_option autoImplicit false

namespace Bigraph.Shapes

open Bigraph Bg

variable {C : Type} {S : Sig C} [NoAtomic S] [Binder S]

/-! ## Slots -/

/-- The slot a name fills, if any. -/
def slotOf {l : Nat} (zn : Fin l → Nat) (n : Nat) : Option (Fin l) :=
  (List.finRange l).find? (fun s => zn s == n)

theorem slotOf_some {l : Nat} {zn : Fin l → Nat} {n : Nat} {s : Fin l} (h : slotOf zn n = some s) :
    zn s = n := by
  have := List.find?_some h
  simpa using this

theorem slotOf_none {l : Nat} {zn : Fin l → Nat} {n : Nat} (h : slotOf zn n = none) (s : Fin l) :
    zn s ≠ n := by
  have := List.find?_eq_none.mp h s (List.mem_finRange s)
  simpa using this

theorem slotOf_self {l : Nat} {zn : Fin l → Nat} (hinj : ∀ s t, zn s = zn t → s = t) (s : Fin l) :
    slotOf zn (zn s) = some s := by
  cases h : slotOf zn (zn s) with
  | none => exact absurd rfl (slotOf_none h s)
  | some t => exact congrArg some (hinj t s (slotOf_some h))

/-- **The inner names**, a name per slot, all different. -/
def innN {l : Nat} (zn : Fin l → Nat) (hinj : ∀ s t, zn s = zn t → s = t) : NameSet Nat where
  names := (List.finRange l).map zn
  nodup := (List.nodup_finRange l).map zn (fun s t hne h => hne (hinj s t h))

theorem mem_innN {l : Nat} {zn : Fin l → Nat} {hinj : ∀ s t, zn s = zn t → s = t} {n : Nat} :
    n ∈ (innN zn hinj).names ↔ ∃ s, zn s = n := by
  simp only [innN, List.mem_map, List.mem_finRange, true_and]

/-- **The outer names**: a name per slot, two slots possibly the same name. -/
def outN {k : Nat} (nm : Fin k → Nat) : NameSet Nat :=
  (List.finRange k).foldr (fun s acc => NameSet.union (NameSet.singleton (nm s)) acc) ⟨[], .nil⟩

theorem mem_outN_list {k : Nat} (nm : Fin k → Nat) (n : Nat) :
    ∀ l : List (Fin k), n ∈ (l.foldr (fun s acc => NameSet.union (NameSet.singleton (nm s)) acc)
      (⟨[], .nil⟩ : NameSet Nat)).names ↔ ∃ s ∈ l, nm s = n
  | [] => by simp
  | s :: l => by
      simp only [List.foldr_cons, NameSet.mem_union, mem_outN_list nm n l, List.mem_cons]
      constructor
      · rintro (h | ⟨t, ht, h⟩)
        · exact ⟨s, .inl rfl, (List.mem_singleton.mp h).symm⟩
        · exact ⟨t, .inr ht, h⟩
      · rintro ⟨t, rfl | ht, h⟩
        · exact .inl (List.mem_singleton.mpr h.symm)
        · exact .inr ⟨t, ht, h⟩

theorem mem_outN {k : Nat} {nm : Fin k → Nat} {n : Nat} :
    n ∈ (outN nm).names ↔ ∃ s, nm s = n := by
  rw [outN, mem_outN_list]
  simp only [List.mem_finRange, true_and]

theorem slot_mem_outN {k : Nat} (nm : Fin k → Nat) (s : Fin k) : nm s ∈ (outN nm).names :=
  mem_outN.mpr ⟨s, rfl⟩

/-! ## Rule shapes with edges and slots -/

/-- **A rule shape that passes names**: nodes in one region over `m` sites,
    edges of its own, and each port and each of its `l` inner names linked
    to an edge or to one of `k` outer-name slots. -/
structure RShape (S : Sig C) (m k l : Nat) where
  V : Type
  finV : Finite V
  ctl : V → C
  up : V → Option V
  depth : V → Nat
  up_depth : ∀ {v u}, up v = some u → depth u < depth v
  bound : Nat
  depth_lt : ∀ v, depth v < bound
  site : Fin m → Option V
  E : Type
  finE : Finite E
  port : (v : V) → Fin (S.ar (ctl v)) → E ⊕ Fin k
  inner : Fin l → E ⊕ Fin k

namespace RShape

variable {m k l : Nat}

/-- Its place graph, as a CCS rule shape's. -/
def toS (R : RShape S m k l) : SShape S m where
  V := R.V
  finV := R.finV
  ctl := R.ctl
  up := R.up
  depth := R.depth
  up_depth := R.up_depth
  bound := R.bound
  depth_lt := R.depth_lt
  site := R.site

/-- A slot's link, with its names. -/
def slotLink (R : RShape S m k l) (nm : Fin k → Nat) : R.E ⊕ Fin k → R.E ⊕ (outN nm).Elt
  | .inl e => .inl e
  | .inr s => .inr ⟨nm s, slot_mem_outN nm s⟩

/-- **The bigraph of a rule shape**, its slots filled by the names `nm` and
    its inner names `zn`. -/
def bg (R : RShape S m k l) (nm : Fin k → Nat) (zn : Fin l → Nat)
    (hz : ∀ s t, zn s = zn t → s = t) : Bg S ⟨m, innN zn hz⟩ ⟨1, outN nm⟩ where
  V := R.V
  E := R.E
  finV := R.finV
  finE := R.finE
  ctrl := R.ctl
  prnt := R.toS.prnt
  link := fun
    | .inl x => match h : slotOf zn x.val with
      | some s => R.slotLink nm (R.inner s)
      | none => absurd ((mem_innN (hinj := hz)).mp x.property) (fun ⟨s, hs⟩ => slotOf_none h s hs)
    | .inr ⟨v, i⟩ => R.slotLink nm (R.port v i)
  acyclic := R.toS.acyclic
  atomic_childless := fun _ _ _ => NoAtomic.noAtomic _

omit [Binder S] in
theorem bg_link_inner (R : RShape S m k l) (nm : Fin k → Nat) (zn : Fin l → Nat)
    (hz : ∀ s t, zn s = zn t → s = t) (s : Fin l) (h : zn s ∈ (innN zn hz).names) :
    (R.bg nm zn hz).link (.inl ⟨zn s, h⟩) = R.slotLink nm (R.inner s) := by
  show (match hh : slotOf zn (zn s) with
    | some s => R.slotLink nm (R.inner s)
    | none => absurd ((mem_innN (hinj := hz)).mp h) (fun ⟨s', hs⟩ => slotOf_none hh s' hs)) = _
  split
  next t ht => rw [slotOf_self hz s] at ht; cases ht; rfl
  next ht => rw [slotOf_self hz s] at ht; cases ht

end RShape

/-! ## The rule beside the identity -/

omit [Binder S] in
/-- The parameter's names are apart from the rule's inner names. -/
theorem innITO {m k l : Nat} (R : RShape S m k l) (nm : Fin k → Nat) (zn : Fin l → Nat)
    (hz : ∀ s t, zn s = zn t → s = t) (X : NameSet Nat) (hX : ∀ s, zn s ∉ X.names) :
    ITO (R.bg nm zn hz) (id' S (Iface.ofNames X)) :=
  ITO_of_disjoint (fun n hn hnX => by
    obtain ⟨s, rfl⟩ := (mem_innN (hinj := hz)).mp hn
    exact hX s hnX)

/-- The outer face of a rule instance: the rule's names and the parameter's. -/
abbrev nFace {k : Nat} (nm : Fin k → Nat) (X : NameSet Nat) : Iface Nat :=
  Iface.par ⟨1, outN nm⟩ (Iface.ofNames X)

/-- **`R ∥ id_X`**, the rule beside the identity on the parameter's global
    names; its inner face holds the rule's inner names too. -/
abbrev ruleBgN {m k l : Nat} (R : RShape S m k l) (nm : Fin k → Nat) (zn : Fin l → Nat)
    (hz : ∀ s t, zn s = zn t → s = t) (X : NameSet Nat) (hX : ∀ s, zn s ∉ X.names) :
    Bg S ((⟨m, innN zn hz⟩ : Iface Nat).par (Iface.ofNames X)) (nFace nm X) :=
  par (R.bg nm zn hz) (id' S (Iface.ofNames X)) (innITO R nm zn hz X hX)

/-! ## A parameter plugged into a rule, as a shape -/

namespace RShape

variable {m k l : Nat} (R : RShape S m k l) (nm : Fin k → Nat) (zn : Fin l → Nat)

/-- A link of the rule, as a reference of the plugged shape. -/
def ruleRef {E : Type} : R.E ⊕ Fin k → Ref (E ⊕ R.E)
  | .inl e => .edge (.inr e)
  | .inr t => .free (nm t)

/-- A parameter's reference in the plugged shape: its own edges, its inner
    names through the rule, its other names as they are. -/
def plugRef {E : Type} : Ref E → Ref (E ⊕ R.E)
  | .edge e => .edge (.inl e)
  | .free n => match slotOf zn n with
    | some s => R.ruleRef nm (R.inner s)
    | none => .free n
  | .dang i => .dang i

end RShape

/-- **A name-passing rule with its sites filled by a parameter**, as a
    shape: the parameter's inner names reach the rule's links. -/
def plugN {m k l : Nat} (R : RShape S m k l) (nm : Fin k → Nat) (zn : Fin l → Nat)
    (M : MShape S m) : Shape S where
  V := M.s.V ⊕ R.V
  E := M.s.E ⊕ R.E
  finV := M.s.finV.sum R.finV
  finE := M.s.finE.sum R.finE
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
    | .inl v => fun i => R.plugRef nm zn (M.s.port v i)
    | .inr r => fun i => R.ruleRef nm (R.port r i)

/-- A parameter with no dangling index: every port an edge or a name. -/
def MShape.NoDang {m : Nat} (M : MShape S m) : Prop := ∀ v i j, M.s.port v i ≠ .dang j

theorem Ref.cls_ne_dang {E : Type} (ρ : Nat → Nat) : ∀ (r : Ref E) (j : Nat), r.cls ρ ≠ .dang j
  | .edge _, _, h => by cases h
  | .free _, _, h => by cases h
  | .dang _, _, h => by cases h

section PlugN

variable {m k l : Nat} (R : RShape S m k l) (nm : Fin k → Nat) (zn : Fin l → Nat)
  (hz : ∀ s t, zn s = zn t → s = t) (X : NameSet Nat) (hX : ∀ s, zn s ∉ X.names)

omit [Binder S] in
theorem RShape.bg_site_none {s : Fin m} (hs : R.site s = none) :
    (R.bg nm zn hz).prnt (.inl s) = .inr 0 := by
  show R.toS.prnt (.inl s) = _
  simp only [SShape.prnt, RShape.toS, hs]
  rfl

omit [Binder S] in
theorem RShape.bg_site_some {s : Fin m} {r : R.V} (hs : R.site s = some r) :
    (R.bg nm zn hz).prnt (.inl s) = .inl r := by
  show R.toS.prnt (.inl s) = _
  simp only [SShape.prnt, RShape.toS, hs]
  rfl

omit [Binder S] in
theorem RShape.bg_up_none {r : R.V} (hr : R.up r = none) :
    (R.bg nm zn hz).prnt (.inr r) = .inr 0 := by
  show R.toS.prnt (.inr r) = _
  simp only [SShape.prnt, RShape.toS, hr]
  rfl

omit [Binder S] in
theorem RShape.bg_up_some {r u : R.V} (hr : R.up r = some u) :
    (R.bg nm zn hz).prnt (.inr r) = .inl u := by
  show R.toS.prnt (.inr r) = _
  simp only [SShape.prnt, RShape.toS, hr]
  rfl

omit [Binder S] in
theorem ruleBgN_site (s : Fin m) :
    (ruleBgN R nm zn hz X hX).prnt (.inl s) = PlaceGraph.liftT0 0 ((R.bg nm zn hz).prnt (.inl s)) :=
  par_prnt_site_left (R.bg nm zn hz) (id' S (Iface.ofNames X)) (innITO R nm zn hz X hX) s

/-- The edges of a rule instance: the parameter's and the rule's. -/
def nEdge {E F : Type} : E ⊕ (F ⊕ Empty) → E ⊕ F
  | .inl e => .inl e
  | .inr (.inl e) => .inr e
  | .inr (.inr z) => z.elim

def nEdgeFro {E F : Type} : E ⊕ F → E ⊕ (F ⊕ Empty)
  | .inl e => .inl e
  | .inr e => .inr (.inl e)

omit [Binder S] in
/-- A rule port's link, in the instance and in the plugged shape. -/
theorem plugN_link_rule (ρ : Nat → Nat) {E : Type} (x : R.E ⊕ Fin k) (h') :
    (R.ruleRef nm (E := E) x).link (nFace nm X).names ρ h' =
      mapLinkI (IfaceIso.ofMem (I := nFace nm X) (J := nFace nm X) rfl (fun _ => Iff.rfl)) nEdge
        (LinkGraph.liftE1 (E₀ := E) (ruleBgN R nm zn hz X hX).toLink
          (liftPL (J₂ := (Iface.ofNames X : Iface Nat)) (E₂ := Empty) (R.slotLink nm x))) := by
  cases x <;> rfl

omit [Binder S] in
/-- A parameter port's link, in the instance and in the plugged shape. -/
theorem plugN_link_param (ρ : Nat → Nat) {E : Type} :
    ∀ (r : Ref E) (_ : ∀ j, r ≠ .dang j)
      (h : ∀ n ∈ r.fv ρ 0, n ∈ (NameSet.union (innN zn hz) X).names)
      (h' : ∀ n ∈ (R.plugRef nm zn r).fv ρ 0, n ∈ (nFace nm X).names.names),
      (R.plugRef nm zn r).link (nFace nm X).names ρ h' =
        mapLinkI (IfaceIso.ofMem (I := nFace nm X) (J := nFace nm X) rfl (fun _ => Iff.rfl)) nEdge
          (LinkGraph.liftE0 (ruleBgN R nm zn hz X hX).toLink (r.link _ ρ h))
  | .edge _, _, _, _ => rfl
  | .free n, _, h, h' => by
      have hn : n ∈ (NameSet.union (innN zn hz) X).names := h n (List.mem_singleton_self n)
      cases hs : slotOf zn n with
      | some s =>
          have hzs := slotOf_some hs
          subst hzs
          have hin : zn s ∈ (innN zn hz).names := (mem_innN (hinj := hz)).mpr ⟨s, rfl⟩
          have e := par_link_inl_pos (R.bg nm zn hz) (id' S (Iface.ofNames X))
            (innITO R nm zn hz X hX) ⟨zn s, hn⟩ hin
          rw [RShape.bg_link_inner R nm zn hz s hin] at e
          revert h'
          show ∀ h', (match slotOf zn (zn s) with
            | some s => R.ruleRef nm (R.inner s)
            | none => .free (zn s)).link (nFace nm X).names ρ h' = _
          rw [hs]
          intro h'
          show _ = mapLinkI _ nEdge (LinkGraph.liftE1 (ruleBgN R nm zn hz X hX).toLink
            ((ruleBgN R nm zn hz X hX).link (.inl ⟨zn s, hn⟩)))
          rw [e]
          exact plugN_link_rule R nm zn hz X hX ρ (R.inner s) h'
      | none =>
          have hnin : n ∉ (innN zn hz).names := fun hm =>
            let ⟨s, hs'⟩ := (mem_innN (hinj := hz)).mp hm
            slotOf_none hs s hs'
          have e := par_link_inl_neg (R.bg nm zn hz) (id' S (Iface.ofNames X))
            (innITO R nm zn hz X hX) ⟨n, hn⟩ hnin
          revert h'
          show ∀ h', (match slotOf zn n with
            | some s => R.ruleRef nm (R.inner s)
            | none => .free n).link (nFace nm X).names ρ h' = _
          rw [hs]
          intro h'
          show _ = mapLinkI _ nEdge (LinkGraph.liftE1 (ruleBgN R nm zn hz X hX).toLink
            ((ruleBgN R nm zn hz X hX).link (.inl ⟨n, hn⟩)))
          rw [e]
          rfl
  | .dang j, hr', _, _ => absurd rfl (hr' j)

variable (M : MShape S m) (ρ : Nat → Nat) (hM : M.s.Names (NameSet.union (innN zn hz) X) ρ)

omit [Binder S] in
/-- Where a parameter node's parent lands in the instance. -/
theorem compN_prnt_param (v : M.s.V) :
    (comp (ruleBgN R nm zn hz X hX) (M.bg _ ρ hM)).prnt (.inr (.inl v)) =
      match M.s.up v with
      | some u => .inl (.inl u)
      | none => PlaceGraph.liftR M.s.V (PlaceGraph.liftT0 0 ((R.bg nm zn hz).prnt (.inl (M.reg v)))) := by
  cases hu : M.s.up v with
  | none =>
      exact (congrArg (PlaceGraph.liftL (ruleBgN R nm zn hz X hX).toPlace)
        (MShape.bg_prnt_top _ ρ M hM hu)).trans
        (congrArg (PlaceGraph.liftR M.s.V) (ruleBgN_site R nm zn hz X hX (M.reg v)))
  | some u =>
      exact congrArg (PlaceGraph.liftL (ruleBgN R nm zn hz X hX).toPlace) (MShape.bg_prnt_node _ ρ M hM hu)

/-- **A name-passing rule instance is the plugged shape**: `(R ∥ id_X) ◦ d`,
    for the parameter `d` of `M`, is the bigraph of `plugN R nm zn M`, by an
    equivalence that puts each node as itself. -/
def plugEquivN (hnd : M.NoDang) (hP : (plugN R nm zn M).Names (nFace nm X).names ρ) :
    comp (ruleBgN R nm zn hz X hX) (M.bg _ ρ hM) ≏
      (plugN R nm zn M).bgR (nFace nm X) ρ (fun _ => ⟨0, Nat.one_pos⟩) hP := by
  let κ := IfaceIso.ofMem (I := nFace nm X) (J := nFace nm X) rfl (fun _ => Iff.rfl)
  let to : (comp (ruleBgN R nm zn hz X hX) (M.bg _ ρ hM)).V → (plugN R nm zn M).V := fun
    | .inl v => .inl v
    | .inr (.inl r) => .inr r
    | .inr (.inr x) => x.elim
  refine agentEquiv (H := (plugN R nm zn M).bgR (nFace nm X) ρ (fun _ => ⟨0, Nat.one_pos⟩) hP)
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
    nEdge nEdgeFro
    (fun
      | .inl _ => rfl
      | .inr (.inl _) => rfl
      | .inr (.inr z) => z.elim)
    (fun
      | .inl _ => rfl
      | .inr _ => rfl)
    (fun
      | .inl _ => rfl
      | .inr (.inl _) => rfl
      | .inr (.inr x) => x.elim) ?_ ?_
  · rintro (v | r | x)
    · have hc := compN_prnt_param R nm zn hz X hX M ρ hM v
      cases hu : M.s.up v with
      | none =>
          rw [hu] at hc
          cases hs : R.site (M.reg v) with
          | none =>
              rw [RShape.bg_site_none R nm zn hz hs] at hc
              have hH := Shape.bgR_prnt_top (nFace nm X) ρ (plugN R nm zn M) (fun _ => ⟨0, Nat.one_pos⟩) hP
                (v := .inl v) (show (match M.s.up v with
                  | none => (R.site (M.reg v)).map Sum.inr
                  | some u => some (Sum.inl u)) = none by rw [hu, hs]; rfl)
              exact hH.trans (congrArg (mapParentI κ to) hc).symm
          | some r =>
              rw [RShape.bg_site_some R nm zn hz hs] at hc
              have hH := Shape.bgR_prnt_node (nFace nm X) ρ (plugN R nm zn M) (fun _ => ⟨0, Nat.one_pos⟩) hP
                (v := .inl v) (u := .inr r) (show (match M.s.up v with
                  | none => (R.site (M.reg v)).map Sum.inr
                  | some u => some (Sum.inl u)) = some (.inr r) by rw [hu, hs]; rfl)
              exact hH.trans (congrArg (mapParentI κ to) hc).symm
      | some u =>
          rw [hu] at hc
          have hH := Shape.bgR_prnt_node (nFace nm X) ρ (plugN R nm zn M) (fun _ => ⟨0, Nat.one_pos⟩) hP
            (v := .inl v) (u := .inl u) (show (match M.s.up v with
              | none => (R.site (M.reg v)).map Sum.inr
              | some u => some (Sum.inl u)) = some (.inl u) by rw [hu])
          exact hH.trans (congrArg (mapParentI κ to) hc).symm
    · have hc : (comp (ruleBgN R nm zn hz X hX) (M.bg _ ρ hM)).prnt (.inr (.inr (.inl r))) =
          PlaceGraph.liftR M.s.V (PlaceGraph.liftT0 0 ((R.bg nm zn hz).prnt (.inr r))) := rfl
      cases hr : R.up r with
      | none =>
          rw [RShape.bg_up_none R nm zn hz hr] at hc
          have hH := Shape.bgR_prnt_top (nFace nm X) ρ (plugN R nm zn M) (fun _ => ⟨0, Nat.one_pos⟩) hP
            (v := .inr r) (show (R.up r).map Sum.inr = none by rw [hr]; rfl)
          exact hH.trans (congrArg (mapParentI κ to) hc).symm
      | some u =>
          rw [RShape.bg_up_some R nm zn hz hr] at hc
          have hH := Shape.bgR_prnt_node (nFace nm X) ρ (plugN R nm zn M) (fun _ => ⟨0, Nat.one_pos⟩) hP
            (v := .inr r) (u := .inr u) (show (R.up r).map Sum.inr = some (.inr u) by rw [hr]; rfl)
          exact hH.trans (congrArg (mapParentI κ to) hc).symm
    · exact x.elim
  · rintro (v | r | x) i j hij
    · have : i = j := Fin.ext hij
      subst this
      exact plugN_link_param R nm zn hz X hX ρ (M.s.port v i) (hnd v i) (hM v i) (hP (.inl v) i)
    · have : i = j := Fin.ext hij
      subst this
      exact plugN_link_rule R nm zn hz X hX ρ (R.port r i) (hP (.inr r) i)
    · exact x.elim

omit [Binder S] in
/-- **A name-passing rule instance is the plugged shape.** -/
theorem plug_mkN (hnd : M.NoDang) (hP : (plugN R nm zn M).Names (nFace nm X).names ρ) :
    Abstract.mk (comp (ruleBgN R nm zn hz X hX) (M.bg _ ρ hM)) =
      Abstract.mk ((plugN R nm zn M).bgR (nFace nm X) ρ (fun _ => ⟨0, Nat.one_pos⟩) hP) :=
  Abstract.sound (plugEquivN R nm zn hz X hX M ρ hM hnd hP)

end PlugN

end Bigraph.Shapes

/-! ## The instance that renames -/

namespace Bigraph.Bg

variable {Ctrl Name : Type} {S : Sig Ctrl} {X Y : NameSet Name} {ob : OutBind S} {m m' : Nat}

/-- **The instance `η(d)` that renames** (Jensen, Def 5.2): region `j`
    holds a copy of region `ϱ j` of `d`, its nodes and its bound edges, and
    a port of the copy linked to a name `x` is linked to `rn j x`. -/
noncomputable def instR (ϱ : Fin m' → Fin m) (d : Bg S Iface.origin ⟨m, X⟩)
    (hb : BDiscrete ob d) (rn : Fin m' → X.Elt → Y.Elt) : Bg S Iface.origin ⟨m', Y⟩ where
  V := InstV ϱ d
  E := InstE ϱ d hb
  finV := instFin ϱ d
  finE := sigmaFin ϱ d.finE hb.reg
  ctrl := fun x => d.ctrl x.2.val
  prnt := (instB ϱ d hb).prnt
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨⟨j, ⟨v, hv⟩⟩, i⟩ =>
        match h : d.link (.inr ⟨v, i⟩) with
        | .inl e => .inl ⟨j, ⟨e, (hb.loc v i e h).symm.trans hv⟩⟩
        | .inr y => .inr (rn j y)
  acyclic := (instB ϱ d hb).acyclic
  atomic_childless := (instB ϱ d hb).atomic_childless

variable (ϱ : Fin m' → Fin m) (d : Bg S Iface.origin ⟨m, X⟩) (hb : BDiscrete ob d)
  (rn : Fin m' → X.Elt → Y.Elt)

theorem instR_prnt_node {j : Fin m'} {v u : d.V} (hv : d.root v = ϱ j)
    (h : d.prnt (.inr v) = .inl u) :
    (instR ϱ d hb rn).prnt (.inr ⟨j, ⟨v, hv⟩⟩) = .inl ⟨j, ⟨u, (d.root_parent h).trans hv⟩⟩ :=
  instB_prnt_node ϱ d hb hv h

theorem instR_prnt_top {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) {r : Fin m}
    (h : d.prnt (.inr v) = .inr r) :
    (instR ϱ d hb rn).prnt (.inr ⟨j, ⟨v, hv⟩⟩) = .inr j :=
  instB_prnt_top ϱ d hb hv h

/-- A copied port links to the renamed name… -/
theorem instR_link_name {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) (i : Fin (S.ar (d.ctrl v)))
    {y : X.Elt} (h : d.link (.inr ⟨v, i⟩) = .inr y) :
    (instR ϱ d hb rn).link (.inr ⟨⟨j, ⟨v, hv⟩⟩, i⟩) = .inr (rn j y) := by
  dsimp only [instR]
  split
  next e h' => rw [h] at h'; cases h'
  next y' h' => rw [h] at h'; cases h'; rfl

/-- …or to the copy, in its own region, of the edge the original links to. -/
theorem instR_link_edge {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) (i : Fin (S.ar (d.ctrl v)))
    {e : d.E} (h : d.link (.inr ⟨v, i⟩) = .inl e) :
    (instR ϱ d hb rn).link (.inr ⟨⟨j, ⟨v, hv⟩⟩, i⟩) =
      .inl ⟨j, ⟨e, (hb.loc v i e h).symm.trans hv⟩⟩ := by
  dsimp only [instR]
  split
  next e' h' => rw [h] at h'; cases h'; rfl
  next y' h' => rw [h] at h'; cases h'

theorem root_instR (j : Fin m') (v : d.V) (hv : d.root v = ϱ j) :
    (instR ϱ d hb rn).root ⟨j, ⟨v, hv⟩⟩ = j := by
  induction d.acyclic v with
  | intro v _ ih =>
      cases h : d.prnt (.inr v) with
      | inl u =>
          rw [← root_parent _ (instR_prnt_node ϱ d hb rn hv h)]
          exact ih u h _
      | inr r => exact root_top _ (instR_prnt_top ϱ d hb rn hv h)

end Bigraph.Bg

namespace Bigraph.Shapes

open Bigraph Bg

variable {C : Type} {S : Sig C} [NoAtomic S] [Binder S]

/-- A reference with its names renamed. -/
def Ref.ren {E : Type} (f : Nat → Nat) : Ref E → Ref E
  | .edge e => .edge e
  | .free n => .free (f n)
  | .dang i => .dang i

theorem Ref.ren_mapE {E F : Type} (f : Nat → Nat) (g : E → F) :
    ∀ r : Ref E, (r.ren f).mapE g = (r.mapE g).ren f
  | .edge _ => rfl
  | .free _ => rfl
  | .dang _ => rfl

theorem Ref.link_ren_bind_edge {E F : Type} (X : NameSet Nat) (ρ : Nat → Nat) (g : Nat → Nat)
    (r : Ref E) (f : (e : E) → r = .edge e → F) (e : E) (hr : r = .edge e) hh :
    ((r.bind f).ren g).link X ρ hh = .inl (f e hr) := by
  subst hr; rfl

theorem Ref.link_ren_bind_free {E F : Type} (X : NameSet Nat) (ρ : Nat → Nat) (g : Nat → Nat)
    (r : Ref E) (f : (e : E) → r = .edge e → F) (n : Nat) (hr : r = .free n) hh :
    ((r.bind f).ren g).link X ρ hh =
      .inr ⟨g n, hh _ (by subst hr; exact List.mem_singleton_self (g n))⟩ := by
  subst hr; rfl

namespace MShape

variable {m m' : Nat}

/-- **Copying a parameter, edges too, renaming names**: region `j` holds a
    copy of region `ϱ j`, with its own copies of the edges in it and its
    names renamed by `rn j`. -/
def copyR (ϱ : Fin m' → Fin m) (M : MShape S m) (hL : M.Loc) (rn : Fin m' → Nat → Nat) :
    MShape S m' where
  s :=
    { (M.copyB ϱ hL).s with
      port := fun x i => ((M.copyB ϱ hL).s.port x i).ren (rn x.1) }
  reg := (M.copyB ϱ hL).reg
  reg_up := (M.copyB ϱ hL).reg_up

omit [NoAtomic S] [Binder S] in
theorem copyR_names (ϱ : Fin m' → Fin m) (M : MShape S m) (hL : M.Loc) (rn : Fin m' → Nat → Nat)
    {X Y : NameSet Nat} {ρ : Nat → Nat} (h : M.s.Names X ρ) (hnd : M.NoDang)
    (hrn : ∀ j n, n ∈ X.names → rn j n ∈ Y.names) : (M.copyR ϱ hL rn).s.Names Y ρ := by
  rintro ⟨j, v, hv⟩ i n hn
  have key : ∀ (r : Ref M.s.E) (f : (e : M.s.E) → r = .edge e → (M.copyB ϱ hL).s.E),
      (∀ k, r ≠ .dang k) → (∀ n ∈ r.fv ρ 0, n ∈ X.names) → n ∈ ((r.bind f).ren (rn j)).fv ρ 0 →
        n ∈ Y.names
    | .edge _, _, _, _, hn => absurd hn List.not_mem_nil
    | .free k, _, _, hX, hn => by
        rw [List.mem_singleton.mp hn]
        exact hrn j k (hX k (List.mem_singleton_self k))
    | .dang k, _, hd, _, _ => absurd rfl (hd k)
  exact key _ _ (hnd v i) (h v i) hn

omit [NoAtomic S] [Binder S] in
theorem copyR_noDang (ϱ : Fin m' → Fin m) (M : MShape S m) (hL : M.Loc) (rn : Fin m' → Nat → Nat)
    (hnd : M.NoDang) : (M.copyR ϱ hL rn).NoDang := by
  rintro ⟨j, v, hv⟩ i k hk
  have key : ∀ (r : Ref M.s.E) (f : (e : M.s.E) → r = .edge e → (M.copyB ϱ hL).s.E),
      (∀ k, r ≠ .dang k) → (r.bind f).ren (rn j) ≠ .dang k
    | .edge _, _, _, h => by cases h
    | .free _, _, _, h => by cases h
    | .dang k', _, hd, _ => hd k' rfl
  exact key _ _ (hnd v i) hk

/-- **The renaming instance is copying with renaming**, for a parameter
    with no dangling index. -/
theorem instR_mk (ϱ : Fin m' → Fin m) (M : MShape S m) (hL : M.Loc) (hB : M.s.Bound)
    (X Y : NameSet Nat) (ρ : Nat → Nat) (h : M.s.Names X ρ) (hnd : M.NoDang)
    (rn : Fin m' → Nat → Nat) (hrn : ∀ j n, n ∈ X.names → rn j n ∈ Y.names) :
    Abstract.mk (instR ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h)
        (fun j y => ⟨rn j y.val, hrn j y.val y.property⟩)) =
      Abstract.mk ((M.copyR ϱ hL rn).bg Y ρ (copyR_names ϱ M hL rn h hnd hrn)) := by
  let to : InstV ϱ (M.bg X ρ h) → (M.copyR ϱ hL rn).s.V :=
    fun x => ⟨x.1, x.2.val, (root_bg X ρ M h x.2.val).symm.trans x.2.property⟩
  refine Abstract.sound (agentEquiv (G := instR ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h)
      (fun j y => ⟨rn j y.val, hrn j y.val y.property⟩))
    (H := (M.copyR ϱ hL rn).bg Y ρ (copyR_names ϱ M hL rn h hnd hrn)) to
    (fun x => ⟨x.1, x.2.val, (root_bg X ρ M h x.2.val).trans x.2.property⟩)
    (fun _ => rfl) (fun _ => rfl) id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_)
  · rintro ⟨j, v, hv⟩
    have hv' : M.reg v = ϱ j := (root_bg X ρ M h v).symm.trans hv
    cases hu : M.s.up v with
    | none =>
        have h1 := instB_prnt_top ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h) hv (bg_prnt_top X ρ M h hu)
        have h2 := Shape.bgR_prnt_top ⟨m', Y⟩ ρ (M.copyR ϱ hL rn).s (M.copyR ϱ hL rn).reg
          (copyR_names ϱ M hL rn h hnd hrn) (v := ⟨j, v, hv'⟩) (M.liftUp_none ϱ j hv' hu)
        exact h2.trans (congrArg (mapParentI (IfaceIso.ofMem (I := ⟨m', Y⟩) (J := ⟨m', Y⟩) rfl
          (fun _ => Iff.rfl)) to) h1).symm
    | some u =>
        have h1 := instB_prnt_node ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h) hv (bg_prnt_node X ρ M h hu)
        have h2 := Shape.bgR_prnt_node ⟨m', Y⟩ ρ (M.copyR ϱ hL rn).s (M.copyR ϱ hL rn).reg
          (copyR_names ϱ M hL rn h hnd hrn) (v := ⟨j, v, hv'⟩) (M.liftUp_some ϱ j hv' hu)
        exact h2.trans (congrArg (mapParentI (IfaceIso.ofMem (I := ⟨m', Y⟩) (J := ⟨m', Y⟩) rfl
          (fun _ => Iff.rfl)) to) h1).symm
  · rintro ⟨j, v, hv⟩ i i' hii
    have : i = i' := Fin.ext hii
    subst this
    have hlink : ∀ (r : Ref M.s.E) hh, (M.s.port v i = r) →
        (M.bg X ρ h).link (.inr ⟨v, i⟩) = r.link _ ρ hh := by
      intro r hh hr
      show (M.s.port v i).link _ ρ (h v i) = _
      subst hr
      rfl
    cases hp : M.s.port v i with
    | edge e =>
        rw [instR_link_edge ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h) _ hv i
          ((hlink _ (by rw [← hp]; exact h v i) hp).trans rfl)]
        exact Ref.link_ren_bind_edge _ ρ (rn j) _ _ e hp _
    | free n =>
        rw [instR_link_name ϱ (M.bg X ρ h) (M.bdiscrete hL hB X ρ h) _ hv i
          ((hlink _ (by rw [← hp]; exact h v i) hp).trans rfl)]
        exact Ref.link_ren_bind_free _ ρ (rn j) _ _ n hp _
    | dang k => exact absurd hp (hnd v i k)

end MShape

/-! ## Parametric rules that pass names, and their ground rules -/

/-- **A parametric rule that passes names** (Jensen, Def 5.5): a redex and a
    reactum over the same `k` outer-name slots, an instantiation `ϱ` of the
    reactum's sites by the redex's, and for each reactum site `j` the
    renaming `η j` of the redex's inner-name slots into the reactum's. -/
structure PRuleN (S : Sig C) where
  {m m' k l l' : Nat}
  R : RShape S m k l
  R' : RShape S m' k l'
  ϱ : Fin m' → Fin m
  η : Fin m' → Fin l → Fin l'

/-- **The renaming at reactum site `j`**: an inner name of the redex goes to
    the reactum's inner name its slot is renamed to; other names stay. -/
def renN {l l' m' : Nat} (zn : Fin l → Nat) (zn' : Fin l' → Nat) (η : Fin m' → Fin l → Fin l')
    (j : Fin m') (n : Nat) : Nat :=
  match slotOf zn n with
  | some s => zn' (η j s)
  | none => n

theorem renN_mem {l l' m' : Nat} (zn : Fin l → Nat) (hz : ∀ s t, zn s = zn t → s = t)
    (zn' : Fin l' → Nat) (hz' : ∀ s t, zn' s = zn' t → s = t) (η : Fin m' → Fin l → Fin l')
    (X : NameSet Nat) (j : Fin m') (n : Nat) (hn : n ∈ (NameSet.union (innN zn hz) X).names) :
    renN zn zn' η j n ∈ (NameSet.union (innN zn' hz') X).names := by
  unfold renN
  cases hs : slotOf zn n with
  | some s => exact NameSet.mem_union_left ((mem_innN (hinj := hz')).mpr ⟨_, rfl⟩)
  | none =>
      refine NameSet.mem_union_right ?_
      rcases NameSet.mem_union.mp hn with h | h
      · obtain ⟨s, hs'⟩ := (mem_innN (hinj := hz)).mp h
        exact absurd hs' (slotOf_none hs s)
      · exact h

/-- **The ground rule** of `P` for the names `nm` in its outer slots,
    inner names `zn` and `zn'`, global names `X` apart from both, and a
    binding-discrete parameter `d`: `((R ∥ id_X) ◦ d, (R′ ∥ id_X) ◦ η(d))`. -/
noncomputable def PRuleN.groundN (ob : OutBind S) (P : PRuleN S) (nm : Fin P.k → Nat)
    (zn : Fin P.l → Nat) (hz : ∀ s t, zn s = zn t → s = t)
    (zn' : Fin P.l' → Nat) (hz' : ∀ s t, zn' s = zn' t → s = t)
    (X : NameSet Nat) (hX : ∀ s, zn s ∉ X.names) (hX' : ∀ s, zn' s ∉ X.names)
    (d : Bg S Iface.origin ⟨P.m, NameSet.union (innN zn hz) X⟩) (hb : BDiscrete ob d) :
    GroundRule S Nat where
  J := nFace nm X
  redex := comp (ruleBgN P.R nm zn hz X hX) d
  reactum := comp (ruleBgN P.R' nm zn' hz' X hX')
    (instR P.ϱ d hb (fun j y => ⟨renN zn zn' P.η j y.val, renN_mem zn hz zn' hz' P.η X j y.val y.property⟩))

/-- **The ground rules of a set of name-passing parametric rules**, for
    every choice of names and every binding-discrete parameter. -/
def PRuleN.rules (ob : OutBind S) (Ps : PRuleN S → Prop) : Rules S Nat :=
  fun g => ∃ (P : PRuleN S) (nm : Fin P.k → Nat) (zn : Fin P.l → Nat) (hz : ∀ s t, zn s = zn t → s = t)
    (zn' : Fin P.l' → Nat) (hz' : ∀ s t, zn' s = zn' t → s = t) (X : NameSet Nat)
    (hX : ∀ s, zn s ∉ X.names) (hX' : ∀ s, zn' s ∉ X.names)
    (d : Bg S Iface.origin ⟨P.m, NameSet.union (innN zn hz) X⟩) (hb : BDiscrete ob d),
    Ps P ∧ g = P.groundN ob nm zn hz zn' hz' X hX hX' d hb

end Bigraph.Shapes

/-! ## Axiom bounds -/

