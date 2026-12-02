/-
  **Discarding idle edges**, and TR-580's lean-support equivalence as
  BiCoq writes it: `b₁ ≎ b₂ := lean(b₁) ≏ lean(b₂)`.

  TR-580, Def 9.12: `A ≎ B` (lean-support equivalence) holds when `A` and
  `B` are support equivalent after their idle edges are removed.  [BiCoq,
  §4.2] leans a bigraph by keeping only its non-idle edges, with the link
  map otherwise unchanged.

  `Bg.lean G` is that construction: the same nodes, places and links, and
  as edges only the USED ones (`Bg.Used`, `Spm.lean`).  Building it needs a
  `Finite` instance for the used edges, so deciding whether an edge is
  used; that compares EDGES only (`linksTo`), never names, so it needs the
  decidable equality every `Finite` carries and nothing else.

  What this file proves, all for the quotient in `Abstract.lean`:

  * `leanCongrI` — leaning respects ≏, across interface isomorphisms;
  * `leanOfEmbed` — two bigraphs with the same nodes, whose links agree
    along an embedding of edges, lean to support-equivalent bigraphs; and
    its two instances `leanComp` and `leanTensor`: leaning a composite or a
    tensor gives the same as leaning the factors first;
  * `LeanSupportEquiv.toLeaned` and `SupportEquiv.ofLeaned` — this ≎ is the
    `≎` of `Spm.lean`, stated positively there, so there is one definition
    of the relation and not two.
-/
import Bigraph.Derived

namespace Bigraph.Bg

variable {Ctrl Name : Type} {S : Sig Ctrl} {I J : Iface Name}

/-! ## Deciding whether an edge is used -/

/-- Does the link `l` go to the edge `e`?  Compares edges only. -/
def linksTo {E Y : Type} [DecidableEq E] : E ⊕ Y → E → Bool
  | .inl e', e => decide (e' = e)
  | .inr _, _ => false

theorem linksTo_iff {E Y : Type} [DecidableEq E] (l : E ⊕ Y) (e : E) :
    linksTo l e = true ↔ l = .inl e := by
  cases l with
  | inl e' => simp [linksTo]
  | inr y => simp [linksTo]

/-- Every point of `G`: its inner names, then the ports of each node. -/
def points (G : Bg S I J) : List (I.names.Elt ⊕ Port S G.V G.ctrl) :=
  I.names.names.attach.map .inl ++
    G.finV.elems.flatMap fun v => (List.finRange (S.ar (G.ctrl v))).map fun i => .inr ⟨v, i⟩

theorem mem_points (G : Bg S I J) (p : I.names.Elt ⊕ Port S G.V G.ctrl) : p ∈ G.points := by
  cases p with
  | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_attach _ x, rfl⟩)
  | inr q =>
      obtain ⟨v, i⟩ := q
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨v, G.finV.complete v, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)

/-- Whether `e` is used, as a computation. -/
def usedB (G : Bg S I J) (e : G.E) : Bool :=
  letI := G.finE.decEq
  G.points.any fun p => linksTo (G.link p) e

theorem usedB_iff (G : Bg S I J) (e : G.E) : G.usedB e = true ↔ G.EdgeUsed e := by
  letI := G.finE.decEq
  unfold usedB EdgeUsed
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, _, hp⟩; exact ⟨p, (linksTo_iff _ _).mp hp⟩
  · rintro ⟨p, hp⟩; exact ⟨p, G.mem_points p, (linksTo_iff _ _).mpr hp⟩

/-- The used edges are finite. -/
def usedFin (G : Bg S I J) : Finite G.Used where
  elems := G.finE.elems.filterMap fun e =>
    if h : G.usedB e = true then some ⟨e, (G.usedB_iff e).mp h⟩ else none
  complete := by
    intro x
    refine List.mem_filterMap.mpr ⟨x.val, G.finE.complete x.val, ?_⟩
    rw [dif_pos ((G.usedB_iff x.val).mpr x.property)]
    rfl
  nodup := by
    have key : ∀ (a : G.E) (b : G.Used),
        (if h : G.usedB a = true then some ⟨a, (G.usedB_iff a).mp h⟩ else none) = some b →
          b.val = a := by
      intro a b ha
      by_cases h : G.usedB a = true
      · rw [dif_pos h] at ha; cases ha; rfl
      · rw [dif_neg h] at ha; cases ha
    exact List.Pairwise.filterMap _
      (fun a a' hne b hb b' hb' heq => hne ((key a b hb).symm.trans
        ((congrArg Subtype.val heq).trans (key a' b' hb')))) G.finE.nodup
  decEq := fun a b =>
    letI := G.finE.decEq
    decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

/-! ## Leaning -/

/-- A point's link once idle edges are gone: the same edge, now known to
    be used, or the same name. -/
def leanLink (G : Bg S I J) (p : I.names.Elt ⊕ Port S G.V G.ctrl) : G.Used ⊕ J.names.Elt :=
  match h : G.link p with
  | .inl e => .inl ⟨e, p, h⟩
  | .inr y => .inr y

/-- Forgetting usedness gives back the link. -/
theorem leanLink_val (G : Bg S I J) (p : I.names.Elt ⊕ Port S G.V G.ctrl) :
    mapLink Subtype.val (G.leanLink p) = G.link p := by
  unfold leanLink
  split
  · rename_i e h; exact h.symm
  · rename_i y h; exact h.symm

theorem mapLink_val_injective {E : Type} {P : E → Prop} {Y : NameSet Name}
    {a b : {e // P e} ⊕ Y.Elt} (h : mapLink Subtype.val a = mapLink Subtype.val b) : a = b := by
  cases a with
  | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      | inr _ => cases h
  | inr x =>
      cases b with
      | inl _ => cases h
      | inr y => exact congrArg Sum.inr (Sum.inr.inj h)

/-- **`lean G`** — `G` with its idle edges discarded (TR-580 Def 9.12,
    BiCoq §4.2).  Nodes, places and links are `G`'s own. -/
def lean (G : Bg S I J) : Bg S I J where
  V := G.V
  E := G.Used
  finV := G.finV
  finE := G.usedFin
  ctrl := G.ctrl
  prnt := G.prnt
  link := G.leanLink
  acyclic := G.acyclic
  atomic_childless := G.atomic_childless

/-- Every edge of `lean G` is used. -/
theorem lean_used (G : Bg S I J) (e : G.lean.E) : G.lean.EdgeUsed e := by
  obtain ⟨a, p, hp⟩ := e
  refine ⟨p, mapLink_val_injective (Y := J.names) ?_⟩
  show mapLink Subtype.val (G.leanLink p) = _
  rw [leanLink_val, hp]; rfl

/-- A link to an edge, leaned. -/
theorem leanLink_of_inl (G : Bg S I J) {p : I.names.Elt ⊕ Port S G.V G.ctrl} {a : G.E}
    (h : G.link p = .inl a) : G.leanLink p = .inl ⟨a, p, h⟩ :=
  mapLink_val_injective (by rw [leanLink_val, h]; rfl)

/-- A link to a name, leaned. -/
theorem leanLink_of_inr (G : Bg S I J) {p : I.names.Elt ⊕ Port S G.V G.ctrl} {y : J.names.Elt}
    (h : G.link p = .inr y) : G.leanLink p = .inr y :=
  mapLink_val_injective (by rw [leanLink_val, h]; rfl)

/-- The three facts above, stated for the points of `lean G`. -/
theorem lean_link_val (G : Bg S I J) (p : I.names.Elt ⊕ Port S G.lean.V G.lean.ctrl) :
    mapLink Subtype.val (G.lean.link p) = G.link p := G.leanLink_val p

theorem lean_link_of_inl (G : Bg S I J) {p : I.names.Elt ⊕ Port S G.lean.V G.lean.ctrl}
    {a : G.E} (h : G.link p = .inl a) : G.lean.link p = .inl ⟨a, p, h⟩ := G.leanLink_of_inl h

theorem lean_link_of_inr (G : Bg S I J) {p : I.names.Elt ⊕ Port S G.lean.V G.lean.ctrl}
    {y : J.names.Elt} (h : G.link p = .inr y) : G.lean.link p = .inr y := G.leanLink_of_inr h

/-! ## Leaning respects ≏ -/

section Congr

variable {I' J' : Iface Name} {ι : IfaceIso I I'} {κ : IfaceIso J J'}
  {G : Bg S I J} {H : Bg S I' J'}

/-- A point of `G`, carried into `H`. -/
def pointToI (ι : IfaceIso I I') (to : G.V → H.V) (hc : ∀ v, H.ctrl (to v) = G.ctrl v) :
    (I.names.Elt ⊕ Port S G.V G.ctrl) → (I'.names.Elt ⊕ Port S H.V H.ctrl)
  | .inl x => .inl (ι.nameTo x)
  | .inr ⟨v, i⟩ => .inr ⟨to v, Fin.cast (congrArg S.ar (hc v).symm) i⟩

theorem samePointI_pointToI (ι : IfaceIso I I') (to : G.V → H.V)
    (hc : ∀ v, H.ctrl (to v) = G.ctrl v) (p) : SamePointI ι to p (pointToI ι to hc p) := by
  cases p with
  | inl x => exact .name x _ rfl
  | inr q => obtain ⟨v, i⟩ := q; exact .port v _ rfl i _ rfl

/-- A point of `H`, carried back into `G`. -/
def pointFromI (ι : IfaceIso I I') (to : G.V → H.V) (fro : H.V → G.V)
    (hr : ∀ w, to (fro w) = w) (hc : ∀ v, H.ctrl (to v) = G.ctrl v) :
    (I'.names.Elt ⊕ Port S H.V H.ctrl) → (I.names.Elt ⊕ Port S G.V G.ctrl)
  | .inl y => .inl (ι.nameFrom y)
  | .inr ⟨w, j⟩ => .inr ⟨fro w, Fin.cast (congrArg S.ar
      ((congrArg H.ctrl (hr w)).symm.trans (hc (fro w)))) j⟩

theorem samePointI_pointFromI (ι : IfaceIso I I') (to : G.V → H.V) (fro : H.V → G.V)
    (hr : ∀ w, to (fro w) = w) (hc : ∀ v, H.ctrl (to v) = G.ctrl v) (q) :
    SamePointI ι to (pointFromI ι to fro hr hc q) q := by
  cases q with
  | inl y => exact .name _ y (ι.name_right y)
  | inr q => obtain ⟨w, j⟩ := q; exact .port _ w (hr w) _ j rfl

/-- A support equivalence sends used edges to used edges… -/
theorem SupportEquivI.used_to (e : SupportEquivI ι κ G H) {a : G.E} (ha : G.EdgeUsed a) :
    H.EdgeUsed (e.edgeTo a) := by
  obtain ⟨p, hp⟩ := ha
  refine ⟨pointToI ι e.nodeTo e.ctrl_eq p, ?_⟩
  rw [e.link_eq p _ (samePointI_pointToI ι e.nodeTo e.ctrl_eq p), hp]; rfl

/-- …and back. -/
theorem SupportEquivI.used_from (e : SupportEquivI ι κ G H) {b : H.E} (hb : H.EdgeUsed b) :
    G.EdgeUsed (e.edgeFrom b) := by
  obtain ⟨q, hq⟩ := hb
  let p := pointFromI ι e.nodeTo e.nodeFrom e.node_right e.ctrl_eq q
  have h := e.link_eq p q (samePointI_pointFromI ι e.nodeTo e.nodeFrom e.node_right e.ctrl_eq q)
  rw [hq] at h
  refine ⟨p, ?_⟩
  cases hp : G.link p with
  | inl a =>
      rw [hp] at h
      have hab : e.edgeTo a = b := (Sum.inl.inj h).symm
      rw [← hab, e.edge_left]
  | inr y => rw [hp] at h; cases h

/-- **Leaning respects ≏**, across interface isomorphisms. -/
def leanCongrI (e : SupportEquivI ι κ G H) : SupportEquivI ι κ G.lean H.lean where
  nodeTo := e.nodeTo
  nodeFrom := e.nodeFrom
  edgeTo := fun x => ⟨e.edgeTo x.val, e.used_to x.property⟩
  edgeFrom := fun y => ⟨e.edgeFrom y.val, e.used_from y.property⟩
  node_left := e.node_left
  node_right := e.node_right
  edge_left := fun x => Subtype.ext (e.edge_left x.val)
  edge_right := fun y => Subtype.ext (e.edge_right y.val)
  ctrl_eq := e.ctrl_eq
  prnt_eq := e.prnt_eq
  link_eq := by
    intro p q hpq
    have hpq' : SamePointI (G := G) (H := H) ι e.nodeTo p q := by
      cases hpq with
      | name x x' hx => exact .name x x' hx
      | port v w hvw i j hij =>
          exact SamePointI.port (G := G) (H := H) (ι := ι) v w hvw i j hij
    apply mapLink_val_injective
    rw [lean_link_val H q, e.link_eq p q hpq', ← lean_link_val G p]
    generalize G.lean.link p = r
    cases r <;> rfl

end Congr

/-! ## Leaning commutes with composition and tensor

Both are instances of one lemma: two bigraphs with the same nodes, whose
links agree once the edges of the second are embedded in those of the
first, lean to support-equivalent bigraphs. -/

section Embed

variable {X Y : Bg S I J}

/-- A point of `Y`, carried back into `X` along a node bijection. -/
def pointFrom (to : X.V → Y.V) (fro : Y.V → X.V) (hr : ∀ w, to (fro w) = w)
    (hc : ∀ v, Y.ctrl (to v) = X.ctrl v) :
    (I.names.Elt ⊕ Port S Y.V Y.ctrl) → (I.names.Elt ⊕ Port S X.V X.ctrl)
  | .inl y => .inl y
  | .inr ⟨w, j⟩ => .inr ⟨fro w, Fin.cast (congrArg S.ar
      ((congrArg Y.ctrl (hr w)).symm.trans (hc (fro w)))) j⟩

theorem samePoint_pointFrom (to : X.V → Y.V) (fro : Y.V → X.V) (hr : ∀ w, to (fro w) = w)
    (hc : ∀ v, Y.ctrl (to v) = X.ctrl v) (q) :
    SamePoint to (pointFrom to fro hr hc q) q := by
  cases q with
  | inl y => exact .name y y rfl
  | inr q => obtain ⟨w, j⟩ := q; exact .port _ w (hr w) _ j rfl

/-- **Two bigraphs that agree along an embedding of edges lean to the same
    bigraph.**  `φ` embeds `Y`'s edges in `X`'s; `ψ` finds the preimage of
    every used edge of `X`. -/
def leanOfEmbed (nodeTo : X.V → Y.V) (nodeFrom : Y.V → X.V)
    (node_left : ∀ v, nodeFrom (nodeTo v) = v) (node_right : ∀ v, nodeTo (nodeFrom v) = v)
    (ctrl_eq : ∀ v, Y.ctrl (nodeTo v) = X.ctrl v)
    (prnt_eq : ∀ w, Y.prnt (PlaceGraph.mapPlace nodeTo w)
      = PlaceGraph.mapParent nodeTo (X.prnt w))
    (φ : Y.E → X.E) (hφ : ∀ a b, φ a = φ b → a = b)
    (ψ : (e : X.E) → X.EdgeUsed e → Y.E) (hψ : ∀ e h, φ (ψ e h) = e)
    (hlink : ∀ p q, SamePoint nodeTo p q → X.link p = mapLink φ (Y.link q)) :
    X.lean ≏ Y.lean where
  nodeTo := nodeTo
  nodeFrom := nodeFrom
  edgeTo := fun x => ⟨ψ x.val x.property, by
    obtain ⟨p, hp⟩ := x.property
    let q := transportPoint nodeTo ctrl_eq p
    have h := hlink p q (samePoint_transportPoint nodeTo ctrl_eq p)
    rw [hp] at h
    refine ⟨q, ?_⟩
    cases hq : Y.link q with
    | inl b =>
        rw [hq] at h
        have hb : φ b = φ (ψ x.val x.property) := (Sum.inl.inj h).symm.trans (hψ _ _).symm
        rw [hφ _ _ hb]
    | inr y => rw [hq] at h; cases h⟩
  edgeFrom := fun y => ⟨φ y.val, by
    obtain ⟨q, hq⟩ := y.property
    let p := pointFrom nodeTo nodeFrom node_right ctrl_eq q
    refine ⟨p, ?_⟩
    rw [hlink p q (samePoint_pointFrom nodeTo nodeFrom node_right ctrl_eq q), hq]; rfl⟩
  node_left := node_left
  node_right := node_right
  edge_left := fun x => Subtype.ext (hψ _ _)
  edge_right := fun y => Subtype.ext (hφ _ _ (hψ _ _))
  ctrl_eq := ctrl_eq
  prnt_eq := prnt_eq
  link_eq := by
    intro p q hpq
    have hpq' : SamePoint (G := X) (H := Y) nodeTo p q := by
      cases hpq with
      | name x y hxy => exact .name x y hxy
      | port v w hvw i j hij => exact SamePoint.port (G := X) (H := Y) v w hvw i j hij
    have h := hlink p q hpq'
    apply mapLink_val_injective
    rw [lean_link_val Y q]
    cases hx : X.link p with
    | inl a =>
        rw [hx] at h
        rw [lean_link_of_inl X hx]
        cases hq : Y.link q with
        | inl b =>
            rw [hq] at h
            have hb : φ b = φ (ψ a ⟨p, hx⟩) := (Sum.inl.inj h).symm.trans (hψ _ _).symm
            rw [hφ _ _ hb]; rfl
        | inr _ => rw [hq] at h; cases h
    | inr y =>
        rw [hx] at h
        rw [lean_link_of_inr X hx]
        cases hq : Y.link q with
        | inl _ => rw [hq] at h; cases h
        | inr z => rw [hq] at h; exact congrArg Sum.inr (Sum.inr.inj h).symm

end Embed

/-! ### Where the factors' edges sit in a composite or a tensor -/

section SumEdges

variable {Pt A B : Type} {P : A → Prop} {Q : B → Prop} {Y : NameSet Name}
  (lX : Pt → (A ⊕ B) ⊕ Y.Elt) (lY : Pt → ({a // P a} ⊕ {b // Q b}) ⊕ Y.Elt)
  (h : ∀ p, lX p = mapLink (Sum.map Subtype.val Subtype.val) (lY p))
include h

theorem used_left {a : A} (hu : ∃ p, lX p = .inl (.inl a)) : P a := by
  obtain ⟨p, hp⟩ := hu
  rw [h p] at hp
  cases hq : lY p with
  | inl y =>
      rw [hq] at hp
      cases y with
      | inl a' => exact (Sum.inl.inj (Sum.inl.inj hp)) ▸ a'.property
      | inr _ => cases hp
  | inr _ => rw [hq] at hp; cases hp

theorem used_right {b : B} (hu : ∃ p, lX p = .inl (.inr b)) : Q b := by
  obtain ⟨p, hp⟩ := hu
  rw [h p] at hp
  cases hq : lY p with
  | inl y =>
      rw [hq] at hp
      cases y with
      | inl _ => cases hp
      | inr b' => exact (Sum.inr.inj (Sum.inl.inj hp)) ▸ b'.property
  | inr _ => rw [hq] at hp; cases hp

/-- The preimage of a used edge. -/
def sumPre (e : A ⊕ B) (hu : ∃ p, lX p = .inl e) : {a // P a} ⊕ {b // Q b} :=
  match e, hu with
  | .inl _, hu => .inl ⟨_, used_left lX lY h hu⟩
  | .inr _, hu => .inr ⟨_, used_right lX lY h hu⟩

theorem sumPre_val (e : A ⊕ B) (hu) : Sum.map Subtype.val Subtype.val (sumPre lX lY h e hu) = e := by
  cases e <;> rfl

end SumEdges

theorem sumMap_val_inj {A B : Type} {P : A → Prop} {Q : B → Prop}
    (a b : {x // P x} ⊕ {x // Q x})
    (h : Sum.map Subtype.val Subtype.val a = Sum.map Subtype.val Subtype.val b) : a = b := by
  cases a with
  | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
      | inr _ => cases h
  | inr x =>
      cases b with
      | inl _ => cases h
      | inr y => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

/-! ### Composition -/

section Comp

variable {K : Iface Name}

/-- **The links of a composite are the links of the composite of the
    leaned factors**, edges forgotten. -/
theorem comp_lean_link (H : Bg S J K) (G : Bg S I J) (p) :
    (comp H G).link p
      = mapLink (Sum.map Subtype.val Subtype.val) ((comp H.lean G.lean).link p) := by
  have hE1 : ∀ r : H.Used ⊕ K.names.Elt,
      LinkGraph.liftE1 (E₀ := G.E) H.toLink (mapLink Subtype.val r)
        = mapLink (Sum.map Subtype.val Subtype.val)
            (LinkGraph.liftE1 (E₀ := G.Used) H.lean.toLink r) := by
    intro r; cases r <;> rfl
  have hE0 : ∀ r : G.Used ⊕ J.names.Elt,
      LinkGraph.liftE0 (E₀ := G.E) H.toLink (mapLink Subtype.val r)
        = mapLink (Sum.map Subtype.val Subtype.val)
            (LinkGraph.liftE0 (E₀ := G.Used) H.lean.toLink r) := by
    intro r
    cases r with
    | inl _ => rfl
    | inr y =>
        exact (congrArg (LinkGraph.liftE1 (E₀ := G.E) H.toLink)
          (lean_link_val H (.inl y))).symm.trans (hE1 _)
  cases p with
  | inl x =>
      exact (congrArg (LinkGraph.liftE0 (E₀ := G.E) H.toLink)
        (lean_link_val G (.inl x))).symm.trans (hE0 _)
  | inr q =>
      obtain ⟨v, i⟩ := q
      cases v with
      | inl v₀ =>
          exact (congrArg (LinkGraph.liftE0 (E₀ := G.E) H.toLink)
            (lean_link_val G (.inr ⟨v₀, i⟩))).symm.trans (hE0 _)
      | inr v₁ =>
          exact (congrArg (LinkGraph.liftE1 (E₀ := G.E) H.toLink)
            (lean_link_val H (.inr ⟨v₁, i⟩))).symm.trans (hE1 _)

/-- **Leaning a composite is leaning the composite of the leaned factors.** -/
def leanComp (H : Bg S J K) (G : Bg S I J) : (comp H G).lean ≏ (comp H.lean G.lean).lean :=
  leanOfEmbed (X := comp H G) (Y := comp H.lean G.lean)
    (fun v => v) (fun v => v) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun w => by
      cases w with
      | inl s =>
          show (comp H G).prnt (.inl s) = PlaceGraph.mapParent (fun v => v) ((comp H G).prnt (.inl s))
          generalize (comp H G).prnt (.inl s) = r
          cases r <;> rfl
      | inr v =>
          show (comp H G).prnt (.inr v) = PlaceGraph.mapParent (fun v => v) ((comp H G).prnt (.inr v))
          generalize (comp H G).prnt (.inr v) = r
          cases r <;> rfl)
    (Sum.map Subtype.val Subtype.val) sumMap_val_inj
    (sumPre (comp H G).link (comp H.lean G.lean).link (comp_lean_link H G))
    (sumPre_val (comp H G).link (comp H.lean G.lean).link (comp_lean_link H G))
    (by
      intro p q hpq
      cases hpq with
      | name x y hxy => subst hxy; exact comp_lean_link H G _
      | port v w hvw i j hij =>
          subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact comp_lean_link H G _)

end Comp

/-! ### Tensor -/

section Tensor

variable [DecidableEq Name] {I₀ J₀ I₁ J₁ : Iface Name}

/-- The links of a tensor are the links of the tensor of the leaned
    factors, edges forgotten. -/
theorem tensor_lean_link (G₀ : Bg S I₀ J₀) (G₁ : Bg S I₁ J₁)
    (hI : NameSet.Disjoint I₀.names I₁.names) (hJ : NameSet.Disjoint J₀.names J₁.names) (p) :
    (tensor G₀ G₁ hI hJ).link p
      = mapLink (Sum.map Subtype.val Subtype.val) ((tensor G₀.lean G₁.lean hI hJ).link p) := by
  have hTL : ∀ r : G₀.Used ⊕ J₀.names.Elt,
      LinkGraph.liftTL (E₁ := G₁.E) (hY := hJ) (mapLink Subtype.val r)
        = mapLink (Sum.map Subtype.val Subtype.val)
            (LinkGraph.liftTL (E₁ := G₁.Used) (hY := hJ) r) := by
    intro r; cases r <;> rfl
  have hTR : ∀ r : G₁.Used ⊕ J₁.names.Elt,
      LinkGraph.liftTR (E₀ := G₀.E) (hY := hJ) (mapLink Subtype.val r)
        = mapLink (Sum.map Subtype.val Subtype.val)
            (LinkGraph.liftTR (E₀ := G₀.Used) (hY := hJ) r) := by
    intro r; cases r <;> rfl
  cases p with
  | inl x =>
      by_cases hx : x.val ∈ I₀.names.names
      · exact (tensor_link_inl_pos G₀ G₁ hI hJ x hx).trans
          ((congrArg (LinkGraph.liftTL (E₁ := G₁.E) (hY := hJ))
            (lean_link_val G₀ (.inl ⟨x.val, hx⟩))).symm.trans
          ((hTL _).trans (congrArg (mapLink (Sum.map Subtype.val Subtype.val))
            (tensor_link_inl_pos G₀.lean G₁.lean hI hJ x hx).symm)))
      · exact (tensor_link_inl_neg G₀ G₁ hI hJ x hx).trans
          ((congrArg (LinkGraph.liftTR (E₀ := G₀.E) (hY := hJ))
            (lean_link_val G₁ (.inl _))).symm.trans
          ((hTR _).trans (congrArg (mapLink (Sum.map Subtype.val Subtype.val))
            (tensor_link_inl_neg G₀.lean G₁.lean hI hJ x hx).symm)))
  | inr q =>
      obtain ⟨v, i⟩ := q
      cases v with
      | inl v₀ =>
          exact (congrArg (LinkGraph.liftTL (E₁ := G₁.E) (hY := hJ))
            (lean_link_val G₀ (.inr ⟨v₀, i⟩))).symm.trans (hTL _)
      | inr v₁ =>
          exact (congrArg (LinkGraph.liftTR (E₀ := G₀.E) (hY := hJ))
            (lean_link_val G₁ (.inr ⟨v₁, i⟩))).symm.trans (hTR _)

/-- **Leaning a tensor is leaning the tensor of the leaned factors.** -/
def leanTensor (G₀ : Bg S I₀ J₀) (G₁ : Bg S I₁ J₁)
    (hI : NameSet.Disjoint I₀.names I₁.names) (hJ : NameSet.Disjoint J₀.names J₁.names) :
    (tensor G₀ G₁ hI hJ).lean ≏ (tensor G₀.lean G₁.lean hI hJ).lean :=
  leanOfEmbed (X := tensor G₀ G₁ hI hJ) (Y := tensor G₀.lean G₁.lean hI hJ)
    (fun v => v) (fun v => v) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun w => by
      cases w with
      | inl s =>
          show (tensor G₀ G₁ hI hJ).prnt (.inl s)
            = PlaceGraph.mapParent (fun v => v) ((tensor G₀ G₁ hI hJ).prnt (.inl s))
          generalize (tensor G₀ G₁ hI hJ).prnt (.inl s) = r
          cases r <;> rfl
      | inr v =>
          show (tensor G₀ G₁ hI hJ).prnt (.inr v)
            = PlaceGraph.mapParent (fun v => v) ((tensor G₀ G₁ hI hJ).prnt (.inr v))
          generalize (tensor G₀ G₁ hI hJ).prnt (.inr v) = r
          cases r <;> rfl)
    (Sum.map Subtype.val Subtype.val) sumMap_val_inj
    (sumPre (tensor G₀ G₁ hI hJ).link (tensor G₀.lean G₁.lean hI hJ).link
      (tensor_lean_link G₀ G₁ hI hJ))
    (sumPre_val (tensor G₀ G₁ hI hJ).link (tensor G₀.lean G₁.lean hI hJ).link
      (tensor_lean_link G₀ G₁ hI hJ))
    (by
      intro p q hpq
      cases hpq with
      | name x y hxy => subst hxy; exact tensor_lean_link G₀ G₁ hI hJ _
      | port v w hvw i j hij =>
          subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact tensor_lean_link G₀ G₁ hI hJ _)

end Tensor

/-! ## One ≎, not two

`Spm.lean` states ≎ positively, as a bijection of the used edges
(`LeanSupportEquiv`).  BiCoq's form, ≏ after leaning, is the same
relation: each gives the other with the same data. -/

section Agree

variable {G H : Bg S I J}

/-- `G ≎ H` gives `lean G ≏ lean H`. -/
def LeanSupportEquiv.toLeaned (f : G ≎ H) : G.lean ≏ H.lean where
  nodeTo := f.nodeTo
  nodeFrom := f.nodeFrom
  edgeTo := f.edgeTo
  edgeFrom := f.edgeFrom
  node_left := f.node_left
  node_right := f.node_right
  edge_left := f.edge_left
  edge_right := f.edge_right
  ctrl_eq := f.ctrl_eq
  prnt_eq := f.prnt_eq
  link_eq := by
    intro p q hpq
    have hpq' : SamePoint (G := G) (H := H) f.nodeTo p q := by
      cases hpq with
      | name x y hxy => exact .name x y hxy
      | port v w hvw i j hij => exact SamePoint.port (G := G) (H := H) v w hvw i j hij
    cases hp : G.link p with
    | inl a =>
        rw [lean_link_of_inl G hp, lean_link_of_inl H (f.link_edge p q hpq' a hp)]
        rfl
    | inr y =>
        rw [lean_link_of_inr G hp, lean_link_of_inr H (f.link_name p q hpq' y hp)]
        rfl

/-- `lean G ≏ lean H` gives `G ≎ H`. -/
def SupportEquiv.ofLeaned (e : G.lean ≏ H.lean) : G ≎ H where
  nodeTo := e.nodeTo
  nodeFrom := e.nodeFrom
  edgeTo := e.edgeTo
  edgeFrom := e.edgeFrom
  node_left := e.node_left
  node_right := e.node_right
  edge_left := e.edge_left
  edge_right := e.edge_right
  ctrl_eq := e.ctrl_eq
  prnt_eq := e.prnt_eq
  link_edge := by
    intro p q hpq a ha
    have hpq' : SamePoint (G := G.lean) (H := H.lean) e.nodeTo p q := by
      cases hpq with
      | name x y hxy => exact .name x y hxy
      | port v w hvw i j hij => exact SamePoint.port (G := G.lean) (H := H.lean) v w hvw i j hij
    have h := congrArg (mapLink Subtype.val) (e.link_eq p q hpq')
    rw [lean_link_val H q, lean_link_of_inl G ha] at h
    exact h
  link_name := by
    intro p q hpq y hy
    have hpq' : SamePoint (G := G.lean) (H := H.lean) e.nodeTo p q := by
      cases hpq with
      | name x y hxy => exact .name x y hxy
      | port v w hvw i j hij => exact SamePoint.port (G := G.lean) (H := H.lean) v w hvw i j hij
    have h := congrArg (mapLink Subtype.val) (e.link_eq p q hpq')
    rw [lean_link_val H q, lean_link_of_inr G hy] at h
    exact h

/-- **The two definitions of ≎ agree.** -/
theorem leanSupportEquiv_iff : Nonempty (G ≎ H) ↔ Nonempty (G.lean ≏ H.lean) :=
  ⟨fun ⟨f⟩ => ⟨f.toLeaned⟩, fun ⟨e⟩ => ⟨SupportEquiv.ofLeaned e⟩⟩

end Agree

end Bigraph.Bg

/-! ## Axiom pins -/





