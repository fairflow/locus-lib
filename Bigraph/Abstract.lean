/-
  **Abstract bigraphs** — TR-580's (Def 9.12): packed bigraphs up to
  lean-support equivalence ≎, with the operations and the spm axioms
  carried to the quotient.

  [JM04, §9] introduces ≎ to forget both the identities of nodes and edges
  and any idle edges, so ≎ is slightly coarser than support equivalence
  (≏).  Here ≎ is BiCoq's
  `lean(b₁) ≏ lean(b₂)` with BiCoq's heterogeneous ≏ (`LeanSetEquiv`,
  over `SetEquiv` below), and it is a congruence for `◦` and `⊗` because
  leaning commutes with both (`Bigraph/Idle.lean`).  The two quotients
  differ: TR-580's link axiom `/y ◦ y = id_ϵ` holds here
  (`Abstract.closure_idle`) and fails under ≏ (`not_setEquiv_closure_idle`).

  The rest of this note is about the ≏ underneath.

  BiCoq §4 packs a bigraph with its interfaces (`bigraph_packed`) because
  its ≏ is HETEROGENEOUS: it compares bigraphs whose interface types differ.
  Over a list representation of name sets there are two readings of that:

  (A) `StrictEquiv` identifies packed bigraphs only across EQUAL interfaces —
      equal widths and equal name LISTS.
  (B) `SetEquiv` identifies them across interfaces with equal widths and the
      same names AS A SET, with every site and name mapped to itself.

  **(B) is the one built here, because it is BiCoq's.**  Its ≏ is a
  conjunction of ten conditions ([BiCoq, §4.1]); the first four require
  equal inner widths and equal outer widths, and inner names and outer
  names that agree as sets (`equ_s`, `equ_r`, `equ_i`, `equ_o`),
  and names are carried by `⟨{id | equ_i}⟩` — the identity.  That is
  `SameIface` on both faces, and `IfaceIso.ofMem` is exactly the map it
  induces.  [BiCoq, §4] gives the reason: a set of names has several
  duplicate-free list representations, differing only in order, and
  Leibniz equality would tell them apart although order is irrelevant.  It
  is also TR-580's: an interface's names are a finite SET (Def 8.1).

  Identifying across ARBITRARY interface isomorphisms — permuting sites or
  renaming names — is not an option: composition would stop being a
  function of the classes.  (`L ⊗ id₁` and `id₁ ⊗ L` are related by
  swapping both faces, but composed after `K ⊗ 1` one nests `K` inside `L`
  and the other does not.)  Only isomorphisms that move nothing are
  identified, and every law needs no other kind (`IfaceIso.Keeps`).

  The example that separates (A) from (B) is TR-580's own symmetry on
  name-only interfaces.  §9 defines `γ_{I,J} ≝ γ_{m,n} ⊗ id_{X⊎Y}`, so for
  `I = ⟨0,X⟩`, `J = ⟨0,Y⟩` the symmetry is the identity on `X⊎Y`.  Here it
  runs from `⟨0, X++Y⟩` to `⟨0, Y++X⟩`: (B) identifies it with `id`
  (`setEquiv_symmetry_id`), (A) cannot, since the outer faces are
  different lists (`not_strictEquiv_symmetry_id`).

  Layout: the groupoid structure of `SupportEquivI`; `SetEquiv`, and over
  it `LeanSetEquiv` as a `Setoid` and `Abstract` its quotient; congruence
  of `comp` and `⊗` across isomorphisms, and so of ≎; BiCoq's composition
  across set-equal faces (`compSet`) and the lifted partial operations
  `Abstract.comp` and `Abstract.tensor`; then every spm axiom (C2)–(S4),
  every derived-operator law, and the link axiom `/y ◦ y = id_ϵ` as
  equations in `Abstract`.
-/
import Bigraph.Idle

namespace Bigraph

namespace NameSet

variable {Name : Type}

theorem ext_names {X Y : NameSet Name} (h : X.names = Y.names) : X = Y := by
  cases X; cases Y; cases h; rfl

variable [DecidableEq Name]

/-- **`∪` is associative as LISTS**, not just as sets: both sides are
    `X.filter (∉Y ∧ ∉Z) ++ Y.filter (∉Z) ++ Z`. -/
theorem union_assoc (X Y Z : NameSet Name) :
    union (union X Y) Z = union X (union Y Z) := by
  apply ext_names
  simp only [union, List.filter_append, List.append_assoc, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases hY : a ∈ Y.names <;> by_cases hZ : a ∈ Z.names <;> simp [hY, hZ, List.mem_filter]

end NameSet

theorem Iface.par_assoc [DecidableEq Name] (I₁ I₂ I₃ : Iface Name) :
    Iface.par (Iface.par I₁ I₂) I₃ = Iface.par I₁ (Iface.par I₂ I₃) := by
  simp only [Iface.par, Nat.add_assoc, NameSet.union_assoc]

namespace Bg

variable {Ctrl Name : Type} {S : Sig Ctrl}

/-- BiCoq's `bigraph_packed` (§4): a bigraph together with its interfaces. -/
structure Packed (S : Sig Ctrl) (Name : Type) where
  inner : Iface Name
  outer : Iface Name
  bg : Bg S inner outer

/-- BiCoq's (equ_s)+(equ_i), and (equ_r)+(equ_o): equal width, and the same
    names as a set. -/
def SameIface (I J : Iface Name) : Prop :=
  I.width = J.width ∧ ∀ a, a ∈ I.names.names ↔ a ∈ J.names.names

/-- **(A)** Identify only across EQUAL interfaces. -/
inductive StrictEquiv : Packed S Name → Packed S Name → Prop
  | mk {I J : Iface Name} {G H : Bg S I J} (e : Nonempty (G ≏ H)) :
      StrictEquiv ⟨I, J, G⟩ ⟨I, J, H⟩

/-- **(B)** Identify across interfaces that are the same as sets — BiCoq's
    heterogeneous ≏. -/
inductive SetEquiv : Packed S Name → Packed S Name → Prop
  | mk {I J I' J' : Iface Name} {G : Bg S I J} {H : Bg S I' J'}
      (hI : SameIface I I') (hJ : SameIface J J')
      (e : Nonempty (SupportEquivI (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2) G H)) :
      SetEquiv ⟨I, J, G⟩ ⟨I', J', H⟩

/-! ### `ofMem` on an interface and itself is the identity -/

section Self

variable {I J : Iface Name}

theorem mapPlaceI_ofMem_self {V W : Type} (hw : I.width = I.width)
    (hn : ∀ a, a ∈ I.names.names ↔ a ∈ I.names.names) (f : V → W) (w : Place I.width V) :
    mapPlaceI (IfaceIso.ofMem hw hn) f w = PlaceGraph.mapPlace f w := by
  cases w <;> rfl

theorem mapParentI_ofMem_self {V W : Type} (hw : J.width = J.width)
    (hn : ∀ a, a ∈ J.names.names ↔ a ∈ J.names.names) (f : V → W) (r : Parent V J.width) :
    mapParentI (IfaceIso.ofMem hw hn) f r = PlaceGraph.mapParent f r := by
  cases r <;> rfl

theorem mapLinkI_ofMem_self {E F : Type} (hw : J.width = J.width)
    (hn : ∀ a, a ∈ J.names.names ↔ a ∈ J.names.names) (g : E → F) (r : E ⊕ J.names.Elt) :
    mapLinkI (IfaceIso.ofMem hw hn) g r = mapLink g r := by
  cases r <;> rfl

/-- Across `ofMem` of an interface with itself, `SupportEquivI` is `≏`. -/
def SupportEquivI.toSelf {G H : Bg S I J} {hIw hIn hJw hJn}
    (e : SupportEquivI (IfaceIso.ofMem (I := I) (J := I) hIw hIn)
      (IfaceIso.ofMem (I := J) (J := J) hJw hJn) G H) : G ≏ H where
  nodeTo := e.nodeTo ; nodeFrom := e.nodeFrom
  edgeTo := e.edgeTo ; edgeFrom := e.edgeFrom
  node_left := e.node_left ; node_right := e.node_right
  edge_left := e.edge_left ; edge_right := e.edge_right
  ctrl_eq := e.ctrl_eq
  prnt_eq := fun w => by
    rw [← mapPlaceI_ofMem_self hIw hIn, ← mapParentI_ofMem_self hJw hJn]
    exact e.prnt_eq w
  link_eq := by
    intro p q hpq
    rw [← mapLinkI_ofMem_self hJw hJn]
    cases hpq with
    | name x y hxy =>
        exact e.link_eq _ _ (.name x y (Subtype.ext (congrArg Subtype.val hxy)))
    | port v w hvw i j hij => exact e.link_eq _ _ (.port v w hvw i j hij)

/-- …and conversely. -/
def SupportEquiv.toSelfI {G H : Bg S I J} (e : G ≏ H) :
    SupportEquivI (IfaceIso.ofMem (I := I) (J := I) rfl (fun _ => Iff.rfl))
      (IfaceIso.ofMem (I := J) (J := J) rfl (fun _ => Iff.rfl)) G H where
  nodeTo := e.nodeTo ; nodeFrom := e.nodeFrom
  edgeTo := e.edgeTo ; edgeFrom := e.edgeFrom
  node_left := e.node_left ; node_right := e.node_right
  edge_left := e.edge_left ; edge_right := e.edge_right
  ctrl_eq := e.ctrl_eq
  prnt_eq := fun w => by
    rw [mapPlaceI_ofMem_self, mapParentI_ofMem_self]
    exact e.prnt_eq w
  link_eq := by
    intro p q hpq
    rw [mapLinkI_ofMem_self]
    cases hpq with
    | name x y hxy =>
        exact e.link_eq _ _ (.name x y (Subtype.ext (congrArg Subtype.val hxy)))
    | port v w hvw i j hij => exact e.link_eq _ _ (.port v w hvw i j hij)

end Self

/-- (A) implies (B). -/
theorem StrictEquiv.toSetEquiv {P Q : Packed S Name} (h : StrictEquiv P Q) : SetEquiv P Q := by
  cases h with
  | mk e =>
      obtain ⟨e⟩ := e
      exact .mk ⟨rfl, fun _ => Iff.rfl⟩ ⟨rfl, fun _ => Iff.rfl⟩ ⟨e.toSelfI⟩

theorem StrictEquiv.outer_eq {P Q : Packed S Name} (h : StrictEquiv P Q) :
    P.outer = Q.outer := by
  cases h; rfl

/-- (A) is an equivalence, so it has a quotient.  (B) is too, but proving it
    needs `SupportEquivI.symm`/`trans`, which are not yet written. -/
theorem StrictEquiv.refl (P : Packed S Name) : StrictEquiv P P := by
  cases P with | mk I J G => exact .mk ⟨SupportEquiv.refl G⟩

theorem StrictEquiv.symm {P Q : Packed S Name} (h : StrictEquiv P Q) : StrictEquiv Q P := by
  cases h with | mk e => obtain ⟨e⟩ := e; exact .mk ⟨e.symm⟩

theorem StrictEquiv.trans {P Q R : Packed S Name} (h : StrictEquiv P Q)
    (h' : StrictEquiv Q R) : StrictEquiv P R := by
  cases h with
  | mk e =>
      cases h' with
      | mk f => obtain ⟨e⟩ := e; obtain ⟨f⟩ := f; exact .mk ⟨e.trans f⟩

def strictSetoid (S : Sig Ctrl) (Name : Type) : Setoid (Packed S Name) :=
  ⟨StrictEquiv, ⟨StrictEquiv.refl, StrictEquiv.symm, StrictEquiv.trans⟩⟩

/-- Abstract bigraphs under reading (A). -/
def AbstractStrict (S : Sig Ctrl) (Name : Type) : Type 1 := Quotient (strictSetoid S Name)

/-! ### `SupportEquivI` inverts and composes

For ANY interface isomorphisms, not only `ofMem`: the proofs never look
inside `ι` or `κ` beyond their inverse laws. -/

section Groupoid

variable {I I' I'' J J' J'' : Iface Name}

/-- Interface isomorphisms compose. -/
def IfaceIso.trans (ι : IfaceIso I I') (ι' : IfaceIso I' I'') : IfaceIso I I'' where
  siteTo := fun s => ι'.siteTo (ι.siteTo s)
  siteFrom := fun s => ι.siteFrom (ι'.siteFrom s)
  site_left := fun s => by rw [ι'.site_left, ι.site_left]
  site_right := fun s => by rw [ι.site_right, ι'.site_right]
  nameTo := fun x => ι'.nameTo (ι.nameTo x)
  nameFrom := fun x => ι.nameFrom (ι'.nameFrom x)
  name_left := fun x => by rw [ι'.name_left, ι.name_left]
  name_right := fun x => by rw [ι.name_right, ι'.name_right]

theorem mapPlaceI_symm {V W : Type} (ι : IfaceIso I I') (f : V → W) (g : W → V)
    (hfg : ∀ w, f (g w) = w) (w : Place I'.width W) :
    mapPlaceI ι f (mapPlaceI ι.symm g w) = w := by
  cases w with
  | inl s => exact congrArg Sum.inl (ι.site_right s)
  | inr v => exact congrArg Sum.inr (hfg v)

theorem mapParentI_symm {V W : Type} (κ : IfaceIso J J') (f : V → W) (g : W → V)
    (hgf : ∀ v, g (f v) = v) (r : Parent V J.width) :
    mapParentI κ.symm g (mapParentI κ f r) = r := by
  cases r with
  | inl v => exact congrArg Sum.inl (hgf v)
  | inr q => exact congrArg Sum.inr (κ.site_left q)

theorem mapLinkI_symm {E F : Type} (κ : IfaceIso J J') (f : E → F) (g : F → E)
    (hgf : ∀ e, g (f e) = e) (r : E ⊕ J.names.Elt) :
    mapLinkI κ.symm g (mapLinkI κ f r) = r := by
  cases r with
  | inl e => exact congrArg Sum.inl (hgf e)
  | inr y => exact congrArg Sum.inr (κ.name_left y)

theorem mapPlaceI_trans {U V W : Type} (ι : IfaceIso I I') (ι' : IfaceIso I' I'')
    (f : U → V) (g : V → W) (w : Place I.width U) :
    mapPlaceI (ι.trans ι') (fun u => g (f u)) w = mapPlaceI ι' g (mapPlaceI ι f w) := by
  cases w <;> rfl

theorem mapParentI_trans {U V W : Type} (κ : IfaceIso J J') (κ' : IfaceIso J' J'')
    (f : U → V) (g : V → W) (r : Parent U J.width) :
    mapParentI (κ.trans κ') (fun u => g (f u)) r = mapParentI κ' g (mapParentI κ f r) := by
  cases r <;> rfl

theorem mapLinkI_trans {E F G' : Type} (κ : IfaceIso J J') (κ' : IfaceIso J' J'')
    (f : E → F) (g : F → G') (r : E ⊕ J.names.Elt) :
    mapLinkI (κ.trans κ') (fun e => g (f e)) r = mapLinkI κ' g (mapLinkI κ f r) := by
  cases r <;> rfl

/-- **`SupportEquivI` is symmetric** — across the inverse isomorphisms. -/
def SupportEquivI.symm {ι : IfaceIso I I'} {κ : IfaceIso J J'}
    {G : Bg S I J} {H : Bg S I' J'} (e : SupportEquivI ι κ G H) :
    SupportEquivI ι.symm κ.symm H G where
  nodeTo := e.nodeFrom ; nodeFrom := e.nodeTo
  edgeTo := e.edgeFrom ; edgeFrom := e.edgeTo
  node_left := e.node_right ; node_right := e.node_left
  edge_left := e.edge_right ; edge_right := e.edge_left
  ctrl_eq := fun v => by
    have h := e.ctrl_eq (e.nodeFrom v)
    rw [e.node_right] at h
    exact h.symm
  prnt_eq := fun w => by
    have h := e.prnt_eq (mapPlaceI ι.symm e.nodeFrom w)
    rw [mapPlaceI_symm ι e.nodeTo e.nodeFrom e.node_right] at h
    rw [h, mapParentI_symm κ e.nodeTo e.nodeFrom e.node_left]
  link_eq := by
    intro p q hpq
    have flip : SamePointI ι e.nodeTo q p := by
      cases hpq with
      | name x x' hx =>
          exact .name x' x (by rw [← hx]; exact ι.name_right x)
      | port v w hvw i j hij =>
          exact .port w v (by rw [← hvw]; exact e.node_right v) j i hij.symm
    rw [e.link_eq q p flip, mapLinkI_symm κ e.edgeTo e.edgeFrom e.edge_left]

/-- **`SupportEquivI` is transitive** — across the composite isomorphisms. -/
def SupportEquivI.trans {ι : IfaceIso I I'} {κ : IfaceIso J J'}
    {ι' : IfaceIso I' I''} {κ' : IfaceIso J' J''}
    {G : Bg S I J} {H : Bg S I' J'} {K : Bg S I'' J''}
    (e : SupportEquivI ι κ G H) (f : SupportEquivI ι' κ' H K) :
    SupportEquivI (ι.trans ι') (κ.trans κ') G K where
  nodeTo := fun v => f.nodeTo (e.nodeTo v)
  nodeFrom := fun v => e.nodeFrom (f.nodeFrom v)
  edgeTo := fun x => f.edgeTo (e.edgeTo x)
  edgeFrom := fun x => e.edgeFrom (f.edgeFrom x)
  node_left := fun v => by rw [f.node_left, e.node_left]
  node_right := fun v => by rw [e.node_right, f.node_right]
  edge_left := fun x => by rw [f.edge_left, e.edge_left]
  edge_right := fun x => by rw [e.edge_right, f.edge_right]
  ctrl_eq := fun v => (f.ctrl_eq (e.nodeTo v)).trans (e.ctrl_eq v)
  prnt_eq := fun w => by
    rw [mapPlaceI_trans, f.prnt_eq, e.prnt_eq, mapParentI_trans]
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x x' hx =>
        rw [f.link_eq (.inl (ι.nameTo x)) (.inl x') (.name _ _ hx),
          e.link_eq (.inl x) (.inl (ι.nameTo x)) (.name x _ rfl), mapLinkI_trans]
    | port v w hvw i j hij =>
        rw [f.link_eq (.inr ⟨e.nodeTo v, Fin.cast (congrArg S.ar (e.ctrl_eq v).symm) i⟩)
              (.inr ⟨w, j⟩) (.port (e.nodeTo v) w hvw _ j hij),
          e.link_eq (.inr ⟨v, i⟩) (.inr ⟨e.nodeTo v, _⟩)
              (.port v (e.nodeTo v) rfl i _ rfl),
          mapLinkI_trans]

end Groupoid

/-! ### Congruence across isomorphisms -/

/-- **Composition respects `SupportEquivI`**, the middle isomorphism shared:
    `compCongr` with the faces allowed to move. -/
def compCongrI [DecidableEq Name] {I J K I' J' K' : Iface Name}
    {ι : IfaceIso I I'} {κ : IfaceIso J J'} {μ : IfaceIso K K'}
    {G₀ : Bg S I J} {H₀ : Bg S I' J'} {G₁ : Bg S J K} {H₁ : Bg S J' K'}
    (e₁ : SupportEquivI κ μ G₁ H₁) (e₀ : SupportEquivI ι κ G₀ H₀) :
    SupportEquivI ι μ (comp G₁ G₀) (comp H₁ H₀) where
  nodeTo := Sum.elim (fun v => .inl (e₀.nodeTo v)) (fun v => .inr (e₁.nodeTo v))
  nodeFrom := Sum.elim (fun v => .inl (e₀.nodeFrom v)) (fun v => .inr (e₁.nodeFrom v))
  edgeTo := Sum.elim (fun e => .inl (e₀.edgeTo e)) (fun e => .inr (e₁.edgeTo e))
  edgeFrom := Sum.elim (fun e => .inl (e₀.edgeFrom e)) (fun e => .inr (e₁.edgeFrom e))
  node_left := by
    intro v; cases v with
    | inl _ => exact congrArg Sum.inl (e₀.node_left _)
    | inr _ => exact congrArg Sum.inr (e₁.node_left _)
  node_right := by
    intro v; cases v with
    | inl _ => exact congrArg Sum.inl (e₀.node_right _)
    | inr _ => exact congrArg Sum.inr (e₁.node_right _)
  edge_left := by
    intro e; cases e with
    | inl _ => exact congrArg Sum.inl (e₀.edge_left _)
    | inr _ => exact congrArg Sum.inr (e₁.edge_left _)
  edge_right := by
    intro e; cases e with
    | inl _ => exact congrArg Sum.inl (e₀.edge_right _)
    | inr _ => exact congrArg Sum.inr (e₁.edge_right _)
  ctrl_eq := by
    intro v; cases v with
    | inl _ => exact e₀.ctrl_eq _
    | inr _ => exact e₁.ctrl_eq _
  prnt_eq := by
    have hR : ∀ r : Parent G₁.V K.width,
        PlaceGraph.liftR H₀.V (mapParentI μ e₁.nodeTo r)
          = mapParentI μ
              (Sum.elim (fun v => Sum.inl (e₀.nodeTo v)) (fun v => Sum.inr (e₁.nodeTo v)))
              (PlaceGraph.liftR G₀.V r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    have hL : ∀ r : Parent G₀.V J.width,
        PlaceGraph.liftL H₁.toPlace (mapParentI κ e₀.nodeTo r)
          = mapParentI μ
              (Sum.elim (fun v => Sum.inl (e₀.nodeTo v)) (fun v => Sum.inr (e₁.nodeTo v)))
              (PlaceGraph.liftL G₁.toPlace r) := by
      intro r
      cases r with
      | inl _ => rfl
      | inr j =>
          exact Eq.trans
            (congrArg (PlaceGraph.liftR H₀.V) (e₁.prnt_eq (.inl j))) (hR _)
    intro w
    cases w with
    | inl s =>
        exact Eq.trans
          (congrArg (PlaceGraph.liftL H₁.toPlace) (e₀.prnt_eq (.inl s))) (hL _)
    | inr v =>
        cases v with
        | inl v₀ =>
            exact Eq.trans
              (congrArg (PlaceGraph.liftL H₁.toPlace) (e₀.prnt_eq (.inr v₀))) (hL _)
        | inr v₁ =>
            exact Eq.trans
              (congrArg (PlaceGraph.liftR H₀.V) (e₁.prnt_eq (.inr v₁))) (hR _)
  link_eq := by
    have hE1 : ∀ r : G₁.E ⊕ K.names.Elt,
        LinkGraph.liftE1 (E₀ := H₀.E) H₁.toLink (mapLinkI μ e₁.edgeTo r)
          = mapLinkI μ
              (Sum.elim (fun e => Sum.inl (e₀.edgeTo e)) (fun e => Sum.inr (e₁.edgeTo e)))
              (LinkGraph.liftE1 (E₀ := G₀.E) G₁.toLink r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    have hE0 : ∀ r : G₀.E ⊕ J.names.Elt,
        LinkGraph.liftE0 (E₀ := H₀.E) H₁.toLink (mapLinkI κ e₀.edgeTo r)
          = mapLinkI μ
              (Sum.elim (fun e => Sum.inl (e₀.edgeTo e)) (fun e => Sum.inr (e₁.edgeTo e)))
              (LinkGraph.liftE0 (E₀ := G₀.E) G₁.toLink r) := by
      intro r
      cases r with
      | inl _ => rfl
      | inr y =>
          exact Eq.trans
            (congrArg (LinkGraph.liftE1 (E₀ := H₀.E) H₁.toLink)
              (e₁.link_eq (.inl y) (.inl (κ.nameTo y)) (.name y _ rfl))) (hE1 _)
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        exact Eq.trans
          (congrArg (LinkGraph.liftE0 (E₀ := H₀.E) H₁.toLink)
            (e₀.link_eq (.inl x) (.inl (ι.nameTo x)) (.name x _ rfl))) (hE0 _)
    | port v w hvw i j hij =>
        cases v with
        | inl v₀ =>
            subst hvw
            exact Eq.trans
              (congrArg (LinkGraph.liftE0 (E₀ := H₀.E) H₁.toLink)
                (e₀.link_eq (.inr ⟨v₀, i⟩) (.inr ⟨e₀.nodeTo v₀, j⟩)
                  (.port v₀ (e₀.nodeTo v₀) rfl i j hij))) (hE0 _)
        | inr v₁ =>
            subst hvw
            exact Eq.trans
              (congrArg (LinkGraph.liftE1 (E₀ := H₀.E) H₁.toLink)
                (e₁.link_eq (.inr ⟨v₁, i⟩) (.inr ⟨e₁.nodeTo v₁, j⟩)
                  (.port v₁ (e₁.nodeTo v₁) rfl i j hij))) (hE1 _)

/-- Same-as-a-set interfaces tensor to same-as-a-set interfaces. -/
theorem SameIface.tensor {I₀ I₁ I₀' I₁' : Iface Name}
    (h₀ : SameIface I₀ I₀') (h₁ : SameIface I₁ I₁')
    (hI : NameSet.Disjoint I₀.names I₁.names) (hI' : NameSet.Disjoint I₀'.names I₁'.names) :
    SameIface (I₀.tensor I₁ hI) (I₀'.tensor I₁' hI') :=
  ⟨show I₀.width + I₁.width = I₀'.width + I₁'.width by rw [h₀.1, h₁.1],
   fun a => List.mem_append.trans ((or_congr (h₀.2 a) (h₁.2 a)).trans List.mem_append.symm)⟩

/-- **The tensor respects BiCoq's ≏.** -/
def tensorCongrSet [DecidableEq Name] {I₀ J₀ I₁ J₁ I₀' J₀' I₁' J₁' : Iface Name}
    {G₀ : Bg S I₀ J₀} {H₀ : Bg S I₀' J₀'} {G₁ : Bg S I₁ J₁} {H₁ : Bg S I₁' J₁'}
    {hI₀ : SameIface I₀ I₀'} {hJ₀ : SameIface J₀ J₀'}
    {hI₁ : SameIface I₁ I₁'} {hJ₁ : SameIface J₁ J₁'}
    (e₀ : SupportEquivI (IfaceIso.ofMem hI₀.1 hI₀.2) (IfaceIso.ofMem hJ₀.1 hJ₀.2) G₀ H₀)
    (e₁ : SupportEquivI (IfaceIso.ofMem hI₁.1 hI₁.2) (IfaceIso.ofMem hJ₁.1 hJ₁.2) G₁ H₁)
    (hI : NameSet.Disjoint I₀.names I₁.names) (hJ : NameSet.Disjoint J₀.names J₁.names)
    (hI' : NameSet.Disjoint I₀'.names I₁'.names) (hJ' : NameSet.Disjoint J₀'.names J₁'.names) :
    SupportEquivI (IfaceIso.ofMem (hI₀.tensor hI₁ hI hI').1 (hI₀.tensor hI₁ hI hI').2)
      (IfaceIso.ofMem (hJ₀.tensor hJ₁ hJ hJ').1 (hJ₀.tensor hJ₁ hJ hJ').2)
      (tensor G₀ G₁ hI hJ) (tensor H₀ H₁ hI' hJ') where
  nodeTo := Sum.elim (fun v => .inl (e₀.nodeTo v)) (fun v => .inr (e₁.nodeTo v))
  nodeFrom := Sum.elim (fun v => .inl (e₀.nodeFrom v)) (fun v => .inr (e₁.nodeFrom v))
  edgeTo := Sum.elim (fun e => .inl (e₀.edgeTo e)) (fun e => .inr (e₁.edgeTo e))
  edgeFrom := Sum.elim (fun e => .inl (e₀.edgeFrom e)) (fun e => .inr (e₁.edgeFrom e))
  node_left := by
    intro v; cases v with
    | inl _ => exact congrArg Sum.inl (e₀.node_left _)
    | inr _ => exact congrArg Sum.inr (e₁.node_left _)
  node_right := by
    intro v; cases v with
    | inl _ => exact congrArg Sum.inl (e₀.node_right _)
    | inr _ => exact congrArg Sum.inr (e₁.node_right _)
  edge_left := by
    intro e; cases e with
    | inl _ => exact congrArg Sum.inl (e₀.edge_left _)
    | inr _ => exact congrArg Sum.inr (e₁.edge_left _)
  edge_right := by
    intro e; cases e with
    | inl _ => exact congrArg Sum.inl (e₀.edge_right _)
    | inr _ => exact congrArg Sum.inr (e₁.edge_right _)
  ctrl_eq := by
    intro v; cases v with
    | inl _ => exact e₀.ctrl_eq _
    | inr _ => exact e₁.ctrl_eq _
  prnt_eq := by
    have hT0 : ∀ r : Parent G₀.V J₀.width,
        PlaceGraph.liftT0 (V₀ := H₀.V) (V₁ := H₁.V) J₁'.width
            (mapParentI (IfaceIso.ofMem hJ₀.1 hJ₀.2) e₀.nodeTo r)
          = mapParentI (IfaceIso.ofMem (hJ₀.tensor hJ₁ hJ hJ').1 (hJ₀.tensor hJ₁ hJ hJ').2)
              (Sum.elim (fun v => Sum.inl (e₀.nodeTo v)) (fun v => Sum.inr (e₁.nodeTo v)))
              (PlaceGraph.liftT0 (V₀ := G₀.V) (V₁ := G₁.V) J₁.width r) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (Fin.ext rfl)
    have hT1 : ∀ r : Parent G₁.V J₁.width,
        PlaceGraph.liftT1 (V₀ := H₀.V) (V₁ := H₁.V) J₀'.width
            (mapParentI (IfaceIso.ofMem hJ₁.1 hJ₁.2) e₁.nodeTo r)
          = mapParentI (IfaceIso.ofMem (hJ₀.tensor hJ₁ hJ hJ').1 (hJ₀.tensor hJ₁ hJ hJ').2)
              (Sum.elim (fun v => Sum.inl (e₀.nodeTo v)) (fun v => Sum.inr (e₁.nodeTo v)))
              (PlaceGraph.liftT1 (V₀ := G₀.V) (V₁ := G₁.V) J₀.width r) := by
      intro r; cases r with
      | inl _ => rfl
      | inr q =>
          exact congrArg Sum.inr (Fin.ext
            (show J₀'.width + q.val = J₀.width + q.val by rw [hJ₀.1]))
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left s₀ =>
            have hs : (IfaceIso.ofMem (hI₀.tensor hI₁ hI hI').1
                (hI₀.tensor hI₁ hI hI').2).siteTo (Fin.castAdd I₁.width s₀)
                = Fin.castAdd I₁'.width (Fin.cast hI₀.1 s₀) := Fin.ext rfl
            simp only [mapPlaceI, hs]
            simp only [tensor, toPlace, PlaceGraph.tensorPrnt, Fin.addCases_left]
            exact Eq.trans (congrArg (PlaceGraph.liftT0 (V₀ := H₀.V) (V₁ := H₁.V) J₁'.width)
              (e₀.prnt_eq (.inl s₀))) (hT0 _)
        | right s₁ =>
            have hs : (IfaceIso.ofMem (hI₀.tensor hI₁ hI hI').1
                (hI₀.tensor hI₁ hI hI').2).siteTo (Fin.natAdd I₀.width s₁)
                = Fin.natAdd I₀'.width (Fin.cast hI₁.1 s₁) :=
              Fin.ext (show I₀.width + s₁.val = I₀'.width + s₁.val by rw [hI₀.1])
            simp only [mapPlaceI, hs]
            simp only [tensor, toPlace, PlaceGraph.tensorPrnt, Fin.addCases_right]
            exact Eq.trans (congrArg (PlaceGraph.liftT1 (V₀ := H₀.V) (V₁ := H₁.V) J₀'.width)
              (e₁.prnt_eq (.inl s₁))) (hT1 _)
    | inr v =>
        cases v with
        | inl v₀ =>
            exact Eq.trans (congrArg (PlaceGraph.liftT0 (V₀ := H₀.V) (V₁ := H₁.V) J₁'.width)
              (e₀.prnt_eq (.inr v₀))) (hT0 _)
        | inr v₁ =>
            exact Eq.trans (congrArg (PlaceGraph.liftT1 (V₀ := H₀.V) (V₁ := H₁.V) J₀'.width)
              (e₁.prnt_eq (.inr v₁))) (hT1 _)
  link_eq := by
    have hTL : ∀ r : G₀.E ⊕ J₀.names.Elt,
        LinkGraph.liftTL (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ')
            (mapLinkI (IfaceIso.ofMem hJ₀.1 hJ₀.2) e₀.edgeTo r)
          = mapLinkI (IfaceIso.ofMem (hJ₀.tensor hJ₁ hJ hJ').1 (hJ₀.tensor hJ₁ hJ hJ').2)
              (Sum.elim (fun e => Sum.inl (e₀.edgeTo e)) (fun e => Sum.inr (e₁.edgeTo e)))
              (LinkGraph.liftTL (E₀ := G₀.E) (E₁ := G₁.E) (hY := hJ) r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    have hTR : ∀ r : G₁.E ⊕ J₁.names.Elt,
        LinkGraph.liftTR (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ')
            (mapLinkI (IfaceIso.ofMem hJ₁.1 hJ₁.2) e₁.edgeTo r)
          = mapLinkI (IfaceIso.ofMem (hJ₀.tensor hJ₁ hJ hJ').1 (hJ₀.tensor hJ₁ hJ hJ').2)
              (Sum.elim (fun e => Sum.inl (e₀.edgeTo e)) (fun e => Sum.inr (e₁.edgeTo e)))
              (LinkGraph.liftTR (E₀ := G₀.E) (E₁ := G₁.E) (hY := hJ) r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    intro p q hpq
    cases hpq with
    | name x x' hx =>
        have hv : x'.val = x.val := by rw [← hx]; rfl
        by_cases h0 : x.val ∈ I₀.names.names
        · have h0' : x'.val ∈ I₀'.names.names := by rw [hv]; exact (hI₀.2 _).mp h0
          rw [tensor_link_inl_pos G₀ G₁ hI hJ x h0, tensor_link_inl_pos H₀ H₁ hI' hJ' x' h0']
          exact Eq.trans (congrArg (LinkGraph.liftTL (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ'))
            (e₀.link_eq (.inl ⟨x.val, h0⟩) (.inl ⟨x'.val, h0'⟩)
              (.name _ _ (Subtype.ext hv.symm)))) (hTL _)
        · have h0' : x'.val ∉ I₀'.names.names := by rw [hv]; exact fun h => h0 ((hI₀.2 _).mpr h)
          rw [tensor_link_inl_neg G₀ G₁ hI hJ x h0, tensor_link_inl_neg H₀ H₁ hI' hJ' x' h0']
          exact Eq.trans (congrArg (LinkGraph.liftTR (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ'))
            (e₁.link_eq (.inl ⟨x.val, (List.mem_append.mp x.property).resolve_left h0⟩)
              (.inl ⟨x'.val, (List.mem_append.mp x'.property).resolve_left h0'⟩)
              (.name _ _ (Subtype.ext hv.symm)))) (hTR _)
    | port v w hvw i j hij =>
        cases v with
        | inl v₀ =>
            subst hvw
            exact Eq.trans (congrArg (LinkGraph.liftTL (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ'))
              (e₀.link_eq (.inr ⟨v₀, i⟩) (.inr ⟨e₀.nodeTo v₀, j⟩)
                (.port v₀ (e₀.nodeTo v₀) rfl i j hij))) (hTL _)
        | inr v₁ =>
            subst hvw
            exact Eq.trans (congrArg (LinkGraph.liftTR (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ'))
              (e₁.link_eq (.inr ⟨v₁, i⟩) (.inr ⟨e₁.nodeTo v₁, j⟩)
                (.port v₁ (e₁.nodeTo v₁) rfl i j hij))) (hTR _)

/-! ### Reading (B) is an equivalence, and the quotient -/

theorem SameIface.refl (I : Iface Name) : SameIface I I := ⟨rfl, fun _ => Iff.rfl⟩

theorem SameIface.symm {I J : Iface Name} (h : SameIface I J) : SameIface J I :=
  ⟨h.1.symm, fun a => (h.2 a).symm⟩

theorem SameIface.trans {I J K : Iface Name} (h : SameIface I J) (h' : SameIface J K) :
    SameIface I K :=
  ⟨h.1.trans h'.1, fun a => (h.2 a).trans (h'.2 a)⟩

theorem SetEquiv.refl (P : Packed S Name) : SetEquiv P P := by
  cases P with
  | mk I J G => exact .mk (.refl I) (.refl J) ⟨(SupportEquiv.refl G).toSelfI⟩

theorem SetEquiv.symm {P Q : Packed S Name} (h : SetEquiv P Q) : SetEquiv Q P := by
  cases h with
  | mk hI hJ e =>
      obtain ⟨e⟩ := e
      exact .mk hI.symm hJ.symm ⟨e.symm⟩

theorem SetEquiv.trans {P Q R : Packed S Name} (h : SetEquiv P Q) (h' : SetEquiv Q R) :
    SetEquiv P R := by
  cases h with
  | mk hI hJ e =>
      cases h' with
      | mk hI' hJ' f =>
          obtain ⟨e⟩ := e
          obtain ⟨f⟩ := f
          exact .mk (hI.trans hI') (hJ.trans hJ') ⟨e.trans f⟩

/-- BiCoq's packed equivalence, as a `Setoid` — the finer quotient, kept
    for comparison. -/
def setSetoid (S : Sig Ctrl) (Name : Type) : Setoid (Packed S Name) :=
  ⟨SetEquiv, ⟨SetEquiv.refl, SetEquiv.symm, SetEquiv.trans⟩⟩

/-! ### TR-580's quotient: discard idle edges, then BiCoq's ≏

TR-580, Def 9.12: abstract bigraphs are classes under ≎, which is slightly
coarser than support equivalence: two bigraphs are identified when they
become support equivalent once their idle edges are removed.  With BiCoq's
heterogeneous ≏ that is `SetEquiv` between the leaned bigraphs
(`Bigraph/Idle.lean`), and it is a congruence because leaning commutes
with `◦` and `⊗` there. -/

/-- A packed bigraph, idle edges discarded. -/
def Packed.lean (P : Packed S Name) : Packed S Name := ⟨P.inner, P.outer, P.bg.lean⟩

/-- **Lean-support equivalence across set-equal interfaces** — TR-580's ≎,
    BiCoq's `lean(b₁) ≏ lean(b₂)`. -/
def LeanSetEquiv (P Q : Packed S Name) : Prop := SetEquiv P.lean Q.lean

theorem LeanSetEquiv.refl (P : Packed S Name) : LeanSetEquiv P P := SetEquiv.refl _

theorem LeanSetEquiv.symm {P Q : Packed S Name} (h : LeanSetEquiv P Q) : LeanSetEquiv Q P :=
  SetEquiv.symm h

theorem LeanSetEquiv.trans {P Q R : Packed S Name} (h : LeanSetEquiv P Q)
    (h' : LeanSetEquiv Q R) : LeanSetEquiv P R :=
  SetEquiv.trans h h'

/-- **BiCoq's ≏ implies TR-580's ≎.** -/
theorem SetEquiv.toLean {P Q : Packed S Name} (h : SetEquiv P Q) : LeanSetEquiv P Q := by
  cases h with
  | mk hI hJ e =>
      obtain ⟨e⟩ := e
      exact .mk hI hJ ⟨leanCongrI e⟩

/-- TR-580's ≎, as a `Setoid`. -/
def leanSetoid (S : Sig Ctrl) (Name : Type) : Setoid (Packed S Name) :=
  ⟨LeanSetEquiv, ⟨LeanSetEquiv.refl, LeanSetEquiv.symm, LeanSetEquiv.trans⟩⟩

/-- **Abstract bigraphs** — TR-580's, Def 9.12: packed bigraphs up to ≎. -/
def Abstract (S : Sig Ctrl) (Name : Type) : Type 1 := Quotient (leanSetoid S Name)

/-- The class of a bigraph. -/
def Abstract.mk {I J : Iface Name} (G : Bg S I J) : Abstract S Name :=
  Quotient.mk (leanSetoid S Name) ⟨I, J, G⟩

/-! ### Transferring a law -/

/-- A law stated across `ofMem` isos becomes an instance of (B) as it stands. -/
theorem SetEquiv.of_iso {I J I' J' : Iface Name} {G : Bg S I J} {H : Bg S I' J'}
    {hIw hIn hJw hJn}
    (e : SupportEquivI (IfaceIso.ofMem hIw hIn) (IfaceIso.ofMem hJw hJn) G H) :
    SetEquiv ⟨I, J, G⟩ ⟨I', J', H⟩ :=
  .mk ⟨hIw, hIn⟩ ⟨hJw, hJn⟩ ⟨e⟩

/-- …and of (A) given, in addition, that its interfaces are EQUAL. -/
theorem StrictEquiv.of_iso {I J I' J' : Iface Name} (hI : I = I') (hJ : J = J')
    {G : Bg S I J} {H : Bg S I' J'} {hIw hIn hJw hJn}
    (e : SupportEquivI (IfaceIso.ofMem hIw hIn) (IfaceIso.ofMem hJw hJn) G H) :
    StrictEquiv ⟨I, J, G⟩ ⟨I', J', H⟩ := by
  subst hI; subst hJ; exact .mk ⟨e.toSelf⟩

variable [DecidableEq Name] {I₁ J₁ I₂ J₂ I₃ J₃ : Iface Name}

/-- `∥`-associativity under (B). -/
theorem par_assoc_set (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (G₃ : Bg S I₃ J₃)
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    SetEquiv ⟨_, _, par (par G₁ G₂ h12) G₃ (ITO_par_left h12 h23 h13)⟩
      ⟨_, _, par G₁ (par G₂ G₃ h23) (ITO_par_right h12 h23 h13)⟩ :=
  SetEquiv.of_iso (par_assoc G₁ G₂ G₃ h12 h23 h13)

/-- `∥`-associativity under (A): it needs `Iface.par_assoc`, which holds
    because `∪` is associative on the nose. -/
theorem par_assoc_strict (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (G₃ : Bg S I₃ J₃)
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    StrictEquiv ⟨_, _, par (par G₁ G₂ h12) G₃ (ITO_par_left h12 h23 h13)⟩
      ⟨_, _, par G₁ (par G₂ G₃ h23) (ITO_par_right h12 h23 h13)⟩ :=
  StrictEquiv.of_iso (Iface.par_assoc _ _ _) (Iface.par_assoc _ _ _)
    (par_assoc G₁ G₂ G₃ h12 h23 h13)

/-! ### The operations, on abstract bigraphs

BiCoq composes across faces that are equal as SETS, via an isomorphism of
name sets that it implements as a list permutation ([BiCoq, §5.2]).  On
representatives that is `comp` with the renaming wiring `ofIfaceIso (ofMem …)`
in between; on abstract bigraphs it is a partial operation, so it is
`Option`-valued, and so is the tensor. -/

omit [DecidableEq Name] in
theorem SetEquiv.inner {P Q : Packed S Name} (h : SetEquiv P Q) : SameIface P.inner Q.inner := by
  cases h with | mk hI _ _ => exact hI

omit [DecidableEq Name] in
theorem SetEquiv.outer {P Q : Packed S Name} (h : SetEquiv P Q) : SameIface P.outer Q.outer := by
  cases h with | mk _ hJ _ => exact hJ

omit [DecidableEq Name] in
theorem LeanSetEquiv.inner {P Q : Packed S Name} (h : LeanSetEquiv P Q) :
    SameIface P.inner Q.inner :=
  SetEquiv.inner (P := P.lean) (Q := Q.lean) h

omit [DecidableEq Name] in
theorem LeanSetEquiv.outer {P Q : Packed S Name} (h : LeanSetEquiv P Q) :
    SameIface P.outer Q.outer :=
  SetEquiv.outer (P := P.lean) (Q := Q.lean) h

instance (I J : Iface Name) : Decidable (SameIface I J) :=
  decidable_of_iff (I.width = J.width ∧ (∀ a ∈ I.names.names, a ∈ J.names.names)
      ∧ (∀ a ∈ J.names.names, a ∈ I.names.names))
    ⟨fun ⟨hw, h₁, h₂⟩ => ⟨hw, fun a => ⟨h₁ a, h₂ a⟩⟩,
     fun ⟨hw, h⟩ => ⟨hw, fun a => (h a).mp, fun a => (h a).mpr⟩⟩

instance (X Y : NameSet Name) : Decidable (NameSet.Disjoint X Y) :=
  inferInstanceAs (Decidable (∀ x, x ∈ X.names → x ∉ Y.names))

/-- The renaming wirings of two pairs of same-as-a-set faces are
    equivalent across those faces. -/
def ofMem_wiring_equiv {J J' K K' : Iface Name} (hJ : SameIface J J') (hK : SameIface K K')
    (h : SameIface J K) (h' : SameIface J' K') :
    SupportEquivI (IfaceIso.ofMem hJ.1 hJ.2) (IfaceIso.ofMem hK.1 hK.2)
      (ofIfaceIso S (IfaceIso.ofMem h.1 h.2)) (ofIfaceIso S (IfaceIso.ofMem h'.1 h'.2)) :=
  wiringEquivI S _ _ (fun _ => Fin.ext rfl) (fun _ => Subtype.ext rfl)

/-- **BiCoq's composition** (§5.2), on packed bigraphs whose faces are the
    same set. -/
def compSet (Q P : Packed S Name) (h : SameIface P.outer Q.inner) : Packed S Name :=
  ⟨P.inner, Q.outer, comp Q.bg (comp (ofIfaceIso S (IfaceIso.ofMem h.1 h.2)) P.bg)⟩

theorem compSet_congr {P P' Q Q' : Packed S Name} (hP : SetEquiv P P') (hQ : SetEquiv Q Q')
    (h : SameIface P.outer Q.inner) (h' : SameIface P'.outer Q'.inner) :
    SetEquiv (compSet Q P h) (compSet Q' P' h') := by
  cases hP with
  | mk hI hJ e =>
      cases hQ with
      | mk hI' hJ' f =>
          obtain ⟨e⟩ := e
          obtain ⟨f⟩ := f
          exact .mk hI hJ' ⟨compCongrI f (compCongrI (ofMem_wiring_equiv hJ hI' h h') e)⟩

/-- **≎ is a congruence for composition.**  Lean each composite, lean its
    factors first (`leanComp`), compose the equivalences of the leaned
    factors (`compCongrI`), lean again (`leanCongrI`). -/
theorem leanComp_congr {I J K I' J' K' : Iface Name} {G : Bg S I J} {H : Bg S J K}
    {G' : Bg S I' J'} {H' : Bg S J' K'}
    (hG : LeanSetEquiv ⟨I, J, G⟩ ⟨I', J', G'⟩) (hH : LeanSetEquiv ⟨J, K, H⟩ ⟨J', K', H'⟩) :
    LeanSetEquiv ⟨I, K, comp H G⟩ ⟨I', K', comp H' G'⟩ := by
  have h1 : SetEquiv ⟨I, K, (comp H G).lean⟩ ⟨I, K, (comp H.lean G.lean).lean⟩ :=
    StrictEquiv.toSetEquiv (.mk ⟨leanComp H G⟩)
  have h3 : SetEquiv ⟨I', K', (comp H' G').lean⟩ ⟨I', K', (comp H'.lean G'.lean).lean⟩ :=
    StrictEquiv.toSetEquiv (.mk ⟨leanComp H' G'⟩)
  have hG' : SetEquiv ⟨I, J, G.lean⟩ ⟨I', J', G'.lean⟩ := hG
  have hH' : SetEquiv ⟨J, K, H.lean⟩ ⟨J', K', H'.lean⟩ := hH
  have h2 : SetEquiv ⟨I, K, (comp H.lean G.lean).lean⟩ ⟨I', K', (comp H'.lean G'.lean).lean⟩ := by
    cases hG' with
    | mk hI hJ e =>
        cases hH' with
        | mk _ hK f =>
            obtain ⟨e⟩ := e
            obtain ⟨f⟩ := f
            exact .mk hI hK ⟨leanCongrI (compCongrI f e)⟩
  exact h1.trans (h2.trans h3.symm)

/-- …and so for BiCoq's composition across set-equal faces. -/
theorem leanCompSet_congr {P P' Q Q' : Packed S Name} (hP : LeanSetEquiv P P')
    (hQ : LeanSetEquiv Q Q') (h : SameIface P.outer Q.inner) (h' : SameIface P'.outer Q'.inner) :
    LeanSetEquiv (compSet Q P h) (compSet Q' P' h') := by
  obtain ⟨I, J, G⟩ := P
  obtain ⟨I', J', G'⟩ := P'
  obtain ⟨J₂, K, H⟩ := Q
  obtain ⟨J₂', K', H'⟩ := Q'
  have hW : LeanSetEquiv ⟨J, J₂, ofIfaceIso S (IfaceIso.ofMem h.1 h.2)⟩
      ⟨J', J₂', ofIfaceIso S (IfaceIso.ofMem h'.1 h'.2)⟩ :=
    (SetEquiv.of_iso (ofMem_wiring_equiv hP.outer hQ.inner h h')).toLean
  exact leanComp_congr (leanComp_congr hP hW) hQ

/-- Composition of packed bigraphs, where it is defined. -/
def compOpt (Q P : Packed S Name) : Option (Packed S Name) :=
  if h : SameIface P.outer Q.inner then some (compSet Q P h) else none

/-- **Composition of abstract bigraphs**, defined when the faces agree as
    sets. -/
def Abstract.comp : Abstract S Name → Abstract S Name → Option (Abstract S Name) :=
  Quotient.lift₂ (fun Q P => (compOpt Q P).map (Quotient.mk (leanSetoid S Name))) (by
    intro Q P Q' P' hQ hP
    have hQ : LeanSetEquiv Q Q' := hQ
    have hP : LeanSetEquiv P P' := hP
    unfold compOpt
    by_cases h : SameIface P.outer Q.inner
    · have h' : SameIface P'.outer Q'.inner := (hP.outer.symm.trans h).trans hQ.inner
      rw [dif_pos h, dif_pos h']
      exact congrArg some (Quotient.sound (leanCompSet_congr hP hQ h h'))
    · have h' : ¬ SameIface P'.outer Q'.inner := fun h' =>
        h ((hP.outer.trans h').trans hQ.inner.symm)
      rw [dif_neg h, dif_neg h'])

omit [DecidableEq Name] in
theorem NameSet.disjoint_of_same {X Y X' Y' : NameSet Name}
    (hX : ∀ a, a ∈ X.names ↔ a ∈ X'.names) (hY : ∀ a, a ∈ Y.names ↔ a ∈ Y'.names)
    (h : NameSet.Disjoint X Y) : NameSet.Disjoint X' Y' :=
  fun a ha hb => h a ((hX a).mpr ha) ((hY a).mpr hb)

/-- Tensor of packed bigraphs, where it is defined. -/
def tensorOpt (P Q : Packed S Name) : Option (Packed S Name) :=
  if h : NameSet.Disjoint P.inner.names Q.inner.names ∧
      NameSet.Disjoint P.outer.names Q.outer.names then
    some ⟨_, _, tensor P.bg Q.bg h.1 h.2⟩
  else none

/-- **≎ is a congruence for the tensor**, as for composition. -/
theorem leanTensor_congr {I₀ J₀ I₁ J₁ I₀' J₀' I₁' J₁' : Iface Name}
    {G₀ : Bg S I₀ J₀} {H₀ : Bg S I₀' J₀'} {G₁ : Bg S I₁ J₁} {H₁ : Bg S I₁' J₁'}
    (h₀ : LeanSetEquiv ⟨I₀, J₀, G₀⟩ ⟨I₀', J₀', H₀⟩) (h₁ : LeanSetEquiv ⟨I₁, J₁, G₁⟩ ⟨I₁', J₁', H₁⟩)
    (hI : NameSet.Disjoint I₀.names I₁.names) (hJ : NameSet.Disjoint J₀.names J₁.names)
    (hI' : NameSet.Disjoint I₀'.names I₁'.names) (hJ' : NameSet.Disjoint J₀'.names J₁'.names) :
    LeanSetEquiv ⟨_, _, tensor G₀ G₁ hI hJ⟩ ⟨_, _, tensor H₀ H₁ hI' hJ'⟩ := by
  have h1 : SetEquiv ⟨_, _, (tensor G₀ G₁ hI hJ).lean⟩ ⟨_, _, (tensor G₀.lean G₁.lean hI hJ).lean⟩ :=
    StrictEquiv.toSetEquiv (.mk ⟨leanTensor G₀ G₁ hI hJ⟩)
  have h3 : SetEquiv ⟨_, _, (tensor H₀ H₁ hI' hJ').lean⟩
      ⟨_, _, (tensor H₀.lean H₁.lean hI' hJ').lean⟩ :=
    StrictEquiv.toSetEquiv (.mk ⟨leanTensor H₀ H₁ hI' hJ'⟩)
  have h₀' : SetEquiv ⟨I₀, J₀, G₀.lean⟩ ⟨I₀', J₀', H₀.lean⟩ := h₀
  have h₁' : SetEquiv ⟨I₁, J₁, G₁.lean⟩ ⟨I₁', J₁', H₁.lean⟩ := h₁
  have h2 : SetEquiv ⟨_, _, (tensor G₀.lean G₁.lean hI hJ).lean⟩
      ⟨_, _, (tensor H₀.lean H₁.lean hI' hJ').lean⟩ := by
    cases h₀' with
    | mk hI₀ hJ₀ e₀ =>
        cases h₁' with
        | mk hI₁ hJ₁ e₁ =>
            obtain ⟨e₀⟩ := e₀
            obtain ⟨e₁⟩ := e₁
            exact .mk (hI₀.tensor hI₁ hI hI') (hJ₀.tensor hJ₁ hJ hJ')
              ⟨leanCongrI (tensorCongrSet (hI₀ := hI₀) (hJ₀ := hJ₀) (hI₁ := hI₁) (hJ₁ := hJ₁)
                e₀ e₁ hI hJ hI' hJ')⟩
  exact h1.trans (h2.trans h3.symm)

/-- **Tensor of abstract bigraphs**, defined when the faces are disjoint. -/
def Abstract.tensor : Abstract S Name → Abstract S Name → Option (Abstract S Name) :=
  Quotient.lift₂ (fun P Q => (tensorOpt P Q).map (Quotient.mk (leanSetoid S Name))) (by
    intro P Q P' Q' hP hQ
    have hP : LeanSetEquiv P P' := hP
    have hQ : LeanSetEquiv Q Q' := hQ
    unfold tensorOpt
    by_cases h : NameSet.Disjoint P.inner.names Q.inner.names ∧
        NameSet.Disjoint P.outer.names Q.outer.names
    · have h' : NameSet.Disjoint P'.inner.names Q'.inner.names ∧
          NameSet.Disjoint P'.outer.names Q'.outer.names :=
        ⟨NameSet.disjoint_of_same hP.inner.2 hQ.inner.2 h.1,
         NameSet.disjoint_of_same hP.outer.2 hQ.outer.2 h.2⟩
      rw [dif_pos h, dif_pos h']
      refine congrArg some (Quotient.sound ?_)
      obtain ⟨I₀, J₀, G₀⟩ := P
      obtain ⟨I₁, J₁, G₁⟩ := Q
      obtain ⟨I₀', J₀', H₀⟩ := P'
      obtain ⟨I₁', J₁', H₁⟩ := Q'
      exact leanTensor_congr hP hQ h.1 h.2 h'.1 h'.2
    · have h' : ¬ (NameSet.Disjoint P'.inner.names Q'.inner.names ∧
          NameSet.Disjoint P'.outer.names Q'.outer.names) := fun h' =>
        h ⟨NameSet.disjoint_of_same hP.inner.symm.2 hQ.inner.symm.2 h'.1,
           NameSet.disjoint_of_same hP.outer.symm.2 hQ.outer.symm.2 h'.2⟩
      rw [dif_neg h, dif_neg h'])

/-- On representatives that compose on the nose, abstract composition is
    `comp`. -/
theorem Abstract.comp_mk {I J K : Iface Name} (H : Bg S J K) (G : Bg S I J) :
    Abstract.comp (Abstract.mk H) (Abstract.mk G) = some (Abstract.mk (Bg.comp H G)) := by
  show (compOpt ⟨J, K, H⟩ ⟨I, J, G⟩).map _ = _
  unfold compOpt
  rw [dif_pos (SameIface.refl J)]
  refine congrArg some (Quotient.sound (SetEquiv.toLean (StrictEquiv.toSetEquiv (.mk ⟨?_⟩))))
  exact compCongr (SupportEquiv.refl H)
    ((compCongr (SupportEquiv.trans
        (wiringCongr S (fun _ => Fin.ext rfl) (fun _ => Subtype.ext rfl))
        (id'_wiring S J).symm) (SupportEquiv.refl G)).trans (idComp G))

/-- Abstract composition across set-equal faces is `comp` with the renaming
    wiring between. -/
theorem Abstract.comp_mk_same {I J J' K : Iface Name} (H : Bg S J' K) (G : Bg S I J)
    (h : SameIface J J') :
    Abstract.comp (Abstract.mk H) (Abstract.mk G)
      = some (Abstract.mk (Bg.comp H (Bg.comp (ofIfaceIso S (IfaceIso.ofMem h.1 h.2)) G))) := by
  show (compOpt ⟨J', K, H⟩ ⟨I, J, G⟩).map _ = _
  unfold compOpt
  rw [dif_pos h]
  rfl

/-- …and abstract tensor is `tensor`. -/
theorem Abstract.tensor_mk {I₀ J₀ I₁ J₁ : Iface Name} (G₀ : Bg S I₀ J₀) (G₁ : Bg S I₁ J₁)
    (hI : NameSet.Disjoint I₀.names I₁.names) (hJ : NameSet.Disjoint J₀.names J₁.names) :
    Abstract.tensor (Abstract.mk G₀) (Abstract.mk G₁)
      = some (Abstract.mk (Bg.tensor G₀ G₁ hI hJ)) := by
  show (tensorOpt ⟨I₀, J₀, G₀⟩ ⟨I₁, J₁, G₁⟩).map _ = _
  unfold tensorOpt
  rw [dif_pos ⟨hI, hJ⟩]
  rfl

/-! ### The spm axioms, as equations between abstract bigraphs

Every law in `Spm.lean` is stated across interface isomorphisms that move
nothing — each site keeps its position and each name is carried to itself.
Such an isomorphism is `ofMem`, so each law is an instance of BiCoq's ≏
and hence an EQUATION in `Abstract`. -/

/-- An interface isomorphism that moves nothing. -/
def IfaceIso.Keeps {I I' : Iface Name} (ι : IfaceIso I I') : Prop :=
  (∀ s, (ι.siteTo s).val = s.val) ∧ (∀ x, (ι.nameTo x).val = x.val)

omit [DecidableEq Name] in
theorem le_of_keeps {m n : Nat} (f : Fin m → Fin n) (hf : ∀ s, (f s).val = s.val) :
    m ≤ n := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ k =>
      have h := (f ⟨k, Nat.lt_succ_self k⟩).isLt
      rw [hf] at h
      exact h

omit [DecidableEq Name] in
/-- A map that moves nothing is between interfaces that are the same set. -/
theorem IfaceIso.Keeps.same {I I' : Iface Name} {ι : IfaceIso I I'} (h : ι.Keeps) :
    SameIface I I' := by
  have hs : ∀ t, (ι.siteFrom t).val = t.val := fun t => by
    have := h.1 (ι.siteFrom t); rw [ι.site_right] at this; exact this.symm
  have hn : ∀ y, (ι.nameFrom y).val = y.val := fun y => by
    have := h.2 (ι.nameFrom y); rw [ι.name_right] at this; exact this.symm
  exact ⟨Nat.le_antisymm (le_of_keeps _ h.1) (le_of_keeps _ hs),
    fun a => ⟨fun ha => by
                have hp := (ι.nameTo ⟨a, ha⟩).property
                rw [h.2 ⟨a, ha⟩] at hp; exact hp,
              fun ha => by
                have hp := (ι.nameFrom ⟨a, ha⟩).property
                rw [hn ⟨a, ha⟩] at hp; exact hp⟩⟩

omit [DecidableEq Name] in
/-- `SupportEquivI` along pointwise-equal isomorphisms. -/
def SupportEquivI.congrIso {I I' J J' : Iface Name} {ι ι' : IfaceIso I I'}
    {κ κ' : IfaceIso J J'} {G : Bg S I J} {H : Bg S I' J'} (e : SupportEquivI ι κ G H)
    (hs : ∀ s, ι.siteTo s = ι'.siteTo s) (hn : ∀ x, ι.nameTo x = ι'.nameTo x)
    (hr : ∀ r, κ.siteTo r = κ'.siteTo r) (hy : ∀ y, κ.nameTo y = κ'.nameTo y) :
    SupportEquivI ι' κ' G H where
  nodeTo := e.nodeTo ; nodeFrom := e.nodeFrom
  edgeTo := e.edgeTo ; edgeFrom := e.edgeFrom
  node_left := e.node_left ; node_right := e.node_right
  edge_left := e.edge_left ; edge_right := e.edge_right
  ctrl_eq := e.ctrl_eq
  prnt_eq := fun w => by
    have h1 : mapPlaceI ι' e.nodeTo w = mapPlaceI ι e.nodeTo w := by
      cases w with
      | inl s => exact congrArg Sum.inl (hs s).symm
      | inr _ => rfl
    have h2 : ∀ r, mapParentI κ' e.nodeTo r = mapParentI κ e.nodeTo r := by
      intro r; cases r with
      | inl _ => rfl
      | inr q => exact congrArg Sum.inr (hr q).symm
    rw [h1, h2]; exact e.prnt_eq w
  link_eq := by
    intro p q hpq
    have h3 : ∀ r, mapLinkI κ' e.edgeTo r = mapLinkI κ e.edgeTo r := by
      intro r; cases r with
      | inl _ => rfl
      | inr y => exact congrArg Sum.inr (hy y).symm
    rw [h3]
    cases hpq with
    | name x x' hx => exact e.link_eq _ _ (.name x x' ((hn x).trans hx))
    | port v w hvw i j hij => exact e.link_eq _ _ (.port v w hvw i j hij)

omit [DecidableEq Name] in
/-- **A law across isomorphisms that move nothing is an instance of BiCoq's ≏.** -/
theorem SupportEquivI.toSetEquiv {I I' J J' : Iface Name} {ι : IfaceIso I I'}
    {κ : IfaceIso J J'} {G : Bg S I J} {H : Bg S I' J'} (e : SupportEquivI ι κ G H)
    (hι : ι.Keeps) (hκ : κ.Keeps) : SetEquiv ⟨I, J, G⟩ ⟨I', J', H⟩ :=
  .mk hι.same hκ.same ⟨e.congrIso (fun s => Fin.ext (hι.1 s)) (fun x => Subtype.ext (hι.2 x))
    (fun r => Fin.ext (hκ.1 r)) (fun y => Subtype.ext (hκ.2 y))⟩

namespace Abstract

omit [DecidableEq Name] in
theorem sound {I J : Iface Name} {G H : Bg S I J} (e : G ≏ H) : mk G = mk H :=
  Quotient.sound (StrictEquiv.toSetEquiv (.mk ⟨e⟩)).toLean

omit [DecidableEq Name] in
theorem soundI {I I' J J' : Iface Name} {ι : IfaceIso I I'} {κ : IfaceIso J J'}
    {G : Bg S I J} {H : Bg S I' J'} (e : SupportEquivI ι κ G H) (hι : ι.Keeps)
    (hκ : κ.Keeps) : mk G = mk H :=
  Quotient.sound (e.toSetEquiv hι hκ).toLean

omit [DecidableEq Name] in
/-- A law across `ofMem` isomorphisms is an equation. -/
theorem soundM {I I' J J' : Iface Name} {G : Bg S I J} {H : Bg S I' J'} {hIw hIn hJw hJn}
    (e : SupportEquivI (IfaceIso.ofMem hIw hIn) (IfaceIso.ofMem hJw hJn) G H) : mk G = mk H :=
  Quotient.sound (SetEquiv.of_iso e).toLean

variable {I J K L I₀ J₀ K₀ I₂ J₂ : Iface Name}

omit [DecidableEq Name] in
/-- **(C2)** -/
theorem comp_assoc (h : Bg S K L) (g : Bg S J K) (f : Bg S I J) :
    mk (Bg.comp h (Bg.comp g f)) = mk (Bg.comp (Bg.comp h g) f) := sound (assoc h g f)

omit [DecidableEq Name] in
/-- **(C3)** -/
theorem id_comp (f : Bg S I J) : mk (Bg.comp (id' S J) f) = mk f := sound (idComp f)

omit [DecidableEq Name] in
theorem comp_id (f : Bg S I J) : mk (Bg.comp f (id' S I)) = mk f := sound (compId f)

/-- **(M1)** -/
theorem tensor_assoc (f : Bg S I₀ J₀) (g : Bg S I₁ J₁) (k : Bg S I₂ J₂)
    (a01 : NameSet.Disjoint I₀.names I₁.names) (a02 : NameSet.Disjoint I₀.names I₂.names)
    (a12 : NameSet.Disjoint I₁.names I₂.names) (b01 : NameSet.Disjoint J₀.names J₁.names)
    (b02 : NameSet.Disjoint J₀.names J₂.names) (b12 : NameSet.Disjoint J₁.names J₂.names) :
    mk (Bg.tensor (Bg.tensor f g a01 b01) k (NameSet.dunion_disjoint_left a01 a02 a12)
        (NameSet.dunion_disjoint_left b01 b02 b12))
      = mk (Bg.tensor f (Bg.tensor g k a12 b12) (NameSet.disjoint_dunion_right a01 a02 a12)
        (NameSet.disjoint_dunion_right b01 b02 b12)) :=
  soundI (tensorAssocEquiv f g k a01 a02 a12 b01 b02 b12)
    ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩

/-- **(M2)** -/
theorem id_tensor (f : Bg S I J) :
    mk (Bg.tensor (id' S Iface.origin) f (Iface.origin_disjoint I) (Iface.origin_disjoint J))
      = mk f :=
  soundI (tensorIdLeft f) ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩

theorem tensor_id (f : Bg S I J) :
    mk (Bg.tensor f (id' S Iface.origin) (Iface.disjoint_origin I) (Iface.disjoint_origin J))
      = mk f :=
  soundI (tensorIdRight f) ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩

/-- **(M3)** -/
theorem tensor_comp (B₀ : Bg S J₀ K₀) (A₀ : Bg S I₀ J₀) (B₁ : Bg S J₁ K₁) (A₁ : Bg S I₁ J₁)
    (hI : NameSet.Disjoint I₀.names I₁.names) (hJ : NameSet.Disjoint J₀.names J₁.names)
    (hK : NameSet.Disjoint K₀.names K₁.names) :
    mk (Bg.tensor (Bg.comp B₀ A₀) (Bg.comp B₁ A₁) hI hK)
      = mk (Bg.comp (Bg.tensor B₀ B₁ hJ hK) (Bg.tensor A₀ A₁ hI hJ)) :=
  sound (tensorCompInterchange B₀ A₀ B₁ A₁ hI hJ hK)

/-- **(S1)** -/
theorem symmetry_origin (I : Iface Name) :
    mk (symmetry S I Iface.origin (Iface.disjoint_origin I) (Iface.origin_disjoint I))
      = mk (id' S I) :=
  soundI (symmetryOrigin S I) ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩

/-- **(S2)** -/
theorem symmetry_symmetry' (I J : Iface Name)
    (hIJ : NameSet.Disjoint I.names J.names) (hJI : NameSet.Disjoint J.names I.names) :
    mk (Bg.comp (symmetry S J I hJI hIJ) (symmetry S I J hIJ hJI)) = mk (id' S (I.tensor J hIJ)) :=
  sound (symmetry_symmetry I J hIJ hJI)

/-- **(S3)** -/
theorem symmetry_natural (f : Bg S I₀ I₁) (g : Bg S J₀ J₁)
    (hI : NameSet.Disjoint I₀.names J₀.names) (hI' : NameSet.Disjoint J₀.names I₀.names)
    (hJ : NameSet.Disjoint I₁.names J₁.names) (hJ' : NameSet.Disjoint J₁.names I₁.names) :
    mk (Bg.comp (symmetry S I₁ J₁ hJ hJ') (Bg.tensor f g hI hJ))
      = mk (Bg.comp (Bg.tensor g f hI' hJ') (symmetry S I₀ J₀ hI hI')) :=
  sound (symmetryNatural f g hI hI' hJ hJ')

/-- **(S4)** -/
theorem symmetry_tensor (I J K : Iface Name)
    (hIJ : NameSet.Disjoint I.names J.names) (hIK : NameSet.Disjoint I.names K.names)
    (hJK : NameSet.Disjoint J.names K.names) :
    mk (symmetry S (Iface.tensor I J hIJ) K
        (NameSet.dunion_disjoint_left hIJ hIK hJK)
        (NameSet.disjoint_comm (NameSet.dunion_disjoint_left hIJ hIK hJK)))
      = mk (Bg.comp
        (Bg.tensor (symmetry S I K hIK (NameSet.disjoint_comm hIK)) (id' S J)
          (NameSet.dunion_disjoint_left hIK hIJ (NameSet.disjoint_comm hJK))
          (NameSet.dunion_disjoint_left (NameSet.disjoint_comm hIK)
            (NameSet.disjoint_comm hJK) hIJ))
        (Bg.comp
          (ofIfaceIso S (IfaceIso.tensorAssoc I K J hIK hIJ (NameSet.disjoint_comm hJK)).symm)
          (Bg.tensor (id' S I) (symmetry S J K hJK (NameSet.disjoint_comm hJK))
            (NameSet.disjoint_dunion_right hIJ hIK hJK)
            (NameSet.disjoint_dunion_right hIK hIJ (NameSet.disjoint_comm hJK))))) :=
  soundI (symmetryTensor S I J K hIJ hIK hJK)
    ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩

/-! The derived operators' laws, likewise. -/

theorem par_eq_tensor' (G₀ : Bg S I₀ J₀) (G₁ : Bg S I₁ J₁)
    (hI : NameSet.Disjoint I₀.names I₁.names) (hJ : NameSet.Disjoint J₀.names J₁.names) :
    mk (par G₀ G₁ (ITO_of_disjoint hI)) = mk (Bg.tensor G₀ G₁ hI hJ) :=
  soundM (par_eq_tensor G₀ G₁ hI hJ)

theorem par_assoc' (G₁ : Bg S I₀ J₀) (G₂ : Bg S I₁ J₁) (G₃ : Bg S I₂ J₂)
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    mk (par (par G₁ G₂ h12) G₃ (ITO_par_left h12 h23 h13))
      = mk (par G₁ (par G₂ G₃ h23) (ITO_par_right h12 h23 h13)) :=
  soundM (Bg.par_assoc G₁ G₂ G₃ h12 h23 h13)

theorem mergeProd_assoc' (G₁ : Bg S I₀ J₀) (G₂ : Bg S I₁ J₁) (G₃ : Bg S I₂ J₂)
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    mk (mergeProd (mergeProd G₁ G₂ h12) G₃ (ITO_mergeProd_left h12 h23 h13))
      = mk (mergeProd G₁ (mergeProd G₂ G₃ h23) (ITO_mergeProd_right h12 h23 h13)) :=
  soundM (Bg.mergeProd_assoc G₁ G₂ G₃ h12 h23 h13)

theorem mergeProd_unit_left' {Y : NameSet Name} (G : Bg S I ⟨1, Y⟩) :
    mk (mergeProd (merge S 0) G (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil)))
      = mk G :=
  soundM (Bg.mergeProd_unit_left G)

theorem mergeProd_unit_right' {Y : NameSet Name} (G : Bg S I ⟨1, Y⟩) :
    mk (mergeProd G (merge S 0) (ITO_of_disjoint (fun _ _ h => absurd h List.not_mem_nil)))
      = mk G :=
  soundM (Bg.mergeProd_unit_right G)

/-- `|` is commutative on agents. -/
theorem mergeProd_comm' {J₁ J₂ : Iface Name} (G₁ : Bg S Iface.origin J₁)
    (G₂ : Bg S Iface.origin J₂) :
    mk (mergeProd G₁ G₂ (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil)))
      = mk (mergeProd G₂ G₁ (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil))) :=
  soundM (Bg.mergeProd_comm G₁ G₂)

theorem nest_id_left' (G : Bg S I J) :
    mk (nest (id' S ⟨J.width, NameSet.empty⟩) G : Bg S I J) = mk G :=
  sound (Bg.nest_id_left G)

theorem nest_id_right' {s : Nat} (G : Bg S ⟨s, NameSet.empty⟩ K) :
    mk (nest G (id' S ⟨s, NameSet.empty⟩)) = mk G :=
  soundM (Bg.nest_id_right G)

theorem nest_assoc' (G₁ : Bg S ⟨J₂.width, NameSet.empty⟩ K)
    (G₂ : Bg S ⟨J.width, NameSet.empty⟩ J₂) (G₃ : Bg S I J) :
    mk (nest (nest G₁ G₂) G₃)
      = mk (nest (J := ⟨J₂.width, NameSet.union J₂.names J.names⟩) G₁ (nest G₂ G₃)) :=
  soundM (Bg.nest_assoc G₁ G₂ G₃)

end Abstract

/-! ### TR-580's link axiom `/y ◦ y = id_ϵ`

TR-580 §10 lists, among the link axioms, *"/y ◦ y = id_ϵ"*, where `y : ϵ → y`
is the empty substitution: the name `y`, linked to nothing.  Closing it
leaves an edge that nothing links to — an idle edge.  So the axiom holds
in TR-580's quotient, and fails under BiCoq's ≏, which counts edges. -/

section CloseIdle

omit [DecidableEq Name] in
variable (S) in
/-- No edge of `/y ◦ y` is used: it has no inner names and no nodes. -/
theorem closeIdle_unused (y : Name) (e : (comp (closure S y) (subst S y NameSet.empty)).E) :
    ¬ (comp (closure S y) (subst S y NameSet.empty)).EdgeUsed e := by
  rintro ⟨p, _⟩
  cases p with
  | inl x => exact absurd x.property List.not_mem_nil
  | inr q =>
      obtain ⟨v, _⟩ := q
      cases v with
      | inl v => exact v.elim
      | inr v => exact v.elim

variable (S) in
/-- `/y ◦ y` and `id_ϵ`, idle edges discarded, are support equivalent. -/
def closeIdleLean (y : Name) :
    (comp (closure S y) (subst S y NameSet.empty)).lean ≏ (id' S Iface.origin).lean where
  nodeTo := fun v => by cases v with | inl v => exact v.elim | inr v => exact v.elim
  nodeFrom := fun v => v.elim
  edgeTo := fun x => (closeIdle_unused S y x.val x.property).elim
  edgeFrom := fun x => x.val.elim
  node_left := by intro v; cases v with | inl v => exact v.elim | inr v => exact v.elim
  node_right := fun v => v.elim
  edge_left := fun x => (closeIdle_unused S y x.val x.property).elim
  edge_right := fun x => x.val.elim
  ctrl_eq := by intro v; cases v with | inl v => exact v.elim | inr v => exact v.elim
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact s.elim0
    | inr v => cases v with | inl v => exact v.elim | inr v => exact v.elim
  link_eq := by
    intro p q _
    cases p with
    | inl x => exact absurd x.property List.not_mem_nil
    | inr r =>
        obtain ⟨v, _⟩ := r
        cases v with | inl v => exact v.elim | inr v => exact v.elim

/-- **`/y ◦ y = id_ϵ` in TR-580's quotient.** -/
theorem Abstract.closure_idle (y : Name) :
    Abstract.mk (Bg.comp (closure S y) (subst S y NameSet.empty))
      = Abstract.mk (id' S Iface.origin) :=
  Quotient.sound (StrictEquiv.toSetEquiv (.mk ⟨closeIdleLean S y⟩))

omit [DecidableEq Name] in
/-- **…and not under BiCoq's ≏**, which would need a bijection between
    the one edge of `/y ◦ y` and the none of `id_ϵ`. -/
theorem not_setEquiv_closure_idle (y : Name) :
    ¬ SetEquiv ⟨_, _, comp (closure S y) (subst S y NameSet.empty)⟩ ⟨_, _, id' S Iface.origin⟩ := by
  intro h
  cases h with
  | mk _ _ e =>
      obtain ⟨e⟩ := e
      exact (e.edgeTo (.inr ())).elim

end CloseIdle

/-! ### The example that separates them -/

section Example

variable (S) (X Y : NameSet Name) (h : NameSet.Disjoint X Y) (h' : NameSet.Disjoint Y X)

/-- `γ_{⟨0,X⟩,⟨0,Y⟩} : ⟨0, X++Y⟩ → ⟨0, Y++X⟩`, packed. -/
def symNames : Packed S Name :=
  ⟨_, _, symmetry S (Iface.ofNames X) (Iface.ofNames Y) h h'⟩

/-- `id_{⟨0, X++Y⟩}`, packed. -/
def idNames : Packed S Name :=
  ⟨_, _, id' S (Iface.tensor (Iface.ofNames X) (Iface.ofNames Y) h)⟩

/-- **(B) identifies `γ` on name-only interfaces with the identity**, as
    TR-580's `γ_{I,J} ≝ γ_{m,n} ⊗ id_{X⊎Y}` says it is. -/
theorem setEquiv_symmetry_id : SetEquiv (symNames S X Y h h') (idNames S X Y h) :=
  .mk ⟨rfl, fun _ => Iff.rfl⟩
    ⟨rfl, fun _ => List.mem_append.trans (or_comm.trans List.mem_append.symm)⟩
    ⟨SupportEquivI.transL (symmetry_wiring S _ _ h h')
      (SupportEquivI.transR
        (wiringEquivI S _ _ (fun s => absurd s.isLt (Nat.not_lt_zero _))
          (fun x => Subtype.ext (valPres_swapPoint h h' x).symm))
        (id'_wiring S _).symm)⟩

/-- **(A) does not**, as soon as both name sets are non-empty: the two
    outer faces are the lists `Y++X` and `X++Y`, which begin with names from
    disjoint sets. -/
theorem not_strictEquiv_symmetry_id (hX : X.names ≠ []) (hY : Y.names ≠ []) :
    ¬ StrictEquiv (symNames S X Y h h') (idNames S X Y h) := by
  intro hs
  have hl : Y.names ++ X.names = X.names ++ Y.names :=
    congrArg (fun I : Iface Name => I.names.names) hs.outer_eq
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hX
  obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hY
  rw [hx, hy, List.cons_append, List.cons_append] at hl
  have hyx : y = x := (List.cons.inj hl).1
  exact h x (by rw [hx]; exact List.mem_cons_self) (by rw [hy, ← hyx]; exact List.mem_cons_self)

end Example

end Bg

end Bigraph

/-! ## Axiom pins -/




