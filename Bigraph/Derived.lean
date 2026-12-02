/-
  The rest of BiCoq's elementary bigraphs (§2.2), and its derived operators
  (§6): parallel product `∥`, merge product `|`, nesting `·`.

  **Two design decisions, both made to avoid casts along interface
  equalities (as in `Spm.lean`).**

  *Every interface isomorphism here is the same one.*  Each law below
  compares interfaces that have equal width and the same names as a SET —
  `X ∪ ∅` against `X`, `(X∪Y)∪Z` against `X∪(Y∪Z)`, `X ∪ Y` against `X ⊎ Y`
  on disjoint names.  So there is one constructor, `IfaceIso.ofMem`, rather
  than one per law: widths by `Fin.cast`, names by rebuilding the subtype
  over the same `.val`.  Both are reconstructions and compute.

  *Name union is ordered so that the cases BiCoq could not normalise do
  normalise here.*  `X ∪ Y ≝ X.filter (∉ Y) ++ Y`, so `∅ ∪ Y` reduces to
  `Y`.  BiCoq reports that merge product and nesting come out at types like
  `⟨1+0, ∅∪(o₁∪o₂)⟩` and `⟨0+r₁, o₂∪o₁⟩`, and that it accepts these types
  rather than casting.  Here both come out at exactly the type BiCoq
  states, definitionally — see `mergeProd` and `nest`.  The reason is
  arithmetic: Coq's `plus` recurses on its first argument and Lean's
  `Nat.add` on its second, so the zero has to sit on the other side.  For
  `|` that needs nothing new; for `·` it means writing BiCoq's
  `(id_{0,o₂} ∥ b₁) ◦ b₂` as `(b₁ ∥ id_{0,o₂}) ◦ b₂` — see `nestCtx`.
-/
import Bigraph.Spm

namespace Bigraph

/-! ## Name union -/

namespace NameSet

variable {Name : Type} [DecidableEq Name]

/-- `X ∪ Y`, for name sets that may overlap: the names of `X` not in `Y`,
    then `Y`.  Ordered so that `∅ ∪ Y` reduces to `Y`. -/
def union (X Y : NameSet Name) : NameSet Name where
  names := X.names.filter (fun a => decide (a ∉ Y.names)) ++ Y.names
  nodup := List.nodup_append.mpr
    ⟨X.nodup.filter _, Y.nodup, fun a ha b hb heq => by
      subst heq
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact ha.2 hb⟩

theorem mem_union {X Y : NameSet Name} {a : Name} :
    a ∈ (union X Y).names ↔ a ∈ X.names ∨ a ∈ Y.names := by
  simp only [union, List.mem_append, List.mem_filter, decide_eq_true_eq]
  by_cases h : a ∈ Y.names <;> simp [h]

theorem mem_union_left {X Y : NameSet Name} {a : Name} (h : a ∈ X.names) :
    a ∈ (union X Y).names := mem_union.mpr (.inl h)

theorem mem_union_right {X Y : NameSet Name} {a : Name} (h : a ∈ Y.names) :
    a ∈ (union X Y).names := mem_union.mpr (.inr h)

theorem mem_right_of_not_left {X Y : NameSet Name} {a : Name}
    (h : a ∈ (union X Y).names) (hn : a ∉ X.names) : a ∈ Y.names :=
  (mem_union.mp h).resolve_left hn

def unionInl {X Y : NameSet Name} (x : X.Elt) : (union X Y).Elt :=
  ⟨x.val, mem_union_left x.property⟩

def unionInr {X Y : NameSet Name} (y : Y.Elt) : (union X Y).Elt :=
  ⟨y.val, mem_union_right y.property⟩

theorem mem_union_assoc {X Y Z : NameSet Name} {a : Name} :
    a ∈ (union (union X Y) Z).names ↔ a ∈ (union X (union Y Z)).names := by
  simp only [mem_union, or_assoc]

/-- A singleton name set. -/
def singleton (y : Name) : NameSet Name := ⟨[y], by simp⟩

end NameSet

namespace Iface

variable {Name : Type} [DecidableEq Name]

/-- `⟨m,X⟩ ∥ ⟨n,Y⟩ ≝ ⟨m+n, X∪Y⟩` — the interface of a parallel product. -/
def par (I J : Iface Name) : Iface Name :=
  ⟨I.width + J.width, NameSet.union I.names J.names⟩

end Iface

namespace Bg

variable {Ctrl Name : Type} {S : Sig Ctrl}

/-! ## One interface isomorphism for every law -/

/-- **Equal width, same names as a set.**  Every interface isomorphism the
    derived-operator laws need is one of these. -/
def IfaceIso.ofMem {I J : Iface Name} (hw : I.width = J.width)
    (hn : ∀ a, a ∈ I.names.names ↔ a ∈ J.names.names) : IfaceIso I J where
  siteTo := Fin.cast hw
  siteFrom := Fin.cast hw.symm
  site_left := fun _ => Fin.ext rfl
  site_right := fun _ => Fin.ext rfl
  nameTo := fun a => ⟨a.val, (hn a.val).mp a.property⟩
  nameFrom := fun a => ⟨a.val, (hn a.val).mpr a.property⟩
  name_left := fun _ => rfl
  name_right := fun _ => rfl

/-! ## Elementary bigraphs (§2.2)

`id` and `γ` are in `Spm.lean`.  `merge_n` and `y/X` are wirings; the
closure `/x` is not, because it owns an edge. -/

/-- `merge_n : ⟨n,∅⟩ → ⟨1,∅⟩` (§2.2.2) — every site into the one root. -/
def merge (S : Sig Ctrl) (n : Nat) :
    Bg S (Iface.ofWidth (Name := Name) n) (Iface.ofWidth 1) :=
  wiring S (fun _ => ⟨0, Nat.one_pos⟩) (fun x => absurd x.property List.not_mem_nil)

/-- `y/X : ⟨0,X⟩ → ⟨0,{y}⟩` (§2.2.4) — every inner name renamed to `y`.
    `X` may be empty: `y/∅` introduces an idle outer name. -/
def subst (S : Sig Ctrl) (y : Name) (X : NameSet Name) :
    Bg S (Iface.ofNames X) (Iface.ofNames (NameSet.singleton y)) :=
  wiring S id (fun _ => ⟨y, List.mem_singleton_self y⟩)

/-- `/x : ⟨0,{x}⟩ → ⟨0,∅⟩` (§2.2.5) — the inner name is linked to an edge
    that exports nothing.  Not a wiring: it owns that edge. -/
def closure (S : Sig Ctrl) (x : Name) :
    Bg S (Iface.ofNames (NameSet.singleton x)) Iface.origin where
  V := Empty
  E := Unit
  finV := PlaceGraph.emptyFin
  finE := LinkGraph.unitFin
  ctrl := fun v => v.elim
  prnt := fun w => match w with | .inl s => s.elim0 | .inr v => v.elim
  link := fun p => match p with | .inl _ => .inl () | .inr ⟨v, _⟩ => v.elim
  acyclic := fun v => v.elim
  atomic_childless := by intro v; exact v.elim

/-- `merge_1` is the identity on one site — a sanity check that the
    definition means what §2.2.2 says. -/
def merge_one (S : Sig Ctrl) :
    merge (Name := Name) S 1 ≏ id' S (Iface.ofWidth 1) :=
  SupportEquiv.symm <| SupportEquiv.trans (id'_wiring S _)
    (wiringCongr S (fun s => Fin.ext (by
        have h := s.isLt; simp only [Iface.ofWidth] at h ⊢; omega))
      (fun x => absurd x.property List.not_mem_nil))

/-- `y/{y}` is the identity on `{y}`. -/
def subst_self (S : Sig Ctrl) (y : Name) :
    subst S y (NameSet.singleton y) ≏ id' S (Iface.ofNames (NameSet.singleton y)) :=
  SupportEquiv.symm <| SupportEquiv.trans (id'_wiring S _)
    (wiringCongr S (fun _ => rfl)
      (fun x => Subtype.ext (List.mem_singleton.mp x.property)))

/-- The closure's edge is USED — linked from the inner name — so `/x` is not
    lean-equivalent to a bigraph without it.  This is what separates it from
    an idle edge, which BiCoq's equivalence ignores. -/
theorem closure_edge_used (S : Sig Ctrl) (x : Name) :
    (closure S x).EdgeUsed () :=
  ⟨.inl ⟨x, List.mem_singleton_self x⟩, rfl⟩

/-! ## Parallel product (§6.1) -/

variable {I₁ J₁ I₂ J₂ I₃ J₃ : Iface Name}

/-- **`iToO(b₁,b₂)`** (BiCoq §6.1): every inner name common to `b₁` and
    `b₂` is linked to the same outer name in both.  Stated on `.val`, so no
    transport between the two name types is ever needed. -/
def ITO (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) : Prop :=
  ∀ (x₁ : I₁.names.Elt) (x₂ : I₂.names.Elt), x₁.val = x₂.val →
    ∃ (y₁ : J₁.names.Elt) (y₂ : J₂.names.Elt), y₁.val = y₂.val ∧
      G₁.link (.inl x₁) = .inr y₁ ∧ G₂.link (.inl x₂) = .inr y₂

/-- BiCoq's Eq. (1): disjoint inner names make `iToO` vacuous. -/
theorem ITO_of_disjoint {G₁ : Bg S I₁ J₁} {G₂ : Bg S I₂ J₂}
    (h : NameSet.Disjoint I₁.names I₂.names) : ITO G₁ G₂ :=
  fun x₁ x₂ hx => absurd (hx ▸ x₂.property) (h x₁.val x₁.property)

variable [DecidableEq Name]

/-- A link of the left factor, as a link of the parallel product. -/
def liftPL {E₁ E₂ : Type} : E₁ ⊕ J₁.names.Elt →
    (E₁ ⊕ E₂) ⊕ (NameSet.union J₁.names J₂.names).Elt
  | .inl e => .inl (.inl e)
  | .inr y => .inr (NameSet.unionInl y)

/-- …and of the right. -/
def liftPR {E₁ E₂ : Type} : E₂ ⊕ J₂.names.Elt →
    (E₁ ⊕ E₂) ⊕ (NameSet.union J₁.names J₂.names).Elt
  | .inl e => .inl (.inr e)
  | .inr y => .inr (NameSet.unionInr y)

/-- **Parallel product `G₁ ∥ G₂`** (BiCoq §6.1): side by side like `⊗`, but
    names may be shared, and a shared name is one name.

    A shared inner name takes `G₁`'s link.  Under `iToO` that choice is
    immaterial — both link it to the same outer name — which is why BiCoq
    makes `iToO` the side condition.  It is carried as an argument for
    fidelity; the construction itself never consults it. -/
def par (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (_hito : ITO G₁ G₂) :
    Bg S (Iface.par I₁ I₂) (Iface.par J₁ J₂) where
  V := G₁.V ⊕ G₂.V
  E := G₁.E ⊕ G₂.E
  finV := G₁.finV.sum G₂.finV
  finE := G₁.finE.sum G₂.finE
  ctrl := Sum.elim G₁.ctrl G₂.ctrl
  prnt := PlaceGraph.tensorPrnt G₁.toPlace G₂.toPlace
  link := fun
    | .inl x =>
        if hx : x.val ∈ I₁.names.names then
          liftPL (J₂ := J₂) (E₂ := G₂.E) (G₁.link (.inl ⟨x.val, hx⟩))
        else
          liftPR (J₁ := J₁) (E₁ := G₁.E)
            (G₂.link (.inl ⟨x.val, NameSet.mem_right_of_not_left x.property hx⟩))
    | .inr p =>
        portElim (fun p₁ => liftPL (J₂ := J₂) (E₂ := G₂.E) (G₁.link (.inr p₁)))
                 (fun p₂ => liftPR (J₁ := J₁) (E₁ := G₁.E) (G₂.link (.inr p₂))) p
  acyclic := (PlaceGraph.tensor G₁.toPlace G₂.toPlace).acyclic
  atomic_childless := (PlaceGraph.tensor G₁.toPlace G₂.toPlace).atomic_childless

/-- `∥` on an inner name of the left factor. -/
theorem par_link_inl_pos (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (x : (Iface.par I₁ I₂).names.Elt) (hx : x.val ∈ I₁.names.names) :
    (par G₁ G₂ h).link (.inl x)
      = liftPL (J₂ := J₂) (E₂ := G₂.E) (G₁.link (.inl ⟨x.val, hx⟩)) := dif_pos hx

/-- `∥` on an inner name of the right factor only. -/
theorem par_link_inl_neg (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (x : (Iface.par I₁ I₂).names.Elt) (hx : x.val ∉ I₁.names.names) :
    (par G₁ G₂ h).link (.inl x)
      = liftPR (J₁ := J₁) (E₁ := G₁.E)
          (G₂.link (.inl ⟨x.val, NameSet.mem_right_of_not_left x.property hx⟩)) :=
  dif_neg hx

/-- `⊗` on an inner name of the left factor. -/
theorem tensor_link_inl_pos (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂)
    (hI : NameSet.Disjoint I₁.names I₂.names) (hJ : NameSet.Disjoint J₁.names J₂.names)
    (x : (Iface.tensor I₁ I₂ hI).names.Elt) (hx : x.val ∈ I₁.names.names) :
    (tensor G₁ G₂ hI hJ).link (.inl x)
      = LinkGraph.liftTL (E₁ := G₂.E) (hY := hJ) (G₁.link (.inl ⟨x.val, hx⟩)) :=
  dif_pos hx

/-- `⊗` on an inner name of the right factor. -/
theorem tensor_link_inl_neg (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂)
    (hI : NameSet.Disjoint I₁.names I₂.names) (hJ : NameSet.Disjoint J₁.names J₂.names)
    (x : (Iface.tensor I₁ I₂ hI).names.Elt) (hx : x.val ∉ I₁.names.names) :
    (tensor G₁ G₂ hI hJ).link (.inl x)
      = LinkGraph.liftTR (E₀ := G₁.E) (hY := hJ)
          (G₂.link (.inl ⟨x.val, (List.mem_append.mp x.property).resolve_left hx⟩)) :=
  dif_neg hx

/-- **The lifting lemma BiCoq needs for associativity**:
    `iToO(b₁,b₂) ∧ iToO(b₂,b₃) ∧ iToO(b₁,b₃) ⟹ iToO((b₁∥b₂),b₃)`. -/
theorem ITO_par_left {G₁ : Bg S I₁ J₁} {G₂ : Bg S I₂ J₂} {G₃ : Bg S I₃ J₃}
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    ITO (par G₁ G₂ h12) G₃ := by
  intro x x₃ hx
  by_cases h1 : x.val ∈ I₁.names.names
  · obtain ⟨y₁, y₃, hy, e₁, e₃⟩ := h13 ⟨x.val, h1⟩ x₃ hx
    refine ⟨NameSet.unionInl y₁, y₃, hy, ?_, e₃⟩
    simp only [par, e₁, liftPL]
    exact dif_pos h1
  · obtain ⟨y₂, y₃, hy, e₂, e₃⟩ :=
      h23 ⟨x.val, NameSet.mem_right_of_not_left x.property h1⟩ x₃ hx
    refine ⟨NameSet.unionInr y₂, y₃, hy, ?_, e₃⟩
    simp only [par, e₂, liftPR]
    exact dif_neg h1

/-- …and its mirror, for the other bracketing. -/
theorem ITO_par_right {G₁ : Bg S I₁ J₁} {G₂ : Bg S I₂ J₂} {G₃ : Bg S I₃ J₃}
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    ITO G₁ (par G₂ G₃ h23) := by
  intro x₁ x hx
  by_cases h2 : x.val ∈ I₂.names.names
  · obtain ⟨y₁, y₂, hy, e₁, e₂⟩ := h12 x₁ ⟨x.val, h2⟩ hx
    refine ⟨y₁, NameSet.unionInl y₂, hy, e₁, ?_⟩
    simp only [par, e₂, liftPL]
    exact dif_pos h2
  · obtain ⟨y₁, y₃, hy, e₁, e₃⟩ :=
      h13 x₁ ⟨x.val, NameSet.mem_right_of_not_left x.property h2⟩ hx
    refine ⟨y₁, NameSet.unionInr y₃, hy, e₁, ?_⟩
    simp only [par, e₃, liftPR]
    exact dif_neg h2

/-! ### The laws of `∥` (BiCoq §6.1) -/

/-- **`∥` is a derivative of `⊗`** — [BiCoq, §6.1]: on disjoint names,
    `b₁ ∥ b₂ = b₁ ⊗ b₂`.  Across `X ∪ Y ≅ X ⊎ Y`, which have the same
    members but not the same list. -/
def par_eq_tensor (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂)
    (hI : NameSet.Disjoint I₁.names I₂.names) (hJ : NameSet.Disjoint J₁.names J₂.names) :
    SupportEquivI
      (IfaceIso.ofMem (I := Iface.par I₁ I₂) (J := Iface.tensor I₁ I₂ hI) rfl
        (fun _ => NameSet.mem_union.trans List.mem_append.symm))
      (IfaceIso.ofMem (I := Iface.par J₁ J₂) (J := Iface.tensor J₁ J₂ hJ) rfl
        (fun _ => NameSet.mem_union.trans List.mem_append.symm))
      (par G₁ G₂ (ITO_of_disjoint hI)) (tensor G₁ G₂ hI hJ) where
  nodeTo := id ; nodeFrom := id ; edgeTo := id ; edgeFrom := id
  node_left := fun _ => rfl ; node_right := fun _ => rfl
  edge_left := fun _ => rfl ; edge_right := fun _ => rfl
  ctrl_eq := fun _ => rfl
  prnt_eq := by
    have key : ∀ r : Parent (G₁.V ⊕ G₂.V) (J₁.width + J₂.width),
        mapParentI (IfaceIso.ofMem (I := Iface.par J₁ J₂) (J := Iface.tensor J₁ J₂ hJ) rfl
          (fun _ => NameSet.mem_union.trans List.mem_append.symm)) id r = r := by
      intro r; cases r <;> rfl
    intro w
    cases w with
    | inl s => exact (key _).symm
    | inr v => exact (key _).symm
  link_eq := by
    have hL : ∀ r : G₁.E ⊕ J₁.names.Elt,
        LinkGraph.liftTL (E₁ := G₂.E) (hY := hJ) r
          = mapLinkI (IfaceIso.ofMem (I := Iface.par J₁ J₂) (J := Iface.tensor J₁ J₂ hJ) rfl
              (fun _ => NameSet.mem_union.trans List.mem_append.symm)) id
              (liftPL (J₂ := J₂) (E₂ := G₂.E) r) := by
      intro r; cases r <;> rfl
    have hR : ∀ r : G₂.E ⊕ J₂.names.Elt,
        LinkGraph.liftTR (E₀ := G₁.E) (hY := hJ) r
          = mapLinkI (IfaceIso.ofMem (I := Iface.par J₁ J₂) (J := Iface.tensor J₁ J₂ hJ) rfl
              (fun _ => NameSet.mem_union.trans List.mem_append.symm)) id
              (liftPR (J₁ := J₁) (E₁ := G₁.E) r) := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x x' hx =>
        have hv : x'.val = x.val := by rw [← hx]; rfl
        by_cases h1 : x.val ∈ I₁.names.names
        · rw [tensor_link_inl_pos G₁ G₂ hI hJ x' (hv ▸ h1), par_link_inl_pos G₁ G₂ _ x h1]
          subst hx; exact hL _
        · rw [tensor_link_inl_neg G₁ G₂ hI hJ x' (hv ▸ h1), par_link_inl_neg G₁ G₂ _ x h1]
          subst hx; exact hR _
    | port v w hvw i j hij =>
        subst hvw
        have hij' : i = j := Fin.ext hij
        subst hij'
        cases v with
        | inl v₁ => exact hL _
        | inr v₂ => exact hR _

/-- **`id_ε` is a left unit for `∥`.**  The names need no map (`∅ ∪ X`
    reduces to `X`); the sites do (`0 + m` does not reduce). -/
def par_origin_left (G : Bg S I₁ J₁) :
    SupportEquivI
      (IfaceIso.ofMem (I := Iface.par Iface.origin I₁) (J := I₁) (Nat.zero_add _)
        (fun _ => Iff.rfl))
      (IfaceIso.ofMem (I := Iface.par Iface.origin J₁) (J := J₁) (Nat.zero_add _)
        (fun _ => Iff.rfl))
      (par (id' S Iface.origin) G (ITO_of_disjoint (Iface.origin_disjoint I₁))) G where
  nodeTo := Sum.elim Empty.elim id
  nodeFrom := .inr
  edgeTo := Sum.elim Empty.elim id
  edgeFrom := .inr
  node_left := by intro v; cases v with | inl e => exact e.elim | inr _ => rfl
  node_right := fun _ => rfl
  edge_left := by intro e; cases e with | inl e => exact e.elim | inr _ => rfl
  edge_right := fun _ => rfl
  ctrl_eq := by intro v; cases v with | inl e => exact e.elim | inr _ => rfl
  prnt_eq := by
    have hP : ∀ r : Parent G.V J₁.width,
        mapParentI (IfaceIso.ofMem (I := Iface.par Iface.origin J₁) (J := J₁)
            (Nat.zero_add _) (fun _ => Iff.rfl)) (Sum.elim Empty.elim id)
          (PlaceGraph.liftT1 (V₀ := Empty) Iface.origin.width r) = r := by
      intro r
      cases r with
      | inl _ => rfl
      | inr q => exact congrArg Sum.inr (Fin.ext (Nat.zero_add _))
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left i => exact i.elim0
        | right s₁ =>
            have hs : (IfaceIso.ofMem (I := Iface.par Iface.origin I₁) (J := I₁)
                (Nat.zero_add _) (fun _ => Iff.rfl)).siteTo
                (Fin.natAdd Iface.origin.width s₁) = s₁ := Fin.ext (Nat.zero_add _)
            simp only [mapPlaceI, hs, par, toPlace, PlaceGraph.tensorPrnt,
              Fin.addCases_right]
            exact (hP _).symm
    | inr v =>
        cases v with
        | inl e => exact e.elim
        | inr _ => exact (hP _).symm
  link_eq := by
    have hR : ∀ r : G.E ⊕ J₁.names.Elt,
        mapLinkI (IfaceIso.ofMem (I := Iface.par Iface.origin J₁) (J := J₁)
            (Nat.zero_add _) (fun _ => Iff.rfl)) (Sum.elim Empty.elim id)
          (liftPR (J₁ := Iface.origin) (E₁ := Empty) r) = r := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        rw [par_link_inl_neg _ G _ x List.not_mem_nil]
        exact (hR _).symm
    | port v w hvw i j hij =>
        cases v with
        | inl e => exact e.elim
        | inr v₁ =>
            subst hvw
            have hij' : i = j := Fin.ext hij
            subst hij'
            exact (hR _).symm

/-- **`id_ε` is a right unit for `∥`.**  The mirror image: sites need no
    map (`m + 0` reduces), names do (`X ∪ ∅` does not). -/
def par_origin_right (G : Bg S I₁ J₁) :
    SupportEquivI
      (IfaceIso.ofMem (I := Iface.par I₁ Iface.origin) (J := I₁) rfl
        (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
      (IfaceIso.ofMem (I := Iface.par J₁ Iface.origin) (J := J₁) rfl
        (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
      (par G (id' S Iface.origin) (ITO_of_disjoint (Iface.disjoint_origin I₁))) G where
  nodeTo := Sum.elim id Empty.elim
  nodeFrom := .inl
  edgeTo := Sum.elim id Empty.elim
  edgeFrom := .inl
  node_left := by intro v; cases v with | inl _ => rfl | inr e => exact e.elim
  node_right := fun _ => rfl
  edge_left := by intro e; cases e with | inl _ => rfl | inr e => exact e.elim
  edge_right := fun _ => rfl
  ctrl_eq := by intro v; cases v with | inl _ => rfl | inr e => exact e.elim
  prnt_eq := by
    have hP : ∀ r : Parent G.V J₁.width,
        mapParentI (IfaceIso.ofMem (I := Iface.par J₁ Iface.origin) (J := J₁) rfl
            (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
          (Sum.elim id Empty.elim)
          (PlaceGraph.liftT0 (V₁ := Empty) Iface.origin.width r) = r := by
      intro r; cases r <;> rfl
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left s₀ =>
            simp only [mapPlaceI, par, toPlace, PlaceGraph.tensorPrnt, Fin.addCases_left]
            exact (hP _).symm
        | right i => exact i.elim0
    | inr v =>
        cases v with
        | inl _ => exact (hP _).symm
        | inr e => exact e.elim
  link_eq := by
    have hL : ∀ r : G.E ⊕ J₁.names.Elt,
        mapLinkI (IfaceIso.ofMem (I := Iface.par J₁ Iface.origin) (J := J₁) rfl
            (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
          (Sum.elim id Empty.elim)
          (liftPL (J₂ := Iface.origin) (E₂ := Empty) r) = r := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        rw [par_link_inl_pos G _ _ x
          ((NameSet.mem_union.mp x.property).resolve_right List.not_mem_nil)]
        exact (hL _).symm
    | port v w hvw i j hij =>
        cases v with
        | inl v₀ =>
            subst hvw
            have hij' : i = j := Fin.ext hij
            subst hij'
            exact (hL _).symm
        | inr e => exact e.elim

/-- **`∥` is associative** — BiCoq §6.1, which needed the lifting lemma to
    state it.  Here it is needed for exactly that and nothing more: with a
    left-biased link, both bracketings consult the leftmost factor that has
    the name, so the proof itself never looks at `iToO`. -/
def par_assoc (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (G₃ : Bg S I₃ J₃)
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    SupportEquivI
      (IfaceIso.ofMem (I := Iface.par (Iface.par I₁ I₂) I₃)
        (J := Iface.par I₁ (Iface.par I₂ I₃)) (Nat.add_assoc _ _ _)
        (fun _ => NameSet.mem_union_assoc))
      (IfaceIso.ofMem (I := Iface.par (Iface.par J₁ J₂) J₃)
        (J := Iface.par J₁ (Iface.par J₂ J₃)) (Nat.add_assoc _ _ _)
        (fun _ => NameSet.mem_union_assoc))
      (par (par G₁ G₂ h12) G₃ (ITO_par_left h12 h23 h13))
      (par G₁ (par G₂ G₃ h23) (ITO_par_right h12 h23 h13)) where
  nodeTo := PlaceGraph.sumAssoc
  nodeFrom := PlaceGraph.sumAssoc'
  edgeTo := PlaceGraph.sumAssoc
  edgeFrom := PlaceGraph.sumAssoc'
  node_left := PlaceGraph.sumAssoc'_sumAssoc
  node_right := PlaceGraph.sumAssoc_sumAssoc'
  edge_left := PlaceGraph.sumAssoc'_sumAssoc
  edge_right := PlaceGraph.sumAssoc_sumAssoc'
  ctrl_eq := by
    intro v
    cases v with
    | inl y => cases y <;> rfl
    | inr _ => rfl
  prnt_eq := by
    have hl : ∀ r : Parent G₁.V J₁.width,
        mapParentI (IfaceIso.ofMem (I := Iface.par (Iface.par J₁ J₂) J₃)
            (J := Iface.par J₁ (Iface.par J₂ J₃)) (Nat.add_assoc _ _ _)
            (fun _ => NameSet.mem_union_assoc)) PlaceGraph.sumAssoc
          (PlaceGraph.liftT0 (V₀ := G₁.V ⊕ G₂.V) (V₁ := G₃.V) J₃.width
            (PlaceGraph.liftT0 (V₀ := G₁.V) (V₁ := G₂.V) J₂.width r))
        = PlaceGraph.liftT0 (V₀ := G₁.V) (V₁ := G₂.V ⊕ G₃.V) (J₂.width + J₃.width) r := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (Fin.ext rfl)
    have hm : ∀ r : Parent G₂.V J₂.width,
        mapParentI (IfaceIso.ofMem (I := Iface.par (Iface.par J₁ J₂) J₃)
            (J := Iface.par J₁ (Iface.par J₂ J₃)) (Nat.add_assoc _ _ _)
            (fun _ => NameSet.mem_union_assoc)) PlaceGraph.sumAssoc
          (PlaceGraph.liftT0 (V₀ := G₁.V ⊕ G₂.V) (V₁ := G₃.V) J₃.width
            (PlaceGraph.liftT1 (V₀ := G₁.V) (V₁ := G₂.V) J₁.width r))
        = PlaceGraph.liftT1 (V₀ := G₁.V) (V₁ := G₂.V ⊕ G₃.V) J₁.width
            (PlaceGraph.liftT0 (V₀ := G₂.V) (V₁ := G₃.V) J₃.width r) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (Fin.ext rfl)
    have hr : ∀ r : Parent G₃.V J₃.width,
        mapParentI (IfaceIso.ofMem (I := Iface.par (Iface.par J₁ J₂) J₃)
            (J := Iface.par J₁ (Iface.par J₂ J₃)) (Nat.add_assoc _ _ _)
            (fun _ => NameSet.mem_union_assoc)) PlaceGraph.sumAssoc
          (PlaceGraph.liftT1 (V₀ := G₁.V ⊕ G₂.V) (V₁ := G₃.V) (J₁.width + J₂.width) r)
        = PlaceGraph.liftT1 (V₀ := G₁.V) (V₁ := G₂.V ⊕ G₃.V) J₁.width
            (PlaceGraph.liftT1 (V₀ := G₂.V) (V₁ := G₃.V) J₂.width r) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (Fin.ext (Nat.add_assoc _ _ _))
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left s' =>
            induction s' using Fin.addCases with
            | left s₀ =>
                have hs : (IfaceIso.ofMem (I := Iface.par (Iface.par I₁ I₂) I₃)
                    (J := Iface.par I₁ (Iface.par I₂ I₃)) (Nat.add_assoc _ _ _)
                    (fun _ => NameSet.mem_union_assoc)).siteTo
                    (Fin.castAdd I₃.width (Fin.castAdd I₂.width s₀))
                    = Fin.castAdd (I₂.width + I₃.width) s₀ := Fin.ext rfl
                simp only [mapPlaceI, hs]
                simp only [par, toPlace, Iface.par, PlaceGraph.tensorPrnt,
                  Fin.addCases_left]
                exact (hl _).symm
            | right s₁ =>
                have hs : (IfaceIso.ofMem (I := Iface.par (Iface.par I₁ I₂) I₃)
                    (J := Iface.par I₁ (Iface.par I₂ I₃)) (Nat.add_assoc _ _ _)
                    (fun _ => NameSet.mem_union_assoc)).siteTo
                    (Fin.castAdd I₃.width (Fin.natAdd I₁.width s₁))
                    = Fin.natAdd I₁.width (Fin.castAdd I₃.width s₁) := Fin.ext rfl
                simp only [mapPlaceI, hs]
                simp only [par, toPlace, Iface.par, PlaceGraph.tensorPrnt,
                  Fin.addCases_left, Fin.addCases_right]
                exact (hm _).symm
        | right s₂ =>
            -- stated at the spelling `induction` produced, `(par I₁ I₂).width`,
            -- and rewritten BEFORE `Iface.par` is unfolded anywhere
            have hs : (IfaceIso.ofMem (I := Iface.par (Iface.par I₁ I₂) I₃)
                (J := Iface.par I₁ (Iface.par I₂ I₃)) (Nat.add_assoc _ _ _)
                (fun _ => NameSet.mem_union_assoc)).siteTo
                (Fin.natAdd (Iface.par I₁ I₂).width s₂)
                = Fin.natAdd I₁.width (Fin.natAdd I₂.width s₂) :=
              Fin.ext (Nat.add_assoc _ _ _)
            simp only [mapPlaceI, hs]
            simp only [par, toPlace, Iface.par, PlaceGraph.tensorPrnt, Fin.addCases_right]
            exact (hr _).symm
    | inr v =>
        cases v with
        | inl y =>
            cases y with
            | inl _ => exact (hl _).symm
            | inr _ => exact (hm _).symm
        | inr _ => exact (hr _).symm
  link_eq := by
    have aL : ∀ r : G₁.E ⊕ J₁.names.Elt,
        liftPL (J₂ := Iface.par J₂ J₃) (E₂ := G₂.E ⊕ G₃.E) r
          = mapLinkI (IfaceIso.ofMem (I := Iface.par (Iface.par J₁ J₂) J₃)
              (J := Iface.par J₁ (Iface.par J₂ J₃)) (Nat.add_assoc _ _ _)
              (fun _ => NameSet.mem_union_assoc)) PlaceGraph.sumAssoc
            (liftPL (J₂ := J₃) (E₂ := G₃.E) (liftPL (J₂ := J₂) (E₂ := G₂.E) r)) := by
      intro r; cases r <;> rfl
    have aM : ∀ r : G₂.E ⊕ J₂.names.Elt,
        liftPR (J₁ := J₁) (E₁ := G₁.E) (liftPL (J₂ := J₃) (E₂ := G₃.E) r)
          = mapLinkI (IfaceIso.ofMem (I := Iface.par (Iface.par J₁ J₂) J₃)
              (J := Iface.par J₁ (Iface.par J₂ J₃)) (Nat.add_assoc _ _ _)
              (fun _ => NameSet.mem_union_assoc)) PlaceGraph.sumAssoc
            (liftPL (J₂ := J₃) (E₂ := G₃.E) (liftPR (J₁ := J₁) (E₁ := G₁.E) r)) := by
      intro r; cases r <;> rfl
    have aR : ∀ r : G₃.E ⊕ J₃.names.Elt,
        liftPR (J₁ := J₁) (E₁ := G₁.E) (liftPR (J₁ := J₂) (E₁ := G₂.E) r)
          = mapLinkI (IfaceIso.ofMem (I := Iface.par (Iface.par J₁ J₂) J₃)
              (J := Iface.par J₁ (Iface.par J₂ J₃)) (Nat.add_assoc _ _ _)
              (fun _ => NameSet.mem_union_assoc)) PlaceGraph.sumAssoc
            (liftPR (J₁ := Iface.par J₁ J₂) (E₁ := G₁.E ⊕ G₂.E) r) := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x x' hx =>
        have hv : x'.val = x.val := by rw [← hx]; rfl
        by_cases h1 : x.val ∈ I₁.names.names
        · have h12' : x.val ∈ (Iface.par I₁ I₂).names.names := NameSet.mem_union_left h1
          rw [par_link_inl_pos _ _ _ x h12',
            par_link_inl_pos G₁ G₂ h12 (⟨x.val, h12'⟩ : (Iface.par I₁ I₂).names.Elt) h1,
            par_link_inl_pos G₁ _ _ x' (by rw [hv]; exact h1)]
          subst hx; exact aL _
        · by_cases h2 : x.val ∈ I₂.names.names
          · have h12' : x.val ∈ (Iface.par I₁ I₂).names.names := NameSet.mem_union_right h2
            have h1' : x'.val ∉ I₁.names.names := by rw [hv]; exact h1
            have h2' : x'.val ∈ I₂.names.names := by rw [hv]; exact h2
            have h23' : x'.val ∈ (Iface.par I₂ I₃).names.names := NameSet.mem_union_left h2'
            rw [par_link_inl_pos _ _ _ x h12',
              par_link_inl_neg G₁ G₂ h12 (⟨x.val, h12'⟩ : (Iface.par I₁ I₂).names.Elt) h1,
              par_link_inl_neg G₁ _ _ x' h1',
              par_link_inl_pos G₂ G₃ h23 (⟨x'.val, h23'⟩ : (Iface.par I₂ I₃).names.Elt) h2']
            subst hx; exact aM _
          · have h12' : x.val ∉ (Iface.par I₁ I₂).names.names := fun hm =>
              (NameSet.mem_union.mp hm).elim h1 h2
            have h1' : x'.val ∉ I₁.names.names := by rw [hv]; exact h1
            have h2' : x'.val ∉ I₂.names.names := by rw [hv]; exact h2
            rw [par_link_inl_neg _ _ _ x h12', par_link_inl_neg G₁ _ _ x' h1']
            have h23' : x'.val ∈ (Iface.par I₂ I₃).names.names :=
              NameSet.mem_right_of_not_left x'.property h1'
            rw [par_link_inl_neg G₂ G₃ h23 (⟨x'.val, h23'⟩ : (Iface.par I₂ I₃).names.Elt) h2']
            subst hx; exact aR _
    | port v w hvw i j hij =>
        cases v with
        | inl y =>
            cases y with
            | inl v₀ =>
                subst hvw
                have hij' : i = j := Fin.ext hij
                subst hij'
                exact aL _
            | inr v₁ =>
                subst hvw
                have hij' : i = j := Fin.ext hij
                subst hij'
                exact aM _
        | inr v₂ =>
            subst hvw
            have hij' : i = j := Fin.ext hij
            subst hij'
            exact aR _

/-! ## Merge product (§6.2) -/

theorem fin_one_eq (a b : Fin 1) : a = b :=
  Fin.ext (by have := a.isLt; have := b.isLt; omega)

/-- The wrapper that turns `∥` into `|`: `merge_n ⊗ id_{0,U}`, exactly as
    BiCoq writes it — every root into one, every name straight through.

    Stated at `⟨n,U⟩ → ⟨1,U⟩`, and the tensor's own type
    `⟨n+0, ∅⊎U⟩ → ⟨1+0, ∅⊎U⟩` is that type definitionally: `n + 0`
    reduces because `Nat.add` recurses on its second argument, and `∅ ⊎ U`
    because `List.append` recurses on its first.  No cast. -/
def mergeWrap (S : Sig Ctrl) (n : Nat) (U : NameSet Name) : Bg S ⟨n, U⟩ ⟨1, U⟩ :=
  tensor (merge S n) (id' S (Iface.ofNames U))
    (NameSet.disjoint_empty_left _) (NameSet.disjoint_empty_left _)

/-- **Merge product `G₁ | G₂`** (BiCoq §6.2):
    `(merge_{r₁+r₂} ⊗ id_{0,o₁∪o₂}) ◦ (G₁ ∥ G₂)`.

    [BiCoq, §6.2] reports that it cannot give `b₁|b₂` the intended type
    `⟨s₁+s₂, i₁∪i₂⟩→⟨1, o₁∪o₂⟩`, since Coq computes it as
    `⟨s₁+s₂, i₁∪i₂⟩→⟨1+0, ∅∪(o₁∪o₂)⟩`.  Here it is stated at the intended
    type and checks by unfolding alone — see `mergeWrap`. -/
def mergeProd (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂) :
    Bg S (Iface.par I₁ I₂) ⟨1, NameSet.union J₁.names J₂.names⟩ :=
  comp (J := Iface.par J₁ J₂)
    (mergeWrap S (J₁.width + J₂.width) (NameSet.union J₁.names J₂.names)) (par G₁ G₂ h)

/-- Where `|` sends a parent: a node stays, every root becomes root 0. -/
def collapseP {V : Type} {n : Nat} : Parent V n → Parent (V ⊕ (Empty ⊕ Empty)) 1
  | .inl v => .inl (.inl v)
  | .inr _ => .inr ⟨0, Nat.one_pos⟩

/-- Where `|` sends a link: unchanged, the wrapper has no edges of its own
    that anything reaches. -/
def mergeLift {E : Type} {U : NameSet Name} : E ⊕ U.Elt → (E ⊕ (Empty ⊕ Empty)) ⊕ U.Elt
  | .inl e => .inl (.inl e)
  | .inr y => .inr y

theorem mergeWrap_prnt_site (n : Nat) (U : NameSet Name) (q : Fin n) :
    (mergeWrap S n U).prnt (.inl q) = .inr ⟨0, Nat.one_pos⟩ := by
  simp only [mergeWrap, tensor, toPlace, PlaceGraph.tensorPrnt]
  exact Fin.addCases_left q

theorem mergeWrap_link_name (n : Nat) (U : NameSet Name) (y : U.Elt) :
    (mergeWrap S n U).link (.inl y) = .inr y := by
  simp only [mergeWrap, tensor, toLink, LinkGraph.tensor, NameSet.elimElt]
  exact dif_neg List.not_mem_nil

theorem liftL_mergeWrap {V : Type} (n : Nat) (U : NameSet Name) (r : Parent V n) :
    PlaceGraph.liftL (mergeWrap S n U).toPlace r = collapseP r := by
  cases r with
  | inl _ => rfl
  | inr q =>
      show PlaceGraph.liftR V ((mergeWrap S n U).prnt (.inl q)) = _
      rw [mergeWrap_prnt_site]; rfl

theorem liftE0_mergeWrap {E : Type} (n : Nat) (U : NameSet Name) (r : E ⊕ U.Elt) :
    LinkGraph.liftE0 (E₀ := E) (mergeWrap S n U).toLink r = mergeLift r := by
  cases r with
  | inl _ => rfl
  | inr y =>
      show LinkGraph.liftE1 (mergeWrap S n U).toLink ((mergeWrap S n U).link (.inl y)) = _
      rw [mergeWrap_link_name]; rfl

theorem mergeProd_prnt_site (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (s : Fin (Iface.par I₁ I₂).width) :
    (mergeProd G₁ G₂ h).prnt (.inl s) = collapseP ((par G₁ G₂ h).prnt (.inl s)) :=
  liftL_mergeWrap _ _ _

theorem mergeProd_prnt_node (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (v : (par G₁ G₂ h).V) :
    (mergeProd G₁ G₂ h).prnt (.inr (.inl v)) = collapseP ((par G₁ G₂ h).prnt (.inr v)) :=
  liftL_mergeWrap _ _ _

theorem mergeProd_link_inl (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (x : (Iface.par I₁ I₂).names.Elt) :
    (mergeProd G₁ G₂ h).link (.inl x) = mergeLift ((par G₁ G₂ h).link (.inl x)) :=
  liftE0_mergeWrap _ _ _

theorem mergeProd_link_port (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (v : (par G₁ G₂ h).V) (i : Fin (S.ar ((par G₁ G₂ h).ctrl v))) :
    (mergeProd G₁ G₂ h).link (.inr ⟨.inl v, i⟩)
      = mergeLift ((par G₁ G₂ h).link (.inr ⟨v, i⟩)) :=
  liftE0_mergeWrap _ _ _

theorem par_prnt_site_left (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (s : Fin I₁.width) :
    (par G₁ G₂ h).prnt (.inl (Fin.castAdd I₂.width s))
      = PlaceGraph.liftT0 (V₁ := G₂.V) J₂.width (G₁.prnt (.inl s)) := by
  simp only [par, toPlace, PlaceGraph.tensorPrnt, Fin.addCases_left]
  rfl

theorem par_prnt_site_right (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (s : Fin I₂.width) :
    (par G₁ G₂ h).prnt (.inl (Fin.natAdd I₁.width s))
      = PlaceGraph.liftT1 (V₀ := G₁.V) J₁.width (G₂.prnt (.inl s)) := by
  simp only [par, toPlace, PlaceGraph.tensorPrnt, Fin.addCases_right]
  rfl

/-! The four ways a parent of `G₁ | G₂` arises, and the two ways a port's
link does: each is the corresponding clause of `∥`, collapsed. -/

theorem mergeProd_prnt_site_left (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (s : Fin I₁.width) :
    (mergeProd G₁ G₂ h).prnt (.inl (Fin.castAdd I₂.width s))
      = collapseP (PlaceGraph.liftT0 (V₁ := G₂.V) J₂.width (G₁.prnt (.inl s))) :=
  (mergeProd_prnt_site G₁ G₂ h _).trans (congrArg collapseP (par_prnt_site_left G₁ G₂ h s))

theorem mergeProd_prnt_site_right (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (s : Fin I₂.width) :
    (mergeProd G₁ G₂ h).prnt (.inl (Fin.natAdd I₁.width s))
      = collapseP (PlaceGraph.liftT1 (V₀ := G₁.V) J₁.width (G₂.prnt (.inl s))) :=
  (mergeProd_prnt_site G₁ G₂ h _).trans (congrArg collapseP (par_prnt_site_right G₁ G₂ h s))

theorem mergeProd_prnt_node_left (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (v : G₁.V) :
    (mergeProd G₁ G₂ h).prnt (.inr (.inl (.inl v)))
      = collapseP (PlaceGraph.liftT0 (V₁ := G₂.V) J₂.width (G₁.prnt (.inr v))) :=
  mergeProd_prnt_node G₁ G₂ h (.inl v)

theorem mergeProd_prnt_node_right (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (v : G₂.V) :
    (mergeProd G₁ G₂ h).prnt (.inr (.inl (.inr v)))
      = collapseP (PlaceGraph.liftT1 (V₀ := G₁.V) J₁.width (G₂.prnt (.inr v))) :=
  mergeProd_prnt_node G₁ G₂ h (.inr v)

theorem mergeProd_link_port_left (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (v : G₁.V) (i : Fin (S.ar (G₁.ctrl v))) :
    (mergeProd G₁ G₂ h).link (.inr ⟨.inl (.inl v), i⟩)
      = mergeLift (liftPL (J₂ := J₂) (E₂ := G₂.E) (G₁.link (.inr ⟨v, i⟩))) :=
  mergeProd_link_port G₁ G₂ h (.inl v) i

theorem mergeProd_link_port_right (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (h : ITO G₁ G₂)
    (v : G₂.V) (i : Fin (S.ar (G₂.ctrl v))) :
    (mergeProd G₁ G₂ h).link (.inr ⟨.inl (.inr v), i⟩)
      = mergeLift (liftPR (J₁ := J₁) (E₁ := G₁.E) (G₂.link (.inr ⟨v, i⟩))) :=
  mergeProd_link_port G₁ G₂ h (.inr v) i

/-- `iToO` passes through `|` on the left: a name of `G₁ | G₂` is linked
    exactly where `G₁ ∥ G₂` links it. -/
theorem ITO_mergeProd_left {G₁ : Bg S I₁ J₁} {G₂ : Bg S I₂ J₂} {G₃ : Bg S I₃ J₃}
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    ITO (mergeProd G₁ G₂ h12) G₃ := by
  intro x x₃ hx
  obtain ⟨y, y₃, hy, e, e₃⟩ := ITO_par_left h12 h23 h13 x x₃ hx
  exact ⟨y, y₃, hy, by rw [mergeProd_link_inl, e]; rfl, e₃⟩

/-- …and on the right. -/
theorem ITO_mergeProd_right {G₁ : Bg S I₁ J₁} {G₂ : Bg S I₂ J₂} {G₃ : Bg S I₃ J₃}
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    ITO G₁ (mergeProd G₂ G₃ h23) := by
  intro x₁ x hx
  obtain ⟨y₁, y, hy, e₁, e⟩ := ITO_par_right h12 h23 h13 x₁ x hx
  exact ⟨y₁, y, hy, e₁, by rw [mergeProd_link_inl, e]; rfl⟩

/-- The node (and edge) map of `merge_0 | G ≅ G`: everything but `G`'s own
    nodes is empty. -/
def dropL {A : Type} : (Empty ⊕ A) ⊕ (Empty ⊕ Empty) → A
  | .inl (.inr a) => a
  | .inl (.inl e) => e.elim
  | .inr (.inl e) => e.elim
  | .inr (.inr e) => e.elim

/-- …and of `G | merge_0 ≅ G`. -/
def dropR {A : Type} : (A ⊕ Empty) ⊕ (Empty ⊕ Empty) → A
  | .inl (.inl a) => a
  | .inl (.inr e) => e.elim
  | .inr (.inl e) => e.elim
  | .inr (.inr e) => e.elim

theorem dropL_left {A : Type} (v : (Empty ⊕ A) ⊕ (Empty ⊕ Empty)) :
    Sum.inl (Sum.inr (dropL v)) = v := by
  rcases v with (e | a) | (e | e) <;> first | rfl | exact e.elim

theorem dropR_left {A : Type} (v : (A ⊕ Empty) ⊕ (Empty ⊕ Empty)) :
    Sum.inl (Sum.inl (dropR v)) = v := by
  rcases v with (a | e) | (e | e) <;> first | rfl | exact e.elim

/-- **`merge_0` is a left unit for `|`** (BiCoq §6.2), on a PRIME bigraph —
    one root.  Typing forces that: `merge_0 | G` always has exactly one
    root, so it can only be compared with a `G` that has one.  The inner
    face needs `0 + s ≅ s`, because `0 + s` does not reduce; the names need
    nothing, because `∅ ∪ X` does. -/
def mergeProd_unit_left {Y : NameSet Name} (G : Bg S I₁ ⟨1, Y⟩) :
    SupportEquivI
      (IfaceIso.ofMem (I := Iface.par (Iface.ofWidth 0) I₁) (J := I₁) (Nat.zero_add _)
        (fun _ => Iff.rfl))
      (IfaceIso.ofMem (I := ⟨1, NameSet.union NameSet.empty Y⟩) (J := ⟨1, Y⟩) rfl
        (fun _ => Iff.rfl))
      (mergeProd (merge S 0) G (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil)))
      G where
  nodeTo := dropL
  nodeFrom := fun v => .inl (.inr v)
  edgeTo := dropL
  edgeFrom := fun e => .inl (.inr e)
  node_left := dropL_left
  node_right := fun _ => rfl
  edge_left := dropL_left
  edge_right := fun _ => rfl
  ctrl_eq := by
    intro v; rcases v with (e | v) | (e | e) <;> first | rfl | exact e.elim
  prnt_eq := by
    have hP : ∀ r : Parent G.V 1,
        r = mapParentI (IfaceIso.ofMem (I := ⟨1, NameSet.union NameSet.empty Y⟩)
            (J := ⟨1, Y⟩) rfl (fun _ => Iff.rfl)) dropL
          (collapseP (PlaceGraph.liftT1 (V₀ := Empty) 1 r)) := by
      intro r; cases r with
      | inl _ => rfl
      | inr q => exact congrArg Sum.inr (fin_one_eq _ _)
    intro w
    cases w with
    | inl s =>
        refine Eq.trans ?_ (congrArg _ (mergeProd_prnt_site _ _ _ s).symm)
        induction s using Fin.addCases with
        | left i => exact i.elim0
        | right s₁ =>
            have hs : (IfaceIso.ofMem (I := Iface.par (Iface.ofWidth 0) I₁) (J := I₁)
                (Nat.zero_add _) (fun _ => Iff.rfl)).siteTo
                (Fin.natAdd (Iface.ofWidth 0).width s₁) = s₁ := Fin.ext (Nat.zero_add _)
            simp only [mapPlaceI, hs, par, toPlace, PlaceGraph.tensorPrnt,
              Fin.addCases_right]
            exact hP _
    | inr v =>
        rcases v with (e | v) | (e | e)
        · exact e.elim
        · exact (hP _).trans (congrArg _ (mergeProd_prnt_node (merge S 0) G _ (.inr v)).symm)
        · exact e.elim
        · exact e.elim
  link_eq := by
    have hR : ∀ r : G.E ⊕ Y.Elt,
        r = mapLinkI (IfaceIso.ofMem (I := ⟨1, NameSet.union NameSet.empty Y⟩)
            (J := ⟨1, Y⟩) rfl (fun _ => Iff.rfl)) dropL
          (mergeLift (liftPR (J₁ := Iface.ofWidth 1) (J₂ := ⟨1, Y⟩) (E₁ := Empty) r)) := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        refine (hR _).trans (congrArg _
          ((mergeProd_link_inl (merge S 0) G _ x).trans ?_).symm)
        rw [par_link_inl_neg _ G _ x List.not_mem_nil]
        rfl
    | port v w hvw i j hij =>
        rcases v with (e | v) | (e | e)
        · exact e.elim
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (hR _).trans (congrArg _ (mergeProd_link_port (merge S 0) G _ (.inr v) i).symm)
        · exact e.elim
        · exact e.elim

/-- **`merge_0` is a right unit for `|`**, on a prime bigraph.  Here the
    widths need nothing, because `s + 0` reduces, and the names need
    `X ∪ ∅ ≅ X`, because the filter against `∅` does not. -/
def mergeProd_unit_right {Y : NameSet Name} (G : Bg S I₁ ⟨1, Y⟩) :
    SupportEquivI
      (IfaceIso.ofMem (I := Iface.par I₁ (Iface.ofWidth 0)) (J := I₁) rfl
        (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
      (IfaceIso.ofMem (I := ⟨1, NameSet.union Y NameSet.empty⟩) (J := ⟨1, Y⟩) rfl
        (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
      (mergeProd G (merge S 0) (ITO_of_disjoint (fun _ _ h => absurd h List.not_mem_nil)))
      G where
  nodeTo := dropR
  nodeFrom := fun v => .inl (.inl v)
  edgeTo := dropR
  edgeFrom := fun e => .inl (.inl e)
  node_left := dropR_left
  node_right := fun _ => rfl
  edge_left := dropR_left
  edge_right := fun _ => rfl
  ctrl_eq := by
    intro v; rcases v with (v | e) | (e | e) <;> first | rfl | exact e.elim
  prnt_eq := by
    have hP : ∀ r : Parent G.V 1,
        r = mapParentI (IfaceIso.ofMem (I := ⟨1, NameSet.union Y NameSet.empty⟩)
            (J := ⟨1, Y⟩) rfl (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
          dropR (collapseP (PlaceGraph.liftT0 (V₁ := Empty) 1 r)) := by
      intro r; cases r with
      | inl _ => rfl
      | inr q => exact congrArg Sum.inr (fin_one_eq _ _)
    intro w
    cases w with
    | inl s =>
        refine Eq.trans ?_ (congrArg _ (mergeProd_prnt_site _ _ _ s).symm)
        induction s using Fin.addCases with
        | left s₀ =>
            simp only [mapPlaceI, par, toPlace, PlaceGraph.tensorPrnt, Fin.addCases_left]
            exact hP _
        | right i => exact i.elim0
    | inr v =>
        rcases v with (v | e) | (e | e)
        · exact (hP _).trans (congrArg _ (mergeProd_prnt_node G (merge S 0) _ (.inl v)).symm)
        · exact e.elim
        · exact e.elim
        · exact e.elim
  link_eq := by
    have hR : ∀ r : G.E ⊕ Y.Elt,
        r = mapLinkI (IfaceIso.ofMem (I := ⟨1, NameSet.union Y NameSet.empty⟩)
            (J := ⟨1, Y⟩) rfl (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
          dropR (mergeLift (liftPL (J₁ := ⟨1, Y⟩) (J₂ := Iface.ofWidth 1) (E₂ := Empty) r)) := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        refine (hR _).trans (congrArg _
          ((mergeProd_link_inl G (merge S 0) _ x).trans ?_).symm)
        rw [par_link_inl_pos G _ _ x
          ((NameSet.mem_union.mp x.property).resolve_right List.not_mem_nil)]
        rfl
    | port v w hvw i j hij =>
        rcases v with (v | e) | (e | e)
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (hR _).trans (congrArg _ (mergeProd_link_port G (merge S 0) _ (.inl v) i).symm)
        · exact e.elim
        · exact e.elim
        · exact e.elim

/-- The node (and edge) correspondence of `|`-associativity: the three
    factors' nodes move, and the two wrappers own none. -/
def mAssoc {A B C : Type} :
    (((A ⊕ B) ⊕ (Empty ⊕ Empty)) ⊕ C) ⊕ (Empty ⊕ Empty) →
      (A ⊕ ((B ⊕ C) ⊕ (Empty ⊕ Empty))) ⊕ (Empty ⊕ Empty)
  | .inl (.inl (.inl (.inl a))) => .inl (.inl a)
  | .inl (.inl (.inl (.inr b))) => .inl (.inr (.inl (.inl b)))
  | .inl (.inr c) => .inl (.inr (.inl (.inr c)))
  | .inl (.inl (.inr w)) => .inr w
  | .inr w => .inr w

def mAssoc' {A B C : Type} :
    (A ⊕ ((B ⊕ C) ⊕ (Empty ⊕ Empty))) ⊕ (Empty ⊕ Empty) →
      (((A ⊕ B) ⊕ (Empty ⊕ Empty)) ⊕ C) ⊕ (Empty ⊕ Empty)
  | .inl (.inl a) => .inl (.inl (.inl (.inl a)))
  | .inl (.inr (.inl (.inl b))) => .inl (.inl (.inl (.inr b)))
  | .inl (.inr (.inl (.inr c))) => .inl (.inr c)
  | .inl (.inr (.inr w)) => .inr w
  | .inr w => .inr w

theorem mAssoc'_mAssoc {A B C : Type}
    (v : (((A ⊕ B) ⊕ (Empty ⊕ Empty)) ⊕ C) ⊕ (Empty ⊕ Empty)) :
    mAssoc' (mAssoc v) = v := by
  rcases v with (((a | b) | (e | e)) | c) | (e | e) <;> first | rfl | exact e.elim

theorem mAssoc_mAssoc' {A B C : Type}
    (v : (A ⊕ ((B ⊕ C) ⊕ (Empty ⊕ Empty))) ⊕ (Empty ⊕ Empty)) :
    mAssoc (mAssoc' v) = v := by
  rcases v with (a | ((b | c) | (e | e))) | (e | e) <;> first | rfl | exact e.elim

/-- **`|` is associative** (BiCoq §6.2), across `(X∪Y)∪Z ≅ X∪(Y∪Z)` on
    both faces and `(r₁+r₂)+r₃ = r₁+(r₂+r₃)` on the inner widths.  The
    outer width is `1` on both sides, so every root comparison is on
    `Fin 1`. -/
def mergeProd_assoc (G₁ : Bg S I₁ J₁) (G₂ : Bg S I₂ J₂) (G₃ : Bg S I₃ J₃)
    (h12 : ITO G₁ G₂) (h23 : ITO G₂ G₃) (h13 : ITO G₁ G₃) :
    SupportEquivI
      (IfaceIso.ofMem (I := Iface.par (Iface.par I₁ I₂) I₃)
        (J := Iface.par I₁ (Iface.par I₂ I₃)) (Nat.add_assoc _ _ _)
        (fun _ => NameSet.mem_union_assoc))
      (IfaceIso.ofMem (I := ⟨1, NameSet.union (NameSet.union J₁.names J₂.names) J₃.names⟩)
        (J := ⟨1, NameSet.union J₁.names (NameSet.union J₂.names J₃.names)⟩) rfl
        (fun _ => NameSet.mem_union_assoc))
      (mergeProd (mergeProd G₁ G₂ h12) G₃ (ITO_mergeProd_left h12 h23 h13))
      (mergeProd G₁ (mergeProd G₂ G₃ h23) (ITO_mergeProd_right h12 h23 h13)) where
  nodeTo := mAssoc (A := G₁.V) (B := G₂.V) (C := G₃.V)
  nodeFrom := mAssoc'
  edgeTo := mAssoc (A := G₁.E) (B := G₂.E) (C := G₃.E)
  edgeFrom := mAssoc'
  node_left := mAssoc'_mAssoc
  node_right := mAssoc_mAssoc'
  edge_left := mAssoc'_mAssoc
  edge_right := mAssoc_mAssoc'
  ctrl_eq := by
    intro v
    rcases v with (((a | b) | (e | e)) | c) | (e | e) <;> first | rfl | exact e.elim
  prnt_eq := by
    have hl : ∀ r : Parent G₁.V J₁.width,
        collapseP (PlaceGraph.liftT0 (V₁ := (G₂.V ⊕ G₃.V) ⊕ (Empty ⊕ Empty)) 1 r)
          = mapParentI (IfaceIso.ofMem
              (I := ⟨1, NameSet.union (NameSet.union J₁.names J₂.names) J₃.names⟩)
              (J := ⟨1, NameSet.union J₁.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) mAssoc
            (collapseP (PlaceGraph.liftT0 (V₁ := G₃.V) J₃.width
              (collapseP (PlaceGraph.liftT0 (V₁ := G₂.V) J₂.width r)))) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (fin_one_eq _ _)
    have hm : ∀ r : Parent G₂.V J₂.width,
        collapseP (PlaceGraph.liftT1 (V₀ := G₁.V) J₁.width
            (collapseP (PlaceGraph.liftT0 (V₁ := G₃.V) J₃.width r)))
          = mapParentI (IfaceIso.ofMem
              (I := ⟨1, NameSet.union (NameSet.union J₁.names J₂.names) J₃.names⟩)
              (J := ⟨1, NameSet.union J₁.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) mAssoc
            (collapseP (PlaceGraph.liftT0 (V₁ := G₃.V) J₃.width
              (collapseP (PlaceGraph.liftT1 (V₀ := G₁.V) J₁.width r)))) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (fin_one_eq _ _)
    have hr : ∀ r : Parent G₃.V J₃.width,
        collapseP (PlaceGraph.liftT1 (V₀ := G₁.V) J₁.width
            (collapseP (PlaceGraph.liftT1 (V₀ := G₂.V) J₂.width r)))
          = mapParentI (IfaceIso.ofMem
              (I := ⟨1, NameSet.union (NameSet.union J₁.names J₂.names) J₃.names⟩)
              (J := ⟨1, NameSet.union J₁.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) mAssoc
            (collapseP (PlaceGraph.liftT1
              (V₀ := (G₁.V ⊕ G₂.V) ⊕ (Empty ⊕ Empty)) 1 r)) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (fin_one_eq _ _)
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left s' =>
            induction s' using Fin.addCases with
            | left s₀ =>
                have hs : (IfaceIso.ofMem (I := Iface.par (Iface.par I₁ I₂) I₃)
                    (J := Iface.par I₁ (Iface.par I₂ I₃)) (Nat.add_assoc _ _ _)
                    (fun _ => NameSet.mem_union_assoc)).siteTo
                    (Fin.castAdd I₃.width (Fin.castAdd I₂.width s₀))
                    = Fin.castAdd (I₂.width + I₃.width) s₀ := Fin.ext rfl
                simp only [mapPlaceI, hs]
                exact (mergeProd_prnt_site_left G₁ (mergeProd G₂ G₃ h23) _ s₀).trans
                  ((hl _).trans (congrArg _
                    ((mergeProd_prnt_site_left (mergeProd G₁ G₂ h12) G₃ _ _).trans
                      (congrArg (fun r => collapseP (PlaceGraph.liftT0 J₃.width r))
                        (mergeProd_prnt_site_left G₁ G₂ h12 s₀))).symm))
            | right s₁ =>
                have hs : (IfaceIso.ofMem (I := Iface.par (Iface.par I₁ I₂) I₃)
                    (J := Iface.par I₁ (Iface.par I₂ I₃)) (Nat.add_assoc _ _ _)
                    (fun _ => NameSet.mem_union_assoc)).siteTo
                    (Fin.castAdd I₃.width (Fin.natAdd I₁.width s₁))
                    = Fin.natAdd I₁.width (Fin.castAdd I₃.width s₁) := Fin.ext rfl
                simp only [mapPlaceI, hs]
                exact (mergeProd_prnt_site_right G₁ (mergeProd G₂ G₃ h23) _ _).trans
                  ((congrArg (fun r => collapseP (PlaceGraph.liftT1 J₁.width r))
                      (mergeProd_prnt_site_left G₂ G₃ h23 s₁)).trans
                  ((hm _).trans (congrArg _
                    ((mergeProd_prnt_site_left (mergeProd G₁ G₂ h12) G₃ _ _).trans
                      (congrArg (fun r => collapseP (PlaceGraph.liftT0 J₃.width r))
                        (mergeProd_prnt_site_right G₁ G₂ h12 s₁))).symm)))
        | right s₂ =>
            have hs : (IfaceIso.ofMem (I := Iface.par (Iface.par I₁ I₂) I₃)
                (J := Iface.par I₁ (Iface.par I₂ I₃)) (Nat.add_assoc _ _ _)
                (fun _ => NameSet.mem_union_assoc)).siteTo
                (Fin.natAdd (Iface.par I₁ I₂).width s₂)
                = Fin.natAdd I₁.width (Fin.natAdd I₂.width s₂) :=
              Fin.ext (Nat.add_assoc _ _ _)
            simp only [mapPlaceI, hs]
            exact (mergeProd_prnt_site_right G₁ (mergeProd G₂ G₃ h23) _ _).trans
              ((congrArg (fun r => collapseP (PlaceGraph.liftT1 J₁.width r))
                  (mergeProd_prnt_site_right G₂ G₃ h23 s₂)).trans
              ((hr _).trans (congrArg _
                (mergeProd_prnt_site_right (mergeProd G₁ G₂ h12) G₃ _ s₂).symm)))
    | inr v =>
        rcases v with (((a | b) | (e | e)) | c) | (e | e)
        · exact (mergeProd_prnt_node_left G₁ (mergeProd G₂ G₃ h23) _ a).trans
            ((hl _).trans (congrArg _
              ((mergeProd_prnt_node_left (mergeProd G₁ G₂ h12) G₃ _ _).trans
                (congrArg (fun r => collapseP (PlaceGraph.liftT0 J₃.width r))
                  (mergeProd_prnt_node_left G₁ G₂ h12 a))).symm))
        · exact (mergeProd_prnt_node_right G₁ (mergeProd G₂ G₃ h23) _ _).trans
            ((congrArg (fun r => collapseP (PlaceGraph.liftT1 J₁.width r))
                (mergeProd_prnt_node_left G₂ G₃ h23 b)).trans
            ((hm _).trans (congrArg _
              ((mergeProd_prnt_node_left (mergeProd G₁ G₂ h12) G₃ _ _).trans
                (congrArg (fun r => collapseP (PlaceGraph.liftT0 J₃.width r))
                  (mergeProd_prnt_node_right G₁ G₂ h12 b))).symm)))
        · exact e.elim
        · exact e.elim
        · exact (mergeProd_prnt_node_right G₁ (mergeProd G₂ G₃ h23) _ _).trans
            ((congrArg (fun r => collapseP (PlaceGraph.liftT1 J₁.width r))
                (mergeProd_prnt_node_right G₂ G₃ h23 c)).trans
            ((hr _).trans (congrArg _
              (mergeProd_prnt_node_right (mergeProd G₁ G₂ h12) G₃ _ c).symm)))
        · exact e.elim
        · exact e.elim
  link_eq := by
    have aL : ∀ r : G₁.E ⊕ J₁.names.Elt,
        mergeLift (liftPL (J₂ := ⟨1, NameSet.union J₂.names J₃.names⟩)
            (E₂ := (G₂.E ⊕ G₃.E) ⊕ (Empty ⊕ Empty)) r)
          = mapLinkI (IfaceIso.ofMem
              (I := ⟨1, NameSet.union (NameSet.union J₁.names J₂.names) J₃.names⟩)
              (J := ⟨1, NameSet.union J₁.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) mAssoc
            (mergeLift (liftPL (J₁ := ⟨1, NameSet.union J₁.names J₂.names⟩) (J₂ := J₃)
              (E₂ := G₃.E) (mergeLift (liftPL (J₂ := J₂) (E₂ := G₂.E) r)))) := by
      intro r; cases r <;> rfl
    have aM : ∀ r : G₂.E ⊕ J₂.names.Elt,
        mergeLift (liftPR (J₁ := J₁) (J₂ := ⟨1, NameSet.union J₂.names J₃.names⟩)
            (E₁ := G₁.E) (mergeLift (liftPL (J₂ := J₃) (E₂ := G₃.E) r)))
          = mapLinkI (IfaceIso.ofMem
              (I := ⟨1, NameSet.union (NameSet.union J₁.names J₂.names) J₃.names⟩)
              (J := ⟨1, NameSet.union J₁.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) mAssoc
            (mergeLift (liftPL (J₁ := ⟨1, NameSet.union J₁.names J₂.names⟩) (J₂ := J₃)
              (E₂ := G₃.E) (mergeLift (liftPR (J₁ := J₁) (E₁ := G₁.E) r)))) := by
      intro r; cases r <;> rfl
    have aR : ∀ r : G₃.E ⊕ J₃.names.Elt,
        mergeLift (liftPR (J₁ := J₁) (J₂ := ⟨1, NameSet.union J₂.names J₃.names⟩)
            (E₁ := G₁.E) (mergeLift (liftPR (J₁ := J₂) (E₁ := G₂.E) r)))
          = mapLinkI (IfaceIso.ofMem
              (I := ⟨1, NameSet.union (NameSet.union J₁.names J₂.names) J₃.names⟩)
              (J := ⟨1, NameSet.union J₁.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) mAssoc
            (mergeLift (liftPR (J₁ := ⟨1, NameSet.union J₁.names J₂.names⟩)
              (E₁ := (G₁.E ⊕ G₂.E) ⊕ (Empty ⊕ Empty)) r)) := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x x' hx =>
        have hv : x'.val = x.val := by rw [← hx]; rfl
        by_cases h1 : x.val ∈ I₁.names.names
        · have h12' : x.val ∈ (Iface.par I₁ I₂).names.names := NameSet.mem_union_left h1
          rw [mergeProd_link_inl (mergeProd G₁ G₂ h12) G₃ _ x,
            par_link_inl_pos _ _ _ x h12',
            mergeProd_link_inl G₁ G₂ h12 ⟨x.val, h12'⟩,
            par_link_inl_pos G₁ G₂ h12 (⟨x.val, h12'⟩ : (Iface.par I₁ I₂).names.Elt) h1,
            mergeProd_link_inl G₁ (mergeProd G₂ G₃ h23) _ x',
            par_link_inl_pos G₁ _ _ x' (by rw [hv]; exact h1)]
          subst hx; exact aL _
        · by_cases h2 : x.val ∈ I₂.names.names
          · have h12' : x.val ∈ (Iface.par I₁ I₂).names.names := NameSet.mem_union_right h2
            have h1' : x'.val ∉ I₁.names.names := by rw [hv]; exact h1
            have h2' : x'.val ∈ I₂.names.names := by rw [hv]; exact h2
            have h23' : x'.val ∈ (Iface.par I₂ I₃).names.names := NameSet.mem_union_left h2'
            rw [mergeProd_link_inl (mergeProd G₁ G₂ h12) G₃ _ x,
              par_link_inl_pos _ _ _ x h12',
              mergeProd_link_inl G₁ G₂ h12 ⟨x.val, h12'⟩,
              par_link_inl_neg G₁ G₂ h12 (⟨x.val, h12'⟩ : (Iface.par I₁ I₂).names.Elt) h1,
              mergeProd_link_inl G₁ (mergeProd G₂ G₃ h23) _ x',
              par_link_inl_neg G₁ _ _ x' h1',
              mergeProd_link_inl G₂ G₃ h23 ⟨x'.val, h23'⟩,
              par_link_inl_pos G₂ G₃ h23 (⟨x'.val, h23'⟩ : (Iface.par I₂ I₃).names.Elt) h2']
            subst hx; exact aM _
          · have h12' : x.val ∉ (Iface.par I₁ I₂).names.names := fun hm =>
              (NameSet.mem_union.mp hm).elim h1 h2
            have h1' : x'.val ∉ I₁.names.names := by rw [hv]; exact h1
            have h2' : x'.val ∉ I₂.names.names := by rw [hv]; exact h2
            have h23' : x'.val ∈ (Iface.par I₂ I₃).names.names :=
              NameSet.mem_right_of_not_left x'.property h1'
            rw [mergeProd_link_inl (mergeProd G₁ G₂ h12) G₃ _ x,
              par_link_inl_neg _ _ _ x h12',
              mergeProd_link_inl G₁ (mergeProd G₂ G₃ h23) _ x',
              par_link_inl_neg G₁ _ _ x' h1',
              mergeProd_link_inl G₂ G₃ h23 ⟨x'.val, h23'⟩,
              par_link_inl_neg G₂ G₃ h23 (⟨x'.val, h23'⟩ : (Iface.par I₂ I₃).names.Elt) h2']
            subst hx; exact aR _
    | port v w hvw i j hij =>
        rcases v with (((a | b) | (e | e)) | c) | (e | e)
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (mergeProd_link_port_left G₁ (mergeProd G₂ G₃ h23) _ a i).trans
            ((aL _).trans (congrArg _
              ((mergeProd_link_port_left (mergeProd G₁ G₂ h12) G₃ _ (.inl (.inl a)) i).trans
                (congrArg (fun t => mergeLift (liftPL
                    (J₁ := ⟨1, NameSet.union J₁.names J₂.names⟩) (J₂ := J₃) (E₂ := G₃.E) t))
                  (mergeProd_link_port_left G₁ G₂ h12 a i))).symm))
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (mergeProd_link_port_right G₁ (mergeProd G₂ G₃ h23) _ (.inl (.inl b)) i).trans
            ((congrArg (fun t => mergeLift (liftPR (J₁ := J₁)
                (J₂ := ⟨1, NameSet.union J₂.names J₃.names⟩) (E₁ := G₁.E) t))
              (mergeProd_link_port_left G₂ G₃ h23 b i)).trans
            ((aM _).trans (congrArg _
              ((mergeProd_link_port_left (mergeProd G₁ G₂ h12) G₃ _ (.inl (.inr b)) i).trans
                (congrArg (fun t => mergeLift (liftPL
                    (J₁ := ⟨1, NameSet.union J₁.names J₂.names⟩) (J₂ := J₃) (E₂ := G₃.E) t))
                  (mergeProd_link_port_right G₁ G₂ h12 b i))).symm)))
        · exact e.elim
        · exact e.elim
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (mergeProd_link_port_right G₁ (mergeProd G₂ G₃ h23) _ (.inl (.inr c)) i).trans
            ((congrArg (fun t => mergeLift (liftPR (J₁ := J₁)
                (J₂ := ⟨1, NameSet.union J₂.names J₃.names⟩) (E₁ := G₁.E) t))
              (mergeProd_link_port_right G₂ G₃ h23 c i)).trans
            ((aR _).trans (congrArg _
              (mergeProd_link_port_right (mergeProd G₁ G₂ h12) G₃ _ c i).symm)))
        · exact e.elim
        · exact e.elim

/-! ### Commutativity, on agents

`G₁ | G₂` and `G₂ | G₁` list their sites in opposite orders, so they are
not the same bigraph in general: the sites of a merge product are
positional.  An AGENT has no sites, and then the two are the same up to
the order of the outer names — TR-580's place axiom `merge ◦ γ = merge`,
seen from below. -/

/-- Swap the two factors of `|`, leaving the wrapper alone. -/
def mSwap {A B W : Type} : (A ⊕ B) ⊕ W → (B ⊕ A) ⊕ W := Sum.map Sum.swap id

theorem mSwap_mSwap {A B W : Type} (v : (A ⊕ B) ⊕ W) : mSwap (mSwap v) = v := by
  rcases v with (a | b) | w <;> rfl

/-- **`|` is commutative on agents.** -/
def mergeProd_comm {J₁ J₂ : Iface Name}
    (G₁ : Bg S Iface.origin J₁) (G₂ : Bg S Iface.origin J₂) :
    SupportEquivI
      (IfaceIso.ofMem (I := Iface.par Iface.origin Iface.origin)
        (J := Iface.par Iface.origin Iface.origin) rfl (fun _ => Iff.rfl))
      (IfaceIso.ofMem (I := ⟨1, NameSet.union J₁.names J₂.names⟩)
        (J := ⟨1, NameSet.union J₂.names J₁.names⟩) rfl
        (fun _ => NameSet.mem_union.trans (or_comm.trans NameSet.mem_union.symm)))
      (mergeProd G₁ G₂ (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil)))
      (mergeProd G₂ G₁ (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil))) where
  nodeTo := mSwap
  nodeFrom := mSwap
  edgeTo := mSwap
  edgeFrom := mSwap
  node_left := mSwap_mSwap
  node_right := mSwap_mSwap
  edge_left := mSwap_mSwap
  edge_right := mSwap_mSwap
  ctrl_eq := by
    intro v; rcases v with (a | b) | (e | e) <;> first | rfl | exact e.elim
  prnt_eq := by
    have h1 : ∀ r : Parent G₁.V J₁.width,
        collapseP (PlaceGraph.liftT1 (V₀ := G₂.V) J₂.width r)
          = mapParentI (IfaceIso.ofMem (I := ⟨1, NameSet.union J₁.names J₂.names⟩)
              (J := ⟨1, NameSet.union J₂.names J₁.names⟩) rfl
              (fun _ => NameSet.mem_union.trans (or_comm.trans NameSet.mem_union.symm))) mSwap
            (collapseP (PlaceGraph.liftT0 (V₁ := G₂.V) J₂.width r)) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (fin_one_eq _ _)
    have h2 : ∀ r : Parent G₂.V J₂.width,
        collapseP (PlaceGraph.liftT0 (V₁ := G₁.V) J₁.width r)
          = mapParentI (IfaceIso.ofMem (I := ⟨1, NameSet.union J₁.names J₂.names⟩)
              (J := ⟨1, NameSet.union J₂.names J₁.names⟩) rfl
              (fun _ => NameSet.mem_union.trans (or_comm.trans NameSet.mem_union.symm))) mSwap
            (collapseP (PlaceGraph.liftT1 (V₀ := G₁.V) J₁.width r)) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (fin_one_eq _ _)
    intro w
    cases w with
    | inl s => exact s.elim0
    | inr v =>
        rcases v with (a | b) | (e | e)
        · exact (mergeProd_prnt_node_right G₂ G₁ _ a).trans
            ((h1 _).trans (congrArg _ (mergeProd_prnt_node_left G₁ G₂ _ a).symm))
        · exact (mergeProd_prnt_node_left G₂ G₁ _ b).trans
            ((h2 _).trans (congrArg _ (mergeProd_prnt_node_right G₁ G₂ _ b).symm))
        · exact e.elim
        · exact e.elim
  link_eq := by
    have h1 : ∀ r : G₁.E ⊕ J₁.names.Elt,
        mergeLift (liftPR (J₁ := J₂) (E₁ := G₂.E) r)
          = mapLinkI (IfaceIso.ofMem (I := ⟨1, NameSet.union J₁.names J₂.names⟩)
              (J := ⟨1, NameSet.union J₂.names J₁.names⟩) rfl
              (fun _ => NameSet.mem_union.trans (or_comm.trans NameSet.mem_union.symm))) mSwap
            (mergeLift (liftPL (J₂ := J₂) (E₂ := G₂.E) r)) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (Subtype.ext rfl)
    have h2 : ∀ r : G₂.E ⊕ J₂.names.Elt,
        mergeLift (liftPL (J₂ := J₁) (E₂ := G₁.E) r)
          = mapLinkI (IfaceIso.ofMem (I := ⟨1, NameSet.union J₁.names J₂.names⟩)
              (J := ⟨1, NameSet.union J₂.names J₁.names⟩) rfl
              (fun _ => NameSet.mem_union.trans (or_comm.trans NameSet.mem_union.symm))) mSwap
            (mergeLift (liftPR (J₁ := J₁) (E₁ := G₁.E) r)) := by
      intro r; cases r with
      | inl _ => rfl
      | inr _ => exact congrArg Sum.inr (Subtype.ext rfl)
    intro p q hpq
    cases hpq with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port v w hvw i j hij =>
        rcases v with (a | b) | (e | e)
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (mergeProd_link_port_right G₂ G₁ _ a i).trans
            ((h1 _).trans (congrArg _ (mergeProd_link_port_left G₁ G₂ _ a i).symm))
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (mergeProd_link_port_left G₂ G₁ _ b i).trans
            ((h2 _).trans (congrArg _ (mergeProd_link_port_right G₁ G₂ _ b i).symm))
        · exact e.elim
        · exact e.elim

/-! ## Nesting (§6.3) -/

/-- The context of a nesting: `G₁ ∥ id_{0,o₂}`.

    BiCoq writes `(id_{0,o₂} ∥ b₁) ◦ b₂` and reports that its type comes
    out as `⟨s₂,i₂⟩ → ⟨0+r₁, o₂∪o₁⟩`.  Here the factors are the other way
    round, and for the same arithmetic reason as everywhere in this file:
    `0 + s₁` does not reduce in Lean, so `id ∥ G₁` would not even compose
    with `G₂` without a cast, whereas `s₁ + 0` and `∅ ∪ o₂` do reduce.  The
    swap moves nothing on the place side — the identity factor has no
    sites and no roots — and on the name side it gives BiCoq's STATED
    `o₁∪o₂` rather than its computed `o₂∪o₁`. -/
def nestCtx {J K : Iface Name} (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) :
    Bg S J ⟨K.width, NameSet.union K.names J.names⟩ :=
  par G₁ (id' S (Iface.ofNames J.names)) (ITO_of_disjoint (NameSet.disjoint_empty_left _))

/-- **Nesting `G₁ · G₂`** (BiCoq §6.3): a composition in which the outer
    names of the inner bigraph are passed through to the result.  BiCoq's
    side conditions `i₁ = ∅ ∧ s₁ = r₂` are the type of `G₁`; the type of
    the result is BiCoq's stated `⟨s₂,i₂⟩ → ⟨r₁, o₁∪o₂⟩`. -/
def nest {I J K : Iface Name} (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (G₂ : Bg S I J) :
    Bg S I ⟨K.width, NameSet.union K.names J.names⟩ :=
  comp (nestCtx G₁) G₂

section Nest

variable {I J K : Iface Name}

/-- Where a nesting sends a parent of the OUTER factor `G₁`. -/
def nestO {V₁ V₂ : Type} {n : Nat} : Parent V₁ n → Parent (V₂ ⊕ (V₁ ⊕ Empty)) n
  | .inl a => .inl (.inr (.inl a))
  | .inr r => .inr r

/-- Where a nesting sends a parent of the INNER factor `G₂`: a root of
    `G₂` is a site of `G₁`, so the climb carries on into `G₁`. -/
def nestP {V₂ : Type} (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) :
    Parent V₂ J.width → Parent (V₂ ⊕ (G₁.V ⊕ Empty)) K.width
  | .inl v => .inl (.inl v)
  | .inr q => nestO (G₁.prnt (.inl q))

/-- Where a nesting sends a link of the outer factor: an outer name of
    `G₁` is on the left of `o₁∪o₂`. -/
def nestLO {E₁ E₂ : Type} : E₁ ⊕ K.names.Elt →
    (E₂ ⊕ (E₁ ⊕ Empty)) ⊕ (NameSet.union K.names J.names).Elt
  | .inl e => .inl (.inr (.inl e))
  | .inr y => .inr (NameSet.unionInl y)

/-- …and a link of the inner factor: an outer name of `G₂` passes straight
    up — the whole point of `·` — on the right of `o₁∪o₂`. -/
def nestL {E₁ E₂ : Type} : E₂ ⊕ J.names.Elt →
    (E₂ ⊕ (E₁ ⊕ Empty)) ⊕ (NameSet.union K.names J.names).Elt
  | .inl e => .inl (.inl e)
  | .inr y => .inr (NameSet.unionInr y)

theorem nestCtx_prnt_site (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (q : Fin J.width) :
    (nestCtx G₁).prnt (.inl q) = PlaceGraph.liftT0 (V₁ := Empty) 0 (G₁.prnt (.inl q)) :=
  par_prnt_site_left G₁ (id' S (Iface.ofNames J.names))
    (ITO_of_disjoint (NameSet.disjoint_empty_left _)) q

theorem nestCtx_link_name (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (y : J.names.Elt) :
    (nestCtx G₁).link (.inl y) = .inr (NameSet.unionInr y) :=
  par_link_inl_neg G₁ (id' S (Iface.ofNames J.names))
    (ITO_of_disjoint (NameSet.disjoint_empty_left _)) y List.not_mem_nil

theorem liftR_liftT0_nest {V₁ V₂ : Type} {n : Nat} (t : Parent V₁ n) :
    PlaceGraph.liftR V₂ (PlaceGraph.liftT0 (V₁ := Empty) 0 t) = nestO t := by
  cases t <;> rfl

theorem nest_prnt_site (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (G₂ : Bg S I J)
    (s : Fin I.width) :
    (nest G₁ G₂).prnt (.inl s) = nestP G₁ (G₂.prnt (.inl s)) := by
  show PlaceGraph.liftL (nestCtx G₁).toPlace (G₂.prnt (.inl s)) = _
  cases G₂.prnt (.inl s) with
  | inl _ => rfl
  | inr q =>
      show PlaceGraph.liftR G₂.V ((nestCtx G₁).prnt (.inl q)) = _
      rw [nestCtx_prnt_site]; exact liftR_liftT0_nest _

theorem nest_prnt_inner (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (G₂ : Bg S I J)
    (v : G₂.V) :
    (nest G₁ G₂).prnt (.inr (.inl v)) = nestP G₁ (G₂.prnt (.inr v)) := by
  show PlaceGraph.liftL (nestCtx G₁).toPlace (G₂.prnt (.inr v)) = _
  cases G₂.prnt (.inr v) with
  | inl _ => rfl
  | inr q =>
      show PlaceGraph.liftR G₂.V ((nestCtx G₁).prnt (.inl q)) = _
      rw [nestCtx_prnt_site]; exact liftR_liftT0_nest _

theorem nest_prnt_outer (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (G₂ : Bg S I J)
    (a : G₁.V) :
    (nest G₁ G₂).prnt (.inr (.inr (.inl a))) = nestO (V₂ := G₂.V) (G₁.prnt (.inr a)) :=
  liftR_liftT0_nest _

theorem nest_link_name (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (G₂ : Bg S I J)
    (x : I.names.Elt) :
    (nest G₁ G₂).link (.inl x) = nestL (E₁ := G₁.E) (G₂.link (.inl x)) := by
  show LinkGraph.liftE0 (nestCtx G₁).toLink (G₂.link (.inl x)) = _
  cases G₂.link (.inl x) with
  | inl _ => rfl
  | inr y =>
      show LinkGraph.liftE1 (nestCtx G₁).toLink ((nestCtx G₁).link (.inl y)) = _
      rw [nestCtx_link_name]; rfl

theorem nest_link_inner (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (G₂ : Bg S I J)
    (v : G₂.V) (i : Fin (S.ar (G₂.ctrl v))) :
    (nest G₁ G₂).link (.inr ⟨.inl v, i⟩) = nestL (E₁ := G₁.E) (G₂.link (.inr ⟨v, i⟩)) := by
  show LinkGraph.liftE0 (nestCtx G₁).toLink (G₂.link (.inr ⟨v, i⟩)) = _
  cases G₂.link (.inr ⟨v, i⟩) with
  | inl _ => rfl
  | inr y =>
      show LinkGraph.liftE1 (nestCtx G₁).toLink ((nestCtx G₁).link (.inl y)) = _
      rw [nestCtx_link_name]; rfl

theorem nest_link_outer (G₁ : Bg S ⟨J.width, NameSet.empty⟩ K) (G₂ : Bg S I J)
    (a : G₁.V) (i : Fin (S.ar (G₁.ctrl a))) :
    (nest G₁ G₂).link (.inr ⟨.inr (.inl a), i⟩)
      = nestLO (J := J) (E₂ := G₂.E) (G₁.link (.inr ⟨a, i⟩)) := by
  show LinkGraph.liftE1 (nestCtx G₁).toLink
    (liftPL (J₂ := Iface.ofNames J.names) (E₂ := Empty) (G₁.link (.inr ⟨a, i⟩))) = _
  cases G₁.link (.inr ⟨a, i⟩) <;> rfl

/-- The node (and edge) map of `id_{r,∅} · G ≏ G`. -/
def dropNest {A : Type} : A ⊕ (Empty ⊕ Empty) → A
  | .inl a => a
  | .inr (.inl e) => e.elim
  | .inr (.inr e) => e.elim

theorem dropNest_left {A : Type} (v : A ⊕ (Empty ⊕ Empty)) : .inl (dropNest v) = v := by
  rcases v with a | e | e <;> first | rfl | exact e.elim

/-- **`id_{r,∅}` is a left neutral element for `·`** (BiCoq §6.3) — plain
    `≏`, no interface isomorphism: `∅ ∪ o` reduces to `o`. -/
def nest_id_left (G : Bg S I J) :
    SupportEquiv (nest (id' S ⟨J.width, NameSet.empty⟩) G : Bg S I J) G where
  nodeTo := dropNest
  nodeFrom := .inl
  edgeTo := dropNest
  edgeFrom := .inl
  node_left := dropNest_left
  node_right := fun _ => rfl
  edge_left := dropNest_left
  edge_right := fun _ => rfl
  ctrl_eq := by
    intro v; rcases v with v | e | e <;> first | rfl | exact e.elim
  prnt_eq := by
    have hP : ∀ r : Parent G.V J.width,
        r = PlaceGraph.mapParent dropNest (nestP (id' S ⟨J.width, NameSet.empty⟩) r) := by
      intro r; cases r <;> rfl
    intro w
    cases w with
    | inl s => exact (hP _).trans (congrArg _ (nest_prnt_site (id' S ⟨J.width, NameSet.empty⟩) G s).symm)
    | inr v =>
        rcases v with v | e | e
        · exact (hP _).trans (congrArg _ (nest_prnt_inner (id' S ⟨J.width, NameSet.empty⟩) G v).symm)
        · exact e.elim
        · exact e.elim
  link_eq := by
    have hL : ∀ r : G.E ⊕ J.names.Elt,
        r = mapLink dropNest
          (nestL (K := ⟨J.width, NameSet.empty⟩) (E₁ := Empty) r) := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        exact (hL _).trans (congrArg _ (nest_link_name (id' S ⟨J.width, NameSet.empty⟩) G x).symm)
    | port v w hvw i j hij =>
        rcases v with v | e | e
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (hL _).trans (congrArg _ (nest_link_inner (id' S ⟨J.width, NameSet.empty⟩) G v i).symm)
        · exact e.elim
        · exact e.elim

/-- The node (and edge) map of `G · id_{s,∅} ≅ G`. -/
def dropNest' {A : Type} : Empty ⊕ (A ⊕ Empty) → A
  | .inr (.inl a) => a
  | .inl e => e.elim
  | .inr (.inr e) => e.elim

theorem dropNest'_left {A : Type} (v : Empty ⊕ (A ⊕ Empty)) :
    .inr (.inl (dropNest' v)) = v := by
  rcases v with e | a | e <;> first | rfl | exact e.elim

/-- **`id_{s,∅}` is a right neutral element for `·`** (BiCoq §6.3), across
    `o ∪ ∅ ≅ o` on the outer face: the filter against `∅` does not reduce. -/
def nest_id_right {s : Nat} (G : Bg S ⟨s, NameSet.empty⟩ K) :
    SupportEquivI
      (IfaceIso.ofMem (I := ⟨s, NameSet.empty⟩) (J := ⟨s, NameSet.empty⟩) rfl
        (fun _ => Iff.rfl))
      (IfaceIso.ofMem (I := ⟨K.width, NameSet.union K.names NameSet.empty⟩) (J := K) rfl
        (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
      (nest G (id' S ⟨s, NameSet.empty⟩)) G where
  nodeTo := dropNest'
  nodeFrom := fun v => .inr (.inl v)
  edgeTo := dropNest'
  edgeFrom := fun e => .inr (.inl e)
  node_left := dropNest'_left
  node_right := fun _ => rfl
  edge_left := dropNest'_left
  edge_right := fun _ => rfl
  ctrl_eq := by
    intro v; rcases v with e | v | e <;> first | rfl | exact e.elim
  prnt_eq := by
    have hP : ∀ r : Parent G.V K.width,
        r = mapParentI (IfaceIso.ofMem (I := ⟨K.width, NameSet.union K.names NameSet.empty⟩)
            (J := K) rfl (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
          dropNest' (nestO (V₂ := Empty) r) := by
      intro r; cases r <;> rfl
    intro w
    cases w with
    | inl q => exact (hP _).trans (congrArg _ (nest_prnt_site (J := ⟨s, NameSet.empty⟩) G (id' S _) q).symm)
    | inr v =>
        rcases v with e | a | e
        · exact e.elim
        · exact (hP _).trans (congrArg _ (nest_prnt_outer (J := ⟨s, NameSet.empty⟩) G (id' S _) a).symm)
        · exact e.elim
  link_eq := by
    have hL : ∀ r : G.E ⊕ K.names.Elt,
        r = mapLinkI (IfaceIso.ofMem (I := ⟨K.width, NameSet.union K.names NameSet.empty⟩)
            (J := K) rfl (fun _ => NameSet.mem_union.trans (or_iff_left List.not_mem_nil)))
          dropNest' (nestLO (J := ⟨s, NameSet.empty⟩) (E₂ := Empty) r) := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port v w hvw i j hij =>
        rcases v with e | a | e
        · exact e.elim
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (hL _).trans (congrArg _ (nest_link_outer (J := ⟨s, NameSet.empty⟩) G (id' S _) a i).symm)
        · exact e.elim

/-- The node (and edge) correspondence of `·`-associativity. -/
def nAssoc {A B C : Type} :
    C ⊕ ((B ⊕ (A ⊕ Empty)) ⊕ Empty) → (C ⊕ (B ⊕ Empty)) ⊕ (A ⊕ Empty)
  | .inl c => .inl (.inl c)
  | .inr (.inl (.inl b)) => .inl (.inr (.inl b))
  | .inr (.inl (.inr (.inl a))) => .inr (.inl a)
  | .inr (.inl (.inr (.inr e))) => e.elim
  | .inr (.inr e) => e.elim

def nAssoc' {A B C : Type} :
    (C ⊕ (B ⊕ Empty)) ⊕ (A ⊕ Empty) → C ⊕ ((B ⊕ (A ⊕ Empty)) ⊕ Empty)
  | .inl (.inl c) => .inl c
  | .inl (.inr (.inl b)) => .inr (.inl (.inl b))
  | .inr (.inl a) => .inr (.inl (.inr (.inl a)))
  | .inl (.inr (.inr e)) => e.elim
  | .inr (.inr e) => e.elim

theorem nAssoc'_nAssoc {A B C : Type} (v : C ⊕ ((B ⊕ (A ⊕ Empty)) ⊕ Empty)) :
    nAssoc' (nAssoc v) = v := by
  rcases v with c | (b | a | e) | e <;> first | rfl | exact e.elim

theorem nAssoc_nAssoc' {A B C : Type} (v : (C ⊕ (B ⊕ Empty)) ⊕ (A ⊕ Empty)) :
    nAssoc (nAssoc' v) = v := by
  rcases v with (c | b | e) | a | e <;> first | rfl | exact e.elim

/-- **`·` is associative** (BiCoq §6.3), across `(o₁∪o₂)∪o₃ ≅ o₁∪(o₂∪o₃)`
    on the outer face; the inner face and every width match on the nose. -/
def nest_assoc {J₂ J₃ : Iface Name} (G₁ : Bg S ⟨J₂.width, NameSet.empty⟩ K)
    (G₂ : Bg S ⟨J₃.width, NameSet.empty⟩ J₂) (G₃ : Bg S I J₃) :
    SupportEquivI
      (IfaceIso.ofMem (I := I) (J := I) rfl (fun _ => Iff.rfl))
      (IfaceIso.ofMem
        (I := ⟨K.width, NameSet.union (NameSet.union K.names J₂.names) J₃.names⟩)
        (J := ⟨K.width, NameSet.union K.names (NameSet.union J₂.names J₃.names)⟩) rfl
        (fun _ => NameSet.mem_union_assoc))
      (nest (nest G₁ G₂) G₃) (nest (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nest G₂ G₃)) where
  nodeTo := nAssoc (A := G₁.V) (B := G₂.V) (C := G₃.V)
  nodeFrom := nAssoc'
  edgeTo := nAssoc (A := G₁.E) (B := G₂.E) (C := G₃.E)
  edgeFrom := nAssoc'
  node_left := nAssoc'_nAssoc
  node_right := nAssoc_nAssoc'
  edge_left := nAssoc'_nAssoc
  edge_right := nAssoc_nAssoc'
  ctrl_eq := by
    intro v; rcases v with c | (b | a | e) | e <;> first | rfl | exact e.elim
  prnt_eq := by
    -- one lemma per factor whose parent is being chased
    have h1 : ∀ u : Parent G₁.V K.width,
        nestO (V₂ := (nest G₂ G₃).V) u
          = mapParentI (IfaceIso.ofMem
              (I := ⟨K.width, NameSet.union (NameSet.union K.names J₂.names) J₃.names⟩)
              (J := ⟨K.width, NameSet.union K.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) nAssoc
            (nestO (V₂ := G₃.V) (nestO (V₂ := G₂.V) u)) := by
      intro u; cases u <;> rfl
    have h2 : ∀ t : Parent G₂.V J₂.width,
        nestP (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nestO (V₂ := G₃.V) t)
          = mapParentI (IfaceIso.ofMem
              (I := ⟨K.width, NameSet.union (NameSet.union K.names J₂.names) J₃.names⟩)
              (J := ⟨K.width, NameSet.union K.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) nAssoc
            (nestO (V₂ := G₃.V) (nestP G₁ t)) := by
      intro t; cases t with
      | inl _ => rfl
      | inr q => exact h1 _
    have h3 : ∀ r : Parent G₃.V J₃.width,
        nestP (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nestP G₂ r)
          = mapParentI (IfaceIso.ofMem
              (I := ⟨K.width, NameSet.union (NameSet.union K.names J₂.names) J₃.names⟩)
              (J := ⟨K.width, NameSet.union K.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) nAssoc
            (nestP (nest G₁ G₂) r) := by
      intro r; cases r with
      | inl _ => rfl
      | inr q =>
          exact (h2 _).trans (congrArg (fun t => mapParentI _ nAssoc (nestO (V₂ := G₃.V) t))
            (nest_prnt_site G₁ G₂ q).symm)
    intro w
    cases w with
    | inl s =>
        exact (nest_prnt_site (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nest G₂ G₃) s).trans
          ((congrArg (nestP (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁) (nest_prnt_site G₂ G₃ s)).trans
            ((h3 _).trans (congrArg _ (nest_prnt_site (nest G₁ G₂) G₃ s).symm)))
    | inr v =>
        rcases v with c | (b | a | e) | e
        · exact (nest_prnt_inner (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nest G₂ G₃) (.inl c)).trans
            ((congrArg (nestP (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁) (nest_prnt_inner G₂ G₃ c)).trans
              ((h3 _).trans (congrArg _ (nest_prnt_inner (nest G₁ G₂) G₃ c).symm)))
        · exact (nest_prnt_inner (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nest G₂ G₃) (.inr (.inl b))).trans
            ((congrArg (nestP (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁) (nest_prnt_outer G₂ G₃ b)).trans
              ((h2 _).trans (congrArg _ ((nest_prnt_outer (nest G₁ G₂) G₃ (.inl b)).trans
                (congrArg nestO (nest_prnt_inner G₁ G₂ b))).symm)))
        · exact (nest_prnt_outer (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nest G₂ G₃) a).trans
            ((h1 _).trans (congrArg _ ((nest_prnt_outer (nest G₁ G₂) G₃ (.inr (.inl a))).trans
              (congrArg nestO (nest_prnt_outer G₁ G₂ a))).symm))
        · exact e.elim
        · exact e.elim
  link_eq := by
    have k1 : ∀ u : G₁.E ⊕ K.names.Elt,
        nestLO (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩)
            (E₂ := (nest G₂ G₃).E) u
          = mapLinkI (IfaceIso.ofMem
              (I := ⟨K.width, NameSet.union (NameSet.union K.names J₂.names) J₃.names⟩)
              (J := ⟨K.width, NameSet.union K.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) nAssoc
            (nestLO (K := ⟨K.width, NameSet.union K.names J₂.names⟩) (J := J₃) (E₂ := G₃.E)
              (nestLO (J := J₂) (E₂ := G₂.E) u)) := by
      intro u; cases u <;> rfl
    have k2 : ∀ t : G₂.E ⊕ J₂.names.Elt,
        nestL (K := K) (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) (E₁ := G₁.E)
            (nestLO (K := J₂) (J := J₃) (E₂ := G₃.E) t)
          = mapLinkI (IfaceIso.ofMem
              (I := ⟨K.width, NameSet.union (NameSet.union K.names J₂.names) J₃.names⟩)
              (J := ⟨K.width, NameSet.union K.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) nAssoc
            (nestLO (K := ⟨K.width, NameSet.union K.names J₂.names⟩) (J := J₃) (E₂ := G₃.E)
              (nestL (K := K) (E₁ := G₁.E) t)) := by
      intro t; cases t <;> rfl
    have k3 : ∀ r : G₃.E ⊕ J₃.names.Elt,
        nestL (K := K) (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) (E₁ := G₁.E)
          (nestL (K := J₂) (E₁ := G₂.E) r)
          = mapLinkI (IfaceIso.ofMem
              (I := ⟨K.width, NameSet.union (NameSet.union K.names J₂.names) J₃.names⟩)
              (J := ⟨K.width, NameSet.union K.names (NameSet.union J₂.names J₃.names)⟩) rfl
              (fun _ => NameSet.mem_union_assoc)) nAssoc
            (nestL (K := ⟨K.width, NameSet.union K.names J₂.names⟩)
              (E₁ := (nest G₁ G₂).E) r) := by
      intro r; cases r <;> rfl
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        exact (nest_link_name (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nest G₂ G₃) _).trans
          ((congrArg (nestL (K := K) (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) (E₁ := G₁.E)) (nest_link_name G₂ G₃ x)).trans
            ((k3 _).trans (congrArg _ (nest_link_name (nest G₁ G₂) G₃ x).symm)))
    | port v w hvw i j hij =>
        rcases v with c | (b | a | e) | e
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (nest_link_inner (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nest G₂ G₃) (.inl c) i).trans
            ((congrArg (nestL (K := K) (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) (E₁ := G₁.E)) (nest_link_inner G₂ G₃ c i)).trans
              ((k3 _).trans (congrArg _ (nest_link_inner (nest G₁ G₂) G₃ c i).symm)))
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (nest_link_inner (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nest G₂ G₃) (.inr (.inl b)) i).trans
            ((congrArg (nestL (K := K) (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) (E₁ := G₁.E)) (nest_link_outer G₂ G₃ b i)).trans
              ((k2 _).trans (congrArg _ ((nest_link_outer (nest G₁ G₂) G₃ (.inl b) i).trans
                (congrArg (nestLO (K := ⟨K.width, NameSet.union K.names J₂.names⟩) (J := J₃)
                  (E₂ := G₃.E)) (nest_link_inner G₁ G₂ b i))).symm)))
        · subst hvw
          have hij' : i = j := Fin.ext hij
          subst hij'
          exact (nest_link_outer (J := ⟨J₂.width, NameSet.union J₂.names J₃.names⟩) G₁ (nest G₂ G₃) a i).trans
            ((k1 _).trans (congrArg _ ((nest_link_outer (nest G₁ G₂) G₃ (.inr (.inl a)) i).trans
              (congrArg (nestLO (K := ⟨K.width, NameSet.union K.names J₂.names⟩) (J := J₃)
                (E₂ := G₃.E)) (nest_link_outer G₁ G₂ a i))).symm))
        · exact e.elim
        · exact e.elim

end Nest

end Bg

end Bigraph
