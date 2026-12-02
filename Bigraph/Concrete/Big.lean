/-
  **Concrete pure bigraphs, their precategory ´BIG, and their wide reactive
  systems** (TR-580 Def 9.1, Thm 9.4, Prop 12.3 for pure bigraphs).

  A bigraph `⟨m, X⟩ → ⟨n, Y⟩` is a place graph `m → n` and a link graph
  `X → Y` on the same nodes with the same controls: here, two arrows of
  `PlG` and `LiG` whose control maps are equal.  Composition and identities
  are componentwise (Def 9.1), and translation renames both components.

  The support of a bigraph is the support of its link graph, its nodes and
  edges, `V + E` as in the proof of Theorem 9.4; so two bigraphs compose iff
  their link graphs do, and then their place graphs do too, the place
  graph's nodes being among the link graph's.  TR-580 asks only that the
  node sets be disjoint, the edge sets being kept apart by Def 8.3; with one
  supply for nodes and edges (`Link.lean`) a node of one numbered as an edge
  of the other is a clash here, as it is in the support `V + E`.

  The width of a bigraph is its place graph's, and so is its activity; with
  any set of ground rules closed under translation this is a wide reactive
  system (`BIGW`).
-/
import Bigraph.Concrete.LinkTr

set_option autoImplicit false

namespace Bigraph.Concrete

/-- An interface `⟨m, X⟩` (TR-580 Def 9.1): a width and a finite set of names. -/
structure Face where
  /-- The width `m`: the number of places. -/
  width : Nat
  /-- The names `X`. -/
  names : NSet

/-- The origin `ε = ⟨0, ∅⟩` (TR-580 Thm 9.4). -/
def Face.origin : Face := ⟨0, NSet.empty⟩

variable {Ctrl : Type} (S : Sig Ctrl)

/-- **A concrete pure bigraph** `I → J` (TR-580 Def 9.1): a place graph and a link graph
    on the same nodes, with the same controls. -/
structure Big (I J : Face) where
  /-- The place graph `G^P : m → n`. -/
  P : PlG S I.width J.width
  /-- The link graph `G^L : X → Y`. -/
  L : LiG S I.names J.names
  /-- The same nodes, with the same controls. -/
  ctrl_eq : P.ctrl = L.ctrl

namespace Big

variable {S}

/-- **Equal place graphs and link graphs: equal bigraphs.** -/
theorem ext {I J : Face} {A B : Big S I J} (hP : A.P = B.P) (hL : A.L = B.L) : A = B := by
  cases A; cases B
  cases hP; cases hL
  rfl

/-- **The identity** `⟨id_m, id_X⟩` (Def 9.1). -/
def id (I : Face) : Big S I I := ⟨PlG.id I.width, LiG.id I.names, rfl⟩

/-- A node of the place graph is a node of the link graph. -/
theorem node_L {I J : Face} (A : Big S I J) {v : Nat} (h : A.P.ctrl v ≠ none) :
    A.L.ctrl v ≠ none := by
  rw [← A.ctrl_eq]; exact h

/-- Disjoint link graphs have disjoint place graphs. -/
theorem disjointP {I J K M : Face} {A : Big S I J} {B : Big S K M} (h : A.L.Disjoint B.L) :
    A.P.Disjoint B.P :=
  fun v ⟨hA, hB⟩ => h v ⟨A.L.supp_of_node (A.node_L hA), B.L.supp_of_node (B.node_L hB)⟩

/-- The controls of `B ∘ A` agree in the two components. -/
theorem compCtrl_eq {I J K : Face} (B : Big S J K) (A : Big S I J) :
    PlG.compCtrl B.P A.P = LiG.compCtrl B.L A.L := by
  funext v
  cases hA : A.L.ctrl v with
  | some c =>
      rw [PlG.compCtrl_of_some B.P A.P (show A.P.ctrl v = some c by rw [A.ctrl_eq]; exact hA),
        LiG.compCtrl_of_some B.L A.L hA]
  | none =>
      rw [PlG.compCtrl_of_none B.P A.P (show A.P.ctrl v = none by rw [A.ctrl_eq]; exact hA),
        LiG.compCtrl_of_none B.L A.L hA, B.ctrl_eq]

/-- **Composition** `B ∘ A = ⟨B^P ∘ A^P, B^L ∘ A^L⟩` (Def 9.1), for disjoint
    supports. -/
def comp {I J K : Face} (B : Big S J K) (A : Big S I J) (h : A.L.Disjoint B.L) : Big S I K :=
  ⟨B.P.comp A.P (disjointP h), B.L.comp A.L h, compCtrl_eq B A⟩

/-! ## The precategory laws -/

/-- An identity shares no node or edge, on the left. -/
theorem disjoint_id_left {I J : Face} (A : Big S I J) : A.L.Disjoint (id J : Big S J J).L :=
  LiG.disjoint_id_left A.L

/-- An identity shares no node or edge, on the right. -/
theorem disjoint_id_right {I J : Face} (A : Big S I J) : (id I : Big S I I).L.Disjoint A.L :=
  LiG.disjoint_id_right A.L

/-- `id ∘ A = A`. -/
theorem comp_id_left {I J : Face} (A : Big S I J) (h : A.L.Disjoint (id J : Big S J J).L) :
    (id J).comp A h = A :=
  ext (PlG.comp_id_left A.P (disjointP h)) (LiG.comp_id_left A.L h)

/-- `B ∘ id = B`. -/
theorem comp_id_right {I J : Face} (B : Big S I J) (h : (id I : Big S I I).L.Disjoint B.L) :
    B.comp (id I) h = B :=
  ext (PlG.comp_id_right B.P (disjointP h)) (LiG.comp_id_right B.L h)

/-- Disjoint from a composite iff from both parts. -/
theorem disjoint_comp_left {I J K M : Face} (B : Big S J K) (A : Big S I J)
    (h : A.L.Disjoint B.L) (C : Big S K M) :
    (B.comp A h).L.Disjoint C.L ↔ A.L.Disjoint C.L ∧ B.L.Disjoint C.L :=
  LiG.disjoint_comp_left B.L A.L h C.L

/-- Disjoint from a composite iff from both parts, on the right. -/
theorem disjoint_comp_right {I J K M : Face} (C : Big S K M) (B : Big S J K)
    (h : B.L.Disjoint C.L) (A : Big S I J) :
    A.L.Disjoint (C.comp B h).L ↔ A.L.Disjoint B.L ∧ A.L.Disjoint C.L :=
  LiG.disjoint_comp_right C.L B.L h A.L

/-- **Associativity**: `C ∘ (B ∘ A) = (C ∘ B) ∘ A`, all four defined. -/
theorem comp_assoc {I J K M : Face} (A : Big S I J) (B : Big S J K) (C : Big S K M)
    (hAB : A.L.Disjoint B.L) (hABC : (B.comp A hAB).L.Disjoint C.L) (hBC : B.L.Disjoint C.L)
    (hA_BC : A.L.Disjoint (C.comp B hBC).L) :
    C.comp (B.comp A hAB) hABC = (C.comp B hBC).comp A hA_BC :=
  ext (PlG.comp_assoc A.P B.P C.P (disjointP hAB) (disjointP hABC) (disjointP hBC) (disjointP hA_BC))
    (LiG.comp_assoc A.L B.L C.L hAB hABC hBC hA_BC)

/-- **`B ∘ A` is defined iff `A` and `B` share no node or edge.** -/
theorem defined_iff {I J K : Face} (B : Big S J K) (A : Big S I J) :
    (∃ C, ∃ h : A.L.Disjoint B.L, C = B.comp A h) ↔
      ∀ v, ¬ (B.L.supp v = true ∧ A.L.supp v = true) :=
  ⟨fun ⟨_, hd, _⟩ v ⟨hB, hA⟩ => hd v ⟨hA, hB⟩,
    fun h => ⟨_, fun v ⟨hA, hB⟩ => h v ⟨hB, hA⟩, rfl⟩⟩

/-! ## Translation -/

/-- **Support translation** `π • A = ⟨π • A^P, π • A^L⟩`: the nodes and
    edges renamed along `π`. -/
def tr (π : Perm) {I J : Face} (A : Big S I J) : Big S I J :=
  ⟨A.P.tr π, A.L.tr π, by
    show (fun v => A.P.ctrl (π.g v)) = (fun v => A.L.ctrl (π.g v))
    rw [A.ctrl_eq]⟩

/-- **Translation commutes with composition.** -/
theorem tr_comp_eq (π : Perm) {I J K : Face} (B : Big S J K) (A : Big S I J)
    (h : A.L.Disjoint B.L) :
    (B.comp A h).tr π = (B.tr π).comp (A.tr π) (LiG.disjoint_tr π h) :=
  ext (PlG.tr_comp_eq π B.P A.P (disjointP h)) (LiG.tr_comp_eq π B.L A.L h)

/-- **A translation fixing the nodes and edges does nothing.** -/
theorem tr_fix_eq (π : Perm) {I J : Face} (A : Big S I J)
    (h : ∀ v, A.L.supp v = true → π.f v = v) : A.tr π = A :=
  ext (PlG.tr_fix_eq π A.P (fun v hv =>
      h v (A.L.supp_of_node (A.node_L (PlG.ne_none_of_isSome hv)))))
    (LiG.tr_fix_eq π A.L h)

/-- **Translations compose.** -/
theorem tr_mul_eq (π σ : Perm) {I J : Face} (A : Big S I J) :
    (A.tr σ).tr π = A.tr (π.mul σ) :=
  ext (PlG.tr_mul_eq π σ A.P) (LiG.tr_mul_eq π σ A.L)

end Big

/-- **The precategory ´BIG** (TR-580 Def 9.1). -/
def BIG : PreCat.{0, 0} where
  Obj := Face
  Hom := Big S
  id := Big.id
  Comp := fun B A C => ∃ h : A.L.Disjoint B.L, C = B.comp A h
  comp_fun := fun ⟨_, h⟩ ⟨_, h'⟩ => h.trans h'.symm
  id_left := fun A => ⟨Big.disjoint_id_left A, (Big.comp_id_left A _).symm⟩
  id_right := fun B => ⟨Big.disjoint_id_right B, (Big.comp_id_right B _).symm⟩
  assoc := by
    intro a b c d A B C X
    constructor
    · rintro ⟨BA, ⟨hAB, rfl⟩, ⟨hABC, rfl⟩⟩
      have ⟨hAC, hBC⟩ := (Big.disjoint_comp_left B A hAB C).mp hABC
      have hA_BC := (Big.disjoint_comp_right C B hBC A).mpr ⟨hAB, hAC⟩
      exact ⟨C.comp B hBC, ⟨hBC, rfl⟩, ⟨hA_BC, Big.comp_assoc A B C hAB hABC hBC hA_BC⟩⟩
    · rintro ⟨CB, ⟨hBC, rfl⟩, ⟨hA_BC, rfl⟩⟩
      have ⟨hAB, hAC⟩ := (Big.disjoint_comp_right C B hBC A).mp hA_BC
      have hABC := (Big.disjoint_comp_left B A hAB C).mpr ⟨hAC, hBC⟩
      exact ⟨B.comp A hAB, ⟨hAB, rfl⟩, ⟨hABC, (Big.comp_assoc A B C hAB hABC hBC hA_BC).symm⟩⟩

/-! ## Projections to ´PLG and ´LIG -/

variable {S}

/-- **A ´BIG composite projects to a ´PLG composite and a ´LIG composite.** -/
theorem big_comp_proj {I J K : Face} {B : Big S J K} {A : Big S I J} {C : Big S I K}
    (h : (BIG S).Comp B A C) : (PLG S).Comp B.P A.P C.P ∧ (LIG S).Comp B.L A.L C.L := by
  obtain ⟨hd, rfl⟩ := h
  exact ⟨⟨Big.disjointP hd, rfl⟩, ⟨hd, rfl⟩⟩

/-- **A ´PLG composite and a ´LIG composite of the components are a ´BIG
    composite.** -/
theorem big_comp_of_proj {I J K : Face} {B : Big S J K} {A : Big S I J} {C : Big S I K}
    (hP : (PLG S).Comp B.P A.P C.P) (hL : (LIG S).Comp B.L A.L C.L) : (BIG S).Comp B A C := by
  obtain ⟨_, eP⟩ := hP
  obtain ⟨hd, eL⟩ := hL
  exact ⟨hd, Big.ext eP eL⟩

/-- The two composites of the components have the same controls. -/
theorem comp_ctrl_eq {I J K : Face} {B : Big S J K} {A : Big S I J}
    {P : PlG S I.width K.width} {L : LiG S I.names K.names}
    (hP : (PLG S).Comp B.P A.P P) (hL : (LIG S).Comp B.L A.L L) : P.ctrl = L.ctrl := by
  obtain ⟨_, rfl⟩ := hP
  obtain ⟨_, rfl⟩ := hL
  exact Big.compCtrl_eq B A

/-- **A pair of composites with matching controls is a ´BIG composite.** -/
theorem big_comp_mk {I J K : Face} {B : Big S J K} {A : Big S I J}
    {P : PlG S I.width K.width} {L : LiG S I.names K.names} (hc : P.ctrl = L.ctrl)
    (hP : (PLG S).Comp B.P A.P P) (hL : (LIG S).Comp B.L A.L L) :
    (BIG S).Comp B A (⟨P, L, hc⟩ : Big S I K) :=
  big_comp_of_proj (C := ⟨P, L, hc⟩) hP hL

/-! ## The wide reactive system -/

/-- **Concrete pure bigraphs as a wide reactive system** (TR-580 Prop 12.3, pure), over ground
    rules `R` closed under translation. -/
def BIGW (S : Sig Ctrl) (R : {J : Face} → Big S Face.origin J → Big S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ)) :
    WRS.{0, 0} where
  Obj := Face
  Hom := Big S
  id := Big.id
  Comp := fun B A C => ∃ h : A.L.Disjoint B.L, C = B.comp A h
  comp_fun := (BIG S).comp_fun
  id_left := (BIG S).id_left
  id_right := (BIG S).id_right
  assoc := (BIG S).assoc
  supp := fun A v => A.L.supp v
  supp_bound := fun A => ⟨A.L.bound, fun _ hv => A.L.lt_bound hv⟩
  defined_iff := fun B A => Big.defined_iff B A
  supp_comp := by
    intro a b c B A C hC v
    obtain ⟨hd, rfl⟩ := hC
    exact LiG.supp_comp_iff B.L A.L hd v
  supp_id := fun _ _ => rfl
  tr := fun π A => A.tr π
  tr_comp := by
    intro a b c π B A C hC
    obtain ⟨hd, rfl⟩ := hC
    exact ⟨LiG.disjoint_tr π hd, Big.tr_comp_eq π B A hd⟩
  tr_fix := fun π A h => Big.tr_fix_eq π A h
  tr_mul := fun π σ A => Big.tr_mul_eq π σ A
  supp_tr := fun π A v => LiG.supp_tr π A.L v
  width := Face.width
  wid := fun A => A.P.root
  wid_id := fun _ _ => PlG.root_eq (.here rfl)
  wid_comp := by
    intro a b c B A C hC s
    obtain ⟨hd, rfl⟩ := hC
    exact PlG.root_comp B.P A.P (Big.disjointP hd) s
  wid_tr := fun π A s => PlG.root_tr π A.P s
  act := fun A => A.P.ActiveAt
  act_id := fun I s => PlG.activeAt_id I.width s
  act_comp := by
    intro a b c B A C hC s
    obtain ⟨hd, rfl⟩ := hC
    exact PlG.activeAt_comp B.P A.P (Big.disjointP hd) s
  act_tr := fun π A s => PlG.activeAt_tr π A.P s
  origin := Face.origin
  origin_width := rfl
  Rule := R
  rule_tr := hR

end Bigraph.Concrete

