/-
  ROUND 2 PLAN — bigraph composition, support equivalence, and the
  spm-category axioms.

  The denominator is now BiCoq's own, not a guess: the axioms of a
  symmetric partial monoidal (spm) category, as listed in [BiCoq, §2.3],
  with the labels used below:

  * (C1) `g◦f` exists exactly when `cod f = dom g`;
  * (C2) `h◦(g◦f) = (h◦g)◦f`;
  * (C3) `id◦f = f = f◦id`;
  * (M1) `h⊗(g⊗f) = (h⊗g)⊗f`;
  * (M2) `id_ε⊗f = f = f⊗id_ε`;
  * (M3) `(f₁⊗g₁)◦(f₀⊗g₀) = (f₁◦f₀)⊗(g₁◦g₀)`, for `f₀ : M→I`, `f₁ : I→J`,
    `g₀ : N→K`, `g₁ : K→L`;
  * (S1) `γ_{I,ε} = id_I`;
  * (S2) `γ_{J,I}◦γ_{I,J} = id_{I⊗J}`;
  * (S3) `γ_{I₁,J₁}◦(f⊗g) = (g⊗f)◦γ_{I₀,J₀}`, for `f : I₀→I₁`, `g : J₀→J₁`;
  * (S4) `γ_{I⊗J,K} = (γ_{I,K}⊗id_J)◦(id_I⊗γ_{J,K})`.

  **C1 is not a theorem here either.**  [BiCoq] observes that (C1) holds
  by construction of its definition — composability is a typing
  condition, so "exists iff the interfaces match" is discharged by the
  elaborator.  Same in this port, for the same reason, and it is the one
  axiom that disappears rather than being proved.

  **The equalities are not equalities.**  BiCoq works in abstract
  bigraphs, that is, up to ≎.  Every `=` above is really support
  equivalence, so this file defines that first and states the axioms with
  respect to it.  `PlaceGraph.Iso` and `LinkGraph.Iso` were the same idea
  one layer down.

  BiCoq defines support equivalence as a conjunction of ten named
  conditions; `SupportEquiv` below has ten fields, which is a convergence
  worth noticing rather than a coincidence — the conditions are forced by
  what a bigraph has.

  BiCoq also reports which of these was longest ([BiCoq, §5.3.1]): the
  interchange law (M3), proved by reordering elements, is its longest
  proof, with many variables and cases, although only a case analysis —
  which matches round 1's finding, where M3 was the single obligation left
  open.
-/
import Bigraph.Tensor

namespace Bigraph

/-! ## Transporting a port along a node map

The one place BiCoq's warning bites: an interface carried in the type has
to be rewritten along.  A port is `⟨v, i⟩` with `i : Fin (S.ar (ctrl v))`,
so moving it along a bijection of node sets needs the control equation to
retype the index.  Isolated here as a single cast so the ten conditions
below stay readable. -/

section PortMap
variable {Ctrl : Type} {S : Sig Ctrl} {V W : Type} {cv : V → Ctrl} {cw : W → Ctrl}

/-- Move a port along `f`, given that `f` preserves controls. -/
def portMap (f : V → W) (h : ∀ v, cw (f v) = cv v) :
    Port S V cv → Port S W cw
  | ⟨v, i⟩ => ⟨f v, Fin.cast (congrArg S.ar (h v).symm) i⟩

/-- **Why `Fin.cast` and not `cast`.**  A general `cast` between two `Fin`
    types is opaque to `simp`; `Fin.cast` is not — it is definitionally
    `.val`-preserving, so the transport lemmas below are `Fin.ext` plus
    `rfl`.  Isolating the obstacle was not enough; it had to be isolated
    at a type the library can compute with. -/
theorem portMap_val (f : V → W) (h : ∀ v, cw (f v) = cv v) (p : Port S V cv) :
    (portMap f h p).1 = f p.1 := by cases p; rfl

theorem portMap_id (h : ∀ v, cv v = cv v) (p : Port S V cv) :
    portMap id h p = p := by
  cases p; rfl

end PortMap

/-! ## Support equivalence (≏) -/

/-! ## Interface equalities, and the cast they force

**A type-theoretic obstacle, met exactly where BiCoq met it.**  [BiCoq,
§6] reports that interface types do not reduce to their intended normal
form (Coq produces `⟨1+0, ∅∪(o1∪o2)⟩` for the intended `⟨1, o1∪o2⟩`), and
that it accepts this instead of inserting casts.

The same happens here, and it is asymmetric in a way worth naming:

* `ε ⊗ I = ⟨0 + m, [] ++ X⟩`.  The NAMES are definitionally `X`, because
  `List.append` recurses on its first argument and `[] ++ l` reduces.  The
  WIDTH is not, because `Nat.add` recurses on its second and `0 + m` does
  not.
* `I ⊗ ε = ⟨m + 0, X ++ []⟩`.  Exactly the other way round.

So neither unit law can be STATED as `≏` between bigraphs at one
interface: the interfaces are propositionally but not definitionally
equal.  BiCoq lives with it; this port pays for it once, with an explicit
transport, so that M1, M2, S1 and S4 can be stated at all. -/

namespace NameSet

variable {Name : Type}

/-- Name sets are determined by their list: `nodup` is a `Prop`, and Lean's
    proof irrelevance is definitional. -/
theorem ext {X Y : NameSet Name} (h : X.names = Y.names) : X = Y := by
  cases X; cases Y; cases h; rfl

theorem dunion_empty_left (X : NameSet Name) (h : Disjoint empty X) :
    dunion empty X h = X := ext (by simp [dunion, empty])

theorem dunion_empty_right (X : NameSet Name) (h : Disjoint X empty) :
    dunion X empty h = X := ext (by simp [dunion, empty])

/-- **Crossing a name to the other side of a disjoint union, twice, is the
    identity** — the link half of (S2).  Disjointness is what makes the
    second crossing take the other branch. -/
theorem elimElt_swap_swap [DecidableEq Name] {X Y : NameSet Name}
    (hXY : Disjoint X Y) (hYX : Disjoint Y X) (a : (dunion X Y hXY).Elt) :
    elimElt (h := hYX) (fun y => inrElt (h := hXY) y) (fun x => inlElt (h := hXY) x)
      (elimElt (h := hXY) (fun x => inrElt (h := hYX) x)
        (fun y => inlElt (h := hYX) y) a) = a := by
  apply Subtype.ext
  by_cases hx : a.val ∈ X.names
  · have hy : a.val ∉ Y.names := hXY a.val hx
    simp [elimElt, hx, hy, inrElt, inlElt]
  · have hy : a.val ∈ Y.names := (List.mem_append.mp a.property).resolve_left hx
    simp [elimElt, hx, hy, inrElt, inlElt]

/-- **Associativity of disjointness, left.**  Three pairwise-disjoint name
    sets give the nesting `(X₀⨄X₁)⨄X₂`… -/
theorem dunion_disjoint_left {X₀ X₁ X₂ : NameSet Name} (h01 : Disjoint X₀ X₁)
    (h02 : Disjoint X₀ X₂) (h12 : Disjoint X₁ X₂) :
    Disjoint (dunion X₀ X₁ h01) X₂ := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact h02 a h
  · exact h12 a h

/-- …and the nesting `X₀⨄(X₁⨄X₂)`.  Both are needed to state (M1): the two
    sides of the law are built from different disjointness proofs. -/
theorem disjoint_dunion_right {X₀ X₁ X₂ : NameSet Name} (h01 : Disjoint X₀ X₁)
    (h02 : Disjoint X₀ X₂) (h12 : Disjoint X₁ X₂) :
    Disjoint X₀ (dunion X₁ X₂ h12) := by
  intro a ha hb
  rcases List.mem_append.mp hb with h | h
  · exact h01 a ha h
  · exact h02 a ha h

end NameSet

namespace Iface

variable {Name : Type}

theorem ext {I J : Iface Name} (hw : I.width = J.width) (hn : I.names = J.names) :
    I = J := by cases I; cases J; cases hw; cases hn; rfl

/-- `ε ⊗ I = I`. -/
theorem origin_tensor (I : Iface Name) (h : NameSet.Disjoint origin.names I.names) :
    tensor origin I h = I :=
  ext (by simp [tensor, origin]) (NameSet.dunion_empty_left _ h)

/-- `I ⊗ ε = I`. -/
theorem tensor_origin (I : Iface Name) (h : NameSet.Disjoint I.names origin.names) :
    tensor I origin h = I :=
  ext (by simp [tensor, origin]) (NameSet.dunion_empty_right _ h)

/-- The empty interface is disjoint from anything, on either side. -/
theorem origin_disjoint (I : Iface Name) :
    NameSet.Disjoint (origin (Name := Name)).names I.names :=
  NameSet.disjoint_empty_left _

theorem disjoint_origin (I : Iface Name) :
    NameSet.Disjoint I.names (origin (Name := Name)).names :=
  NameSet.disjoint_comm (NameSet.disjoint_empty_left _)

end Iface

namespace Bg

variable {Ctrl Name : Type} {S : Sig Ctrl} {I J : Iface Name}

/-! **There is deliberately no `castIface` here.**  Transporting a bigraph
along an equality of its faces — `hI ▸ hJ ▸ G` — states (M1), (M2), (S1)
and (S4) and proves none of them, because a `▸` on a structure does not
compute.  That route was tried and rejected, and `IfaceIso` below is what
replaced it.  If a transport of data reappears in this file, read it as
the alarm it is: by the green-slime diagnosis (`#slime`, `Meta/Slime.lean`),
prominent casts are a symptom, not a technique. -/

/-- Transport a link along an edge map. -/
def mapLink {E F : Type} {Y : NameSet Name} (g : E → F) : E ⊕ Y.Elt → F ⊕ Y.Elt
  | .inl e => .inl (g e)
  | .inr y => .inr y

theorem mapLink_id {E : Type} {Y : NameSet Name} (l : E ⊕ Y.Elt) :
    mapLink id l = l := by cases l <;> rfl

theorem mapLink_comp {E F G' : Type} {Y : NameSet Name} (u : E → F) (v : F → G')
    (l : E ⊕ Y.Elt) : mapLink v (mapLink u l) = mapLink (fun e => v (u e)) l := by
  cases l <;> rfl

theorem mapLink_congr {E F : Type} {Y : NameSet Name} {u v : E → F}
    (h : ∀ e, u e = v e) (l : E ⊕ Y.Elt) : mapLink u l = mapLink v l := by
  cases l with
  | inl e => simp [mapLink, h e]
  | inr _ => rfl

/-- **Two points correspond under a node map.**

    The cast-free way to say what `link_eq` needs.  Writing it as a
    transport — `portMap`, with a `Fin.cast` on the index — made every
    instance fight the cast: `cases` could not rewrite under it, and
    `show` could not see through it.  Stating the CORRESPONDENCE as a
    relation instead moves the obstacle into a hypothesis `i.val = j.val`,
    which at any concrete pair of bigraphs discharges by `Fin.ext`.

    This is the second time the port index has forced a change of
    encoding, and both times the fix was the same: put the obstacle
    somewhere the library can compute with. -/
inductive SamePoint {G H : Bg S I J} (f : G.V → H.V) :
    (I.names.Elt ⊕ Port S G.V G.ctrl) → (I.names.Elt ⊕ Port S H.V H.ctrl) → Prop where
  | name (x y : I.names.Elt) (hxy : x = y) : SamePoint f (.inl x) (.inl y)
  | port (v : G.V) (w : H.V) (hvw : f v = w)
      (i : Fin (S.ar (G.ctrl v))) (j : Fin (S.ar (H.ctrl w)))
      (hij : i.val = j.val) : SamePoint f (.inr ⟨v, i⟩) (.inr ⟨w, j⟩)

/-- **Support equivalence, `G ≏ H`** — TR-580 Def 9.12, BiCoq §4.1.

    Bijections of the node set AND the edge set — TR-580 gives identity to
    links as well as nodes (TR-580 footnote 5 to §8) — commuting with the
    control map, the parent map and the link map.  Ten conditions, which
    is what BiCoq reports. -/
structure SupportEquiv (G H : Bg S I J) where
  nodeTo     : G.V → H.V
  nodeFrom   : H.V → G.V
  edgeTo     : G.E → H.E
  edgeFrom   : H.E → G.E
  node_left  : ∀ v, nodeFrom (nodeTo v) = v
  node_right : ∀ v, nodeTo (nodeFrom v) = v
  edge_left  : ∀ e, edgeFrom (edgeTo e) = e
  edge_right : ∀ e, edgeTo (edgeFrom e) = e
  ctrl_eq    : ∀ v, H.ctrl (nodeTo v) = G.ctrl v
  prnt_eq    : ∀ w, H.prnt (PlaceGraph.mapPlace nodeTo w)
                  = PlaceGraph.mapParent nodeTo (G.prnt w)
  /-- **The link map is constrained too.**  Without this the relation says
      nothing about the link graph, and a "support equivalence" that
      ignores half the bigraph is not one. -/
  link_eq    : ∀ p q, SamePoint nodeTo p q → H.link q = mapLink edgeTo (G.link p)

@[inherit_doc] infix:50 " ≏ " => SupportEquiv

/-- ≏ is reflexive. -/
def SupportEquiv.refl (G : Bg S I J) : G ≏ G where
  nodeTo := id
  nodeFrom := id
  edgeTo := id
  edgeFrom := id
  node_left := fun _ => rfl
  node_right := fun _ => rfl
  edge_left := fun _ => rfl
  edge_right := fun _ => rfl
  ctrl_eq := fun _ => rfl
  prnt_eq := fun w => by
    rw [PlaceGraph.mapPlace_id, PlaceGraph.mapParent_id]
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx => subst hx; exact (mapLink_id _).symm
    | port v w hvw i j hij =>
        subst hvw
        have : i = j := Fin.ext hij
        subst this
        exact (mapLink_id _).symm

/-- ≏ is symmetric. -/
def SupportEquiv.symm {G H : Bg S I J} (e : G ≏ H) : H ≏ G where
  nodeTo := e.nodeFrom
  nodeFrom := e.nodeTo
  edgeTo := e.edgeFrom
  edgeFrom := e.edgeTo
  node_left := e.node_right
  node_right := e.node_left
  edge_left := e.edge_right
  edge_right := e.edge_left
  ctrl_eq := fun v => by
    have := e.ctrl_eq (e.nodeFrom v)
    rw [e.node_right v] at this
    exact this.symm
  prnt_eq := fun w => by
    have hE := e.prnt_eq (PlaceGraph.mapPlace e.nodeFrom w)
    rw [PlaceGraph.mapPlace_comp,
        PlaceGraph.mapPlace_congr (f := fun x => e.nodeTo (e.nodeFrom x)) (g := id)
          e.node_right,
        PlaceGraph.mapPlace_id] at hE
    rw [hE, PlaceGraph.mapParent_comp,
        PlaceGraph.mapParent_congr (f := fun x => e.nodeFrom (e.nodeTo x)) (g := id)
          e.node_left,
        PlaceGraph.mapParent_id]
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        rw [e.link_eq (.inl x) (.inl x) (.name x _ rfl), mapLink_comp,
            mapLink_congr e.edge_left]
        exact (mapLink_id _).symm
    | port v w hvw i j hij =>
        have hw : e.nodeTo w = v := by rw [← hvw, e.node_right]
        rw [e.link_eq (.inr ⟨w, j⟩) (.inr ⟨v, i⟩) (.port w v hw j i hij.symm),
            mapLink_comp, mapLink_congr e.edge_left]
        exact (mapLink_id _).symm

/-- ≏ is transitive.  With the two above, abstract bigraphs are the
    quotient BiCoq works in. -/
def SupportEquiv.trans {G H K : Bg S I J} (e : G ≏ H) (f : H ≏ K) : G ≏ K where
  nodeTo := fun v => f.nodeTo (e.nodeTo v)
  nodeFrom := fun v => e.nodeFrom (f.nodeFrom v)
  edgeTo := fun x => f.edgeTo (e.edgeTo x)
  edgeFrom := fun x => e.edgeFrom (f.edgeFrom x)
  node_left := fun v => by rw [f.node_left, e.node_left]
  node_right := fun v => by rw [e.node_right, f.node_right]
  edge_left := fun x => by rw [f.edge_left, e.edge_left]
  edge_right := fun x => by rw [e.edge_right, f.edge_right]
  ctrl_eq := fun v => by rw [f.ctrl_eq, e.ctrl_eq]
  prnt_eq := fun w => by
    rw [← PlaceGraph.mapPlace_comp, f.prnt_eq, e.prnt_eq,
        PlaceGraph.mapParent_comp]
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        rw [f.link_eq (.inl x) (.inl x) (.name x _ rfl),
            e.link_eq (.inl x) (.inl x) (.name x _ rfl), mapLink_comp]
    | port v w hvw i j hij =>
        -- the intermediate index, moved by `Fin.cast`, which preserves `.val`
        -- so both correspondence hypotheses discharge by `rfl`
        let m : Fin (S.ar (H.ctrl (e.nodeTo v))) :=
          Fin.cast (congrArg S.ar (e.ctrl_eq v).symm) i
        rw [f.link_eq (.inr ⟨e.nodeTo v, m⟩) (.inr ⟨w, j⟩) (.port _ w hvw m j hij),
            e.link_eq (.inr ⟨v, i⟩) (.inr ⟨e.nodeTo v, m⟩) (.port v _ rfl i m rfl),
            mapLink_comp]

/-! ## Composition of bigraphs (Def 9.1)

`H◦G ≝ ⟨Hᴾ◦Gᴾ, Hᴸ◦Gᴸ⟩ : I→K`: the place graphs are composed, and the
link graphs are composed, over a shared node set as §6 requires. -/

/-- `H ◦ G` (Def 9.1). -/
def comp {K : Iface Name} (H : Bg S J K) (G : Bg S I J) : Bg S I K where
  V := G.V ⊕ H.V
  E := G.E ⊕ H.E
  finV := G.finV.sum H.finV
  finE := G.finE.sum H.finE
  ctrl := Sum.elim G.ctrl H.ctrl
  prnt := PlaceGraph.compPrnt H.toPlace G.toPlace
  link := (LinkGraph.comp H.toLink G.toLink).link
  acyclic := (PlaceGraph.comp H.toPlace G.toPlace).acyclic
  atomic_childless := (PlaceGraph.comp H.toPlace G.toPlace).atomic_childless

/-- `id_I ≝ ⟨id_m, id_X⟩ : I→I` (Def 9.1). -/
def id' (S : Sig Ctrl) (I : Iface Name) : Bg S I I where
  V := Empty
  E := Empty
  finV := PlaceGraph.emptyFin
  finE := PlaceGraph.emptyFin
  ctrl := fun v => v.elim
  prnt := (PlaceGraph.id' S I.width).prnt
  link := (LinkGraph.id' S I.names).link
  acyclic := (PlaceGraph.id' S I.width).acyclic
  atomic_childless := (PlaceGraph.id' S I.width).atomic_childless

/-! ## The axioms

**(C1)** is absent: composability is a typing condition, discharged by the
elaborator.  BiCoq says the same of its own definition. -/

/-- **(C2)** — associativity of composition. -/
def assoc {K L : Iface Name} (h : Bg S K L) (g : Bg S J K) (f : Bg S I J) :
    comp h (comp g f) ≏ comp (comp h g) f where
  nodeTo := PlaceGraph.sumAssoc
  nodeFrom := PlaceGraph.sumAssoc'
  edgeTo := PlaceGraph.sumAssoc
  edgeFrom := PlaceGraph.sumAssoc'
  node_left := PlaceGraph.sumAssoc'_sumAssoc
  node_right := PlaceGraph.sumAssoc_sumAssoc'
  edge_left := PlaceGraph.sumAssoc'_sumAssoc
  edge_right := PlaceGraph.sumAssoc_sumAssoc'
  ctrl_eq := (PlaceGraph.compAssoc h.toPlace g.toPlace f.toPlace).ctrl_eq
  prnt_eq := (PlaceGraph.compAssoc h.toPlace g.toPlace f.toPlace).prnt_eq
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        simp only [comp, mapLink, toLink, LinkGraph.comp, LinkGraph.liftE0,
          LinkGraph.liftE1, portElim, PlaceGraph.sumAssoc]
        cases hf : f.link (.inl x) with
        | inl _ => simp [hf]
        | inr y =>
            cases hg : g.link (.inl y) with
            | inl _ => simp [hf, hg]
            | inr z => cases hh : h.link (.inl z) <;> simp [hf, hg, hh]
    | port v w hvw i j hij =>
        subst hvw
        simp only [comp, mapLink, toLink, LinkGraph.comp, LinkGraph.liftE0,
          LinkGraph.liftE1, portElim, PlaceGraph.sumAssoc]
        cases v with
        | inl y =>
            cases y with
            | inl vf =>
                have : i = j := Fin.ext hij
                subst this
                cases hf : f.link (.inr ⟨vf, i⟩) with
                | inl _ => simp [hf]
                | inr y =>
                    cases hg : g.link (.inl y) with
                    | inl _ => simp [hf, hg]
                    | inr z => cases hh : h.link (.inl z) <;> simp [hf, hg, hh]
            | inr vg =>
                have : i = j := Fin.ext hij
                subst this
                cases hg : g.link (.inr ⟨vg, i⟩) with
                | inl _ => simp [hg]
                | inr z => cases hh : h.link (.inl z) <;> simp [hg, hh]
        | inr vh =>
            have : i = j := Fin.ext hij
            subst this
            cases hh : h.link (.inr ⟨vh, i⟩) <;> simp [hh]

/-- **(C3)** — the identity is neutral on the left. -/
def idComp (f : Bg S I J) : comp (id' S J) f ≏ f where
  nodeTo := (PlaceGraph.compIdLeft f.toPlace).toFun
  nodeFrom := (PlaceGraph.compIdLeft f.toPlace).invFun
  edgeTo := Sum.elim id Empty.elim
  edgeFrom := .inl
  node_left := (PlaceGraph.compIdLeft f.toPlace).left_inv
  node_right := (PlaceGraph.compIdLeft f.toPlace).right_inv
  edge_left := by intro e; cases e with | inl _ => rfl | inr e => exact e.elim
  edge_right := fun _ => rfl
  ctrl_eq := (PlaceGraph.compIdLeft f.toPlace).ctrl_eq
  prnt_eq := (PlaceGraph.compIdLeft f.toPlace).prnt_eq
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        cases hf : f.link (.inl x) <;>
          simp [comp, id', mapLink, LinkGraph.comp, LinkGraph.liftE0,
            LinkGraph.liftE1, LinkGraph.id', toLink, hf]
    | port v w hvw i j hij =>
        subst hvw
        cases v with
        | inl v₀ =>
            have : i = j := Fin.ext hij
            subst this
            cases hf : f.link (.inr ⟨v₀, i⟩) <;>
              simp only [comp, id', mapLink, LinkGraph.comp, LinkGraph.liftE0,
                LinkGraph.liftE1, LinkGraph.id', toLink, portElim, hf] <;>
              exact hf
        | inr e => exact e.elim

/-- **(C3)** — and on the right. -/
def compId (f : Bg S I J) : comp f (id' S I) ≏ f where
  nodeTo := (PlaceGraph.compIdRight f.toPlace).toFun
  nodeFrom := (PlaceGraph.compIdRight f.toPlace).invFun
  edgeTo := Sum.elim Empty.elim id
  edgeFrom := .inr
  node_left := (PlaceGraph.compIdRight f.toPlace).left_inv
  node_right := (PlaceGraph.compIdRight f.toPlace).right_inv
  edge_left := by intro e; cases e with | inl e => exact e.elim | inr _ => rfl
  edge_right := fun _ => rfl
  ctrl_eq := (PlaceGraph.compIdRight f.toPlace).ctrl_eq
  prnt_eq := (PlaceGraph.compIdRight f.toPlace).prnt_eq
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        cases hf : f.link (.inl x) <;>
          simp [comp, id', mapLink, LinkGraph.comp, LinkGraph.liftE0,
            LinkGraph.liftE1, LinkGraph.id', toLink, hf]
    | port v w hvw i j hij =>
        subst hvw
        cases v with
        | inl e => exact e.elim
        | inr v₁ =>
            have : i = j := Fin.ext hij
            subst this
            cases hf : f.link (.inr ⟨v₁, i⟩) <;>
              simp only [comp, id', mapLink, LinkGraph.comp, LinkGraph.liftE0,
                LinkGraph.liftE1, LinkGraph.id', toLink, portElim, hf] <;>
              exact hf

/-! ### The tensor axioms

M1 and M2 need the interfaces to associate and to absorb `ε`, which they
do only up to the disjointness proofs — so each statement carries the
proofs its instances of `⊗` require.  That is Def 9.3's partiality showing
up in the STATEMENTS of the axioms, as in TR-580 §10: because the tensor
needs disjoint name sets, each equation is required only where both of its
sides are defined. -/

/-- **(M3) — the tensor is a bifunctor**, on bigraphs:
    `(B₀ ◦ A₀) ⊗ (B₁ ◦ A₁) ≏ (B₀ ⊗ B₁) ◦ (A₀ ⊗ A₁)`.

    The place half is `PlaceGraph.tensor_comp_interchange`.  The link half
    follows a point through both sides: an inner name, or a port of an
    `A`, links through `A` and, if it reaches an outer name of `A`, on
    through the `B` beside it; a port of a `B` links through that `B`
    alone.  The node and edge maps are the same middle-four interchange. -/
def tensorCompInterchange [DecidableEq Name] {I₀ J₀ K₀ I₁ J₁ K₁ : Iface Name}
    (B₀ : Bg S J₀ K₀) (A₀ : Bg S I₀ J₀) (B₁ : Bg S J₁ K₁) (A₁ : Bg S I₁ J₁)
    (hI : NameSet.Disjoint I₀.names I₁.names) (hJ : NameSet.Disjoint J₀.names J₁.names)
    (hK : NameSet.Disjoint K₀.names K₁.names) :
    tensor (comp B₀ A₀) (comp B₁ A₁) hI hK
      ≏ comp (tensor B₀ B₁ hJ hK) (tensor A₀ A₁ hI hJ) where
  nodeTo := PlaceGraph.shuffle4
  nodeFrom := PlaceGraph.unshuffle4
  edgeTo := PlaceGraph.shuffle4
  edgeFrom := PlaceGraph.unshuffle4
  node_left := PlaceGraph.unshuffle4_shuffle4
  node_right := PlaceGraph.shuffle4_unshuffle4
  edge_left := PlaceGraph.unshuffle4_shuffle4
  edge_right := PlaceGraph.shuffle4_unshuffle4
  ctrl_eq :=
    (PlaceGraph.tensor_comp_interchange B₀.toPlace A₀.toPlace B₁.toPlace A₁.toPlace).ctrl_eq
  prnt_eq :=
    (PlaceGraph.tensor_comp_interchange B₀.toPlace A₀.toPlace B₁.toPlace A₁.toPlace).prnt_eq
  link_eq := by
    -- the `B`s' links, on both sides
    have kB0 : ∀ r : B₀.E ⊕ K₀.names.Elt,
        LinkGraph.liftE1 (E₀ := A₀.E ⊕ A₁.E) (tensor B₀ B₁ hJ hK).toLink
            (LinkGraph.liftTL (E₁ := B₁.E) (hY := hK) r)
          = mapLink PlaceGraph.shuffle4
              (LinkGraph.liftTL (E₁ := A₁.E ⊕ B₁.E) (hY := hK)
                (LinkGraph.liftE1 (E₀ := A₀.E) B₀.toLink r)) := by
      intro r; cases r <;> rfl
    have kB1 : ∀ r : B₁.E ⊕ K₁.names.Elt,
        LinkGraph.liftE1 (E₀ := A₀.E ⊕ A₁.E) (tensor B₀ B₁ hJ hK).toLink
            (LinkGraph.liftTR (E₀ := B₀.E) (hY := hK) r)
          = mapLink PlaceGraph.shuffle4
              (LinkGraph.liftTR (E₀ := A₀.E ⊕ B₀.E) (hY := hK)
                (LinkGraph.liftE1 (E₀ := A₁.E) B₁.toLink r)) := by
      intro r; cases r <;> rfl
    -- the `A`s' links, carried on through the `B` beside them
    have k0 : ∀ r : A₀.E ⊕ J₀.names.Elt,
        LinkGraph.liftE0 (tensor B₀ B₁ hJ hK).toLink
            (LinkGraph.liftTL (E₁ := A₁.E) (hY := hJ) r)
          = mapLink PlaceGraph.shuffle4
              (LinkGraph.liftTL (E₁ := A₁.E ⊕ B₁.E) (hY := hK)
                (LinkGraph.liftE0 B₀.toLink r)) := by
      intro r
      cases r with
      | inl _ => rfl
      | inr y =>
          have hy : (tensor B₀ B₁ hJ hK).link (.inl (NameSet.inlElt (h := hJ) y))
              = LinkGraph.liftTL (E₁ := B₁.E) (hY := hK) (B₀.link (.inl y)) := by
            simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt, NameSet.inlElt,
              dif_pos y.property]
            rfl
          show LinkGraph.liftE1 (E₀ := A₀.E ⊕ A₁.E) (tensor B₀ B₁ hJ hK).toLink
              ((tensor B₀ B₁ hJ hK).link (.inl (NameSet.inlElt (h := hJ) y))) = _
          rw [hy]
          exact kB0 _
    have k1 : ∀ r : A₁.E ⊕ J₁.names.Elt,
        LinkGraph.liftE0 (tensor B₀ B₁ hJ hK).toLink
            (LinkGraph.liftTR (E₀ := A₀.E) (hY := hJ) r)
          = mapLink PlaceGraph.shuffle4
              (LinkGraph.liftTR (E₀ := A₀.E ⊕ B₀.E) (hY := hK)
                (LinkGraph.liftE0 B₁.toLink r)) := by
      intro r
      cases r with
      | inl _ => rfl
      | inr y =>
          have hn : y.val ∉ J₀.names.names := fun h => hJ y.val h y.property
          have hy : (tensor B₀ B₁ hJ hK).link (.inl (NameSet.inrElt (h := hJ) y))
              = LinkGraph.liftTR (E₀ := B₀.E) (hY := hK) (B₁.link (.inl y)) := by
            simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt, NameSet.inrElt,
              dif_neg hn]
            rfl
          show LinkGraph.liftE1 (E₀ := A₀.E ⊕ A₁.E) (tensor B₀ B₁ hJ hK).toLink
              ((tensor B₀ B₁ hJ hK).link (.inl (NameSet.inrElt (h := hJ) y))) = _
          rw [hy]
          exact kB1 _
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        by_cases h0 : x.val ∈ I₀.names.names
        · have hl : (tensor (comp B₀ A₀) (comp B₁ A₁) hI hK).link (.inl x)
              = LinkGraph.liftTL (E₁ := A₁.E ⊕ B₁.E) (hY := hK)
                  (LinkGraph.liftE0 B₀.toLink (A₀.link (.inl ⟨x.val, h0⟩))) := by
            simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt, dif_pos h0]; rfl
          have hr : (tensor A₀ A₁ hI hJ).link (.inl x)
              = LinkGraph.liftTL (E₁ := A₁.E) (hY := hJ) (A₀.link (.inl ⟨x.val, h0⟩)) := by
            simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt, dif_pos h0]; rfl
          show LinkGraph.liftE0 (tensor B₀ B₁ hJ hK).toLink ((tensor A₀ A₁ hI hJ).link (.inl x)) = _
          rw [hr, hl]
          exact k0 _
        · have hl : (tensor (comp B₀ A₀) (comp B₁ A₁) hI hK).link (.inl x)
              = LinkGraph.liftTR (E₀ := A₀.E ⊕ B₀.E) (hY := hK)
                  (LinkGraph.liftE0 B₁.toLink
                    (A₁.link (.inl ⟨x.val, (List.mem_append.mp x.property).resolve_left h0⟩))) := by
            simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt, dif_neg h0]; rfl
          have hr : (tensor A₀ A₁ hI hJ).link (.inl x)
              = LinkGraph.liftTR (E₀ := A₀.E) (hY := hJ)
                  (A₁.link (.inl ⟨x.val, (List.mem_append.mp x.property).resolve_left h0⟩)) := by
            simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt, dif_neg h0]; rfl
          show LinkGraph.liftE0 (tensor B₀ B₁ hJ hK).toLink ((tensor A₀ A₁ hI hJ).link (.inl x)) = _
          rw [hr, hl]
          exact k1 _
    | port v w hvw i j hij =>
        subst hvw
        rcases v with (a | b) | (a | b)
        · have hij' : i = j := Fin.ext hij
          subst hij'
          exact k0 _
        · have hij' : i = j := Fin.ext hij
          subst hij'
          exact kB0 _
        · have hij' : i = j := Fin.ext hij
          subst hij'
          exact k1 _
        · have hij' : i = j := Fin.ext hij
          subst hij'
          exact kB1 _

end Bg

/-! ## Symmetries (S1–S4)

`γ_{I,J} : I⊗J → J⊗I` has no nodes and no edges: it is pure wiring.  The
place half swaps the two blocks of sites; the link half re-routes each
name to the other side of the union. -/

namespace PlaceGraph

/-- The place-graph symmetry `γ_{m,n} : m+n → n+m`.  A site in the left
    block becomes a root in the right block, and vice versa. -/
def symSwap (m n : Nat) : Fin (m + n) → Fin (n + m) :=
  Fin.addCases (motive := fun _ => Fin (n + m))
    (fun i => Fin.natAdd n i) (fun j => Fin.castAdd m j)

/-- **Swapping twice is the identity** — the content of (S2), before any
    bigraph is built around it. -/
theorem symSwap_symSwap (m n : Nat) (s : Fin (m + n)) :
    symSwap n m (symSwap m n s) = s := by
  induction s using Fin.addCases with
  | left i => simp [symSwap]
  | right j => simp [symSwap]

/-- `γ_{m,n}` as a place graph: no nodes, sites mapped to roots. -/
def symmetry (S : Sig Ctrl) (m n : Nat) : PlaceGraph S (m + n) (n + m) where
  V := Empty
  fin := PlaceGraph.emptyFin
  ctrl := fun v => v.elim
  prnt := fun w => match w with
    | .inl s => .inr (symSwap m n s)
    | .inr v => v.elim
  acyclic := fun v => v.elim
  atomic_childless := by intro v; exact v.elim

/-! ### Swapping the two factors of a tensor

(S3) says `γ` is natural: swapping and then acting is the same as acting
and then swapping.  Both halves of the bigraph need the same three pieces
— a swap on nodes, one on sites and one on roots — so they are named
once here and used twice. -/

/-- The swap on a sum. -/
def sumSwap {A B : Type} : A ⊕ B → B ⊕ A
  | .inl a => .inr a
  | .inr b => .inl b

theorem sumSwap_sumSwap {A B : Type} (x : A ⊕ B) : sumSwap (sumSwap x) = x := by
  cases x <;> rfl

/-- `γ` on places. -/
def swapPlace (m₀ m₁ : Nat) {V₀ V₁ : Type} :
    Place (m₀ + m₁) (V₀ ⊕ V₁) → Place (m₁ + m₀) (V₁ ⊕ V₀)
  | .inl s => .inl (symSwap m₀ m₁ s)
  | .inr v => .inr (sumSwap v)

/-- `γ` on parents. -/
def swapParent (n₀ n₁ : Nat) {V₀ V₁ : Type} :
    Parent (V₀ ⊕ V₁) (n₀ + n₁) → Parent (V₁ ⊕ V₀) (n₁ + n₀)
  | .inl v => .inl (sumSwap v)
  | .inr r => .inr (symSwap n₀ n₁ r)

/-- **The place tensor is natural in the swap.**  This is the whole place
    content of (S3): it does not matter whether the two forests are put
    side by side and then exchanged, or exchanged and then put side by
    side. -/
theorem tensorPrnt_swap {m₀ n₀ m₁ n₁ : Nat}
    (A₀ : PlaceGraph S m₀ n₀) (A₁ : PlaceGraph S m₁ n₁)
    (w : Place (m₀ + m₁) (A₀.V ⊕ A₁.V)) :
    tensorPrnt A₁ A₀ (swapPlace m₀ m₁ w) = swapParent n₀ n₁ (tensorPrnt A₀ A₁ w) := by
  cases w with
  | inl s =>
      induction s using Fin.addCases with
      | left s₀ =>
          simp only [swapPlace, symSwap, Fin.addCases_left, tensorPrnt,
            Fin.addCases_right]
          cases hA : A₀.prnt (.inl s₀) with
          | inl _ => rfl
          | inr _ => simp [liftT0, liftT1, swapParent, symSwap, Fin.addCases_left]
      | right s₁ =>
          simp only [swapPlace, symSwap, Fin.addCases_right, tensorPrnt,
            Fin.addCases_left]
          cases hA : A₁.prnt (.inl s₁) with
          | inl _ => rfl
          | inr _ => simp [liftT0, liftT1, swapParent, symSwap, Fin.addCases_right]
  | inr v =>
      cases v with
      | inl v₀ =>
          simp only [swapPlace, sumSwap, tensorPrnt]
          cases hA : A₀.prnt (.inr v₀) with
          | inl _ => rfl
          | inr _ => simp [liftT0, liftT1, swapParent, symSwap, Fin.addCases_left]
      | inr v₁ =>
          simp only [swapPlace, sumSwap, tensorPrnt]
          cases hA : A₁.prnt (.inr v₁) with
          | inl _ => rfl
          | inr _ => simp [liftT0, liftT1, swapParent, symSwap, Fin.addCases_right]

end PlaceGraph

namespace LinkGraph

variable {Ctrl Name : Type} {S : Sig Ctrl}

/-- `γ` on the link layer: every name crosses to the other side of the
    union, and nothing else happens. -/
def symmetry [DecidableEq Name] (S : Sig Ctrl) (X Y : NameSet Name)
    (hXY : NameSet.Disjoint X Y) (hYX : NameSet.Disjoint Y X) :
    LinkGraph S (NameSet.dunion X Y hXY) (NameSet.dunion Y X hYX) where
  V := Empty
  E := Empty
  finV := PlaceGraph.emptyFin
  finE := PlaceGraph.emptyFin
  ctrl := fun v => v.elim
  link := fun
    | .inl a =>
        .inr (NameSet.elimElt (h := hXY)
                (fun x => NameSet.inrElt (h := hYX) x)
                (fun y => NameSet.inlElt (h := hYX) y) a)
    | .inr ⟨v, _⟩ => v.elim

/-- `γ` on the names of a disjoint union: every name crosses. -/
def swapPoint [DecidableEq Name] {X₀ X₁ : NameSet Name}
    (hX : NameSet.Disjoint X₀ X₁) (hX' : NameSet.Disjoint X₁ X₀) :
    (NameSet.dunion X₀ X₁ hX).Elt → (NameSet.dunion X₁ X₀ hX').Elt :=
  NameSet.elimElt (h := hX)
    (fun x => NameSet.inrElt (h := hX') x) (fun y => NameSet.inlElt (h := hX') y)

/-- `γ` on links: edges swap sides, outer names cross. -/
def swapLink [DecidableEq Name] {E₀ E₁ : Type} {Y₀ Y₁ : NameSet Name}
    (hY : NameSet.Disjoint Y₀ Y₁) (hY' : NameSet.Disjoint Y₁ Y₀) :
    (E₀ ⊕ E₁) ⊕ (NameSet.dunion Y₀ Y₁ hY).Elt →
      (E₁ ⊕ E₀) ⊕ (NameSet.dunion Y₁ Y₀ hY').Elt
  | .inl e => .inl (PlaceGraph.sumSwap e)
  | .inr y => .inr (swapPoint hY hY' y)

/-- A result of the LEFT factor, lifted into the swapped tensor. -/
theorem liftTR_swap [DecidableEq Name] {E₀ E₁ : Type} {Y₀ Y₁ : NameSet Name}
    (hY : NameSet.Disjoint Y₀ Y₁) (hY' : NameSet.Disjoint Y₁ Y₀)
    (r : E₀ ⊕ Y₀.Elt) :
    liftTR (E₀ := E₁) (E₁ := E₀) (hY := hY') r
      = swapLink hY hY' (liftTL (E₀ := E₀) (E₁ := E₁) (hY := hY) r) := by
  cases r with
  | inl _ => rfl
  | inr y =>
      have hy : y.val ∈ Y₀.names := y.property
      simp only [liftTL, liftTR, swapLink, swapPoint, NameSet.elimElt,
        NameSet.inlElt, NameSet.inrElt, dif_pos hy]

/-- …and of the RIGHT factor. -/
theorem liftTL_swap [DecidableEq Name] {E₀ E₁ : Type} {Y₀ Y₁ : NameSet Name}
    (hY : NameSet.Disjoint Y₀ Y₁) (hY' : NameSet.Disjoint Y₁ Y₀)
    (r : E₁ ⊕ Y₁.Elt) :
    liftTL (E₀ := E₁) (E₁ := E₀) (hY := hY') r
      = swapLink hY hY' (liftTR (E₀ := E₀) (E₁ := E₁) (hY := hY) r) := by
  cases r with
  | inl _ => rfl
  | inr y =>
      have hy : y.val ∉ Y₀.names := fun h => hY' y.val y.property h
      simp only [liftTL, liftTR, swapLink, swapPoint, NameSet.elimElt,
        NameSet.inlElt, NameSet.inrElt, dif_neg hy]

/-- **The link tensor is natural in the swap**, on the inner names. -/
theorem tensorLink_swap_name [DecidableEq Name] {X₀ Y₀ X₁ Y₁ : NameSet Name}
    (A₀ : LinkGraph S X₀ Y₀) (A₁ : LinkGraph S X₁ Y₁)
    (hX : NameSet.Disjoint X₀ X₁) (hX' : NameSet.Disjoint X₁ X₀)
    (hY : NameSet.Disjoint Y₀ Y₁) (hY' : NameSet.Disjoint Y₁ Y₀)
    (x : (NameSet.dunion X₀ X₁ hX).Elt) :
    (tensor A₁ A₀ hX' hY').link (.inl (swapPoint hX hX' x))
      = swapLink hY hY' ((tensor A₀ A₁ hX hY).link (.inl x)) := by
  by_cases hx : x.val ∈ X₀.names
  · have hx' : x.val ∉ X₁.names := hX x.val hx
    simp only [tensor, swapPoint, NameSet.elimElt, NameSet.inrElt, dif_pos hx,
      dif_neg hx']
    exact liftTR_swap hY hY' _
  · have hx' : x.val ∈ X₁.names := (List.mem_append.mp x.property).resolve_left hx
    simp only [tensor, swapPoint, NameSet.elimElt, NameSet.inlElt, dif_neg hx,
      dif_pos hx']
    exact liftTL_swap hY hY' _

end LinkGraph

namespace Bg

variable {Ctrl Name : Type} {S : Sig Ctrl}

/-- `γ_{I,J} : I⊗J → J⊗I` (Def 9.3 / Milner p.31). -/
def symmetry [DecidableEq Name] (S : Sig Ctrl) (I J : Iface Name)
    (hIJ : NameSet.Disjoint I.names J.names) (hJI : NameSet.Disjoint J.names I.names) :
    Bg S (I.tensor J hIJ) (J.tensor I hJI) where
  V := Empty
  E := Empty
  finV := PlaceGraph.emptyFin
  finE := PlaceGraph.emptyFin
  ctrl := fun v => v.elim
  prnt := (PlaceGraph.symmetry S I.width J.width).prnt
  link := (LinkGraph.symmetry S I.names J.names hIJ hJI).link
  acyclic := fun v => v.elim
  atomic_childless := by intro v; exact v.elim

/-- **(S2)** — `γ_{J,I} ◦ γ_{I,J} = id_{I⊗J}`.

    No interface isomorphism is needed here: both sides live at
    `I⊗J → I⊗J` already.  (S1) and (S4) are not so lucky. -/
def symmetry_symmetry [DecidableEq Name] (I J : Iface Name)
    (hIJ : NameSet.Disjoint I.names J.names) (hJI : NameSet.Disjoint J.names I.names) :
    comp (symmetry S J I hJI hIJ) (symmetry S I J hIJ hJI) ≏ id' S (I.tensor J hIJ) where
  nodeTo := Sum.elim Empty.elim Empty.elim
  nodeFrom := Empty.elim
  edgeTo := Sum.elim Empty.elim Empty.elim
  edgeFrom := Empty.elim
  node_left := by intro v; cases v with | inl e => exact e.elim | inr e => exact e.elim
  node_right := by intro v; exact v.elim
  edge_left := by intro e; cases e with | inl e => exact e.elim | inr e => exact e.elim
  edge_right := by intro e; exact e.elim
  ctrl_eq := by intro v; cases v with | inl e => exact e.elim | inr e => exact e.elim
  prnt_eq := by
    intro w
    cases w with
    | inl s =>
        simp only [comp, id', symmetry, toPlace, PlaceGraph.compPrnt,
          PlaceGraph.liftL, PlaceGraph.liftR, PlaceGraph.symmetry,
          PlaceGraph.id', PlaceGraph.mapPlace, PlaceGraph.mapParent]
        exact congrArg Sum.inr (PlaceGraph.symSwap_symSwap _ _ s).symm
    | inr v => cases v with | inl e => exact e.elim | inr e => exact e.elim
  link_eq := by
    intro p q hpq
    cases hpq with
    | name a _ hx =>
        subst hx
        -- the place half was symSwap_symSwap; this is its link counterpart
        simp only [comp, id', symmetry, toLink, mapLink,
          LinkGraph.comp, LinkGraph.liftE0, LinkGraph.liftE1,
          LinkGraph.symmetry, LinkGraph.id']
        exact congrArg Sum.inr (NameSet.elimElt_swap_swap hIJ hJI a).symm
    | port v _ _ _ _ _ => cases v with | inl e => exact e.elim | inr e => exact e.elim

/-! ## Heterogeneous support equivalence

**Breaking the interface-normalisation obstacle.**

M1, M2, S1 and S4 all compare bigraphs whose interfaces are propositionally
but not definitionally equal — `ε ⊗ I = ⟨0+m, []++X⟩` against `⟨m, X⟩`, and
so on.  A transport along an interface equality can state them but not
prove them, because a `▸` on a structure does not compute.

The resolution is to stop insisting the interfaces be EQUAL.  Milner's own
notion of bigraph isomorphism allows the interfaces to be isomorphic, and
an interface isomorphism is cheap here: widths are related by `Fin.cast`,
which preserves `.val` definitionally, and names by rebuilding the subtype.
Neither is a transport of a structure, so both compute.

`SupportEquiv` is then the special case where both interface isomorphisms
are the identity, which is why C2, C3 and S2 did not need this. -/

/-- An isomorphism of interfaces: a bijection of sites and a bijection of
    names. -/
structure IfaceIso (I I' : Iface Name) where
  siteTo    : Fin I.width → Fin I'.width
  siteFrom  : Fin I'.width → Fin I.width
  site_left  : ∀ s, siteFrom (siteTo s) = s
  site_right : ∀ s, siteTo (siteFrom s) = s
  nameTo    : I.names.Elt → I'.names.Elt
  nameFrom  : I'.names.Elt → I.names.Elt
  name_left  : ∀ x, nameFrom (nameTo x) = x
  name_right : ∀ x, nameTo (nameFrom x) = x

namespace IfaceIso

/-- Every interface is isomorphic to itself. -/
def refl (I : Iface Name) : IfaceIso I I where
  siteTo := id ; siteFrom := id
  site_left := fun _ => rfl ; site_right := fun _ => rfl
  nameTo := id ; nameFrom := id
  name_left := fun _ => rfl ; name_right := fun _ => rfl

/-- `ε ⊗ I ≅ I`.  The sites move by `Fin.cast` (widths `0+m` and `m`), and
    the NAMES need no map at all — `[] ++ X` reduces to `X`, so the two
    `.Elt` types are definitionally equal.  Exactly half of the obstacle,
    for free. -/
def originTensor (I : Iface Name) (h : NameSet.Disjoint Iface.origin.names I.names) :
    IfaceIso (Iface.tensor Iface.origin I h) I where
  siteTo := Fin.cast (Nat.zero_add I.width)
  siteFrom := Fin.cast (Nat.zero_add I.width).symm
  site_left := fun _ => Fin.ext rfl
  site_right := fun _ => Fin.ext rfl
  nameTo := id
  nameFrom := id
  name_left := fun _ => rfl
  name_right := fun _ => rfl

/-- `I ⊗ ε ≅ I`.  The other half of the obstacle, the other way round: the
    WIDTHS need no map (`m+0` reduces to `m`) and the names do. -/
def tensorOrigin (I : Iface Name) (h : NameSet.Disjoint I.names Iface.origin.names) :
    IfaceIso (Iface.tensor I Iface.origin h) I where
  siteTo := id
  siteFrom := id
  site_left := fun _ => rfl
  site_right := fun _ => rfl
  nameTo := fun a => ⟨a.val, by
    have hp := a.property
    simp only [Iface.tensor, NameSet.dunion, Iface.origin, NameSet.empty,
      List.append_nil] at hp
    exact hp⟩
  nameFrom := fun a => ⟨a.val, List.mem_append_left _ a.property⟩
  name_left := fun _ => rfl
  name_right := fun _ => rfl

/-- `(I₀⊗I₁)⊗I₂ ≅ I₀⊗(I₁⊗I₂)`.  Here BOTH halves need a map: `Nat.add` is
    not associative definitionally and neither is `List.append`.  But both
    maps are still cheap — `Fin.cast` preserves `.val`, and the name map
    rebuilds the subtype over `List.append_assoc` — so neither is a
    transport of a structure. -/
def tensorAssoc (I₀ I₁ I₂ : Iface Name)
    (h01 : NameSet.Disjoint I₀.names I₁.names)
    (h02 : NameSet.Disjoint I₀.names I₂.names)
    (h12 : NameSet.Disjoint I₁.names I₂.names) :
    IfaceIso
      (Iface.tensor (Iface.tensor I₀ I₁ h01) I₂
        (NameSet.dunion_disjoint_left h01 h02 h12))
      (Iface.tensor I₀ (Iface.tensor I₁ I₂ h12)
        (NameSet.disjoint_dunion_right h01 h02 h12)) where
  siteTo := Fin.cast (Nat.add_assoc I₀.width I₁.width I₂.width)
  siteFrom := Fin.cast (Nat.add_assoc I₀.width I₁.width I₂.width).symm
  site_left := fun _ => Fin.ext rfl
  site_right := fun _ => Fin.ext rfl
  nameTo := fun a => ⟨a.val, by
    have hp := a.property
    simp only [Iface.tensor, NameSet.dunion, List.append_assoc] at hp ⊢
    exact hp⟩
  nameFrom := fun a => ⟨a.val, by
    have hp := a.property
    simp only [Iface.tensor, NameSet.dunion, List.append_assoc] at hp ⊢
    exact hp⟩
  name_left := fun _ => Subtype.ext rfl
  name_right := fun _ => Subtype.ext rfl

end IfaceIso

/-- A place, transported along an interface isomorphism and a node map. -/
def mapPlaceI {I I' : Iface Name} {V W : Type} (ι : IfaceIso I I') (f : V → W) :
    Place I.width V → Place I'.width W
  | .inl s => .inl (ι.siteTo s)
  | .inr v => .inr (f v)

/-- A parent, likewise. -/
def mapParentI {J J' : Iface Name} {V W : Type} (κ : IfaceIso J J') (f : V → W) :
    Parent V J.width → Parent W J'.width
  | .inl v => .inl (f v)
  | .inr r => .inr (κ.siteTo r)

/-- A link, likewise — the outer names move by the interface isomorphism. -/
def mapLinkI {J J' : Iface Name} {E F : Type} (κ : IfaceIso J J') (g : E → F) :
    E ⊕ J.names.Elt → F ⊕ J'.names.Elt
  | .inl e => .inl (g e)
  | .inr y => .inr (κ.nameTo y)

/-- Points correspond, across an interface isomorphism. -/
inductive SamePointI {I I' : Iface Name} {G : Bg S I J} {H : Bg S I' J'}
    (ι : IfaceIso I I') (f : G.V → H.V) :
    (I.names.Elt ⊕ Port S G.V G.ctrl) → (I'.names.Elt ⊕ Port S H.V H.ctrl) → Prop where
  | name (x : I.names.Elt) (x' : I'.names.Elt) (hx : ι.nameTo x = x') :
      SamePointI ι f (.inl x) (.inl x')
  | port (v : G.V) (w : H.V) (hvw : f v = w)
      (i : Fin (S.ar (G.ctrl v))) (j : Fin (S.ar (H.ctrl w)))
      (hij : i.val = j.val) : SamePointI ι f (.inr ⟨v, i⟩) (.inr ⟨w, j⟩)

/-- **Support equivalence across isomorphic interfaces.**  The general
    form; `SupportEquiv` is this with both interface isomorphisms the
    identity. -/
structure SupportEquivI {I J I' J' : Iface Name}
    (ι : IfaceIso I I') (κ : IfaceIso J J') (G : Bg S I J) (H : Bg S I' J') where
  nodeTo     : G.V → H.V
  nodeFrom   : H.V → G.V
  edgeTo     : G.E → H.E
  edgeFrom   : H.E → G.E
  node_left  : ∀ v, nodeFrom (nodeTo v) = v
  node_right : ∀ v, nodeTo (nodeFrom v) = v
  edge_left  : ∀ e, edgeFrom (edgeTo e) = e
  edge_right : ∀ e, edgeTo (edgeFrom e) = e
  ctrl_eq    : ∀ v, H.ctrl (nodeTo v) = G.ctrl v
  prnt_eq    : ∀ w, H.prnt (mapPlaceI ι nodeTo w) = mapParentI κ nodeTo (G.prnt w)
  link_eq    : ∀ p q, SamePointI ι nodeTo p q → H.link q = mapLinkI κ edgeTo (G.link p)

/-! ### (M2) — the unit laws for the tensor

Two small lemmas do all the work, and they say the same thing twice, once
for places and once for links: **tensoring with the origin on the left is
undone by the interface isomorphism.**  Everything else in `tensorIdLeft`
is case analysis. -/

/-- `mapParentI` across `ε ⊗ J ≅ J` inverts `liftT1`. -/
theorem mapParentI_liftT1_origin [DecidableEq Name] {J : Iface Name} {V : Type}
    (g : Empty ⊕ V → V) (hg : ∀ v, g (.inr v) = v) (r : Parent V J.width) :
    mapParentI (IfaceIso.originTensor J (Iface.origin_disjoint J)) g
      (PlaceGraph.liftT1 (V₀ := Empty) Iface.origin.width r) = r := by
  cases r with
  | inl v => exact congrArg Sum.inl (hg v)
  | inr q => exact congrArg Sum.inr (Fin.ext (Nat.zero_add _))

/-- `mapLinkI` across `ε ⊗ J ≅ J` inverts `liftTR`. -/
theorem mapLinkI_liftTR_origin [DecidableEq Name] {J : Iface Name} {E : Type}
    (g : Empty ⊕ E → E) (hg : ∀ e, g (.inr e) = e) (r : E ⊕ J.names.Elt) :
    mapLinkI (IfaceIso.originTensor J (Iface.origin_disjoint J)) g
      (LinkGraph.liftTR (E₀ := Empty) (hY := Iface.origin_disjoint J) r) = r := by
  cases r with
  | inl e => exact congrArg Sum.inl (hg e)
  | inr y => exact congrArg Sum.inr (Subtype.ext rfl)

/-- **(M2), left** — `id_ε ⊗ f ≅ f`.

    Stated across the interface isomorphism `ε ⊗ I ≅ I`, which is what
    makes it stateable at all.  Note where the work sits: the NAMES need no
    map, because `[] ++ X` reduces, and the SITES do, because `0 + m` does
    not — `Nat.add` recurses on its second argument.  That asymmetry is the
    whole of the obstacle BiCoq reports, and `IfaceIso` is the price of
    clearing it. -/
def tensorIdLeft [DecidableEq Name] {I J : Iface Name} (f : Bg S I J) :
    SupportEquivI
      (IfaceIso.originTensor I (Iface.origin_disjoint I))
      (IfaceIso.originTensor J (Iface.origin_disjoint J))
      (tensor (id' S Iface.origin) f (Iface.origin_disjoint I) (Iface.origin_disjoint J))
      f where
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
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left i => exact i.elim0
        | right s₁ =>
            have hs : (IfaceIso.originTensor I (Iface.origin_disjoint I)).siteTo
                (Fin.natAdd Iface.origin.width s₁) = s₁ := Fin.ext (Nat.zero_add _)
            simp only [mapPlaceI, hs, tensor, toPlace, PlaceGraph.tensorPrnt,
              Fin.addCases_right]
            exact (mapParentI_liftT1_origin _ (fun _ => rfl) _).symm
    | inr v =>
        cases v with
        | inl e => exact e.elim
        | inr v₁ => exact (mapParentI_liftT1_origin _ (fun _ => rfl) _).symm
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt,
          IfaceIso.originTensor, id', Iface.origin, NameSet.empty,
          List.not_mem_nil, dif_neg, id_eq]
        exact (mapLinkI_liftTR_origin _ (fun _ => rfl) _).symm
    | port v w hvw i j hij =>
        cases v with
        | inl e => exact e.elim
        | inr v₁ =>
            subst hvw
            have hij' : i = j := Fin.ext hij
            subst hij'
            exact (mapLinkI_liftTR_origin _ (fun _ => rfl) _).symm

/-- `mapParentI` across `J ⊗ ε ≅ J` inverts `liftT0`. -/
theorem mapParentI_liftT0_origin [DecidableEq Name] {J : Iface Name} {V : Type}
    (g : V ⊕ Empty → V) (hg : ∀ v, g (.inl v) = v) (r : Parent V J.width) :
    mapParentI (IfaceIso.tensorOrigin J (Iface.disjoint_origin J)) g
      (PlaceGraph.liftT0 (V₁ := Empty) Iface.origin.width r) = r := by
  cases r with
  | inl v => exact congrArg Sum.inl (hg v)
  | inr q => exact congrArg Sum.inr (Fin.ext rfl)

/-- `mapLinkI` across `J ⊗ ε ≅ J` inverts `liftTL`. -/
theorem mapLinkI_liftTL_origin [DecidableEq Name] {J : Iface Name} {E : Type}
    (g : E ⊕ Empty → E) (hg : ∀ e, g (.inl e) = e) (r : E ⊕ J.names.Elt) :
    mapLinkI (IfaceIso.tensorOrigin J (Iface.disjoint_origin J)) g
      (LinkGraph.liftTL (E₁ := Empty) (hY := Iface.disjoint_origin J) r) = r := by
  cases r with
  | inl e => exact congrArg Sum.inl (hg e)
  | inr y => exact congrArg Sum.inr (Subtype.ext rfl)

/-- **(M2), right** — `f ⊗ id_ε ≅ f`.

    The mirror image, and the asymmetry is visible in the proof: here the
    SITES need no map (`m + 0` reduces) and the NAMES do (`X ++ []` does
    not).  The extra cost is a `dif_pos`: the tensor's inner face has to be
    told that a name of `X ⨄ ∅` came from `X`, which on the left was
    decided by reduction. -/
def tensorIdRight [DecidableEq Name] {I J : Iface Name} (f : Bg S I J) :
    SupportEquivI
      (IfaceIso.tensorOrigin I (Iface.disjoint_origin I))
      (IfaceIso.tensorOrigin J (Iface.disjoint_origin J))
      (tensor f (id' S Iface.origin) (Iface.disjoint_origin I) (Iface.disjoint_origin J))
      f where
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
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left s₀ =>
            simp only [mapPlaceI, IfaceIso.tensorOrigin, id_eq, tensor, toPlace,
              PlaceGraph.tensorPrnt, Fin.addCases_left]
            exact (mapParentI_liftT0_origin _ (fun _ => rfl) _).symm
        | right i => exact i.elim0
    | inr v =>
        cases v with
        | inl v₀ => exact (mapParentI_liftT0_origin _ (fun _ => rfl) _).symm
        | inr e => exact e.elim
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        have hx : x.val ∈ I.names.names := by
          have hp := x.property
          simp only [Iface.tensor, NameSet.dunion, Iface.origin, NameSet.empty,
            List.append_nil] at hp
          exact hp
        simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt, dif_pos hx]
        exact (mapLinkI_liftTL_origin _ (fun _ => rfl) _).symm
    | port v w hvw i j hij =>
        cases v with
        | inl v₀ =>
            subst hvw
            have hij' : i = j := Fin.ext hij
            subst hij'
            exact (mapLinkI_liftTL_origin _ (fun _ => rfl) _).symm
        | inr e => exact e.elim

/-! ### (M1) — associativity of the tensor

Six lemmas, three for places and three for links, one per factor.  Each
says: **re-bracketing the tensor and then transporting along the interface
isomorphism is the same as lifting into the other bracketing.**  Only one
of the six needs an arithmetic fact (`Nat.add_assoc`, for a root of the
third factor); the rest are `Fin.ext rfl` or `Subtype.ext rfl`, because
`Fin.cast`, `Fin.castAdd`, `Fin.natAdd`, `inlElt` and `inrElt` are all
structure instances on `.val`. -/

variable {J₀ J₁ J₂ : Iface Name}

/-- A parent in the FIRST factor. -/
theorem mapParentI_assoc_l {V₀ V₁ V₂ : Type}
    (h01 : NameSet.Disjoint J₀.names J₁.names)
    (h02 : NameSet.Disjoint J₀.names J₂.names)
    (h12 : NameSet.Disjoint J₁.names J₂.names)
    (r : Parent V₀ J₀.width) :
    mapParentI (IfaceIso.tensorAssoc J₀ J₁ J₂ h01 h02 h12)
        (PlaceGraph.sumAssoc (A := V₀) (B := V₁) (C := V₂))
        (PlaceGraph.liftT0 (V₀ := V₀ ⊕ V₁) (V₁ := V₂) J₂.width
          (PlaceGraph.liftT0 (V₀ := V₀) (V₁ := V₁) J₁.width r))
      = PlaceGraph.liftT0 (V₀ := V₀) (V₁ := V₁ ⊕ V₂) (J₁.width + J₂.width) r := by
  cases r with
  | inl _ => rfl
  | inr _ => exact congrArg Sum.inr (Fin.ext rfl)

/-- A parent in the MIDDLE factor — the one that changes bracket. -/
theorem mapParentI_assoc_m {V₀ V₁ V₂ : Type}
    (h01 : NameSet.Disjoint J₀.names J₁.names)
    (h02 : NameSet.Disjoint J₀.names J₂.names)
    (h12 : NameSet.Disjoint J₁.names J₂.names)
    (r : Parent V₁ J₁.width) :
    mapParentI (IfaceIso.tensorAssoc J₀ J₁ J₂ h01 h02 h12)
        (PlaceGraph.sumAssoc (A := V₀) (B := V₁) (C := V₂))
        (PlaceGraph.liftT0 (V₀ := V₀ ⊕ V₁) (V₁ := V₂) J₂.width
          (PlaceGraph.liftT1 (V₀ := V₀) (V₁ := V₁) J₀.width r))
      = PlaceGraph.liftT1 (V₀ := V₀) (V₁ := V₁ ⊕ V₂) J₀.width
          (PlaceGraph.liftT0 (V₀ := V₁) (V₁ := V₂) J₂.width r) := by
  cases r with
  | inl _ => rfl
  | inr _ => exact congrArg Sum.inr (Fin.ext rfl)

/-- A parent in the THIRD factor.  **The one place arithmetic is needed**:
    a root of the third factor sits at `(n₀+n₁)+r` on the left and at
    `n₀+(n₁+r)` on the right. -/
theorem mapParentI_assoc_r {V₀ V₁ V₂ : Type}
    (h01 : NameSet.Disjoint J₀.names J₁.names)
    (h02 : NameSet.Disjoint J₀.names J₂.names)
    (h12 : NameSet.Disjoint J₁.names J₂.names)
    (r : Parent V₂ J₂.width) :
    mapParentI (IfaceIso.tensorAssoc J₀ J₁ J₂ h01 h02 h12)
        (PlaceGraph.sumAssoc (A := V₀) (B := V₁) (C := V₂))
        (PlaceGraph.liftT1 (V₀ := V₀ ⊕ V₁) (V₁ := V₂) (J₀.width + J₁.width) r)
      = PlaceGraph.liftT1 (V₀ := V₀) (V₁ := V₁ ⊕ V₂) J₀.width
          (PlaceGraph.liftT1 (V₀ := V₁) (V₁ := V₂) J₁.width r) := by
  cases r with
  | inl _ => rfl
  | inr _ => exact congrArg Sum.inr (Fin.ext (Nat.add_assoc _ _ _))

/-- A link in the FIRST factor. -/
theorem mapLinkI_assoc_l [DecidableEq Name] {E₀ E₁ E₂ : Type}
    (h01 : NameSet.Disjoint J₀.names J₁.names)
    (h02 : NameSet.Disjoint J₀.names J₂.names)
    (h12 : NameSet.Disjoint J₁.names J₂.names)
    (r : E₀ ⊕ J₀.names.Elt) :
    mapLinkI (IfaceIso.tensorAssoc J₀ J₁ J₂ h01 h02 h12)
        (PlaceGraph.sumAssoc (A := E₀) (B := E₁) (C := E₂))
        (LinkGraph.liftTL (E₀ := E₀ ⊕ E₁) (E₁ := E₂)
          (hY := NameSet.dunion_disjoint_left h01 h02 h12)
          (LinkGraph.liftTL (E₀ := E₀) (E₁ := E₁) (hY := h01) r))
      = LinkGraph.liftTL (E₀ := E₀) (E₁ := E₁ ⊕ E₂)
          (hY := NameSet.disjoint_dunion_right h01 h02 h12) r := by
  cases r with
  | inl _ => rfl
  | inr _ => exact congrArg Sum.inr (Subtype.ext rfl)

/-- A link in the MIDDLE factor. -/
theorem mapLinkI_assoc_m [DecidableEq Name] {E₀ E₁ E₂ : Type}
    (h01 : NameSet.Disjoint J₀.names J₁.names)
    (h02 : NameSet.Disjoint J₀.names J₂.names)
    (h12 : NameSet.Disjoint J₁.names J₂.names)
    (r : E₁ ⊕ J₁.names.Elt) :
    mapLinkI (IfaceIso.tensorAssoc J₀ J₁ J₂ h01 h02 h12)
        (PlaceGraph.sumAssoc (A := E₀) (B := E₁) (C := E₂))
        (LinkGraph.liftTL (E₀ := E₀ ⊕ E₁) (E₁ := E₂)
          (hY := NameSet.dunion_disjoint_left h01 h02 h12)
          (LinkGraph.liftTR (E₀ := E₀) (E₁ := E₁) (hY := h01) r))
      = LinkGraph.liftTR (E₀ := E₀) (E₁ := E₁ ⊕ E₂)
          (hY := NameSet.disjoint_dunion_right h01 h02 h12)
          (LinkGraph.liftTL (E₀ := E₁) (E₁ := E₂) (hY := h12) r) := by
  cases r with
  | inl _ => rfl
  | inr _ => exact congrArg Sum.inr (Subtype.ext rfl)

/-- A link in the THIRD factor. -/
theorem mapLinkI_assoc_r [DecidableEq Name] {E₀ E₁ E₂ : Type}
    (h01 : NameSet.Disjoint J₀.names J₁.names)
    (h02 : NameSet.Disjoint J₀.names J₂.names)
    (h12 : NameSet.Disjoint J₁.names J₂.names)
    (r : E₂ ⊕ J₂.names.Elt) :
    mapLinkI (IfaceIso.tensorAssoc J₀ J₁ J₂ h01 h02 h12)
        (PlaceGraph.sumAssoc (A := E₀) (B := E₁) (C := E₂))
        (LinkGraph.liftTR (E₀ := E₀ ⊕ E₁) (E₁ := E₂)
          (hY := NameSet.dunion_disjoint_left h01 h02 h12) r)
      = LinkGraph.liftTR (E₀ := E₀) (E₁ := E₁ ⊕ E₂)
          (hY := NameSet.disjoint_dunion_right h01 h02 h12)
          (LinkGraph.liftTR (E₀ := E₁) (E₁ := E₂) (hY := h12) r) := by
  cases r with
  | inl _ => rfl
  | inr _ => exact congrArg Sum.inr (Subtype.ext rfl)

/-- **(M1)** — `(f ⊗ g) ⊗ k ≅ f ⊗ (g ⊗ k)`.

    Stated across `(I₀⊗I₁)⊗I₂ ≅ I₀⊗(I₁⊗I₂)` on both faces, for the same
    reason (M2) needed an interface isomorphism: neither `Nat.add` nor
    `List.append` is associative definitionally.

    The hypotheses are the three PAIRWISE disjointness proofs, not the two
    nested ones.  That is the honest statement: the two sides of the law
    are built from different nestings of the same three facts, and asking
    for the nestings would beg the question. -/
def tensorAssocEquiv [DecidableEq Name] {I₀ I₁ I₂ : Iface Name}
    (f : Bg S I₀ J₀) (g : Bg S I₁ J₁) (k : Bg S I₂ J₂)
    (a01 : NameSet.Disjoint I₀.names I₁.names)
    (a02 : NameSet.Disjoint I₀.names I₂.names)
    (a12 : NameSet.Disjoint I₁.names I₂.names)
    (b01 : NameSet.Disjoint J₀.names J₁.names)
    (b02 : NameSet.Disjoint J₀.names J₂.names)
    (b12 : NameSet.Disjoint J₁.names J₂.names) :
    SupportEquivI
      (IfaceIso.tensorAssoc I₀ I₁ I₂ a01 a02 a12)
      (IfaceIso.tensorAssoc J₀ J₁ J₂ b01 b02 b12)
      (tensor (tensor f g a01 b01) k
        (NameSet.dunion_disjoint_left a01 a02 a12)
        (NameSet.dunion_disjoint_left b01 b02 b12))
      (tensor f (tensor g k a12 b12)
        (NameSet.disjoint_dunion_right a01 a02 a12)
        (NameSet.disjoint_dunion_right b01 b02 b12)) where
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
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left s' =>
            induction s' using Fin.addCases with
            | left s₀ =>
                have hs : (IfaceIso.tensorAssoc I₀ I₁ I₂ a01 a02 a12).siteTo
                    (Fin.castAdd I₂.width (Fin.castAdd I₁.width s₀))
                    = Fin.castAdd (I₁.width + I₂.width) s₀ := Fin.ext rfl
                simp only [mapPlaceI, hs]
                simp only [tensor, toPlace, Iface.tensor, PlaceGraph.tensorPrnt,
                  Fin.addCases_left]
                exact (mapParentI_assoc_l b01 b02 b12 _).symm
            | right s₁ =>
                have hs : (IfaceIso.tensorAssoc I₀ I₁ I₂ a01 a02 a12).siteTo
                    (Fin.castAdd I₂.width (Fin.natAdd I₀.width s₁))
                    = Fin.natAdd I₀.width (Fin.castAdd I₂.width s₁) := Fin.ext rfl
                simp only [mapPlaceI, hs]
                simp only [tensor, toPlace, Iface.tensor, PlaceGraph.tensorPrnt,
                  Fin.addCases_left, Fin.addCases_right]
                exact (mapParentI_assoc_m b01 b02 b12 _).symm
        | right s₂ =>
            have hs : (IfaceIso.tensorAssoc I₀ I₁ I₂ a01 a02 a12).siteTo
                (Fin.natAdd (I₀.width + I₁.width) s₂)
                = Fin.natAdd I₀.width (Fin.natAdd I₁.width s₂) :=
              Fin.ext (Nat.add_assoc _ _ _)
            simp only [mapPlaceI, hs, tensor, toPlace, Iface.tensor, PlaceGraph.tensorPrnt,
              Fin.addCases_right]
            exact (mapParentI_assoc_r b01 b02 b12 _).symm
    | inr v =>
        cases v with
        | inl y =>
            cases y with
            | inl _ => exact (mapParentI_assoc_l b01 b02 b12 _).symm
            | inr _ => exact (mapParentI_assoc_m b01 b02 b12 _).symm
        | inr _ => exact (mapParentI_assoc_r b01 b02 b12 _).symm
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        by_cases h0 : x.val ∈ I₀.names.names
        · have h0' : x.val ∈ (NameSet.dunion I₀.names I₁.names a01).names :=
            List.mem_append_left _ h0
          simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt,
            Iface.tensor, IfaceIso.tensorAssoc, dif_pos h0, dif_pos h0']
          exact (mapLinkI_assoc_l b01 b02 b12 _).symm
        · by_cases h1 : x.val ∈ I₁.names.names
          · have h0' : x.val ∈ (NameSet.dunion I₀.names I₁.names a01).names :=
              List.mem_append_right _ h1
            simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt,
              Iface.tensor, IfaceIso.tensorAssoc, dif_neg h0, dif_pos h0', dif_pos h1]
            exact (mapLinkI_assoc_m b01 b02 b12 _).symm
          · have h0' : x.val ∉ (NameSet.dunion I₀.names I₁.names a01).names := by
              intro hm
              rcases List.mem_append.mp hm with h | h
              · exact h0 h
              · exact h1 h
            simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt,
              Iface.tensor, IfaceIso.tensorAssoc, dif_neg h0, dif_neg h0', dif_neg h1]
            exact (mapLinkI_assoc_r b01 b02 b12 _).symm
    | port v w hvw i j hij =>
        cases v with
        | inl y =>
            cases y with
            | inl v₀ =>
                subst hvw
                have hij' : i = j := Fin.ext hij
                subst hij'
                exact (mapLinkI_assoc_l b01 b02 b12 _).symm
            | inr v₁ =>
                subst hvw
                have hij' : i = j := Fin.ext hij
                subst hij'
                exact (mapLinkI_assoc_m b01 b02 b12 _).symm
        | inr v₂ =>
            subst hvw
            have hij' : i = j := Fin.ext hij
            subst hij'
            exact (mapLinkI_assoc_r b01 b02 b12 _).symm

/-! ### (S1) — the symmetry on a unit is the identity -/

/-- **(S1)** — `γ_{I,ε} ≅ id_I`.

    Both bigraphs are nodeless and edgeless, so the whole content is that
    the two *renumberings* agree: `γ` sends a site of `I⊗ε` to a root of
    `ε⊗I` by `symSwap`, and `id_I` sends it to the same-numbered root.  The
    two land at `0 + s` and `s`, which is once again `Nat.zero_add` and
    nothing else. -/
def symmetryOrigin [DecidableEq Name] (S : Sig Ctrl) (I : Iface Name) :
    SupportEquivI
      (IfaceIso.tensorOrigin I (Iface.disjoint_origin I))
      (IfaceIso.originTensor I (Iface.origin_disjoint I))
      (symmetry S I Iface.origin (Iface.disjoint_origin I) (Iface.origin_disjoint I))
      (id' S I) where
  nodeTo := id
  nodeFrom := id
  edgeTo := id
  edgeFrom := id
  node_left := fun _ => rfl
  node_right := fun _ => rfl
  edge_left := fun _ => rfl
  edge_right := fun _ => rfl
  ctrl_eq := fun v => v.elim
  prnt_eq := by
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left i =>
            simp only [mapPlaceI, IfaceIso.tensorOrigin, id_eq, id', mapParentI,
              symmetry, PlaceGraph.symmetry, PlaceGraph.symSwap, Fin.addCases_left,
              IfaceIso.originTensor]
            exact congrArg Sum.inr (Fin.ext (Nat.zero_add _).symm)
        | right j => exact j.elim0
    | inr v => exact v.elim
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        have hx : x.val ∈ I.names.names := by
          have hp := x.property
          simp only [Iface.tensor, NameSet.dunion, Iface.origin, NameSet.empty,
            List.append_nil] at hp
          exact hp
        simp only [id', LinkGraph.id', symmetry, LinkGraph.symmetry, mapLinkI,
          IfaceIso.originTensor, IfaceIso.tensorOrigin, NameSet.elimElt,
          dif_pos hx, id_eq]
        exact congrArg Sum.inr (Subtype.ext rfl)
    | port v _ _ _ _ _ => exact v.elim

/-! ### (S3) — naturality of the symmetry -/

/-- **(S3)** — `γ_{I₁,J₁} ◦ (f⊗g) ≏ (g⊗f) ◦ γ_{I₀,J₀}`.

    The one spm axiom whose two sides already live at the SAME interfaces,
    so it is a plain `≏` with no interface isomorphism in sight — which is
    itself informative: what forced `SupportEquivI` on (M1), (M2) and (S1)
    was arithmetic on interfaces, not anything about symmetry.

    Both sides reduce to the same two facts, one per layer: the tensor is
    natural in the swap (`tensorPrnt_swap`, `tensorLink_swap_name`), and
    lifting a factor's result through `γ` is the same as swapping it. -/
def symmetryNatural [DecidableEq Name] {I₀ I₁ J₀ J₁ : Iface Name}
    (f : Bg S I₀ I₁) (g : Bg S J₀ J₁)
    (hI : NameSet.Disjoint I₀.names J₀.names)
    (hI' : NameSet.Disjoint J₀.names I₀.names)
    (hJ : NameSet.Disjoint I₁.names J₁.names)
    (hJ' : NameSet.Disjoint J₁.names I₁.names) :
    comp (symmetry S I₁ J₁ hJ hJ') (tensor f g hI hJ)
      ≏ comp (tensor g f hI' hJ') (symmetry S I₀ J₀ hI hI') where
  nodeTo := Sum.elim (fun y => Sum.inr (PlaceGraph.sumSwap y)) Empty.elim
  nodeFrom := Sum.elim Empty.elim (fun y => Sum.inl (PlaceGraph.sumSwap y))
  edgeTo := Sum.elim (fun y => Sum.inr (PlaceGraph.sumSwap y)) Empty.elim
  edgeFrom := Sum.elim Empty.elim (fun y => Sum.inl (PlaceGraph.sumSwap y))
  node_left := by
    intro v
    cases v with
    | inl y => exact congrArg Sum.inl (PlaceGraph.sumSwap_sumSwap y)
    | inr e => exact e.elim
  node_right := by
    intro v
    cases v with
    | inl e => exact e.elim
    | inr y => exact congrArg Sum.inr (PlaceGraph.sumSwap_sumSwap y)
  edge_left := by
    intro e
    cases e with
    | inl y => exact congrArg Sum.inl (PlaceGraph.sumSwap_sumSwap y)
    | inr e => exact e.elim
  edge_right := by
    intro e
    cases e with
    | inl e => exact e.elim
    | inr y => exact congrArg Sum.inr (PlaceGraph.sumSwap_sumSwap y)
  ctrl_eq := by
    intro v
    cases v with
    | inl y => cases y <;> rfl
    | inr e => exact e.elim
  prnt_eq := by
    have step : ∀ r : Parent (f.V ⊕ g.V) (Iface.tensor I₁ J₁ hJ).width,
        PlaceGraph.liftR Empty (PlaceGraph.swapParent I₁.width J₁.width r)
          = PlaceGraph.mapParent
              (Sum.elim (fun y => Sum.inr (PlaceGraph.sumSwap y)) Empty.elim)
              (PlaceGraph.liftL (symmetry S I₁ J₁ hJ hJ').toPlace r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    intro w
    cases w with
    | inl s =>
        exact Eq.trans (congrArg (PlaceGraph.liftR Empty)
          (PlaceGraph.tensorPrnt_swap f.toPlace g.toPlace (.inl s))) (step _)
    | inr v =>
        cases v with
        | inl y =>
            exact Eq.trans (congrArg (PlaceGraph.liftR Empty)
              (PlaceGraph.tensorPrnt_swap f.toPlace g.toPlace (.inr y))) (step _)
        | inr e => exact e.elim
  link_eq := by
    have step : ∀ L : (f.E ⊕ g.E) ⊕ (Iface.tensor I₁ J₁ hJ).names.Elt,
        LinkGraph.liftE1 (E₀ := Empty) (tensor g f hI' hJ').toLink
            (LinkGraph.swapLink hJ hJ' L)
          = mapLink (Sum.elim (fun y => Sum.inr (PlaceGraph.sumSwap y)) Empty.elim)
              (LinkGraph.liftE0 (symmetry S I₁ J₁ hJ hJ').toLink L) := by
      intro L; cases L with | inl _ => rfl | inr _ => rfl
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        exact Eq.trans (congrArg (LinkGraph.liftE1 (E₀ := Empty) (tensor g f hI' hJ').toLink)
          (LinkGraph.tensorLink_swap_name f.toLink g.toLink hI hI' hJ hJ' x)) (step _)
    | port v w hvw i j hij =>
        cases v with
        | inl y =>
            cases y with
            | inl v₀ =>
                subst hvw
                have hij' : i = j := Fin.ext hij
                subst hij'
                exact Eq.trans
                  (congrArg (LinkGraph.liftE1 (E₀ := Empty) (tensor g f hI' hJ').toLink)
                    (LinkGraph.liftTR_swap hJ hJ' (f.link (.inr ⟨v₀, i⟩)))) (step _)
            | inr v₁ =>
                subst hvw
                have hij' : i = j := Fin.ext hij
                subst hij'
                exact Eq.trans
                  (congrArg (LinkGraph.liftE1 (E₀ := Empty) (tensor g f hI' hJ').toLink)
                    (LinkGraph.liftTL_swap hJ hJ' (g.link (.inr ⟨v₁, i⟩)))) (step _)
        | inr e => exact e.elim

/-! ### ≏ is a congruence

BiCoq's list ends with the two facts that make abstract bigraphs a
category at all: support equivalence is respected by composition and by
the tensor.  Without these the quotient does not inherit the operations,
and every law above would be about representatives rather than about
abstract bigraphs. -/

/-- **≏ is a congruence for composition.** -/
def compCongr [DecidableEq Name] {I J K : Iface Name}
    {G₁ H₁ : Bg S J K} {G₀ H₀ : Bg S I J} (e₁ : G₁ ≏ H₁) (e₀ : G₀ ≏ H₀) :
    comp G₁ G₀ ≏ comp H₁ H₀ where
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
        PlaceGraph.liftR H₀.V (PlaceGraph.mapParent e₁.nodeTo r)
          = PlaceGraph.mapParent
              (Sum.elim (fun v => Sum.inl (e₀.nodeTo v)) (fun v => Sum.inr (e₁.nodeTo v)))
              (PlaceGraph.liftR G₀.V r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    have hL : ∀ r : Parent G₀.V J.width,
        PlaceGraph.liftL H₁.toPlace (PlaceGraph.mapParent e₀.nodeTo r)
          = PlaceGraph.mapParent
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
        LinkGraph.liftE1 (E₀ := H₀.E) H₁.toLink (mapLink e₁.edgeTo r)
          = mapLink (Sum.elim (fun e => Sum.inl (e₀.edgeTo e)) (fun e => Sum.inr (e₁.edgeTo e)))
              (LinkGraph.liftE1 (E₀ := G₀.E) G₁.toLink r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    have hE0 : ∀ r : G₀.E ⊕ J.names.Elt,
        LinkGraph.liftE0 (E₀ := H₀.E) H₁.toLink (mapLink e₀.edgeTo r)
          = mapLink (Sum.elim (fun e => Sum.inl (e₀.edgeTo e)) (fun e => Sum.inr (e₁.edgeTo e)))
              (LinkGraph.liftE0 (E₀ := G₀.E) G₁.toLink r) := by
      intro r
      cases r with
      | inl _ => rfl
      | inr y =>
          exact Eq.trans
            (congrArg (LinkGraph.liftE1 (E₀ := H₀.E) H₁.toLink)
              (e₁.link_eq (.inl y) (.inl y) (.name y _ rfl))) (hE1 _)
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        exact Eq.trans
          (congrArg (LinkGraph.liftE0 (E₀ := H₀.E) H₁.toLink)
            (e₀.link_eq (.inl x) (.inl x) (.name x _ rfl))) (hE0 _)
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

/-- **≏ is a congruence for the tensor.** -/
def tensorCongr [DecidableEq Name] {I₀ J₀ I₁ J₁ : Iface Name}
    {G₀ H₀ : Bg S I₀ J₀} {G₁ H₁ : Bg S I₁ J₁} (e₀ : G₀ ≏ H₀) (e₁ : G₁ ≏ H₁)
    (hI : NameSet.Disjoint I₀.names I₁.names)
    (hJ : NameSet.Disjoint J₀.names J₁.names) :
    tensor G₀ G₁ hI hJ ≏ tensor H₀ H₁ hI hJ where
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
        PlaceGraph.liftT0 (V₀ := H₀.V) (V₁ := H₁.V) J₁.width
            (PlaceGraph.mapParent e₀.nodeTo r)
          = PlaceGraph.mapParent
              (Sum.elim (fun v => Sum.inl (e₀.nodeTo v)) (fun v => Sum.inr (e₁.nodeTo v)))
              (PlaceGraph.liftT0 (V₀ := G₀.V) (V₁ := G₁.V) J₁.width r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    have hT1 : ∀ r : Parent G₁.V J₁.width,
        PlaceGraph.liftT1 (V₀ := H₀.V) (V₁ := H₁.V) J₀.width
            (PlaceGraph.mapParent e₁.nodeTo r)
          = PlaceGraph.mapParent
              (Sum.elim (fun v => Sum.inl (e₀.nodeTo v)) (fun v => Sum.inr (e₁.nodeTo v)))
              (PlaceGraph.liftT1 (V₀ := G₀.V) (V₁ := G₁.V) J₀.width r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left s₀ =>
            simp only [tensor, toPlace, PlaceGraph.tensorPrnt, PlaceGraph.mapPlace,
              Fin.addCases_left]
            exact Eq.trans (congrArg (PlaceGraph.liftT0 (V₀ := H₀.V) (V₁ := H₁.V) J₁.width)
              (e₀.prnt_eq (.inl s₀))) (hT0 _)
        | right s₁ =>
            simp only [tensor, toPlace, PlaceGraph.tensorPrnt, PlaceGraph.mapPlace,
              Fin.addCases_right]
            exact Eq.trans (congrArg (PlaceGraph.liftT1 (V₀ := H₀.V) (V₁ := H₁.V) J₀.width)
              (e₁.prnt_eq (.inl s₁))) (hT1 _)
    | inr v =>
        cases v with
        | inl v₀ =>
            exact Eq.trans (congrArg (PlaceGraph.liftT0 (V₀ := H₀.V) (V₁ := H₁.V) J₁.width)
              (e₀.prnt_eq (.inr v₀))) (hT0 _)
        | inr v₁ =>
            exact Eq.trans (congrArg (PlaceGraph.liftT1 (V₀ := H₀.V) (V₁ := H₁.V) J₀.width)
              (e₁.prnt_eq (.inr v₁))) (hT1 _)
  link_eq := by
    have hTL : ∀ r : G₀.E ⊕ J₀.names.Elt,
        LinkGraph.liftTL (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ) (mapLink e₀.edgeTo r)
          = mapLink (Sum.elim (fun e => Sum.inl (e₀.edgeTo e)) (fun e => Sum.inr (e₁.edgeTo e)))
              (LinkGraph.liftTL (E₀ := G₀.E) (E₁ := G₁.E) (hY := hJ) r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    have hTR : ∀ r : G₁.E ⊕ J₁.names.Elt,
        LinkGraph.liftTR (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ) (mapLink e₁.edgeTo r)
          = mapLink (Sum.elim (fun e => Sum.inl (e₀.edgeTo e)) (fun e => Sum.inr (e₁.edgeTo e)))
              (LinkGraph.liftTR (E₀ := G₀.E) (E₁ := G₁.E) (hY := hJ) r) := by
      intro r; cases r with | inl _ => rfl | inr _ => rfl
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        by_cases hx : x.val ∈ I₀.names.names
        · simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt, dif_pos hx]
          exact Eq.trans (congrArg (LinkGraph.liftTL (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ))
            (e₀.link_eq (.inl ⟨x.val, hx⟩) (.inl ⟨x.val, hx⟩) (.name _ _ rfl))) (hTL _)
        · simp only [tensor, toLink, LinkGraph.tensor, NameSet.elimElt, dif_neg hx]
          exact Eq.trans (congrArg (LinkGraph.liftTR (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ))
            (e₁.link_eq (.inl _) (.inl _) (.name _ _ rfl))) (hTR _)
    | port v w hvw i j hij =>
        cases v with
        | inl v₀ =>
            subst hvw
            exact Eq.trans (congrArg (LinkGraph.liftTL (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ))
              (e₀.link_eq (.inr ⟨v₀, i⟩) (.inr ⟨e₀.nodeTo v₀, j⟩)
                (.port v₀ (e₀.nodeTo v₀) rfl i j hij))) (hTL _)
        | inr v₁ =>
            subst hvw
            exact Eq.trans (congrArg (LinkGraph.liftTR (E₀ := H₀.E) (E₁ := H₁.E) (hY := hJ))
              (e₁.link_eq (.inr ⟨v₁, i⟩) (.inr ⟨e₁.nodeTo v₁, j⟩)
                (.port v₁ (e₁.nodeTo v₁) rfl i j hij))) (hTR _)

/-! ### Wirings

(S4) is the one axiom whose two sides are built from three different
operations at once, and it is stateable only because every bigraph in it —
`id`, `γ`, and the associator that non-strict interfaces force in the
middle — is a **wiring**: a bigraph with no nodes and no edges, and hence
nothing but a map of sites to roots and of inner names to outer names.

So rather than fight the composite, this section gives wirings a calculus:
composition composes the two maps, the tensor puts them side by side, and
support equivalence of wirings is pointwise equality of the maps.  (S4)
then becomes two equations between functions, which is what it always
was. -/

/-- A **wiring**: a nodeless, edgeless bigraph, given by its two maps. -/
def wiring (S : Sig Ctrl) {I J : Iface Name}
    (σ : Fin I.width → Fin J.width) (τ : I.names.Elt → J.names.Elt) : Bg S I J where
  V := Empty
  E := Empty
  finV := PlaceGraph.emptyFin
  finE := PlaceGraph.emptyFin
  ctrl := fun v => v.elim
  prnt := fun w => match w with | .inl s => .inr (σ s) | .inr v => v.elim
  link := fun p => match p with | .inl x => .inr (τ x) | .inr ⟨v, _⟩ => v.elim
  acyclic := fun v => v.elim
  atomic_childless := by intro v; exact v.elim

/-- `id_I` is the identity wiring. -/
def id'_wiring (S : Sig Ctrl) (I : Iface Name) : id' S I ≏ wiring S (I := I) id id where
  nodeTo := id ; nodeFrom := id ; edgeTo := id ; edgeFrom := id
  node_left := fun _ => rfl ; node_right := fun _ => rfl
  edge_left := fun _ => rfl ; edge_right := fun _ => rfl
  ctrl_eq := fun v => v.elim
  prnt_eq := by
    intro w; cases w with | inl _ => rfl | inr v => exact v.elim
  link_eq := by
    intro p q hpq
    cases hpq with | name _ _ hx => subst hx; rfl | port v _ _ _ _ _ => exact v.elim

/-- `γ_{I,J}` is the wiring that swaps both blocks. -/
def symmetry_wiring [DecidableEq Name] (S : Sig Ctrl) (I J : Iface Name)
    (hIJ : NameSet.Disjoint I.names J.names) (hJI : NameSet.Disjoint J.names I.names) :
    symmetry S I J hIJ hJI
      ≏ wiring S (PlaceGraph.symSwap I.width J.width) (LinkGraph.swapPoint hIJ hJI) where
  nodeTo := id ; nodeFrom := id ; edgeTo := id ; edgeFrom := id
  node_left := fun _ => rfl ; node_right := fun _ => rfl
  edge_left := fun _ => rfl ; edge_right := fun _ => rfl
  ctrl_eq := fun v => v.elim
  prnt_eq := by
    intro w; cases w with | inl _ => rfl | inr v => exact v.elim
  link_eq := by
    intro p q hpq
    cases hpq with | name _ _ hx => subst hx; rfl | port v _ _ _ _ _ => exact v.elim

/-- **Every interface isomorphism is a wiring**, hence an arrow.  This is
    what lets an associator appear INSIDE a composite, where an
    `IfaceIso` alone cannot go. -/
def ofIfaceIso {I I' : Iface Name} (S : Sig Ctrl) (ι : IfaceIso I I') : Bg S I I' :=
  wiring S ι.siteTo ι.nameTo

/-- The site map of a tensor of wirings. -/
def tensorSite {I₀ J₀ I₁ J₁ : Iface Name}
    (σ₀ : Fin I₀.width → Fin J₀.width) (σ₁ : Fin I₁.width → Fin J₁.width) :
    Fin (I₀.width + I₁.width) → Fin (J₀.width + J₁.width) :=
  Fin.addCases (motive := fun _ => Fin (J₀.width + J₁.width))
    (fun s₀ => Fin.castAdd J₁.width (σ₀ s₀))
    (fun s₁ => Fin.natAdd J₀.width (σ₁ s₁))

/-- The name map of a tensor of wirings. -/
def tensorName [DecidableEq Name] {I₀ J₀ I₁ J₁ : Iface Name}
    {hI : NameSet.Disjoint I₀.names I₁.names} {hJ : NameSet.Disjoint J₀.names J₁.names}
    (τ₀ : I₀.names.Elt → J₀.names.Elt) (τ₁ : I₁.names.Elt → J₁.names.Elt) :
    (NameSet.dunion I₀.names I₁.names hI).Elt → (NameSet.dunion J₀.names J₁.names hJ).Elt :=
  NameSet.elimElt (h := hI)
    (fun x => NameSet.inlElt (h := hJ) (τ₀ x))
    (fun y => NameSet.inrElt (h := hJ) (τ₁ y))

/-- **Wirings are equal when their maps are.** -/
def wiringCongr (S : Sig Ctrl) {I J : Iface Name}
    {σ σ' : Fin I.width → Fin J.width} {τ τ' : I.names.Elt → J.names.Elt}
    (hσ : ∀ s, σ s = σ' s) (hτ : ∀ x, τ x = τ' x) :
    wiring S σ τ ≏ wiring S σ' τ' where
  nodeTo := id ; nodeFrom := id ; edgeTo := id ; edgeFrom := id
  node_left := fun _ => rfl ; node_right := fun _ => rfl
  edge_left := fun _ => rfl ; edge_right := fun _ => rfl
  ctrl_eq := fun v => v.elim
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact congrArg Sum.inr (hσ s).symm
    | inr v => exact v.elim
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx => subst hx; exact congrArg Sum.inr (hτ x).symm
    | port v _ _ _ _ _ => exact v.elim

/-- **Composition of wirings composes the maps.** -/
def wiring_comp (S : Sig Ctrl) {I J K : Iface Name}
    (σ : Fin I.width → Fin J.width) (τ : I.names.Elt → J.names.Elt)
    (σ' : Fin J.width → Fin K.width) (τ' : J.names.Elt → K.names.Elt) :
    comp (wiring S σ' τ') (wiring S σ τ) ≏ wiring S (fun s => σ' (σ s)) (fun x => τ' (τ x)) where
  nodeTo := Sum.elim Empty.elim Empty.elim
  nodeFrom := Empty.elim
  edgeTo := Sum.elim Empty.elim Empty.elim
  edgeFrom := Empty.elim
  node_left := by intro v; cases v with | inl e => exact e.elim | inr e => exact e.elim
  node_right := fun v => v.elim
  edge_left := by intro e; cases e with | inl e => exact e.elim | inr e => exact e.elim
  edge_right := fun e => e.elim
  ctrl_eq := by intro v; cases v with | inl e => exact e.elim | inr e => exact e.elim
  prnt_eq := by
    intro w
    cases w with
    | inl _ => rfl
    | inr v => cases v with | inl e => exact e.elim | inr e => exact e.elim
  link_eq := by
    intro p q hpq
    cases hpq with
    | name _ _ hx => subst hx; rfl
    | port v _ _ _ _ _ => cases v with | inl e => exact e.elim | inr e => exact e.elim

/-- **The tensor of wirings is the wiring of the tensored maps.** -/
def wiring_tensor [DecidableEq Name] (S : Sig Ctrl) {I₀ J₀ I₁ J₁ : Iface Name}
    (σ₀ : Fin I₀.width → Fin J₀.width) (τ₀ : I₀.names.Elt → J₀.names.Elt)
    (σ₁ : Fin I₁.width → Fin J₁.width) (τ₁ : I₁.names.Elt → J₁.names.Elt)
    (hI : NameSet.Disjoint I₀.names I₁.names) (hJ : NameSet.Disjoint J₀.names J₁.names) :
    tensor (wiring S σ₀ τ₀) (wiring S σ₁ τ₁) hI hJ
      ≏ wiring S (tensorSite σ₀ σ₁) (tensorName (hI := hI) (hJ := hJ) τ₀ τ₁) where
  nodeTo := Sum.elim Empty.elim Empty.elim
  nodeFrom := Empty.elim
  edgeTo := Sum.elim Empty.elim Empty.elim
  edgeFrom := Empty.elim
  node_left := by intro v; cases v with | inl e => exact e.elim | inr e => exact e.elim
  node_right := fun v => v.elim
  edge_left := by intro e; cases e with | inl e => exact e.elim | inr e => exact e.elim
  edge_right := fun e => e.elim
  ctrl_eq := by intro v; cases v with | inl e => exact e.elim | inr e => exact e.elim
  prnt_eq := by
    intro w
    cases w with
    | inl s =>
        induction s using Fin.addCases with
        | left s₀ =>
            simp only [wiring, tensorSite, Fin.addCases_left, tensor, toPlace,
              PlaceGraph.tensorPrnt, PlaceGraph.mapPlace, PlaceGraph.liftT0,
              PlaceGraph.mapParent]
        | right s₁ =>
            simp only [wiring, tensorSite, Fin.addCases_right, tensor, toPlace,
              PlaceGraph.tensorPrnt, PlaceGraph.mapPlace, PlaceGraph.liftT1,
              PlaceGraph.mapParent]
    | inr v => cases v with | inl e => exact e.elim | inr e => exact e.elim
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        by_cases hx : x.val ∈ I₀.names.names
        · simp only [wiring, tensorName, tensor, toLink, LinkGraph.tensor,
            NameSet.elimElt, dif_pos hx, LinkGraph.liftTL, mapLink]
        · simp only [wiring, tensorName, tensor, toLink, LinkGraph.tensor,
            NameSet.elimElt, dif_neg hx, LinkGraph.liftTR, mapLink]
    | port v _ _ _ _ _ => cases v with | inl e => exact e.elim | inr e => exact e.elim

/-! ### Composing the two equivalences

`SupportEquivI` relates bigraphs across an interface isomorphism; `≏`
relates them at one interface.  To rewrite inside a composite — which is
what (S4) needs — the two have to compose, on either side. -/

/-- Interface isomorphisms invert. -/
def IfaceIso.symm {I I' : Iface Name} (ι : IfaceIso I I') : IfaceIso I' I where
  siteTo := ι.siteFrom ; siteFrom := ι.siteTo
  site_left := ι.site_right ; site_right := ι.site_left
  nameTo := ι.nameFrom ; nameFrom := ι.nameTo
  name_left := ι.name_right ; name_right := ι.name_left

section MapComp
variable {I I' J J' : Iface Name} {V W X E F G' : Type}

theorem mapPlaceI_mapPlace (ι : IfaceIso I I') (f : V → W) (g : W → X)
    (w : Place I.width V) :
    mapPlaceI ι g (PlaceGraph.mapPlace f w) = mapPlaceI ι (fun v => g (f v)) w := by
  cases w <;> rfl

theorem mapPlace_mapPlaceI (ι : IfaceIso I I') (f : V → W) (g : W → X)
    (w : Place I.width V) :
    PlaceGraph.mapPlace g (mapPlaceI ι f w) = mapPlaceI ι (fun v => g (f v)) w := by
  cases w <;> rfl

theorem mapParentI_mapParent (κ : IfaceIso J J') (f : V → W) (g : W → X)
    (r : Parent V J.width) :
    mapParentI κ g (PlaceGraph.mapParent f r) = mapParentI κ (fun v => g (f v)) r := by
  cases r <;> rfl

theorem mapParent_mapParentI (κ : IfaceIso J J') (f : V → W) (g : W → X)
    (r : Parent V J.width) :
    PlaceGraph.mapParent g (mapParentI κ f r) = mapParentI κ (fun v => g (f v)) r := by
  cases r <;> rfl

theorem mapLinkI_mapLink (κ : IfaceIso J J') (f : E → F) (g : F → G')
    (r : E ⊕ J.names.Elt) :
    mapLinkI κ g (mapLink f r) = mapLinkI κ (fun e => g (f e)) r := by
  cases r <;> rfl

theorem mapLink_mapLinkI (κ : IfaceIso J J') (f : E → F) (g : F → G')
    (r : E ⊕ J.names.Elt) :
    mapLink g (mapLinkI κ f r) = mapLinkI κ (fun e => g (f e)) r := by
  cases r <;> rfl

end MapComp

/-- Rewriting the LEFT argument of a `SupportEquivI` along a `≏`. -/
def SupportEquivI.transL {I I' J J' : Iface Name} {ι : IfaceIso I I'} {κ : IfaceIso J J'}
    {G G' : Bg S I J} {H : Bg S I' J'} (e : G ≏ G') (f : SupportEquivI ι κ G' H) :
    SupportEquivI ι κ G H where
  nodeTo := fun v => f.nodeTo (e.nodeTo v)
  nodeFrom := fun v => e.nodeFrom (f.nodeFrom v)
  edgeTo := fun x => f.edgeTo (e.edgeTo x)
  edgeFrom := fun x => e.edgeFrom (f.edgeFrom x)
  node_left := fun v => by rw [f.node_left, e.node_left]
  node_right := fun v => by rw [e.node_right, f.node_right]
  edge_left := fun x => by rw [f.edge_left, e.edge_left]
  edge_right := fun x => by rw [e.edge_right, f.edge_right]
  ctrl_eq := fun v => Eq.trans (f.ctrl_eq (e.nodeTo v)) (e.ctrl_eq v)
  prnt_eq := by
    intro w
    rw [← mapPlaceI_mapPlace ι e.nodeTo f.nodeTo w, f.prnt_eq, e.prnt_eq,
      mapParentI_mapParent]
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        rw [f.link_eq (.inl x) (.inl (ι.nameTo x)) (.name x _ rfl),
          e.link_eq (.inl x) (.inl x) (.name x _ rfl), mapLinkI_mapLink]
    | port v w hvw i j hij =>
        have hi : (Fin.cast (congrArg S.ar (e.ctrl_eq v).symm) i).val = i.val := rfl
        rw [f.link_eq (.inr ⟨e.nodeTo v, Fin.cast (congrArg S.ar (e.ctrl_eq v).symm) i⟩)
              (.inr ⟨w, j⟩) (.port (e.nodeTo v) w hvw _ j (hi.trans hij)),
          e.link_eq (.inr ⟨v, i⟩) (.inr ⟨e.nodeTo v, _⟩)
              (.port v (e.nodeTo v) rfl i _ hi.symm),
          mapLinkI_mapLink]

/-- Rewriting the RIGHT argument of a `SupportEquivI` along a `≏`. -/
def SupportEquivI.transR {I I' J J' : Iface Name} {ι : IfaceIso I I'} {κ : IfaceIso J J'}
    {G : Bg S I J} {H H' : Bg S I' J'} (e : SupportEquivI ι κ G H) (f : H ≏ H') :
    SupportEquivI ι κ G H' where
  nodeTo := fun v => f.nodeTo (e.nodeTo v)
  nodeFrom := fun v => e.nodeFrom (f.nodeFrom v)
  edgeTo := fun x => f.edgeTo (e.edgeTo x)
  edgeFrom := fun x => e.edgeFrom (f.edgeFrom x)
  node_left := fun v => by rw [f.node_left, e.node_left]
  node_right := fun v => by rw [e.node_right, f.node_right]
  edge_left := fun x => by rw [f.edge_left, e.edge_left]
  edge_right := fun x => by rw [e.edge_right, f.edge_right]
  ctrl_eq := fun v => Eq.trans (f.ctrl_eq (e.nodeTo v)) (e.ctrl_eq v)
  prnt_eq := by
    intro w
    rw [← mapPlace_mapPlaceI ι e.nodeTo f.nodeTo w, f.prnt_eq, e.prnt_eq,
      mapParent_mapParentI]
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx =>
        subst hx
        rw [f.link_eq (.inl (ι.nameTo x)) (.inl (ι.nameTo x)) (.name (ι.nameTo x) _ rfl),
          e.link_eq (.inl x) (.inl (ι.nameTo x)) (.name x _ rfl), mapLink_mapLinkI]
    | port v w hvw i j hij =>
        have hi : (Fin.cast (congrArg S.ar (e.ctrl_eq v).symm) i).val = i.val := rfl
        subst hvw
        rw [f.link_eq (.inr ⟨e.nodeTo v, Fin.cast (congrArg S.ar (e.ctrl_eq v).symm) i⟩)
              (.inr ⟨f.nodeTo (e.nodeTo v), j⟩)
              (.port (e.nodeTo v) (f.nodeTo (e.nodeTo v)) rfl _ j (hi.trans hij)),
          e.link_eq (.inr ⟨v, i⟩) (.inr ⟨e.nodeTo v, _⟩)
              (.port v (e.nodeTo v) rfl i _ hi.symm),
          mapLink_mapLinkI]

/-- **Two wirings are equivalent across interface isomorphisms exactly when
    their maps commute with them.**  This is where (S4) lands. -/
def wiringEquivI {I I' J J' : Iface Name} (S : Sig Ctrl)
    (ι : IfaceIso I I') (κ : IfaceIso J J')
    {σ : Fin I.width → Fin J.width} {τ : I.names.Elt → J.names.Elt}
    {σ' : Fin I'.width → Fin J'.width} {τ' : I'.names.Elt → J'.names.Elt}
    (hσ : ∀ s, σ' (ι.siteTo s) = κ.siteTo (σ s))
    (hτ : ∀ x, τ' (ι.nameTo x) = κ.nameTo (τ x)) :
    SupportEquivI ι κ (wiring S σ τ) (wiring S σ' τ') where
  nodeTo := id ; nodeFrom := id ; edgeTo := id ; edgeFrom := id
  node_left := fun _ => rfl ; node_right := fun _ => rfl
  edge_left := fun _ => rfl ; edge_right := fun _ => rfl
  ctrl_eq := fun v => v.elim
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact congrArg Sum.inr (hσ s)
    | inr v => exact v.elim
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ hx => subst hx; exact congrArg Sum.inr (hτ x)
    | port v _ _ _ _ _ => exact v.elim

/-! ### Reading a wiring off at `.val`

Every map (S4) composes is either a permutation of site blocks or a
crossing of name blocks.  Sites move, so they need arithmetic; **names do
not move at all** — `inlElt`, `inrElt`, `swapPoint`, `tensorName` and every
`IfaceIso` here rebuild the subtype over the same `.val`.  That asymmetry
is why the two halves of (S4) look nothing alike. -/

/-- A site of the first block. -/
theorem symSwap_val_left (m n : Nat) (s : Fin (m + n)) (s₀ : Fin m) (h : s.val = s₀.val) :
    (PlaceGraph.symSwap m n s).val = n + s₀.val := by
  have hs : s = Fin.castAdd n s₀ := Fin.ext h
  subst hs
  simp [PlaceGraph.symSwap, Fin.addCases_left]

/-- A site of the second block. -/
theorem symSwap_val_right (m n : Nat) (s : Fin (m + n)) (s₁ : Fin n)
    (h : s.val = m + s₁.val) : (PlaceGraph.symSwap m n s).val = s₁.val := by
  have hs : s = Fin.natAdd m s₁ := Fin.ext h
  subst hs
  simp [PlaceGraph.symSwap, Fin.addCases_right]

theorem tensorSite_val_left {I₀ J₀ I₁ J₁ : Iface Name}
    (σ₀ : Fin I₀.width → Fin J₀.width) (σ₁ : Fin I₁.width → Fin J₁.width)
    (s : Fin (I₀.width + I₁.width)) (s₀ : Fin I₀.width) (h : s.val = s₀.val) :
    (tensorSite σ₀ σ₁ s).val = (σ₀ s₀).val := by
  have hs : s = Fin.castAdd I₁.width s₀ := Fin.ext h
  subst hs
  simp [tensorSite, Fin.addCases_left]

theorem tensorSite_val_right {I₀ J₀ I₁ J₁ : Iface Name}
    (σ₀ : Fin I₀.width → Fin J₀.width) (σ₁ : Fin I₁.width → Fin J₁.width)
    (s : Fin (I₀.width + I₁.width)) (s₁ : Fin I₁.width) (h : s.val = I₀.width + s₁.val) :
    (tensorSite σ₀ σ₁ s).val = J₀.width + (σ₁ s₁).val := by
  have hs : s = Fin.natAdd I₀.width s₁ := Fin.ext h
  subst hs
  simp [tensorSite, Fin.addCases_right]

/-- **A name map that does not move its name.**  Every name map in the spm
    axioms is one. -/
def ValPres {X Y : NameSet Name} (f : X.Elt → Y.Elt) : Prop := ∀ a, (f a).val = a.val

theorem valPres_id {X : NameSet Name} : ValPres (id : X.Elt → X.Elt) := fun _ => rfl

theorem valPres_swapPoint [DecidableEq Name] {X₀ X₁ : NameSet Name}
    (hX : NameSet.Disjoint X₀ X₁) (hX' : NameSet.Disjoint X₁ X₀) :
    ValPres (LinkGraph.swapPoint hX hX') := by
  intro a
  by_cases ha : a.val ∈ X₀.names
  · simp [LinkGraph.swapPoint, NameSet.elimElt, dif_pos ha, NameSet.inrElt]
  · simp [LinkGraph.swapPoint, NameSet.elimElt, dif_neg ha, NameSet.inlElt]

theorem valPres_tensorName [DecidableEq Name] {I₀ J₀ I₁ J₁ : Iface Name}
    {hI : NameSet.Disjoint I₀.names I₁.names} {hJ : NameSet.Disjoint J₀.names J₁.names}
    {τ₀ : I₀.names.Elt → J₀.names.Elt} {τ₁ : I₁.names.Elt → J₁.names.Elt}
    (h₀ : ValPres τ₀) (h₁ : ValPres τ₁) :
    ValPres (tensorName (hI := hI) (hJ := hJ) τ₀ τ₁) := by
  intro a
  by_cases ha : a.val ∈ I₀.names.names
  · simp only [tensorName, NameSet.elimElt, dif_pos ha, NameSet.inlElt]
    exact h₀ _
  · simp only [tensorName, NameSet.elimElt, dif_neg ha, NameSet.inrElt]
    exact h₁ _

theorem valPres_comp {X Y Z : NameSet Name} {f : X.Elt → Y.Elt} {g : Y.Elt → Z.Elt}
    (hf : ValPres f) (hg : ValPres g) : ValPres (fun a => g (f a)) :=
  fun a => (hg (f a)).trans (hf a)

theorem valPres_tensorAssoc {I₀ I₁ I₂ : Iface Name}
    (h01 : NameSet.Disjoint I₀.names I₁.names)
    (h02 : NameSet.Disjoint I₀.names I₂.names)
    (h12 : NameSet.Disjoint I₁.names I₂.names) :
    ValPres (IfaceIso.tensorAssoc I₀ I₁ I₂ h01 h02 h12).nameTo := fun _ => rfl

theorem valPres_tensorAssoc_symm {I₀ I₁ I₂ : Iface Name}
    (h01 : NameSet.Disjoint I₀.names I₁.names)
    (h02 : NameSet.Disjoint I₀.names I₂.names)
    (h12 : NameSet.Disjoint I₁.names I₂.names) :
    ValPres (IfaceIso.tensorAssoc I₀ I₁ I₂ h01 h02 h12).symm.nameTo := fun _ => rfl

/-! ### Lean-support equivalence (≎)

[BiCoq, §4.2], in outline: lean-support equivalence is support
equivalence up to idle edges.  A bigraph is leaned by keeping only the
edges that satisfy `not_is_idle` (some point links to them), and
`b₁ ≎ b₂ := (lean b₁) ≏ (lean b₂)`.  BiCoq notes that this is an
equivalence and proves `b₁ ≏ b₂ ⟹ b₁ ≎ b₂`.

**A type-theoretic obstacle, and how it is resolved.**  BiCoq leans a
bigraph by *building* a new edge `finType` from the surviving edges.  Here
`Finite E` carries a `List E` with a `Nodup` proof, and the list of
surviving edges would be read off the points — but two points may link to
the same edge, so `Nodup` needs `dedup`, and `dedup` needs `DecidableEq E`.
Leaning would therefore cost a decidability hypothesis that TR-580's
definition does not mention.

It is not needed.  **The predicate is positive** — an edge is USED when
some point links to it — so `link` already lands in the used edges, and the
relation can be stated directly on the used-edge subtype.  No filtering, no
`Nodup`, no `DecidableEq`.  The data is the same as BiCoq's: a bijection of
nodes and a bijection of NON-IDLE edges, subject to the same conditions.

**Later (2026-10-01).**  `Finite` now carries `DecidableEq` (BiCoq's
`finType` is an `eqType`), so BiCoq's own construction is available too:
`Bigraph/Idle.lean` builds `lean G` and proves `G ≎ H` exactly when
`lean G ≏ lean H` (`leanSupportEquiv_iff`).  One relation, two readings;
TR-580's abstract bigraphs (`Abstract.lean`) are built on the second. -/

variable {I J : Iface Name}

/-- **An edge is USED when some point links to it.**  TR-580's *idle* edge
    is one no point links to; this is BiCoq's `not_is_idle`, stated
    positively so that it eliminates into data. -/
def EdgeUsed (G : Bg S I J) (e : G.E) : Prop :=
  ∃ p : I.names.Elt ⊕ Port S G.V G.ctrl, G.link p = .inl e

/-- The edges that survive leaning. -/
def Used (G : Bg S I J) : Type := {e : G.E // G.EdgeUsed e}

/-- Transporting a point along a node map, using `ctrl_eq` to move the port
    index.  `Fin.cast` preserves `.val`, so the correspondence discharges by
    `rfl`. -/
def transportPoint {G H : Bg S I J} (to : G.V → H.V)
    (hc : ∀ v, H.ctrl (to v) = G.ctrl v) :
    (I.names.Elt ⊕ Port S G.V G.ctrl) → (I.names.Elt ⊕ Port S H.V H.ctrl)
  | .inl x => .inl x
  | .inr ⟨v, i⟩ => .inr ⟨to v, Fin.cast (congrArg S.ar (hc v).symm) i⟩

theorem samePoint_transportPoint {G H : Bg S I J} (to : G.V → H.V)
    (hc : ∀ v, H.ctrl (to v) = G.ctrl v) (p) :
    SamePoint to p (transportPoint to hc p) := by
  cases p with
  | inl x => exact .name x x rfl
  | inr q => obtain ⟨v, i⟩ := q; exact .port v _ rfl i _ rfl

theorem samePoint_of_transport {G H K : Bg S I J} (to : G.V → H.V)
    (hc : ∀ v, H.ctrl (to v) = G.ctrl v) {f : H.V → K.V} {p r}
    (h : SamePoint (fun v => f (to v)) p r) :
    SamePoint f (transportPoint to hc p) r := by
  cases h with
  | name x y hxy => exact .name x y hxy
  | port v w hvw i j hij => exact .port (to v) w hvw _ j hij

/-- Reversing a correspondence. -/
theorem SamePoint.flipOf {G H : Bg S I J} {to : G.V → H.V} {fro : H.V → G.V}
    (hright : ∀ v, to (fro v) = v) {p q} (h : SamePoint fro p q) :
    SamePoint to q p := by
  cases h with
  | name x y hxy => exact .name y x hxy.symm
  | port v w hvw i j hij =>
      have hw : to w = v := by rw [← hvw, hright]
      exact .port w v hw j i hij.symm

/-- **Lean-support equivalence, `G ≎ H`** — TR-580 §8, BiCoq §4.2.

    The same conditions as `≏` except that the edge bijection is required
    only between the edges that are USED.  The link condition splits in
    two because the equation is a hypothesis rather than an index: a point
    linking to an edge links to its image, and a point linking to a name
    links to the same name.  (Stating it as one equation would need a
    dependent match on `link`, which does not compute.) -/
structure LeanSupportEquiv (G H : Bg S I J) where
  nodeTo     : G.V → H.V
  nodeFrom   : H.V → G.V
  edgeTo     : G.Used → H.Used
  edgeFrom   : H.Used → G.Used
  node_left  : ∀ v, nodeFrom (nodeTo v) = v
  node_right : ∀ v, nodeTo (nodeFrom v) = v
  edge_left  : ∀ e, edgeFrom (edgeTo e) = e
  edge_right : ∀ e, edgeTo (edgeFrom e) = e
  ctrl_eq    : ∀ v, H.ctrl (nodeTo v) = G.ctrl v
  prnt_eq    : ∀ w, H.prnt (PlaceGraph.mapPlace nodeTo w)
                  = PlaceGraph.mapParent nodeTo (G.prnt w)
  link_edge  : ∀ p q, SamePoint nodeTo p q → ∀ (e : G.E) (he : G.link p = .inl e),
                  H.link q = .inl (edgeTo ⟨e, ⟨p, he⟩⟩).val
  link_name  : ∀ p q, SamePoint nodeTo p q → ∀ y, G.link p = .inr y →
                  H.link q = .inr y

@[inherit_doc] infix:50 " ≎ " => LeanSupportEquiv

/-- ≎ is reflexive. -/
def LeanSupportEquiv.refl (G : Bg S I J) : G ≎ G where
  nodeTo := id ; nodeFrom := id ; edgeTo := id ; edgeFrom := id
  node_left := fun _ => rfl ; node_right := fun _ => rfl
  edge_left := fun _ => rfl ; edge_right := fun _ => rfl
  ctrl_eq := fun _ => rfl
  prnt_eq := fun w => by rw [PlaceGraph.mapPlace_id, PlaceGraph.mapParent_id]
  link_edge := by
    intro p q hpq e he
    cases hpq with
    | name x y hxy => subst hxy; exact he
    | port v w hvw i j hij =>
        subst hvw
        have : i = j := Fin.ext hij
        subst this
        exact he
  link_name := by
    intro p q hpq y hy
    cases hpq with
    | name x z hxz => subst hxz; exact hy
    | port v w hvw i j hij =>
        subst hvw
        have : i = j := Fin.ext hij
        subst this
        exact hy

/-- **`G ≏ H ⟹ G ≎ H`** — BiCoq's "useful lemma".  The edge bijection
    restricts: an edge some point links to has an image some point links
    to, because the equivalence carries the point across. -/
def SupportEquiv.toLean {G H : Bg S I J} (e : G ≏ H) : G ≎ H where
  nodeTo := e.nodeTo ; nodeFrom := e.nodeFrom
  node_left := e.node_left ; node_right := e.node_right
  ctrl_eq := e.ctrl_eq ; prnt_eq := e.prnt_eq
  edgeTo := fun x => ⟨e.edgeTo x.val, by
    obtain ⟨p, hp⟩ := x.property
    refine ⟨transportPoint e.nodeTo e.ctrl_eq p, ?_⟩
    rw [e.link_eq p _ (samePoint_transportPoint e.nodeTo e.ctrl_eq p), hp]
    rfl⟩
  edgeFrom := fun y => ⟨e.edgeFrom y.val, by
    obtain ⟨q, hq⟩ := y.property
    refine ⟨transportPoint e.symm.nodeTo e.symm.ctrl_eq q, ?_⟩
    rw [e.symm.link_eq q _ (samePoint_transportPoint e.symm.nodeTo e.symm.ctrl_eq q), hq]
    rfl⟩
  edge_left := fun x => Subtype.ext (e.edge_left x.val)
  edge_right := fun y => Subtype.ext (e.edge_right y.val)
  link_edge := by
    intro p q hpq a ha
    rw [e.link_eq p q hpq, ha]
    rfl
  link_name := by
    intro p q hpq y hy
    rw [e.link_eq p q hpq, hy]
    rfl

/-- ≎ is symmetric. -/
def LeanSupportEquiv.symm {G H : Bg S I J} (f : G ≎ H) : H ≎ G where
  nodeTo := f.nodeFrom ; nodeFrom := f.nodeTo
  edgeTo := f.edgeFrom ; edgeFrom := f.edgeTo
  node_left := f.node_right ; node_right := f.node_left
  edge_left := f.edge_right ; edge_right := f.edge_left
  ctrl_eq := fun v => by
    have := f.ctrl_eq (f.nodeFrom v)
    rw [f.node_right v] at this
    exact this.symm
  prnt_eq := fun w => by
    have hE := f.prnt_eq (PlaceGraph.mapPlace f.nodeFrom w)
    rw [PlaceGraph.mapPlace_comp,
        PlaceGraph.mapPlace_congr (f := fun x => f.nodeTo (f.nodeFrom x)) (g := id)
          f.node_right,
        PlaceGraph.mapPlace_id] at hE
    rw [hE, PlaceGraph.mapParent_comp,
        PlaceGraph.mapParent_congr (f := fun x => f.nodeFrom (f.nodeTo x)) (g := id)
          f.node_left,
        PlaceGraph.mapParent_id]
  link_edge := by
    intro p q hpq b hb
    have hflip : SamePoint f.nodeTo q p := SamePoint.flipOf f.node_right hpq
    cases ha : G.link q with
    | inl a =>
        have h1 := f.link_edge q p hflip a ha
        rw [hb] at h1
        have h2 : (⟨b, ⟨p, hb⟩⟩ : H.Used) = f.edgeTo ⟨a, ⟨q, ha⟩⟩ :=
          Subtype.ext (Sum.inl.inj h1)
        have h3 : (f.edgeFrom ⟨b, ⟨p, hb⟩⟩ : G.Used) = ⟨a, ⟨q, ha⟩⟩ :=
          Eq.trans (congrArg f.edgeFrom h2) (f.edge_left _)
        exact congrArg (fun z : G.Used => Sum.inl z.val) h3.symm
    | inr y =>
        have := f.link_name q p hflip y ha
        rw [hb] at this
        exact absurd this (by simp)
  link_name := by
    intro p q hpq y hy
    have hflip : SamePoint f.nodeTo q p := SamePoint.flipOf f.node_right hpq
    cases ha : G.link q with
    | inl a =>
        have := f.link_edge q p hflip a ha
        rw [hy] at this
        exact absurd this (by simp)
    | inr z =>
        have := f.link_name q p hflip z ha
        rw [hy] at this
        exact congrArg Sum.inr (Sum.inr.inj this).symm

/-- ≎ is transitive.  With the two above, **abstract bigraphs — BiCoq's
    quotient — are the quotient by ≎**, and the spm axioms proved for ≏
    transfer along `SupportEquiv.toLean`. -/
def LeanSupportEquiv.trans {G H K : Bg S I J} (e : G ≎ H) (f : H ≎ K) : G ≎ K where
  nodeTo := fun v => f.nodeTo (e.nodeTo v)
  nodeFrom := fun v => e.nodeFrom (f.nodeFrom v)
  edgeTo := fun x => f.edgeTo (e.edgeTo x)
  edgeFrom := fun x => e.edgeFrom (f.edgeFrom x)
  node_left := fun v => by rw [f.node_left, e.node_left]
  node_right := fun v => by rw [e.node_right, f.node_right]
  edge_left := fun x => by rw [f.edge_left, e.edge_left]
  edge_right := fun x => by rw [e.edge_right, f.edge_right]
  ctrl_eq := fun v => by rw [f.ctrl_eq, e.ctrl_eq]
  prnt_eq := fun w => by
    rw [← PlaceGraph.mapPlace_comp, f.prnt_eq, e.prnt_eq, PlaceGraph.mapParent_comp]
  link_edge := by
    intro p r hpr a ha
    have hmid := samePoint_transportPoint e.nodeTo e.ctrl_eq p
    have hrest := samePoint_of_transport e.nodeTo e.ctrl_eq hpr
    have h1 := e.link_edge p _ hmid a ha
    have h2 := f.link_edge _ r hrest (e.edgeTo ⟨a, ⟨p, ha⟩⟩).val h1
    rw [h2]
    exact congrArg (fun z => Sum.inl (f.edgeTo z).val) (Subtype.ext rfl)
  link_name := by
    intro p r hpr y hy
    have hmid := samePoint_transportPoint e.nodeTo e.ctrl_eq p
    have hrest := samePoint_of_transport e.nodeTo e.ctrl_eq hpr
    exact f.link_name _ r hrest y (e.link_name p _ hmid y hy)

/-! ### (S4) — the symmetry on a tensor

`γ_{I⊗J,K} = (γ_{I,K}⊗id_J)◦(id_I⊗γ_{J,K})`.

**Two things have to be said before this can even be written down.**

First, the right-hand side does not typecheck in a non-strict setting:
`id_I ⊗ γ_{J,K}` lands at `I⊗(K⊗J)` and `γ_{I,K} ⊗ id_J` starts at
`(I⊗K)⊗J`, so an ASSOCIATOR has to sit between them — inside the
composite, where an `IfaceIso` cannot go.  `Bg.ofIfaceIso` is what makes
that legal: every interface isomorphism is itself an arrow, a nodeless
edgeless wiring, so the coherence map is not something outside the theory.

Second, the outer faces still differ (`K⊗(I⊗J)` against `(K⊗I)⊗J`), so the
law is stated across the two associator isomorphisms, as (M1), (M2) and
(S1) were.

**And then the content is two equations between functions.**  Every
bigraph in the law is a wiring, so `wiring_comp` and `wiring_tensor`
collapse the whole right-hand side to a single wiring, and `wiringEquivI`
reduces the law to how its two maps act.  The name half is uniform — every
map here preserves `.val` — and the site half is three cases of `Nat`
arithmetic on where a site falls among `I`, `J`, `K`. -/

set_option maxHeartbeats 1000000 in
def symmetryTensor [DecidableEq Name] (S : Sig Ctrl) (I J K : Iface Name)
    (hIJ : NameSet.Disjoint I.names J.names) (hIK : NameSet.Disjoint I.names K.names)
    (hJK : NameSet.Disjoint J.names K.names) :
    SupportEquivI
      (IfaceIso.tensorAssoc I J K hIJ hIK hJK)
      (IfaceIso.tensorAssoc K I J (NameSet.disjoint_comm hIK) (NameSet.disjoint_comm hJK) hIJ).symm
      (symmetry S (Iface.tensor I J hIJ) K
        (NameSet.dunion_disjoint_left hIJ hIK hJK)
        (NameSet.disjoint_comm (NameSet.dunion_disjoint_left hIJ hIK hJK)))
      (comp
        (tensor (symmetry S I K hIK (NameSet.disjoint_comm hIK)) (id' S J)
          (NameSet.dunion_disjoint_left hIK hIJ (NameSet.disjoint_comm hJK))
          (NameSet.dunion_disjoint_left (NameSet.disjoint_comm hIK) (NameSet.disjoint_comm hJK) hIJ))
        (comp
          (ofIfaceIso S (IfaceIso.tensorAssoc I K J hIK hIJ (NameSet.disjoint_comm hJK)).symm)
          (tensor (id' S I) (symmetry S J K hJK (NameSet.disjoint_comm hJK))
            (NameSet.disjoint_dunion_right hIJ hIK hJK)
            (NameSet.disjoint_dunion_right hIK hIJ (NameSet.disjoint_comm hJK))))) := by
  have hKI := NameSet.disjoint_comm hIK
  have hKJ := NameSet.disjoint_comm hJK
  have d₁ : NameSet.Disjoint I.names (Iface.tensor J K hJK).names := NameSet.disjoint_dunion_right hIJ hIK hJK
  have d₂ : NameSet.Disjoint I.names (Iface.tensor K J hKJ).names := NameSet.disjoint_dunion_right hIK hIJ hKJ
  have e₁ : NameSet.Disjoint (Iface.tensor I K hIK).names J.names := NameSet.dunion_disjoint_left hIK hIJ hKJ
  have e₂ : NameSet.Disjoint (Iface.tensor K I hKI).names J.names := NameSet.dunion_disjoint_left hKI hKJ hIJ
  have βw := SupportEquiv.trans
      (tensorCongr (id'_wiring S I) (symmetry_wiring S J K hJK hKJ) d₁ d₂)
      (wiring_tensor S id id (PlaceGraph.symSwap J.width K.width)
        (LinkGraph.swapPoint hJK hKJ) d₁ d₂)
  have δw := SupportEquiv.trans
      (tensorCongr (symmetry_wiring S I K hIK hKI) (id'_wiring S J) e₁ e₂)
      (wiring_tensor S (PlaceGraph.symSwap I.width K.width)
        (LinkGraph.swapPoint hIK hKI) id id e₁ e₂)
  have inner := SupportEquiv.trans
      (compCongr (SupportEquiv.refl
        (ofIfaceIso S (IfaceIso.tensorAssoc I K J hIK hIJ hKJ).symm)) βw)
      (wiring_comp S _ _
        (IfaceIso.tensorAssoc I K J hIK hIJ hKJ).symm.siteTo
        (IfaceIso.tensorAssoc I K J hIK hIJ hKJ).symm.nameTo)
  have final := SupportEquiv.trans (compCongr δw inner) (wiring_comp S _ _ _ _)
  refine SupportEquivI.transR
    (SupportEquivI.transL
      (symmetry_wiring S (Iface.tensor I J hIJ) K _ _)
      (wiringEquivI S _ _ ?_ ?_))
    (SupportEquiv.symm final)
  · intro s
    apply Fin.ext
    have hs : s.val < I.width + J.width + K.width := s.isLt
    have hRL : s.val < I.width + J.width →
        ((IfaceIso.tensorAssoc K I J hKI hKJ hIJ).symm.siteTo
          (PlaceGraph.symSwap (Iface.tensor I J hIJ).width K.width s)).val
          = K.width + s.val := fun h =>
      symSwap_val_left _ _ _ (⟨s.val, h⟩ : Fin (I.width + J.width)) rfl
    have hRR : ¬ s.val < I.width + J.width →
        ((IfaceIso.tensorAssoc K I J hKI hKJ hIJ).symm.siteTo
          (PlaceGraph.symSwap (Iface.tensor I J hIJ).width K.width s)).val
          = s.val - (I.width + J.width) := fun h =>
      symSwap_val_right _ _ _ (⟨s.val - (I.width + J.width), by omega⟩ : Fin K.width)
        (by show s.val = I.width + J.width + (s.val - (I.width + J.width)); omega)
    by_cases hA : s.val < I.width
    · have h1 : (tensorSite (I₀ := I) (J₀ := I) (I₁ := Iface.tensor J K hJK)
            (J₁ := Iface.tensor K J hKJ) id (PlaceGraph.symSwap J.width K.width)
            ((IfaceIso.tensorAssoc I J K hIJ hIK hJK).siteTo s)).val = s.val :=
        tensorSite_val_left _ _ _ (⟨s.val, hA⟩ : Fin I.width) rfl
      refine Eq.trans ?_ (hRL (by omega)).symm
      refine Eq.trans (tensorSite_val_left (I₀ := Iface.tensor I K hIK)
        (J₀ := Iface.tensor K I hKI) (I₁ := J) (J₁ := J) _ _ _
        (⟨s.val, by omega⟩ : Fin (I.width + K.width)) h1) ?_
      exact symSwap_val_left _ _ _ (⟨s.val, hA⟩ : Fin I.width) rfl
    · by_cases hB : s.val < I.width + J.width
      · have h1 : (tensorSite (I₀ := I) (J₀ := I) (I₁ := Iface.tensor J K hJK)
              (J₁ := Iface.tensor K J hKJ) id (PlaceGraph.symSwap J.width K.width)
              ((IfaceIso.tensorAssoc I J K hIJ hIK hJK).siteTo s)).val
            = I.width + (K.width + (s.val - I.width)) :=
          Eq.trans (tensorSite_val_right _ _ _
            (⟨s.val - I.width, by omega⟩ : Fin (J.width + K.width))
            (by show s.val = I.width + (s.val - I.width); omega))
            (by rw [symSwap_val_left _ _ _ (⟨s.val - I.width, by omega⟩ : Fin J.width) rfl])
        have hmid : I.width + (K.width + (s.val - I.width))
            = I.width + K.width + (s.val - I.width) := by omega
        refine Eq.trans ?_ (hRL hB).symm
        refine Eq.trans (tensorSite_val_right (I₀ := Iface.tensor I K hIK)
          (J₀ := Iface.tensor K I hKI) (I₁ := J) (J₁ := J) _ _ _
          (⟨s.val - I.width, by omega⟩ : Fin J.width) (h1.trans hmid)) ?_
        show K.width + I.width + (s.val - I.width) = K.width + s.val
        omega
      · have h1 : (tensorSite (I₀ := I) (J₀ := I) (I₁ := Iface.tensor J K hJK)
              (J₁ := Iface.tensor K J hKJ) id (PlaceGraph.symSwap J.width K.width)
              ((IfaceIso.tensorAssoc I J K hIJ hIK hJK).siteTo s)).val
            = I.width + (s.val - I.width - J.width) :=
          Eq.trans (tensorSite_val_right _ _ _
            (⟨s.val - I.width, by omega⟩ : Fin (J.width + K.width))
            (by show s.val = I.width + (s.val - I.width); omega))
            (by rw [symSwap_val_right _ _ _
              (⟨s.val - I.width - J.width, by omega⟩ : Fin K.width)
              (by show s.val - I.width = J.width + (s.val - I.width - J.width); omega)])
        refine Eq.trans ?_ (hRR hB).symm
        refine Eq.trans (tensorSite_val_left (I₀ := Iface.tensor I K hIK)
          (J₀ := Iface.tensor K I hKI) (I₁ := J) (J₁ := J) _ _ _
          (⟨I.width + (s.val - I.width - J.width), by omega⟩ : Fin (I.width + K.width))
          h1) ?_
        refine Eq.trans (symSwap_val_right _ _ _
          (⟨s.val - I.width - J.width, by omega⟩ : Fin K.width) rfl) ?_
        show s.val - I.width - J.width = s.val - (I.width + J.width)
        omega
  · intro x
    apply Subtype.ext
    have hL : ValPres (fun y : (Iface.tensor (Iface.tensor I J hIJ) K
          (NameSet.dunion_disjoint_left hIJ hIK hJK)).names.Elt =>
        tensorName (hI := e₁) (hJ := e₂) (LinkGraph.swapPoint hIK hKI) id
          ((IfaceIso.tensorAssoc I K J hIK hIJ hKJ).symm.nameTo
            (tensorName (hI := d₁) (hJ := d₂) id (LinkGraph.swapPoint hJK hKJ)
              ((IfaceIso.tensorAssoc I J K hIJ hIK hJK).nameTo y)))) :=
      valPres_comp (valPres_comp (valPres_comp
        (valPres_tensorAssoc hIJ hIK hJK)
        (valPres_tensorName valPres_id (valPres_swapPoint hJK hKJ)))
        (valPres_tensorAssoc_symm hIK hIJ hKJ))
        (valPres_tensorName (valPres_swapPoint hIK hKI) valPres_id)
    have hR : ValPres (fun y : (Iface.tensor (Iface.tensor I J hIJ) K
          (NameSet.dunion_disjoint_left hIJ hIK hJK)).names.Elt =>
        (IfaceIso.tensorAssoc K I J hKI hKJ hIJ).symm.nameTo
          (LinkGraph.swapPoint (NameSet.dunion_disjoint_left hIJ hIK hJK)
            (NameSet.disjoint_comm (NameSet.dunion_disjoint_left hIJ hIK hJK)) y)) :=
      valPres_comp (valPres_swapPoint _ _) (valPres_tensorAssoc_symm hKI hKJ hIJ)
    exact (hL x).trans (hR x).symm

end Bg

end Bigraph
