/-
  **Reaction** — TR-580's Def 12.1, on abstract bigraphs.

  [JM04, Def. 12.1], in outline: a ground rule `(r, r′)` is a pair of
  ground bigraphs with a common outer face.  For a set of ground rules,
  reaction `⊿` on agents is the smallest relation that is closed under
  support equivalence (≏) and contains `D◦r ⊿ D◦r′` for every ground rule
  `(r, r′)` and every active context `D`.

  Here the relation is on TR-580's abstract bigraphs (`Abstract`, the
  ≎-classes), so closure under ≏, and under discarding idle edges, is not
  a clause to state: it is the quotient.  A rule set is any predicate on
  ground rules, so infinite families (one rule per channel name, say) are
  allowed, as TR-580 allows them.

  Activity (Def 7.3): a site `s` of `A` is active when every node `v`
  above it (`v > s`) has an active control.  A context is active when all
  its sites are; reaction
  happens only under active nodes.  Activity is the signature's: a control
  is active exactly when it is not passive (`Sig.passive`).

  Reaction is closed under active contexts (`React.comp`), because a
  composite of active contexts is active (`Active.comp`).  Parametric
  rules generate ground rules from parameters; instantiation is functorial
  (`inst_id`, `inst_comp`).
-/
import Bigraph.Laws

namespace Bigraph.Bg

open Bigraph

variable {Ctrl Name : Type} {S : Sig Ctrl} {I J K : Iface Name}

/-! ## Activity -/

/-- **`v` is above the place `w`**: `v` is its parent, or above its parent. -/
inductive Anc (G : Bg S I J) (v : G.V) : Place I.width G.V → Prop
  | parent {w} : G.prnt w = .inl v → Anc G v w
  | up {w u} : G.prnt w = .inl u → Anc G v (.inr u) → Anc G v w

/-- A node is active when its control is not passive. -/
def NodeActive (G : Bg S I J) (v : G.V) : Prop := S.passive (G.ctrl v) = false

/-- **An active site** (Def 7.3): every node above it is active. -/
def SiteActive (G : Bg S I J) (s : Fin I.width) : Prop :=
  ∀ v, Anc G v (.inl s) → G.NodeActive v

/-- **An active context**: active at every site. -/
def Active (G : Bg S I J) : Prop := ∀ s, G.SiteActive s

/-- Nothing is above a site whose parent is a root. -/
theorem not_anc_of_root (G : Bg S I J) {s : Fin I.width} {r : Fin J.width}
    (h : G.prnt (.inl s) = .inr r) (v : G.V) : ¬ G.Anc v (.inl s) := by
  intro ha
  cases ha with
  | parent hp => rw [h] at hp; cases hp
  | up hp _ => rw [h] at hp; cases hp

/-- **A flat context is active**: one whose every site sits directly in a
    region, with no node above it. -/
theorem active_of_flat (G : Bg S I J) (h : ∀ s, ∃ r, G.prnt (.inl s) = .inr r) :
    G.Active := by
  intro s v hv
  obtain ⟨r, hr⟩ := h s
  exact absurd hv (G.not_anc_of_root hr v)

/-- The identity is active. -/
theorem active_id (I : Iface Name) : (id' S I).Active :=
  active_of_flat _ (fun s => ⟨s, rfl⟩)

/-- A wiring is active: it has no nodes. -/
theorem active_wiring (σ : Fin I.width → Fin J.width) (τ : I.names.Elt → J.names.Elt) :
    (wiring S σ τ).Active :=
  fun _ v _ => (v : Empty).elim

/-! ### Activity of a composite

In `H ◦ G` a site of `G` climbs through `G`'s nodes to a root of `G`, which
is a site of `H`, and on through `H`'s nodes.  So every node above it is a
node above it in `G` or a node above a site in `H`. -/

/-- A place of `G`, seen in `H ◦ G`, has the parent it has in `G`, carried
    on into `H` when that parent is a root. -/
theorem comp_prnt_inner (H : Bg S J K) (G : Bg S I J) (w : Place I.width G.V) :
    (comp H G).prnt (PlaceGraph.mapPlace Sum.inl w) = PlaceGraph.liftL H.toPlace (G.prnt w) := by
  cases w <;> rfl

/-- Above a node of `H`, in `H ◦ G`, are only nodes of `H` above it in `H`. -/
theorem anc_comp_outer (H : Bg S J K) (G : Bg S I J) {x : (comp H G).V}
    {w : Place I.width (comp H G).V} (h : (comp H G).Anc x w) :
    ∀ v : H.V, w = .inr (.inr v) → ∃ u, x = .inr u ∧ H.Anc u (.inr v) := by
  induction h with
  | parent hp =>
      rintro v rfl
      change PlaceGraph.liftR G.V (H.prnt (.inr v)) = .inl x at hp
      cases hH : H.prnt (.inr v) with
      | inl u =>
          rw [hH] at hp
          simp only [PlaceGraph.liftR] at hp
          replace hp := Sum.inl.inj hp
          exact ⟨u, hp.symm, .parent hH⟩
      | inr r => rw [hH] at hp; simp [PlaceGraph.liftR] at hp
  | up hp _ ih =>
      rintro v rfl
      change PlaceGraph.liftR G.V (H.prnt (.inr v)) = .inl _ at hp
      cases hH : H.prnt (.inr v) with
      | inl u =>
          rw [hH] at hp
          simp only [PlaceGraph.liftR] at hp
          replace hp := Sum.inl.inj hp
          subst hp
          obtain ⟨y, hy, hya⟩ := ih u rfl
          exact ⟨y, hy, .up hH hya⟩
      | inr r => rw [hH] at hp; simp [PlaceGraph.liftR] at hp

/-- Above a place of `G`, in `H ◦ G`, is a node of `G` above it in `G`, or a
    node of `H` above a site of `H`. -/
theorem anc_comp_inner (H : Bg S J K) (G : Bg S I J) {x : (comp H G).V}
    {w : Place I.width (comp H G).V} (h : (comp H G).Anc x w) :
    ∀ w' : Place I.width G.V, w = PlaceGraph.mapPlace Sum.inl w' →
      (∃ v, x = .inl v ∧ G.Anc v w') ∨ (∃ r u, x = .inr u ∧ H.Anc u (.inl r)) := by
  induction h with
  | parent hp =>
      rintro w' rfl
      replace hp := (comp_prnt_inner H G w').symm.trans hp
      cases hG : G.prnt w' with
      | inl v =>
          rw [hG] at hp
          simp only [PlaceGraph.liftL] at hp
          replace hp := Sum.inl.inj hp
          exact .inl ⟨v, hp.symm, .parent hG⟩
      | inr r =>
          rw [hG] at hp
          change PlaceGraph.liftR G.V (H.prnt (.inl r)) = .inl x at hp
          cases hH : H.prnt (.inl r) with
          | inl u =>
              rw [hH] at hp
              simp only [PlaceGraph.liftR] at hp
              replace hp := Sum.inl.inj hp
              exact .inr ⟨r, u, hp.symm, .parent hH⟩
          | inr r' => rw [hH] at hp; simp [PlaceGraph.liftR] at hp
  | up hp ha ih =>
      rintro w' rfl
      replace hp := (comp_prnt_inner H G w').symm.trans hp
      cases hG : G.prnt w' with
      | inl v =>
          rw [hG] at hp
          simp only [PlaceGraph.liftL] at hp
          replace hp := Sum.inl.inj hp
          subst hp
          rcases ih (.inr v) rfl with ⟨y, hy, hya⟩ | hr
          · exact .inl ⟨y, hy, .up hG hya⟩
          · exact .inr hr
      | inr r =>
          rw [hG] at hp
          change PlaceGraph.liftR G.V (H.prnt (.inl r)) = .inl _ at hp
          cases hH : H.prnt (.inl r) with
          | inl u =>
              rw [hH] at hp
              simp only [PlaceGraph.liftR] at hp
              replace hp := Sum.inl.inj hp
              subst hp
              obtain ⟨y, hy, hya⟩ := anc_comp_outer H G ha u rfl
              exact .inr ⟨r, y, hy, .up hH hya⟩
          | inr r' => rw [hH] at hp; simp [PlaceGraph.liftR] at hp

/-- **A composite of active contexts is active.** -/
theorem Active.comp {H : Bg S J K} {G : Bg S I J} (hH : H.Active) (hG : G.Active) :
    (Bg.comp H G).Active := by
  intro s x hx
  rcases anc_comp_inner H G hx (.inl s) rfl with ⟨v, rfl, hv⟩ | ⟨r, u, rfl, hu⟩
  · exact hG s v hv
  · exact hH r u hu

/-! ## Ground rules and the reaction relation -/

/-- **A ground reaction rule** (Def 12.1): two agents with the same outer
    face. -/
structure GroundRule (S : Sig Ctrl) (Name : Type) where
  {J : Iface Name}
  redex : Bg S Iface.origin J
  reactum : Bg S Iface.origin J

/-- A set of ground rules: any predicate, so infinite families are allowed. -/
abbrev Rules (S : Sig Ctrl) (Name : Type) : Type 1 := GroundRule S Name → Prop

/-- **Reaction**, `a ⊿ b` (Def 12.1): `a` is the class of `D ◦ r` and `b`
    the class of `D ◦ r'` for a rule `(r, r')` and an active context `D`.
    Closure under ≏ and ≎ is the quotient's. -/
def React (R : Rules S Name) (a b : Abstract S Name) : Prop :=
  ∃ (ρ : GroundRule S Name) (K : Iface Name) (D : Bg S ρ.J K),
    R ρ ∧ D.Active ∧ a = Abstract.mk (comp D ρ.redex) ∧ b = Abstract.mk (comp D ρ.reactum)

/-- **A rule reacts on its own**, in the identity context. -/
theorem React.of_rule {R : Rules S Name} {ρ : GroundRule S Name} (h : R ρ) :
    React R (Abstract.mk ρ.redex) (Abstract.mk ρ.reactum) :=
  ⟨ρ, ρ.J, id' S ρ.J, h, active_id ρ.J,
    (Abstract.id_comp ρ.redex).symm, (Abstract.id_comp ρ.reactum).symm⟩

/-- **A rule reacts in any active context.** -/
theorem React.in_context {R : Rules S Name} {ρ : GroundRule S Name} (h : R ρ)
    {K : Iface Name} (D : Bg S ρ.J K) (hD : D.Active) :
    React R (Abstract.mk (comp D ρ.redex)) (Abstract.mk (comp D ρ.reactum)) :=
  ⟨ρ, K, D, h, hD, rfl, rfl⟩

section Closure

variable [DecidableEq Name]

/-- Abstract composition is undefined across faces that differ as sets. -/
theorem Abstract.comp_mk_none {I J J' K : Iface Name} (H : Bg S J' K) (G : Bg S I J)
    (h : ¬ SameIface J J') : Abstract.comp (Abstract.mk H) (Abstract.mk G) = none := by
  show (compOpt ⟨J', K, H⟩ ⟨I, J, G⟩).map _ = _
  unfold compOpt
  rw [dif_neg h]
  rfl

/-- Composing on the left respects equality of abstract classes. -/
theorem Abstract.mk_comp_right (E : Bg S J K) {Y Y' : Bg S I J}
    (h : Abstract.mk Y = Abstract.mk Y') :
    Abstract.mk (Bg.comp E Y) = Abstract.mk (Bg.comp E Y') :=
  Option.some.inj ((Abstract.comp_mk E Y).symm.trans (by rw [h, Abstract.comp_mk]))

/-- **Reaction is closed under active contexts** (the closure Def 12.1
    builds in): if `a ⊿ b` and `E` is active, then `E ◦ a ⊿ E ◦ b`, where
    both composites are defined. -/
theorem React.comp {R : Rules S Name} {a b a' b' : Abstract S Name} (h : React R a b)
    (E : Bg S J K) (hE : E.Active)
    (ha : Abstract.comp (Abstract.mk E) a = some a')
    (hb : Abstract.comp (Abstract.mk E) b = some b') : React R a' b' := by
  obtain ⟨ρ, K', D, hR, hD, rfl, rfl⟩ := h
  by_cases hs : SameIface K' J
  · rw [Abstract.comp_mk_same E _ hs] at ha hb
    cases ha
    cases hb
    let W := ofIfaceIso S (IfaceIso.ofMem hs.1 hs.2)
    refine ⟨ρ, K, Bg.comp E (Bg.comp W D), hR,
      hE.comp ((active_wiring _ _).comp hD), ?_, ?_⟩
    · exact (Abstract.mk_comp_right E (Abstract.comp_assoc W D ρ.redex)).trans
        (Abstract.comp_assoc E (Bg.comp W D) ρ.redex)
    · exact (Abstract.mk_comp_right E (Abstract.comp_assoc W D ρ.reactum)).trans
        (Abstract.comp_assoc E (Bg.comp W D) ρ.reactum)
  · rw [Abstract.comp_mk_none E _ hs] at ha
    cases ha

/-- …in concrete form: `G ⊿ G'` gives `E ◦ G ⊿ E ◦ G'` for active `E`. -/
theorem React.comp_mk {R : Rules S Name} {G G' : Bg S Iface.origin J}
    (h : React R (Abstract.mk G) (Abstract.mk G')) (E : Bg S J K) (hE : E.Active) :
    React R (Abstract.mk (Bg.comp E G)) (Abstract.mk (Bg.comp E G')) :=
  h.comp E hE (Abstract.comp_mk E G) (Abstract.comp_mk E G')

end Closure

/-! ## Parametric rules

Def 12.1: a parametric rule `(R, R′, ϱ)` generates, from each parameter
`d`, the ground rule `((id_X ⊗ R) ◦ d, (id_X ⊗ R′) ◦ ϱ(d))`, where the
instantiation `ϱ : m′ → m` copies or discards the parameter's regions.

**First form, chosen to be direct in Lean.**  TR-580 takes `d` DISCRETE
(every name has exactly one point) and lets the context supply any
sharing; here `d` is any agent with no used edge, and the rule shares the
parameter's names with the redex's through `∥`.  Copying then shares open
links and never duplicates a closed one, which is the reading TR-580's
discreteness constraint enforces (TR-580 §12, the replication example).
That the two forms generate the same reactions is OPEN. -/

section Param

variable {X : NameSet Name}

/-- The region a node lies in, found by climbing parents.  Terminates by
    acyclicity; noncomputable because `WellFounded.fix` is, but it uses no
    axiom. -/
noncomputable def root (d : Bg S I J) : d.V → Fin J.width :=
  (WellFounded.intro d.acyclic).fix fun v ih =>
    match h : d.prnt (.inr v) with
    | .inl u => ih u h
    | .inr r => r

/-- A node lies in its parent's region. -/
theorem root_parent (d : Bg S I J) {v u : d.V} (h : d.prnt (.inr v) = .inl u) :
    d.root u = d.root v := by
  conv => rhs; unfold root; rw [WellFounded.fix_eq]
  dsimp only
  split
  next u' h' => rw [h] at h'; cases h'; rfl
  next r h' => rw [h] at h'; cases h'

/-- A node at the top of region `r` lies in region `r`. -/
theorem root_top (d : Bg S I J) {v : d.V} {r : Fin J.width} (h : d.prnt (.inr v) = .inr r) :
    d.root v = r := by
  unfold root
  rw [WellFounded.fix_eq]
  dsimp only
  split
  next u' h' => rw [h] at h'; cases h'
  next r' h' => rw [h] at h'; cases h'; rfl

/-- A parameter has no used edge: every port is linked to a name. -/
def NoEdges (d : Bg S I J) : Prop := ∀ e, ¬ d.EdgeUsed e

/-- The nodes of the instance: a copy of region `ϱ j`'s nodes for each `j`. -/
def InstV {m m' : Nat} (ϱ : Fin m' → Fin m) (d : Bg S Iface.origin ⟨m, X⟩) : Type :=
  (j : Fin m') × {v : d.V // d.root v = ϱ j}

noncomputable def instFin {m m' : Nat} (ϱ : Fin m' → Fin m) (d : Bg S Iface.origin ⟨m, X⟩) :
    Finite (InstV ϱ d) :=
  letI := d.finV.decEq
  { elems := (List.finRange m').flatMap fun j =>
      d.finV.elems.filterMap fun v =>
        if h : d.root v = ϱ j then some ⟨j, ⟨v, h⟩⟩ else none
    complete := by
      rintro ⟨j, ⟨v, h⟩⟩
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
      refine List.mem_filterMap.mpr ⟨v, d.finV.complete v, ?_⟩
      rw [dif_pos h]
    nodup := by
      refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
      · intro j _
        refine List.Pairwise.filterMap _ ?_ d.finV.nodup
        intro a a' hne b hb b' hb' heq
        by_cases ha : d.root a = ϱ j
        · by_cases ha' : d.root a' = ϱ j
          · rw [dif_pos ha] at hb; rw [dif_pos ha'] at hb'
            cases hb; cases hb'
            exact hne (congrArg (fun z : InstV ϱ d => z.2.val) heq)
          · rw [dif_neg ha'] at hb'; cases hb'
        · rw [dif_neg ha] at hb; cases hb
      · refine (List.nodup_finRange m').imp ?_
        intro j j' hne x hx y hy heq
        subst heq
        obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hx
        obtain ⟨v', _, hv'⟩ := List.mem_filterMap.mp hy
        by_cases h : d.root v = ϱ j
        · by_cases h' : d.root v' = ϱ j'
          · rw [dif_pos h] at hv; rw [dif_pos h'] at hv'
            exact hne ((congrArg Sigma.fst (Option.some.inj hv)).trans
              (congrArg Sigma.fst (Option.some.inj hv')).symm)
          · rw [dif_neg h'] at hv'; cases hv'
        · rw [dif_neg h] at hv; cases hv
    decEq := fun a b =>
      decidable_of_iff (a.1 = b.1 ∧ a.2.val = b.2.val) (by
        obtain ⟨j, v, hv⟩ := a
        obtain ⟨j', v', hv'⟩ := b
        constructor
        · rintro ⟨rfl, h⟩
          simp only at h
          subst h
          rfl
        · intro h
          cases h
          exact ⟨rfl, rfl⟩) }

/-- **The instance `ϱ(d)`**: region `j` holds a copy of region `ϱ j` of `d`.
    No edges: `d` has no used edge, so every port links to a name, and the
    copies share those names. -/
noncomputable def inst {m m' : Nat} (ϱ : Fin m' → Fin m) (d : Bg S Iface.origin ⟨m, X⟩)
    (hd : d.NoEdges) : Bg S Iface.origin ⟨m', X⟩ where
  V := InstV ϱ d
  E := Empty
  finV := instFin ϱ d
  finE := PlaceGraph.emptyFin
  ctrl := fun x => d.ctrl x.2.val
  prnt := fun
    | .inl s => s.elim0
    | .inr ⟨j, ⟨v, hv⟩⟩ =>
        match h : d.prnt (.inr v) with
        | .inl u => .inl ⟨j, ⟨u, (d.root_parent h).trans hv⟩⟩
        | .inr _ => .inr j
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨⟨_, ⟨v, _⟩⟩, i⟩ =>
        match h : d.link (.inr ⟨v, i⟩) with
        | .inl e => absurd ⟨_, h⟩ (hd e)
        | .inr y => .inr y
  acyclic := by
    have key : ∀ v, Acc (Above d.prnt) v → ∀ j (hv : d.root v = ϱ j),
        Acc (Above (V := InstV ϱ d) (m := 0) (n := m') fun
          | .inl s => s.elim0
          | .inr ⟨j, ⟨v, hv⟩⟩ =>
              match h : d.prnt (.inr v) with
              | .inl u => .inl ⟨j, ⟨u, (d.root_parent h).trans hv⟩⟩
              | .inr _ => .inr j) ⟨j, ⟨v, hv⟩⟩ := by
      intro v hacc
      induction hacc with
      | intro v _ ih =>
          intro j hv
          constructor
          rintro ⟨j', ⟨u, hu⟩⟩ hab
          unfold Above at hab
          simp only at hab
          split at hab
          next u₀ h =>
            cases hab
            exact ih _ h _ hu
          next => cases hab
    rintro ⟨j, ⟨v, hv⟩⟩
    exact key v (d.acyclic v) j hv
  atomic_childless := by
    rintro ⟨j', ⟨u, hu⟩⟩ w hw
    cases w with
    | inl s => exact s.elim0
    | inr x =>
        obtain ⟨j, ⟨v, hv⟩⟩ := x
        simp only at hw
        split at hw
        next u₀ h =>
          cases hw
          exact d.atomic_childless _ (.inr v) h
        next => cases hw

theorem instV_ext {m : Nat} {d : Bg S Iface.origin ⟨m, X⟩} {u : d.V} {j j' : Fin m}
    (p : d.root u = id j) (p' : d.root u = id j') (h : j = j') :
    (⟨j, ⟨u, p⟩⟩ : InstV id d) = ⟨j', ⟨u, p'⟩⟩ := by
  subst h; rfl

/-- Instantiation by the identity, node by node: a node goes to its copy in
    its own region. -/
noncomputable def instIdEquiv {m : Nat} (d : Bg S Iface.origin ⟨m, X⟩) (hd : d.NoEdges) :
    d ≎ inst id d hd where
  nodeTo := fun v => ⟨d.root v, ⟨v, rfl⟩⟩
  nodeFrom := fun x => x.2.val
  edgeTo := fun x => (hd x.val x.property).elim
  edgeFrom := fun x => x.val.elim
  node_left := fun _ => rfl
  node_right := by
    rintro ⟨j, ⟨v, hv⟩⟩
    simp only [id] at hv
    subst hv
    rfl
  edge_left := fun x => (hd x.val x.property).elim
  edge_right := fun x => x.val.elim
  ctrl_eq := fun _ => rfl
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact s.elim0
    | inr v =>
        dsimp only [inst, PlaceGraph.mapPlace]
        split
        next u h =>
          conv => rhs; rw [h]
          exact congrArg Sum.inl (instV_ext _ _ (d.root_parent h).symm)
        next r h =>
          conv => rhs; rw [h]
          exact congrArg Sum.inr (d.root_top h)
  link_edge := fun p _ _ e he => (hd e ⟨p, he⟩).elim
  link_name := by
    intro p q hpq y hy
    cases hpq with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port v w hvw i j hij =>
        subst hvw
        have hij' : i = j := Fin.ext hij
        subst hij'
        dsimp only [inst]
        split
        next e h => exact (hd e ⟨_, h⟩).elim
        next y' h => rw [hy] at h; exact congrArg Sum.inr (Sum.inr.inj h).symm

/-- **Instantiating by the identity changes nothing.** -/
theorem inst_id {m : Nat} (d : Bg S Iface.origin ⟨m, X⟩) (hd : d.NoEdges) :
    Abstract.mk (inst id d hd) = Abstract.mk d :=
  Quotient.sound (StrictEquiv.toSetEquiv (.mk ⟨(instIdEquiv d hd).symm.toLeaned⟩))

/-! ### How an instance computes -/

section InstLemmas

variable {m m' : Nat} (ϱ : Fin m' → Fin m) (d : Bg S Iface.origin ⟨m, X⟩) (hd : d.NoEdges)

/-- An instance has no edges. -/
theorem inst_noEdges : (inst ϱ d hd).NoEdges := fun e => (e.elim : False).elim

/-- A copied node's parent is the copy of its parent… -/
theorem inst_prnt_node {j : Fin m'} {v u : d.V} (hv : d.root v = ϱ j)
    (h : d.prnt (.inr v) = .inl u) :
    (inst ϱ d hd).prnt (.inr ⟨j, ⟨v, hv⟩⟩) = .inl ⟨j, ⟨u, (d.root_parent h).trans hv⟩⟩ := by
  dsimp only [inst]
  split
  next u' h' => rw [h] at h'; cases h'; rfl
  next r h' => rw [h] at h'; cases h'

/-- …and a copy of a node at the top of region `ϱ j` is at the top of
    region `j`. -/
theorem inst_prnt_top {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) {r : Fin m}
    (h : d.prnt (.inr v) = .inr r) :
    (inst ϱ d hd).prnt (.inr ⟨j, ⟨v, hv⟩⟩) = .inr j := by
  dsimp only [inst]
  split
  next u' h' => rw [h] at h'; cases h'
  next r' h' => rfl

/-- A copied port links to the name the original links to. -/
theorem inst_link {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) (i : Fin (S.ar (d.ctrl v)))
    {y : X.Elt} (h : d.link (.inr ⟨v, i⟩) = .inr y) :
    (inst ϱ d hd).link (.inr ⟨⟨j, ⟨v, hv⟩⟩, i⟩) = .inr y := by
  dsimp only [inst]
  split
  next e h' => exact (hd e ⟨_, h'⟩).elim
  next y' h' => rw [h] at h'; cases h'; rfl

/-- **The copy in region `j` lies in region `j`.** -/
theorem root_inst (j : Fin m') (v : d.V) (hv : d.root v = ϱ j) :
    (inst ϱ d hd).root ⟨j, ⟨v, hv⟩⟩ = j := by
  induction d.acyclic v with
  | intro v _ ih =>
      cases h : d.prnt (.inr v) with
      | inl u =>
          rw [← root_parent _ (inst_prnt_node ϱ d hd hv h)]
          exact ih u h _
      | inr r => exact root_top _ (inst_prnt_top ϱ d hd hv h)

end InstLemmas

/-- **Instantiating twice is instantiating once, by the composite map**,
    node by node: the copy in region `j` of the copy in region `ϱ j` is the
    copy in region `j` of the original. -/
noncomputable def instCompEquiv {m m' m'' : Nat} (ϱ : Fin m'' → Fin m') (ϱ' : Fin m' → Fin m)
    (d : Bg S Iface.origin ⟨m, X⟩) (hd : d.NoEdges) :
    inst (fun j => ϱ' (ϱ j)) d hd ≏ inst ϱ (inst ϱ' d hd) (inst_noEdges ϱ' d hd) where
  nodeTo := fun x => ⟨x.1, ⟨⟨ϱ x.1, ⟨x.2.val, x.2.property⟩⟩, root_inst ϱ' d hd _ _ _⟩⟩
  nodeFrom := fun x => ⟨x.1, ⟨x.2.val.2.val, x.2.val.2.property.trans
    (congrArg ϱ' ((root_inst ϱ' d hd _ _ _).symm.trans x.2.property))⟩⟩
  edgeTo := fun e => e.elim
  edgeFrom := fun e => e.elim
  node_left := fun _ => rfl
  node_right := by
    rintro ⟨j, ⟨⟨j', ⟨v, hv⟩⟩, h⟩⟩
    have hj : j' = ϱ j := (root_inst ϱ' d hd j' v hv).symm.trans h
    subst hj
    rfl
  edge_left := fun e => e.elim
  edge_right := fun e => e.elim
  ctrl_eq := fun _ => rfl
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact s.elim0
    | inr x =>
        obtain ⟨j, ⟨v, hv⟩⟩ := x
        cases h : d.prnt (.inr v) with
        | inl u =>
            have h1 := inst_prnt_node ϱ' d hd hv h
            show (inst ϱ (inst ϱ' d hd) _).prnt (.inr ⟨j, ⟨⟨ϱ j, ⟨v, hv⟩⟩, _⟩⟩)
              = PlaceGraph.mapParent _ ((inst _ d hd).prnt (.inr ⟨j, ⟨v, hv⟩⟩))
            rw [inst_prnt_node ϱ (inst ϱ' d hd) _ _ h1, inst_prnt_node _ d hd _ h]
            rfl
        | inr r =>
            have h1 := inst_prnt_top ϱ' d hd hv h
            show (inst ϱ (inst ϱ' d hd) _).prnt (.inr ⟨j, ⟨⟨ϱ j, ⟨v, hv⟩⟩, _⟩⟩)
              = PlaceGraph.mapParent _ ((inst _ d hd).prnt (.inr ⟨j, ⟨v, hv⟩⟩))
            rw [inst_prnt_top ϱ (inst ϱ' d hd) _ _ h1, inst_prnt_top _ d hd _ h]
            rfl
  link_eq := by
    intro p q hpq
    cases hpq with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port x y hxy i i' hii =>
        subst hxy
        obtain ⟨j, ⟨v, hv⟩⟩ := x
        have hi : i = i' := Fin.ext hii
        subst hi
        cases hl : d.link (.inr ⟨v, i⟩) with
        | inl e => exact (hd e ⟨_, hl⟩).elim
        | inr y =>
            rw [inst_link ϱ (inst ϱ' d hd) _ _ _ (inst_link ϱ' d hd _ _ hl),
              inst_link _ d hd _ _ hl]
            rfl

/-- **Instantiation is functorial**: `ϱ(ϱ′(d)) = (ϱ′ ∘ ϱ)(d)`.  With
    `inst_id`, copying and discarding compose as maps of positions do. -/
theorem inst_comp {m m' m'' : Nat} (ϱ : Fin m'' → Fin m') (ϱ' : Fin m' → Fin m)
    (d : Bg S Iface.origin ⟨m, X⟩) (hd : d.NoEdges) :
    Abstract.mk (inst ϱ (inst ϱ' d hd) (inst_noEdges ϱ' d hd))
      = Abstract.mk (inst (fun j => ϱ' (ϱ j)) d hd) :=
  (Abstract.sound (instCompEquiv ϱ ϱ' d hd)).symm

/-- **A parametric rule** `(R, R′, ϱ)` for pure bigraphs (Def 12.1 and its
    footnote 7: inner faces `m` and `m′`, instantiation `ϱ : m′ → m`). -/
structure PRule (S : Sig Ctrl) (Name : Type) where
  {m m' : Nat}
  {J : Iface Name}
  redex : Bg S (Iface.ofWidth m) J
  reactum : Bg S (Iface.ofWidth m') J
  ϱ : Fin m' → Fin m

/-- **The ground rule a parameter generates**:
    `((R ∥ id_X) ◦ d, (R′ ∥ id_X) ◦ ϱ(d))`. -/
noncomputable def PRule.ground (P : PRule S Name) [DecidableEq Name] {X : NameSet Name}
    (d : Bg S Iface.origin ⟨P.m, X⟩) (hd : d.NoEdges) : GroundRule S Name where
  J := Iface.par P.J (Iface.ofNames X)
  redex := comp (par P.redex (id' S (Iface.ofNames X))
    (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil))) d
  reactum := comp (par P.reactum (id' S (Iface.ofNames X))
    (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil))) (inst P.ϱ d hd)

/-- **The ground rules of a set of parametric rules.** -/
def PRule.rules [DecidableEq Name] (Ps : PRule S Name → Prop) : Rules S Name :=
  fun ρ => ∃ (P : PRule S Name) (X : NameSet Name) (d : Bg S Iface.origin ⟨P.m, X⟩)
    (hd : d.NoEdges), Ps P ∧ ρ = P.ground d hd

end Param

/-! ## Examples: activity is the signature's

A two-control signature, one active and one passive, each with a site
inside.  Reaction can enter the first and not the second. -/

namespace Examples

inductive C | act | pas

/-- `act` is active, `pas` is passive; neither is atomic. -/
def sig : Sig C where
  ar := fun _ => 0
  atomic := fun _ => false
  active := fun c _ => match c with | .act => true | .pas => false

/-- One node of control `c` with one site inside it. -/
def box (c : C) : Bg sig (Iface.ofWidth (Name := Nat) 1) (Iface.ofWidth 1) where
  V := Unit
  E := Empty
  finV := LinkGraph.unitFin
  finE := PlaceGraph.emptyFin
  ctrl := fun _ => c
  prnt := fun
    | .inl _ => .inl ()
    | .inr _ => .inr ⟨0, Nat.one_pos⟩
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨_, i⟩ => i.elim0
  acyclic := fun v => ⟨v, fun _ h => nomatch h⟩
  atomic_childless := fun _ _ _ => rfl

/-- Reaction may happen inside an active node… -/
theorem box_act_active : (box .act).Active := by
  intro s v _
  rfl

/-- …and not inside a passive one. -/
theorem box_pas_not_active : ¬ (box .pas).Active := by
  intro h
  have := h ⟨0, Nat.one_pos⟩ () (.parent rfl)
  cases this

/-- Activity survives composition (`Active.comp`)… -/
theorem box_act_act_active : (comp (box .act) (box .act)).Active :=
  box_act_active.comp box_act_active

/-- …and a passive node two levels up still blocks: the site's parent is
    the active inner box, and above that is the passive outer one. -/
theorem box_pas_act_not_active : ¬ (comp (box .pas) (box .act)).Active := by
  intro h
  have := h ⟨0, Nat.one_pos⟩ (.inr ()) (.up rfl (.parent rfl))
  cases this

end Examples

end Bigraph.Bg

namespace Bigraph

/-- `a ⟶[R] a'`: `a` reacts to `a'` under the rules `R` (`Bg.React`). -/
scoped notation:50 a:51 " ⟶[" R "] " b:51 => Bg.React R a b

end Bigraph

/-! ## Axiom pins -/









