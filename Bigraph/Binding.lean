/-
  **Bound links and their copies** — what replication needs from binding
  bigraphs, as pure bigraphs with a discipline.

  Jensen and Milner ([JM04, §12, p. 77]) observe that a link private to
  each replica of a parameter `a` has to be bound in `a`; closing it is
  not enough.  Jensen ([Jen06, §7.3]) makes this work for the
  π-calculus with replication: restriction is an atomic `res` node
  with one OUTWARD-binding port, whose scope is the node's parent.

  Jensen's binding bigraph (his Def 4.20) IS a pure bigraph, subject to a
  scope rule: binding ports are ordinary ports, and a link is BOUND when
  it contains a binder.  An edge may be bound.  Discreteness constrains
  free links only (TR-580 p. 75 says it leaves bound links
  unconstrained), so a parameter may carry bound edges, and the instance copies a
  region together with the edges bound in it (Jensen Def 5.2: the copies
  of a discrete prime are separate support instances).

  Here, for outward binding only:

  * `OutBind S` says which ports of which controls bind outward;
  * a parameter is `BDiscrete` when every edge it uses is bound in it, its
    binders bind edges, and every edge lies within one region (the part of
    the scope rule that copying needs);
  * `instB ϱ d` copies region `ϱ j` of `d`, nodes and edges, into region
    `j`: each copy has its own edges, and the copies share names;
  * `PRule.rulesB ob Ps` are the ground rules of the parametric rules `Ps`
    for binding-discrete parameters.

  The rest is unchanged: reaction (`React`) is over all pure bigraphs, so
  a rule set from `rulesB` is an ordinary rule set.
-/
import Bigraph.React

namespace Bigraph.Bg

variable {Ctrl Name : Type} {S : Sig Ctrl} {X : NameSet Name}

/-- **Outward-binding ports** (Jensen, Def 4.19, with no inward binding):
    for each control, which of its ports bind.  The scope of an outward
    binder is its node's parent. -/
abbrev OutBind (S : Sig Ctrl) : Type := (c : Ctrl) → Fin (S.ar c) → Bool

/-- **A binding-discrete parameter**: every edge it uses is bound in it
    (free links are names), every binder of it binds an edge, and every
    edge lies in one region, `reg`. -/
structure BDiscrete (ob : OutBind S) {m : Nat} (d : Bg S Iface.origin ⟨m, X⟩) where
  reg : d.E → Fin m
  loc : ∀ (v : d.V) (i : Fin (S.ar (d.ctrl v))) (e : d.E),
    d.link (.inr ⟨v, i⟩) = .inl e → d.root v = reg e
  bound : ∀ e, d.EdgeUsed e →
    ∃ (v : d.V) (i : Fin (S.ar (d.ctrl v))), ob (d.ctrl v) i = true ∧ d.link (.inr ⟨v, i⟩) = .inl e
  binds : ∀ (v : d.V) (i : Fin (S.ar (d.ctrl v))), ob (d.ctrl v) i = true →
    ∃ e, d.link (.inr ⟨v, i⟩) = .inl e

/-- A finite sigma of subtypes. -/
def sigmaFin {A : Type} {m m' : Nat} (ϱ : Fin m' → Fin m) (a : Finite A) (f : A → Fin m) :
    Finite ((j : Fin m') × {x : A // f x = ϱ j}) :=
  letI := a.decEq
  { elems := (List.finRange m').flatMap fun j =>
      a.elems.filterMap fun x => if h : f x = ϱ j then some ⟨j, ⟨x, h⟩⟩ else none
    complete := by
      rintro ⟨j, ⟨x, h⟩⟩
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
      refine List.mem_filterMap.mpr ⟨x, a.complete x, ?_⟩
      rw [dif_pos h]
    nodup := by
      refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
      · intro j _
        refine List.Pairwise.filterMap _ ?_ a.nodup
        intro x x' hne b hb b' hb' heq
        by_cases hx : f x = ϱ j
        · by_cases hx' : f x' = ϱ j
          · rw [dif_pos hx] at hb; rw [dif_pos hx'] at hb'
            cases hb; cases hb'
            exact hne (congrArg (fun z : (j : Fin m') × {x : A // f x = ϱ j} => z.2.val) heq)
          · rw [dif_neg hx'] at hb'; cases hb'
        · rw [dif_neg hx] at hb; cases hb
      · refine (List.nodup_finRange m').imp ?_
        intro j j' hne x hx y hy heq
        subst heq
        obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hx
        obtain ⟨v', _, hv'⟩ := List.mem_filterMap.mp hy
        by_cases h : f v = ϱ j
        · by_cases h' : f v' = ϱ j'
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

section InstB

variable {ob : OutBind S} {m m' : Nat}

/-- The edges of the instance: a copy of region `ϱ j`'s edges for each `j`. -/
def InstE (ϱ : Fin m' → Fin m) (d : Bg S Iface.origin ⟨m, X⟩) (hb : BDiscrete ob d) : Type :=
  (j : Fin m') × {e : d.E // hb.reg e = ϱ j}

/-- **The instance `ϱ(d)` of a binding-discrete parameter**: region `j`
    holds a copy of region `ϱ j` of `d`, its nodes and its edges.  A port of
    a copy is linked to the copy of its edge, or to its name; so every copy
    has its own bound links, and the copies share their names. -/
noncomputable def instB (ϱ : Fin m' → Fin m) (d : Bg S Iface.origin ⟨m, X⟩)
    (hb : BDiscrete ob d) : Bg S Iface.origin ⟨m', X⟩ where
  V := InstV ϱ d
  E := InstE ϱ d hb
  finV := instFin ϱ d
  finE := sigmaFin ϱ d.finE hb.reg
  ctrl := fun x => d.ctrl x.2.val
  prnt := fun
    | .inl s => s.elim0
    | .inr ⟨j, ⟨v, hv⟩⟩ =>
        match h : d.prnt (.inr v) with
        | .inl u => .inl ⟨j, ⟨u, (d.root_parent h).trans hv⟩⟩
        | .inr _ => .inr j
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨⟨j, ⟨v, hv⟩⟩, i⟩ =>
        match h : d.link (.inr ⟨v, i⟩) with
        | .inl e => .inl ⟨j, ⟨e, (hb.loc v i e h).symm.trans hv⟩⟩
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

variable (ϱ : Fin m' → Fin m) (d : Bg S Iface.origin ⟨m, X⟩) (hb : BDiscrete ob d)

/-- A copied node's parent is the copy of its parent… -/
theorem instB_prnt_node {j : Fin m'} {v u : d.V} (hv : d.root v = ϱ j)
    (h : d.prnt (.inr v) = .inl u) :
    (instB ϱ d hb).prnt (.inr ⟨j, ⟨v, hv⟩⟩) = .inl ⟨j, ⟨u, (d.root_parent h).trans hv⟩⟩ := by
  dsimp only [instB]
  split
  next u' h' => rw [h] at h'; cases h'; rfl
  next r h' => rw [h] at h'; cases h'

/-- …and a copy of a node at the top of region `ϱ j` is at the top of
    region `j`. -/
theorem instB_prnt_top {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) {r : Fin m}
    (h : d.prnt (.inr v) = .inr r) :
    (instB ϱ d hb).prnt (.inr ⟨j, ⟨v, hv⟩⟩) = .inr j := by
  dsimp only [instB]
  split
  next u' h' => rw [h] at h'; cases h'
  next r' h' => rfl

/-- A copied port links to the name the original links to… -/
theorem instB_link_name {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) (i : Fin (S.ar (d.ctrl v)))
    {y : X.Elt} (h : d.link (.inr ⟨v, i⟩) = .inr y) :
    (instB ϱ d hb).link (.inr ⟨⟨j, ⟨v, hv⟩⟩, i⟩) = .inr y := by
  dsimp only [instB]
  split
  next e h' => rw [h] at h'; cases h'
  next y' h' => rw [h] at h'; cases h'; rfl

/-- …or to the copy, in its own region, of the edge the original links to. -/
theorem instB_link_edge {j : Fin m'} {v : d.V} (hv : d.root v = ϱ j) (i : Fin (S.ar (d.ctrl v)))
    {e : d.E} (h : d.link (.inr ⟨v, i⟩) = .inl e) :
    (instB ϱ d hb).link (.inr ⟨⟨j, ⟨v, hv⟩⟩, i⟩) =
      .inl ⟨j, ⟨e, (hb.loc v i e h).symm.trans hv⟩⟩ := by
  dsimp only [instB]
  split
  next e' h' => rw [h] at h'; cases h'; rfl
  next y' h' => rw [h] at h'; cases h'

/-- **The copy in region `j` lies in region `j`.** -/
theorem root_instB (j : Fin m') (v : d.V) (hv : d.root v = ϱ j) :
    (instB ϱ d hb).root ⟨j, ⟨v, hv⟩⟩ = j := by
  induction d.acyclic v with
  | intro v _ ih =>
      cases h : d.prnt (.inr v) with
      | inl u =>
          rw [← root_parent _ (instB_prnt_node ϱ d hb hv h)]
          exact ih u h _
      | inr r => exact root_top _ (instB_prnt_top ϱ d hb hv h)

end InstB

/-! ## The ground rules -/

section Ground

variable [DecidableEq Name] {ob : OutBind S}

/-- **The ground rule a binding-discrete parameter generates**:
    `((R ∥ id_X) ◦ d, (R′ ∥ id_X) ◦ ϱ(d))`, the instance copying bound
    edges. -/
noncomputable def PRule.groundB (P : PRule S Name) {X : NameSet Name}
    (d : Bg S Iface.origin ⟨P.m, X⟩) (hb : BDiscrete ob d) : GroundRule S Name where
  J := Iface.par P.J (Iface.ofNames X)
  redex := comp (par P.redex (id' S (Iface.ofNames X))
    (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil))) d
  reactum := comp (par P.reactum (id' S (Iface.ofNames X))
    (ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil))) (instB P.ϱ d hb)

/-- **The ground rules of a set of parametric rules**, for binding-discrete
    parameters. -/
def PRule.rulesB (ob : OutBind S) (Ps : PRule S Name → Prop) : Rules S Name :=
  fun ρ => ∃ (P : PRule S Name) (X : NameSet Name) (d : Bg S Iface.origin ⟨P.m, X⟩)
    (hb : BDiscrete ob d), Ps P ∧ ρ = P.groundB d hb

end Ground

end Bigraph.Bg

/-! ## Axiom bounds -/

