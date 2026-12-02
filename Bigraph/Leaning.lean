/-
  Lean-support equivalence, with the gate watched failing.

  `Bigraph/Spm.lean` defines `≎` and proves BiCoq's stated lemma
  `G ≏ H ⟹ G ≎ H`.  On its own that is worthless evidence: if ≎ were
  merely ≏ under another name, the implication would still hold and the
  whole point of leaning — that equivalence disregards idle edges
  ([BiCoq, §2.2.5]) — would be unproved.

  So this file exhibits the separating pair.  Two bigraphs that differ by
  exactly one idle edge are shown to be `≎`, and NOT `≏`.
-/
import Bigraph.Spm

namespace Bigraph
namespace Leaning

variable {Ctrl Name : Type}

/-- `id_I` with one edge that nothing links to — TR-580's idle edge, which
    §8 notes can arise from composition. -/
def idleEdge (S : Sig Ctrl) (I : Iface Name) : Bg S I I where
  V := Empty
  E := Unit
  finV := PlaceGraph.emptyFin
  finE := LinkGraph.unitFin
  ctrl := fun v => v.elim
  prnt := fun w => match w with | .inl s => .inr s | .inr v => v.elim
  link := fun p => match p with | .inl x => .inr x | .inr ⟨v, _⟩ => v.elim
  acyclic := fun v => v.elim
  atomic_childless := by intro v; exact v.elim

/-- **The edge really is idle**: no point links to it. -/
theorem idle_not_used (S : Sig Ctrl) (I : Iface Name) :
    ¬ Bg.EdgeUsed (idleEdge S I) () := by
  rintro ⟨p, hp⟩
  cases p with
  | inl x =>
      have h : (Sum.inr x : Unit ⊕ I.names.Elt) = Sum.inl () := hp
      simp at h
  | inr q => exact q.1.elim

/-- **They ARE lean-support equivalent** — neither has a used edge, so the
    required bijection is between two empty types. -/
def id_lean_idle (S : Sig Ctrl) (I : Iface Name) : Bg.id' S I ≎ idleEdge S I where
  nodeTo := fun v => v.elim
  nodeFrom := fun v => v.elim
  edgeTo := fun x => x.val.elim
  edgeFrom := fun y => (idle_not_used S I y.property).elim
  node_left := fun v => v.elim
  node_right := fun v => v.elim
  edge_left := fun x => x.val.elim
  edge_right := fun y => (idle_not_used S I y.property).elim
  ctrl_eq := fun v => v.elim
  prnt_eq := by intro w; cases w with | inl _ => rfl | inr v => exact v.elim
  link_edge := by intro _ _ _ e _; exact e.elim
  link_name := by
    intro p q hpq y hy
    cases hpq with
    | name x z hxz =>
        subst hxz
        exact congrArg Sum.inr (Sum.inr.inj hy)
    | port v _ _ _ _ _ => exact v.elim

/-- **…but they are NOT support equivalent.**  `≏` demands a bijection of
    ALL edges, and there is no map `Unit → Empty`.

    This is the half of the gate that matters.  With it, `id_lean_idle`
    above is evidence that ≎ genuinely ignores idle edges; without it, it
    would be evidence of nothing. -/
theorem not_support_equiv (S : Sig Ctrl) (I : Iface Name) :
    ¬ Nonempty (Bg.id' S I ≏ idleEdge S I) := by
  rintro ⟨e⟩
  exact (e.edgeFrom ()).elim

/-- And therefore **≎ is strictly weaker than ≏**, which is the whole
    content of leaning. -/
theorem lean_strictly_weaker :
    (∃ (S : Sig Empty) (I : Iface Empty) (G H : Bg S I I),
        Nonempty (G ≎ H) ∧ ¬ Nonempty (G ≏ H)) :=
  ⟨LinkGraph.noCtrlSig, Iface.origin, _, _,
   ⟨id_lean_idle LinkGraph.noCtrlSig Iface.origin⟩,
   not_support_equiv LinkGraph.noCtrlSig Iface.origin⟩

/-! ## The axiom pin

The convention here: PROVED means sorry-free with a pinned axiom set.  The
whole of leaning sits on `propext` alone — no `Quot.sound`, no
`Classical.choice`.  That is the point of stating "used" positively: the
predicate eliminates into data without choice, and nothing here needs a
quotient. -/





end Leaning
end Bigraph
