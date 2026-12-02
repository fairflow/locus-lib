/-
  **The CCS check, stage 2: restriction with a place.**  The encoding of
  `Bigraph/CCSFull.lean` makes `νP` an edge, which has no place, so it
  cannot tell `νy !a.P` from `!a.νy P` (`res_rep_agent`), and stage 1 had to
  keep `ν` out of replicated bodies.

  Here `νP` is Jensen's ([Jen06, §7.3]): the edge, as before, and a
  `nu` node beside `P`'s top nodes whose one port binds it.  The port binds
  OUTWARD (`ob`): its scope is the node's parent, so the restriction sits
  where it is written, inside a replicated prefix or outside it.  A rule
  that copies a replicated body copies the `nu` nodes in it, and their
  edges (`Bigraph/Binding.lean`).

  Every other former is encoded as before, and every law of structural
  congruence is again an isomorphism of shapes.  Scope extrusion holds
  because the `nu` node's parent is the same on both sides.
-/
import Bigraph.CCSFull
import Bigraph.Binding

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-- **The binders**: the one port of a `nu` node binds outward. -/
def ob : OutBind sig
  | .nu, _ => true
  | _, _ => false

/-- CCS's binders, for the shape layer: `ob`, and `nu` the restriction's. -/
instance : Binder sig where
  binds := ob
  nu := .nu
  nu_ar := rfl
  binds_nu := fun _ => rfl

mutual
/-- **The shape of a process**, restriction with a binder node. -/
def shapeB : Proc → Shape sig
  | .nil => .empty
  | .par p q => (shapeB p).par (shapeB q)
  | .res p => ((shapeB p).par nuS).res
  | .sum m => (shapeBS m).node Lab.alt
  | .rep α p => (shapeB p).node (Lab.rep α)
def shapeBS : Sum → Shape sig
  | .pre α p => (shapeB p).node (Lab.pre α)
  | .plus m n => (shapeBS m).par (shapeBS n)
end

mutual
/-- The shape of a shifted process is the shifted shape. -/
def shiftB (k : Nat) : (p : Proc) → Iso (shapeB (p.shift k)) ((shapeB p).shift k)
  | .nil => Iso.emptyShift k
  | .par p q => (Iso.par (shiftB k p) (shiftB k q)).trans (Iso.parShift k _ _)
  | .res p => (Iso.res (Iso.par (shiftB (k + 1) p) (Iso.nuShift k))).trans
      ((Iso.res (Iso.parShift (k + 1) _ _)).trans (Iso.resShift k _))
  | .sum m => (Iso.labShift k .alt (shiftBS k m)).trans (Iso.nodeShift k Lab.alt.lab _)
  | .rep α p => (Iso.labShift k (.rep α) (shiftB k p)).trans (Iso.nodeShift k (Lab.rep α).lab _)
def shiftBS (k : Nat) : (m : Sum) → Iso (shapeBS (m.shift k)) ((shapeBS m).shift k)
  | .pre α p => (Iso.labShift k (.pre α) (shiftB k p)).trans (Iso.nodeShift k (Lab.pre α).lab _)
  | .plus m n => (Iso.par (shiftBS k m) (shiftBS k n)).trans (Iso.parShift k _ _)
end

/-! ## Names -/

mutual
/-- Every name a port reaches is a free name of the process. -/
theorem shapeB_fv (ρ : Nat → Nat) : ∀ (p : Proc) (k : Nat) (v : (shapeB p).V)
    (i : Fin (sig.ar ((shapeB p).ctl v))) (n : Nat),
    n ∈ ((shapeB p).port v i).fv ρ k → n ∈ p.fn ρ k
  | .nil, _, v, _, _, _ => (v : Empty).elim
  | .par p _, k, .inl v, i, n, h =>
      List.mem_append_left _ (shapeB_fv ρ p k v i n (Ref.mem_fv_mapE h))
  | .par _ q, k, .inr v, i, n, h =>
      List.mem_append_right _ (shapeB_fv ρ q k v i n (Ref.mem_fv_mapE h))
  | .res p, k, .inl v, i, n, h =>
      shapeB_fv ρ p (k + 1) v i n (Ref.mem_fv_mapE (Ref.mem_fv_res h))
  | .res _, k, .inr none, i, n, h => absurd h (nuS_fv ρ k n Sum.inr i)
  | .res _, _, .inr (some v), _, _, _ => (v : Empty).elim
  | .sum _, _, none, i, _, _ => Fin.elim0 i
  | .sum m, k, some v, i, n, h => shapeBS_fv ρ m k v i n h
  | .rep _ _, _, none, _, _, h => List.mem_append_left _ (Ref.mem_fv_toS h)
  | .rep _ p, k, some v, i, n, h => List.mem_append_right _ (shapeB_fv ρ p k v i n h)
theorem shapeBS_fv (ρ : Nat → Nat) : ∀ (m : Sum) (k : Nat) (v : (shapeBS m).V)
    (i : Fin (sig.ar ((shapeBS m).ctl v))) (n : Nat),
    n ∈ ((shapeBS m).port v i).fv ρ k → n ∈ m.fn ρ k
  | .pre _ _, _, none, _, _, h => List.mem_append_left _ (Ref.mem_fv_toS h)
  | .pre _ p, k, some v, i, n, h => List.mem_append_right _ (shapeB_fv ρ p k v i n h)
  | .plus m _, k, .inl v, i, n, h =>
      List.mem_append_left _ (shapeBS_fv ρ m k v i n (Ref.mem_fv_mapE h))
  | .plus _ m', k, .inr v, i, n, h =>
      List.mem_append_right _ (shapeBS_fv ρ m' k v i n (Ref.mem_fv_mapE h))
end

theorem namesB_of (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (h : NamesIn X.names ρ p) :
    (shapeB p).Names X ρ :=
  fun v i n hn => h n (shapeB_fv ρ p 0 v i n hn)

/-- **The encoding of a process**, restrictions placed. -/
def encB (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (h : NamesIn X.names ρ p) :
    Bg sig Iface.origin ⟨1, X⟩ :=
  (shapeB p).bg X ρ (namesB_of X ρ p h)

/-- **A process as an abstract agent**, restrictions placed. -/
def agentB (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (h : NamesIn X.names ρ p) :
    Abstract sig Nat :=
  Abstract.mk (encB X ρ p h)

/-! ## Structural congruence is sound -/

mutual
theorem sc_isoB : ∀ {p q : Proc}, SC p q → Nonempty (Iso (shapeB p) (shapeB q))
  | _, _, .refl _ => ⟨Iso.refl _⟩
  | _, _, .symm h => let ⟨e⟩ := sc_isoB h; ⟨e.symm⟩
  | _, _, .trans h₁ h₂ => let ⟨e⟩ := sc_isoB h₁; let ⟨f⟩ := sc_isoB h₂; ⟨e.trans f⟩
  | _, _, .parNil _ => ⟨Iso.parNil _⟩
  | _, _, .parComm _ _ => ⟨Iso.parComm _ _⟩
  | _, _, .parAssoc _ _ _ => ⟨Iso.parAssoc _ _ _⟩
  | _, _, .parCong h₁ h₂ => let ⟨e⟩ := sc_isoB h₁; let ⟨f⟩ := sc_isoB h₂; ⟨Iso.par e f⟩
  | _, _, .resCong h => let ⟨e⟩ := sc_isoB h; ⟨Iso.res (Iso.par e (Iso.refl _))⟩
  | _, _, .sumCong h => let ⟨e⟩ := scs_isoB h; ⟨Iso.node' Lab.alt.lab e⟩
  | _, _, .repCong α h => let ⟨e⟩ := sc_isoB h; ⟨Iso.node' (Lab.rep α).lab e⟩
  | _, _, .resPar p _ hp => by
      subst hp
      exact ⟨(Iso.resPar _ _).trans ((Iso.res (Iso.parAssoc _ _ _).symm).trans
        (Iso.res (Iso.par (Iso.par (shiftB 0 p).symm (Iso.refl _)) (Iso.refl _))))⟩
theorem scs_isoB : ∀ {m n : Sum}, SCS m n → Nonempty (Iso (shapeBS m) (shapeBS n))
  | _, _, .refl _ => ⟨Iso.refl _⟩
  | _, _, .symm h => let ⟨e⟩ := scs_isoB h; ⟨e.symm⟩
  | _, _, .trans h₁ h₂ => let ⟨e⟩ := scs_isoB h₁; let ⟨f⟩ := scs_isoB h₂; ⟨e.trans f⟩
  | _, _, .plusComm _ _ => ⟨Iso.parComm _ _⟩
  | _, _, .plusAssoc _ _ _ => ⟨Iso.parAssoc _ _ _⟩
  | _, _, .plusCong h₁ h₂ => let ⟨e⟩ := scs_isoB h₁; let ⟨f⟩ := scs_isoB h₂; ⟨Iso.par e f⟩
  | _, _, .preCong α h => let ⟨e⟩ := sc_isoB h; ⟨Iso.node' (Lab.pre α).lab e⟩
end

/-- **Structural congruence is sound** for the second encoding:
    congruent processes are the same abstract agent. -/
theorem sc_soundB {X : NameSet Nat} {ρ : Nat → Nat} {p q : Proc} (h : SC p q)
    (hp : NamesIn X.names ρ p) : agentB X ρ p hp = agentB X ρ q (NamesIn.of_sc h hp) := by
  obtain ⟨e⟩ := sc_isoB h
  exact Abstract.sound (e.equiv _ _)

end Bigraph.CCSFull

/-! ## Axiom bounds -/

