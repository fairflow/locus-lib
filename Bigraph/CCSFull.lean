/-
  **The CCS check, widened**: choice, restriction and replicated prefixes,
  as Milner's pure bigraphs (stage 1 of the widening;
  the referent is `Locus/CCSFull.lean`).

  THE ENCODING follows Milner's TR-614 §11, in soft bigraphs (`0` is the
  empty region, so `P | 0 ≡ P` holds):

  * a sum `M` is an `alt` node holding one node per summand: `snd` or `rcv`
    for `α.P`, with the nodes of `P` inside;
  * a replicated prefix `!α.P` is an `rsnd` or `rrcv` node with the nodes of
    `P` inside;
  * `P | Q` puts the nodes of both side by side;
  * `νP` is an EDGE: every port whose channel that `ν` binds is linked to
    it.  A `ν` whose name is unused gives an idle edge, which abstract
    bigraphs forget.

  Every control is passive.  An open process (one with dangling de Bruijn
  indices) is encoded under an environment `ρ` naming them; soundness under
  `ν` needs that.

  THE CONSTRUCTION is compositional, on the shape layer
  `Bigraph/Shapes/` (generic in the signature, shared with the π-calculus
  of `Pi/`).  A `Shape` is a forest of nodes with a set of edges and, for
  each port, a reference: an edge, a free name, or a dangling index.  Each
  process former is an operation on shapes (`Shape.par`, `Shape.res`,
  `Shape.node`), and an isomorphism of shapes (`Iso`) is a support
  equivalence of the bigraphs they give.  Structural congruence is then a
  matter of isomorphisms between shape operations, proved once, whatever
  the processes.  A CCS label is read as a shape-layer label
  (`Lab.lab`), its channels as shape-layer channels (`Chan.toS`).
-/
import Bigraph.CCS
import Bigraph.Shapes
import Locus.CCSFull

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-! ## The signature -/

inductive Ctl where
  | alt
  | snd
  | rcv
  | rsnd
  | rrcv
  /-- A restriction's binder, used by the second encoding
      (`Bigraph/CCSBind.lean`): Jensen's `res`. -/
  | nu
deriving DecidableEq, Repr

/-- `alt` has no port; the prefixes have one, the channel.  All passive:
    nothing reacts under a sum or a prefix. -/
def sig : Sig Ctl where
  ar := fun
    | .alt => 0
    | _ => 1
  atomic := fun _ => false
  active := fun _ _ => false

theorem sig_passive (c : Ctl) : sig.passive c = true := rfl

instance : NoAtomic sig := ⟨fun _ => rfl⟩

instance : AllPassive sig := ⟨fun _ => rfl⟩

/-! ## Channels as channels of the shape layer -/

/-- A channel of the calculus as a channel of the shape layer: the same
    free name, or the same index. -/
def _root_.Locus.CCSFull.Chan.toS : Chan → Bigraph.Shapes.Chan
  | .free n => .free n
  | .bound i => .bound i

theorem _root_.Locus.CCSFull.Chan.toS_shift (k : Nat) :
    ∀ c : Chan, (c.shift k).toS = c.toS.shift k
  | .free _ => rfl
  | .bound i => by
      show (if i < k then Locus.CCSFull.Chan.bound i else Locus.CCSFull.Chan.bound (i + 1)).toS = _
      by_cases h : i < k <;> simp [h, Locus.CCSFull.Chan.toS, Bigraph.Shapes.Chan.shift]

theorem _root_.Locus.CCSFull.Chan.toS_inj : ∀ {c d : Chan}, c.toS = d.toS → c = d
  | .free _, .free _, h => by cases h; rfl
  | .bound _, .bound _, h => by cases h; rfl
  | .free _, .bound _, h => by cases h
  | .bound _, .free _, h => by cases h

theorem _root_.Locus.CCSFull.Chan.toS_bound {K : Nat} :
    ∀ {c : Chan}, (∀ i, c = .bound i → i < K) → ∀ i, c.toS = .bound i → i < K
  | .bound _, h, _, he => by cases he; exact h _ rfl
  | .free _, _, _, he => by cases he

theorem _root_.Locus.CCSFull.Chan.toS_fv (ρ : Nat → Nat) (k : Nat) :
    ∀ c : Chan, c.toS.fv ρ k = c.fv ρ k
  | .free _ => rfl
  | .bound _ => rfl

/-- What a node is: an alternation, a prefix, or a replicated prefix. -/
inductive Lab where
  | alt
  | pre (α : Act)
  | rep (α : Act)
  /-- The binder of a restriction, on the channel it binds. -/
  | nu (c : Chan)

def Lab.ctl : Lab → Ctl
  | .alt => .alt
  | .pre (.snd _) => .snd
  | .pre (.rcv _) => .rcv
  | .rep (.snd _) => .rsnd
  | .rep (.rcv _) => .rrcv
  | .nu _ => .nu

/-- The channel of a port, as a channel of the shape layer. -/
def Lab.chan : (l : Lab) → Fin (sig.ar l.ctl) → Bigraph.Shapes.Chan
  | .alt, i => i.elim0
  | .pre α, _ => α.chan.toS
  | .rep α, _ => α.chan.toS
  | .nu c, _ => c.toS

def Lab.shift (k : Nat) : Lab → Lab
  | .alt => .alt
  | .pre α => .pre (α.shift k)
  | .rep α => .rep (α.shift k)
  | .nu c => .nu (c.shift k)

theorem Lab.ctl_shift (k : Nat) : ∀ l : Lab, (l.shift k).ctl = l.ctl
  | .alt => rfl
  | .pre (.snd _) => rfl
  | .pre (.rcv _) => rfl
  | .rep (.snd _) => rfl
  | .rep (.rcv _) => rfl
  | .nu _ => rfl

theorem Lab.chan_shift (k : Nat) : ∀ (l : Lab) (i : Fin (sig.ar (l.shift k).ctl))
    (j : Fin (sig.ar l.ctl)), (l.shift k).chan i = (l.chan j).shift k
  | .alt, i, _ => i.elim0
  | .pre α, _, _ => (congrArg Chan.toS (Act.chan_shift k α)).trans (Chan.toS_shift k _)
  | .rep α, _, _ => (congrArg Chan.toS (Act.chan_shift k α)).trans (Chan.toS_shift k _)
  | .nu c, _, _ => Chan.toS_shift k c

/-- **A CCS label as a label of the shape layer.** -/
def Lab.lab (l : Lab) : Bigraph.Shapes.Lab sig := ⟨l.ctl, l.chan⟩

instance : Coe Lab (Bigraph.Shapes.Lab sig) := ⟨Lab.lab⟩

/-- Shifting a label, read either way. -/
def Iso.labShift (k : Nat) (l : Lab) {s t : Shape sig} (e : Iso s t) :
    Iso (s.node (l.shift k).lab) (t.node (l.lab.shift k)) :=
  Iso.node (Lab.ctl_shift k l).symm (fun i j _ => (Lab.chan_shift k l i j).symm) e

/-! ## The encoding -/

mutual
/-- The shape of a process. -/
def shapeP : Proc → Shape sig
  | .nil => .empty
  | .par p q => (shapeP p).par (shapeP q)
  | .res p => (shapeP p).res
  | .sum m => (shapeS m).node Lab.alt
  | .rep α p => (shapeP p).node (Lab.rep α)
/-- The shape of a sum: its summands side by side, under no node yet. -/
def shapeS : Sum → Shape sig
  | .pre α p => (shapeP p).node (Lab.pre α)
  | .plus m n => (shapeS m).par (shapeS n)
end

mutual
/-- The shape of a shifted process is the shifted shape. -/
def shiftP (k : Nat) : (p : Proc) → Iso (shapeP (p.shift k)) ((shapeP p).shift k)
  | .nil => Iso.emptyShift k
  | .par p q => (Iso.par (shiftP k p) (shiftP k q)).trans (Iso.parShift k _ _)
  | .res p => (Iso.res (shiftP (k + 1) p)).trans (Iso.resShift k _)
  | .sum m => (Iso.labShift k .alt (shiftS k m)).trans (Iso.nodeShift k Lab.alt.lab _)
  | .rep α p => (Iso.labShift k (.rep α) (shiftP k p)).trans (Iso.nodeShift k (Lab.rep α).lab _)
def shiftS (k : Nat) : (m : Sum) → Iso (shapeS (m.shift k)) ((shapeS m).shift k)
  | .pre α p => (Iso.labShift k (.pre α) (shiftP k p)).trans (Iso.nodeShift k (Lab.pre α).lab _)
  | .plus m n => (Iso.par (shiftS k m) (shiftS k n)).trans (Iso.parShift k _ _)
end

theorem Ref.mem_fv_toS {E : Type} {ρ : Nat → Nat} {k n : Nat} {c : Chan}
    (h : n ∈ (Ref.ofChan c.toS : Ref E).fv ρ k) : n ∈ c.fv ρ k := by
  rw [Ref.fv_ofChan, Chan.toS_fv] at h; exact h

mutual
/-- Every name a port reaches is a free name of the process. -/
theorem shapeP_fv (ρ : Nat → Nat) : ∀ (p : Proc) (k : Nat) (v : (shapeP p).V)
    (i : Fin (sig.ar ((shapeP p).ctl v))) (n : Nat),
    n ∈ ((shapeP p).port v i).fv ρ k → n ∈ p.fn ρ k
  | .nil, _, v, _, _, _ => (v : Empty).elim
  | .par p _, k, .inl v, i, n, h =>
      List.mem_append_left _ (shapeP_fv ρ p k v i n (Ref.mem_fv_mapE h))
  | .par _ q, k, .inr v, i, n, h =>
      List.mem_append_right _ (shapeP_fv ρ q k v i n (Ref.mem_fv_mapE h))
  | .res p, k, v, i, n, h => shapeP_fv ρ p (k + 1) v i n (Ref.mem_fv_res h)
  | .sum _, _, none, i, _, _ => Fin.elim0 i
  | .sum m, k, some v, i, n, h => shapeS_fv ρ m k v i n h
  | .rep _ _, _, none, _, _, h => List.mem_append_left _ (Ref.mem_fv_toS h)
  | .rep _ p, k, some v, i, n, h => List.mem_append_right _ (shapeP_fv ρ p k v i n h)
theorem shapeS_fv (ρ : Nat → Nat) : ∀ (m : Sum) (k : Nat) (v : (shapeS m).V)
    (i : Fin (sig.ar ((shapeS m).ctl v))) (n : Nat),
    n ∈ ((shapeS m).port v i).fv ρ k → n ∈ m.fn ρ k
  | .pre _ _, _, none, _, _, h => List.mem_append_left _ (Ref.mem_fv_toS h)
  | .pre _ p, k, some v, i, n, h => List.mem_append_right _ (shapeP_fv ρ p k v i n h)
  | .plus m _, k, .inl v, i, n, h =>
      List.mem_append_left _ (shapeS_fv ρ m k v i n (Ref.mem_fv_mapE h))
  | .plus _ m', k, .inr v, i, n, h =>
      List.mem_append_right _ (shapeS_fv ρ m' k v i n (Ref.mem_fv_mapE h))
end

theorem names_of (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (h : NamesIn X.names ρ p) :
    (shapeP p).Names X ρ :=
  fun v i n hn => h n (shapeP_fv ρ p 0 v i n hn)

/-- **The encoding of a process** over the outer names `X`, under the
    environment `ρ` naming its dangling indices. -/
def enc (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (h : NamesIn X.names ρ p) :
    Bg sig Iface.origin ⟨1, X⟩ :=
  (shapeP p).bg X ρ (names_of X ρ p h)

/-- **A process as an abstract agent.** -/
def agent (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (h : NamesIn X.names ρ p) :
    Abstract sig Nat :=
  Abstract.mk (enc X ρ p h)

/-! ## Structural congruence is sound -/

mutual
theorem sc_iso : ∀ {p q : Proc}, SC p q → Nonempty (Iso (shapeP p) (shapeP q))
  | _, _, .refl _ => ⟨Iso.refl _⟩
  | _, _, .symm h => let ⟨e⟩ := sc_iso h; ⟨e.symm⟩
  | _, _, .trans h₁ h₂ => let ⟨e⟩ := sc_iso h₁; let ⟨f⟩ := sc_iso h₂; ⟨e.trans f⟩
  | _, _, .parNil _ => ⟨Iso.parNil _⟩
  | _, _, .parComm _ _ => ⟨Iso.parComm _ _⟩
  | _, _, .parAssoc _ _ _ => ⟨Iso.parAssoc _ _ _⟩
  | _, _, .parCong h₁ h₂ => let ⟨e⟩ := sc_iso h₁; let ⟨f⟩ := sc_iso h₂; ⟨Iso.par e f⟩
  | _, _, .resCong h => let ⟨e⟩ := sc_iso h; ⟨Iso.res e⟩
  | _, _, .sumCong h => let ⟨e⟩ := scs_iso h; ⟨Iso.node' Lab.alt.lab e⟩
  | _, _, .repCong α h => let ⟨e⟩ := sc_iso h; ⟨Iso.node' (Lab.rep α).lab e⟩
  | _, _, .resPar p _ hp => by
      subst hp
      exact ⟨(Iso.resPar _ _).trans (Iso.res (Iso.par (shiftP 0 p).symm (Iso.refl _)))⟩
theorem scs_iso : ∀ {m n : Sum}, SCS m n → Nonempty (Iso (shapeS m) (shapeS n))
  | _, _, .refl _ => ⟨Iso.refl _⟩
  | _, _, .symm h => let ⟨e⟩ := scs_iso h; ⟨e.symm⟩
  | _, _, .trans h₁ h₂ => let ⟨e⟩ := scs_iso h₁; let ⟨f⟩ := scs_iso h₂; ⟨e.trans f⟩
  | _, _, .plusComm _ _ => ⟨Iso.parComm _ _⟩
  | _, _, .plusAssoc _ _ _ => ⟨Iso.parAssoc _ _ _⟩
  | _, _, .plusCong h₁ h₂ => let ⟨e⟩ := scs_iso h₁; let ⟨f⟩ := scs_iso h₂; ⟨Iso.par e f⟩
  | _, _, .preCong α h => let ⟨e⟩ := sc_iso h; ⟨Iso.node' (Lab.pre α).lab e⟩
end

theorem NamesIn.of_sc {X : List Nat} {ρ : Nat → Nat} {p q : Proc} (h : SC p q)
    (hp : NamesIn X ρ p) : NamesIn X ρ q :=
  fun n hn => hp n ((Locus.CCSFull.SC.fn_iff h 0 n).mpr hn)

/-- **Structural congruence is sound**: congruent processes are the same
    abstract agent, whatever the names and the environment. -/
theorem sc_sound {X : NameSet Nat} {ρ : Nat → Nat} {p q : Proc} (h : SC p q)
    (hp : NamesIn X.names ρ p) : agent X ρ p hp = agent X ρ q (NamesIn.of_sc h hp) := by
  obtain ⟨e⟩ := sc_iso h
  exact Abstract.sound (e.equiv _ _)

end Bigraph.CCSFull

namespace Bigraph

/-- Print `CCSFull.agent X ρ P h` as `⟦P⟧`. -/
@[scoped app_unexpander CCSFull.agent]
def unexpandCCSFullAgent : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $_ $p $_) => `(⟦$p⟧)
  | _ => throw ()

end Bigraph

/-! ## Axiom bounds -/

