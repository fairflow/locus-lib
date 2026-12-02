/-
  **The CCS check** — phase 2 of the bigraph dynamics work.

  Finite CCS (nil, prefix, parallel) has its own definitions in
  `Locus/CCS.lean`: processes `Proc`, structural congruence `SC`, and
  reduction `Red`, with the two-futures agent `D` of `Locus/L3.lean`.  None
  of them mentions a bigraph.  This file encodes CCS into Milner's
  bigraphs and holds the encoding to account against them.

  THE ENCODING.  A process over channel names `X` is an agent
  `ε → ⟨1, X⟩`: one region, and every name of `X` an outer name, idle where
  the process does not use it.  Its nodes are the prefixes of the process,
  `Pos p`.  A prefix `α.p` is a node of control `snd` or `rcv`, whose one
  port is linked to the channel of `α`, and the nodes of `p` sit inside it.
  Parallel composition puts the nodes of both sides side by side.  Both
  controls are PASSIVE, so nothing reacts under a prefix — which is how CCS
  behaves.  There are no edges: CCS without restriction closes no link.

  The outer names are FIXED.  `a.0 | ā.0` reduces to `0 | 0`, which uses no
  name, and a reaction keeps its interface; so every process over `X` keeps
  all of `X` as outer names, as in Milner's encodings.

  THE RULES.  One parametric rule per channel `a`:

      snd_a.d₀ | rcv_a.d₁  ⊿  d₀ | d₁

  with two parameter regions and the identity instantiation (Def 12.1 in
  the first form of `Bigraph/React.lean`).

  WHAT IS PROVED is listed at the end of the file.
-/
import Bigraph.React
import Locus.CCSRef

namespace Bigraph.CCS

open Bigraph Bg
open Locus.CCS (Act Proc SC Red co)

/-! ## The signature -/

/-- The two controls: a send prefix and a receive prefix. -/
inductive Ctl where
  | snd
  | rcv
deriving DecidableEq, Repr

/-- One port each (the channel), not atomic, and PASSIVE: nothing reacts
    under a prefix. -/
def sig : Sig Ctl where
  ar := fun _ => 1
  atomic := fun _ => false
  active := fun _ _ => false

theorem sig_passive (c : Ctl) : sig.passive c = true := rfl

/-- The control of a prefix. -/
def ctlOf : Act → Ctl
  | .snd _ => .snd
  | .rcv _ => .rcv

/-- The channel of a prefix. -/
def chan : Act → Nat
  | .snd n => n
  | .rcv n => n

/-! ## Processes over a name set -/

/-- The channels a process mentions, with repetitions. -/
def names : Proc → List Nat
  | .nil => []
  | .pre α p => chan α :: names p
  | .par p q => names p ++ names q

/-- `p` mentions only names of `X`. -/
def NamesIn (X : NameSet Nat) (p : Proc) : Prop := ∀ n ∈ names p, n ∈ X.names

instance (X : NameSet Nat) (p : Proc) : Decidable (NamesIn X p) :=
  inferInstanceAs (Decidable (∀ n ∈ names p, n ∈ X.names))

theorem NamesIn.pre {X : NameSet Nat} {α : Act} {p : Proc} (h : NamesIn X (.pre α p)) :
    NamesIn X p := fun n hn => h n (List.mem_cons_of_mem _ hn)

theorem NamesIn.chan {X : NameSet Nat} {α : Act} {p : Proc} (h : NamesIn X (.pre α p)) :
    chan α ∈ X.names := h _ List.mem_cons_self

theorem NamesIn.left {X : NameSet Nat} {p q : Proc} (h : NamesIn X (.par p q)) :
    NamesIn X p := fun n hn => h n (List.mem_append_left _ hn)

theorem NamesIn.right {X : NameSet Nat} {p q : Proc} (h : NamesIn X (.par p q)) :
    NamesIn X q := fun n hn => h n (List.mem_append_right _ hn)

theorem NamesIn.par {X : NameSet Nat} {p q : Proc} (hp : NamesIn X p) (hq : NamesIn X q) :
    NamesIn X (.par p q) := by
  intro n hn
  rcases List.mem_append.mp hn with h | h
  · exact hp n h
  · exact hq n h

/-! ## Positions: the nodes of an encoding -/

/-- The prefixes of a process, as a type: the node set of its encoding. -/
def Pos : Proc → Type
  | .nil => Empty
  | .pre _ p => Option (Pos p)
  | .par p q => Pos p ⊕ Pos q

/-- An option of a finite type is finite. -/
def finOption {A : Type} (a : Finite A) : Finite (Option A) where
  elems := none :: a.elems.map some
  complete := by
    intro v
    cases v with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, a.complete x, rfl⟩)
  nodup := by
    refine List.nodup_cons.mpr ⟨?_, a.nodup.map some (fun x y hne h => hne (Option.some.inj h))⟩
    intro h
    obtain ⟨_, _, h⟩ := List.mem_map.mp h
    cases h
  decEq := letI := a.decEq; inferInstance

/-- Positions are finite. -/
def Pos.fin : (p : Proc) → Finite (Pos p)
  | .nil => PlaceGraph.emptyFin
  | .pre _ p => finOption (Pos.fin p)
  | .par p q => (Pos.fin p).sum (Pos.fin q)

/-- The prefix at a position. -/
def act : (p : Proc) → Pos p → Act
  | .pre α _, none => α
  | .pre _ p, some v => act p v
  | .par p _, .inl v => act p v
  | .par _ q, .inr v => act q v

/-- The prefix a position sits directly under, or `none` at the top. -/
def up : (p : Proc) → Pos p → Option (Pos p)
  | .pre _ _, none => none
  | .pre _ p, some v => some (up p v)
  | .par p _, .inl v => (up p v).map .inl
  | .par _ q, .inr v => (up q v).map .inr

/-- How many prefixes a position sits under. -/
def depth : (p : Proc) → Pos p → Nat
  | .pre _ _, none => 0
  | .pre _ p, some v => depth p v + 1
  | .par p _, .inl v => depth p v
  | .par _ q, .inr v => depth q v

theorem up_depth : ∀ (p : Proc) {v u : Pos p}, up p v = some u → depth p u < depth p v
  | .nil, v, _, _ => v.elim
  | .pre _ _, none, _, h => by cases h
  | .pre _ p, some v, u, h => by
      cases h
      cases hv : up p v with
      | none => exact Nat.succ_pos _
      | some u' => exact Nat.succ_lt_succ (up_depth p hv)
  | .par p _, .inl v, u, h => by
      have h' := h
      simp only [up] at h'
      cases hv : up p v with
      | none => rw [hv] at h'; cases h'
      | some u' =>
          rw [hv] at h'
          cases h'
          exact up_depth p hv
  | .par _ q, .inr v, u, h => by
      have h' := h
      simp only [up] at h'
      cases hv : up q v with
      | none => rw [hv] at h'; cases h'
      | some u' =>
          rw [hv] at h'
          cases h'
          exact up_depth q hv

/-- The channel of every prefix is a name of the process. -/
theorem chan_mem : ∀ (p : Proc) (v : Pos p), chan (act p v) ∈ names p
  | .nil, v => v.elim
  | .pre _ _, none => List.mem_cons_self
  | .pre _ p, some v => List.mem_cons_of_mem _ (chan_mem p v)
  | .par p _, .inl v => List.mem_append_left _ (chan_mem p v)
  | .par _ q, .inr v => List.mem_append_right _ (chan_mem q v)

/-! ## The encoding -/

/-- The parent of a node: the prefix above it, or the one region. -/
def encPrnt (p : Proc) : Place 0 (Pos p) → Parent (Pos p) 1
  | .inl s => s.elim0
  | .inr v => match up p v with
    | none => .inr 0
    | some u => .inl u

/-- **Acyclicity from `up`.**  Any parent map whose node-to-node steps are
    steps of `up` is acyclic, because each step lowers the depth. -/
theorem acc_of_up (p : Proc) {m n : Nat} (f : Place m (Pos p) → Parent (Pos p) n)
    (hf : ∀ v u, f (.inr v) = .inl u → up p v = some u) : ∀ v, Acc (Above f) v := by
  have key : ∀ n, ∀ v : Pos p, depth p v < n → Acc (Above f) v := by
    intro n
    induction n with
    | zero => intro v hv; exact absurd hv (Nat.not_lt_zero _)
    | succ n ih =>
        intro v hv
        constructor
        intro u hu
        exact ih u (Nat.lt_of_lt_of_le (up_depth p (hf v u hu)) (Nat.le_of_lt_succ hv))
  exact fun v => key _ v (Nat.lt_succ_self _)

theorem encPrnt_up (p : Proc) (v u : Pos p) (h : encPrnt p (.inr v) = .inl u) :
    up p v = some u := by
  simp only [encPrnt] at h
  cases hv : up p v with
  | none => rw [hv] at h; cases h
  | some u' => rw [hv] at h; cases h; rfl

theorem encPrnt_acyclic (p : Proc) : ∀ v, Acc (Above (encPrnt p)) v :=
  acc_of_up p _ (encPrnt_up p)

/-- **The encoding of a process over the names `X`.** -/
def enc (X : NameSet Nat) (p : Proc) (h : NamesIn X p) : Bg sig Iface.origin ⟨1, X⟩ where
  V := Pos p
  E := Empty
  finV := Pos.fin p
  finE := PlaceGraph.emptyFin
  ctrl := fun v => ctlOf (act p v)
  prnt := encPrnt p
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨v, _⟩ => .inr ⟨chan (act p v), h _ (chan_mem p v)⟩
  acyclic := encPrnt_acyclic p
  atomic_childless := fun _ _ _ => rfl

/-- **A process as an abstract agent.** -/
def agent (X : NameSet Nat) (p : Proc) (h : NamesIn X p) : Abstract sig Nat :=
  Abstract.mk (enc X p h)

/-! ## The rules -/

/-- `Bool` is finite: the two nodes of a redex. -/
def boolFin : Finite Bool where
  elems := [false, true]
  complete := by intro b; cases b <;> simp
  nodup := by simp
  decEq := inferInstance

/-- The redex of the rule for channel `a`: a send node and a receive node,
    side by side in one region, each holding one site and linked to `a`. -/
def redex (a : Nat) : Bg sig (Iface.ofWidth 2) ⟨1, NameSet.singleton a⟩ where
  V := Bool
  E := Empty
  finV := boolFin
  finE := PlaceGraph.emptyFin
  ctrl := fun b => if b then .rcv else .snd
  prnt := fun
    | .inl s => .inl (s.val == 1)
    | .inr _ => .inr 0
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr _ => .inr ⟨a, List.mem_singleton_self a⟩
  acyclic := fun v => ⟨v, fun _ h => nomatch h⟩
  atomic_childless := fun _ _ _ => rfl

/-- The reactum of the rule for channel `a`: no nodes; both sites in the
    one region; `a` stays an outer name, idle. -/
def reactum (a : Nat) : Bg sig (Iface.ofWidth 2) ⟨1, NameSet.singleton a⟩ where
  V := Empty
  E := Empty
  finV := PlaceGraph.emptyFin
  finE := PlaceGraph.emptyFin
  ctrl := fun v => v.elim
  prnt := fun
    | .inl _ => .inr 0
    | .inr v => v.elim
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨v, _⟩ => v.elim
  acyclic := fun v => v.elim
  atomic_childless := fun v => v.elim

/-- **The rule for channel `a`**: `snd_a.d₀ | rcv_a.d₁ ⊿ d₀ | d₁`, two
    parameter regions, instantiated by the identity. -/
def commRule (a : Nat) : PRule sig Nat where
  redex := redex a
  reactum := reactum a
  ϱ := id

/-- **The reaction rules of CCS**: one parametric rule per channel. -/
def ccsRules : Rules sig Nat := PRule.rules (fun P => ∃ a, P = commRule a)

/-! ## Isomorphic positions give equal agents

A bijection of positions that keeps each prefix and each parent is a
support equivalence of the encodings. -/

/-- A bijection of positions keeping prefixes and parents. -/
structure PosIso (p q : Proc) where
  to : Pos p → Pos q
  fro : Pos q → Pos p
  left : ∀ v, fro (to v) = v
  right : ∀ v, to (fro v) = v
  act_eq : ∀ v, act q (to v) = act p v
  up_eq : ∀ v, up q (to v) = (up p v).map to

/-- …and that is a support equivalence of the encodings. -/
def PosIso.equiv {X : NameSet Nat} {p q : Proc} (e : PosIso p q) (hp : NamesIn X p)
    (hq : NamesIn X q) : enc X p hp ≏ enc X q hq where
  nodeTo := e.to
  nodeFrom := e.fro
  edgeTo := fun x => x.elim
  edgeFrom := fun x => x.elim
  node_left := e.left
  node_right := e.right
  edge_left := fun x => x.elim
  edge_right := fun x => x.elim
  ctrl_eq := fun v => congrArg ctlOf (e.act_eq v)
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact s.elim0
    | inr v =>
        show encPrnt q (.inr (e.to v)) = PlaceGraph.mapParent e.to (encPrnt p (.inr v))
        simp only [encPrnt, e.up_eq v]
        cases up p v <;> rfl
  link_eq := by
    intro x y hxy
    cases hxy with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port v w hvw i j _ =>
        subst hvw
        exact congrArg Sum.inr (Subtype.ext (congrArg chan (e.act_eq v)))

/-- Isomorphic positions give the same agent. -/
theorem PosIso.agent_eq {X : NameSet Nat} {p q : Proc} (e : PosIso p q) (hp : NamesIn X p)
    (hq : NamesIn X q) : agent X p hp = agent X q hq :=
  Abstract.sound (e.equiv hp hq)

namespace PosIso

def refl (p : Proc) : PosIso p p where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  act_eq := fun _ => rfl
  up_eq := fun v => by show up p v = (up p v).map id; cases up p v <;> rfl

def symm {p q : Proc} (e : PosIso p q) : PosIso q p where
  to := e.fro
  fro := e.to
  left := e.right
  right := e.left
  act_eq := fun v => by rw [← e.act_eq (e.fro v), e.right]
  up_eq := fun v => by
    have h := e.up_eq (e.fro v)
    rw [e.right] at h
    rw [h]
    cases up p (e.fro v) with
    | none => rfl
    | some u => exact congrArg some (e.left u).symm

def trans {p q r : Proc} (e : PosIso p q) (f : PosIso q r) : PosIso p r where
  to := fun v => f.to (e.to v)
  fro := fun v => e.fro (f.fro v)
  left := fun v => by rw [f.left, e.left]
  right := fun v => by rw [e.right, f.right]
  act_eq := fun v => by rw [f.act_eq, e.act_eq]
  up_eq := fun v => by
    rw [f.up_eq, e.up_eq]
    cases up p v <;> rfl

/-- `p | 0 ≅ p`. -/
def parNil (p : Proc) : PosIso (.par p .nil) p where
  to := fun
    | .inl v => v
    | .inr v => (v : Empty).elim
  fro := Sum.inl
  left := fun
    | .inl _ => rfl
    | .inr v => (v : Empty).elim
  right := fun _ => rfl
  act_eq := fun
    | .inl _ => rfl
    | .inr v => (v : Empty).elim
  up_eq := fun
    | .inl v => by
        show up p v = ((up p v).map Sum.inl).map _
        cases up p v <;> rfl
    | .inr v => (v : Empty).elim

/-- `p | q ≅ q | p`. -/
def parComm (p q : Proc) : PosIso (.par p q) (.par q p) where
  to := Sum.swap
  fro := Sum.swap
  left := fun v => Sum.swap_swap v
  right := fun v => Sum.swap_swap v
  act_eq := fun
    | .inl _ => rfl
    | .inr _ => rfl
  up_eq := fun
    | .inl v => by
        show (up p v).map Sum.inr = ((up p v).map Sum.inl).map Sum.swap
        cases up p v <;> rfl
    | .inr v => by
        show (up q v).map Sum.inl = ((up q v).map Sum.inr).map Sum.swap
        cases up q v <;> rfl

/-- `(p | q) | r ≅ p | (q | r)`. -/
def parAssoc (p q r : Proc) : PosIso (.par (.par p q) r) (.par p (.par q r)) where
  to := fun
    | .inl (.inl v) => .inl v
    | .inl (.inr v) => .inr (.inl v)
    | .inr v => .inr (.inr v)
  fro := fun
    | .inl v => .inl (.inl v)
    | .inr (.inl v) => .inl (.inr v)
    | .inr (.inr v) => .inr v
  left := fun
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  right := fun
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl
  act_eq := fun
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  up_eq := fun
    | .inl (.inl v) => by
        show (up p v).map Sum.inl = (((up p v).map Sum.inl).map Sum.inl).map _
        cases up p v <;> rfl
    | .inl (.inr v) => by
        show ((up q v).map Sum.inl).map Sum.inr = (((up q v).map Sum.inr).map Sum.inl).map _
        cases up q v <;> rfl
    | .inr v => by
        show ((up r v).map Sum.inr).map Sum.inr = ((up r v).map Sum.inr).map _
        cases up r v <;> rfl

/-- Parallel composition respects isomorphism on both sides. -/
def parCong {p p' q q' : Proc} (e : PosIso p p') (f : PosIso q q') :
    PosIso (.par p q) (.par p' q') where
  to := Sum.map e.to f.to
  fro := Sum.map e.fro f.fro
  left := fun
    | .inl v => congrArg Sum.inl (e.left v)
    | .inr v => congrArg Sum.inr (f.left v)
  right := fun
    | .inl v => congrArg Sum.inl (e.right v)
    | .inr v => congrArg Sum.inr (f.right v)
  act_eq := fun
    | .inl v => e.act_eq v
    | .inr v => f.act_eq v
  up_eq := fun
    | .inl v => by
        show (up p' (e.to v)).map Sum.inl = ((up p v).map Sum.inl).map _
        rw [e.up_eq]
        cases up p v <;> rfl
    | .inr v => by
        show (up q' (f.to v)).map Sum.inr = ((up q v).map Sum.inr).map _
        rw [f.up_eq]
        cases up q v <;> rfl

/-- …and so does prefixing (not a rule of `SC`; see below). -/
def preCong (α : Act) {p p' : Proc} (e : PosIso p p') : PosIso (.pre α p) (.pre α p') where
  to := Option.map e.to
  fro := Option.map e.fro
  left := fun
    | none => rfl
    | some v => congrArg some (e.left v)
  right := fun
    | none => rfl
    | some v => congrArg some (e.right v)
  act_eq := fun
    | none => rfl
    | some v => e.act_eq v
  up_eq := fun
    | none => rfl
    | some v => by
        show some (up p' (e.to v)) = (some (up p v)).map _
        rw [e.up_eq]
        rfl

end PosIso

/-- **Structurally congruent processes have isomorphic positions.** -/
theorem sc_posIso {p q : Proc} (h : SC p q) : Nonempty (PosIso p q) := by
  induction h with
  | refl p => exact ⟨.refl p⟩
  | symm _ ih => obtain ⟨e⟩ := ih; exact ⟨e.symm⟩
  | trans _ _ ih₁ ih₂ => obtain ⟨e⟩ := ih₁; obtain ⟨f⟩ := ih₂; exact ⟨e.trans f⟩
  | parNil p => exact ⟨.parNil p⟩
  | parComm p q => exact ⟨.parComm p q⟩
  | parAssoc p q r => exact ⟨.parAssoc p q r⟩
  | parCong _ _ ih₁ ih₂ => obtain ⟨e⟩ := ih₁; obtain ⟨f⟩ := ih₂; exact ⟨.parCong e f⟩

/-- **Structural congruence is sound for the encoding**: structurally
    congruent processes are the same abstract agent. -/
theorem sc_sound {X : NameSet Nat} {p q : Proc} (h : SC p q) (hp : NamesIn X p)
    (hq : NamesIn X q) : agent X p hp = agent X q hq := by
  obtain ⟨e⟩ := sc_posIso h
  exact e.agent_eq hp hq

/-! ## …but not complete: REFUTED

`SC` has no rule for rewriting under a prefix, and the encoding does not
see the difference: `a.(0 | 0)` and `a.0` have isomorphic positions (the
`0 | 0` contributes none), so they are the same agent, yet they are not
structurally congruent.  `SC` preserves the top-level prefixes WITH their
exact continuations, which tells them apart.  The converse of `sc_sound`
therefore needs `SC` closed under prefixing (Milner's structural
congruence is a congruence); with that closure it is OPEN. -/

/-- The prefixed components at top level, each with its continuation. -/
def topPres : Proc → List (Act × Proc)
  | .nil => []
  | .pre α p => [(α, p)]
  | .par p q => topPres p ++ topPres q

theorem sc_topPres {p q : Proc} (h : SC p q) : (topPres p).Perm (topPres q) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | parNil p => simp [topPres]
  | parComm p q => exact List.perm_append_comm
  | parAssoc p q r => simp [topPres, List.append_assoc]
  | parCong _ _ ih₁ ih₂ => exact ih₁.append ih₂

/-- The witness: one channel, `0`. -/
def X0 : NameSet Nat := NameSet.singleton 0

/-- **REFUTED: equal agents need not be structurally congruent.** -/
theorem sc_not_complete :
    agent X0 (.pre (.snd 0) (.par .nil .nil)) (by decide)
        = agent X0 (.pre (.snd 0) .nil) (by decide)
      ∧ ¬ SC (.pre (.snd 0) (.par .nil .nil)) (.pre (.snd 0) .nil) := by
  refine ⟨(PosIso.preCong _ (.parNil .nil)).agent_eq _ _, fun h => ?_⟩
  have hp := sc_topPres h
  simp [topPres] at hp

/-! ## Soundness: every CCS reduction is a reaction

Three pieces.  A support equivalence between two agents is built node by
node (`equivOfNodes`), since agents have no sites and no inner names.  The
context `− | q` is active, and `p | q` is `p` in it (`agent_par`).  And the
communication `snd_a.p | rcv_a.q → p | q` is an instance of the rule for
`a` with the parameter `pair p q`. -/

section Nodes

variable {J J' : Iface Nat}

/-- **A support equivalence between agents, node by node.**  Agents have
    no sites and no inner names, so only nodes and ports are compared. -/
def equivOfNodes {G : Bg sig Iface.origin J} {H : Bg sig Iface.origin J'}
    {hw : J.width = J'.width} {hn : ∀ a, a ∈ J.names.names ↔ a ∈ J'.names.names}
    (to : G.V → H.V) (fro : H.V → G.V) (left : ∀ v, fro (to v) = v)
    (right : ∀ v, to (fro v) = v) (gE : G.E → False) (hE : H.E → False)
    (ctrl : ∀ v, H.ctrl (to v) = G.ctrl v)
    (prnt : ∀ v, H.prnt (.inr (to v)) = mapParentI (IfaceIso.ofMem hw hn) to (G.prnt (.inr v)))
    (link : ∀ v (i : Fin (sig.ar (G.ctrl v))) (j : Fin (sig.ar (H.ctrl (to v)))),
      H.link (.inr ⟨to v, j⟩)
        = mapLinkI (IfaceIso.ofMem hw hn) (fun e => (gE e).elim) (G.link (.inr ⟨v, i⟩))) :
    SupportEquivI (IfaceIso.ofMem (I := Iface.origin) (J := Iface.origin) rfl (fun _ => Iff.rfl))
      (IfaceIso.ofMem hw hn) G H where
  nodeTo := to
  nodeFrom := fro
  edgeTo := fun e => (gE e).elim
  edgeFrom := fun e => (hE e).elim
  node_left := left
  node_right := right
  edge_left := fun e => (gE e).elim
  edge_right := fun e => (hE e).elim
  ctrl_eq := ctrl
  prnt_eq := by
    intro w
    cases w with
    | inl s => exact s.elim0
    | inr v => exact prnt v
  link_eq := by
    intro x y hxy
    cases hxy with
    | name x _ _ => exact absurd x.property List.not_mem_nil
    | port v w hvw i j _ => subst hvw; exact link v i j

end Nodes

/-- The parameter of a communication: `p` in region 0 and `q` in region 1,
    sharing the names `X`. -/
def pairPrnt (p q : Proc) : Place 0 (Pos (.par p q)) → Parent (Pos (.par p q)) 2
  | .inl s => s.elim0
  | .inr (.inl v) => match up p v with
    | none => .inr 0
    | some u => .inl (.inl u)
  | .inr (.inr v) => match up q v with
    | none => .inr 1
    | some u => .inl (.inr u)

theorem pairPrnt_up (p q : Proc) (v u : Pos (.par p q)) (h : pairPrnt p q (.inr v) = .inl u) :
    up (.par p q) v = some u := by
  cases v with
  | inl v =>
      simp only [pairPrnt] at h
      cases hv : up p v with
      | none => rw [hv] at h; cases h
      | some u' => rw [hv] at h; cases h; show (up p v).map Sum.inl = _; rw [hv]; rfl
  | inr v =>
      simp only [pairPrnt] at h
      cases hv : up q v with
      | none => rw [hv] at h; cases h
      | some u' => rw [hv] at h; cases h; show (up q v).map Sum.inr = _; rw [hv]; rfl

def pair (X : NameSet Nat) (p q : Proc) (h : NamesIn X (.par p q)) :
    Bg sig Iface.origin ⟨2, X⟩ where
  V := Pos (.par p q)
  E := Empty
  finV := Pos.fin (.par p q)
  finE := PlaceGraph.emptyFin
  ctrl := fun v => ctlOf (act (.par p q) v)
  prnt := pairPrnt p q
  link := fun
    | .inl x => absurd x.property List.not_mem_nil
    | .inr ⟨v, _⟩ => .inr ⟨chan (act (.par p q) v), h _ (chan_mem (.par p q) v)⟩
  acyclic := acc_of_up (.par p q) _ (pairPrnt_up p q)
  atomic_childless := fun _ _ _ => rfl

theorem pair_noEdges (X : NameSet Nat) (p q : Proc) (h : NamesIn X (.par p q)) :
    (pair X p q h).NoEdges := fun e => (e.elim : False).elim

/-- **The context `− | q`**: the site beside the nodes of `q`, in the one
    region; names pass straight through. -/
def ctxPar (X : NameSet Nat) (q : Proc) (h : NamesIn X q) : Bg sig ⟨1, X⟩ ⟨1, X⟩ where
  V := Pos q
  E := Empty
  finV := Pos.fin q
  finE := PlaceGraph.emptyFin
  ctrl := fun v => ctlOf (act q v)
  prnt := fun
    | .inl _ => .inr 0
    | .inr v => encPrnt q (.inr v)
  link := fun
    | .inl x => .inr x
    | .inr ⟨v, _⟩ => .inr ⟨chan (act q v), h _ (chan_mem q v)⟩
  acyclic := acc_of_up q _ (fun v u h => encPrnt_up q v u h)
  atomic_childless := fun _ _ _ => rfl

/-- `− | q` is active: its site sits directly in the region. -/
theorem ctxPar_active (X : NameSet Nat) (q : Proc) (h : NamesIn X q) :
    (ctxPar X q h).Active :=
  active_of_flat _ (fun _ => ⟨0, rfl⟩)


/-- **`p | q` is `p` in the context `− | q`.** -/
theorem agent_par (X : NameSet Nat) (p q : Proc) (hp : NamesIn X p) (hq : NamesIn X q) :
    agent X (.par p q) (hp.par hq) = Abstract.mk (comp (ctxPar X q hq) (enc X p hp)) := by
  refine (Abstract.soundM (equivOfNodes (hw := rfl) (hn := fun _ => Iff.rfl)
    (G := comp (ctxPar X q hq) (enc X p hp)) (H := enc X (.par p q) (hp.par hq))
    (fun v => v) (fun v => v) (fun _ => rfl) (fun _ => rfl)
    (fun e => by rcases e with e | e <;> exact e.elim) (fun e => e.elim)
    (fun v => by rcases v with v | v <;> rfl) ?_ ?_)).symm
  · rintro (v | v)
    · dsimp only [enc, comp, Bg.toPlace, ctxPar, PlaceGraph.compPrnt, encPrnt, up]
      cases up p v <;> rfl
    · dsimp only [enc, comp, Bg.toPlace, ctxPar, PlaceGraph.compPrnt, encPrnt, up]
      cases up q v <;> rfl
  · rintro (v | v) i j <;> rfl


/-- The names of a rule instance for `a` over `X` are `X`, when `a ∈ X`. -/
theorem mem_rule_names {X : NameSet Nat} {a : Nat} (ha : a ∈ X.names) (x : Nat) :
    x ∈ X.names ↔ x ∈ (Iface.par ⟨1, NameSet.singleton a⟩ (Iface.ofNames X)).names.names := by
  show x ∈ X.names ↔ x ∈ (NameSet.union (NameSet.singleton a) X).names
  rw [NameSet.mem_union]
  constructor
  · exact Or.inr
  · rintro (h | h)
    · rw [List.mem_singleton.mp h]; exact ha
    · exact h

/-- The disjointness proof the ground rules carry. -/
theorem ruleITO (a : Nat) (X : NameSet Nat) {R : Bg sig (Iface.ofWidth 2) ⟨1, NameSet.singleton a⟩} :
    ITO R (id' sig (Iface.ofNames X)) :=
  ITO_of_disjoint (fun _ h => absurd h List.not_mem_nil)

/-- **The redex, instantiated, is the encoding of `snd_a.p | rcv_a.q`.** -/
theorem agent_redex (X : NameSet Nat) (a : Nat) (p q : Proc)
    (h : NamesIn X (.par (.pre (.snd a) p) (.pre (.rcv a) q))) (h' : NamesIn X (.par p q)) :
    agent X _ h = Abstract.mk (comp (par (redex a) (id' sig (Iface.ofNames X)) (ruleITO a X))
      (pair X p q h')) := by
  have ha : a ∈ X.names := h.left.chan
  refine Abstract.soundM (equivOfNodes (hw := rfl) (hn := mem_rule_names ha)
    (G := enc X _ h)
    (H := comp (par (redex a) (id' sig (Iface.ofNames X)) (ruleITO a X)) (pair X p q h'))
    (fun
      | .inl none => .inr (.inl false)
      | .inl (some v) => .inl (.inl v)
      | .inr none => .inr (.inl true)
      | .inr (some v) => .inl (.inr v))
    (fun
      | .inl (.inl v) => .inl (some v)
      | .inl (.inr v) => .inr (some v)
      | .inr (.inl false) => .inl none
      | .inr (.inl true) => .inr none
      | .inr (.inr e) => e.elim)
    ?_ ?_ (fun e => e.elim) ?_ ?_ ?_ ?_)
  · rintro ((_ | _) | (_ | _)) <;> rfl
  · rintro ((_ | _) | ((_ | _) | e))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact e.elim
  · rintro (e | (e | e)) <;> exact e.elim
  · rintro ((_ | _) | (_ | _)) <;> rfl
  · rintro ((_ | v) | (_ | v))
    · rfl
    · dsimp only [enc, comp, pair, Bg.toPlace, PlaceGraph.compPrnt, encPrnt, pairPrnt, up]
      cases up p v <;> rfl
    · rfl
    · dsimp only [enc, comp, pair, Bg.toPlace, PlaceGraph.compPrnt, encPrnt, pairPrnt, up]
      cases up q v <;> rfl
  · rintro ((_ | _) | (_ | _)) i j <;> rfl

/-- **The reactum, instantiated, is the encoding of `p | q`.** -/
theorem agent_reactum (X : NameSet Nat) (a : Nat) (ha : a ∈ X.names) (p q : Proc)
    (h : NamesIn X (.par p q)) :
    agent X _ h = Abstract.mk (comp (par (reactum a) (id' sig (Iface.ofNames X)) (ruleITO a X))
      (pair X p q h)) := by
  refine Abstract.soundM (equivOfNodes (hw := rfl) (hn := mem_rule_names ha)
    (G := enc X _ h)
    (H := comp (par (reactum a) (id' sig (Iface.ofNames X)) (ruleITO a X)) (pair X p q h))
    (fun v => .inl v)
    (fun
      | .inl v => v
      | .inr (.inl e) => e.elim
      | .inr (.inr e) => e.elim)
    (fun _ => rfl) ?_ (fun e => e.elim) ?_ ?_ ?_ ?_)
  · rintro (_ | (e | e))
    · rfl
    · exact e.elim
    · exact e.elim
  · rintro (e | (e | e)) <;> exact e.elim
  · rintro (_ | _) <;> rfl
  · rintro (v | v)
    · dsimp only [enc, comp, pair, Bg.toPlace, PlaceGraph.compPrnt, encPrnt, pairPrnt, up]
      cases up p v <;> rfl
    · dsimp only [enc, comp, pair, Bg.toPlace, PlaceGraph.compPrnt, encPrnt, pairPrnt, up]
      cases up q v <;> rfl
  · rintro (_ | _) i j <;> rfl


/-- **A communication on `a` is a reaction**: the rule for `a`, with the
    parameter `pair p q`, in the identity context. -/
theorem react_comm (X : NameSet Nat) (a : Nat) (p q : Proc)
    (h : NamesIn X (.par (.pre (.snd a) p) (.pre (.rcv a) q))) :
    React ccsRules (agent X _ h) (agent X (.par p q) (h.left.pre.par h.right.pre)) := by
  have h' : NamesIn X (.par p q) := h.left.pre.par h.right.pre
  have hd := pair_noEdges X p q h'
  refine ⟨(commRule a).ground (pair X p q h') hd, _, id' sig _,
    ⟨commRule a, X, pair X p q h', hd, ⟨a, rfl⟩, rfl⟩, active_id _, ?_, ?_⟩
  · exact (agent_redex X a p q h h').trans (Abstract.id_comp _).symm
  · exact ((agent_reactum X a h.left.chan p q h').trans
      (Abstract.mk_comp_right _ (inst_id (pair X p q h') hd).symm)).trans
      (Abstract.id_comp _).symm

/-- Structural congruence keeps the names. -/
theorem sc_names {p q : Proc} (h : SC p q) (n : Nat) : n ∈ names p ↔ n ∈ names q := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | parNil p => simp [names]
  | parComm p q => simp only [names, List.mem_append]; exact Or.comm
  | parAssoc p q r => simp only [names, List.mem_append, or_assoc]
  | parCong _ _ ih₁ ih₂ => simp only [names, List.mem_append]; exact or_congr ih₁ ih₂

theorem NamesIn.of_sc {X : NameSet Nat} {p q : Proc} (h : SC p q) (hp : NamesIn X p) :
    NamesIn X q := fun n hn => hp n ((sc_names h n).mpr hn)

/-- Reduction keeps the names within `X`. -/
theorem red_names {X : NameSet Nat} {p q : Proc} (h : Red p q) (hp : NamesIn X p) :
    NamesIn X q := by
  induction h with
  | comm α p q _ => exact hp.left.pre.par hp.right.pre
  | parL q _ ih => exact (ih hp.left).par hp.right
  | parR p _ ih => exact hp.left.par (ih hp.right)
  | struct h₁ _ h₂ ih => exact (ih (hp.of_sc h₁)).of_sc h₂

/-- **Soundness: every CCS reduction is a reaction of the encodings.** -/
theorem red_sound {X : NameSet Nat} {p q : Proc} (h : Red p q) (hp : NamesIn X p) :
    React ccsRules (agent X p hp) (agent X q (red_names h hp)) := by
  induction h with
  | comm α p q hβ =>
      subst hβ
      cases α with
      | snd a => exact react_comm X a p q hp
      | rcv a =>
          have hs : NamesIn X (.par (.pre (.snd a) q) (.pre (.rcv a) p)) :=
            hp.right.par hp.left
          rw [sc_sound (.parComm _ _) hp hs,
            sc_sound (.parComm p q) (red_names (.comm (.rcv a) p q rfl) hp)
              (hs.left.pre.par hs.right.pre)]
          exact react_comm X a q p hs
  | parL q _ ih =>
      have e := agent_par X _ q hp.left hp.right
      have e' := agent_par X _ q (red_names ‹Red _ _› hp.left) hp.right
      rw [show agent X _ hp = _ from e, show agent X _ _ = _ from e']
      exact React.comp_mk (ih hp.left) _ (ctxPar_active X q hp.right)
  | parR p _ ih =>
      have hs : NamesIn X (.par _ p) := hp.right.par hp.left
      have hs' := red_names (.parL p ‹Red _ _›) hs
      rw [sc_sound (.parComm _ _) hp hs, sc_sound (.parComm _ _) _ hs']
      have e := agent_par X _ p hp.right hp.left
      have e' := agent_par X _ p (red_names ‹Red _ _› hp.right) hp.left
      rw [show agent X _ hs = _ from e, show agent X _ hs' = _ from e']
      exact React.comp_mk (ih hp.right) _ (ctxPar_active X p hp.left)
  | struct h₁ _ h₂ ih =>
      have hp' := hp.of_sc h₁
      rw [sc_sound h₁ hp hp', ← sc_sound h₂ (red_names ‹Red _ _› hp') _]
      exact ih hp'


/-! ## An invariant: a receive node at the top

Equal abstract agents have it together, since a support equivalence keeps
controls and parents and leaning keeps both.  It tells apart agents whose
receive prefixes are guarded differently. -/

/-- Some receive node sits directly in a region. -/
def TopRcv {I J : Iface Nat} (G : Bg sig I J) : Prop :=
  ∃ v, G.ctrl v = .rcv ∧ ∃ r, G.prnt (.inr v) = .inr r

theorem TopRcv.of_equiv {I J I' J' : Iface Nat} {ι : IfaceIso I I'} {κ : IfaceIso J J'}
    {G : Bg sig I J} {H : Bg sig I' J'} (e : SupportEquivI ι κ G H) (h : TopRcv H) :
    TopRcv G := by
  obtain ⟨w, hc, r, hr⟩ := h
  refine ⟨e.nodeFrom w, ?_, ?_⟩
  · rw [← e.ctrl_eq, e.node_right]; exact hc
  · have hp := e.prnt_eq (.inr (e.nodeFrom w))
    have hl : H.prnt (mapPlaceI ι e.nodeTo (.inr (e.nodeFrom w))) = H.prnt (.inr w) := by
      show H.prnt (.inr (e.nodeTo (e.nodeFrom w))) = _
      rw [e.node_right]
    rw [hl, hr] at hp
    cases hg : G.prnt (.inr (e.nodeFrom w)) with
    | inl u => rw [hg] at hp; cases hp
    | inr r' => exact ⟨r', rfl⟩

/-- **Equal agents agree on `TopRcv`.** -/
theorem TopRcv.of_mk_eq {J J' : Iface Nat} {G : Bg sig Iface.origin J}
    {H : Bg sig Iface.origin J'} (h : Abstract.mk G = Abstract.mk H) (hH : TopRcv H) :
    TopRcv G := by
  have h' : LeanSetEquiv ⟨_, _, G⟩ ⟨_, _, H⟩ := Quotient.exact h
  cases h' with
  | mk hI hJ e =>
      obtain ⟨e⟩ := e
      exact TopRcv.of_equiv (G := G.lean) (H := H.lean) e hH


/-! ## Towards completeness

Every control of `sig` is passive, so an active context has no node above
any of its sites: each site sits directly in a region.  A redex can
therefore only occur at the top level of an encoded process, which is
where CCS's communication happens. -/

/-- **In an active context over `sig`, every site sits directly in a
    region.** -/
theorem active_flat {I K : Iface Nat} (D : Bg sig I K) (h : D.Active) (s : Fin I.width) :
    ∃ r, D.prnt (.inl s) = .inr r := by
  cases hs : D.prnt (.inl s) with
  | inl v =>
      have := h s v (.parent hs)
      exact absurd this (by simp [NodeActive, sig_passive])
  | inr r => exact ⟨r, rfl⟩

end Bigraph.CCS

namespace Bigraph

/-- Print `CCS.agent X P h` as `⟦P⟧`. -/
@[scoped app_unexpander CCS.agent]
def unexpandCCSAgent : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $p $_) => `(⟦$p⟧)
  | _ => throw ()

end Bigraph

/-! ## Axiom bounds -/


