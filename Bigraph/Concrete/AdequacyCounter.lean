/-
  **TR-580 Theorem 13.7 fails for rules that copy a parameter: Jensen's
  counterexample, re-derived and kernel-checked** (the adequacy of engaged
  transitions; [JM04, §13, p. 85]; round 9, third layer).

  **Credit.** The counterexample is not new. Up to the names of the
  controls (`A`, `K`, `W` here; `L`, `M`, `N` there) it is Example 8.17 of
  Milner's book, *The space and motion of communicating agents* ([Mil08,
  p. 90], the author's draft of 1 December 2008), where Milner credits it
  to Ole Jensen. Jensen's monograph ([Jen06, p. 90]) refers to an example
  in Milner's *Pure bigraphs: structure and dynamics* ([Mil06]) of a
  non-affine simple BRS for which PE is not adequate; that paper has not
  been seen here, and its report version ([Mil05], TR-614) still
  states the theorem without the condition. The repair,
  adequacy for rules that copy no parameter twice, is [Jen06,
  Thm 5.30(2)] and [Mil08, Thm 8.19]; `AdequacyLinear.lean`
  mechanises it. Jensen's Thm 5.30(1) needs no such condition for OPEN
  agents; `a₀ = /e K_e` has a closed link. Locus re-derived the
  countermodel while screening TR-580's proof, before checking it against
  the book; what is new here is the kernel check, not the counterexample.

  The theorem: in a hard concrete BRS that is simple, relative FPE
  bisimilarity `∼^FPE` coincides with bisimilarity `∼` on free prime agents.
  The countermodel, in ´BIG_h with pure (so free) interfaces:

  * controls `A` (non-atomic), `K` (atomic, one port), `W` (atomic);
  * rules `dup : A.□ —▷ □ | □` (the parameter duplicated) and
    `link2 : K_x | K_x —▷ K_x`; both parametric redexes are simple
    (`rules_simple`);
  * agents `a₀ = /e K_e` (a `K` on a closed link) and `a₁ = W`.

  Neither agent has an engaged transition (`no_engaged₀`, `no_engaged₁`), so
  `a₀ ∼^FPE a₁` vacuously (`relBisim`). But `a₀ ≁ a₁` (`not_bisim`): by the
  congruence (Cor 12.4), `A.(a₀) ∼ A.(a₁)` would follow; `A.(/e K_e)`
  reacts by `dup` to `/e(K_e | K_e)` (`trans_x₀`), whose two `K`s share the
  closed link and so react again by `link2` (`trans_b₀`), while every
  reaction of `A.W` leads to an agent made of `W`s (`trans_x₁_allW`), which
  does not react (`allW_no_trans`).

  The copies share the link because TR-580's instantiation (Def 9.18)
  decomposes a parameter as a wiring over discrete primes and keeps the
  wiring, closures included, OUTSIDE the copies — here the parameter is the
  discrete `K_x` and the closure `/x` is in the context, so both copies are
  closed into the one edge. The proof of Thm 13.7 (Case 3) relies on Prop
  9.22, whose first part (with Prop 9.21) treats the copies of a prime as
  independent, `C ∘ (a₀ ⊗ ⋯ ⊗ a_{k−1})`, each with its own closed links;
  `inst_shares_edge` shows the two copies of `/e K_e` linked to one edge.

  The reactions are proved as identity-labelled transitions from right
  cancellation of their (epi) redexes (`rcancel_ground`); the
  decompositions of concrete agents are checked by case analysis and
  kernel evaluation.
-/
import Bigraph.Concrete.Parametric
import Bigraph.Concrete.Example6Unloc
import Bigraph.Concrete.GroundCancel

set_option autoImplicit false

namespace Bigraph.Concrete

namespace AdequacyCounter

/-! ## The signature -/

/-- The controls: `A`, `K` and `W`. -/
inductive Ctl where
  | A
  | K
  | W

/-- `A` non-atomic of arity 0, `K` atomic of arity 1, `W` atomic of arity
    0; every non-atomic control active. -/
def sig : Sig Ctl where
  ar := fun
    | .A => 0
    | .K => 1
    | .W => 0
  atomic := fun
    | .A => false
    | .K => true
    | .W => true
  active := fun _ _ => true

/-- The name set `{0}`. -/
def N0 : NSet where
  mem := fun
    | 0 => true
    | _ + 1 => false
  bound := 1
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | _ + 1, _ => rfl
  bound_tight := .inr rfl

/-! ## Flat ground bigraphs: atoms directly in roots -/

/-- The link of the port `i` of a node of control `o`: only a `K`-node has a
    port, `0`, linked to `l`. -/
def portLink (o : Option Ctl) (l : Lk) (i : Nat) : Option Lk :=
  match o, i with
  | some .K, 0 => some l
  | _, _ => none

theorem portLink_isSome (c : Nat → Option Ctl) (v : Nat) (l : Lk) (i : Nat) :
    (portLink (c v) l i).isSome = portB sig c v i := by
  unfold portB
  cases c v with
  | none => rfl
  | some k => cases k <;> cases i <;> rfl

/-- The parent of the place `w` in a flat ground place graph: a node lies in
    the root `rt v`, a non-node is its own parent. -/
def flatPrnt {n : Nat} (c : Nat → Option Ctl) (rt : Nat → Fin n) : Fin 0 ⊕ Nat → Nat ⊕ Fin n
  | .inl s => s.elim0
  | .inr v => match c v with
    | some _ => .inr (rt v)
    | none => .inl v

theorem flatPrnt_node {n : Nat} {c : Nat → Option Ctl} (rt : Nat → Fin n) {v : Nat} {k : Ctl}
    (h : c v = some k) : flatPrnt c rt (.inr v) = .inr (rt v) := by
  show (match c v with | some _ => _ | none => _) = _
  rw [h]

theorem flatPrnt_none {n : Nat} {c : Nat → Option Ctl} (rt : Nat → Fin n) {v : Nat}
    (h : c v = none) : flatPrnt c rt (.inr v) = .inl v := by
  show (match c v with | some _ => _ | none => _) = _
  rw [h]

/-- No place of a flat ground place graph has a node as its parent. -/
theorem flatPrnt_ne_inl {n : Nat} {c : Nat → Option Ctl} (rt : Nat → Fin n)
    (w : Fin 0 ⊕ Nat) (hw : ∀ v, w = .inr v → c v ≠ none) (u : Nat) :
    flatPrnt c rt w ≠ .inl u := by
  cases w with
  | inl s => exact s.elim0
  | inr v =>
      cases hc : c v with
      | none => exact absurd hc (hw v rfl)
      | some k => rw [flatPrnt_node rt hc]; exact fun h => nomatch h

/-- **A flat ground place graph** `0 → n`: the nodes `c`, each in the root
    `rt v`. -/
def flatP (n : Nat) (c : Nat → Option Ctl) (rt : Nat → Fin n) (N : Nat)
    (hN : ∀ v, N ≤ v → c v = none) : PlG sig 0 n where
  ctrl := c
  prnt := flatPrnt c rt
  bound := tightBound c N
  bound_spec := tightBound_spec c N hN
  bound_tight := tightBound_tight c N
  junk := fun _ hv => flatPrnt_none rt hv
  closed := fun w u hw h => absurd h (flatPrnt_ne_inl rt w hw u)
  acyclic := ⟨fun _ => 0, fun v u hv h =>
    absurd h (flatPrnt_ne_inl rt (.inr v) (fun x e => by cases e; exact hv) u)⟩
  atomic := fun w u _ hw h _ => absurd h (flatPrnt_ne_inl rt w hw u)

/-- The links of a flat ground link graph: the port of a `K`-node `v` linked
    to `lk v`. -/
def flatLink (c : Nat → Option Ctl) (lk : Nat → Lk) : Pt → Option Lk
  | .name _ => none
  | .port v i => portLink (c v) (lk v) i

/-- **A flat ground link graph** `∅ → Y`: the nodes `c`, the edges `E`, the
    port of the `K`-node `v` linked to `lk v`. -/
def flatL (Y : NSet) (c : Nat → Option Ctl) (E : Nat → Bool) (lk : Nat → Lk) (N : Nat)
    (hN : ∀ v, N ≤ v → ((c v).isSome || E v) = false)
    (hne : ∀ v, c v ≠ none → E v = false)
    (hlE : ∀ v e, c v = some .K → lk v = .edge e → E e = true)
    (hlN : ∀ v y, c v = some .K → lk v = .name y → Y.mem y = true) : LiG sig NSet.empty Y where
  ctrl := c
  edge := E
  link := flatLink c lk
  bound := tightB (fun v => (c v).isSome || E v) N
  bound_spec := tightB_spec _ N hN
  bound_tight := tightB_tight _ N
  node_edge := hne
  dom_name := fun _ => rfl
  dom_port := fun v i => portLink_isSome c v (lk v) i
  cod_edge := fun p e h => by
    cases p with
    | name x => exact nomatch h
    | port v i =>
        have h' : portLink (c v) (lk v) i = some (.edge e) := h
        cases hc : c v with
        | none => rw [hc] at h'; exact nomatch h'
        | some k =>
            rw [hc] at h'
            cases k with
            | A => exact nomatch h'
            | W => exact nomatch h'
            | K =>
                cases i with
                | zero => exact hlE v e hc (Option.some.inj h')
                | succ i => exact nomatch h'
  cod_name := fun p y h => by
    cases p with
    | name x => exact nomatch h
    | port v i =>
        have h' : portLink (c v) (lk v) i = some (.name y) := h
        cases hc : c v with
        | none => rw [hc] at h'; exact nomatch h'
        | some k =>
            rw [hc] at h'
            cases k with
            | A => exact nomatch h'
            | W => exact nomatch h'
            | K =>
                cases i with
                | zero => exact hlN v y hc (Option.some.inj h')
                | succ i => exact nomatch h'


/-- **A flat ground bigraph** `ε → ⟨n, Y⟩`. -/
def flat (n : Nat) (Y : NSet) (c : Nat → Option Ctl) (rt : Nat → Fin n) (E : Nat → Bool)
    (lk : Nat → Lk) (N : Nat) (hN : ∀ v, N ≤ v → ((c v).isSome || E v) = false)
    (hne : ∀ v, c v ≠ none → E v = false)
    (hlE : ∀ v e, c v = some .K → lk v = .edge e → E e = true)
    (hlN : ∀ v y, c v = some .K → lk v = .name y → Y.mem y = true) :
    Big sig Face.origin ⟨n, Y⟩ :=
  ⟨flatP n c rt N (fun v hv => none_of_isSome_false (bor_false (hN v hv)).1),
    flatL Y c E lk N hN hne hlE hlN, rfl⟩

/-- A flat ground place graph is hard when every root has a node and every
    node is atomic. -/
theorem flatP_hard {n : Nat} {c : Nat → Option Ctl} {rt : Nat → Fin n} {N : Nat}
    {hN : ∀ v, N ≤ v → c v = none} (hroot : ∀ j : Fin n, ∃ v k, c v = some k ∧ rt v = j)
    (hat : ∀ v k, c v = some k → sig.atomic k = true) : (flatP n c rt N hN).Hard := by
  refine ⟨fun j hb => ?_, fun v k hc ha _ => nomatch (hat v k hc).symm.trans ha⟩
  obtain ⟨v, k, hv, hr⟩ := hroot j
  refine hb (.inr v) (fun x e => by cases e; show c v ≠ none; rw [hv]; exact fun h => nomatch h) ?_
  show flatPrnt c rt (.inr v) = .inr j
  rw [flatPrnt_node rt hv, hr]

/-- **A flat ground hard bigraph**: every root has a node, every node is
    atomic. -/
def flatH (n : Nat) (Y : NSet) (c : Nat → Option Ctl) (rt : Nat → Fin n) (E : Nat → Bool)
    (lk : Nat → Lk) (N : Nat) (hN : ∀ v, N ≤ v → ((c v).isSome || E v) = false)
    (hne : ∀ v, c v ≠ none → E v = false)
    (hlE : ∀ v e, c v = some .K → lk v = .edge e → E e = true)
    (hlN : ∀ v y, c v = some .K → lk v = .name y → Y.mem y = true)
    (hroot : ∀ j : Fin n, ∃ v k, c v = some k ∧ rt v = j)
    (hat : ∀ v k, c v = some k → sig.atomic k = true) : BigH sig Face.origin ⟨n, Y⟩ :=
  ⟨flat n Y c rt E lk N hN hne hlE hlN,
    flatP_hard (hN := fun v hv => none_of_isSome_false (bor_false (hN v hv)).1) hroot hat⟩

/-- Every element of `Fin 1` is `0`. -/
theorem fin1_eq (j : Fin 1) : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)

/-! ## The agents -/

/-- The nodes of `a₀`: the `K`-node `0`. -/
def cK0 : Nat → Option Ctl
  | 0 => some .K
  | _ + 1 => none

/-- The edges of `a₀`: the edge `3`. -/
def E3 : Nat → Bool
  | 3 => true
  | _ => false

/-- **The agent `a₀ = /e K_e`**: the `K`-node `0` in region 0, its port
    linked to the edge `3`. -/
def a₀ : BigH sig Face.origin ⟨1, NSet.empty⟩ :=
  flatH 1 NSet.empty cK0 (fun _ => 0) E3 (fun _ => .edge 3) 4
      (fun
        | 0, h => absurd h (by decide)
        | 1, h => absurd h (by decide)
        | 2, h => absurd h (by decide)
        | 3, h => absurd h (by decide)
        | _ + 4, _ => rfl)
      (fun
        | 0, _ => rfl
        | _ + 1, h => absurd rfl h)
      (fun _ e _ h => by cases h; rfl)
      (fun _ _ _ h => nomatch h)
      (fun j => ⟨0, .K, rfl, (fin1_eq j).symm⟩)
      (fun
        | 0, _, h => by cases h; rfl
        | _ + 1, _, h => nomatch h)

/-- The nodes of `a₁`: the `W`-node `0`. -/
def cW0 : Nat → Option Ctl
  | 0 => some .W
  | _ + 1 => none

/-- **The agent `a₁ = W`**: the `W`-node `0` in region 0. -/
def a₁ : BigH sig Face.origin ⟨1, NSet.empty⟩ :=
  flatH 1 NSet.empty cW0 (fun _ => 0) (fun _ => false) (fun _ => .edge 0) 1
      (fun
        | 0, h => absurd h (by decide)
        | _ + 1, _ => rfl)
      (fun _ _ => rfl)
      (fun
        | 0, _, h, _ => nomatch h
        | _ + 1, _, h, _ => nomatch h)
      (fun _ _ _ h => nomatch h)
      (fun j => ⟨0, .W, rfl, (fin1_eq j).symm⟩)
      (fun
        | 0, _, h => by cases h; rfl
        | _ + 1, _, h => nomatch h)

/-! ## The prefix `A.□` -/

/-- The nodes of `A.□`: the `A`-node `1`. -/
def cA1 : Nat → Option Ctl
  | 1 => some .A
  | _ => none

/-- The parents of `A.□`: the site in the node `1`, the node `1` in the root. -/
def prntA1 : Fin 1 ⊕ Nat → Nat ⊕ Fin 1
  | .inl _ => .inl 1
  | .inr 1 => .inr 0
  | .inr v => .inl v

/-- The place graph of `A.□ : 1 → 1`. -/
def pA1 : PlG sig 1 1 where
  ctrl := cA1
  prnt := prntA1
  bound := 2
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | _ + 2, _ => rfl
  bound_tight := .inr (fun h => nomatch h)
  junk := fun
    | 0, _ => rfl
    | 1, h => nomatch h
    | _ + 2, _ => rfl
  closed := fun
    | .inl _, _, _, h => by cases h; exact fun h' => nomatch h'
    | .inr 0, _, hw, _ => absurd rfl (hw 0 rfl)
    | .inr 1, _, _, h => nomatch h
    | .inr (_ + 2), _, hw, _ => absurd rfl (hw _ rfl)
  acyclic := ⟨fun _ => 0, fun
    | 0, _, hv, _ => absurd rfl hv
    | 1, _, _, h => nomatch h
    | _ + 2, _, hv, _ => absurd rfl hv⟩
  atomic := fun
    | .inl _, _, _, _, h, hc => by cases h; cases hc; rfl
    | .inr 0, _, _, hw, _, _ => absurd rfl (hw 0 rfl)
    | .inr 1, _, _, _, h, _ => nomatch h
    | .inr (_ + 2), _, _, hw, _, _ => absurd rfl (hw _ rfl)

/-- The link graph of `A.□ : ∅ → ∅`: the node `1`, nothing linked. -/
def lA1 : LiG sig NSet.empty NSet.empty where
  ctrl := cA1
  edge := fun _ => false
  link := fun _ => none
  bound := 2
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | _ + 2, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun _ _ => rfl
  dom_name := fun _ => rfl
  dom_port := fun
    | 0, _ => rfl
    | 1, i => by cases i <;> rfl
    | _ + 2, _ => rfl
  cod_edge := fun _ _ h => nomatch h
  cod_name := fun _ _ h => nomatch h

/-- **The prefix `A.□ : ⟨1, ∅⟩ → ⟨1, ∅⟩`**: the `A`-node `1` in the root,
    the site in it.  It is the context `C` and the redex of `dup`. -/
def RA : BigH sig ⟨1, NSet.empty⟩ ⟨1, NSet.empty⟩ :=
  ⟨⟨pA1, lA1, rfl⟩,
    ⟨fun j hb => hb (.inr 1) (fun x e => by cases e; exact fun h => nomatch h)
        (by rw [fin1_eq j]; rfl),
      fun v k hc _ hb => by
        match v, hc with
        | 1, _ => exact hb (.inl 0) (fun _ e => nomatch e) rfl⟩⟩

/-! ## Merge and closure -/

/-- **`merge₂ : ⟨2, ∅⟩ → ⟨1, ∅⟩`**: both sites in the root. -/
def merge : BigH sig ⟨2, NSet.empty⟩ ⟨1, NSet.empty⟩ :=
  ⟨⟨PlG.placing (fun _ => 0), LiG.id NSet.empty, rfl⟩,
    ⟨fun j hb => hb (.inl 0) (fun _ e => nomatch e) (by rw [fin1_eq j]; rfl),
      fun _ _ hc => nomatch hc⟩⟩

/-- The edges of a closure: the edge `3`. -/
def cloL (X : NSet) : LiG sig X NSet.empty where
  ctrl := fun _ => none
  edge := E3
  link := fun
    | .name x => if X.mem x = true then some (.edge 3) else none
    | .port _ _ => none
  bound := 4
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | 2, h => absurd h (by decide)
    | 3, h => absurd h (by decide)
    | _ + 4, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun _ h => absurd rfl h
  dom_name := fun x => by
    show (if X.mem x = true then some (Lk.edge 3) else none).isSome = X.mem x
    cases X.mem x <;> rfl
  dom_port := fun _ _ => rfl
  cod_edge := fun p e h => by
    cases p with
    | name x =>
        have h' := (LiG.ite_some h).2
        cases h'
        rfl
    | port _ _ => exact nomatch h
  cod_name := fun p y h => by
    cases p with
    | name x => exact nomatch (LiG.ite_some h).2
    | port _ _ => exact nomatch h

/-- **The closure `/X : ⟨n, X⟩ → ⟨n, ∅⟩`**: the identity on places, every
    name of `X` linked to the one edge `3`. -/
def clo (n : Nat) (X : NSet) : BigH sig ⟨n, X⟩ ⟨n, NSet.empty⟩ :=
  ⟨⟨PlG.id n, cloL X, rfl⟩, PlG.hard_id n⟩

/-! ## The rules -/

/-- The nodes of `K_x | K_x`: the `K`-nodes `1` and `2`. -/
def cK12 : Nat → Option Ctl
  | 1 => some .K
  | 2 => some .K
  | _ => none

/-- The nodes of `K_x`: the `K`-node `1`. -/
def cK1 : Nat → Option Ctl
  | 1 => some .K
  | _ => none

/-- **`K_x | K_x : ε → ⟨1, {x}⟩`**, `x = 0`: the `K`-nodes `1` and `2` in the
    root, both ports linked to `x`. -/
def RK2 : BigH sig ⟨0, NSet.empty⟩ ⟨1, N0⟩ :=
  flatH 1 N0 cK12 (fun _ => 0) (fun _ => false) (fun _ => .name 0) 3
      (fun
        | 0, h => absurd h (by decide)
        | 1, h => absurd h (by decide)
        | 2, h => absurd h (by decide)
        | _ + 3, _ => rfl)
      (fun _ _ => rfl)
      (fun _ _ _ h => nomatch h)
      (fun _ _ _ h => by cases h; rfl)
      (fun j => ⟨1, .K, rfl, (fin1_eq j).symm⟩)
      (fun
        | 1, _, h => by cases h; rfl
        | 2, _, h => by cases h; rfl
        | 0, _, h => nomatch h
        | _ + 3, _, h => nomatch h)

/-- **`K_x : ε → ⟨1, {x}⟩`**, `x = 0`: the `K`-node `1` in the root, its port
    linked to `x`. -/
def RK1 : BigH sig ⟨0, NSet.empty⟩ ⟨1, N0⟩ :=
  flatH 1 N0 cK1 (fun _ => 0) (fun _ => false) (fun _ => .name 0) 2
      (fun
        | 0, h => absurd h (by decide)
        | 1, h => absurd h (by decide)
        | _ + 2, _ => rfl)
      (fun _ _ => rfl)
      (fun _ _ _ h => nomatch h)
      (fun _ _ _ h => by cases h; rfl)
      (fun j => ⟨1, .K, rfl, (fin1_eq j).symm⟩)
      (fun
        | 1, _, h => by cases h; rfl
        | 0, _, h => nomatch h
        | _ + 2, _, h => nomatch h)

/-- **The rule `dup`**: `A.(p) —▷ p | p`, the redex `A.□ : 1 → 1`, the
    reactum `merge₂ : 2 → 1`, both sites of the reactum receiving the
    parameter. -/
def dup : PRule sig where
  m := 1
  m' := 2
  J := ⟨1, NSet.empty⟩
  R := RA
  R' := merge
  η := fun _ => 0

/-- **The rule `link2`**: `K_x | K_x —▷ K_x`, with no parameter. -/
def link2 : PRule sig where
  m := 0
  m' := 0
  J := ⟨1, N0⟩
  R := RK2
  R' := RK1
  η := Fin.elim0

/-- **The rules**: `dup` and `link2`. -/
def rules : PRule sig → Prop := fun ρ => ρ = dup ∨ ρ = link2

/-- **The rule `unwrap`**: `A.(p) —▷ p`, the redex `A.□` again, the
    reactum the identity: its one site receives the parameter once. A
    LINEAR variant of `dup` (round 10). -/
def unwrap : PRule sig where
  m := 1
  m' := 1
  J := ⟨1, NSet.empty⟩
  R := RA
  R' := (BIGH sig).id ⟨1, NSet.empty⟩
  η := fun j => j

/-- **The rule `drop`**: `A.(p) —▷ W`, the parameter discarded. A LINEAR
    variant of `dup` (round 10). -/
def drop : PRule sig where
  m := 1
  m' := 0
  J := ⟨1, NSet.empty⟩
  R := RA
  R' := a₁
  η := Fin.elim0

/-- **Every rule of this file**: `dup`, `link2` and the linear variants. -/
def allRules : PRule sig → Prop := fun ρ => ρ = dup ∨ ρ = link2 ∨ ρ = unwrap ∨ ρ = drop

/-- `rules` are among them. -/
theorem rules_all : ∀ ρ, rules ρ → allRules ρ := fun _ h => h.elim .inl (fun h => .inr (.inl h))

/-! ## The parameters -/

/-- The names `X = {0}` of the ground `dup` rule used here are disjoint from
    the (empty) outer names of its redex. -/
theorem dup_hX : dup.J.names.Disjoint N0 := fun _ h => nomatch h.1

/-- The names `X = ∅` of the ground `link2` rule used here. -/
theorem link2_hX : link2.J.names.Disjoint NSet.empty := fun _ h => nomatch h.2

/-- **The parameter `K_x` of `dup`**, `x = 0`: the `K`-node `0` in the region,
    its port linked to `x`. -/
def dPar : BigH sig Face.origin (Face.tensor ⟨1, NSet.empty⟩ ⟨0, N0⟩) :=
  flatH 1 (NSet.empty.union N0) cK0 (fun _ => 0) (fun _ => false) (fun _ => .name 0) 1
    (fun
      | 0, h => absurd h (by decide)
      | _ + 1, _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ _ h => nomatch h)
    (fun _ _ _ h => by cases h; rfl)
    (fun j => ⟨0, .K, rfl, (fin1_eq j).symm⟩)
    (fun
      | 0, _, h => by cases h; rfl
      | _ + 1, _, h => nomatch h)

/-- The roots of the instance: the node `1` in region 0, the node `2` in
    region 1. -/
def rt12 : Nat → Fin 2
  | 1 => 0
  | _ => 1

/-- **The instance `η̄(K_x)` of `dup`**: two copies of the parameter, the
    `K`-nodes `1` and `2`, one in each region, both ports linked to `x`. -/
def dInst : BigH sig Face.origin ⟨2, NSet.empty.union N0⟩ :=
  flatH 2 (NSet.empty.union N0) cK12 rt12 (fun _ => false) (fun _ => .name 0) 3
    (fun
      | 0, h => absurd h (by decide)
      | 1, h => absurd h (by decide)
      | 2, h => absurd h (by decide)
      | _ + 3, _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ _ h => nomatch h)
    (fun _ _ _ h => by cases h; rfl)
    (fun
      | ⟨0, _⟩ => ⟨1, .K, rfl, rfl⟩
      | ⟨1, _⟩ => ⟨2, .K, rfl, rfl⟩)
    (fun
      | 1, _, h => by cases h; rfl
      | 2, _, h => by cases h; rfl
      | 0, _, h => nomatch h
      | _ + 3, _, h => nomatch h)

/-- **The (empty) parameter of `link2`.** -/
def dNil : BigH sig Face.origin (Face.tensor ⟨0, NSet.empty⟩ ⟨0, NSet.empty⟩) :=
  ⟨⟨PlG.id 0, LiG.id NSet.empty, rfl⟩, PlG.hard_id 0⟩

example : (Big.inst (fun _ : Fin 2 => (0 : Fin 1)) a₀.big).L.link (.port 1 0) = some (.edge 9) := rfl
example : (Big.inst dup.η dPar.big).P.ctrl 2 = some .K := rfl

/-! ## The redexes are simple -/

/-- **Both parametric redexes are simple** (TR-580 Def 13.1). -/
theorem rules_simple : ∀ ρ, rules ρ → Simple ρ.R := by
  rintro ρ (rfl | rfl)
  · refine ⟨(fun y hy => nomatch hy), (fun r => RA.hard.1 r),
      (fun s s' _ => (fin1_eq s).trans (fin1_eq s').symm), rfl, (fun _ => rfl),
      (fun s r h => nomatch h)⟩
  · refine ⟨(fun y hy => ⟨.port 1 0, ?_⟩), (fun r => RK2.hard.1 r), (fun s => s.elim0), rfl,
      (fun _ => rfl), (fun s => s.elim0)⟩
    match y, hy with
    | 0, _ => rfl

/-- **Every redex of this file is simple**: `unwrap` and `drop` share
    `dup`'s. -/
theorem allRules_simple : ∀ ρ, allRules ρ → Simple ρ.R := by
  have hA : Simple dup.R := rules_simple _ (.inl rfl)
  rintro ρ (rfl | rfl | rfl | rfl)
  · exact hA
  · exact rules_simple _ (.inr rfl)
  · exact hA
  · exact hA

/-! ## The gap in Props 9.21/9.22 -/

/-- **The two copies of `/e K_e` under the instantiation `2 → 1` are linked
    to one and the same edge** (TR-580 Def 9.18 keeps a parameter's wiring
    outside its copies), where Props 9.21/9.22 treat the copies of a prime
    as independent, each with its own closed link. -/
theorem inst_shares_edge : ∃ u₀ u₁ e : Nat, u₀ ≠ u₁ ∧
    (Big.inst (fun _ : Fin 2 => (0 : Fin 1)) a₀.big).L.link (.port u₀ 0) = some (.edge e) ∧
    (Big.inst (fun _ : Fin 2 => (0 : Fin 1)) a₀.big).L.link (.port u₁ 0) = some (.edge e) :=
  ⟨1, 2, 9, by decide, rfl, rfl⟩


/-! ## The first reaction: `A.(/e K_e) ⟶ /e(K_e | K_e)` -/

/-- `a₀` and the prefix share no node or edge. -/
theorem disj_a₀_RA : a₀.big.L.Disjoint RA.big.L := fun v ⟨h1, h2⟩ => by
  match v, h1, h2 with
  | 0, _, h => exact nomatch h
  | 1, h, _ => exact nomatch h
  | 2, h, _ => exact nomatch h
  | 3, _, h => exact nomatch h
  | _ + 4, h, _ => exact nomatch h

/-- `a₁` and the prefix share no node or edge. -/
theorem disj_a₁_RA : a₁.big.L.Disjoint RA.big.L := fun v ⟨h1, h2⟩ => by
  match v, h1, h2 with
  | 0, _, h => exact nomatch h
  | _ + 1, h, _ => exact nomatch h

/-- **`A.(a₀) = A.(/e K_e)`.** -/
def x₀ : BigH sig Face.origin ⟨1, NSet.empty⟩ :=
  ⟨RA.big.comp a₀.big disj_a₀_RA, PlG.hard_comp (Big.disjointP disj_a₀_RA) a₀.hard RA.hard⟩

/-- **`A.(a₁) = A.W`.** -/
def x₁ : BigH sig Face.origin ⟨1, NSet.empty⟩ :=
  ⟨RA.big.comp a₁.big disj_a₁_RA, PlG.hard_comp (Big.disjointP disj_a₁_RA) a₁.hard RA.hard⟩

theorem comp_x₀ : (BIGH sig).Comp RA a₀ x₀ := ⟨disj_a₀_RA, rfl⟩
theorem comp_x₁ : (BIGH sig).Comp RA a₁ x₁ := ⟨disj_a₁_RA, rfl⟩

/-- The parameter and the redex context of `dup` share no node or edge. -/
theorem disj_dPar : dPar.big.L.Disjoint (dup.redexX N0 dup_hX).big.L := fun v ⟨h1, h2⟩ => by
  match v, h1, h2 with
  | 0, _, h => exact nomatch h
  | _ + 1, h, _ => exact nomatch h

/-- **The ground redex `A.K_x`** of `dup` at the parameter `K_x`. -/
def rDup : BigH sig Face.origin (Face.tensor dup.J ⟨0, N0⟩) :=
  ⟨(dup.redexX N0 dup_hX).big.comp dPar.big disj_dPar,
    PlG.hard_comp (Big.disjointP disj_dPar) dPar.hard (dup.redexX N0 dup_hX).hard⟩

/-- The instance and the reactum context of `dup` share no node or edge. -/
theorem disj_inst : ((BigH.inst dup.η dPar).tr Perm.one).big.L.Disjoint
    (dup.reactumX N0 dup_hX).big.L := fun v ⟨_, h2⟩ => by
  match v, h2 with
  | 0, h => exact nomatch h
  | _ + 1, h => exact nomatch h

/-- **The ground reactum `K_x | K_x`** of `dup` at the parameter `K_x`: two
    copies sharing the name `x`. -/
def yDup : BigH sig Face.origin (Face.tensor dup.J ⟨0, N0⟩) :=
  ⟨(dup.reactumX N0 dup_hX).big.comp ((BigH.inst dup.η dPar).tr Perm.one).big disj_inst,
    PlG.hard_comp (Big.disjointP disj_inst) ((BigH.inst dup.η dPar).tr Perm.one).hard
      (dup.reactumX N0 dup_hX).hard⟩

/-- `K_x` is discrete: no edge, and the name `x` linked by exactly one
    point, the port of the node `0`. -/
theorem dPar_discrete : dPar.big.Discrete := by
  refine ⟨fun _ => rfl, fun y hy => ?_⟩
  match y, hy with
  | 0, _ =>
      refine ⟨.port 0 0, rfl, fun q hq => ?_⟩
      match q, hq with
      | .name _, h => exact nomatch h
      | .port 0 0, _ => rfl
      | .port 0 (_ + 1), h => exact nomatch h
      | .port (_ + 1) _, h => exact nomatch h

/-- A translation by the identity permutation does nothing. -/
theorem tr_one {I J : Face} (A : BigH sig I J) : A.tr Perm.one = A :=
  BigH.ext (Big.tr_fix_eq Perm.one A.big (fun _ _ => rfl))

/-- **`A.K_x ⟶ K_x | K_x` is a ground rule of `dup`.** -/
theorem gen_dup : GenRule rules rDup yDup (fun v => dup.R.big.L.supp (Perm.one.g v)) :=
  .mk (Or.inl rfl) dup_hX dPar_discrete ⟨disj_dPar, rfl⟩ Perm.one ⟨disj_inst, rfl⟩ Perm.one
    Perm.one (tr_one rDup) (tr_one yDup) (fun _ => rfl)


/-- **`A.(/e K_e) = /x ∘ A.K_x`**: the agent is the closure of the ground
    redex. -/
theorem comp_dup_x₀ : (BIGH sig).Comp (clo 1 (NSet.empty.union N0)) rDup x₀ := by
  refine ⟨fun v ⟨h1, h2⟩ => ?_, ?_⟩
  · match v, h1, h2 with
    | 0, _, h => exact nomatch h
    | 1, _, h => exact nomatch h
    | 2, h, _ => exact nomatch h
    | 3, h, _ => exact nomatch h
    | _ + 4, h, _ => exact nomatch h
  · refine Big.ext (PlG.ext ?_ ?_) (LiG.ext ?_ ?_ ?_)
    · funext v
      match v with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
    · funext w
      match w with
      | .inl s => exact s.elim0
      | .inr 0 => rfl
      | .inr 1 => rfl
      | .inr (_ + 2) => rfl
    · funext v
      match v with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
    · funext e
      match e with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | _ + 4 => rfl
    · funext p
      match p with
      | .name _ => rfl
      | .port 0 0 => rfl
      | .port 0 (_ + 1) => rfl
      | .port 1 _ => rfl
      | .port (_ + 2) _ => rfl


/-- `rDup` shows its root and its name: the node `1` in the root, the name
    `0` linked by the port of the node `0`. -/
theorem rcancel_rDup : ∀ {K : Face} (f g : BigH sig (Face.tensor dup.J ⟨0, N0⟩) K)
    (x : BigH sig Face.origin K), (BIGH sig).Comp f rDup x → (BIGH sig).Comp g rDup x → f = g :=
  fun f g x hf hg => rcancel_ground rDup
    (fun j => ⟨1, (fun h => nomatch h), by rw [fin1_eq j]; rfl⟩)
    (fun y hy => match y, hy with
      | 0, _ => ⟨0, 0, rfl⟩
      | _ + 1, h => nomatch h) f g x hf hg

/-- The closure is active: it has no node. -/
theorem active_clo (n : Nat) (X : NSet) : (BRS rules).Active (clo n X) :=
  fun _ _ _ _ h => nomatch h

/-- The ground reactum and the closure share no node or edge. -/
theorem disj_yDup : yDup.big.L.Disjoint (clo 1 (NSet.empty.union N0)).big.L := fun v ⟨h1, h2⟩ => by
  match v, h1, h2 with
  | 0, _, h => exact nomatch h
  | 1, _, h => exact nomatch h
  | 2, _, h => exact nomatch h
  | 3, h, _ => exact nomatch h
  | _ + 4, _, h => exact nomatch h

/-- **`b₀ = /e(K_e | K_e)`**: the reactum of `A.(/e K_e)`, the two copies of
    `K` on the one edge `3`. -/
def b₀ : BigH sig Face.origin ⟨1, NSet.empty⟩ :=
  ⟨(clo 1 (NSet.empty.union N0)).big.comp yDup.big disj_yDup,
    PlG.hard_comp (Big.disjointP disj_yDup) yDup.hard (clo 1 (NSet.empty.union N0)).hard⟩

/-- **`A.(/e K_e) —id▷ /e(K_e | K_e)`** (by `dup`). -/
theorem trans_x₀ : (BRS rules).Trans x₀ ((BRS rules).id ⟨1, NSet.empty⟩)
    (fun j => ∃ i, (BRS rules).wid (clo 1 (NSet.empty.union N0)) i = j) b₀ :=
  ⟨_, rDup, yDup, clo 1 (NSet.empty.union N0), b₀, ⟨_, gen_dup⟩, active_clo 1 _,
    PreCat.ipo_id_of_rcancel (BRS rules).toPreCat rcancel_rDup comp_dup_x₀, rfl,
    ⟨disj_yDup, rfl⟩, SPreCat.SuppEquiv.refl _⟩

/-! ## The second reaction: `/e(K_e | K_e) ⟶ /e K_e` -/

/-- The (empty) parameter and the redex context of `link2` share nothing. -/
theorem disj_dNil : dNil.big.L.Disjoint (link2.redexX NSet.empty link2_hX).big.L :=
  fun _ ⟨h, _⟩ => nomatch h

/-- **The ground redex `K_x | K_x`** of `link2`. -/
def rL2 : BigH sig Face.origin (Face.tensor link2.J ⟨0, NSet.empty⟩) :=
  ⟨(link2.redexX NSet.empty link2_hX).big.comp dNil.big disj_dNil,
    PlG.hard_comp (Big.disjointP disj_dNil) dNil.hard (link2.redexX NSet.empty link2_hX).hard⟩

/-- The (empty) instance and the reactum context of `link2` share nothing. -/
theorem disj_instNil : ((BigH.inst link2.η dNil).tr Perm.one).big.L.Disjoint
    (link2.reactumX NSet.empty link2_hX).big.L := fun v ⟨h1, h2⟩ => by
  match v, h1, h2 with
  | 0, _, h => exact nomatch h
  | 1, h, _ => exact nomatch h
  | _ + 2, _, h => exact nomatch h

/-- **The ground reactum `K_x`** of `link2`. -/
def yL2 : BigH sig Face.origin (Face.tensor link2.J ⟨0, NSet.empty⟩) :=
  ⟨(link2.reactumX NSet.empty link2_hX).big.comp ((BigH.inst link2.η dNil).tr Perm.one).big
      disj_instNil,
    PlG.hard_comp (Big.disjointP disj_instNil) ((BigH.inst link2.η dNil).tr Perm.one).hard
      (link2.reactumX NSet.empty link2_hX).hard⟩

/-- The empty parameter is discrete. -/
theorem dNil_discrete : dNil.big.Discrete := ⟨fun _ => rfl, fun _ h => nomatch h⟩

/-- **`K_x | K_x ⟶ K_x` is a ground rule of `link2`.** -/
theorem gen_link2 : GenRule rules rL2 yL2 (fun v => link2.R.big.L.supp (Perm.one.g v)) :=
  .mk (Or.inr rfl) link2_hX dNil_discrete ⟨disj_dNil, rfl⟩ Perm.one ⟨disj_instNil, rfl⟩ Perm.one
    Perm.one (tr_one rL2) (tr_one yL2) (fun _ => rfl)


/-- The copies of the parameter `K_x` are the nodes `1` and `2`: the instance
    has no node from `3` on. -/
theorem instDup_ctrl (n : Nat) : ((BigH.inst dup.η dPar).tr Perm.one).big.P.ctrl (n + 3) = none := by
  cases h : ((BigH.inst dup.η dPar).tr Perm.one).big.P.ctrl (n + 3) with
  | none => rfl
  | some c =>
      have hn : (Big.inst dup.η dPar.big).P.ctrl (n + 3) ≠ none := by
        change (Big.inst dup.η dPar.big).P.ctrl (n + 3) = some c at h
        rw [h]; exact fun e => nomatch e
      obtain ⟨j, v, e, hr⟩ := Big.inst_node dup.η dPar.big hn
      have hv : dPar.big.P.ctrl v ≠ none := Inst.nodeRoot_node hr
      match v, hv with
      | 0, _ =>
          have : n + 3 = j.val + 1 := by rw [e]; simp [Inst.cpy]
          have := j.isLt
          change j.val < 2 at this
          omega
      | _ + 1, h => exact absurd rfl h

/-- The ground reactum of `dup` has no node from `3` on… -/
theorem yDup_ctrl (n : Nat) : yDup.big.P.ctrl (n + 3) = none :=
  (PlG.compCtrl_of_none (dup.reactumX N0 dup_hX).big.P ((BigH.inst dup.η dPar).tr Perm.one).big.P
    (instDup_ctrl n)).trans rfl

/-- …and no edge. -/
theorem yDup_edge (e : Nat) : yDup.big.L.edge e = false := by
  change (((BigH.inst dup.η dPar).tr Perm.one).big.L.edge e || _) = false
  change ((decide (e % 3 = 0) && false) || _) = false
  rw [Bool.and_false]
  rfl

/-- **`/e(K_e | K_e) = /x ∘ (K_x | K_x)`.** -/
theorem comp_link2_b₀ : (BIGH sig).Comp (clo 1 (N0.union NSet.empty)) rL2 b₀ := by
  refine ⟨fun v ⟨h1, h2⟩ => ?_, ?_⟩
  · match v, h1, h2 with
    | 0, h, _ => exact nomatch h
    | 1, _, h => exact nomatch h
    | 2, _, h => exact nomatch h
    | 3, h, _ => exact nomatch h
    | _ + 4, h, _ => exact nomatch h
  · refine Big.ext (PlG.ext ?_ ?_) (LiG.ext ?_ ?_ ?_)
    · funext v
      match v with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | n + 3 =>
          exact (PlG.compCtrl_of_none (clo 1 (NSet.empty.union N0)).big.P yDup.big.P
            (yDup_ctrl n)).trans rfl
    · funext w
      match w with
      | .inl s => exact s.elim0
      | .inr 0 => rfl
      | .inr 1 => rfl
      | .inr 2 => rfl
      | .inr (n + 3) =>
          exact (PlG.compPrnt_of_none (clo 1 (NSet.empty.union N0)).big.P yDup.big.P
            (yDup_ctrl n)).trans rfl
    · funext v
      match v with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | n + 3 =>
          exact (LiG.compCtrl_of_none (clo 1 (NSet.empty.union N0)).big.L yDup.big.L
            (by rw [← yDup.big.ctrl_eq]; exact yDup_ctrl n)).trans rfl
    · funext e
      change (yDup.big.L.edge e || _) = _
      rw [yDup_edge]
      match e with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | _ + 4 => rfl
    · funext p
      match p with
      | .name _ => rfl
      | .port 0 _ => rfl
      | .port 1 0 => rfl
      | .port 1 (_ + 1) => rfl
      | .port 2 0 => rfl
      | .port 2 (_ + 1) => rfl
      | .port (n + 3) i =>
          exact (LiG.compLink_port_of_none (clo 1 (NSet.empty.union N0)).big.L yDup.big.L
            (by rw [← yDup.big.ctrl_eq]; exact yDup_ctrl n) i).trans rfl

/-- `rL2` shows its root and its name. -/
theorem rcancel_rL2 : ∀ {K : Face} (f g : BigH sig (Face.tensor link2.J ⟨0, NSet.empty⟩) K)
    (x : BigH sig Face.origin K), (BIGH sig).Comp f rL2 x → (BIGH sig).Comp g rL2 x → f = g :=
  fun f g x hf hg => rcancel_ground rL2
    (fun j => ⟨1, (fun h => nomatch h), by rw [fin1_eq j]; rfl⟩)
    (fun y hy => match y, hy with
      | 0, _ => ⟨1, 0, rfl⟩
      | _ + 1, h => nomatch h) f g x hf hg

/-- **`/e(K_e | K_e)` reacts** (by `link2`). -/
theorem trans_b₀ : ∃ c, (BRS rules).Trans b₀ ((BRS rules).id ⟨1, NSet.empty⟩)
    (fun j => ∃ i, (BRS rules).wid (clo 1 (N0.union NSet.empty)) i = j) c := by
  obtain ⟨c, hc⟩ : ∃ c, (BIGH sig).Comp (clo 1 (N0.union NSet.empty)) yL2 c :=
    ((BRS rules).defined_iff _ _).2 (fun v ⟨h1, h2⟩ => by
      match v, h1, h2 with
      | 0, h, _ => exact nomatch h
      | 1, h, _ => exact nomatch h
      | 2, h, _ => exact nomatch h
      | 3, _, h => exact nomatch h
      | _ + 4, h, _ => exact nomatch h)
  exact ⟨c, _, rL2, yL2, clo 1 (N0.union NSet.empty), c, ⟨_, gen_link2⟩, active_clo 1 _,
    PreCat.ipo_id_of_rcancel (BRS rules).toPreCat rcancel_rL2 comp_link2_b₀, rfl, hc,
    SPreCat.SuppEquiv.refl _⟩


/-! ## Controls in composites -/

section CompCtrl

variable {I J K : Face} {B : BigH sig J K} {A : BigH sig I J} {C : BigH sig I K}

/-- A node of the inner factor is a node of the composite, with its control. -/
theorem ctrl_A (h : (BIGH sig).Comp B A C) {v : Nat} {c : Ctl} (hv : A.big.P.ctrl v = some c) :
    C.big.P.ctrl v = some c := by
  obtain ⟨hd, e⟩ := h
  rw [e]
  exact PlG.compCtrl_of_some _ _ hv

/-- Off the inner factor, the composite has the outer factor's controls. -/
theorem ctrl_B (h : (BIGH sig).Comp B A C) {v : Nat} (hv : A.big.P.ctrl v = none) :
    C.big.P.ctrl v = B.big.P.ctrl v := by
  obtain ⟨hd, e⟩ := h
  rw [e]
  exact PlG.compCtrl_of_none _ _ hv

/-- A node of the composite is a node of one factor. -/
theorem ctrl_cases (h : (BIGH sig).Comp B A C) {v : Nat} {c : Ctl}
    (hv : C.big.P.ctrl v = some c) :
    A.big.P.ctrl v = some c ∨ (A.big.P.ctrl v = none ∧ B.big.P.ctrl v = some c) := by
  cases hA : A.big.P.ctrl v with
  | some c' => rw [ctrl_A h hA] at hv; exact .inl (by rw [hv])
  | none => rw [ctrl_B h hA] at hv; exact .inr ⟨rfl, hv⟩

/-- The factors share no node. -/
theorem ctrl_disj (h : (BIGH sig).Comp B A C) {v : Nat} {c c' : Ctl}
    (hA : A.big.P.ctrl v = some c) (hB : B.big.P.ctrl v = some c') : False := by
  obtain ⟨hd, -⟩ := h
  exact hd v ⟨A.big.L.supp_of_node (A.big.node_L (by rw [hA]; exact fun e => nomatch e)),
    B.big.L.supp_of_node (B.big.node_L (by rw [hB]; exact fun e => nomatch e))⟩

end CompCtrl

/-- A translate has the controls of the original, moved. -/
theorem ctrl_tr {I J : Face} (π : Perm) (A : BigH sig I J) (v : Nat) :
    (A.tr π).big.P.ctrl v = A.big.P.ctrl (π.g v) := rfl

/-- An identity-labelled transition has the agent as the composite of its
    context and redex. -/
theorem comp_of_trans_id {I K : Face} {y : BigH sig Face.origin I}
    {D : BigH sig K I} {r : BigH sig Face.origin K}
    (h : (BRS rules).IsIPO y r ((BRS rules).id I) D) : (BIGH sig).Comp D r y := by
  obtain ⟨⟨x, hx, hD⟩, -⟩ := h
  rwa [(BRS rules).comp_fun hx ((BRS rules).id_left y)] at hD

/-! ## `A.W` reacts only to agents of `W`s -/

/-- **Every node is a `W`.** -/
def AllW {I : Face} (y : BigH sig Face.origin I) : Prop :=
  ∀ v c, y.big.P.ctrl v = some c → c = .W

/-- The nodes of `A.W`: the `W`-node `0` and the `A`-node `1`. -/
theorem x₁_ctrl {v : Nat} {c : Ctl} (h : x₁.big.P.ctrl v = some c) :
    (v = 0 ∧ c = .W) ∨ (v = 1 ∧ c = .A) := by
  match v, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 2, h => exact nomatch h

/-- **The node of a ground redex that its parametric redex contributes**:
    the `A` of `dup` or a `K` of `link2`, at `π(1)`. -/
theorem gen_node {J : Face} {r r' : BigH sig Face.origin J} {Rs : Nat → Bool}
    (h : GenRule rules r r' Rs) :
    ∃ v c, r.big.P.ctrl v = some c ∧ c ≠ .W := by
  cases h with
  | @mk ρ hρ X hX d hd r₀ y hr₀ τ hy π σ _ _ hr hr' _ hRs =>
    subst hr
    obtain ⟨c, hc, hcW⟩ : ∃ c, ρ.R.big.P.ctrl 1 = some c ∧ c ≠ .W := by
      rcases hρ with rfl | rfl
      · exact ⟨.A, rfl, fun e => nomatch e⟩
      · exact ⟨.K, rfl, fun e => nomatch e⟩
    have hX1 : (ρ.redexX X hX).big.P.ctrl 1 = some c := orCtrl_of_some hc
    have hd1 : d.big.P.ctrl 1 = none := by
      cases h1 : d.big.P.ctrl 1 with
      | none => rfl
      | some c' => exact (ctrl_disj hr₀ h1 hX1).elim
    refine ⟨π.f 1, c, ?_, hcW⟩
    rw [ctrl_tr, π.gf, ctrl_B hr₀ hd1]
    exact hX1

/-- **An agent of `W`s does not react.** -/
theorem allW_no_trans {I : Face} {y : BigH sig Face.origin I} (hy : AllW y)
    {loc : Fin ((BRS rules).width I) → Prop} {y' : BigH sig Face.origin I} :
    ¬ (BRS rules).Trans y ((BRS rules).id I) loc y' := by
  rintro ⟨K, r, r', D, z, ⟨Rs, hg⟩, -, hipo, -, -, -⟩
  obtain ⟨v, c, hv, hc⟩ := gen_node hg
  exact hc (hy v c (ctrl_A (comp_of_trans_id hipo) hv))


/-- **Every reaction of `A.W` leads to an agent of `W`s**: the redex must be
    `dup`'s `A` with a parameter inside it, the parameter can only hold the
    `W`, and the reactum's nodes are copies of the parameter's. -/
theorem trans_x₁_allW {loc : Fin ((BRS rules).width ⟨1, NSet.empty⟩) → Prop}
    {b : BigH sig Face.origin ⟨1, NSet.empty⟩}
    (h : (BRS rules).Trans x₁ ((BRS rules).id ⟨1, NSet.empty⟩) loc b) : AllW b := by
  obtain ⟨K, r, r', D, y, ⟨Rs, hg⟩, -, hipo, -, hy, ⟨π₀, hb⟩⟩ := h
  have hx := comp_of_trans_id hipo
  cases hg with
  | @mk ρ hρ X hX d hd r₀ y₀ hr₀ τ hy₀ π σ _ _ hr hr' _ hRs =>
  subst hr
  subst hr'
  -- the parametric redex's node `1` sits at `π 1` in the ground redex
  obtain ⟨c₁, hX1, hc₁⟩ : ∃ c, (ρ.redexX X hX).big.P.ctrl 1 = some c ∧ c ≠ .W := by
    rcases hρ with rfl | rfl
    · exact ⟨.A, rfl, fun e => nomatch e⟩
    · exact ⟨.K, rfl, fun e => nomatch e⟩
  have hd1 : d.big.P.ctrl 1 = none := by
    cases h1 : d.big.P.ctrl 1 with
    | none => rfl
    | some c' => exact (ctrl_disj hr₀ h1 hX1).elim
  have hr1 : (r₀.tr π).big.P.ctrl (π.f 1) = some c₁ := by
    rw [ctrl_tr, π.gf, ctrl_B hr₀ hd1]; exact hX1
  -- in `A.W` it must be the `A`, at `1`
  have hπ1 : π.f 1 = 1 ∧ c₁ = .A := by
    rcases x₁_ctrl (ctrl_A hx hr1) with ⟨-, h⟩ | h
    · exact absurd h hc₁
    · exact h
  -- so the rule is `dup`
  rcases hρ with rfl | rfl
  case inr =>
    have hK : some c₁ = some Ctl.K := hX1.symm.trans rfl
    exact absurd ((Option.some.inj hK).symm.trans hπ1.2) (fun e => nomatch e)
  intro v c hv
  have hyv : y.big.P.ctrl (π₀.f v) = some c := by
    rw [← hb]
    show b.big.P.ctrl (π₀.g (π₀.f v)) = some c
    rw [π₀.gf]; exact hv
  rcases ctrl_cases hy hyv with hr'v | ⟨-, hDv⟩
  · -- a node of the reactum: a copy of a node of the parameter
    rw [ctrl_tr] at hr'v
    rcases ctrl_cases hy₀ hr'v with hi | ⟨-, hR⟩
    · rw [ctrl_tr] at hi
      have hi' : (Big.inst dup.η d.big).P.ctrl (τ.g (σ.g (π₀.f v))) = some c := hi
      obtain ⟨j, u, e, hroot⟩ :=
        Big.inst_node dup.η d.big (by rw [hi']; exact fun e => nomatch e)
      have hdu : d.big.P.ctrl u = some c := by
        rw [← Big.inst_ctrl_cpy dup.η d.big hroot, ← e]; exact hi'
      have hru : (r₀.tr π).big.P.ctrl (π.f u) = some c := by
        rw [ctrl_tr, π.gf]; exact ctrl_A hr₀ hdu
      rcases x₁_ctrl (ctrl_A hx hru) with ⟨-, hcW⟩ | ⟨hu1, -⟩
      · exact hcW
      · have : u = 1 := WRS.perm_inj π (hu1.trans hπ1.1.symm)
        subst this
        rw [hd1] at hdu
        exact nomatch hdu
    · exact nomatch hR
  · -- a node of the context: a node of `A.W` off the redex, so the `W`
    cases hrw : (r₀.tr π).big.P.ctrl (π₀.f v) with
    | some c' => exact (ctrl_disj hx hrw hDv).elim
    | none =>
        rcases x₁_ctrl ((ctrl_B hx hrw).trans hDv) with ⟨-, hcW⟩ | ⟨hw1, -⟩
        · exact hcW
        · rw [hw1, ← hπ1.1, hr1] at hrw
          exact nomatch hrw


/-- **`a₀ ≁ a₁`**: by the congruence, `A.(a₀) ∼ A.(a₁)` would follow; but
    `A.(a₀)` reacts to `/e(K_e | K_e)`, which reacts again, while every
    reaction of `A.(a₁)` leads to an agent of `W`s, which does not. -/
theorem not_bisim : ¬ (BRS rules).Bisim a₀ a₁ := by
  intro h
  obtain ⟨S, hS, hSx⟩ := brs_bisim_congr rules RA h comp_x₀ comp_x₁
  obtain ⟨b₁, htr₁, hSb⟩ := hS.2 x₀ x₁ _ _ b₀ hSx trans_x₀ ⟨x₁, (BRS rules).id_left x₁⟩
  obtain ⟨c, htrc⟩ := trans_b₀
  obtain ⟨c', htrc', -⟩ := hS.2 b₀ b₁ _ _ c hSb htrc ⟨b₁, (BRS rules).id_left b₁⟩
  exact allW_no_trans (trans_x₁_allW htr₁) htrc'

/-! ## No engaged transitions -/

section CompLink

variable {I J K : Face} {B : BigH sig J K} {A : BigH sig I J} {C : BigH sig I K}

/-- A port of the inner factor is linked through the outer factor. -/
theorem link_A (h : (BIGH sig).Comp B A C) {v : Nat} {c : Ctl} (hv : A.big.L.ctrl v = some c)
    (i : Nat) : C.big.L.link (.port v i) = (A.big.L.link (.port v i)).bind (LiG.liftL B.big.L) := by
  obtain ⟨hd, e⟩ := h
  rw [e]
  exact LiG.compLink_port_of_some _ _ hv i

/-- A port of the outer factor is linked as in it. -/
theorem link_B (h : (BIGH sig).Comp B A C) {v : Nat} (hv : A.big.L.ctrl v = none) (i : Nat) :
    C.big.L.link (.port v i) = B.big.L.link (.port v i) := by
  obtain ⟨hd, e⟩ := h
  rw [e]
  exact LiG.compLink_port_of_none _ _ hv i

/-- An edge of the inner factor is an edge of the composite. -/
theorem edge_A (h : (BIGH sig).Comp B A C) {e : Nat} (he : A.big.L.edge e = true) :
    C.big.L.edge e = true := by
  obtain ⟨hd, eq⟩ := h
  rw [eq]
  show (A.big.L.edge e || B.big.L.edge e) = true
  rw [he]; rfl

end CompLink

/-- **What a parametric redex contributes to a ground redex**: at a point of
    `Rs`, an `A` (of `dup`), or a `K` (of `link2`) whose port is linked to
    the same name as the port of another `K`. -/
theorem gen_redex {R : PRule sig → Prop} (hR : ∀ ρ, R ρ → allRules ρ) {J : Face}
    {r r' : BigH sig Face.origin J} {Rs : Nat → Bool}
    (h : GenRule R r r' Rs) {v : Nat} (hv : Rs v = true) :
    r.big.P.ctrl v = some .A ∨
      (r.big.P.ctrl v = some .K ∧ ∃ w, w ≠ v ∧ r.big.P.ctrl w = some .K ∧
        ∃ y, r.big.L.link (.port v 0) = some (.name y) ∧ r.big.L.link (.port w 0) = some (.name y)) := by
  cases h with
  | @mk ρ hρ X hX d hd r₀ y₀ hr₀ τ hy₀ π σ _ _ hr hr' _ hRs =>
  subst hr
  rw [hRs] at hv
  -- a node `u` of the parametric redex is a node of `r₀`, with its links
  have redex_node : ∀ u c, (ρ.redexX X hX).big.P.ctrl u = some c →
      r₀.big.P.ctrl u = some c ∧ ∀ i,
        r₀.big.L.link (.port u i) = (ρ.redexX X hX).big.L.link (.port u i) := by
    intro u c hu
    have hdu : d.big.P.ctrl u = none := by
      cases h1 : d.big.P.ctrl u with
      | none => rfl
      | some c' => exact (ctrl_disj hr₀ h1 hu).elim
    exact ⟨(ctrl_B hr₀ hdu).trans hu, fun i =>
      link_B hr₀ (by rw [← d.big.ctrl_eq]; exact hdu) i⟩
  generalize hu : π.g v = u at hv
  have hvu : v = π.f u := by rw [← hu, π.fg]
  subst hvu
  rcases hR ρ hρ with rfl | rfl | rfl | rfl
  · match u, hv with
    | 1, _ =>
        left
        rw [ctrl_tr, π.gf]
        exact (redex_node 1 .A rfl).1
    | 0, h => exact nomatch h
    | _ + 2, h => exact nomatch h
  · right
    have key : ∀ u₁ u₂, u₁ ≠ u₂ → (link2.redexX X hX).big.P.ctrl u₁ = some .K →
        (link2.redexX X hX).big.P.ctrl u₂ = some .K →
        (link2.redexX X hX).big.L.link (.port u₁ 0) = some (.name 0) →
        (link2.redexX X hX).big.L.link (.port u₂ 0) = some (.name 0) →
        (r₀.tr π).big.P.ctrl (π.f u₁) = some .K ∧ ∃ w, w ≠ π.f u₁ ∧
          (r₀.tr π).big.P.ctrl w = some .K ∧ ∃ y,
            (r₀.tr π).big.L.link (.port (π.f u₁) 0) = some (.name y) ∧
            (r₀.tr π).big.L.link (.port w 0) = some (.name y) := by
      intro u₁ u₂ hne h₁ h₂ l₁ l₂
      obtain ⟨c₁, k₁⟩ := redex_node u₁ .K h₁
      obtain ⟨c₂, k₂⟩ := redex_node u₂ .K h₂
      refine ⟨by rw [ctrl_tr, π.gf]; exact c₁, π.f u₂, fun e => hne (WRS.perm_inj π e).symm,
        by rw [ctrl_tr, π.gf]; exact c₂, 0, ?_, ?_⟩
      · show LiG.renameL π (r₀.big.L.link (.port (π.g (π.f u₁)) 0)) = _
        rw [π.gf, k₁, l₁]; rfl
      · show LiG.renameL π (r₀.big.L.link (.port (π.g (π.f u₂)) 0)) = _
        rw [π.gf, k₂, l₂]; rfl
    match u, hv with
    | 1, _ => exact key 1 2 (by decide) rfl rfl rfl rfl
    | 2, _ => exact key 2 1 (by decide) rfl rfl rfl rfl
    | 0, h => exact nomatch h
    | _ + 3, h => exact nomatch h
  · match u, hv with
    | 1, _ =>
        left
        rw [ctrl_tr, π.gf]
        exact (redex_node 1 .A rfl).1
    | 0, h => exact nomatch h
    | _ + 2, h => exact nomatch h
  · match u, hv with
    | 1, _ =>
        left
        rw [ctrl_tr, π.gf]
        exact (redex_node 1 .A rfl).1
    | 0, h => exact nomatch h
    | _ + 2, h => exact nomatch h

/-- **`W` has no engaged transition**: its only node is a `W`, and every
    node a parametric redex contributes is an `A` or a `K`. -/
theorem no_engaged₁ {R : PRule sig → Prop} (hR : ∀ ρ, R ρ → allRules ρ) {J : Face}
    {L : BigH sig ⟨1, NSet.empty⟩ J} {loc : Fin J.width → Prop}
    {a' : BigH sig Face.origin J} : ¬ Engaged R a₁ L loc a' := by
  rintro ⟨K, r, r', D, y, Rs, hg, -, ⟨⟨z, hLz, hDz⟩, -⟩, -, -, -, v, hva, hRs⟩
  match v, hva, hRs with
  | 0, _, hRs =>
      have hz : z.big.P.ctrl 0 = some .W := ctrl_A hLz rfl
      rcases gen_redex hR hg hRs with hA | ⟨hK, -⟩
      · rw [ctrl_A hDz hA] at hz; exact nomatch hz
      · rw [ctrl_A hDz hK] at hz; exact nomatch hz
  | _ + 1, h, _ => exact nomatch h

/-- **`/e K_e` has no engaged transition**: `dup` contributes an `A`, which
    is not its `K`; `link2` contributes two `K`s linked together, and its
    `K` is linked to its own edge, which no `K` of the label can reach. -/
theorem no_engaged₀ {R : PRule sig → Prop} (hR : ∀ ρ, R ρ → allRules ρ) {J : Face}
    {L : BigH sig ⟨1, NSet.empty⟩ J} {loc : Fin J.width → Prop}
    {a' : BigH sig Face.origin J} : ¬ Engaged R a₀ L loc a' := by
  rintro ⟨K, r, r', D, y, Rs, hg, -, ⟨⟨z, hLz, hDz⟩, -⟩, -, -, -, v, hva, hRs⟩
  match v, hva, hRs with
  | 0, _, hRs =>
      have hz : z.big.P.ctrl 0 = some .K := ctrl_A hLz rfl
      rcases gen_redex hR hg hRs with hA | ⟨hK, w, hw, hKw, y', l₀, lw⟩
      · rw [ctrl_A hDz hA] at hz; exact nomatch hz
      · have hz0 : z.big.L.link (.port 0 0) = some (.edge 3) := by
          rw [link_A hLz (c := .K) rfl 0]; rfl
        have hrK : r.big.L.ctrl 0 = some .K := by rw [← r.big.ctrl_eq]; exact hK
        have hrw : r.big.L.ctrl w = some .K := by rw [← r.big.ctrl_eq]; exact hKw
        have e0 : z.big.L.link (.port 0 0) = D.big.L.link (.name y') := by
          rw [link_A hDz hrK 0, l₀]; rfl
        have ew : z.big.L.link (.port w 0) = D.big.L.link (.name y') := by
          rw [link_A hDz hrw 0, lw]; rfl
        have hzw : z.big.L.link (.port w 0) = some (.edge 3) := ew.trans (e0.symm.trans hz0)
        have ha₀w : a₀.big.L.ctrl w = none := by
          match w, hw with
          | 0, h => exact absurd rfl h
          | _ + 1, _ => rfl
        rw [link_B hLz ha₀w 0] at hzw
        have hL3 : L.big.L.edge 3 = true := L.big.L.cod_edge _ _ hzw
        obtain ⟨hd, -⟩ := hLz
        exact hd 3 ⟨rfl, L.big.L.supp_of_edge hL3⟩
  | 3, _, hRs =>
      have hE : z.big.L.edge 3 = true := edge_A hLz rfl
      have node3 : ∀ c, r.big.P.ctrl 3 = some c → False := fun c hc => by
        have hn := z.big.L.node_edge 3
          (by rw [← z.big.ctrl_eq, ctrl_A hDz hc]; exact fun e => nomatch e)
        rw [hE] at hn
        exact nomatch hn
      rcases gen_redex hR hg hRs with hA | ⟨hK, -⟩
      · exact node3 _ hA
      · exact node3 _ hK
  | 1, h, _ => exact nomatch h
  | 2, h, _ => exact nomatch h
  | _ + 4, h, _ => exact nomatch h

/-- **`/e K_e ∼^FPE W`**, under any rules of this file: neither has an FPE
    transition, so the relation pairing agents without one is a relative
    bisimulation. -/
theorem relBisim_of {R : PRule sig → Prop} (hR : ∀ ρ, R ρ → allRules ρ) :
    WRS.RelBisim (FPE R) a₀ a₁ := by
  let NoFPE : ∀ {I : (BRS R).Obj}, (BRS R).Hom (BRS R).origin I → Prop :=
    fun u => ∀ {J : (BRS R).Obj} (L : (BRS R).Hom _ J) (loc : Fin ((BRS R).width J) → Prop)
      (u' : (BRS R).Hom (BRS R).origin J), ¬ FPE R u L loc u'
  refine ⟨fun u w => NoFPE u ∧ NoFPE w, ⟨fun _ _ h => ⟨h.2, h.1⟩, ?_⟩, ?_, ?_⟩
  · intro I J u w L loc u' hS _ hM _
    exact absurd hM (hS.1 L loc u')
  · intro J L loc u' h
    exact no_engaged₀ hR h.2.2
  · intro J L loc u' h
    exact no_engaged₁ hR h.2.2

/-- **`/e K_e ∼^FPE W`** under `dup` and `link2`. -/
theorem relBisim : WRS.RelBisim (FPE rules) a₀ a₁ := relBisim_of rules_all

/-- **TR-580 Theorem 13.7, REFUTED**, by Jensen's counterexample (Milner's
    book, Example 8.17), kernel-checked: a BRS over ´BIG_h whose redexes
    are simple, and two prime agents that are FPE-bisimilar relative to the
    standard transitions but not bisimilar. -/
theorem adequacy_fails : (∀ ρ, rules ρ → Simple ρ.R) ∧ WRS.RelBisim (FPE rules) a₀ a₁ ∧
    ¬ (BRS rules).Bisim a₀ a₁ :=
  ⟨rules_simple, relBisim, not_bisim⟩

end AdequacyCounter

end Bigraph.Concrete

