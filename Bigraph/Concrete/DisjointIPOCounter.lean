/-
  **Case 2 of TR-580 Theorem 13.7 needs its simple redexes**
  (TR-580 Thm 13.7 Case 2, Prop 13.3, Cor 9.10).

  Case 2 of TR-580's proof of Theorem 13.7 argues as follows: if the redex `r₀` of a
  transition `a₀ —L▷_λ a₀'` shares no support with `a₀`, the underlying IPO
  is a pushout (Prop 13.3), hence tensorial (Cor 9.10b), `L = id ⊗ r₀` and
  `D₀ = a₀ ⊗ id` up to iso, and any `a₁` with `L ∘ a₁` defined has the
  transition `a₁ —L▷_λ (id ⊗ r₀') ∘ a₁`.  Proposition 13.3 assumes the redex
  SIMPLE: open (no edges) and epi (no idle names).  Without these the IPO
  can be ELISIVE: `L` may link an idle outer name of `a₀` into an edge of
  `r₀`, and an `a₁` that uses that name then has no transition labelled `L`.
  TR-580 assumes the hypothesis, so this is not an erratum: it shows that
  the hypothesis is used.
  This file states Case 2 for hard concrete bigraphs with no hypothesis on
  the redex (`DisjointMatch`: the statement of `disjoint_match` as asked
  for, its section variables `{Ctrl} {S}` bound in front) and refutes it by
  a kernel-checked countermodel (`disjoint_match_refuted`).

  **The countermodel.**  One atomic control `B` of arity 1.  Interfaces
  `I = ⟨1, {0}⟩`, `K = ⟨1, ∅⟩`, and `ε`.
  * `a₀ : ε → I`: the `B`-node `0` in root 0, its port linked to the edge
    `1`; the name `0` is IDLE.
  * `a₁ : ε → I`: the `B`-node `0` in root 0, its port linked to the name `0`.
  * `r₀ : ε → ε`: the single idle edge `2`; the reactum `r₀'` is `id_ε`.
    The rules are every `(r, r')` with `r` node-free and with an edge
    (closed under translation).
  * The bound `L ∘ a₀ = D₀ ∘ r₀`, `L : I → K` the identity place graph with
    the inner name `0` linked to the edge `2`, `D₀ = a₀` with outer face `K`.
  The RPO of `(a₀, r₀)` relative to `(L, D₀)` (`bigh_rpo`) has legs
  `(L', D₀')` forming an IPO (`PreCat.ipo_of_rpo`), and every relative bound
  must keep the elision: its first leg contains the edge `2` (the bound
  contains `r₀`) and links the inner name `0` to it, the top having no edge
  of its own to link to (`leg_link`).  So `a₀ —L'▷ D₀'`, `D₀'` active
  vacuously (no sites), `|a₀| ∩ |r₀| = ∅`, and `L' ∘ a₁` is defined.  But
  `a₁` has no transition labelled `L'` at all (`no_trans`): a bound
  `L' ∘ a₁ = D ∘ r` for a redex `r` puts `r`'s edge at `2`, the only edge of
  `L' ∘ a₁`, while the port of `a₁`'s node, linked through the name `0` to
  `2` in `L' ∘ a₁`, is a point of `D` in `D ∘ r` (`r` has no node), so `D`
  owns the edge `2` too, and `D ∘ r` is undefined.

  The symmetric elision also defeats Case 2 (not checked here): an idle
  outer name of `r₀` linked by `D₀` into an edge of `a₀`, used by the
  reactum `r₀'`, makes `a₀' = D₀ ∘ r₀'` link a point of `r₀'` into an edge
  of `a₀`, which no `G ∘ a₀` does.  TR-580's hypotheses (Def 13.1: the redex
  open and without idle names) exclude both.
-/
import Bigraph.Concrete.Hard

set_option autoImplicit false

namespace Bigraph.Concrete

/-- **Case 2 of TR-580 Theorem 13.7, with no hypothesis on the redex**: a
    transition whose ground redex shares no support with the agent is
    replayed by any agent `a₁` with the same label, the residuals being
    `G ∘ a₀` (up to `≏`) and `G ∘ a₁` for one context `G`.  Refuted by
    `DisjointIPOCounter.disjoint_match_refuted`. -/
def DisjointMatch : Prop :=
  ∀ {Ctrl : Type} {S : Sig Ctrl}
    (R : {J : Face} → BigH S Face.origin J → BigH S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : BigH S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ))
    {I K₀ K : Face} {a₀ a₁ : BigH S Face.origin I} {L : BigH S I K}
    {r₀ r₀' : BigH S Face.origin K₀} {D₀ : BigH S K₀ K} {y₀ : BigH S Face.origin K}
    (_hr : R r₀ r₀') (_hD : (BIGHW S R hR).Active D₀) (_hipo : (BIGH S).IsIPO a₀ r₀ L D₀)
    (_hy : (BIGH S).Comp D₀ r₀' y₀)
    (_hdisj : ∀ v, a₀.big.L.supp v = true → r₀.big.L.supp v = true → False)
    (_hL : ∃ x, (BIGH S).Comp L a₁ x),
    ∃ (G : BigH S I K) (a₁' : BigH S Face.origin K),
      (BIGHW S R hR).Trans a₁ L (fun j => ∃ i, (BIGHW S R hR).wid D₀ i = j) a₁' ∧
        (∃ y, (BIGHW S R hR).SuppEquiv y₀ y ∧ (BIGH S).Comp G a₀ y) ∧
          (BIGH S).Comp G a₁ a₁'

namespace DisjointIPOCounter

/-! ## The signature and the faces -/

/-- The one control. -/
inductive Ctl where
  | B

/-- `B` atomic, so passive, of arity 1. -/
def sig : Sig Ctl where
  ar := fun _ => 1
  atomic := fun _ => true
  active := fun _ _ => false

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

/-- The agents' face `⟨1, {0}⟩`. -/
def I0 : Face := ⟨1, N0⟩

/-- The label's outer face `⟨1, ∅⟩`. -/
def K1 : Face := ⟨1, NSet.empty⟩

/-! ## The bigraphs -/

/-- The controls of a single `B`-node `0`. -/
def ctrl0 : Nat → Option Ctl
  | 0 => some .B
  | _ + 1 => none

/-- The edge set `{e}`. -/
def edgeAt (e : Nat) (v : Nat) : Bool := decide (v = e)

/-- The place graph of a single node `0` in root 0. -/
def nodeP : PlG sig 0 1 where
  ctrl := ctrl0
  prnt := fun
    | .inl s => s.elim0
    | .inr 0 => .inr 0
    | .inr (u + 1) => .inl (u + 1)
  bound := 1
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | _ + 1, _ => rfl
  bound_tight := .inr (fun h => nomatch h)
  junk := fun
    | 0, h => nomatch h
    | _ + 1, _ => rfl
  closed := fun
    | .inl s, _, _, _ => s.elim0
    | .inr 0, _, _, h => nomatch h
    | .inr (_ + 1), _, hw, _ => (hw _ rfl rfl).elim
  acyclic := ⟨fun _ => 0, fun
    | 0, _, _, h => nomatch h
    | _ + 1, _, hv, _ => (hv rfl).elim⟩
  atomic := fun
    | .inl s, _, _, _, _, _ => s.elim0
    | .inr 0, _, _, _, h, _ => nomatch h
    | .inr (_ + 1), _, _, hw, _, _ => (hw _ rfl rfl).elim

/-- `nodeP` is hard: its root holds the node `0`, and `B` is atomic. -/
theorem nodeP_hard : nodeP.Hard :=
  ⟨fun r hb => hb (.inr 0) (fun v e => by cases e; exact fun h => nomatch h)
      (by match r with | ⟨0, _⟩ => rfl),
    fun _ _ _ ha => nomatch ha⟩

/-- `portB` for the node `0`. -/
theorem portB_ctrl0 (v i : Nat) :
    portB sig ctrl0 v i = (match v, i with | 0, 0 => true | _, _ => false) := by
  match v, i with
  | 0, 0 => rfl
  | 0, k + 1 =>
      show decide (k + 1 < 1) = false
      exact decide_eq_false (fun h => Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ h))
  | _ + 1, _ => rfl

/-- **`a₀`'s link graph** (and `D₀`'s): the port of the node `0` linked to
    the edge `1`; every outer name idle. -/
def aL (Y : NSet) : LiG sig NSet.empty Y where
  ctrl := ctrl0
  edge := edgeAt 1
  link := fun
    | .port 0 0 => some (.edge 1)
    | _ => none
  bound := 2
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | _ + 2, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun
    | 0, _ => rfl
    | _ + 1, h => (h rfl).elim
  dom_name := fun _ => rfl
  dom_port := fun v i => by
    rw [portB_ctrl0]
    match v, i with
    | 0, 0 => rfl
    | 0, _ + 1 => rfl
    | _ + 1, _ => rfl
  cod_edge := fun p e h => by
    match p, h with
    | .port 0 0, h =>
        have h' : Lk.edge 1 = Lk.edge e := Option.some.inj h
        cases h'
        rfl
  cod_name := fun p y h => by
    match p, h with
    | .port 0 0, h => nomatch h

/-- **`a₁`'s link graph**: the port of the node `0` linked to the name `0`. -/
def a1L : LiG sig NSet.empty N0 where
  ctrl := ctrl0
  edge := fun _ => false
  link := fun
    | .port 0 0 => some (.name 0)
    | _ => none
  bound := 1
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | _ + 1, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun _ _ => rfl
  dom_name := fun _ => rfl
  dom_port := fun v i => by
    rw [portB_ctrl0]
    match v, i with
    | 0, 0 => rfl
    | 0, _ + 1 => rfl
    | _ + 1, _ => rfl
  cod_edge := fun p e h => by
    match p, h with
    | .port 0 0, h => nomatch h
  cod_name := fun p y h => by
    match p, h with
    | .port 0 0, h =>
        have h' : Lk.name 0 = Lk.name y := Option.some.inj h
        cases h'
        rfl

/-- **The redex's link graph**: the single idle edge `2`. -/
def rL : LiG sig NSet.empty NSet.empty where
  ctrl := fun _ => none
  edge := edgeAt 2
  link := fun _ => none
  bound := 3
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | 2, h => absurd h (by decide)
    | _ + 3, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun _ h => (h rfl).elim
  dom_name := fun _ => rfl
  dom_port := fun _ _ => rfl
  cod_edge := fun _ _ h => nomatch h
  cod_name := fun _ _ h => nomatch h

/-- **The label's link graph**: the edge `2`, the inner name `0` linked to
    it. -/
def LL : LiG sig N0 NSet.empty where
  ctrl := fun _ => none
  edge := edgeAt 2
  link := fun
    | .name 0 => some (.edge 2)
    | _ => none
  bound := 3
  bound_spec := fun
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | 2, h => absurd h (by decide)
    | _ + 3, _ => rfl
  bound_tight := .inr rfl
  node_edge := fun _ h => (h rfl).elim
  dom_name := fun
    | 0 => rfl
    | _ + 1 => rfl
  dom_port := fun _ _ => rfl
  cod_edge := fun p e h => by
    match p, h with
    | .name 0, h =>
        have h' : Lk.edge 2 = Lk.edge e := Option.some.inj h
        cases h'
        rfl
  cod_name := fun p y h => by
    match p, h with
    | .name 0, h => nomatch h

/-- **`a₀ : ε → ⟨1, {0}⟩`**: the node `0` in root 0, linked to the edge
    `1`; the name `0` idle. -/
def a₀ : BigH sig Face.origin I0 := ⟨⟨nodeP, aL N0, rfl⟩, nodeP_hard⟩

/-- **`a₁ : ε → ⟨1, {0}⟩`**: the node `0` in root 0, linked to the name
    `0`. -/
def a₁ : BigH sig Face.origin I0 := ⟨⟨nodeP, a1L, rfl⟩, nodeP_hard⟩

/-- **The redex `r₀ : ε → ε`**: the idle edge `2`. -/
def r₀ : BigH sig Face.origin Face.origin := ⟨⟨PlG.id 0, rL, rfl⟩, PlG.hard_id 0⟩

/-- **The label `L : ⟨1, {0}⟩ → ⟨1, ∅⟩`**: the site in root 0, the inner
    name `0` linked to the edge `2`. -/
def L : BigH sig I0 K1 := ⟨⟨PlG.id 1, LL, rfl⟩, PlG.hard_id 1⟩

/-- **The context `D₀ : ε → ⟨1, ∅⟩`**: `a₀` without its idle name. -/
def D₀ : BigH sig Face.origin K1 := ⟨⟨nodeP, aL NSet.empty, rfl⟩, nodeP_hard⟩

/-! ## The rules -/

/-- **The rules**: every `(r, r')` with `r` node-free and with an edge. -/
def R {J : Face} (r _r' : BigH sig Face.origin J) : Prop :=
  (∀ v, r.big.L.ctrl v = none) ∧ ∃ e, r.big.L.edge e = true

/-- The rules are closed under translation. -/
theorem rule_tr {J : Face} {r r' : BigH sig Face.origin J} (π σ : Perm) (h : R r r') :
    R (r.tr π) (r'.tr σ) := by
  obtain ⟨hn, e, he⟩ := h
  refine ⟨fun v => hn (π.g v), π.f e, ?_⟩
  show r.big.L.edge (π.g (π.f e)) = true
  rw [π.gf]
  exact he

/-- `(r₀, id_ε)` is a rule. -/
theorem rule_r₀ : R r₀ ((BIGH sig).id Face.origin) := ⟨fun _ => rfl, 2, rfl⟩

/-! ## The bound and its RPO -/

/-- `a₀` and `L` share no node or edge. -/
theorem disj_a₀_L : a₀.big.L.Disjoint L.big.L := fun v h => by
  match v, h with
  | 0, ⟨_, h⟩ => nomatch h
  | 1, ⟨_, h⟩ => nomatch h
  | 2, ⟨h, _⟩ => nomatch h
  | _ + 3, ⟨h, _⟩ => nomatch h

/-- `r₀` and `D₀` share no node or edge. -/
theorem disj_r₀_D₀ : r₀.big.L.Disjoint D₀.big.L := fun v h => by
  match v, h with
  | 0, ⟨h, _⟩ => nomatch h
  | 1, ⟨h, _⟩ => nomatch h
  | 2, ⟨_, h⟩ => nomatch h
  | _ + 3, ⟨h, _⟩ => nomatch h

/-- **`L ∘ a₀ = D₀ ∘ r₀`**: the node `0` in root 0 linked to the edge `1`,
    and the idle edge `2`. -/
theorem square : L.big.comp a₀.big disj_a₀_L = D₀.big.comp r₀.big disj_r₀_D₀ := by
  refine Big.ext ?_ ?_
  · exact (PlG.comp_id_left nodeP (Big.disjointP disj_a₀_L)).trans
      (PlG.comp_id_right nodeP (Big.disjointP disj_r₀_D₀)).symm
  · refine LiG.ext ?_ ?_ ?_
    · funext v
      match v with
      | 0 => rfl
      | _ + 1 => rfl
    · funext v
      match v with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl
    · funext p
      match p with
      | .name _ => rfl
      | .port 0 0 => rfl
      | .port 0 (_ + 1) => rfl
      | .port (_ + 1) _ => rfl

/-- `(L, D₀)` bounds `(a₀, r₀)` in ´BIG_h. -/
theorem bound : (BIGH sig).IsBound a₀ r₀ L D₀ :=
  ⟨⟨D₀.big.comp r₀.big disj_r₀_D₀,
      PlG.hard_comp (Big.disjointP disj_r₀_D₀) r₀.hard D₀.hard⟩,
    ⟨disj_a₀_L, square.symm⟩, ⟨disj_r₀_D₀, rfl⟩⟩

/-- **The support of a first leg lies in `L`'s**, the edge `2`. -/
theorem leg_supp (b : (BIGH sig).RelBound a₀ r₀ L D₀) {v : Nat}
    (hv : b.h₀.big.L.supp v = true) : v = 2 := by
  obtain ⟨hd, e⟩ := b.c₀
  have h1 : L.big.L.supp v = (b.h.big.L.comp b.h₀.big.L hd).supp v :=
    congrArg (fun B : Big sig I0 K1 => B.L.supp v) e
  rw [LiG.supp_comp, hv] at h1
  match v, h1 with
  | 2, _ => rfl

/-- **A first leg owns the edge `2`**: the bound contains `r₀`, and `a₀`
    does not have `2`. -/
theorem leg_edge (b : (BIGH sig).RelBound a₀ r₀ L D₀) : b.h₀.big.L.edge 2 = true := by
  obtain ⟨x, ⟨hd₁, e₁⟩, ⟨hd₂, e₂⟩⟩ := b.bound
  have h := congrArg (fun B : Big sig Face.origin b.obj => B.L.edge 2) (e₁.symm.trans e₂)
  exact h

/-- **The elision is kept**: a first leg links the idle name `0` of `a₀`
    to the edge `2` of `r₀`, the top having no edge to link it to. -/
theorem leg_link (b : (BIGH sig).RelBound a₀ r₀ L D₀) :
    b.h₀.big.L.link (.name 0) = some (.edge 2) := by
  obtain ⟨hd, e⟩ := b.c₀
  have h1 : L.big.L.link (.name 0) = (b.h.big.L.comp b.h₀.big.L hd).link (.name 0) :=
    congrArg (fun B : Big sig I0 K1 => B.L.link (.name 0)) e
  have h2 : (b.h₀.big.L.link (.name 0)).bind (LiG.liftL b.h.big.L) = some (.edge 2) := h1.symm
  cases hl : b.h₀.big.L.link (.name 0) with
  | none => rw [hl] at h2; exact nomatch h2
  | some l =>
      rw [hl] at h2
      cases l with
      | edge e' => exact h2
      | name z =>
          have hB : b.h.big.L.edge 2 = true := b.h.big.L.cod_edge _ _ h2
          exact (hd 2 ⟨b.h₀.big.L.supp_of_edge (leg_edge b), b.h.big.L.supp_of_edge hB⟩).elim

/-! ## `a₁` is stuck -/

/-- `a₁` and a first leg share no node or edge. -/
theorem disj_a₁ (b : (BIGH sig).RelBound a₀ r₀ L D₀) : a₁.big.L.Disjoint b.h₀.big.L :=
  fun v ⟨h₁, h₂⟩ => by
    have e := leg_supp b h₂
    subst e
    exact nomatch h₁

/-- **`a₁` has no transition labelled by a first leg**, at any location: a
    bound `L' ∘ a₁ = D ∘ r` puts the edge of `r` at `2`, and makes `D` link
    the port of `a₁`'s node to `2` as well. -/
theorem no_trans (b : (BIGH sig).RelBound a₀ r₀ L D₀)
    {loc : Fin b.obj.width → Prop} {a₁' : BigH sig Face.origin b.obj} :
    ¬ (BIGHW sig (@R) (@rule_tr)).Trans a₁ b.h₀ loc a₁' := by
  rintro ⟨K', r, r', D, y, ⟨hrn, e', he'⟩, -, ⟨⟨z, ⟨hd₁, ez₁⟩, ⟨hd₂, ez₂⟩⟩, -⟩, -⟩
  -- the edge of `r` is `2`
  have hE : (b.h₀.big.L.comp a₁.big.L hd₁).edge e' = (D.big.L.comp r.big.L hd₂).edge e' :=
    congrArg (fun B : Big sig Face.origin b.obj => B.L.edge e') (ez₁.symm.trans ez₂)
  have hE' : b.h₀.big.L.edge e' = (r.big.L.edge e' || D.big.L.edge e') := hE
  rw [he'] at hE'
  have e2 : e' = 2 := leg_supp b (b.h₀.big.L.supp_of_edge hE')
  subst e2
  -- the port of `a₁`'s node is linked to `2` by `D`
  have hP : (b.h₀.big.L.comp a₁.big.L hd₁).link (.port 0 0) =
      (D.big.L.comp r.big.L hd₂).link (.port 0 0) :=
    congrArg (fun B : Big sig Face.origin b.obj => B.L.link (.port 0 0)) (ez₁.symm.trans ez₂)
  have hl : (a₁.big.L.link (.port 0 0)).bind (LiG.liftL b.h₀.big.L) = some (.edge 2) :=
    leg_link b
  have hP₁ : (b.h₀.big.L.comp a₁.big.L hd₁).link (.port 0 0) = some (.edge 2) :=
    (LiG.compLink_port_of_some b.h₀.big.L a₁.big.L (v := 0) (c := Ctl.B) rfl 0).trans hl
  have hP₂ : (D.big.L.comp r.big.L hd₂).link (.port 0 0) = D.big.L.link (.port 0 0) :=
    LiG.compLink_port_of_none D.big.L r.big.L (hrn 0) 0
  have hD : D.big.L.edge 2 = true := D.big.L.cod_edge _ _ (hP₂.symm.trans (hP.symm.trans hP₁))
  exact hd₂ 2 ⟨r.big.L.supp_of_edge he', D.big.L.supp_of_edge hD⟩

/-! ## The refutation -/

/-- **Case 2 of TR-580 Theorem 13.7 fails without simple redexes**: in the
    countermodel, the RPO legs `(L', D₀')` of `(a₀, r₀)` relative to
    `(L, D₀)` are an IPO underlying `a₀ —L'▷ D₀'`, with `|a₀| ∩ |r₀| = ∅`
    and `L' ∘ a₁` defined, yet `a₁` has no transition labelled `L'`.
    $$\neg\,\mathrm{DisjointMatch}$$ -/
theorem disjoint_match_refuted : ¬ DisjointMatch := by
  intro h
  obtain ⟨b, hb⟩ := bigh_rpo a₀ r₀ L D₀ bound
  have hipo : (BIGH sig).IsIPO a₀ r₀ b.h₀ b.h₁ := PreCat.ipo_of_rpo b hb
  obtain ⟨G, a₁', htr, -, -⟩ := @h Ctl sig @R @rule_tr I0 Face.origin b.obj a₀ a₁ b.h₀ r₀
    ((BIGH sig).id Face.origin) b.h₁ b.h₁ rule_r₀ (fun i => absurd i.isLt (Nat.not_lt_zero _))
    hipo ((BIGH sig).id_right b.h₁)
    (fun v ha hr => by
      match v, ha, hr with
      | 0, _, hr => nomatch hr
      | 1, _, hr => nomatch hr
      | 2, ha, _ => nomatch ha
      | _ + 3, ha, _ => nomatch ha)
    ⟨⟨b.h₀.big.comp a₁.big (disj_a₁ b),
        PlG.hard_comp (Big.disjointP (disj_a₁ b)) a₁.hard b.h₀.hard⟩, disj_a₁ b, rfl⟩
  exact no_trans b htr

end DisjointIPOCounter

end Bigraph.Concrete

