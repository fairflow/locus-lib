/-
  **Parametric reaction rules, bigraphical reactive systems, simple redexes
  and engaged transitions** for concrete pure hard bigraphs (TR-580
  Defs 12.1, 12.2, Prop 12.3, Def 13.1, Prop 13.2, Def 13.5; Milner, *The
  space and motion of communicating agents*, [Mil08, Def 8.5]).

  A parametric rule `(R : m → J, R' : m' → J, η : m' → m)` generates the
  ground rules
    `r = π • ((R ⊗ id_X) ∘ d)`,   `r' ≏ (R' ⊗ id_X) ∘ τ • η̄(d)`
  for every discrete hard parameter `d : ⟨m, ∅⟩ ⊗ ⟨0, X⟩` (TR-580 Def 12.1;
  Milner Def 8.5, `r ≏ R.d`, `r' ≏ R'.η̄(d)`).  The ground rules of a set of
  parametric rules are closed under translation (`gRule_tr`), and so give a
  wide reactive system over ´BIG_h (`BRS`, TR-580 Def 12.2, Prop 12.3).

  Departures from TR-580, stated here.
  (1) TR-580 writes `id_X ⊗ R`; here `R ⊗ id_X`.  With `id_X` of width
  zero the two differ only in the order of names, and `R ⊗ id_X` composes on
  the nose with `d : ⟨m, ∅⟩ ⊗ ⟨0, X⟩`, the width `m + 0` reducing to `m`.
  (2) The instance `η̄(d)` is defined up to `≏` in TR-580 (Def 9.18); here
  it is a definite bigraph (`BigH.inst`), and the reactum takes any
  translate `τ • η̄(d)` of it, so that `(R' ⊗ id_X) ∘ τ • η̄(d)` is defined
  whatever nodes `R'` has.
  (3) A ground rule and its reactum share the outer face `J ⊗ ⟨0, X⟩`, a
  face computed from the rule; so the generated rules are an inductive
  family (`GenRule`) whose face index is computed in its one constructor
  (`#slime` reports it, computed by `HAdd.hAdd` in `J.width + 0`), and every
  other index (the rule, the reactum, the redex's support) is a variable
  constrained by an equation in a premise.  The computed face is inherent:
  the face of a generated rule is a function of the rule and of `X`, and the
  alternative, an equation `J ⊗ ⟨0, X⟩ = J'` in a premise, would transport
  the redex along it.  Nothing is transported here; the one elimination
  (`gRule_tr`) has a variable face, as has every rule met through
  `WRS.Trans`, whose face is existentially quantified.

  An engaged transition (TR-580 Def 13.5) is one based on a ground rule whose
  PARAMETRIC redex shares support with the agent: `|a| ∩ π(|R|) ≠ ∅`.  This
  is why `GenRule` carries the support `π(|R|)` of the parametric redex in
  the ground redex: it is not determined by the ground redex alone.

  The pure readings of TR-580 Def 13.1: every link is free, so openness
  means that all links are outer names, i.e. no edges (`Big.IsOpen`); a redex
  `⟨m, ∅⟩ → J` has no inner names, so the clauses on inner names are void.
-/
import Bigraph.Concrete.Discrete
import Bigraph.Concrete.Relative

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## Open bigraphs (TR-580 Prop 13.2) -/

namespace Big

/-- **An open bigraph** (TR-580 Def 13.1, pure): every link is open, an
    outer name; that is, no edges. -/
def IsOpen {I J : Face} (A : Big S I J) : Prop := ∀ e, A.L.edge e = false

/-- **TR-580 Proposition 13.2 (1)**: `B ∘ A` is open iff both `A` and `B`
    are. -/
theorem isOpen_comp_iff {I J K : Face} (B : Big S J K) (A : Big S I J) (h : A.L.Disjoint B.L) :
    (B.comp A h).IsOpen ↔ A.IsOpen ∧ B.IsOpen := by
  constructor
  · intro hc
    exact ⟨fun e => (bor_false (hc e)).1, fun e => (bor_false (hc e)).2⟩
  · intro ⟨hA, hB⟩ e
    show (A.L.edge e || B.L.edge e) = false
    rw [hA e, hB e]
    rfl

/-- **TR-580 Proposition 13.2 (1)**, for a composite given as a relation
    (in ´BIG, and so in ´BIG_h, whose composites are those of ´BIG). -/
theorem isOpen_of_comp_iff {I J K : Face} {B : Big S J K} {A : Big S I J} {C : Big S I K}
    (h : (BIG S).Comp B A C) : C.IsOpen ↔ A.IsOpen ∧ B.IsOpen := by
  obtain ⟨hd, rfl⟩ := h
  exact isOpen_comp_iff B A hd

/-- **TR-580 Proposition 13.2 (2)**: an open bigraph is lean. -/
theorem isLean_of_isOpen {I J : Face} {A : Big S I J} (h : A.IsOpen) : A.IsLean :=
  fun e he => nomatch (h e).symm.trans he

/-- A discrete bigraph is open. -/
theorem Discrete.isOpen {I J : Face} {A : Big S I J} (h : A.Discrete) : A.IsOpen := h.1

end Big

/-- An edge of the inner factor is an edge of the composite. -/
theorem edge_of_comp_right {I J K : Face} {B : Big S J K} {A : Big S I J} {C : Big S I K}
    (h : (BIG S).Comp B A C) {v : Nat} (hv : A.L.edge v = true) : C.L.edge v = true := by
  obtain ⟨hd, rfl⟩ := h
  show (A.L.edge v || B.L.edge v) = true
  rw [hv]
  rfl

/-- **The paired candidate of TR-580 Constructions 7.7 and 8.8 is a relative
    bound**, its leg `B₀` having the edges `E₁ − E₂`: those of `A₁` that are
    not edges of `A₀`. -/
theorem big_relBound_edge {I I₀ I₁ K : Face} {A₀ : Big S I I₀} {A₁ : Big S I I₁}
    {D₀ : Big S I₀ K} {D₁ : Big S I₁ K} (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (BIG S).RelBound A₀ A₁ D₀ D₁, ∀ v, b.h₀.L.edge v = (A₁.L.edge v && !A₀.L.edge v) := by
  obtain ⟨X, h₀, h₁⟩ := hD
  obtain ⟨h₀P, h₀L⟩ := big_comp_proj h₀
  obtain ⟨h₁P, h₁L⟩ := big_comp_proj h₁
  obtain ⟨bp, -, c₀P, c₁P, cP⟩ := plg_rpo_ctrl A₀.P A₁.P D₀.P D₁.P ⟨X.P, h₀P, h₁P⟩
  obtain ⟨_, _, hL⟩ := LinkRPO.hyp_of_bound (⟨X.L, h₀L, h₁L⟩ : (LIG S).IsBound A₀.L A₁.L D₀.L D₁.L)
  have e₀ : bp.h₀.ctrl = (LinkRPO.cand hL).h₀.ctrl := by
    rw [c₀P, funext (LinkRPO.cand_ctrl₀ hL), A₀.ctrl_eq, A₁.ctrl_eq]
    rfl
  have e₁ : bp.h₁.ctrl = (LinkRPO.cand hL).h₁.ctrl := by
    rw [c₁P, funext (LinkRPO.cand_ctrl₁ hL), A₀.ctrl_eq, A₁.ctrl_eq]
    rfl
  have e : bp.h.ctrl = (LinkRPO.cand hL).h.ctrl := by
    rw [cP, funext (LinkRPO.cand_ctrl hL), A₁.ctrl_eq, D₀.ctrl_eq]
    rfl
  let O : Face := ⟨bp.obj, (LinkRPO.cand hL).obj⟩
  let B₀ : Big S I₀ O := ⟨bp.h₀, (LinkRPO.cand hL).h₀, e₀⟩
  let B₁ : Big S I₁ O := ⟨bp.h₁, (LinkRPO.cand hL).h₁, e₁⟩
  let B : Big S O K := ⟨bp.h, (LinkRPO.cand hL).h, e⟩
  have hbound : (BIG S).IsBound A₀ A₁ B₀ B₁ := by
    obtain ⟨xP, x₀P, x₁P⟩ := bp.bound
    obtain ⟨xL, x₀L, x₁L⟩ := (LinkRPO.cand hL).bound
    have hx : xP.ctrl = xL.ctrl := comp_ctrl_eq (B := B₀) (A := A₀) x₀P x₀L
    exact ⟨⟨xP, xL, hx⟩, big_comp_mk (B := B₀) hx x₀P x₀L, big_comp_mk (B := B₁) hx x₁P x₁L⟩
  exact ⟨⟨O, B₀, B₁, B, hbound, big_comp_of_proj (B := B) (A := B₀) bp.c₀ (LinkRPO.cand hL).c₀,
    big_comp_of_proj (B := B) (A := B₁) bp.c₁ (LinkRPO.cand hL).c₁⟩, LinkRPO.cand_edge₀ hL⟩

/-- **TR-580 Proposition 13.2 (3)**, in ´BIG: if `(B₀, B₁)` is an IPO for `(A₀, A₁)` and
    `A₁` is open, then `B₀` is open.  An edge of `B₀` is an edge of the
    leg `B₀'` of the paired candidate, through the mediator `B₀' = j ∘ B₀`,
    and those are edges of `A₁`. -/
theorem isOpen_of_ipo {I I₀ I₁ J : Face} {A₀ : Big S I I₀} {A₁ : Big S I I₁}
    {B₀ : Big S I₀ J} {B₁ : Big S I₁ J} (h : (BIG S).IsIPO A₀ A₁ B₀ B₁) (hA : A₁.IsOpen) :
    B₀.IsOpen := by
  obtain ⟨hb, hrpo⟩ := h
  obtain ⟨c, hc⟩ := big_relBound_edge hb
  obtain ⟨k, ⟨hk₀, _, _⟩, _⟩ := hrpo c
  intro e
  cases he : B₀.L.edge e with
  | false => rfl
  | true =>
      have h₁ := edge_of_comp_right hk₀ he
      rw [hc e, hA e] at h₁
      exact nomatch h₁

/-- **TR-580 Proposition 13.2 (3)**, in ´BIG_h: if `(B₀, B₁)` is an IPO for `(A₀, A₁)`
    and `A₁` is open, then `B₀` is open.  The RPO of ´BIG for the bound `(B₀, B₁)`
    is hard (`bigh_rpo`'s argument), so `B₀` factors through its leg, whose
    edges are among those of the paired candidate's leg. -/
theorem isOpen_of_ipoH {I I₀ I₁ J : Face} {A₀ : BigH S I I₀} {A₁ : BigH S I I₁}
    {B₀ : BigH S I₀ J} {B₁ : BigH S I₁ J} (h : (BIGH S).IsIPO A₀ A₁ B₀ B₁)
    (hA : A₁.big.IsOpen) : B₀.big.IsOpen := by
  obtain ⟨⟨x, hx₀, hx₁⟩, hrpo⟩ := h
  have hB : (BIG S).IsBound A₀.big A₁.big B₀.big B₁.big := ⟨x.big, hx₀, hx₁⟩
  obtain ⟨b, hb⟩ := big_rpo A₀.big A₁.big B₀.big B₁.big hB
  obtain ⟨c, hc⟩ := big_relBound_edge hB
  obtain ⟨j, ⟨hj₀, _, _⟩, _⟩ := hb c
  obtain ⟨hr₀, hr₁⟩ := rpo_legs_roots b hb A₀.hard.1 A₁.hard.1
  let K₀ : BigH S I₀ b.obj := ⟨b.h₀, rpo_leg_hard b.c₀ B₀.hard hr₀⟩
  let K₁ : BigH S I₁ b.obj := ⟨b.h₁, rpo_leg_hard b.c₁ B₁.hard hr₁⟩
  let KB : BigH S b.obj J := ⟨b.h, hard_of_big_comp_left b.c₀ B₀.hard⟩
  have hbound : (BIGH S).IsBound A₀ A₁ K₀ K₁ := by
    obtain ⟨y, hy₀, hy₁⟩ := b.bound
    obtain ⟨hd, e⟩ := big_comp_P hy₀
    have hy : y.P.Hard := by rw [e]; exact PlG.hard_comp hd A₀.hard K₀.hard
    exact ⟨⟨y, hy⟩, hy₀, hy₁⟩
  obtain ⟨k, ⟨hk₀, _, _⟩, _⟩ := hrpo ⟨b.obj, K₀, K₁, KB, hbound, b.c₀, b.c₁⟩
  intro e
  cases he : B₀.big.L.edge e with
  | false => rfl
  | true =>
      have h₁ : b.h₀.L.edge e = true := edge_of_comp_right hk₀ he
      have h₂ := edge_of_comp_right hj₀ h₁
      rw [hc e, hA e] at h₂
      exact nomatch h₂

/-! ## Parametric reaction rules -/

/-- `∅` shares no name with any set. -/
theorem NSet.empty_disjoint (X : NSet) : NSet.empty.Disjoint X := fun _ h => nomatch h.1

namespace BigH

/-- Translations compose, for hard bigraphs. -/
theorem tr_tr (π σ : Perm) {I J : Face} (A : BigH S I J) : (A.tr σ).tr π = A.tr (π.mul σ) :=
  ext (Big.tr_mul_eq π σ A.big)

/-- **`A ⊗ id_X`**, for a hard `A` whose inner and outer names are disjoint
    from `X`: hard (TR-580 Thm 9.4 for ´BIG_h). -/
def tensorId {I J : Face} (A : BigH S I J) (X : NSet) (hI : I.names.Disjoint X)
    (hJ : J.names.Disjoint X) : BigH S (Face.tensor I ⟨0, X⟩) (Face.tensor J ⟨0, X⟩) :=
  have hd : A.big.L.Disjoint (Big.id (S := S) ⟨0, X⟩).L := fun _ h => nomatch h.2
  ⟨A.big.tensor (Big.id ⟨0, X⟩) hd hI hJ, PlG.hard_tensor (Big.disjointP hd) A.hard (PlG.hard_id 0)⟩

end BigH

variable (S) in
/-- **A parametric reaction rule** (TR-580 Def 12.1, pure; Milner Def 8.5):
    a parametric redex `R : m → J`, a parametric reactum `R' : m' → J`, and
    an instantiation `η : m' → m`, the site `j` of the reactum receiving a
    copy of the parameter `η j` of the redex. -/
structure PRule where
  /-- The width of the redex's inner face. -/
  m : Nat
  /-- The width of the reactum's inner face. -/
  m' : Nat
  /-- The common outer face. -/
  J : Face
  /-- The parametric redex. -/
  R : BigH S ⟨m, NSet.empty⟩ J
  /-- The parametric reactum. -/
  R' : BigH S ⟨m', NSet.empty⟩ J
  /-- The instantiation. -/
  η : Fin m' → Fin m

namespace PRule

/-- **A linear rule**: its instantiation `η : m' → m` is injective, so each
    parameter is copied at most once (it may be discarded; in linear-logic
    terms the rule is affine; Jensen 2006 and Milner's book, Def 8.18, call
    it affine).  The hypothesis of Theorem 13.7's repair
    (round 10), and a standing rule for every model
    built on this library (since 2026-10-03). -/
def Linear (ρ : PRule S) : Prop := ∀ i j : Fin ρ.m', ρ.η i = ρ.η j → i = j

/-- A parameter-free rule is linear: `ρ.m = 0` leaves `η` no argument. -/
theorem linear_of_m {ρ : PRule S} (hm : ρ.m = 0) : ρ.Linear := fun i _ _ => by
  have := (ρ.η i).isLt
  omega

/-- **The redex context** `R ⊗ id_X` of the ground rules of `ρ` at the
    names `X`. -/
def redexX (ρ : PRule S) (X : NSet) (hX : ρ.J.names.Disjoint X) :
    BigH S (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩) (Face.tensor ρ.J ⟨0, X⟩) :=
  ρ.R.tensorId X (NSet.empty_disjoint X) hX

/-- **The reactum context** `R' ⊗ id_X` of the ground rules of `ρ` at the
    names `X`. -/
def reactumX (ρ : PRule S) (X : NSet) (hX : ρ.J.names.Disjoint X) :
    BigH S (Face.tensor ⟨ρ.m', NSet.empty⟩ ⟨0, X⟩) (Face.tensor ρ.J ⟨0, X⟩) :=
  ρ.R'.tensorId X (NSet.empty_disjoint X) hX

end PRule

/-- **The ground rules generated by a set of parametric rules**, each with
    the support of its parametric redex (TR-580 Def 12.1, pure; Milner
    Def 8.5).  `GenRule rules r r' Rs`: for a rule `ρ` of `rules`, names
    `X`, and a discrete hard parameter `d : ⟨ρ.m, ∅⟩ ⊗ ⟨0, X⟩`,
      `r = π • ((ρ.R ⊗ id_X) ∘ d)`,   `r' = σ • ((ρ.R' ⊗ id_X) ∘ τ • η̄(d))`,
    and `Rs = π(|ρ.R|)`, the part of `|r|` that the parametric redex
    contributes. -/
inductive GenRule (rules : PRule S → Prop) :
    {J : Face} → BigH S Face.origin J → BigH S Face.origin J → (Nat → Bool) → Prop
  | mk {ρ : PRule S} (hρ : rules ρ) {X : NSet} (hX : ρ.J.names.Disjoint X)
      {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)} (hd : d.big.Discrete)
      {r₀ y : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)}
      (hr₀ : (BIGH S).Comp (ρ.redexX X hX) d r₀) (τ : Perm)
      (hy : (BIGH S).Comp (ρ.reactumX X hX) ((BigH.inst ρ.η d).tr τ) y) (π σ : Perm)
      {r r' : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} (hr : r₀.tr π = r) (hr' : y.tr σ = r')
      {Rs : Nat → Bool} (hRs : ∀ v, Rs v = ρ.R.big.L.supp (π.g v)) :
      GenRule rules r r' Rs

/-- **The ground rules a set of parametric rules generates** (TR-580
    Defs 12.1, 12.2): `r = π • ((ρ.R ⊗ id_X) ∘ d)` and
    `r' ≏ (ρ.R' ⊗ id_X) ∘ η̄(d)`, `d` discrete, for some rule `ρ`, names `X`
    and translation `π`. -/
def GRule (rules : PRule S → Prop) {J : Face} (r r' : BigH S Face.origin J) : Prop :=
  ∃ Rs, GenRule rules r r' Rs

/-- **The generated ground rules are closed under translation.** -/
theorem gRule_tr {rules : PRule S → Prop} {J : Face} {r r' : BigH S Face.origin J}
    (π σ : Perm) (h : GRule rules r r') : GRule rules (r.tr π) (r'.tr σ) := by
  obtain ⟨Rs, h⟩ := h
  cases h with
  | mk hρ hX hd hr₀ τ hy π₀ σ₀ hr hr' _ =>
      subst hr
      subst hr'
      exact ⟨_, .mk hρ hX hd hr₀ τ hy (π.mul π₀) (σ.mul σ₀) (BigH.tr_tr π π₀ _).symm
        (BigH.tr_tr σ σ₀ _).symm (fun _ => rfl)⟩

/-- **A bigraphical reactive system** over ´BIG_h from parametric rules
    (TR-580 Def 12.2, Prop 12.3, pure and hard). -/
def BRS (rules : PRule S → Prop) : WRS.{0, 0} :=
  BIGHW S (fun r r' => GRule rules r r') (fun π σ h => gRule_tr π σ h)

/-- **A BRS has RPOs** (TR-580 Cor 9.6 for ´BIG_h). -/
theorem brs_hasRPOs (rules : PRule S → Prop) : (BRS rules).HasRPOs :=
  bighw_hasRPOs _ _

/-- **TR-580 Corollary 12.4 (congruence of wide bisimilarity)**, for a BRS
    over ´BIG_h. -/
theorem brs_bisim_congr (rules : PRule S → Prop) {I J : (BRS rules).Obj}
    {a₀ a₁ : (BRS rules).Hom (BRS rules).origin I} (C : (BRS rules).Hom I J)
    {x₀ x₁ : (BRS rules).Hom (BRS rules).origin J} (h : (BRS rules).Bisim a₀ a₁)
    (h₀ : (BRS rules).Comp C a₀ x₀) (h₁ : (BRS rules).Comp C a₁ x₁) : (BRS rules).Bisim x₀ x₁ :=
  WRS.bisim_congr (brs_hasRPOs rules) C h h₀ h₁

/-! ## Simple redexes (TR-580 Def 13.1) -/

/-- **A simple redex** (TR-580 Def 13.1, pure): no idle names and no barren
    region; no two sites siblings; prime, open and guarding.  With no inner
    names (the inner face is `⟨m, ∅⟩`) and every link free, the clauses
    about inner names (none are peers, none is open) and the freeness
    clause hold of every pure redex. -/
structure Simple {m : Nat} {J : Face} (R : BigH S ⟨m, NSet.empty⟩ J) : Prop where
  /-- No idle names: every outer name is linked to. -/
  noIdleNames : R.big.NoIdleNames
  /-- No barren region. -/
  noBarren : ∀ r, ¬ R.big.P.Barren (.inr r)
  /-- No two sites are siblings. -/
  noSiblings : ∀ s s' : Fin m, R.big.P.prnt (.inl s) = R.big.P.prnt (.inl s') → s = s'
  /-- Prime: the outer face has width one. -/
  prime : J.width = 1
  /-- Open: every link is an outer name. -/
  isOpen : R.big.IsOpen
  /-- Guarding: no site has a root as its parent. -/
  guarding : ∀ (s : Fin m) (r : Fin J.width), R.big.P.prnt (.inl s) ≠ .inr r

/-- A simple redex is lean (TR-580 Prop 13.2 (2), p. 88). -/
theorem Simple.isLean {m : Nat} {J : Face} {R : BigH S ⟨m, NSet.empty⟩ J} (h : Simple R) :
    R.big.IsLean :=
  Big.isLean_of_isOpen h.isOpen

/-! ## Engaged transitions (TR-580 Def 13.5) -/

/-- **An engaged transition** (TR-580 Def 13.5): a standard transition
    `a —L▷_λ a'` based on a ground rule `r = π • ((ρ.R ⊗ id_X) ∘ d)` whose
    PARAMETRIC redex shares support with the agent, `|a| ∩ π(|ρ.R|) ≠ ∅`. -/
def Engaged (rules : PRule S → Prop) : (BRS rules).SubTS := fun {_ J} a L loc a' =>
  ∃ (K : (BRS rules).Obj) (r r' : (BRS rules).Hom (BRS rules).origin K)
    (D : (BRS rules).Hom K J) (y : (BRS rules).Hom (BRS rules).origin J) (Rs : Nat → Bool),
    GenRule rules r r' Rs ∧ (BRS rules).Active D ∧ (BRS rules).IsIPO a r L D ∧
      loc = (fun j => ∃ i, (BRS rules).wid D i = j) ∧ (BRS rules).Comp D r' y ∧
        (BRS rules).SuppEquiv a' y ∧ ∃ v, (BRS rules).supp a v = true ∧ Rs v = true

/-- **An engaged transition is a standard transition.** -/
theorem engaged_trans {rules : PRule S → Prop} {I J : (BRS rules).Obj}
    {a : (BRS rules).Hom (BRS rules).origin I} {L : (BRS rules).Hom I J}
    {loc : Fin ((BRS rules).width J) → Prop} {a' : (BRS rules).Hom (BRS rules).origin J}
    (h : Engaged rules a L loc a') : (BRS rules).Trans a L loc a' := by
  obtain ⟨K, r, r', D, y, Rs, hg, hD, hipo, hloc, hy, ha', -⟩ := h
  exact ⟨K, r, r', D, y, ⟨Rs, hg⟩, hD, hipo, hloc, hy, ha'⟩

/-- **The free prime engaged transition system FPE** (TR-580 Def 13.5,
    pure, where every interface is free): the engaged transitions between
    prime interfaces. -/
def FPE (rules : PRule S → Prop) : (BRS rules).SubTS := fun {I J} a L loc a' =>
  (BRS rules).width I = 1 ∧ (BRS rules).width J = 1 ∧ Engaged rules a L loc a'

/-- **An FPE transition is a standard transition.** -/
theorem fpe_trans {rules : PRule S → Prop} {I J : (BRS rules).Obj}
    {a : (BRS rules).Hom (BRS rules).origin I} {L : (BRS rules).Hom I J}
    {loc : Fin ((BRS rules).width J) → Prop} {a' : (BRS rules).Hom (BRS rules).origin J}
    (h : FPE rules a L loc a') : (BRS rules).Trans a L loc a' :=
  engaged_trans h.2.2

/-- **`∼ ⊆ ∼^FPE`** (TR-580 Thm 13.7, the easy half): bisimilar agents are
    FPE-bisimilar relative to the standard transitions. -/
theorem relBisim_FPE_of_bisim {rules : PRule S → Prop} {I : (BRS rules).Obj}
    {a b : (BRS rules).Hom (BRS rules).origin I} (h : (BRS rules).Bisim a b) :
    WRS.RelBisim (FPE rules) a b :=
  WRS.relBisim_of_bisim (FPE rules) h

end Bigraph.Concrete

