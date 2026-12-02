/-
  **TR-580 Theorem 8.9, the universal property**: every other bound
  `(C₀, C₁, C)` for `(A₀, A₁)` relative to `(D₀, D₁)` has a unique mediator `Ĉ : X̂ → Y`
  from the legs and top of Construction 8.8.  Proof after
  [JM04, §17.2] (proof of Theorem 8.9).

  Write `V₄`, `E₄` for the nodes and edges of `C₀` that are not nodes or
  edges of `A₁` (TR-580: the nodes of `Cᵢ` are `V₁₋ᵢ − V₂ ⊎ V₄`, those of `C`
  are `V₅`, `V₄ ⊎ V₅ = V₃`; edges alike).  The mediator `Ĉ` (`mediator`) has
  the nodes `V₄` and the edges `E₄`, links the ports of `V₄` as `C₀` does,
  and sends a name `y` of `X̂` to `Cᵢ(x)` for the representative `⟨i, x⟩` of
  `y`.  It is `topCtrl`, `topEdge`, `topLink` of `LinkRPO.lean` built on `(C₀, C₁)`
  instead of `(D₀, D₁)`.  The auxiliary lemmas live in `LinkRPO.Univ`, so that they
  cannot clash with those of the other files.
-/
import Bigraph.Concrete.LinkRPO

set_option autoImplicit false

namespace Bigraph.Concrete

namespace LinkRPO

open LiG

variable {Ctrl : Type} {S : Sig Ctrl} {W X₀ X₁ Z : NSet} {k : Nat}
  {A₀ : LiG S W X₀} {A₁ : LiG S W X₁} {D₀ : LiG S X₀ Z} {D₁ : LiG S X₁ Z}
  {hat : Nat ⊕ Nat → Option (Fin k)}

/-- `j` mediates from `(B₀, B₁, B)` to `(C₀, C₁, C)`. -/
def MedTo (h : Hyp A₀ A₁ D₀ D₁ hat) {Y : NSet} (C₀ : LiG S X₀ Y) (C₁ : LiG S X₁ Y)
    (C : LiG S Y Z) (j : LiG S (upTo k) Y) : Prop :=
  (LIG S).Comp j (leg h) C₀ ∧ (LIG S).Comp j (leg h.swap) C₁ ∧ (LIG S).Comp C j (top h)

section Mediator

variable {Y : NSet} {C₀ : LiG S X₀ Y} {C₁ : LiG S X₁ Y} {C : LiG S Y Z}

namespace Univ

/-- **The facts used about another relative bound** `(C₀, C₁, C)`: `(C₀, C₁)` is a
    bound for `(A₀, A₁)` (`C₀ ∘ A₀ = C₁ ∘ A₁`), and `C ∘ Cᵢ = Dᵢ`. -/
structure OtherBound (A₀ : LiG S W X₀) (A₁ : LiG S W X₁) (D₀ : LiG S X₀ Z)
    (D₁ : LiG S X₁ Z) (C₀ : LiG S X₀ Y) (C₁ : LiG S X₁ Y) (C : LiG S Y Z) : Prop where
  bd : BoundAt A₀ A₁ C₀ C₁
  c₀ : C₀.Disjoint C
  c₁ : C₁.Disjoint C
  e₀ : D₀ = C.comp C₀ c₀
  e₁ : D₁ = C.comp C₁ c₁

/-- The hypotheses of `leg_univ` give an `OtherBound`. -/
theorem OtherBound.of (hb : (LIG S).IsBound A₀ A₁ C₀ C₁) (hc₀ : (LIG S).Comp C C₀ D₀)
    (hc₁ : (LIG S).Comp C C₁ D₁) : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C := by
  obtain ⟨c₀, e₀⟩ := hc₀
  obtain ⟨c₁, e₁⟩ := hc₁
  exact ⟨BoundAt.of_isBound hb, c₀, c₁, e₀, e₁⟩

/-- The other bound, the pair taken the other way round. -/
theorem OtherBound.swap (o : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C) :
    OtherBound A₁ A₀ D₁ D₀ C₁ C₀ C :=
  ⟨o.bd.swap, o.c₁, o.c₀, o.e₁, o.e₀⟩

section Facts

variable (o : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C)
include o

/-- `D₀` has the controls of `C ∘ C₀`. -/
theorem OtherBound.ctrl₀ (v : Nat) : D₀.ctrl v = compCtrl C C₀ v :=
  congrFun (congrArg LiG.ctrl o.e₀) v

/-- `D₀` has the edges of `C ∘ C₀`. -/
theorem OtherBound.edge₀ (v : Nat) : D₀.edge v = compEdge C C₀ v :=
  congrFun (congrArg LiG.edge o.e₀) v

/-- `D₀` has the links of `C ∘ C₀`. -/
theorem OtherBound.link₀ (p : Pt) : D₀.link p = compLink C C₀ p :=
  congrFun (congrArg LiG.link o.e₀) p

/-- `|D₀| = |C₀| ∪ |C|`. -/
theorem OtherBound.supp₀ (v : Nat) : D₀.supp v = (C₀.supp v || C.supp v) :=
  (congrArg (fun G => LiG.supp G v) o.e₀).trans (supp_comp C C₀ o.c₀ v)

/-- What is in `C` is not in `A₁` (it is in `D₁`). -/
theorem OtherBound.c_a₁ (h : Hyp A₀ A₁ D₀ D₁ hat) {v : Nat} (hC : C.supp v = true) :
    A₁.supp v = false :=
  supp_false_of_snd h.bd.d₁ ((o.swap.supp₀ v).trans (bor_true_right _ hC))

/-- What is in `A₁` is not in `C`. -/
theorem OtherBound.c_supp_false (h : Hyp A₀ A₁ D₀ D₁ hat) {v : Nat} (ha : A₁.supp v = true) :
    C.supp v = false := by
  cases hC : C.supp v with
  | false => rfl
  | true =>
    have e := o.c_a₁ h hC
    rw [ha] at e
    exact nomatch e

/-- A numbered name linked to an edge by `(C₀, C₁)` has it in `E₄`, an edge of the
    mediator. -/
theorem OtherBound.cval_edge (h : Hyp A₀ A₁ D₀ D₁ hat) {x : Nat ⊕ Nat} {y : Fin k}
    (hx : hat x = some y) {e : Nat} (he : Dval C₀ C₁ x = some (.edge e)) :
    topEdge A₁ C₀ e = true := by
  have hi := h.inX_of_hat hx
  cases x with
  | inl x₀ =>
    have he' : C₀.link (.name x₀) = some (.edge e) := he
    have hd : D₀.link (.name x₀) = some (.edge e) := by
      have e₁ := o.link₀ (.name x₀)
      rw [compLink_pt C C₀ (isPt_name C₀ x₀), he'] at e₁
      exact e₁
    have hi' : OuterO A₁ (D₀.link (.name x₀)) = true := hi
    rw [hd] at hi'
    show (C₀.edge e && !A₁.edge e) = true
    rw [C₀.cod_edge _ e he', outer_edge hi']
    rfl
  | inr x₁ =>
    have he' : C₁.link (.name x₁) = some (.edge e) := he
    have hd : D₁.link (.name x₁) = some (.edge e) := by
      have e₁ := o.swap.link₀ (.name x₁)
      rw [compLink_pt C C₁ (isPt_name C₁ x₁), he'] at e₁
      exact e₁
    have hi' : OuterO A₀ (D₁.link (.name x₁)) = true := hi
    rw [hd] at hi'
    have hC1 : C₁.edge e = true := C₁.cod_edge _ e he'
    have hA1 : A₁.edge e = false := o.bd.swap.a₀_edge hC1
    show (C₀.edge e && !A₁.edge e) = true
    rw [o.bd.edge_off (outer_edge hi') hA1, hC1, hA1]
    rfl

/-- The mediator links to its own edges, those of `E₄`. -/
theorem OtherBound.med_cod_edge (h : Hyp A₀ A₁ D₀ D₁ hat) :
    ∀ p e, topLink A₁ C₀ C₁ hat p = some (.edge e) → topEdge A₁ C₀ e = true := by
  intro p e hp
  cases p with
  | name y =>
    cases hr : rep X₀ X₁ hat y with
    | none => rw [topLink_rep_none hr] at hp; exact nomatch hp
    | some x =>
      rw [topLink_rep hr] at hp
      obtain ⟨y', hx, _⟩ := rep_spec hr
      exact o.cval_edge h hx hp
  | port v i => exact o.bd.topLink_port_edge hp

/-- **A kept edge comes from `C₀`**: a point of `C₀` whose `D₀`-link is an
    edge of `A₁` has that link in `C₀` (an edge of `C` is not one of `A₁`). -/
theorem OtherBound.c₀_of_kept (h : Hyp A₀ A₁ D₀ D₁ hat) {p : Pt} (hp : IsPt C₀ p) {e : Nat}
    (hd : D₀.link p = some (.edge e)) (h1 : A₁.edge e = true) :
    C₀.link p = some (.edge e) := by
  have e₁ := o.link₀ p
  rw [compLink_pt C C₀ hp, hd] at e₁
  rcases bind_liftL_some C e₁.symm with ⟨hc, _⟩ | ⟨y', _, hC⟩
  · exact hc
  · exfalso
    have hA := o.c_a₁ h (C.supp_of_edge (C.cod_edge _ e hC))
    rw [edge_false_of_supp hA] at h1
    exact nomatch h1

end Facts

end Univ

/-! ## The mediator -/

open Univ in
/-- **The mediator `Ĉ : X̂ → Y`** (TR-580, proof of Theorem 8.9): the nodes
    `V₄` and the edges `E₄`, with `C₀`'s controls and port links; a name `y`
    of `X̂` goes to `Cᵢ(x)` for the representative `⟨i, x⟩` of `y`. -/
def mediator (h : Hyp A₀ A₁ D₀ D₁ hat) (o : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C) :
    LiG S (upTo k) Y where
  ctrl := topCtrl A₁ C₀
  edge := topEdge A₁ C₀
  link := topLink A₁ C₀ C₁ hat
  bound := tightB (fun v => (topCtrl A₁ C₀ v).isSome || topEdge A₁ C₀ v) C₀.bound
  bound_spec := tightB_spec _ _ (topCtrl_bound A₁ C₀)
  bound_tight := tightB_tight _ _
  node_edge := fun _ hv => topCtrl_node_edge hv
  dom_name := h.topLink_dom_name C₀ C₁
  dom_port := topLink_dom_port C₀ C₁
  cod_edge := o.med_cod_edge h
  cod_name := topLink_cod_name C₀ C₁

namespace Univ

section Props

variable (o : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C)
include o

/-! ## `Ĉ ∘ B₀ = C₀` -/

/-- `Ĉ ∘ B₀` and `C₀` agree on links (TR-580, the five cases for `Ĉ ∘ B₀ = C₀`). -/
theorem OtherBound.link_leg (h : Hyp A₀ A₁ D₀ D₁ hat) (p : Pt) :
    C₀.link p = compLink (mediator h o) (leg h) p := by
  cases p with
  | name x =>
    show C₀.link (.name x) =
      (pick (hat (.inl x)) (D₀.link (.name x))).bind (liftL (mediator h o))
    cases hx : hat (.inl x) with
    | some y => exact (h.topLink_hat o.bd hx).symm
    | none =>
      cases hd : D₀.link (.name x) with
      | none =>
        have hm : X₀.mem x = false := by
          have e := D₀.dom_name x
          rw [hd] at e
          exact e.symm
        exact C₀.link_name_none hm
      | some l =>
        obtain ⟨e, rfl, h1⟩ := h.kept_name hx l hd
        exact o.c₀_of_kept h (isPt_name C₀ x) hd h1
  | port v i =>
    cases hl : legCtrl A₀ A₁ v with
    | some c =>
      obtain ⟨h0, h1⟩ := legCtrl_ne_none (ne_none_of_eq_some hl)
      have hc1 : A₁.ctrl v = some c := (legCtrl_of_none h0).symm.trans hl
      have hC0 : C₀.ctrl v = some c := o.bd.ctrl_of_v₁ h0 hc1
      have hD0 : D₀.ctrl v = some c := h.bd.ctrl_of_v₁ h0 hc1
      rw [compLink_port_of_some (mediator h o) (leg h) hl]
      rw [show (leg h).link (.port v i) = pick (portHat A₁ hat v i) (D₀.link (.port v i)) from
        legLink_port_some hl i]
      cases hq : portHat A₁ hat v i with
      | some y =>
        obtain ⟨x₁, ha, hx₁⟩ := portHat_some hq
        have e₁ := o.bd.link_v₁ h0 h1 i
        rw [ha] at e₁
        exact e₁.trans (h.topLink_hat o.bd hx₁).symm
      | none =>
        cases hd : D₀.link (.port v i) with
        | none =>
          have e := C₀.dom_port v i
          rw [portB_congr (S := S) (hC0.trans hD0.symm) i, ← D₀.dom_port v i, hd] at e
          exact none_of_isSome_false e
        | some l =>
          obtain ⟨e, rfl, h1'⟩ := h.kept_port h0 h1 hq l hd
          exact o.c₀_of_kept h (isPt_port (ne_none_of_eq_some hC0) i) hd h1'
    | none =>
      rw [compLink_port_of_none (mediator h o) (leg h) hl]
      show C₀.link (.port v i) = topLink A₁ C₀ C₁ hat (.port v i)
      cases ht : topCtrl A₁ C₀ v with
      | some c => rw [topLink_port_some ht]
      | none =>
        rw [topLink_port_none ht]
        exact C₀.link_port_none (o.bd.c₀_none hl ht) i

/-- **`Ĉ ∘ B₀ = C₀`.** -/
theorem OtherBound.comp_leg (h : Hyp A₀ A₁ D₀ D₁ hat) :
    (LIG S).Comp (mediator h o) (leg h) C₀ := by
  have hd : (leg h).Disjoint (mediator h o) :=
    fun v ⟨hl, hm⟩ => o.bd.leg_top_disj (supp_cases hl) (supp_cases hm)
  refine ⟨hd, ?_⟩
  apply LiG.ext
  · funext v
    exact o.bd.ctrl_leg_top (leg h) (mediator h o) rfl rfl v
  · funext v
    exact o.bd.edge_leg_top (leg h) (mediator h o) rfl rfl v
  · funext p
    exact o.link_leg h p

/-- **`Ĉ` is the same built from either side.** -/
theorem OtherBound.mediator_swap (h : Hyp A₀ A₁ D₀ D₁ hat) :
    mediator h.swap o.swap = mediator h o :=
  LiG.ext (funext o.bd.topCtrl_swap) (funext o.bd.topEdge_swap) (h.topLink_swap o.bd)

/-! ## `C ∘ Ĉ = B` -/

/-- `C ∘ Ĉ` and `B` agree on links. -/
theorem OtherBound.link_top (h : Hyp A₀ A₁ D₀ D₁ hat) (p : Pt) :
    topLink A₁ D₀ D₁ hat p = compLink C (mediator h o) p := by
  cases p with
  | name y =>
    show topLink A₁ D₀ D₁ hat (.name y) = (topLink A₁ C₀ C₁ hat (.name y)).bind (liftL C)
    cases hr : rep X₀ X₁ hat y with
    | none =>
      have e₁ : topLink A₁ D₀ D₁ hat (.name y) = none := topLink_rep_none hr
      have e₂ : topLink A₁ C₀ C₁ hat (.name y) = none := topLink_rep_none hr
      exact e₁.trans (congrArg (fun o => Option.bind o (liftL C)) e₂).symm
    | some x =>
      have e₁ : topLink A₁ D₀ D₁ hat (.name y) = Dval D₀ D₁ x := topLink_rep hr
      have e₂ : topLink A₁ C₀ C₁ hat (.name y) = Dval C₀ C₁ x := topLink_rep hr
      refine e₁.trans (Eq.trans ?_ (congrArg (fun o => Option.bind o (liftL C)) e₂).symm)
      cases x with
      | inl x₀ => exact o.link₀ (.name x₀)
      | inr x₁ => exact o.swap.link₀ (.name x₁)
  | port v i =>
    cases h1 : A₁.ctrl v with
    | some c =>
      have ht0 : topCtrl A₁ D₀ v = none := topCtrl_of_some h1
      have htc : topCtrl A₁ C₀ v = none := topCtrl_of_some h1
      rw [topLink_port_none ht0, compLink_port_of_none C (mediator h o) htc]
      exact (C.link_port_none (ctrl_none_of_supp
        (o.c_supp_false h (A₁.supp_of_node (ne_none_of_eq_some h1)))) i).symm
    | none =>
      cases hc0 : C₀.ctrl v with
      | some c =>
        have htc : topCtrl A₁ C₀ v = some c := (topCtrl_of_none h1).trans hc0
        have ht0 : topCtrl A₁ D₀ v = some c :=
          (topCtrl_of_none h1).trans ((o.ctrl₀ v).trans (compCtrl_of_some C C₀ hc0))
        rw [topLink_port_some ht0, compLink_port_of_some C (mediator h o) htc]
        show D₀.link (.port v i) = (topLink A₁ C₀ C₁ hat (.port v i)).bind (liftL C)
        rw [topLink_port_some htc]
        exact (o.link₀ (.port v i)).trans (compLink_port_of_some C C₀ hc0 i)
      | none =>
        have htc : topCtrl A₁ C₀ v = none := (topCtrl_of_none h1).trans hc0
        have ht0 : topCtrl A₁ D₀ v = C.ctrl v :=
          (topCtrl_of_none h1).trans ((o.ctrl₀ v).trans (compCtrl_of_none C C₀ hc0))
        rw [compLink_port_of_none C (mediator h o) htc]
        cases hC : C.ctrl v with
        | some c =>
          rw [topLink_port_some (ht0.trans hC)]
          exact (o.link₀ (.port v i)).trans (compLink_port_of_none C C₀ hc0 i)
        | none =>
          rw [topLink_port_none (ht0.trans hC)]
          exact (C.link_port_none hC i).symm

/-- **`C ∘ Ĉ = B`.** -/
theorem OtherBound.comp_top (h : Hyp A₀ A₁ D₀ D₁ hat) :
    (LIG S).Comp C (mediator h o) (top h) := by
  have hd : (mediator h o).Disjoint C := by
    intro v ⟨hm, hc⟩
    have hm' : C₀.supp v = true := by
      rcases supp_cases hm with hn | he
      · exact C₀.supp_of_node (topCtrl_ne_none hn).2
      · exact C₀.supp_of_edge (and_not_true he).1
    exact o.c₀ v ⟨hm', hc⟩
  refine ⟨hd, ?_⟩
  apply LiG.ext
  · funext v
    show topCtrl A₁ D₀ v = compCtrl C (mediator h o) v
    cases h1 : A₁.ctrl v with
    | some c =>
      rw [topCtrl_of_some h1,
        compCtrl_of_none C (mediator h o) (topCtrl_of_some h1 : topCtrl A₁ C₀ v = none)]
      exact (ctrl_none_of_supp
        (o.c_supp_false h (A₁.supp_of_node (ne_none_of_eq_some h1)))).symm
    | none =>
      rw [topCtrl_of_none h1, o.ctrl₀ v]
      cases hc0 : C₀.ctrl v with
      | some c =>
        rw [compCtrl_of_some C C₀ hc0, compCtrl_of_some C (mediator h o)
          ((topCtrl_of_none h1).trans hc0 : topCtrl A₁ C₀ v = some c)]
      | none =>
        rw [compCtrl_of_none C C₀ hc0, compCtrl_of_none C (mediator h o)
          ((topCtrl_of_none h1).trans hc0 : topCtrl A₁ C₀ v = none)]
  · funext v
    show (D₀.edge v && !A₁.edge v) = ((C₀.edge v && !A₁.edge v) || C.edge v)
    rw [o.edge₀ v]
    show ((C₀.edge v || C.edge v) && !A₁.edge v) = ((C₀.edge v && !A₁.edge v) || C.edge v)
    cases hc : C.edge v with
    | true =>
      rw [edge_false_of_supp (o.c_a₁ h (C.supp_of_edge hc))]
      cases C₀.edge v <;> rfl
    | false => cases C₀.edge v <;> cases A₁.edge v <;> rfl
  · funext p
    exact o.link_top h p

/-! ## Uniqueness -/

/-- **`Ĉ` is the only mediator**: `Ĉ ∘ B₀ = C₀` and `Ĉ ∘ B₁ = C₁` force it. -/
theorem OtherBound.mediator_unique (h : Hyp A₀ A₁ D₀ D₁ hat) (j' : LiG S (upTo k) Y)
    (hj : MedTo h C₀ C₁ C j') : j' = mediator h o := by
  obtain ⟨⟨hd₀, e₀⟩, ⟨_, e₁⟩, _⟩ := hj
  have hc0 : ∀ v, C₀.ctrl v = compCtrl j' (leg h) v := fun v =>
    congrFun (congrArg LiG.ctrl e₀) v
  have he0 : ∀ v, C₀.edge v = compEdge j' (leg h) v := fun v =>
    congrFun (congrArg LiG.edge e₀) v
  have hp0 : ∀ p, C₀.link p = compLink j' (leg h) p := fun p =>
    congrFun (congrArg LiG.link e₀) p
  have hp1 : ∀ p, C₁.link p = compLink j' (leg h.swap) p := fun p =>
    congrFun (congrArg LiG.link e₁) p
  have hctrl : ∀ v, j'.ctrl v = topCtrl A₁ C₀ v := by
    intro v
    cases h1 : A₁.ctrl v with
    | some c =>
      rw [topCtrl_of_some h1]
      cases h0 : A₀.ctrl v with
      | none =>
        have hl : (leg h).ctrl v = some c := (legCtrl_of_none h0).trans h1
        exact ctrl_none_of_supp (supp_false_of_fst hd₀ ((leg h).supp_of_node (ne_none_of_eq_some hl)))
      | some c₀ =>
        have e := hc0 v
        rw [compCtrl_of_none j' (leg h) (legCtrl_of_some h0 : (leg h).ctrl v = none)] at e
        rw [← e]
        exact o.bd.c₀_ctrl (ne_none_of_eq_some h0)
    | none =>
      rw [topCtrl_of_none h1, hc0 v]
      exact (compCtrl_of_none j' (leg h) (legCtrl_of_a₁ h1 : (leg h).ctrl v = none)).symm
  have hedge : ∀ v, j'.edge v = topEdge A₁ C₀ v := by
    intro v
    have e : C₀.edge v = ((A₁.edge v && !A₀.edge v) || j'.edge v) := he0 v
    show j'.edge v = (C₀.edge v && !A₁.edge v)
    cases h1 : A₁.edge v with
    | true =>
      cases h0 : A₀.edge v with
      | false =>
        have hl : (leg h).edge v = true := by
          show (A₁.edge v && !A₀.edge v) = true
          rw [h1, h0]
          rfl
        rw [edge_false_of_supp (supp_false_of_fst hd₀ ((leg h).supp_of_edge hl))]
        cases C₀.edge v <;> rfl
      | true =>
        have hc : C₀.edge v = false := o.bd.c₀_edge h0
        rw [h1, h0, hc] at e
        have hj : j'.edge v = false := by
          cases hj : j'.edge v with
          | false => rfl
          | true => rw [hj] at e; exact nomatch e
        rw [hj, hc] <;> rfl
    | false =>
      rw [h1] at e
      have e' : C₀.edge v = j'.edge v := e
      rw [← e']
      cases C₀.edge v <;> rfl
  have hlink : ∀ p, j'.link p = topLink A₁ C₀ C₁ hat p := by
    intro p
    cases p with
    | name y =>
      if hy : y < k then
        obtain ⟨x, hx⟩ := h.hat_surj ⟨y, hy⟩
        have e₂ : topLink A₁ C₀ C₁ hat (.name y) = Dval C₀ C₁ x := h.topLink_hat o.bd hx
        rw [e₂]
        cases x with
        | inl x₀ =>
          have e' : C₀.link (.name x₀) =
              (pick (hat (.inl x₀)) (D₀.link (.name x₀))).bind (liftL j') := hp0 (.name x₀)
          rw [hx] at e'
          exact e'.symm
        | inr x₁ =>
          have e' : C₁.link (.name x₁) =
              (pick (hat (.inr x₁)) (D₁.link (.name x₁))).bind (liftL j') := hp1 (.name x₁)
          rw [hx] at e'
          exact e'.symm
      else
        rw [topLink_ge hy]
        exact j'.link_name_none (decide_eq_false hy)
    | port v i =>
      cases ht : topCtrl A₁ C₀ v with
      | some c =>
        rw [topLink_port_some ht]
        obtain ⟨h1, _⟩ := topCtrl_ne_none (ne_none_of_eq_some ht)
        exact ((hp0 (.port v i)).trans (compLink_port_of_none j' (leg h)
          (legCtrl_of_a₁ h1 : (leg h).ctrl v = none) i)).symm
      | none =>
        rw [topLink_port_none ht]
        exact j'.link_port_none ((hctrl v).trans ht) i
  exact LiG.ext (funext hctrl) (funext hedge) (funext hlink)

end Props

end Univ

end Mediator

/-- **A unique mediator to every other relative bound.** -/
theorem leg_univ (h : Hyp A₀ A₁ D₀ D₁ hat) {Y : NSet} (C₀ : LiG S X₀ Y) (C₁ : LiG S X₁ Y)
    (C : LiG S Y Z) (hb : (LIG S).IsBound A₀ A₁ C₀ C₁) (hc₀ : (LIG S).Comp C C₀ D₀)
    (hc₁ : (LIG S).Comp C C₁ D₁) :
    ∃ j, MedTo h C₀ C₁ C j ∧ ∀ j', MedTo h C₀ C₁ C j' → j' = j := by
  have o : Univ.OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C := Univ.OtherBound.of hb hc₀ hc₁
  have h₁ := o.swap.comp_leg h.swap
  rw [o.mediator_swap h] at h₁
  exact ⟨mediator h o, ⟨o.comp_leg h, h₁, o.comp_top h⟩, fun j' hj => o.mediator_unique h j' hj⟩

end LinkRPO

end Bigraph.Concrete

