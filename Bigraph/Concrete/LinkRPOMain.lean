/-
  **Theorem 8.9: RPOs in link graphs** ([JM04, §8,
  §17.2]).  Whenever a pair of concrete link graphs has a bound, it has
  an RPO relative to that bound: Construction 8.8
  (`Bigraph/Concrete/LinkRPO.lean`), with the shared interface `X̂` numbered
  by `classes` (`Bigraph/Concrete/Classes.lean`).

  Also the node and edge sets of the candidate, in the form needed to pair
  it with the place-graph RPO of `PlaceRPO.cand` (TR-580: `B₀` has the nodes
  `V₁ − V₂` and the edges `E₁ − E₂`, `B₁` has `V₀ − V₂` and `E₀ − E₂`, `B`
  has `V₃` and `E₃`).
-/
import Bigraph.Concrete.LinkRPOCand
import Bigraph.Concrete.LinkRPOUniv

set_option autoImplicit false

namespace Bigraph.Concrete

namespace LinkRPO

open LiG

variable {Ctrl : Type} {S : Sig Ctrl} {W X₀ X₁ Z : NSet} {k : Nat}
  {A₀ : LiG S W X₀} {A₁ : LiG S W X₁} {D₀ : LiG S X₀ Z} {D₁ : LiG S X₁ Z}
  {hat : Nat ⊕ Nat → Option (Fin k)}

/-- **The candidate** `(B₀, B₁, B)` of Construction 8.8. -/
def cand (h : Hyp A₀ A₁ D₀ D₁ hat) : (LIG S).RelBound A₀ A₁ D₀ D₁ where
  obj := upTo k
  h₀ := leg h
  h₁ := leg h.swap
  h := top h
  bound := leg_bound h
  c₀ := top_leg h
  c₁ := by
    have := top_leg h.swap
    rw [top_swap h] at this
    exact this

/-- **The candidate is an RPO.** -/
theorem cand_rpo (h : Hyp A₀ A₁ D₀ D₁ hat) : (LIG S).IsRPO (cand h) := by
  intro K
  obtain ⟨j, hj, hu⟩ := leg_univ h K.h₀ K.h₁ K.h K.bound K.c₀ K.c₁
  exact ⟨j, hj, fun j' hj' => hu j' hj'⟩

/-! ## The nodes and edges of the candidate -/

/-- `B₀` has the nodes `V₁ − V₂`, with the controls of `A₁`. -/
theorem cand_ctrl₀ (h : Hyp A₀ A₁ D₀ D₁ hat) (v : Nat) :
    (cand h).h₀.ctrl v = match A₀.ctrl v with | some _ => none | none => A₁.ctrl v :=
  rfl

/-- `B₁` has the nodes `V₀ − V₂`, with the controls of `A₀`. -/
theorem cand_ctrl₁ (h : Hyp A₀ A₁ D₀ D₁ hat) (v : Nat) :
    (cand h).h₁.ctrl v = match A₁.ctrl v with | some _ => none | none => A₀.ctrl v :=
  rfl

/-- `B` has the nodes `V₃`, with the controls of `D₀`. -/
theorem cand_ctrl (h : Hyp A₀ A₁ D₀ D₁ hat) (v : Nat) :
    (cand h).h.ctrl v = match A₁.ctrl v with | some _ => none | none => D₀.ctrl v :=
  rfl

/-- `B₀` has the edges `E₁ − E₂`. -/
theorem cand_edge₀ (h : Hyp A₀ A₁ D₀ D₁ hat) (v : Nat) :
    (cand h).h₀.edge v = (A₁.edge v && !A₀.edge v) :=
  rfl

/-- `B₁` has the edges `E₀ − E₂`. -/
theorem cand_edge₁ (h : Hyp A₀ A₁ D₀ D₁ hat) (v : Nat) :
    (cand h).h₁.edge v = (A₀.edge v && !A₁.edge v) :=
  rfl

/-- `B` has the edges `E₃`: those of `D₀` that are not edges of `A₁`. -/
theorem cand_edge (h : Hyp A₀ A₁ D₀ D₁ hat) (v : Nat) :
    (cand h).h.edge v = (D₀.edge v && !A₁.edge v) :=
  rfl

/-! ## Numbering the classes -/

/-- A subtype of the members of a list without repeats, picked out by a
    test, is finite. -/
def finSub {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (P : α → Bool)
    (hc : ∀ x, P x = true → x ∈ l) : Finite {x // P x = true} where
  elems := l.filterMap fun x => if h : P x = true then some ⟨x, h⟩ else none
  complete := by
    intro x
    refine List.mem_filterMap.mpr ⟨x.val, hc x.val x.property, ?_⟩
    rw [dif_pos x.property]
  nodup := by
    have key : ∀ (x : α) (y : {x // P x = true}),
        (if h : P x = true then some ⟨x, h⟩ else none) = some y → y.val = x := by
      intro x y hx
      if h : P x = true then
        rw [dif_pos h] at hx
        cases hx
        rfl
      else
        rw [dif_neg h] at hx
        cases hx
    exact List.Pairwise.filterMap _
      (fun x x' hne y hy y' hy' heq => hne ((key x y hy).symm.trans
        ((congrArg Subtype.val heq).trans (key x' y' hy')))) hl
  decEq := fun x y => decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

/-- The ports of `v`, a node with the control `c` (none for a non-node). -/
def portsAt (S : Sig Ctrl) (c : Option Ctrl) (v : Nat) : List Pt :=
  match c with
  | some c => (List.range (S.ar c)).map (Pt.port v)
  | none => []

/-- The points of `A₀`: the names below the bound of `W`, and the ports. -/
def pts (A₀ : LiG S W X₀) : List Pt :=
  (List.range W.bound).map Pt.name ++ (List.range A₀.bound).flatMap (fun v => portsAt S (A₀.ctrl v) v)

/-- Every linked point of `A₀` is listed. -/
theorem mem_pts (A₀ : LiG S W X₀) {p : Pt} (h : A₀.link p ≠ none) : p ∈ pts A₀ := by
  cases p with
  | name w =>
    have hw : W.mem w = true := by
      rw [← A₀.dom_name w]
      exact Option.isSome_iff_ne_none.mpr h
    exact List.mem_append_left _ (List.mem_map.mpr ⟨w, List.mem_range.mpr (lt_bound hw), rfl⟩)
  | port v i =>
    have hp : portB S A₀.ctrl v i = true := by
      rw [← A₀.dom_port v i]
      exact Option.isSome_iff_ne_none.mpr h
    unfold portB at hp
    cases hc : A₀.ctrl v with
    | none => rw [hc] at hp; exact nomatch hp
    | some c =>
      rw [hc] at hp
      have hi : i < S.ar c := of_decide_eq_true hp
      have hv : v < A₀.bound := Nat.lt_of_not_le fun hle => by
        have e := A₀.bound_spec v hle
        rw [hc] at e
        exact nomatch e
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩)
      show Pt.port v i ∈ portsAt S (A₀.ctrl v) v
      rw [hc]
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- The generating pairs, decided. -/
def genB (A₀ : LiG S W X₀) (A₁ : LiG S W X₁) : Nat ⊕ Nat → Nat ⊕ Nat → Bool
  | .inl x₀, .inr x₁ => (pts A₀).any fun p =>
      decide (A₀.link p = some (.name x₀)) && decide (A₁.link p = some (.name x₁))
  | _, _ => false

/-- `genB` decides `Gen`: every point linked by `A₀` is among `pts A₀`. -/
theorem genB_iff (A₀ : LiG S W X₀) (A₁ : LiG S W X₁) :
    ∀ x y, genB A₀ A₁ x y = true ↔ Gen A₀ A₁ x y
  | .inl x₀, .inr x₁ => by
    show (pts A₀).any _ = true ↔ ∃ p, _ ∧ _
    rw [List.any_eq_true]
    constructor
    · intro ⟨p, _, hp⟩
      obtain ⟨h₀, h₁⟩ := band_true.mp hp
      exact ⟨p, of_decide_eq_true h₀, of_decide_eq_true h₁⟩
    · intro ⟨p, h₀, h₁⟩
      exact ⟨p, mem_pts A₀ (ne_none_of_eq_some h₀),
        band_true.mpr ⟨decide_eq_true h₀, decide_eq_true h₁⟩⟩
  | .inl _, .inl _ => ⟨fun h => (by cases h), fun h => False.elim h⟩
  | .inr _, .inl _ => ⟨fun h => (by cases h), fun h => False.elim h⟩
  | .inr _, .inr _ => ⟨fun h => (by cases h), fun h => False.elim h⟩

/-- An equivalence carried along a map. -/
theorem eqv_map {U V : Type} {R : U → U → Prop} {R' : V → V → Prop} (f : U → V)
    (hR : ∀ a b, R a b → R' (f a) (f b)) {x y : U} (e : Eqv R x y) : Eqv R' (f x) (f y) := by
  induction e with
  | rel h => exact .rel (hR _ _ h)
  | refl x => exact .refl (f x)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- A name of `X′₀ + X′₁` is a candidate. -/
theorem mem_cands_of_inX {x : Nat ⊕ Nat} (hx : InX A₀ A₁ D₀ D₁ x = true) :
    x ∈ cands X₀ X₁ := by
  cases x with
  | inl x₀ =>
    have hi : OuterO A₁ (D₀.link (.name x₀)) = true := hx
    exact mem_cands_inl (by
      rw [← D₀.dom_name x₀]
      exact Option.isSome_iff_ne_none.mpr (outerO_ne_none hi))
  | inr x₁ =>
    have hi : OuterO A₀ (D₁.link (.name x₁)) = true := hx
    exact mem_cands_inr (by
      rw [← D₁.dom_name x₁]
      exact Option.isSome_iff_ne_none.mpr (outerO_ne_none hi))

/-- **The names of a shared point lie in `X′₀ + X′₁`**: their common link in
    the bound is an outer name or an edge outside the pair. -/
theorem gen_inX (b : BoundAt A₀ A₁ D₀ D₁) :
    ∀ x y, Gen A₀ A₁ x y → InX A₀ A₁ D₀ D₁ x = true ∧ InX A₀ A₁ D₀ D₁ y = true
  | .inl x₀, .inr x₁, ⟨p, e₀, e₁⟩ => by
    have e' : D₀.link (.name x₀) = D₁.link (.name x₁) :=
      b.dval_gen (.inl x₀) (.inr x₁) ⟨p, e₀, e₁⟩
    show OuterO A₁ (D₀.link (.name x₀)) = true ∧ OuterO A₀ (D₁.link (.name x₁)) = true
    have hm : X₀.mem x₀ = true := A₀.cod_name p x₀ e₀
    cases hd : D₀.link (.name x₀) with
    | none =>
      have e := D₀.dom_name x₀
      rw [hd, hm] at e
      exact nomatch e
    | some l =>
      rw [← e', hd]
      cases l with
      | name z => exact ⟨rfl, rfl⟩
      | edge e =>
        have hD0 : D₀.edge e = true := D₀.cod_edge _ e hd
        have hD1 : D₁.edge e = true := D₁.cod_edge _ e (e'.symm.trans hd)
        exact ⟨outer_edge_of (b.swap.a₀_edge hD1), outer_edge_of (b.a₀_edge hD0)⟩
  | .inl _, .inl _, g => False.elim g
  | .inr _, .inl _, g => False.elim g
  | .inr _, .inr _, g => False.elim g

section Computed

variable (A₀ A₁ D₀ D₁)

/-- The classes of `≅` on `X′₀ + X′₁`, numbered by `classesOf`. -/
def boundCl :=
  classesOf (finSub (cands X₀ X₁) (cands_nodup X₀ X₁) (InX A₀ A₁ D₀ D₁)
    (fun _ hx => mem_cands_of_inX hx)) (fun a b => genB A₀ A₁ a.1 b.1)

/-- The number of new names: the classes of `≅`. -/
def boundK : Nat := (boundCl A₀ A₁ D₀ D₁).1.1

/-- **The numbering `hat` of Construction 8.8, computed**: a shared point
    goes to its class, anything else to `none`. -/
def boundHat (x : Nat ⊕ Nat) : Option (Fin (boundK A₀ A₁ D₀ D₁)) :=
  if h : InX A₀ A₁ D₀ D₁ x = true then some ((boundCl A₀ A₁ D₀ D₁).1.2 ⟨x, h⟩) else none

variable {A₀ A₁ D₀ D₁}

/-- **A bound gives the hypotheses of Construction 8.8** for the computed
    numbering `boundHat`. -/
theorem boundHyp (hD : (LIG S).IsBound A₀ A₁ D₀ D₁) :
    Hyp A₀ A₁ D₀ D₁ (boundHat A₀ A₁ D₀ D₁) := by
  have bd := BoundAt.of_isBound hD
  let P := InX A₀ A₁ D₀ D₁
  let c := (boundCl A₀ A₁ D₀ D₁).1.2
  have hsurj := (boundCl A₀ A₁ D₀ D₁).2.1
  have hker := (boundCl A₀ A₁ D₀ D₁).2.2
  have hat_pos : ∀ x (h : P x = true), boundHat A₀ A₁ D₀ D₁ x = some (c ⟨x, h⟩) :=
    fun x h => dif_pos h
  have hat_neg : ∀ x, ¬ P x = true → boundHat A₀ A₁ D₀ D₁ x = none := fun x h => dif_neg h
  have hat_P : ∀ x y, boundHat A₀ A₁ D₀ D₁ x = some y → P x = true := by
    intro x y hx
    cases hP : P x with
    | true => rfl
    | false => rw [hat_neg x (by rw [hP]; exact Bool.false_ne_true)] at hx; cases hx
  refine ⟨bd, ?_, ?_, ?_, ?_⟩
  · intro x
    cases hP : P x with
    | true => rw [hat_pos x hP]; exact hP.symm
    | false => rw [hat_neg x (by rw [hP]; exact Bool.false_ne_true)]; exact hP.symm
  · intro x y hg
    obtain ⟨hx, hy⟩ := gen_inX bd x y hg
    rw [hat_pos x hx, hat_pos y hy]
    exact congrArg some ((hker ⟨x, hx⟩ ⟨y, hy⟩).mpr (.rel ((genB_iff A₀ A₁ x y).mpr hg)))
  · intro x x' y hx hx'
    have hPx := hat_P x y hx
    have hPx' := hat_P x' y hx'
    rw [hat_pos x hPx] at hx
    rw [hat_pos x' hPx'] at hx'
    have e : c ⟨x, hPx⟩ = c ⟨x', hPx'⟩ := Option.some.inj (hx.trans hx'.symm)
    exact eqv_map Subtype.val (fun a b hab => (genB_iff A₀ A₁ a.1 b.1).mp hab)
      ((hker ⟨x, hPx⟩ ⟨x', hPx'⟩).mp e)
  · intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x.1, (hat_pos x.1 x.2).trans (congrArg some hx)⟩

/-- **A bound gives the hypotheses of Construction 8.8**: the classes of
    `≅` numbered by `classes` (`boundHyp`, as an `∃`). -/
theorem hyp_of_bound (hD : (LIG S).IsBound A₀ A₁ D₀ D₁) :
    ∃ (k : Nat) (hat : Nat ⊕ Nat → Option (Fin k)), Hyp A₀ A₁ D₀ D₁ hat :=
  ⟨_, _, boundHyp hD⟩

end Computed

end LinkRPO

/-- **TR-580 Theorem 8.9 (RPOs in link graphs)**: whenever a pair of
    concrete link graphs has a bound, it has an RPO relative to that bound,
    and Construction 8.8 builds one. -/
theorem lig_rpo {Ctrl : Type} {S : Sig Ctrl} {W X₀ X₁ Z : NSet} (A₀ : LiG S W X₀)
    (A₁ : LiG S W X₁) (D₀ : LiG S X₀ Z) (D₁ : LiG S X₁ Z) (hD : (LIG S).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (LIG S).RelBound A₀ A₁ D₀ D₁, (LIG S).IsRPO b := by
  obtain ⟨_, _, h⟩ := LinkRPO.hyp_of_bound hD
  exact ⟨LinkRPO.cand h, LinkRPO.cand_rpo h⟩

end Bigraph.Concrete

