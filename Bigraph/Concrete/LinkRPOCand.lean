/-
  **TR-580 Lemma 17.3**: the legs `(B₀, B₁)` of Construction 8.8 are a bound for
  `(A₀, A₁)`, and `B ∘ B₀ = D₀` (and so, by `Hyp.swap` and `top_swap`,
  `B ∘ B₁ = D₁`).  Proof by cases on points, after [JM04, §17.2].
-/
import Bigraph.Concrete.LinkRPO

set_option autoImplicit false

namespace Bigraph.Concrete

namespace LinkRPO

open LiG

variable {Ctrl : Type} {S : Sig Ctrl} {W X₀ X₁ Z : NSet} {k : Nat}
  {A₀ : LiG S W X₀} {A₁ : LiG S W X₁} {D₀ : LiG S X₀ Z} {D₁ : LiG S X₁ Z}
  {hat : Nat ⊕ Nat → Option (Fin k)}

/-! ## Auxiliary lemmas

They live in `LinkRPO.Cand`, so that they cannot clash with the facts of the
other files. -/

namespace Cand

/-- An edge of `A'` is not outside the pair. -/
theorem outer_edge_false {X' : NSet} {A' : LiG S W X'} {e : Nat} (h : A'.edge e = true) :
    Outer A' (.edge e) = false := by
  show (!A'.edge e) = false
  rw [h]; rfl

section HypFacts

variable (h : Hyp A₀ A₁ D₀ D₁ hat)
include h

/-- `A₀` and `B₀` have disjoint supports. -/
theorem disj_leg : A₀.Disjoint (leg h) := by
  intro v ⟨ha, hl⟩
  have hl' : legCtrl A₀ A₁ v ≠ none ∨ legEdge A₀ A₁ v = true := supp_cases hl
  rcases supp_cases ha with h0 | e0 <;> rcases hl' with hl | hl
  · exact h0 (legCtrl_ne_none hl).1
  · have e := (and_not_true hl).1
    rw [h.bd.swap.edge₀_of_node₁ h0] at e
    exact nomatch e
  · have e := h.bd.edge₀_of_node₁ (legCtrl_ne_none hl).2
    rw [e] at e0
    exact nomatch e0
  · have e := (and_not_true hl).2
    rw [e] at e0
    exact nomatch e0

/-- **`B₀ ∘ A₀` and `B₁ ∘ A₁` agree on the points of `A₀`** (TR-580
    Lemma 17.3, the cases for `p ∈ W ⊎ P₀`). -/
theorem leg_comp_pt (p : Pt) (hp : IsPt A₀ p) :
    compLink (leg h) A₀ p = compLink (leg h.swap) A₁ p := by
  rw [compLink_pt (leg h) A₀ hp]
  have pe := h.bd.link_eq p
  rw [compLink_pt D₀ A₀ hp] at pe
  -- `p ∈ W ⊎ P₂`, a shared point
  have shared : IsPt A₁ p →
      (A₀.link p).bind (liftL (leg h)) = compLink (leg h.swap) A₁ p := by
    intro hp₁
    rw [compLink_pt (leg h.swap) A₁ hp₁]
    rw [compLink_pt D₁ A₁ hp₁] at pe
    have hs : (A₀.link p).isSome = (A₁.link p).isSome := by
      have e := congrArg Option.isSome pe
      rw [bind_liftL_isSome D₀ (fun y h' => A₀.cod_name _ y h'),
        bind_liftL_isSome D₁ (fun y h' => A₁.cod_name _ y h')] at e
      exact e
    cases e₀ : A₀.link p with
    | none =>
      cases e₁ : A₁.link p with
      | none => rfl
      | some l => rw [e₀, e₁] at hs; exact nomatch hs
    | some l₀ =>
      cases e₁ : A₁.link p with
      | none => rw [e₀, e₁] at hs; exact nomatch hs
      | some l₁ =>
        rw [e₀, e₁] at pe
        cases l₀ with
        | edge e =>
          cases l₁ with
          | edge e' => exact pe
          | name x₁ =>
            -- `A₀(p) = e ∈ E₀ − E₂`, `A₁(p) = x₁ ∉ X′₁`
            have pe' : some (Lk.edge e) = D₁.link (.name x₁) := pe
            have hi : InX A₀ A₁ D₀ D₁ (.inr x₁) = false := by
              show OuterO A₀ (D₁.link (.name x₁)) = false
              rw [← pe']
              exact outer_edge_false (A₀.cod_edge p e e₀)
            have hx : hat (.inr x₁) = none := none_of_isSome_false ((h.hat_some _).trans hi)
            show some (Lk.edge e) = pick (hat (.inr x₁)) (D₁.link (.name x₁))
            rw [hx]
            exact pe'
        | name x₀ =>
          cases l₁ with
          | edge e =>
            -- `A₁(p) = e ∈ E₁ − E₂`, `A₀(p) = x₀ ∉ X′₀`
            have pe' : D₀.link (.name x₀) = some (Lk.edge e) := pe
            have hi : InX A₀ A₁ D₀ D₁ (.inl x₀) = false := by
              show OuterO A₁ (D₀.link (.name x₀)) = false
              rw [pe']
              exact outer_edge_false (A₁.cod_edge p e e₁)
            have hx : hat (.inl x₀) = none := none_of_isSome_false ((h.hat_some _).trans hi)
            show pick (hat (.inl x₀)) (D₀.link (.name x₀)) = some (Lk.edge e)
            rw [hx]
            exact pe'
          | name x₁ =>
            -- `A₀(p) = x₀`, `A₁(p) = x₁`: `⟨0, x₀⟩ ≅ ⟨1, x₁⟩`
            have pe' : D₀.link (.name x₀) = D₁.link (.name x₁) := pe
            show pick (hat (.inl x₀)) (D₀.link (.name x₀)) =
              pick (hat (.inr x₁)) (D₁.link (.name x₁))
            rw [h.hat_gen (.inl x₀) (.inr x₁) ⟨p, e₀, e₁⟩, pe']
  cases p with
  | name w => exact shared (isPt_name A₁ w)
  | port v i =>
    cases h1 : A₁.ctrl v with
    | some c₁ => exact shared (isPt_port (ne_none_of_eq_some h1) i)
    | none =>
      -- `p ∈ P₀ − P₂`
      have h0 := hp v i rfl
      rw [compLink_port_of_none (leg h.swap) A₁ h1]
      rw [compLink_port_of_none D₁ A₁ h1] at pe
      cases hc0 : A₀.ctrl v with
      | none => exact absurd hc0 h0
      | some c₀ =>
        have hl : legCtrl A₁ A₀ v = some c₀ := (legCtrl_of_none h1).trans hc0
        show _ = legLink A₁ A₀ D₁ (fun x => hat x.swap) (.port v i)
        rw [legLink_port_some hl]
        cases e₀ : A₀.link (.port v i) with
        | none =>
          rw [e₀] at pe
          rw [portHat_unlinked e₀]
          exact pe
        | some l =>
          rw [e₀] at pe
          cases l with
          | edge e =>
            rw [portHat_edge e₀]
            exact pe
          | name x₀ =>
            rw [portHat_name e₀]
            have pe' : D₀.link (.name x₀) = D₁.link (.port v i) := pe
            show pick (hat (.inl x₀)) (D₀.link (.name x₀)) =
              pick (hat (.inl x₀)) (D₁.link (.port v i))
            rw [pe']

/-- **`B ∘ B₀ = D₀` on links** (TR-580 Lemma 17.3, second part). -/
theorem link_top_leg (p : Pt) : D₀.link p = compLink (top h) (leg h) p := by
  cases p with
  | name x =>
    show D₀.link (.name x) = (pick (hat (.inl x)) (D₀.link (.name x))).bind (liftL (top h))
    cases hx : hat (.inl x) with
    | some y => exact (h.topLink_hat h.bd hx).symm
    | none =>
      exact (bind_of_edge (top h)
        (fun l hl => (h.kept_name hx l hl).imp fun _ he => he.1)).symm
  | port v i =>
    cases hl : legCtrl A₀ A₁ v with
    | some c =>
      obtain ⟨h0, h1⟩ := legCtrl_ne_none (ne_none_of_eq_some hl)
      rw [compLink_port_of_some (top h) (leg h) hl]
      rw [show (leg h).link (.port v i) = pick (portHat A₁ hat v i) (D₀.link (.port v i)) from
        legLink_port_some hl i]
      cases hq : portHat A₁ hat v i with
      | some y =>
        obtain ⟨x₁, ha, hx₁⟩ := portHat_some hq
        have e₁ := h.bd.link_v₁ h0 h1 i
        rw [ha] at e₁
        exact e₁.trans (h.topLink_hat h.bd hx₁).symm
      | none =>
        exact (bind_of_edge (top h)
          (fun l hl' => (h.kept_port h0 h1 hq l hl').imp fun _ he => he.1)).symm
    | none =>
      rw [compLink_port_of_none (top h) (leg h) hl]
      show D₀.link (.port v i) = topLink A₁ D₀ D₁ hat (.port v i)
      cases ht : topCtrl A₁ D₀ v with
      | some c => rw [topLink_port_some ht]
      | none =>
        rw [topLink_port_none ht]
        exact D₀.link_port_none (h.bd.c₀_none hl ht) i

end HypFacts

end Cand

/-! ## Lemma 17.3 -/

/-- **`(B₀, B₁)` is a bound for `(A₀, A₁)`**: `B₀ ∘ A₀ = B₁ ∘ A₁`. -/
theorem leg_bound (h : Hyp A₀ A₁ D₀ D₁ hat) : (LIG S).IsBound A₀ A₁ (leg h) (leg h.swap) := by
  have d0 := Cand.disj_leg h
  have d1 := Cand.disj_leg h.swap
  refine ⟨(leg h).comp A₀ d0, ⟨d0, rfl⟩, ⟨d1, ?_⟩⟩
  apply LiG.ext
  · funext v
    show compCtrl (leg h) A₀ v = compCtrl (leg h.swap) A₁ v
    cases h0 : A₀.ctrl v with
    | some c₀ =>
      rw [compCtrl_of_some _ _ h0]
      cases h1 : A₁.ctrl v with
      | some c₁ => rw [compCtrl_of_some _ _ h1, h.bd.ctrl_shared h0 h1]
      | none =>
        rw [compCtrl_of_none _ _ h1]
        exact ((legCtrl_of_none h1).trans h0).symm
    | none =>
      rw [compCtrl_of_none _ _ h0]
      cases h1 : A₁.ctrl v with
      | some c₁ =>
        rw [compCtrl_of_some _ _ h1]
        exact (legCtrl_of_none h0).trans h1
      | none =>
        rw [compCtrl_of_none _ _ h1]
        exact ((legCtrl_of_none h0).trans h1).trans ((legCtrl_of_none h1).trans h0).symm
  · funext v
    show (A₀.edge v || (A₁.edge v && !A₀.edge v)) = (A₁.edge v || (A₀.edge v && !A₁.edge v))
    cases A₀.edge v <;> cases A₁.edge v <;> rfl
  · funext p
    show compLink (leg h) A₀ p = compLink (leg h.swap) A₁ p
    cases p with
    | name w => exact Cand.leg_comp_pt h (.name w) (isPt_name A₀ w)
    | port v i =>
      cases h0 : A₀.ctrl v with
      | some c₀ => exact Cand.leg_comp_pt h (.port v i) (isPt_port (ne_none_of_eq_some h0) i)
      | none =>
        cases h1 : A₁.ctrl v with
        | some c₁ =>
          have e := Cand.leg_comp_pt h.swap (.port v i) (isPt_port (ne_none_of_eq_some h1) i)
          rw [leg_swap_swap h] at e
          exact e.symm
        | none =>
          rw [compLink_port_of_none (leg h) A₀ h0, compLink_port_of_none (leg h.swap) A₁ h1]
          show legLink A₀ A₁ D₀ hat (.port v i) = legLink A₁ A₀ D₁ (fun x => hat x.swap) (.port v i)
          rw [legLink_port_none ((legCtrl_of_none h0).trans h1),
            legLink_port_none ((legCtrl_of_none h1).trans h0)]

/-- **`B ∘ B₀ = D₀`.** -/
theorem top_leg (h : Hyp A₀ A₁ D₀ D₁ hat) : (LIG S).Comp (top h) (leg h) D₀ := by
  have hd : (leg h).Disjoint (top h) :=
    fun v ⟨hl, ht⟩ => h.bd.leg_top_disj (supp_cases hl) (supp_cases ht)
  refine ⟨hd, ?_⟩
  apply LiG.ext
  · funext v
    exact h.bd.ctrl_leg_top (leg h) (top h) rfl rfl v
  · funext v
    exact h.bd.edge_leg_top (leg h) (top h) rfl rfl v
  · funext p
    exact Cand.link_top_leg h p

end LinkRPO

end Bigraph.Concrete

