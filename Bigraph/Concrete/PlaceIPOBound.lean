/-
  **Construction 7.11 is sound: `(C₀, C₁)` is a bound for `(A₀, A₁)`** (TR-580 §7:
  the paragraph after Construction 7.11 asserts that consistency
  guarantees this and the equation `C₀ ◦ A₀ = C₁ ◦ A₁`, without giving a
  proof).  By cases on the places of `A₀`, after the proof of Lemma 17.2
  ([JM04, §17.1]), with CP0–CP2 where that proof used the bound.
-/
import Bigraph.Concrete.PlaceIPO

set_option autoImplicit false

namespace Bigraph.Concrete

namespace PlaceIPO

open PlG
open PlaceRPO (Gen legCtrl ne_none_of_eq_some)

variable {Ctrl : Type} {S : Sig Ctrl} {ℓ m₀ m₁ n : Nat}
  {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {η₀ : Fin m₀ → Option Nat}
  {η₁ : Fin m₁ → Option Nat} {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)}

/-- The class of `x` as a parent: `.inr y` for `hat x = some y`. -/
def cls (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)) (x : Fin m₀ ⊕ Fin m₁) : Nat ⊕ Fin n :=
  match hat x with
  | some y => .inr y
  | none => .inl 0

/-- `C₀` on a root of `k′₀`: its class. -/
theorem consRoot_cls {r : Fin m₀} (h : η₀ r = none) (ha : across A₀ A₁ r = none) :
    consRoot A₀ A₁ η₀ hat r = cls hat (.inl r) := by
  unfold consRoot
  rw [h, ha]
  rfl

/-- `C₀` on a root reads `hat` pointwise. -/
theorem consRoot_congr {hat' : Fin m₀ ⊕ Fin m₁ → Option (Fin n)} (e : ∀ x, hat' x = hat x)
    (r : Fin m₀) : consRoot A₀ A₁ η₀ hat' r = consRoot A₀ A₁ η₀ hat r := by
  unfold consRoot
  rw [e (.inl r)]

/-- `C₀` reads `hat` pointwise. -/
theorem consPrnt_congr {hat' : Fin m₀ ⊕ Fin m₁ → Option (Fin n)} (e : ∀ x, hat' x = hat x) :
    consPrnt A₀ A₁ η₀ hat' = consPrnt A₀ A₁ η₀ hat := by
  funext w
  cases w with
  | inl r => exact consRoot_congr e r
  | inr v =>
      cases hl : legCtrl A₀ A₁ v with
      | none => rw [consPrnt_junk hl, consPrnt_junk hl]
      | some c =>
          rw [consPrnt_node hl, consPrnt_node hl]
          unfold consNode
          cases A₁.prnt (.inr v) with
          | inl u => rfl
          | inr r =>
              show cls hat' (.inr r) = cls hat (.inr r)
              unfold cls
              rw [e]

/-- Taking the pair the other way round twice gives back `C₀`. -/
theorem consLeg_swap_swap (d : Data A₀ A₁ η₀ η₁ hat) : consLeg d.swap.swap = consLeg d :=
  PlG.ext rfl (consPrnt_congr fun x => congrArg hat (Sum.swap_swap x))

section Facts

variable (d : Data A₀ A₁ η₀ η₁ hat)
include d

/-- A shared place with a node parent `u ∈ V₀` in `A₀` and a root parent `r`
    in `A₁`: `C₁(r) = u` (CP1 and CP2). -/
theorem Data.root_across {w : Fin ℓ ⊕ Nat} {u : Nat} {r : Fin m₁} (hs : Shared A₀ A₁ w)
    (h₀ : A₀.prnt w = .inl u) (h₁ : A₁.prnt w = .inr r) :
    consRoot A₁ A₀ η₁ (fun x => hat x.swap) r = .inl u := by
  obtain ⟨u', hu'⟩ := across_isSome hs.swap h₁ h₀
  rw [consRoot_across (d.swap.eta_none h₁) hu']
  obtain ⟨w', _, h₁', h₀'⟩ := across_some hu'
  cases hA : A₁.ctrl u with
  | some c =>
      have := (d.con.cp1 w u hs.place₀ h₀ (ne_none_of_eq_some hA)).2
      rw [h₁] at this
      exact nomatch this
  | none =>
      obtain ⟨r', hr', hall⟩ := d.con.cp2 w u hs h₀ hA
      rw [h₁] at hr'
      cases hr'
      have := (hall w' h₁').2
      rw [h₀'] at this
      exact congrArg Sum.inl (Sum.inl.inj this)

/-- The roots of a shared place are in `k′`: `across A₀ A₁ r₀ = none` when
    `A₀(w) = r₀` and `A₁(w) = r₁` (CP1 and CP2). -/
theorem Data.across_none_of_gen {w : Fin ℓ ⊕ Nat} {r₀ : Fin m₀} {r₁ : Fin m₁}
    (h₀ : A₀.prnt w = .inr r₀) (h₁ : A₁.prnt w = .inr r₁) :
    across A₀ A₁ r₀ = none := by
  refine (across_none_iff A₀ A₁ r₀).mpr fun w' u hs' h₀' h₁' => ?_
  cases hA : A₀.ctrl u with
  | some c =>
      have := (d.con.cp1' w' u hs'.place₁ h₁' (ne_none_of_eq_some hA)).2
      rw [h₀'] at this
      exact nomatch this
  | none =>
      obtain ⟨r, hr, hall⟩ := d.con.cp2' w' u hs'.swap h₁' hA
      rw [h₀'] at hr
      cases hr
      have := (hall w h₀).2
      rw [h₁] at this
      exact nomatch this

/-- **`C₀ ∘ A₀` and `C₁ ∘ A₁` agree on the places of `A₀`.** -/
theorem Data.comp_place (w : Fin ℓ ⊕ Nat) (hw : IsPlace A₀ w) :
    compPrnt (consLeg d) A₀ w = compPrnt (consLeg d.swap) A₁ w := by
  rw [compPrnt_place _ _ hw]
  -- `w ∈ ℓ ⊎ V₂`, a shared place
  have shared : Shared A₀ A₁ w → lift (consLeg d) (A₀.prnt w) = compPrnt (consLeg d.swap) A₁ w := by
    intro hs
    rw [compPrnt_place _ _ hs.place₁]
    cases e0 : A₀.prnt w with
    | inl u₀ =>
        cases e1 : A₁.prnt w with
        | inl u₁ =>
            show (Sum.inl u₀ : Nat ⊕ Fin n) = .inl u₁
            cases hA : A₁.ctrl u₀ with
            | some c =>
                have := (d.con.cp1 w u₀ hs.place₀ e0 (ne_none_of_eq_some hA)).2
                rw [e1] at this
                exact congrArg Sum.inl (Sum.inl.inj this).symm
            | none =>
                obtain ⟨r, hr, _⟩ := d.con.cp2 w u₀ hs e0 hA
                rw [e1] at hr
                exact nomatch hr
        | inr r₁ =>
            show (Sum.inl u₀ : Nat ⊕ Fin n) = consRoot A₁ A₀ η₁ (fun x => hat x.swap) r₁
            exact (d.root_across hs e0 e1).symm
    | inr r₀ =>
        cases e1 : A₁.prnt w with
        | inl u₁ =>
            show consRoot A₀ A₁ η₀ hat r₀ = .inl u₁
            have := d.swap.root_across hs.swap e1 e0
            rw [consRoot_congr (fun x => congrArg hat (Sum.swap_swap x))] at this
            exact this
        | inr r₁ =>
            show consRoot A₀ A₁ η₀ hat r₀ = consRoot A₁ A₀ η₁ (fun x => hat x.swap) r₁
            rw [consRoot_cls (d.eta_none e0) (d.across_none_of_gen e0 e1),
              consRoot_cls (d.swap.eta_none e1) (d.swap.across_none_of_gen e1 e0)]
            show cls hat (.inl r₀) = cls hat (.inr r₁)
            unfold cls
            rw [d.hat_gen (.inl r₀) (.inr r₁) ⟨w, hs, e0, e1⟩]
  cases w with
  | inl s => exact shared (fun _ h => nomatch h)
  | inr v =>
      cases h1 : A₁.ctrl v with
      | some c₁ =>
          exact shared (fun v' hv' => by
            cases hv'
            exact ⟨hw v rfl, ne_none_of_eq_some h1⟩)
      | none =>
          -- `v ∈ V₀ − V₂`
          cases h0 : A₀.ctrl v with
          | none => exact absurd h0 (hw v rfl)
          | some c₀ =>
              rw [compPrnt_of_none _ _ h1]
              show _ = consPrnt A₁ A₀ η₁ (fun x => hat x.swap) (.inr v)
              rw [consPrnt_node ((PlaceRPO.legCtrl_off_A₀ h1).trans h0)]
              cases e0 : A₀.prnt (.inr v) with
              | inl u =>
                  rw [consNode_node e0]
                  rfl
              | inr r =>
                  have hη := d.eta_none e0
                  have ha := d.swap.across_none_of_child h1 e0
                  obtain ⟨y, hy⟩ := d.hat_of_inK ((inK_inl_iff r).mpr ⟨hη, ha⟩)
                  rw [consNode_root (hat := fun x => hat x.swap) e0 hy]
                  exact consRoot_hat hη ha hy

end Facts

/-- **Construction 7.11 yields a bound**: `C₀ ∘ A₀ = C₁ ∘ A₁`, both defined. -/
theorem cons_bound (d : Data A₀ A₁ η₀ η₁ hat) :
    (PLG S).IsBound A₀ A₁ (cons d).1 (cons d).2 := by
  have d0 : A₀.Disjoint (consLeg d) := by
    intro v ⟨hv, hl⟩
    cases h0 : A₀.ctrl v with
    | none => exact hv h0
    | some c => exact hl (PlaceRPO.Cand.legCtrl_of_some h0)
  have d1 : A₁.Disjoint (consLeg d.swap) := by
    intro v ⟨hv, hl⟩
    cases h1 : A₁.ctrl v with
    | none => exact hv h1
    | some c => exact hl (PlaceRPO.Cand.legCtrl_of_some h1)
  refine ⟨(consLeg d).comp A₀ d0, ⟨d0, rfl⟩, ⟨d1, ?_⟩⟩
  apply PlG.ext
  · funext v
    show compCtrl (consLeg d) A₀ v = compCtrl (consLeg d.swap) A₁ v
    cases h0 : A₀.ctrl v with
    | some c₀ =>
      rw [PlG.compCtrl_of_some _ _ h0]
      cases h1 : A₁.ctrl v with
      | some c₁ => rw [PlG.compCtrl_of_some _ _ h1, d.con.cp0 v c₀ c₁ h0 h1]
      | none =>
        rw [PlG.compCtrl_of_none _ _ h1]
        exact ((PlaceRPO.Cand.legCtrl_of_none h1).trans h0).symm
    | none =>
      rw [PlG.compCtrl_of_none _ _ h0]
      cases h1 : A₁.ctrl v with
      | some c₁ =>
        rw [PlG.compCtrl_of_some _ _ h1]
        exact (PlaceRPO.Cand.legCtrl_of_none h0).trans h1
      | none =>
        rw [PlG.compCtrl_of_none _ _ h1]
        exact ((PlaceRPO.Cand.legCtrl_of_none h0).trans h1).trans
          ((PlaceRPO.Cand.legCtrl_of_none h1).trans h0).symm
  · funext w
    show compPrnt (consLeg d) A₀ w = compPrnt (consLeg d.swap) A₁ w
    cases w with
    | inl s => exact d.comp_place (.inl s) (fun _ h' => nomatch h')
    | inr v =>
      cases h0 : A₀.ctrl v with
      | some c₀ =>
        exact d.comp_place (.inr v) (fun v' hv' => by cases hv'; exact ne_none_of_eq_some h0)
      | none =>
        cases h1 : A₁.ctrl v with
        | some c₁ =>
          have e := d.swap.comp_place (.inr v) (fun v' hv' => by cases hv'; exact ne_none_of_eq_some h1)
          rw [consLeg_swap_swap d] at e
          exact e.symm
        | none =>
          rw [PlG.compPrnt_of_none _ _ h0, PlG.compPrnt_of_none _ _ h1]
          show consPrnt A₀ A₁ η₀ hat (.inr v) = consPrnt A₁ A₀ η₁ (fun x => hat x.swap) (.inr v)
          rw [consPrnt_junk ((PlaceRPO.Cand.legCtrl_of_none h0).trans h1),
            consPrnt_junk ((PlaceRPO.Cand.legCtrl_of_none h1).trans h0)]

end PlaceIPO

end Bigraph.Concrete

