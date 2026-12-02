/-
  **IPOs in place graphs: consistency and Construction 7.11** (TR-580
  Def 7.9, Prop 7.10, Construction 7.11;
  §7).

  For a pair `Aᵢ : ℓ → mᵢ` write `Vᵢ` for the nodes of `Aᵢ` and `V₂ = V₀ ∩ V₁`.
  A *shared place* is a site or a node of `V₂` (`Shared`).

  * `Consistent` is Def 7.9 (CP0–CP2), and `consistent_of_bound` is
    Prop 7.10: a pair with a bound is consistent.
  * Construction 7.11 is `consLeg`/`cons`.  Its data (`Data`) are the
    elisions `ηᵢ : mᵢ → Option Nat` (`ηᵢ r = some u` says `r ∈ ℓᵢ` and
    `ηᵢ(r) = u`; so `ℓᵢ` is the domain of `ηᵢ`) and a numbering
    `hat : m₀ + m₁ → Option (Fin n)` of the classes of `≃` on `k′₀ + k′₁`,
    with the properties `PlaceRPO.Hyp` asks of the numbering of `m̂`.

  **A correction to the source.**  TR-580 prints
  `k′ᵢ ≝ {r ∈ kᵢ | ∀v ∈ V₂. Aᵢ(v) = r ⇒ Aı(v) ∈ mı}`, quantifying over the
  shared NODES only.  Read so, Construction 7.11 is unsound when `(A₀, A₁)` has
  sites: `PlaceIPOCounter.lean` gives a consistent pair (`A₀ = id₁`, `A₁` one
  node `u` holding the site) where the printed `k′₀` contains the root `r₀`,
  so `C₀(r₀)` is a root of `n`, whereas every bound sends `r₀` to `u`
  (`Counter.bound_root` in `PlaceIPOCounter.lean`); the printed pair is not
  even a bound.
  Here `k′ᵢ` quantifies over the shared PLACES `ℓ ⊎ V₂`, as the clause
  `C₀(r) ≝ A₁(v) … for v ∈ h ⊎ V₂ with A₀(v) = r` of the same construction
  does (`InK`).
-/
import Bigraph.Concrete.PlaceRPOMain
import Bigraph.Concrete.Paste

set_option autoImplicit false

namespace Bigraph.Concrete

namespace PlaceIPO

open PlG
open PlaceRPO (Gen InM Outer legCtrl ne_none_of_eq_some ctrl_none_of_node_snd
  ctrl_none_of_node_fst gen_swap eqv_swap)

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## Places, shared places, barren roots -/

section Basic

variable {ℓ m₀ m₁ : Nat}

/-- `w` is a place of `A`: a site, or a node of `A`. -/
def IsPlace {m n : Nat} (A : PlG S m n) (w : Fin m ⊕ Nat) : Prop :=
  ∀ v, w = .inr v → A.ctrl v ≠ none

/-- `w` is a shared place of the pair, `w ∈ ℓ ⊎ V₂`: a site, or a node of both. -/
def Shared (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (w : Fin ℓ ⊕ Nat) : Prop :=
  ∀ v, w = .inr v → A₀.ctrl v ≠ none ∧ A₁.ctrl v ≠ none

/-- The root `r` of `A` is barren: no place has it as its parent. -/
def Barren {m n : Nat} (A : PlG S m n) (r : Fin n) : Prop :=
  ∀ w, A.prnt w ≠ .inr r

/-- A shared place, seen from the other side. -/
theorem Shared.swap {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {w : Fin ℓ ⊕ Nat}
    (h : Shared A₀ A₁ w) : Shared A₁ A₀ w :=
  fun v hv => ⟨(h v hv).2, (h v hv).1⟩

/-- A shared place is a place of `A₀`. -/
theorem Shared.place₀ {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {w : Fin ℓ ⊕ Nat}
    (h : Shared A₀ A₁ w) : IsPlace A₀ w :=
  fun v hv => (h v hv).1

/-- A shared place is a place of `A₁`. -/
theorem Shared.place₁ {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {w : Fin ℓ ⊕ Nat}
    (h : Shared A₀ A₁ w) : IsPlace A₁ w :=
  fun v hv => (h v hv).2

/-- Whatever has a root as its parent is a place. -/
theorem isPlace_of_root {m n : Nat} {A : PlG S m n} {w : Fin m ⊕ Nat} {r : Fin n}
    (h : A.prnt w = .inr r) : IsPlace A w := by
  intro v hv hc
  cases hv
  rw [A.junk v hc] at h
  exact nomatch h

/-- A place of both is shared. -/
theorem shared_of_places {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {w : Fin ℓ ⊕ Nat}
    (h₀ : IsPlace A₀ w) (h₁ : IsPlace A₁ w) : Shared A₀ A₁ w :=
  fun v hv => ⟨h₀ v hv, h₁ v hv⟩

/-- In `B ∘ A`, a place of `A` has its `A`-parent read through `lift`. -/
theorem compPrnt_place {m n q : Nat} (B : PlG S n q) (A : PlG S m n) {w : Fin m ⊕ Nat}
    (hw : IsPlace A w) : compPrnt B A w = lift B (A.prnt w) :=
  PlaceRPO.Cand.compPrnt_lift_of_place B A hw

end Basic

/-! ## Consistency (Def 7.9) -/

section Consistency

variable {ℓ m₀ m₁ : Nat}

/-- **CP0**: on a shared node the two controls agree. -/
def CP0 (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) : Prop :=
  ∀ v c₀ c₁, A₀.ctrl v = some c₀ → A₁.ctrl v = some c₁ → c₀ = c₁

/-- **CP1** (`i = 0`): if the parent `A₀(w)` of a place `w` of `A₀` is a
    shared node, then `w` is shared and `A₁(w) = A₀(w)`. -/
def CP1 (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) : Prop :=
  ∀ w u, IsPlace A₀ w → A₀.prnt w = .inl u → A₁.ctrl u ≠ none →
    Shared A₀ A₁ w ∧ A₁.prnt w = .inl u

/-- **CP2** (`i = 0`): if the parent `A₀(w₂)` of a shared place is a node of
    `V₀ − V₂`, then `A₁(w₂)` is a root `r`, and every place `w` with
    `A₁(w) = r` is shared, with `A₀(w) = A₀(w₂)`. -/
def CP2 (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) : Prop :=
  ∀ w₂ u, Shared A₀ A₁ w₂ → A₀.prnt w₂ = .inl u → A₁.ctrl u = none →
    ∃ r, A₁.prnt w₂ = .inr r ∧ ∀ w, A₁.prnt w = .inr r → Shared A₀ A₁ w ∧ A₀.prnt w = .inl u

/-- **The consistency conditions** (TR-580 Def 7.9): CP0, and CP1 and CP2
    for `i = 0, 1`. -/
structure Consistent (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) : Prop where
  cp0 : CP0 A₀ A₁
  cp1 : CP1 A₀ A₁
  cp1' : CP1 A₁ A₀
  cp2 : CP2 A₀ A₁
  cp2' : CP2 A₁ A₀

variable {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁}

/-- Consistency of the pair the other way round. -/
theorem Consistent.swap (h : Consistent A₀ A₁) : Consistent A₁ A₀ :=
  ⟨fun v c₁ c₀ h₁ h₀ => (h.cp0 v c₀ c₁ h₀ h₁).symm, h.cp1', h.cp1, h.cp2', h.cp2⟩

/-! ## Proposition 7.10 -/

/-- The equations of a bound, unpacked. -/
structure BoundEq {p : Nat} (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (D₀ : PlG S m₀ p)
    (D₁ : PlG S m₁ p) : Prop where
  d₀ : A₀.Disjoint D₀
  d₁ : A₁.Disjoint D₁
  ctrl_eq : ∀ v, compCtrl D₀ A₀ v = compCtrl D₁ A₁ v
  prnt_eq : ∀ w, compPrnt D₀ A₀ w = compPrnt D₁ A₁ w

/-- A bound gives its equations. -/
theorem BoundEq.of {p : Nat} {D₀ : PlG S m₀ p} {D₁ : PlG S m₁ p}
    (hD : (PLG S).IsBound A₀ A₁ D₀ D₁) : BoundEq A₀ A₁ D₀ D₁ := by
  obtain ⟨X, ⟨d₀, e₀⟩, ⟨d₁, e₁⟩⟩ := hD
  have heq : D₀.comp A₀ d₀ = D₁.comp A₁ d₁ := e₀.symm.trans e₁
  exact ⟨d₀, d₁, fun v => congrFun (congrArg PlG.ctrl heq) v,
    fun w => congrFun (congrArg PlG.prnt heq) w⟩

/-- The equations of a bound, the pair taken the other way round. -/
theorem BoundEq.swap {p : Nat} {D₀ : PlG S m₀ p} {D₁ : PlG S m₁ p}
    (b : BoundEq A₀ A₁ D₀ D₁) : BoundEq A₁ A₀ D₁ D₀ :=
  ⟨b.d₁, b.d₀, fun v => (b.ctrl_eq v).symm, fun w => (b.prnt_eq w).symm⟩

section Bound

variable {p : Nat} {D₀ : PlG S m₀ p} {D₁ : PlG S m₁ p} (b : BoundEq A₀ A₁ D₀ D₁)
include b

/-- A node of `V₀ − V₂` is a node of `D₁`. -/
theorem BoundEq.d₁_node {v : Nat} (h₀ : A₀.ctrl v ≠ none) (h₁ : A₁.ctrl v = none) :
    D₁.ctrl v ≠ none := by
  have e := b.ctrl_eq v
  rw [compCtrl_of_none D₁ A₁ h₁] at e
  rw [← e]
  cases hA : A₀.ctrl v with
  | none => exact absurd hA h₀
  | some c => rw [compCtrl_of_some D₀ A₀ hA]; exact fun h' => nomatch h'

/-- **CP0 from a bound.** -/
theorem BoundEq.cp0 : CP0 A₀ A₁ := by
  intro v c₀ c₁ h₀ h₁
  have e := b.ctrl_eq v
  rw [compCtrl_of_some D₀ A₀ h₀, compCtrl_of_some D₁ A₁ h₁] at e
  exact Option.some.inj e

/-- **CP1 from a bound** (`i = 0`). -/
theorem BoundEq.cp1 : CP1 A₀ A₁ := by
  intro w u hw hp hu₁
  have hD₁u : D₁.ctrl u = none := ctrl_none_of_node_fst b.d₁ hu₁
  have pe := b.prnt_eq w
  rw [compPrnt_place D₀ A₀ hw, hp] at pe
  -- `pe : .inl u = compPrnt D₁ A₁ w`
  have hs : Shared A₀ A₁ w := by
    intro v hv
    cases hv
    refine ⟨hw v rfl, fun h₁ => ?_⟩
    rw [compPrnt_of_none D₁ A₁ h₁] at pe
    have hv₁ : D₁.ctrl v ≠ none := b.d₁_node (hw v rfl) h₁
    exact (D₁.closed (.inr v) u (fun x hx => by cases hx; exact hv₁) pe.symm) hD₁u
  refine ⟨hs, ?_⟩
  rw [compPrnt_place D₁ A₁ hs.place₁] at pe
  cases e : A₁.prnt w with
  | inl u' =>
      rw [e] at pe
      exact congrArg Sum.inl (Sum.inl.inj pe).symm
  | inr r =>
      rw [e] at pe
      exact absurd (D₁.closed (.inl r) u (fun _ h' => nomatch h') pe.symm) (by rw [hD₁u]; exact fun h' => h' rfl)

/-- **CP2 from a bound** (`i = 0`). -/
theorem BoundEq.cp2 : CP2 A₀ A₁ := by
  intro w₂ u hs hp hu₁
  have hu₀ : A₀.ctrl u ≠ none := A₀.closed w₂ u hs.place₀ hp
  have hD₀u : D₀.ctrl u = none := ctrl_none_of_node_fst b.d₀ hu₀
  have pe := b.prnt_eq w₂
  rw [compPrnt_place D₀ A₀ hs.place₀, hp, compPrnt_place D₁ A₁ hs.place₁] at pe
  cases e : A₁.prnt w₂ with
  | inl u' =>
      rw [e] at pe
      have := Sum.inl.inj pe
      subst this
      exact absurd hu₁ (A₁.closed w₂ u hs.place₁ e)
  | inr r =>
      rw [e] at pe
      change (Sum.inl u : Nat ⊕ Fin p) = D₁.prnt (.inl r) at pe
      refine ⟨r, rfl, fun w hw => ?_⟩
      have hw₁ : IsPlace A₁ w := isPlace_of_root hw
      have pe' := b.prnt_eq w
      rw [compPrnt_place D₁ A₁ hw₁, hw] at pe'
      change compPrnt D₀ A₀ w = D₁.prnt (.inl r) at pe'
      rw [← pe] at pe'
      -- `pe' : compPrnt D₀ A₀ w = .inl u`
      have hsw : Shared A₀ A₁ w := by
        intro v hv
        cases hv
        refine ⟨fun h₀ => ?_, hw₁ v rfl⟩
        rw [compPrnt_of_none D₀ A₀ h₀] at pe'
        have hv₀ : D₀.ctrl v ≠ none := b.swap.d₁_node (hw₁ v rfl) h₀
        exact (D₀.closed (.inr v) u (fun x hx => by cases hx; exact hv₀) pe') hD₀u
      refine ⟨hsw, ?_⟩
      rw [compPrnt_place D₀ A₀ hsw.place₀] at pe'
      cases e' : A₀.prnt w with
      | inl u' =>
          rw [e'] at pe'
          exact congrArg Sum.inl (Sum.inl.inj pe')
      | inr r' =>
          rw [e'] at pe'
          exact absurd (D₀.closed (.inl r') u (fun _ h' => nomatch h') pe') (by rw [hD₀u]; exact fun h' => h' rfl)

end Bound

/-- **TR-580 Proposition 7.10 (consistency in place graphs)**: if the pair
    `(A₀, A₁)` has a bound, then the consistency conditions hold. -/
theorem consistent_of_bound {p : Nat} {D₀ : PlG S m₀ p} {D₁ : PlG S m₁ p}
    (hD : (PLG S).IsBound A₀ A₁ D₀ D₁) : Consistent A₀ A₁ :=
  let b := BoundEq.of hD
  ⟨b.cp0, b.cp1, b.swap.cp1, b.cp2, b.swap.cp2⟩

end Consistency

/-! ## Searching the places -/

section Search

variable {ℓ m₀ m₁ : Nat}

/-- The sites, and the numbers below `N` as nodes. -/
def placesBelow (ℓ N : Nat) : List (Fin ℓ ⊕ Nat) :=
  (List.finRange ℓ).map Sum.inl ++ (List.range N).map Sum.inr

/-- A site, or a number below `N`, is listed. -/
theorem mem_placesBelow {N : Nat} (w : Fin ℓ ⊕ Nat) (hw : ∀ v, w = .inr v → v < N) :
    w ∈ placesBelow ℓ N := by
  cases w with
  | inl s => exact List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
  | inr v => exact List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr (hw v rfl), rfl⟩)

/-- A place of `A` is listed below `A.bound`. -/
theorem mem_placesBelow_of_place {m n : Nat} {A : PlG S m n} {w : Fin m ⊕ Nat}
    (hw : IsPlace A w) : w ∈ placesBelow m A.bound :=
  mem_placesBelow w fun v hv => Nat.lt_of_not_le fun hle => hw v hv (A.bound_spec v hle)

/-- `r` has a child in `A`, decided. -/
def hasChild {m n : Nat} (A : PlG S m n) (r : Fin n) : Bool :=
  (placesBelow m A.bound).any (fun w => decide (A.prnt w = .inr r))

/-- `hasChild` decides that some place has parent `r`. -/
theorem hasChild_iff {m n : Nat} (A : PlG S m n) (r : Fin n) :
    hasChild A r = true ↔ ∃ w, A.prnt w = .inr r := by
  unfold hasChild
  rw [List.any_eq_true]
  constructor
  · intro ⟨w, _, hw⟩
    exact ⟨w, of_decide_eq_true hw⟩
  · intro ⟨w, hw⟩
    exact ⟨w, mem_placesBelow_of_place (isPlace_of_root hw), decide_eq_true hw⟩

/-- A root without a child is barren. -/
theorem barren_of_hasChild {m n : Nat} {A : PlG S m n} {r : Fin n} (h : hasChild A r = false) :
    Barren A r := by
  intro w hw
  have := (hasChild_iff A r).mpr ⟨w, hw⟩
  rw [h] at this
  exact nomatch this

/-- `w` is shared, decided. -/
def sharedB (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) : Fin ℓ ⊕ Nat → Bool
  | .inl _ => true
  | .inr v => (A₀.ctrl v).isSome && (A₁.ctrl v).isSome

/-- `sharedB` decides `Shared`. -/
theorem sharedB_iff (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) :
    ∀ w, sharedB A₀ A₁ w = true ↔ Shared A₀ A₁ w
  | .inl _ => ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | .inr v => by
      show ((A₀.ctrl v).isSome && (A₁.ctrl v).isSome) = true ↔ _
      constructor
      · intro h v' hv
        cases hv
        cases h₀ : A₀.ctrl v with
        | none => rw [h₀] at h; exact nomatch h
        | some c₀ =>
            cases h₁ : A₁.ctrl v with
            | none => rw [h₀, h₁] at h; exact nomatch h
            | some c₁ => exact ⟨(fun h' => nomatch h'), fun h' => nomatch h'⟩
      · intro h
        obtain ⟨h₀, h₁⟩ := h v rfl
        rw [Option.ne_none_iff_isSome.mp h₀, Option.ne_none_iff_isSome.mp h₁]
        rfl

/-- At `w`: the parent of `w` in `A₁`, if `w` is a shared place under `r`
    in `A₀` whose parent in `A₁` is a node. -/
def acrossAt (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (r : Fin m₀) (w : Fin ℓ ⊕ Nat) : Option Nat :=
  if (sharedB A₀ A₁ w && decide (A₀.prnt w = .inr r)) = true then
    match A₁.prnt w with
    | .inl u => some u
    | .inr _ => none
  else none

/-- `acrossAt` returns a node parent of a shared place under `r`. -/
theorem acrossAt_some {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {r : Fin m₀} {w : Fin ℓ ⊕ Nat}
    {u : Nat} (h : acrossAt A₀ A₁ r w = some u) :
    Shared A₀ A₁ w ∧ A₀.prnt w = .inr r ∧ A₁.prnt w = .inl u := by
  unfold acrossAt at h
  cases hc : (sharedB A₀ A₁ w && decide (A₀.prnt w = .inr r)) with
  | false =>
      rw [hc, if_neg Bool.false_ne_true] at h
      exact nomatch h
  | true =>
      rw [hc, if_pos rfl] at h
      rw [Bool.and_eq_true] at hc
      refine ⟨(sharedB_iff A₀ A₁ w).mp hc.1, of_decide_eq_true hc.2, ?_⟩
      cases e : A₁.prnt w with
      | inl u' => rw [e] at h; cases h; rfl
      | inr _ => rw [e] at h; exact nomatch h

/-- `acrossAt` finds the node parent of a shared place under `r`. -/
theorem acrossAt_of {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {r : Fin m₀} {w : Fin ℓ ⊕ Nat}
    {u : Nat} (hs : Shared A₀ A₁ w) (h₀ : A₀.prnt w = .inr r) (h₁ : A₁.prnt w = .inl u) :
    acrossAt A₀ A₁ r w = some u := by
  have hc : (sharedB A₀ A₁ w && decide (A₀.prnt w = .inr r)) = true := by
    rw [(sharedB_iff A₀ A₁ w).mpr hs, decide_eq_true h₀]
    rfl
  unfold acrossAt
  rw [if_pos hc, h₁]

/-- **The node across from `r`**: `A₁(w)` for the first shared place `w`
    under `r` in `A₀` whose parent in `A₁` is a node (`r ∈ k₀ − k′₀`). -/
def across (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (r : Fin m₀) : Option Nat :=
  (placesBelow ℓ A₀.bound).findSome? (acrossAt A₀ A₁ r)

/-- What `across` finds. -/
theorem across_some {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {r : Fin m₀} {u : Nat}
    (h : across A₀ A₁ r = some u) :
    ∃ w, Shared A₀ A₁ w ∧ A₀.prnt w = .inr r ∧ A₁.prnt w = .inl u := by
  obtain ⟨w, _, hw⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨w, acrossAt_some hw⟩

/-- `across` finds nothing iff no shared place under `r` in `A₀` has a node
    parent in `A₁`. -/
theorem across_none_iff (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (r : Fin m₀) :
    across A₀ A₁ r = none ↔
      ∀ w u, Shared A₀ A₁ w → A₀.prnt w = .inr r → A₁.prnt w ≠ .inl u := by
  unfold across
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h w u hs h₀ h₁
    have e := h w (mem_placesBelow_of_place hs.place₀)
    rw [acrossAt_of hs h₀ h₁] at e
    exact nomatch e
  · intro h w _
    cases e : acrossAt A₀ A₁ r w with
    | none => rfl
    | some u =>
        obtain ⟨hs, h₀, h₁⟩ := acrossAt_some e
        exact absurd h₁ (h w u hs h₀)

/-- If a shared place under `r` has a node parent in `A₁`, `across` finds one. -/
theorem across_isSome {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {r : Fin m₀} {w : Fin ℓ ⊕ Nat}
    {u : Nat} (hs : Shared A₀ A₁ w) (h₀ : A₀.prnt w = .inr r) (h₁ : A₁.prnt w = .inl u) :
    ∃ u', across A₀ A₁ r = some u' := by
  cases e : across A₀ A₁ r with
  | some u' => exact ⟨u', rfl⟩
  | none => exact absurd h₁ ((across_none_iff A₀ A₁ r).mp e w u hs h₀)

end Search

/-! ## The data of Construction 7.11 -/

section Data

variable {ℓ m₀ m₁ n : Nat}

/-- **`r ∈ k′₀ + k′₁`**: for `⟨0, r⟩`, `r` is not elided (`r ∈ k₀`), and no
    shared place under `r` in `A₀` has a node parent in `A₁` (`∀ w ∈ ℓ ⊎ V₂.
    A₀(w) = r ⇒ A₁(w) ∈ m₁`); `⟨1, r⟩` likewise.  (TR-580 quantifies over
    `V₂` only; see the header.) -/
def InK (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (η₀ : Fin m₀ → Option Nat)
    (η₁ : Fin m₁ → Option Nat) : Fin m₀ ⊕ Fin m₁ → Prop
  | .inl r => η₀ r = none ∧ ∀ w u, Shared A₀ A₁ w → A₀.prnt w = .inr r → A₁.prnt w ≠ .inl u
  | .inr r => η₁ r = none ∧ ∀ w u, Shared A₁ A₀ w → A₁.prnt w = .inr r → A₀.prnt w ≠ .inl u

/-- `InK` for the pair the other way round. -/
theorem inK_swap {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {η₀ : Fin m₀ → Option Nat}
    {η₁ : Fin m₁ → Option Nat} (x : Fin m₁ ⊕ Fin m₀) :
    InK A₁ A₀ η₁ η₀ x = InK A₀ A₁ η₀ η₁ x.swap := by
  cases x <;> rfl

/-- **Elisions** for side 0: `η₀ r = some u` only for a barren root `r` of
    `A₀` and a non-atomic node `u` of `V₁ − V₂`. -/
def Elision (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (η₀ : Fin m₀ → Option Nat) : Prop :=
  ∀ r u, η₀ r = some u →
    Barren A₀ r ∧ A₀.ctrl u = none ∧ ∃ c, A₁.ctrl u = some c ∧ S.atomic c = false

/-- **The data of Construction 7.11**: `(A₀, A₁)` consistent, elisions `(η₀, η₁)`, and
    `hat` numbering the classes of `≃` on `k′₀ + k′₁` by `Fin n`. -/
structure Data (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (η₀ : Fin m₀ → Option Nat)
    (η₁ : Fin m₁ → Option Nat) (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)) : Prop where
  con : Consistent A₀ A₁
  el₀ : Elision A₀ A₁ η₀
  el₁ : Elision A₁ A₀ η₁
  hat_some : ∀ x, (hat x).isSome = true ↔ InK A₀ A₁ η₀ η₁ x
  hat_gen : ∀ x y, Gen A₀ A₁ x y → hat x = hat y
  hat_ker : ∀ x x' y, hat x = some y → hat x' = some y → Eqv (Gen A₀ A₁) x x'
  hat_surj : ∀ y, ∃ x, hat x = some y

variable {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {η₀ : Fin m₀ → Option Nat}
  {η₁ : Fin m₁ → Option Nat} {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)}

/-- **The data, the pair taken the other way round.** -/
theorem Data.swap (d : Data A₀ A₁ η₀ η₁ hat) : Data A₁ A₀ η₁ η₀ (fun x => hat x.swap) where
  con := d.con.swap
  el₀ := d.el₁
  el₁ := d.el₀
  hat_some x := by rw [inK_swap]; exact d.hat_some x.swap
  hat_gen x y g := (d.hat_gen _ _ (gen_swap g)).symm
  hat_ker x x' y hx hx' := by
    have e := eqv_swap (d.hat_ker x.swap x'.swap y hx hx')
    rw [Sum.swap_swap, Sum.swap_swap] at e
    exact e
  hat_surj y := by
    obtain ⟨x, hx⟩ := d.hat_surj y
    exact ⟨x.swap, by show hat x.swap.swap = some y; rw [Sum.swap_swap]; exact hx⟩

/-- `k′₀`, through `across`. -/
theorem inK_inl_iff (r : Fin m₀) :
    InK A₀ A₁ η₀ η₁ (.inl r) ↔ η₀ r = none ∧ across A₀ A₁ r = none := by
  show (η₀ r = none ∧ _) ↔ _
  rw [across_none_iff]

/-- An elided root is barren. -/
theorem Data.barren (d : Data A₀ A₁ η₀ η₁ hat) {r : Fin m₀} {u : Nat} (h : η₀ r = some u) :
    Barren A₀ r :=
  (d.el₀ r u h).1

/-- A root with a child is not elided. -/
theorem Data.eta_none (d : Data A₀ A₁ η₀ η₁ hat) {r : Fin m₀} {w : Fin ℓ ⊕ Nat}
    (hw : A₀.prnt w = .inr r) : η₀ r = none := by
  cases e : η₀ r with
  | none => rfl
  | some u => exact absurd hw (d.barren e w)

/-- The node across from a root is a node of `V₁ − V₂`, non-atomic. -/
theorem Data.across_node (d : Data A₀ A₁ η₀ η₁ hat) {r : Fin m₀} {u : Nat}
    (h : across A₀ A₁ r = some u) :
    A₀.ctrl u = none ∧ ∃ c, A₁.ctrl u = some c ∧ S.atomic c = false := by
  obtain ⟨w, hs, h₀, h₁⟩ := across_some h
  have hu₁ := A₁.closed w u hs.place₁ h₁
  refine ⟨?_, ?_⟩
  · cases hA : A₀.ctrl u with
    | none => rfl
    | some c =>
        have := (d.con.cp1' w u hs.place₁ h₁ (ne_none_of_eq_some hA)).2
        rw [h₀] at this
        exact nomatch this
  · cases hA : A₁.ctrl u with
    | none => exact absurd hA hu₁
    | some c => exact ⟨c, rfl, A₁.atomic w u c hs.place₁ h₁ hA⟩

/-- The root above a node of `V₁ − V₂` is in `k′₁`: a shared place under it
    with a node parent in `A₀` would, by CP1 and CP2, make the node shared. -/
theorem Data.inK_of_child (d : Data A₀ A₁ η₀ η₁ hat) {v : Nat} (hv₀ : A₀.ctrl v = none)
    {r : Fin m₁} (hp : A₁.prnt (.inr v) = .inr r) : InK A₀ A₁ η₀ η₁ (.inr r) := by
  refine ⟨d.swap.eta_none hp, fun w u hs h₁ h₀ => ?_⟩
  cases hu : A₁.ctrl u with
  | some c =>
      have := (d.con.cp1 w u hs.place₁ h₀ (ne_none_of_eq_some hu)).2
      rw [h₁] at this
      exact nomatch this
  | none =>
      obtain ⟨r', hr', hall⟩ := d.con.cp2 w u hs.swap h₀ hu
      rw [h₁] at hr'
      cases hr'
      exact ((hall (.inr v) hp).1 v rfl).1 hv₀

/-- `k′₁` through `across`, the root above a node of `V₁ − V₂`. -/
theorem Data.across_none_of_child (d : Data A₀ A₁ η₀ η₁ hat) {v : Nat}
    (hv₀ : A₀.ctrl v = none) {r : Fin m₁} (hp : A₁.prnt (.inr v) = .inr r) :
    across A₁ A₀ r = none :=
  (across_none_iff A₁ A₀ r).mpr (d.inK_of_child hv₀ hp).2

/-- A numbered root of `k′`. -/
theorem Data.hat_of_inK (d : Data A₀ A₁ η₀ η₁ hat) {x : Fin m₀ ⊕ Fin m₁}
    (hx : InK A₀ A₁ η₀ η₁ x) : ∃ y, hat x = some y := by
  have hs := (d.hat_some x).mpr hx
  cases e : hat x with
  | none => rw [e] at hs; exact nomatch hs
  | some y => exact ⟨y, rfl⟩

end Data

/-! ## The numbering exists -/

section Numbering

variable {ℓ m₀ m₁ : Nat} {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {η₀ : Fin m₀ → Option Nat}
  {η₁ : Fin m₁ → Option Nat}

/-- A root with a child is not elided. -/
theorem Elision.none_of_child (e : Elision A₀ A₁ η₀) {r : Fin m₀} {w : Fin ℓ ⊕ Nat}
    (h : A₀.prnt w = .inr r) : η₀ r = none := by
  cases hη : η₀ r with
  | none => rfl
  | some u => exact absurd h ((e r u hη).1 w)

/-- Under a root `r₀` of a shared place `w` (`A₀(w) = r₀`, `A₁(w) = r₁`), no
    shared place has a node parent in `A₁` (CP1 and CP2). -/
theorem Consistent.no_across_of_gen (con : Consistent A₀ A₁) {w : Fin ℓ ⊕ Nat} {r₀ : Fin m₀}
    {r₁ : Fin m₁} (h₀ : A₀.prnt w = .inr r₀) (h₁ : A₁.prnt w = .inr r₁) :
    ∀ w' u, Shared A₀ A₁ w' → A₀.prnt w' = .inr r₀ → A₁.prnt w' ≠ .inl u := by
  intro w' u hs' h₀' h₁'
  cases hA : A₀.ctrl u with
  | some c =>
      have := (con.cp1' w' u hs'.place₁ h₁' (ne_none_of_eq_some hA)).2
      rw [h₀'] at this
      exact nomatch this
  | none =>
      obtain ⟨r, hr, hall⟩ := con.cp2' w' u hs'.swap h₁' hA
      rw [h₀'] at hr
      cases hr
      have := (hall w h₀).2
      rw [h₁] at this
      exact nomatch this

/-- **The roots of a shared place are in `k′₀ + k′₁`**, whatever the
    elisions: so `≃`, generated on `k′₀ + k′₁`, is `Eqv (Gen A₀ A₁)` there. -/
theorem inK_of_gen (con : Consistent A₀ A₁) (e₀ : Elision A₀ A₁ η₀) (e₁ : Elision A₁ A₀ η₁) :
    ∀ x y, Gen A₀ A₁ x y → InK A₀ A₁ η₀ η₁ x ∧ InK A₀ A₁ η₀ η₁ y
  | .inl _, .inr _, ⟨_, _, h₀, h₁⟩ =>
      ⟨⟨e₀.none_of_child h₀, con.no_across_of_gen h₀ h₁⟩,
        ⟨e₁.none_of_child h₁, con.swap.no_across_of_gen h₁ h₀⟩⟩
  | .inl _, .inl _, h => False.elim h
  | .inr _, .inl _, h => False.elim h
  | .inr _, .inr _, h => False.elim h

/-- `k′₀ + k′₁`, decided. -/
def inKB (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (η₀ : Fin m₀ → Option Nat)
    (η₁ : Fin m₁ → Option Nat) : Fin m₀ ⊕ Fin m₁ → Bool
  | .inl r => (η₀ r).isNone && (across A₀ A₁ r).isNone
  | .inr r => (η₁ r).isNone && (across A₁ A₀ r).isNone

/-- `inKB` decides `InK`. -/
theorem inKB_iff : ∀ x, inKB A₀ A₁ η₀ η₁ x = true ↔ InK A₀ A₁ η₀ η₁ x
  | .inl r => by
      rw [inK_inl_iff]
      show ((η₀ r).isNone && (across A₀ A₁ r).isNone) = true ↔ _
      rw [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none]
  | .inr r => by
      show ((η₁ r).isNone && (across A₁ A₀ r).isNone) = true ↔ InK A₁ A₀ η₁ η₀ (.inl r)
      rw [inK_inl_iff, Bool.and_eq_true, Option.isNone_iff_eq_none, Option.isNone_iff_eq_none]

/-- **The numbering exists**: for a consistent pair and any elisions, the
    classes of `≃` on `k′₀ + k′₁` are numbered (by `classes`), so
    Construction 7.11 applies. -/
theorem data_exists (con : Consistent A₀ A₁) (e₀ : Elision A₀ A₁ η₀) (e₁ : Elision A₁ A₀ η₁) :
    ∃ (n : Nat) (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)), Data A₀ A₁ η₀ η₁ hat := by
  obtain ⟨N, hN⟩ := A₀.finite
  let P := inKB A₀ A₁ η₀ η₁
  let finU := PlaceRPO.finTest (Finite.sum (Finite.ofFin m₀) (Finite.ofFin m₁)) P
  obtain ⟨k, c, hsurj, hker⟩ := classes finU (fun a b => PlaceRPO.genB A₀ A₁ N a.1 b.1)
  let hat : Fin m₀ ⊕ Fin m₁ → Option (Fin k) :=
    fun x => if h : P x = true then some (c ⟨x, h⟩) else none
  have hat_pos : ∀ x (h : P x = true), hat x = some (c ⟨x, h⟩) := fun x h => dif_pos h
  have hat_neg : ∀ x, ¬ P x = true → hat x = none := fun x h => dif_neg h
  have hat_P : ∀ x y, hat x = some y → P x = true := by
    intro x y hx
    cases hP : P x with
    | true => rfl
    | false => rw [hat_neg x (by rw [hP]; exact Bool.false_ne_true)] at hx; cases hx
  refine ⟨k, hat, con, e₀, e₁, fun x => ?_, ?_, ?_, ?_⟩
  · cases hP : P x with
    | true =>
        rw [hat_pos x hP]
        exact ⟨fun _ => (inKB_iff x).mp hP, fun _ => rfl⟩
    | false =>
        rw [hat_neg x (by rw [hP]; exact Bool.false_ne_true)]
        exact ⟨(fun h => nomatch h),
          fun h => absurd (hP.symm.trans ((inKB_iff x).mpr h)) Bool.false_ne_true⟩
  · intro x y g
    obtain ⟨hx, hy⟩ := inK_of_gen con e₀ e₁ x y g
    have hx' : P x = true := (inKB_iff x).mpr hx
    have hy' : P y = true := (inKB_iff y).mpr hy
    rw [hat_pos x hx', hat_pos y hy']
    exact congrArg some ((hker ⟨x, hx'⟩ ⟨y, hy'⟩).mpr
      (.rel ((PlaceRPO.genB_iff A₀ A₁ N hN x y).mpr g)))
  · intro x x' y hx hx'
    have hPx := hat_P x y hx
    have hPx' := hat_P x' y hx'
    rw [hat_pos x hPx] at hx
    rw [hat_pos x' hPx'] at hx'
    have e : c ⟨x, hPx⟩ = c ⟨x', hPx'⟩ := Option.some.inj (hx.trans hx'.symm)
    exact PlaceRPO.Eqv.map Subtype.val
      (fun a b hab => (PlaceRPO.genB_iff A₀ A₁ N hN a.1 b.1).mp hab)
      ((hker ⟨x, hPx⟩ ⟨x', hPx'⟩).mp e)
  · intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x.1, (hat_pos x.1 x.2).trans (congrArg some hx)⟩

end Numbering

/-! ## Construction 7.11 -/

section Cons

variable {ℓ m₀ m₁ n : Nat}

/-- `C₀` on a root `r ∈ m₀`: `η₀(r)` if `r ∈ ℓ₀`; the node across if
    `r ∈ k₀ − k′₀`; the class `⟨0, r⟩` if `r ∈ k′₀`. -/
def consRoot (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (η₀ : Fin m₀ → Option Nat)
    (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)) (r : Fin m₀) : Nat ⊕ Fin n :=
  match η₀ r with
  | some u => .inl u
  | none => match across A₀ A₁ r with
    | some u => .inl u
    | none => match hat (.inl r) with
      | some y => .inr y
      | none => .inl 0

/-- `C₀` on a node `v ∈ V₁ − V₂`: `A₁(v)` if it is a node, else the class
    `⟨1, A₁(v)⟩`. -/
def consNode (A₁ : PlG S ℓ m₁) (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)) (v : Nat) :
    Nat ⊕ Fin n :=
  match A₁.prnt (.inr v) with
  | .inl u => .inl u
  | .inr r => match hat (.inr r) with
    | some y => .inr y
    | none => .inl 0

/-- The parents of `C₀`. -/
def consPrnt (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (η₀ : Fin m₀ → Option Nat)
    (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)) : Fin m₀ ⊕ Nat → Nat ⊕ Fin n
  | .inl r => consRoot A₀ A₁ η₀ hat r
  | .inr v => match legCtrl A₀ A₁ v with
    | some _ => consNode A₁ hat v
    | none => .inl v

variable {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {η₀ : Fin m₀ → Option Nat}
  {η₁ : Fin m₁ → Option Nat} {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)}

/-- `C₀` on an elided root. -/
theorem consRoot_elided {r : Fin m₀} {u : Nat} (h : η₀ r = some u) :
    consRoot A₀ A₁ η₀ hat r = .inl u := by
  unfold consRoot; rw [h]

/-- `C₀` on a root of `k₀ − k′₀`. -/
theorem consRoot_across {r : Fin m₀} {u : Nat} (h : η₀ r = none) (ha : across A₀ A₁ r = some u) :
    consRoot A₀ A₁ η₀ hat r = .inl u := by
  unfold consRoot; rw [h, ha]

/-- `C₀` on a root of `k′₀`. -/
theorem consRoot_hat {r : Fin m₀} {y : Fin n} (h : η₀ r = none) (ha : across A₀ A₁ r = none)
    (hy : hat (.inl r) = some y) : consRoot A₀ A₁ η₀ hat r = .inr y := by
  unfold consRoot; rw [h, ha, hy]

/-- `C₀` on a node whose `A₁`-parent is a node. -/
theorem consNode_node {v u : Nat} (h : A₁.prnt (.inr v) = .inl u) :
    consNode (m₀ := m₀) A₁ hat v = .inl u := by
  unfold consNode; rw [h]

/-- `C₀` on a node whose `A₁`-parent is a root. -/
theorem consNode_root {v : Nat} {r : Fin m₁} {y : Fin n} (h : A₁.prnt (.inr v) = .inr r)
    (hy : hat (.inr r) = some y) : consNode A₁ hat v = .inr y := by
  unfold consNode
  rw [h]
  show (match hat (.inr r) with | some y => (Sum.inr y : Nat ⊕ Fin n) | none => .inl 0) = _
  rw [hy]

/-- `C₀` on a node. -/
theorem consPrnt_node {v : Nat} {c : Ctrl} (h : legCtrl A₀ A₁ v = some c) :
    consPrnt A₀ A₁ η₀ hat (.inr v) = consNode A₁ hat v := by
  show (match legCtrl A₀ A₁ v with | some _ => _ | none => _) = _
  rw [h]

/-- `C₀` on a non-node. -/
theorem consPrnt_junk {v : Nat} (h : legCtrl A₀ A₁ v = none) :
    consPrnt A₀ A₁ η₀ hat (.inr v) = .inl v := by
  show (match legCtrl A₀ A₁ v with | some _ => _ | none => _) = _
  rw [h]

/-- A node parent of a root in `C₀`: a non-atomic node of `V₁ − V₂`. -/
theorem Data.consRoot_inl (d : Data A₀ A₁ η₀ η₁ hat) {r : Fin m₀} {u : Nat}
    (hp : consRoot A₀ A₁ η₀ hat r = .inl u) :
    A₀.ctrl u = none ∧ ∃ c, A₁.ctrl u = some c ∧ S.atomic c = false := by
  cases e : η₀ r with
  | some u' =>
      rw [consRoot_elided e] at hp
      have e' : u' = u := Sum.inl.inj hp
      subst e'
      exact (d.el₀ r u' e).2
  | none =>
      cases ea : across A₀ A₁ r with
      | some u' =>
          rw [consRoot_across e ea] at hp
          have e' : u' = u := Sum.inl.inj hp
          subst e'
          exact d.across_node ea
      | none =>
          obtain ⟨y, hy⟩ := d.hat_of_inK ((inK_inl_iff r).mpr ⟨e, ea⟩)
          rw [consRoot_hat e ea hy] at hp
          exact nomatch hp

/-- A node parent in `C₀` of a place of `C₀`: a non-atomic node of
    `V₁ − V₂`, and for a node `v` it is `A₁(v)`. -/
theorem Data.consPrnt_inl (d : Data A₀ A₁ η₀ η₁ hat) {w : Fin m₀ ⊕ Nat}
    (hw : ∀ v, w = .inr v → legCtrl A₀ A₁ v ≠ none) {u : Nat}
    (hp : consPrnt A₀ A₁ η₀ hat w = .inl u) :
    A₀.ctrl u = none ∧ (∃ c, A₁.ctrl u = some c ∧ S.atomic c = false) ∧
      ∀ v, w = .inr v → A₁.prnt (.inr v) = .inl u := by
  cases w with
  | inl r =>
      obtain ⟨h₀, h₁⟩ := d.consRoot_inl hp
      exact ⟨h₀, h₁, fun _ h => nomatch h⟩
  | inr v =>
      obtain ⟨hv₀, hv₁⟩ := PlaceRPO.legCtrl_node (hw v rfl)
      cases hl : legCtrl A₀ A₁ v with
      | none => exact absurd hl (hw v rfl)
      | some c =>
          rw [consPrnt_node hl] at hp
          cases e : A₁.prnt (.inr v) with
          | inr r =>
              obtain ⟨y, hy⟩ := d.hat_of_inK (d.inK_of_child hv₀ e)
              rw [consNode_root e hy] at hp
              exact nomatch hp
          | inl u' =>
              rw [consNode_node e] at hp
              have e' : u' = u := Sum.inl.inj hp
              subst e'
              have hpl : IsPlace A₁ (.inr v) := fun x hx => by cases hx; exact hv₁
              refine ⟨?_, ?_, fun x hx => by cases hx; exact e⟩
              · cases hA : A₀.ctrl u' with
                | none => rfl
                | some c' =>
                    have := ((d.con.cp1' (.inr v) u' hpl e (ne_none_of_eq_some hA)).1 v rfl).2
                    exact absurd hv₀ this
              · cases hA : A₁.ctrl u' with
                | none => exact absurd hA (A₁.closed (.inr v) u' hpl e)
                | some c' => exact ⟨c', rfl, A₁.atomic (.inr v) u' c' hpl e hA⟩

/-- **`C₀`** of Construction 7.11, a place graph `m₀ → n` with the nodes
    `V₁ − V₂`. -/
def consLeg (d : Data A₀ A₁ η₀ η₁ hat) : PlG S m₀ n where
  ctrl := legCtrl A₀ A₁
  prnt := consPrnt A₀ A₁ η₀ hat
  bound := tightBound (legCtrl A₀ A₁) A₁.bound
  bound_spec := tightBound_spec _ _ (fun v hv => by
    unfold legCtrl
    cases A₀.ctrl v with
    | some _ => rfl
    | none => exact A₁.bound_spec v hv)
  bound_tight := tightBound_tight _ _
  junk := fun _ hv => consPrnt_junk hv
  closed := by
    intro w u hw hp
    obtain ⟨h₀, ⟨c, hc, _⟩, _⟩ := d.consPrnt_inl hw hp
    rw [PlaceRPO.legCtrl_off_A₀ h₀, hc]
    exact fun h' => nomatch h'
  acyclic := by
    obtain ⟨dp, hdp⟩ := A₁.acyclic
    refine ⟨dp, fun v u hv hp => ?_⟩
    have hw : ∀ x, (Sum.inr v : Fin m₀ ⊕ Nat) = .inr x → legCtrl A₀ A₁ x ≠ none := by
      intro x hx; cases hx; exact hv
    exact hdp v u (PlaceRPO.legCtrl_node hv).2 ((d.consPrnt_inl hw hp).2.2 v rfl)
  atomic := by
    intro w u c hw hp hc
    obtain ⟨h₀, ⟨c', hc', ha⟩, _⟩ := d.consPrnt_inl hw hp
    rw [PlaceRPO.legCtrl_off_A₀ h₀, hc'] at hc
    cases hc
    exact ha

/-- **Construction 7.11**: the pair `Cᵢ : mᵢ → n`, `C₁` being `C₀` for the
    pair taken the other way round. -/
def cons (d : Data A₀ A₁ η₀ η₁ hat) : PlG S m₀ n × PlG S m₁ n :=
  (consLeg d, consLeg d.swap)

end Cons

end PlaceIPO

end Bigraph.Concrete

