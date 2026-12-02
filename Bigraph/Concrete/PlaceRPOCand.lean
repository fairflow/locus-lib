/-
  **TR-580 Lemma 17.2**: the legs `(B₀, B₁)` of Construction 7.7 are a bound for
  `(A₀, A₁)`, and `B ∘ B₀ = D₀` (and so, by `Hyp.swap` and `top_swap`,
  `B ∘ B₁ = D₁`).  Proof by cases on places, after [JM04, §17.1].
-/
import Bigraph.Concrete.PlaceRPO

set_option autoImplicit false

namespace Bigraph.Concrete

namespace PlaceRPO

open PlG

variable {Ctrl : Type} {S : Sig Ctrl} {ℓ m₀ m₁ p k : Nat}
  {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {D₀ : PlG S m₀ p} {D₁ : PlG S m₁ p}
  {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin k)}

/-! ## Auxiliary lemmas

They live in `PlaceRPO.Cand`, so that they cannot clash with the facts
`PlaceRPO.lean` derives about the same pieces. -/

namespace Cand

/-! ### Place graphs: composites and disjointness -/

/-- In `B ∘ A`, a place of `A` (a site, or a node of `A`) has its `A`-parent
    read through `lift`. -/
theorem compPrnt_lift_of_place {m n q : Nat} (B : PlG S n q) (A : PlG S m n)
    {w : Fin m ⊕ Nat} (hw : ∀ v, w = .inr v → A.ctrl v ≠ none) :
    compPrnt B A w = lift B (A.prnt w) := by
  cases w with
  | inl s => rfl
  | inr v =>
    cases hA : A.ctrl v with
    | none => exact absurd hA (hw v rfl)
    | some c => exact PlG.compPrnt_of_some B A hA

/-- For disjoint `A`, `B`: a node of `B` is not a node of `A`. -/
theorem ctrl_none_of_disjoint_right {m n n' q : Nat} {A : PlG S m n} {B : PlG S n' q}
    (hd : A.Disjoint B) {u : Nat} (hu : B.ctrl u ≠ none) : A.ctrl u = none := by
  cases hA : A.ctrl u with
  | none => rfl
  | some c =>
    exact absurd ⟨(show A.ctrl u ≠ none by rw [hA]; exact fun h' => nomatch h'), hu⟩ (hd u)

/-- For disjoint `A`, `B`: a node of `A` is not a node of `B`. -/
theorem ctrl_none_of_disjoint_left {m n n' q : Nat} {A : PlG S m n} {B : PlG S n' q}
    (hd : A.Disjoint B) {u : Nat} (hu : A.ctrl u ≠ none) : B.ctrl u = none := by
  cases hB : B.ctrl u with
  | none => rfl
  | some c =>
    exact absurd ⟨hu, (show B.ctrl u ≠ none by rw [hB]; exact fun h' => nomatch h')⟩ (hd u)

/-! ### Unfolding the construction -/

/-- `legCtrl A₀ A₁ v = none` for `v ∈ V₀`. -/
theorem legCtrl_of_some {v : Nat} {c : Ctrl} (h0 : A₀.ctrl v = some c) :
    legCtrl A₀ A₁ v = none := by
  unfold legCtrl; rw [h0]

/-- `legCtrl A₀ A₁ v = A₁.ctrl v` for `v ∉ V₀`. -/
theorem legCtrl_of_none {v : Nat} (h0 : A₀.ctrl v = none) :
    legCtrl A₀ A₁ v = A₁.ctrl v := by
  unfold legCtrl; rw [h0]

/-- `topCtrl A₁ D₀ v = none` for `v ∈ V₁`. -/
theorem topCtrl_of_some {v : Nat} {c : Ctrl} (h1 : A₁.ctrl v = some c) :
    topCtrl A₁ D₀ v = none := by
  unfold topCtrl; rw [h1]

/-- `topCtrl A₁ D₀ v = D₀.ctrl v` for `v ∉ V₁`. -/
theorem topCtrl_of_none {v : Nat} (h1 : A₁.ctrl v = none) :
    topCtrl A₁ D₀ v = D₀.ctrl v := by
  unfold topCtrl; rw [h1]

/-- `B₀` on a node: `legBody`. -/
theorem legPrnt_of_node {v : Nat} {c : Ctrl} (hv : legCtrl A₀ A₁ v = some c) :
    legPrnt A₀ A₁ D₀ hat (.inr v) = legBody A₁ D₀ hat (.inr v) := by
  show (match legCtrl A₀ A₁ v with
    | some _ => legBody A₁ D₀ hat (.inr v)
    | none => (Sum.inl v : Nat ⊕ Fin k)) = _
  rw [hv]

/-- `B₀` on a non-node: itself. -/
theorem legPrnt_of_junk {v : Nat} (hv : legCtrl A₀ A₁ v = none) :
    legPrnt A₀ A₁ D₀ hat (.inr v) = .inl v := by
  show (match legCtrl A₀ A₁ v with
    | some _ => legBody A₁ D₀ hat (.inr v)
    | none => (Sum.inl v : Nat ⊕ Fin k)) = _
  rw [hv]

/-- `B` on a node: `D₀`'s parent. -/
theorem topPrnt_of_node {v : Nat} {c : Ctrl} (hv : topCtrl A₁ D₀ v = some c) :
    topPrnt A₁ D₀ D₁ hat (.inr v) = D₀.prnt (.inr v) := by
  show (match topCtrl A₁ D₀ v with
    | some _ => D₀.prnt (.inr v)
    | none => (Sum.inl v : Nat ⊕ Fin p)) = _
  rw [hv]

/-- `B` on a non-node: itself. -/
theorem topPrnt_of_junk {v : Nat} (hv : topCtrl A₁ D₀ v = none) :
    topPrnt A₁ D₀ D₁ hat (.inr v) = .inl v := by
  show (match topCtrl A₁ D₀ v with
    | some _ => D₀.prnt (.inr v)
    | none => (Sum.inl v : Nat ⊕ Fin p)) = _
  rw [hv]

/-- `legBody` keeps a `D₀`-parent in `V₁`. -/
theorem legBody_keep {w : Fin m₀ ⊕ Nat} {u : Nat} (e : D₀.prnt w = .inl u)
    (hu : A₁.ctrl u ≠ none) : legBody A₁ D₀ hat w = .inl u := by
  unfold legBody
  rw [e]
  show (if (A₁.ctrl u).isSome then Sum.inl u else orph hat (anchor A₁ w)) = _
  rw [if_pos (Option.ne_none_iff_isSome.mp hu)]

/-- `legBody` orphans a place whose `D₀`-parent is not in `V₁`. -/
theorem legBody_orph {w : Fin m₀ ⊕ Nat} (hw : ∀ u, D₀.prnt w = .inl u → A₁.ctrl u = none) :
    legBody A₁ D₀ hat w = orph hat (anchor A₁ w) := by
  unfold legBody
  cases e : D₀.prnt w with
  | inl u =>
    show (if (A₁.ctrl u).isSome then Sum.inl u else orph hat (anchor A₁ w)) = _
    rw [hw u e]
    rfl
  | inr _ => rfl

/-- The orphan's root of `x`, numbered by `hat`. -/
theorem orph_of_hat {x : Fin m₀ ⊕ Fin m₁} {y : Fin k} (e : hat x = some y) :
    orph hat (some x) = .inr y := by
  show (match hat x with
    | some y => (Sum.inr y : Nat ⊕ Fin k)
    | none => .inl 0) = _
  rw [e]

/-- Orphans' roots agree when the numberings agree. -/
theorem orph_congr {n₀ n₁ : Nat} {hat' : Fin n₀ ⊕ Fin n₁ → Option (Fin k)}
    {x : Fin m₀ ⊕ Fin m₁} {x' : Fin n₀ ⊕ Fin n₁} (e : hat x = hat' x') :
    orph hat (some x) = orph hat' (some x') := by
  show (match hat x with
    | some y => (Sum.inr y : Nat ⊕ Fin k)
    | none => .inl 0) = (match hat' x' with
    | some y => (Sum.inr y : Nat ⊕ Fin k)
    | none => .inl 0)
  rw [e]

/-- A parent outside the pair. -/
theorem outer_of {m m' : Nat} {D : PlG S m p} {A' : PlG S ℓ m'} {X : Nat ⊕ Fin p}
    (hX : ∀ u, X = .inl u → D.ctrl u ≠ none ∧ A'.ctrl u = none) : Outer D A' X = true := by
  cases X with
  | inr _ => rfl
  | inl u =>
    obtain ⟨hD, hA⟩ := hX u rfl
    show ((D.ctrl u).isSome && (A'.ctrl u).isNone) = true
    rw [Option.ne_none_iff_isSome.mp hD, hA]
    rfl

/-! ### The representatives -/

/-- A representative of `y` is in the class `y`. -/
theorem rep_spec {y : Fin k} {x : Fin m₀ ⊕ Fin m₁} (hr : rep hat y = some x) :
    hat x = some y :=
  of_decide_eq_true (List.find?_some (p := fun x => decide (hat x = some y)) hr)

/-- A numbered class has a representative. -/
theorem rep_exists {x : Fin m₀ ⊕ Fin m₁} {y : Fin k} (hx : hat x = some y) :
    ∃ x', rep hat y = some x' := by
  have hmem : x ∈ (List.finRange m₀).map Sum.inl ++ (List.finRange m₁).map Sum.inr := by
    cases x with
    | inl r => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r))
    | inr r => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange r))
  have hs : (rep hat y).isSome = true := List.find?_isSome.mpr ⟨x, hmem, decide_eq_true hx⟩
  cases e : rep hat y with
  | none => rw [e] at hs; exact absurd hs (fun h' => nomatch h')
  | some x' => exact ⟨x', rfl⟩

/-! ### Facts about `Hyp` -/

section HypFacts

variable (h : Hyp A₀ A₁ D₀ D₁ hat)
include h

/-- On a shared node the controls of `A₀` and `A₁` agree. -/
theorem ctrl_shared {v : Nat} {c₀ c₁ : Ctrl} (h0 : A₀.ctrl v = some c₀)
    (h1 : A₁.ctrl v = some c₁) : c₀ = c₁ := by
  have e := h.ctrl_eq v
  rw [PlG.compCtrl_of_some D₀ A₀ h0, PlG.compCtrl_of_some D₁ A₁ h1] at e
  exact Option.some.inj e

/-- A node of `V₁ − V₂` is a node of `D₀`, with its control. -/
theorem D₀_ctrl_of_V₁ {v : Nat} {c : Ctrl} (h0 : A₀.ctrl v = none)
    (h1 : A₁.ctrl v = some c) : D₀.ctrl v = some c := by
  have e := h.ctrl_eq v
  rw [PlG.compCtrl_of_none D₀ A₀ h0, PlG.compCtrl_of_some D₁ A₁ h1] at e
  exact e

/-- A node of `V₀ − V₂` is a node of `D₁`, with its control. -/
theorem D₁_ctrl_of_V₀ {v : Nat} {c : Ctrl} (h0 : A₀.ctrl v = some c)
    (h1 : A₁.ctrl v = none) : D₁.ctrl v = some c := by
  have e := h.ctrl_eq v
  rw [PlG.compCtrl_of_some D₀ A₀ h0, PlG.compCtrl_of_none D₁ A₁ h1] at e
  exact e.symm

/-- `Gen`-related roots have the same parent in `(D₀, D₁)`. -/
theorem dprnt_gen (x y : Fin m₀ ⊕ Fin m₁) (g : Gen A₀ A₁ x y) :
    Sum.elim (fun r => D₀.prnt (.inl r)) (fun r => D₁.prnt (.inl r)) x =
      Sum.elim (fun r => D₀.prnt (.inl r)) (fun r => D₁.prnt (.inl r)) y := by
  cases x with
  | inl r₀ =>
    cases y with
    | inl _ => exact False.elim g
    | inr r₁ =>
      obtain ⟨w, hw, e0, e1⟩ := g
      have pe := h.prnt_eq w
      rw [compPrnt_lift_of_place D₀ A₀ (fun v hv => (hw v hv).1),
        compPrnt_lift_of_place D₁ A₁ (fun v hv => (hw v hv).2), e0, e1] at pe
      exact pe
  | inr _ => exact False.elim g

/-- `≅`-related roots have the same parent in `(D₀, D₁)`. -/
theorem dprnt_eqv {x y : Fin m₀ ⊕ Fin m₁} (e : Eqv (Gen A₀ A₁) x y) :
    Sum.elim (fun r => D₀.prnt (.inl r)) (fun r => D₁.prnt (.inl r)) x =
      Sum.elim (fun r => D₀.prnt (.inl r)) (fun r => D₁.prnt (.inl r)) y :=
  Eqv.kernel _ (dprnt_gen h) e

/-- A root of `m′₀ + m′₁` is numbered by `hat`. -/
theorem hat_of_inM {x : Fin m₀ ⊕ Fin m₁} (hx : InM A₀ A₁ D₀ D₁ x = true) :
    ∃ y, hat x = some y := by
  have e := h.hat_some x
  rw [hx] at e
  cases ex : hat x with
  | none => rw [ex] at e; exact absurd e (fun h' => nomatch h')
  | some y => exact ⟨y, rfl⟩

/-- `B` sends the class of `x` where `(D₀, D₁)` sends `x`. -/
theorem topPrnt_hat {x : Fin m₀ ⊕ Fin m₁} {y : Fin k} (hx : hat x = some y) :
    topPrnt A₁ D₀ D₁ hat (.inl y) =
      Sum.elim (fun r => D₀.prnt (.inl r)) (fun r => D₁.prnt (.inl r)) x := by
  obtain ⟨x', hr⟩ := rep_exists hx
  have e := dprnt_eqv h (h.hat_ker x' x y (rep_spec hr) hx)
  show (match rep hat y with
    | some (.inl r) => D₀.prnt (.inl r)
    | some (.inr r) => D₁.prnt (.inl r)
    | none => (Sum.inl 0 : Nat ⊕ Fin p)) = _
  rw [hr]
  cases x' with
  | inl r => exact e
  | inr r => exact e

/-- `B` on the orphan's root of a root `x` of `m′₀ + m′₁`: `x`'s parent in `(D₀, D₁)`. -/
theorem lift_top_orph {x : Fin m₀ ⊕ Fin m₁} (hx : InM A₀ A₁ D₀ D₁ x = true) :
    lift (top h) (orph hat (some x)) =
      Sum.elim (fun r => D₀.prnt (.inl r)) (fun r => D₁.prnt (.inl r)) x := by
  obtain ⟨y, hy⟩ := hat_of_inM h hx
  rw [orph_of_hat hy]
  exact topPrnt_hat h hy

/-- **`B₀ ∘ A₀` and `B₁ ∘ A₁` agree on the places of `A₀`** (TR-580 Lemma 17.2,
    the six cases for `w ∈ ℓ ⊎ V₀`). -/
theorem leg_comp_place (w : Fin ℓ ⊕ Nat) (hw : ∀ v, w = .inr v → A₀.ctrl v ≠ none) :
    compPrnt (leg h) A₀ w = compPrnt (leg h.swap) A₁ w := by
  rw [compPrnt_lift_of_place _ _ hw]
  have pe := h.prnt_eq w
  rw [compPrnt_lift_of_place _ _ hw] at pe
  -- `w ∈ ℓ ⊎ V₂`, a shared place
  have shared : (∀ v, w = .inr v → A₁.ctrl v ≠ none) →
      lift (leg h) (A₀.prnt w) = compPrnt (leg h.swap) A₁ w := by
    intro hw1
    rw [compPrnt_lift_of_place _ _ hw1]
    rw [compPrnt_lift_of_place _ _ hw1] at pe
    cases e0 : A₀.prnt w with
    | inl u₀ =>
      rw [e0] at pe
      cases e1 : A₁.prnt w with
      | inl u₁ =>
        rw [e1] at pe
        show Sum.inl u₀ = Sum.inl u₁
        rw [Sum.inl.inj pe]
      | inr r₁ =>
        rw [e1] at pe
        show Sum.inl u₀ = legBody A₀ D₁ (fun x => hat x.swap) (.inl r₁)
        exact (legBody_keep pe.symm (A₀.closed w u₀ hw e0)).symm
    | inr r₀ =>
      rw [e0] at pe
      cases e1 : A₁.prnt w with
      | inl u₁ =>
        rw [e1] at pe
        show legBody A₁ D₀ hat (.inl r₀) = .inl u₁
        exact legBody_keep pe (A₁.closed w u₁ hw1 e1)
      | inr r₁ =>
        rw [e1] at pe
        show legBody A₁ D₀ hat (.inl r₀) = legBody A₀ D₁ (fun x => hat x.swap) (.inl r₁)
        have hu : ∀ u, D₀.prnt (.inl r₀) = .inl u → A₀.ctrl u = none ∧ A₁.ctrl u = none :=
          fun u eu =>
            ⟨ctrl_none_of_disjoint_right h.d₀
                (D₀.closed (.inl r₀) u (fun _ h' => nomatch h') eu),
              ctrl_none_of_disjoint_right h.d₁
                (D₁.closed (.inl r₁) u (fun _ h' => nomatch h') (pe.symm.trans eu))⟩
        rw [legBody_orph (fun u eu => (hu u eu).2),
          legBody_orph (fun u eu => (hu u (pe.trans eu)).1)]
        exact orph_congr
          (h.hat_gen (.inl r₀) (.inr r₁) ⟨w, fun v hv => ⟨hw v hv, hw1 v hv⟩, e0, e1⟩)
  cases w with
  | inl s => exact shared (fun _ h' => nomatch h')
  | inr v =>
    cases h1 : A₁.ctrl v with
    | some c₁ =>
      exact shared (fun v' hv' => by cases hv'; rw [h1]; exact fun h' => nomatch h')
    | none =>
      -- `w ∈ V₀ − V₂`
      cases h0 : A₀.ctrl v with
      | none => exact absurd h0 (hw v rfl)
      | some c₀ =>
        have hD1 : D₁.ctrl v = some c₀ := D₁_ctrl_of_V₀ h h0 h1
        rw [PlG.compPrnt_of_none _ _ h1] at pe
        rw [PlG.compPrnt_of_none _ _ h1]
        show _ = legPrnt A₁ A₀ D₁ (fun x => hat x.swap) (.inr v)
        rw [legPrnt_of_node ((legCtrl_of_none h1).trans h0)]
        cases e0 : A₀.prnt (.inr v) with
        | inl u =>
          rw [e0] at pe
          show Sum.inl u = _
          exact (legBody_keep pe.symm (A₀.closed (.inr v) u hw e0)).symm
        | inr r =>
          rw [e0] at pe
          show legBody A₁ D₀ hat (.inl r) = _
          have hvD : ∀ x, (Sum.inr v : Fin m₁ ⊕ Nat) = .inr x → D₁.ctrl x ≠ none :=
            fun x hx => by cases hx; rw [hD1]; exact fun h' => nomatch h'
          have hu : ∀ u, D₀.prnt (.inl r) = .inl u → A₀.ctrl u = none ∧ A₁.ctrl u = none :=
            fun u eu =>
              ⟨ctrl_none_of_disjoint_right h.d₀
                  (D₀.closed (.inl r) u (fun _ h' => nomatch h') eu),
                ctrl_none_of_disjoint_right h.d₁
                  (D₁.closed (.inr v) u hvD (pe.symm.trans eu))⟩
          have ea : anchor A₀ (Sum.inr v : Fin m₁ ⊕ Nat) = some (.inr r) := by
            show (match A₀.prnt (.inr v) with
              | .inr r => some (Sum.inr r : Fin m₁ ⊕ Fin m₀)
              | .inl _ => none) = _
            rw [e0]
          rw [legBody_orph (fun u eu => (hu u eu).2),
            legBody_orph (fun u eu => (hu u (pe.trans eu)).1), ea]
          exact orph_congr rfl

end HypFacts

/-- Taking the pair the other way round twice gives back `B₀`. -/
theorem leg_swap_swap (h : Hyp A₀ A₁ D₀ D₁ hat) : leg h.swap.swap = leg h := by
  have e : (fun x => (fun x => hat x.swap) x.swap) = hat :=
    funext fun x => congrArg hat (Sum.swap_swap x)
  exact PlG.ext rfl (congrArg (legPrnt A₀ A₁ D₀) e)

end Cand

/-! ## Lemma 17.2 -/

/-- **`(B₀, B₁)` is a bound for `(A₀, A₁)`.** -/
theorem leg_bound (h : Hyp A₀ A₁ D₀ D₁ hat) : (PLG S).IsBound A₀ A₁ (leg h) (leg h.swap) := by
  have d0 : A₀.Disjoint (leg h) := by
    intro v ⟨hv, hl⟩
    cases h0 : A₀.ctrl v with
    | none => exact hv h0
    | some c => exact hl (Cand.legCtrl_of_some h0)
  have d1 : A₁.Disjoint (leg h.swap) := by
    intro v ⟨hv, hl⟩
    cases h1 : A₁.ctrl v with
    | none => exact hv h1
    | some c => exact hl (Cand.legCtrl_of_some h1)
  refine ⟨(leg h).comp A₀ d0, ⟨d0, rfl⟩, ⟨d1, ?_⟩⟩
  apply PlG.ext
  · funext v
    show compCtrl (leg h) A₀ v = compCtrl (leg h.swap) A₁ v
    cases h0 : A₀.ctrl v with
    | some c₀ =>
      rw [PlG.compCtrl_of_some _ _ h0]
      cases h1 : A₁.ctrl v with
      | some c₁ => rw [PlG.compCtrl_of_some _ _ h1, Cand.ctrl_shared h h0 h1]
      | none =>
        rw [PlG.compCtrl_of_none _ _ h1]
        exact ((Cand.legCtrl_of_none h1).trans h0).symm
    | none =>
      rw [PlG.compCtrl_of_none _ _ h0]
      cases h1 : A₁.ctrl v with
      | some c₁ =>
        rw [PlG.compCtrl_of_some _ _ h1]
        exact (Cand.legCtrl_of_none h0).trans h1
      | none =>
        rw [PlG.compCtrl_of_none _ _ h1]
        exact ((Cand.legCtrl_of_none h0).trans h1).trans ((Cand.legCtrl_of_none h1).trans h0).symm
  · funext w
    show compPrnt (leg h) A₀ w = compPrnt (leg h.swap) A₁ w
    cases w with
    | inl s => exact Cand.leg_comp_place h (.inl s) (fun _ h' => nomatch h')
    | inr v =>
      cases h0 : A₀.ctrl v with
      | some c₀ =>
        exact Cand.leg_comp_place h (.inr v)
          (fun v' hv' => by cases hv'; rw [h0]; exact fun h' => nomatch h')
      | none =>
        cases h1 : A₁.ctrl v with
        | some c₁ =>
          have e := Cand.leg_comp_place h.swap (.inr v)
            (fun v' hv' => by cases hv'; rw [h1]; exact fun h' => nomatch h')
          rw [Cand.leg_swap_swap h] at e
          exact e.symm
        | none =>
          rw [PlG.compPrnt_of_none _ _ h0, PlG.compPrnt_of_none _ _ h1]
          show legPrnt A₀ A₁ D₀ hat (.inr v) = legPrnt A₁ A₀ D₁ (fun x => hat x.swap) (.inr v)
          rw [Cand.legPrnt_of_junk ((Cand.legCtrl_of_none h0).trans h1),
            Cand.legPrnt_of_junk ((Cand.legCtrl_of_none h1).trans h0)]

/-- **`B ∘ B₀ = D₀`.** -/
theorem top_leg (h : Hyp A₀ A₁ D₀ D₁ hat) : (PLG S).Comp (top h) (leg h) D₀ := by
  have hd : (leg h).Disjoint (top h) := by
    intro v ⟨hl, ht⟩
    cases h1 : A₁.ctrl v with
    | some c => exact ht (Cand.topCtrl_of_some h1)
    | none =>
      cases h0 : A₀.ctrl v with
      | some c => exact hl (Cand.legCtrl_of_some h0)
      | none => exact hl ((Cand.legCtrl_of_none h0).trans h1)
  refine ⟨hd, ?_⟩
  apply PlG.ext
  · funext v
    show D₀.ctrl v = compCtrl (top h) (leg h) v
    cases h0 : A₀.ctrl v with
    | some c₀ =>
      have hD : D₀.ctrl v = none :=
        Cand.ctrl_none_of_disjoint_left h.d₀ (by rw [h0]; exact fun h' => nomatch h')
      rw [PlG.compCtrl_of_none (top h) (leg h) (Cand.legCtrl_of_some h0), hD]
      show none = topCtrl A₁ D₀ v
      cases h1 : A₁.ctrl v with
      | some c₁ => exact (Cand.topCtrl_of_some h1).symm
      | none => exact ((Cand.topCtrl_of_none h1).trans hD).symm
    | none =>
      cases h1 : A₁.ctrl v with
      | some c₁ =>
        rw [PlG.compCtrl_of_some (top h) (leg h) ((Cand.legCtrl_of_none h0).trans h1)]
        exact Cand.D₀_ctrl_of_V₁ h h0 h1
      | none =>
        rw [PlG.compCtrl_of_none (top h) (leg h) ((Cand.legCtrl_of_none h0).trans h1)]
        exact (Cand.topCtrl_of_none h1).symm
  · funext w
    show D₀.prnt w = compPrnt (top h) (leg h) w
    cases w with
    | inl r =>
      show D₀.prnt (.inl r) = lift (top h) (legBody A₁ D₀ hat (.inl r))
      have orphCase : (∀ u, D₀.prnt (.inl r) = .inl u → A₁.ctrl u = none) →
          D₀.prnt (.inl r) = lift (top h) (legBody A₁ D₀ hat (.inl r)) := by
        intro hu
        rw [Cand.legBody_orph hu]
        exact (Cand.lift_top_orph h (x := .inl r) (Cand.outer_of fun u eu =>
          ⟨D₀.closed (.inl r) u (fun _ h' => nomatch h') eu, hu u eu⟩)).symm
      cases e : D₀.prnt (.inl r) with
      | inl u =>
        cases hu : A₁.ctrl u with
        | some c =>
          rw [Cand.legBody_keep e (by rw [hu]; exact fun h' => nomatch h')]
          rfl
        | none =>
          rw [← e]
          exact orphCase (fun u' eu' => by rw [e] at eu'; cases eu'; exact hu)
      | inr q =>
        rw [← e]
        exact orphCase (fun u' eu' => by rw [e] at eu'; cases eu')
    | inr v =>
      show D₀.prnt (.inr v) = compPrnt (top h) (leg h) (.inr v)
      cases h0 : A₀.ctrl v with
      | some c₀ =>
        have hD : D₀.ctrl v = none :=
          Cand.ctrl_none_of_disjoint_left h.d₀ (by rw [h0]; exact fun h' => nomatch h')
        have ht : topCtrl A₁ D₀ v = none := by
          cases h1 : A₁.ctrl v with
          | some c => exact Cand.topCtrl_of_some h1
          | none => exact (Cand.topCtrl_of_none h1).trans hD
        rw [PlG.compPrnt_of_none (top h) (leg h) (Cand.legCtrl_of_some h0), D₀.junk v hD]
        show Sum.inl v = topPrnt A₁ D₀ D₁ hat (.inr v)
        rw [Cand.topPrnt_of_junk ht]
      | none =>
        cases h1 : A₁.ctrl v with
        | none =>
          rw [PlG.compPrnt_of_none (top h) (leg h) ((Cand.legCtrl_of_none h0).trans h1)]
          show D₀.prnt (.inr v) = topPrnt A₁ D₀ D₁ hat (.inr v)
          cases hD : D₀.ctrl v with
          | none => rw [D₀.junk v hD, Cand.topPrnt_of_junk ((Cand.topCtrl_of_none h1).trans hD)]
          | some c => rw [Cand.topPrnt_of_node ((Cand.topCtrl_of_none h1).trans hD)]
        | some c₁ =>
          -- `v ∈ V₁ − V₂`
          have hl : legCtrl A₀ A₁ v = some c₁ := (Cand.legCtrl_of_none h0).trans h1
          have hD : D₀.ctrl v = some c₁ := Cand.D₀_ctrl_of_V₁ h h0 h1
          rw [PlG.compPrnt_of_some (top h) (leg h) hl]
          show D₀.prnt (.inr v) = lift (top h) (legPrnt A₀ A₁ D₀ hat (.inr v))
          rw [Cand.legPrnt_of_node hl]
          have pe := h.prnt_eq (.inr v)
          rw [PlG.compPrnt_of_none D₀ A₀ h0, PlG.compPrnt_of_some D₁ A₁ h1] at pe
          cases e1 : A₁.prnt (.inr v) with
          | inl u' =>
            rw [e1] at pe
            rw [Cand.legBody_keep pe (A₁.closed (.inr v) u'
              (fun x hx => by cases hx; rw [h1]; exact fun h' => nomatch h') e1)]
            exact pe
          | inr r₁ =>
            rw [e1] at pe
            have ea : anchor A₁ (Sum.inr v : Fin m₀ ⊕ Nat) = some (.inr r₁) := by
              show (match A₁.prnt (.inr v) with
                | .inr r => some (Sum.inr r : Fin m₀ ⊕ Fin m₁)
                | .inl _ => none) = _
              rw [e1]
            have hvD : ∀ x, (Sum.inr v : Fin m₀ ⊕ Nat) = .inr x → D₀.ctrl x ≠ none :=
              fun x hx => by cases hx; rw [hD]; exact fun h' => nomatch h'
            have orphCase : (∀ u, D₀.prnt (.inr v) = .inl u → A₁.ctrl u = none) →
                D₀.prnt (.inr v) = lift (top h) (legBody A₁ D₀ hat (.inr v)) := by
              intro hu
              rw [Cand.legBody_orph hu, ea, Cand.lift_top_orph h (x := .inr r₁) (Cand.outer_of fun u eu =>
                ⟨D₁.closed (.inl r₁) u (fun _ h' => nomatch h') eu,
                  Cand.ctrl_none_of_disjoint_right h.d₀ (D₀.closed (.inr v) u hvD (pe.trans eu))⟩)]
              exact pe
            cases e : D₀.prnt (.inr v) with
            | inl u =>
              cases hu : A₁.ctrl u with
              | some c =>
                rw [Cand.legBody_keep e (by rw [hu]; exact fun h' => nomatch h')]
                rfl
              | none =>
                rw [← e]
                exact orphCase (fun u' eu' => by rw [e] at eu'; cases eu'; exact hu)
            | inr q =>
              rw [← e]
              exact orphCase (fun u' eu' => by rw [e] at eu'; cases eu')

end PlaceRPO

end Bigraph.Concrete

