/-
  **Theorem 7.8: RPOs in place graphs** ([JM04, §7,
  §17.1]).  Whenever a pair of concrete place graphs has a bound, it
  has an RPO relative to that bound: Construction 7.7
  (`Bigraph/Concrete/PlaceRPO.lean`), with the shared interface numbered by
  `classes` (`Bigraph/Concrete/Classes.lean`).
-/
import Bigraph.Concrete.PlaceRPOCand
import Bigraph.Concrete.PlaceRPOUniv

set_option autoImplicit false

namespace Bigraph.Concrete

namespace PlaceRPO

open PlG

variable {Ctrl : Type} {S : Sig Ctrl} {ℓ m₀ m₁ p k : Nat}
  {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {D₀ : PlG S m₀ p} {D₁ : PlG S m₁ p}
  {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin k)}


/-- The candidate `(B₀, B₁, B)`. -/
def cand (h : Hyp A₀ A₁ D₀ D₁ hat) : (PLG S).RelBound A₀ A₁ D₀ D₁ where
  obj := k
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
theorem cand_rpo (h : Hyp A₀ A₁ D₀ D₁ hat) : (PLG S).IsRPO (cand h) := by
  intro K
  obtain ⟨j, hj, hu⟩ := leg_univ h K.h₀ K.h₁ K.h K.bound K.c₀ K.c₁
  exact ⟨j, hj, fun j' hj' => hu j' hj'⟩

/-! ## Numbering the classes -/

/-- A shared place, decided. -/
def sharedB (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (r₀ : Fin m₀) (r₁ : Fin m₁) :
    Fin ℓ ⊕ Nat → Bool
  | .inl s => decide (A₀.prnt (.inl s) = .inr r₀) && decide (A₁.prnt (.inl s) = .inr r₁)
  | .inr v => (A₀.ctrl v).isSome && (A₁.ctrl v).isSome &&
      decide (A₀.prnt (.inr v) = .inr r₀) && decide (A₁.prnt (.inr v) = .inr r₁)

theorem sharedB_iff (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (r₀ : Fin m₀) (r₁ : Fin m₁) :
    ∀ w, sharedB A₀ A₁ r₀ r₁ w = true ↔ SharedAt A₀ A₁ r₀ r₁ w
  | .inl s => by
      simp only [sharedB, SharedAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨h₀, h₁⟩ => ⟨(fun _ h => nomatch h), h₀, h₁⟩, fun ⟨_, h₀, h₁⟩ => ⟨h₀, h₁⟩⟩
  | .inr v => by
      simp only [sharedB, SharedAt, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_ne_none]
      constructor
      · intro ⟨⟨⟨h₀, h₁⟩, e₀⟩, e₁⟩
        exact ⟨(fun v' hv => by cases hv; exact ⟨h₀, h₁⟩), e₀, e₁⟩
      · intro ⟨hv, e₀, e₁⟩
        exact ⟨⟨hv v rfl, e₀⟩, e₁⟩

/-- The generating pairs, decided, the nodes of `A₀` lying below `N`. -/
def genB (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (N : Nat) :
    Fin m₀ ⊕ Fin m₁ → Fin m₀ ⊕ Fin m₁ → Bool
  | .inl r₀, .inr r₁ =>
      ((List.finRange ℓ).map Sum.inl ++ (List.range N).map Sum.inr).any (sharedB A₀ A₁ r₀ r₁)
  | _, _ => false

theorem genB_iff (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (N : Nat)
    (hN : ∀ v, N ≤ v → A₀.ctrl v = none) :
    ∀ x y, genB A₀ A₁ N x y = true ↔ Gen A₀ A₁ x y
  | .inl r₀, .inr r₁ => by
      show (_ : List _).any _ = true ↔ ∃ w, SharedAt A₀ A₁ r₀ r₁ w
      rw [List.any_eq_true]
      constructor
      · intro ⟨w, _, hw⟩
        exact ⟨w, (sharedB_iff A₀ A₁ r₀ r₁ w).mp hw⟩
      · intro ⟨w, hw⟩
        refine ⟨w, ?_, (sharedB_iff A₀ A₁ r₀ r₁ w).mpr hw⟩
        cases w with
        | inl s => exact List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
        | inr v =>
            refine List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr ?_, rfl⟩)
            exact Nat.lt_of_not_le fun hle => (hw.1 v rfl).1 (hN v hle)
  | .inl _, .inl _ => ⟨fun h => (by cases h), fun h => False.elim h⟩
  | .inr _, .inl _ => ⟨fun h => (by cases h), fun h => False.elim h⟩
  | .inr _, .inr _ => ⟨fun h => (by cases h), fun h => False.elim h⟩

/-- A subtype of a finite type, picked out by a test, is finite. -/
def finTest {A : Type} (a : Finite A) (P : A → Bool) : Finite {x // P x = true} where
  elems := a.elems.filterMap fun x => if h : P x = true then some ⟨x, h⟩ else none
  complete := by
    intro x
    refine List.mem_filterMap.mpr ⟨x.val, a.complete x.val, ?_⟩
    rw [dif_pos x.property]
  nodup := by
    have key : ∀ (x : A) (y : {x // P x = true}),
        (if h : P x = true then some ⟨x, h⟩ else none) = some y → y.val = x := by
      intro x y hx
      by_cases h : P x = true
      · rw [dif_pos h] at hx; cases hx; rfl
      · rw [dif_neg h] at hx; cases hx
    exact List.Pairwise.filterMap _
      (fun x x' hne y hy y' hy' heq => hne ((key x y hy).symm.trans
        ((congrArg Subtype.val heq).trans (key x' y' hy')))) a.nodup
  decEq := fun x y =>
    letI := a.decEq
    decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

/-- An equivalence carried along a map. -/
theorem Eqv.map {U W : Type} {R : U → U → Prop} {R' : W → W → Prop} (f : U → W)
    (hR : ∀ a b, R a b → R' (f a) (f b)) {x y : U} (e : Eqv R x y) : Eqv R' (f x) (f y) := by
  induction e with
  | rel h => exact .rel (hR _ _ h)
  | refl x => exact .refl (f x)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- A shared place's two roots have one parent in the bound. -/
theorem bound_at_shared (prnt_eq : ∀ w, compPrnt D₀ A₀ w = compPrnt D₁ A₁ w) {r₀ : Fin m₀} {r₁ : Fin m₁}
    {w : Fin ℓ ⊕ Nat} (hw : SharedAt A₀ A₁ r₀ r₁ w) :
    D₀.prnt (.inl r₀) = D₁.prnt (.inl r₁) := by
  obtain ⟨hn, e₀, e₁⟩ := hw
  have h := prnt_eq w
  cases w with
  | inl s =>
      change lift D₀ (A₀.prnt (.inl s)) = lift D₁ (A₁.prnt (.inl s)) at h
      rw [e₀, e₁] at h
      exact h
  | inr v =>
      obtain ⟨h₀, h₁⟩ := hn v rfl
      cases hA₀ : A₀.ctrl v with
      | none => exact absurd hA₀ h₀
      | some c₀ =>
          cases hA₁ : A₁.ctrl v with
          | none => exact absurd hA₁ h₁
          | some c₁ =>
              rw [compPrnt_of_some D₀ A₀ hA₀, compPrnt_of_some D₁ A₁ hA₁, e₀, e₁] at h
              exact h

/-- **The roots of a shared place lie in `m′₀ + m′₁`**: their common parent
    in the bound is a root or a node outside the pair. -/
theorem gen_inM (d₀ : A₀.Disjoint D₀) (d₁ : A₁.Disjoint D₁)
    (prnt_eq : ∀ w, compPrnt D₀ A₀ w = compPrnt D₁ A₁ w) :
    ∀ x y, Gen A₀ A₁ x y → InM A₀ A₁ D₀ D₁ x = true ∧ InM A₀ A₁ D₀ D₁ y = true
  | .inl r₀, .inr r₁, ⟨w, hw⟩ => by
      have e := bound_at_shared prnt_eq hw
      show Outer D₀ A₁ (D₀.prnt (.inl r₀)) = true ∧ Outer D₁ A₀ (D₁.prnt (.inl r₁)) = true
      cases ht : D₀.prnt (.inl r₀) with
      | inr _ =>
          rw [← e, ht]
          exact ⟨rfl, rfl⟩
      | inl u =>
          have ht₁ : D₁.prnt (.inl r₁) = .inl u := e.symm.trans ht
          have hu₀ := D₀.closed (.inl r₀) u (fun _ h => nomatch h) ht
          have hu₁ := D₁.closed (.inl r₁) u (fun _ h => nomatch h) ht₁
          have nA₀ : A₀.ctrl u = none := by
            cases hA : A₀.ctrl u with
            | none => rfl
            | some _ => exact absurd ⟨(show A₀.ctrl u ≠ none by rw [hA]; exact fun h => nomatch h), hu₀⟩ (d₀ u)
          have nA₁ : A₁.ctrl u = none := by
            cases hA : A₁.ctrl u with
            | none => rfl
            | some _ => exact absurd ⟨(show A₁.ctrl u ≠ none by rw [hA]; exact fun h => nomatch h), hu₁⟩ (d₁ u)
          rw [ht₁]
          show ((D₀.ctrl u).isSome && (A₁.ctrl u).isNone) = true ∧
            ((D₁.ctrl u).isSome && (A₀.ctrl u).isNone) = true
          rw [nA₀, nA₁, Option.isSome_iff_ne_none.mpr hu₀, Option.isSome_iff_ne_none.mpr hu₁]
          exact ⟨rfl, rfl⟩
  | .inl _, .inl _, h => False.elim h
  | .inr _, .inl _, h => False.elim h
  | .inr _, .inr _, h => False.elim h

section Computed

variable (A₀ A₁ D₀ D₁)

/-- The classes of `≅` on `m′₀ + m′₁`, numbered by `classesOf`. -/
def boundCl :=
  classesOf (finTest (Finite.sum (Finite.ofFin m₀) (Finite.ofFin m₁)) (InM A₀ A₁ D₀ D₁))
    (fun a b => genB A₀ A₁ A₀.bound a.1 b.1)

/-- The number of new roots: the classes of `≅`. -/
def boundK : Nat := (boundCl A₀ A₁ D₀ D₁).1.1

/-- **The numbering `hat` of Construction 7.7, computed**: a shared root
    goes to its class, any other root to `none`. -/
def boundHat (x : Fin m₀ ⊕ Fin m₁) : Option (Fin (boundK A₀ A₁ D₀ D₁)) :=
  if h : InM A₀ A₁ D₀ D₁ x = true then some ((boundCl A₀ A₁ D₀ D₁).1.2 ⟨x, h⟩) else none

variable {A₀ A₁ D₀ D₁}

/-- **A bound gives the hypotheses of Construction 7.7** for the computed
    numbering `boundHat`. -/
theorem boundHyp (hD : (PLG S).IsBound A₀ A₁ D₀ D₁) :
    Hyp A₀ A₁ D₀ D₁ (boundHat A₀ A₁ D₀ D₁) := by
  obtain ⟨X, ⟨d₀, e₀⟩, ⟨d₁, e₁⟩⟩ := hD
  have heq : D₀.comp A₀ d₀ = D₁.comp A₁ d₁ := e₀.symm.trans e₁
  have ctrl_eq : ∀ v, compCtrl D₀ A₀ v = compCtrl D₁ A₁ v :=
    fun v => congrFun (congrArg PlG.ctrl heq) v
  have prnt_eq : ∀ w, compPrnt D₀ A₀ w = compPrnt D₁ A₁ w :=
    fun w => congrFun (congrArg PlG.prnt heq) w
  let P := InM A₀ A₁ D₀ D₁
  let c := (boundCl A₀ A₁ D₀ D₁).1.2
  have hsurj := (boundCl A₀ A₁ D₀ D₁).2.1
  have hker := (boundCl A₀ A₁ D₀ D₁).2.2
  have hN : ∀ v, A₀.bound ≤ v → A₀.ctrl v = none := A₀.bound_spec
  have hat_pos : ∀ x (h : P x = true), boundHat A₀ A₁ D₀ D₁ x = some (c ⟨x, h⟩) :=
    fun x h => dif_pos h
  have hat_neg : ∀ x, ¬ P x = true → boundHat A₀ A₁ D₀ D₁ x = none := fun x h => dif_neg h
  have hat_P : ∀ x y, boundHat A₀ A₁ D₀ D₁ x = some y → P x = true := by
    intro x y hx
    cases hP : P x with
    | true => rfl
    | false => rw [hat_neg x (by rw [hP]; exact Bool.false_ne_true)] at hx; cases hx
  refine ⟨d₀, d₁, ctrl_eq, prnt_eq, ?_, ?_, ?_, ?_⟩
  · intro x
    cases hP : P x with
    | true => rw [hat_pos x hP]; exact hP.symm
    | false => rw [hat_neg x (by rw [hP]; exact Bool.false_ne_true)]; exact hP.symm
  · intro x y hg
    obtain ⟨hx, hy⟩ := gen_inM d₀ d₁ prnt_eq x y hg
    rw [hat_pos x hx, hat_pos y hy]
    exact congrArg some ((hker ⟨x, hx⟩ ⟨y, hy⟩).mpr
      (.rel ((genB_iff A₀ A₁ A₀.bound hN x y).mpr hg)))
  · intro x x' y hx hx'
    have hPx := hat_P x y hx
    have hPx' := hat_P x' y hx'
    rw [hat_pos x hPx] at hx
    rw [hat_pos x' hPx'] at hx'
    have e : c ⟨x, hPx⟩ = c ⟨x', hPx'⟩ := Option.some.inj (hx.trans hx'.symm)
    exact Eqv.map Subtype.val (fun a b hab => (genB_iff A₀ A₁ A₀.bound hN a.1 b.1).mp hab)
      ((hker ⟨x, hPx⟩ ⟨x', hPx'⟩).mp e)
  · intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x.1, (hat_pos x.1 x.2).trans (congrArg some hx)⟩

/-- **A bound gives the hypotheses of Construction 7.7**: the classes of
    `≅` numbered by `classes` (`boundHyp`, as an `∃`). -/
theorem hyp_of_bound (hD : (PLG S).IsBound A₀ A₁ D₀ D₁) :
    ∃ (k : Nat) (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin k)), Hyp A₀ A₁ D₀ D₁ hat :=
  ⟨_, _, boundHyp hD⟩

end Computed

end PlaceRPO

/-- **TR-580 Theorem 7.8 (RPOs in place graphs)**: whenever a pair of
    concrete place graphs has a bound, it has an RPO relative to that bound,
    and Construction 7.7 builds one. -/
theorem plg_rpo {Ctrl : Type} {S : Sig Ctrl} {ℓ m₀ m₁ p : Nat} (A₀ : PlG S ℓ m₀)
    (A₁ : PlG S ℓ m₁) (D₀ : PlG S m₀ p) (D₁ : PlG S m₁ p) (hD : (PLG S).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (PLG S).RelBound A₀ A₁ D₀ D₁, (PLG S).IsRPO b := by
  obtain ⟨_, _, h⟩ := PlaceRPO.hyp_of_bound hD
  exact ⟨PlaceRPO.cand h, PlaceRPO.cand_rpo h⟩

end Bigraph.Concrete

