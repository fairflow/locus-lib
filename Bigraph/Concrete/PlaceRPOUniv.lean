/-
  **TR-580 Theorem 7.8, the universal property**: every other bound
  `(C₀, C₁, C)` for `(A₀, A₁)` relative to `(D₀, D₁)` has a unique mediator `Ĉ : m̂ → n`
  from the legs and top of Construction 7.7.  Proof after
  [JM04, §17.1] (proof of Theorem 7.8).

  Write `V₄` for the nodes of `C₀` that are not nodes of `A₁` (TR-580: the
  nodes of `Cᵢ` are `V₁₋ᵢ − V₂ ⊎ V₄`, those of `C` are `V₅`, `V₄ ⊎ V₅ = V₃`).
  The mediator `Ĉ` (`mediator`) has the nodes `V₄`, with `C₀`'s controls and
  parents, and sends a root `y` of `m̂` to `Cᵢ(r)` for the representative
  `⟨i, r⟩ = rep hat y` of `y`.  The auxiliary lemmas live in
  `PlaceRPO.Univ`, so that they cannot clash with those of the other files.
-/
import Bigraph.Concrete.PlaceRPO

set_option autoImplicit false

namespace Bigraph.Concrete

namespace PlaceRPO

open PlG

variable {Ctrl : Type} {S : Sig Ctrl} {ℓ m₀ m₁ p k : Nat}
  {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {D₀ : PlG S m₀ p} {D₁ : PlG S m₁ p}
  {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin k)}

/-- `j` mediates from `(B₀, B₁, B)` to `(C₀, C₁, C)`. -/
def MedTo (h : Hyp A₀ A₁ D₀ D₁ hat) {n : Nat} (C₀ : PlG S m₀ n) (C₁ : PlG S m₁ n)
    (C : PlG S n p) (j : PlG S k n) : Prop :=
  (PLG S).Comp j (leg h) C₀ ∧ (PLG S).Comp j (leg h.swap) C₁ ∧ (PLG S).Comp C j (top h)

section Mediator

variable {n : Nat} {C₀ : PlG S m₀ n} {C₁ : PlG S m₁ n} {C : PlG S n p}

/-! ## The pieces of the mediator -/

/-- Where `(C₀, C₁)` sends a root of `m₀ + m₁`: `Cᵢ(r)` for `⟨i, r⟩`. -/
def rootImg (C₀ : PlG S m₀ n) (C₁ : PlG S m₁ n) : Fin m₀ ⊕ Fin m₁ → Nat ⊕ Fin n
  | .inl r => C₀.prnt (.inl r)
  | .inr r => C₁.prnt (.inl r)

/-- The controls of `Ĉ`: the nodes `V₄`, those of `C₀` that are not nodes
    of `A₁`. -/
def medCtrl (A₁ : PlG S ℓ m₁) (C₀ : PlG S m₀ n) (v : Nat) : Option Ctrl :=
  match A₁.ctrl v with
  | some _ => none
  | none => C₀.ctrl v

/-- The parents of `Ĉ`: a root of `m̂` goes where `(C₀, C₁)` sends its
    representative, a node of `V₄` to its parent in `C₀`. -/
def medPrnt (A₁ : PlG S ℓ m₁) (C₀ : PlG S m₀ n) (C₁ : PlG S m₁ n)
    (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin k)) : Fin k ⊕ Nat → Nat ⊕ Fin n
  | .inl y => match rep hat y with
    | some x => rootImg C₀ C₁ x
    | none => .inl 0
  | .inr v => match medCtrl A₁ C₀ v with
    | some _ => C₀.prnt (.inr v)
    | none => .inl v

namespace Univ

/-! ## Generic facts -/

/-- A value `some a` is not `none`. -/
theorem some_ne_none' {α : Type} {o : Option α} {a : α} (h : o = some a) : o ≠ none := by
  rw [h]; exact fun h' => nomatch h'

/-- For disjoint `A`, `B`: a node of `B` is not a node of `A`. -/
theorem none_of_disjoint_snd {m n' n'' q : Nat} {A : PlG S m n'} {B : PlG S n'' q}
    (hd : A.Disjoint B) {v : Nat} (hB : B.ctrl v ≠ none) : A.ctrl v = none := by
  cases hA : A.ctrl v with
  | none => rfl
  | some c => exact (hd v ⟨some_ne_none' hA, hB⟩).elim

/-- For disjoint `A`, `B`: a node of `A` is not a node of `B`. -/
theorem none_of_disjoint_fst {m n' n'' q : Nat} {A : PlG S m n'} {B : PlG S n'' q}
    (hd : A.Disjoint B) {v : Nat} (hA : A.ctrl v ≠ none) : B.ctrl v = none := by
  cases hB : B.ctrl v with
  | none => rfl
  | some c => exact (hd v ⟨hA, some_ne_none' hB⟩).elim

/-- A node of `A` is a node of `B ∘ A`. -/
theorem compCtrl_ne_none_fst {m n' q : Nat} (B : PlG S n' q) (A : PlG S m n') {v : Nat}
    (h : A.ctrl v ≠ none) : compCtrl B A v ≠ none := by
  cases hA : A.ctrl v with
  | none => exact absurd hA h
  | some c => rw [compCtrl_of_some B A hA]; exact fun h' => nomatch h'

/-- A node of `B` is a node of `B ∘ A`. -/
theorem compCtrl_ne_none_snd {m n' q : Nat} (B : PlG S n' q) (A : PlG S m n') {v : Nat}
    (h : B.ctrl v ≠ none) : compCtrl B A v ≠ none := by
  cases hA : A.ctrl v with
  | none => rw [compCtrl_of_none B A hA]; exact h
  | some c => rw [compCtrl_of_some B A hA]; exact fun h' => nomatch h'

/-- A node outside the pair is a node of `D` and not of `A'`. -/
theorem outer_node {m m' : Nat} {D : PlG S m p} {A' : PlG S ℓ m'} {u : Nat}
    (h : Outer D A' (.inl u) = true) : D.ctrl u ≠ none ∧ A'.ctrl u = none := by
  change ((D.ctrl u).isSome && (A'.ctrl u).isNone) = true at h
  cases hD : D.ctrl u with
  | none => rw [hD] at h; exact nomatch h
  | some c =>
    cases hA : A'.ctrl u with
    | none => exact ⟨(fun h' => nomatch h'), rfl⟩
    | some c' => rw [hD, hA] at h; exact nomatch h

/-- A node of `D` and not of `A'` is outside the pair. -/
theorem outer_of_node {m m' : Nat} {D : PlG S m p} {A' : PlG S ℓ m'} {u : Nat}
    (hD : D.ctrl u ≠ none) (hA : A'.ctrl u = none) : Outer D A' (.inl u) = true := by
  change ((D.ctrl u).isSome && (A'.ctrl u).isNone) = true
  cases hD' : D.ctrl u with
  | none => exact absurd hD' hD
  | some c => rw [hA]; rfl

/-! ## Unfolding the construction -/

/-- `B₀` has no node in `V₀`. -/
theorem legCtrl_of_some' {v : Nat} {c : Ctrl} (h : A₀.ctrl v = some c) :
    legCtrl A₀ A₁ v = none := by
  unfold legCtrl; rw [h]

/-- Off `V₀`, `B₀` has the controls of `A₁`. -/
theorem legCtrl_of_none' {v : Nat} (h : A₀.ctrl v = none) : legCtrl A₀ A₁ v = A₁.ctrl v := by
  unfold legCtrl; rw [h]

/-- A node of `B₀` is in `V₁ − V₂`. -/
theorem legCtrl_ne_none' {v : Nat} (h : legCtrl A₀ A₁ v ≠ none) :
    A₀.ctrl v = none ∧ A₁.ctrl v ≠ none := by
  cases hA : A₀.ctrl v with
  | some c => exact absurd (legCtrl_of_some' hA) h
  | none => exact ⟨rfl, fun h' => h ((legCtrl_of_none' hA).trans h')⟩

/-- `B₀` on a node: `legBody`. -/
theorem legPrnt_of_node' {v : Nat} {c : Ctrl} (h : legCtrl A₀ A₁ v = some c) :
    legPrnt A₀ A₁ D₀ hat (.inr v) = legBody A₁ D₀ hat (.inr v) := by
  show (match legCtrl A₀ A₁ v with
    | some _ => legBody A₁ D₀ hat (.inr v)
    | none => (Sum.inl v : Nat ⊕ Fin k)) = _
  rw [h]

/-- `legBody` keeps a `D₀`-parent in `V₁`. -/
theorem legBody_of_inner {w : Fin m₀ ⊕ Nat} {u : Nat} {c : Ctrl} (hp : D₀.prnt w = .inl u)
    (hA : A₁.ctrl u = some c) : legBody A₁ D₀ hat w = .inl u := by
  unfold legBody
  rw [hp]
  show (if (A₁.ctrl u).isSome then Sum.inl u else orph hat (anchor A₁ w)) = _
  rw [hA]
  rfl

/-- `legBody` orphans a place whose `D₀`-parent is outside the pair. -/
theorem legBody_of_outer {w : Fin m₀ ⊕ Nat} (ho : Outer D₀ A₁ (D₀.prnt w) = true) :
    legBody A₁ D₀ hat w = orph hat (anchor A₁ w) := by
  unfold legBody
  cases hp : D₀.prnt w with
  | inr _ => rfl
  | inl u =>
    rw [hp] at ho
    show (if (A₁.ctrl u).isSome then Sum.inl u else orph hat (anchor A₁ w)) = _
    rw [(outer_node ho).2]
    rfl

/-- The orphan's root of `x`, numbered by `hat`. -/
theorem orph_some' {x : Fin m₀ ⊕ Fin m₁} {y : Fin k} (hy : hat x = some y) :
    orph hat (some x) = .inr y := by
  show (match hat x with
    | some y => (Sum.inr y : Nat ⊕ Fin k)
    | none => .inl 0) = _
  rw [hy]

/-- `B` has no node in `V₁`. -/
theorem topCtrl_of_some' {v : Nat} {c : Ctrl} (h : A₁.ctrl v = some c) :
    topCtrl A₁ D₀ v = none := by
  unfold topCtrl; rw [h]

/-- Off `V₁`, `B` has the controls of `D₀`. -/
theorem topCtrl_of_none' {v : Nat} (h : A₁.ctrl v = none) : topCtrl A₁ D₀ v = D₀.ctrl v := by
  unfold topCtrl; rw [h]

/-- `B` on a node: `D₀`'s parent. -/
theorem topPrnt_of_node' {v : Nat} {c : Ctrl} (h : topCtrl A₁ D₀ v = some c) :
    topPrnt A₁ D₀ D₁ hat (.inr v) = D₀.prnt (.inr v) := by
  show (match topCtrl A₁ D₀ v with
    | some _ => D₀.prnt (.inr v)
    | none => (Sum.inl v : Nat ⊕ Fin p)) = _
  rw [h]

/-- `B` on a non-node: itself. -/
theorem topPrnt_of_junk' {v : Nat} (h : topCtrl A₁ D₀ v = none) :
    topPrnt A₁ D₀ D₁ hat (.inr v) = .inl v := by
  show (match topCtrl A₁ D₀ v with
    | some _ => D₀.prnt (.inr v)
    | none => (Sum.inl v : Nat ⊕ Fin p)) = _
  rw [h]

/-- `B` on a root whose representative is `⟨0, r⟩`: `D₀(r)`. -/
theorem topPrnt_rep_inl {y : Fin k} {r : Fin m₀} (h : rep hat y = some (.inl r)) :
    topPrnt A₁ D₀ D₁ hat (.inl y) = D₀.prnt (.inl r) := by
  show (match rep hat y with
    | some (.inl r) => D₀.prnt (.inl r)
    | some (.inr r) => D₁.prnt (.inl r)
    | none => (Sum.inl 0 : Nat ⊕ Fin p)) = _
  rw [h]

/-- `B` on a root whose representative is `⟨1, r⟩`: `D₁(r)`. -/
theorem topPrnt_rep_inr {y : Fin k} {r : Fin m₁} (h : rep hat y = some (.inr r)) :
    topPrnt A₁ D₀ D₁ hat (.inl y) = D₁.prnt (.inl r) := by
  show (match rep hat y with
    | some (.inl r) => D₀.prnt (.inl r)
    | some (.inr r) => D₁.prnt (.inl r)
    | none => (Sum.inl 0 : Nat ⊕ Fin p)) = _
  rw [h]

/-! ## The representatives -/

/-- A representative of `y` is in the class `y`. -/
theorem rep_spec' {y : Fin k} {x : Fin m₀ ⊕ Fin m₁} (hr : rep hat y = some x) :
    hat x = some y :=
  of_decide_eq_true (List.find?_some (p := fun x => decide (hat x = some y)) hr)

/-- A numbered class has a representative. -/
theorem rep_exists' {x : Fin m₀ ⊕ Fin m₁} {y : Fin k} (hx : hat x = some y) :
    ∃ x', rep hat y = some x' := by
  cases hr : rep hat y with
  | some x' => exact ⟨x', rfl⟩
  | none =>
    have hmem : x ∈ (List.finRange m₀).map Sum.inl ++ (List.finRange m₁).map Sum.inr := by
      cases x with
      | inl r => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r))
      | inr r => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange r))
    exact absurd (decide_eq_true hx) (List.find?_eq_none.mp hr x hmem)

/-! ## The mediator's pieces -/

/-- `Ĉ` has no node in `V₁`. -/
theorem medCtrl_of_some {v : Nat} {c : Ctrl} (h : A₁.ctrl v = some c) :
    medCtrl A₁ C₀ v = none := by
  unfold medCtrl; rw [h]

/-- Off `V₁`, `Ĉ` has the controls of `C₀`. -/
theorem medCtrl_of_none {v : Nat} (h : A₁.ctrl v = none) : medCtrl A₁ C₀ v = C₀.ctrl v := by
  unfold medCtrl; rw [h]

/-- A node of `Ĉ` is a node of `C₀` and not of `A₁`. -/
theorem medCtrl_ne_none {v : Nat} (h : medCtrl A₁ C₀ v ≠ none) :
    A₁.ctrl v = none ∧ C₀.ctrl v ≠ none := by
  cases hA : A₁.ctrl v with
  | some c => exact absurd (medCtrl_of_some hA) h
  | none => exact ⟨rfl, fun h' => h ((medCtrl_of_none hA).trans h')⟩

/-- A node of `Ĉ` has the control it has in `C₀`. -/
theorem medCtrl_eq_some {v : Nat} {c : Ctrl} (h : medCtrl A₁ C₀ v = some c) :
    A₁.ctrl v = none ∧ C₀.ctrl v = some c := by
  cases hA : A₁.ctrl v with
  | some c' => rw [medCtrl_of_some hA] at h; exact nomatch h
  | none => exact ⟨rfl, (medCtrl_of_none hA).symm.trans h⟩

/-- `Ĉ` on a node: `C₀`'s parent. -/
theorem medPrnt_node {v : Nat} {c : Ctrl} (h : medCtrl A₁ C₀ v = some c) :
    medPrnt A₁ C₀ C₁ hat (.inr v) = C₀.prnt (.inr v) := by
  show (match medCtrl A₁ C₀ v with
    | some _ => C₀.prnt (.inr v)
    | none => (Sum.inl v : Nat ⊕ Fin n)) = _
  rw [h]

/-- `Ĉ` on a non-node: itself. -/
theorem medPrnt_junk {v : Nat} (h : medCtrl A₁ C₀ v = none) :
    medPrnt A₁ C₀ C₁ hat (.inr v) = .inl v := by
  show (match medCtrl A₁ C₀ v with
    | some _ => C₀.prnt (.inr v)
    | none => (Sum.inl v : Nat ⊕ Fin n)) = _
  rw [h]

/-- `Ĉ` on a root: where `(C₀, C₁)` sends its representative. -/
theorem medPrnt_rep {y : Fin k} {x : Fin m₀ ⊕ Fin m₁} (h : rep hat y = some x) :
    medPrnt A₁ C₀ C₁ hat (.inl y) = rootImg C₀ C₁ x := by
  show (match rep hat y with
    | some x => rootImg C₀ C₁ x
    | none => (Sum.inl 0 : Nat ⊕ Fin n)) = _
  rw [h]

/-! ## The other relative bound -/

/-- **The facts used about another relative bound** `(C₀, C₁, C)`: `(C₀, C₁)` is a
    bound for `(A₀, A₁)` (`C₀ ∘ A₀ = C₁ ∘ A₁`), and `C ∘ Cᵢ = Dᵢ`. -/
structure OtherBound (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (D₀ : PlG S m₀ p)
    (D₁ : PlG S m₁ p) (C₀ : PlG S m₀ n) (C₁ : PlG S m₁ n) (C : PlG S n p) : Prop where
  a₀ : A₀.Disjoint C₀
  a₁ : A₁.Disjoint C₁
  ctrl_eq : ∀ v, compCtrl C₀ A₀ v = compCtrl C₁ A₁ v
  prnt_eq : ∀ w, compPrnt C₀ A₀ w = compPrnt C₁ A₁ w
  c₀ : C₀.Disjoint C
  c₁ : C₁.Disjoint C
  ctrl₀ : ∀ v, D₀.ctrl v = compCtrl C C₀ v
  prnt₀ : ∀ w, D₀.prnt w = compPrnt C C₀ w
  ctrl₁ : ∀ v, D₁.ctrl v = compCtrl C C₁ v
  prnt₁ : ∀ w, D₁.prnt w = compPrnt C C₁ w

/-- The hypotheses of `leg_univ` give an `OtherBound`. -/
theorem OtherBound.of (hb : (PLG S).IsBound A₀ A₁ C₀ C₁) (hc₀ : (PLG S).Comp C C₀ D₀)
    (hc₁ : (PLG S).Comp C C₁ D₁) : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C := by
  obtain ⟨x, ⟨a₀, e₀⟩, ⟨a₁, e₁⟩⟩ := hb
  obtain ⟨c₀, f₀⟩ := hc₀
  obtain ⟨c₁, f₁⟩ := hc₁
  have e := e₀.symm.trans e₁
  exact ⟨a₀, a₁, fun v => congrFun (congrArg PlG.ctrl e) v,
    fun w => congrFun (congrArg PlG.prnt e) w, c₀, c₁,
    fun v => congrFun (congrArg PlG.ctrl f₀) v, fun w => congrFun (congrArg PlG.prnt f₀) w,
    fun v => congrFun (congrArg PlG.ctrl f₁) v, fun w => congrFun (congrArg PlG.prnt f₁) w⟩

/-- The other bound, the pair taken the other way round. -/
theorem OtherBound.swap (o : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C) :
    OtherBound A₁ A₀ D₁ D₀ C₁ C₀ C :=
  ⟨o.a₁, o.a₀, fun v => (o.ctrl_eq v).symm, fun w => (o.prnt_eq w).symm, o.c₁, o.c₀,
    o.ctrl₁, o.prnt₁, o.ctrl₀, o.prnt₀⟩

/-- Off `V₀ ∪ V₁`, `D₀` and `D₁` have the same controls. -/
theorem hyp_ctrl_off (h : Hyp A₀ A₁ D₀ D₁ hat) {u : Nat} (h₀ : A₀.ctrl u = none)
    (h₁ : A₁.ctrl u = none) : D₀.ctrl u = D₁.ctrl u := by
  have e := h.ctrl_eq u
  rw [compCtrl_of_none D₀ A₀ h₀, compCtrl_of_none D₁ A₁ h₁] at e
  exact e

section Facts

variable (o : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C)
include o

/-- Off `V₀ ∪ V₁`, `C₀` and `C₁` have the same controls. -/
theorem OtherBound.ctrl_off {v : Nat} (h₀ : A₀.ctrl v = none) (h₁ : A₁.ctrl v = none) :
    C₀.ctrl v = C₁.ctrl v := by
  have e := o.ctrl_eq v
  rw [compCtrl_of_none C₀ A₀ h₀, compCtrl_of_none C₁ A₁ h₁] at e
  exact e

/-- A node of `V₁ − V₂` is a node of `C₀`, with its control. -/
theorem OtherBound.ctrl_of_v₁ {v : Nat} {c : Ctrl} (h₀ : A₀.ctrl v = none)
    (h₁ : A₁.ctrl v = some c) : C₀.ctrl v = some c := by
  have e := o.ctrl_eq v
  rw [compCtrl_of_none C₀ A₀ h₀, compCtrl_of_some C₁ A₁ h₁] at e
  exact e

/-- `D₀` on a site: `C` after `C₀`. -/
theorem OtherBound.prnt₀_site (r : Fin m₀) : D₀.prnt (.inl r) = lift C (C₀.prnt (.inl r)) :=
  o.prnt₀ (.inl r)

/-- `D₀` on a node of `C₀`: `C` after `C₀`. -/
theorem OtherBound.prnt₀_node {v : Nat} {c : Ctrl} (hv : C₀.ctrl v = some c) :
    D₀.prnt (.inr v) = lift C (C₀.prnt (.inr v)) :=
  (o.prnt₀ _).trans (compPrnt_of_some C C₀ hv)

/-- `D₁` on a site: `C` after `C₁`. -/
theorem OtherBound.prnt₁_site (r : Fin m₁) : D₁.prnt (.inl r) = lift C (C₁.prnt (.inl r)) :=
  o.prnt₁ (.inl r)

/-- A node of `C₀` is a node of `D₀`. -/
theorem OtherBound.d₀_of_c₀ {u : Nat} (hu : C₀.ctrl u ≠ none) : D₀.ctrl u ≠ none := by
  rw [o.ctrl₀ u]; exact compCtrl_ne_none_fst C C₀ hu

/-- A node of `C` is a node of `D₀`. -/
theorem OtherBound.d₀_of_c {u : Nat} (hu : C.ctrl u ≠ none) : D₀.ctrl u ≠ none := by
  rw [o.ctrl₀ u]; exact compCtrl_ne_none_snd C C₀ hu

/-- A node of `C` (in `V₅`) is not a node of `A₁`. -/
theorem OtherBound.a₁_of_c (h : Hyp A₀ A₁ D₀ D₁ hat) {u : Nat} (hu : C.ctrl u ≠ none) :
    A₁.ctrl u = none := by
  cases hA₁ : A₁.ctrl u with
  | none => rfl
  | some c =>
    have hA₀ : A₀.ctrl u = none := none_of_disjoint_snd h.d₀ (o.d₀_of_c hu)
    exact (o.c₀ u ⟨some_ne_none' (o.ctrl_of_v₁ hA₀ hA₁), hu⟩).elim

/-- A node of `A₁` is not a node of `C`. -/
theorem OtherBound.c_of_a₁ (h : Hyp A₀ A₁ D₀ D₁ hat) {v : Nat} {c : Ctrl}
    (hA : A₁.ctrl v = some c) : C.ctrl v = none := by
  cases hC : C.ctrl v with
  | none => rfl
  | some c' =>
    have e := o.a₁_of_c h (some_ne_none' hC)
    rw [hA] at e
    exact nomatch e

/-- The `C₀`-parent of a node of `V₄` is not in `V₁ − V₂`. -/
theorem OtherBound.prnt_off_v₁ {v u : Nat} (hA₁ : A₁.ctrl v = none) (hv : C₀.ctrl v ≠ none)
    (hu : C₀.prnt (.inr v) = .inl u) : A₁.ctrl u = none := by
  have hA₀ : A₀.ctrl v = none := none_of_disjoint_snd o.a₀ hv
  have hC₁v : C₁.ctrl v ≠ none := by rw [← o.ctrl_off hA₀ hA₁]; exact hv
  have e := o.prnt_eq (.inr v)
  rw [compPrnt_of_none C₀ A₀ hA₀, compPrnt_of_none C₁ A₁ hA₁, hu] at e
  exact none_of_disjoint_snd o.a₁
    (C₁.closed (.inr v) u (fun x hx => by cases hx; exact hC₁v) e.symm)

/-- A non-node of `B₀` and of `Ĉ` is not a node of `C₀`. -/
theorem OtherBound.c₀_none {v : Nat} (hl : legCtrl A₀ A₁ v = none)
    (hm : medCtrl A₁ C₀ v = none) : C₀.ctrl v = none := by
  cases hA₁ : A₁.ctrl v with
  | none => rw [medCtrl_of_none hA₁] at hm; exact hm
  | some c =>
    cases hA₀ : A₀.ctrl v with
    | none => rw [legCtrl_of_none' hA₀, hA₁] at hl; exact nomatch hl
    | some c₀ => exact none_of_disjoint_fst o.a₀ (some_ne_none' hA₀)

/-- `(C₀, C₁)` sends the roots of a shared place to one parent. -/
theorem OtherBound.rootImg_gen {x x' : Fin m₀ ⊕ Fin m₁} (hg : Gen A₀ A₁ x x') :
    rootImg C₀ C₁ x = rootImg C₀ C₁ x' := by
  cases x with
  | inr r => cases x' <;> exact (hg : False).elim
  | inl r₀ =>
    cases x' with
    | inl r => exact (hg : False).elim
    | inr r₁ =>
      obtain ⟨w, hw, h₀, h₁⟩ := hg
      show C₀.prnt (.inl r₀) = C₁.prnt (.inl r₁)
      have e := o.prnt_eq w
      cases w with
      | inl s =>
        change lift C₀ (A₀.prnt (.inl s)) = lift C₁ (A₁.prnt (.inl s)) at e
        rw [h₀, h₁] at e
        exact e
      | inr v =>
        obtain ⟨n₀, n₁⟩ := hw v rfl
        cases hA₀ : A₀.ctrl v with
        | none => exact absurd hA₀ n₀
        | some c₀ =>
          cases hA₁ : A₁.ctrl v with
          | none => exact absurd hA₁ n₁
          | some c₁ =>
            rw [compPrnt_of_some C₀ A₀ hA₀, compPrnt_of_some C₁ A₁ hA₁, h₀, h₁] at e
            exact e

/-- `(C₀, C₁)` sends `≅`-equivalent roots to one parent. -/
theorem OtherBound.rootImg_eqv {x x' : Fin m₀ ⊕ Fin m₁} (e : Eqv (Gen A₀ A₁) x x') :
    rootImg C₀ C₁ x = rootImg C₀ C₁ x' :=
  Eqv.kernel (rootImg C₀ C₁) (fun _ _ hg => o.rootImg_gen hg) e

/-- `Ĉ` on a root `y`: where `(C₀, C₁)` sends any member of the class `y`. -/
theorem OtherBound.medPrnt_root (h : Hyp A₀ A₁ D₀ D₁ hat) {x : Fin m₀ ⊕ Fin m₁} {y : Fin k}
    (hx : hat x = some y) : medPrnt A₁ C₀ C₁ hat (.inl y) = rootImg C₀ C₁ x := by
  obtain ⟨x', hr⟩ := rep_exists' hx
  rw [medPrnt_rep hr]
  exact o.rootImg_eqv (h.hat_ker x' x y (rep_spec' hr) hx)

/-- `(C₀, C₁)` sends a root of `m′₀ + m′₁` into `V₄ ⊎ n`: a node there is a node of
    `V₄`, with the same control in `C₀` and `C₁`. -/
theorem OtherBound.rootImg_node (h : Hyp A₀ A₁ D₀ D₁ hat) {x : Fin m₀ ⊕ Fin m₁} {y : Fin k}
    {u : Nat} (hx : hat x = some y) (hu : rootImg C₀ C₁ x = .inl u) :
    A₁.ctrl u = none ∧ C₀.ctrl u ≠ none ∧ C₁.ctrl u = C₀.ctrl u := by
  have hs := h.hat_some x
  rw [hx] at hs
  cases x with
  | inl r =>
    have hu' : C₀.prnt (.inl r) = .inl u := hu
    have hC₀ : C₀.ctrl u ≠ none := C₀.closed (.inl r) u (fun _ h' => nomatch h') hu'
    have hD : D₀.prnt (.inl r) = .inl u := (o.prnt₀_site r).trans (congrArg (lift C) hu')
    have ho : Outer D₀ A₁ (D₀.prnt (.inl r)) = true := hs.symm
    rw [hD] at ho
    have hA₁ := (outer_node ho).2
    have hA₀ : A₀.ctrl u = none := none_of_disjoint_snd o.a₀ hC₀
    exact ⟨hA₁, hC₀, (o.ctrl_off hA₀ hA₁).symm⟩
  | inr r =>
    have hu' : C₁.prnt (.inl r) = .inl u := hu
    have hC₁ : C₁.ctrl u ≠ none := C₁.closed (.inl r) u (fun _ h' => nomatch h') hu'
    have hD : D₁.prnt (.inl r) = .inl u := (o.prnt₁_site r).trans (congrArg (lift C) hu')
    have ho : Outer D₁ A₀ (D₁.prnt (.inl r)) = true := hs.symm
    rw [hD] at ho
    have hA₀ := (outer_node ho).2
    have hA₁ : A₁.ctrl u = none := none_of_disjoint_snd o.a₁ hC₁
    have e := o.ctrl_off hA₀ hA₁
    exact ⟨hA₁, by rw [e]; exact hC₁, e.symm⟩

/-- A `C₀`-parent in `V₄ ⊎ n` is, read through `C`, a parent outside the
    pair in both `D₀` and `D₁`. -/
theorem OtherBound.outer_lift (h : Hyp A₀ A₁ D₀ D₁ hat) {x : Nat ⊕ Fin n}
    (hx : ∀ u, x = .inl u → C₀.ctrl u ≠ none ∧ A₁.ctrl u = none) :
    Outer D₀ A₁ (lift C x) = true ∧ Outer D₁ A₀ (lift C x) = true := by
  cases x with
  | inl u =>
    obtain ⟨hC₀, hA₁⟩ := hx u rfl
    have hA₀ : A₀.ctrl u = none := none_of_disjoint_snd o.a₀ hC₀
    have hD₀ := o.d₀_of_c₀ hC₀
    have hD₁ : D₁.ctrl u ≠ none := by rw [← hyp_ctrl_off h hA₀ hA₁]; exact hD₀
    exact ⟨outer_of_node hD₀ hA₁, outer_of_node hD₁ hA₀⟩
  | inr s =>
    show Outer D₀ A₁ (C.prnt (.inl s)) = true ∧ Outer D₁ A₀ (C.prnt (.inl s)) = true
    cases hp : C.prnt (.inl s) with
    | inr t => exact ⟨rfl, rfl⟩
    | inl u =>
      have hC : C.ctrl u ≠ none := C.closed (.inl s) u (fun _ h' => nomatch h') hp
      have hD₀ := o.d₀_of_c hC
      have hA₀ : A₀.ctrl u = none := none_of_disjoint_snd h.d₀ hD₀
      have hA₁ := o.a₁_of_c h hC
      have hD₁ : D₁.ctrl u ≠ none := by rw [← hyp_ctrl_off h hA₀ hA₁]; exact hD₀
      exact ⟨outer_of_node hD₀ hA₁, outer_of_node hD₁ hA₀⟩

end Facts

end Univ

/-! ## The mediator -/

open Univ in
/-- **The mediator `Ĉ : m̂ → n`** (TR-580, proof of Theorem 7.8): the nodes
    `V₄` with `C₀`'s controls and parents; a root `y` of `m̂` goes to `Cᵢ(r)`
    for the representative `⟨i, r⟩` of `y`. -/
def mediator (h : Hyp A₀ A₁ D₀ D₁ hat) (o : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C) : PlG S k n where
  ctrl := medCtrl A₁ C₀
  prnt := medPrnt A₁ C₀ C₁ hat
  bound := tightBound (medCtrl A₁ C₀) C₀.bound
  bound_spec := tightBound_spec _ _ (fun v hv => by
    cases hA : A₁.ctrl v with
    | some c => exact medCtrl_of_some hA
    | none => rw [medCtrl_of_none hA]; exact C₀.bound_spec v hv)
  bound_tight := tightBound_tight _ _
  junk := fun _ hv => medPrnt_junk hv
  closed := by
    intro w u hw hu
    cases w with
    | inl y =>
      obtain ⟨x, hx⟩ := h.hat_surj y
      rw [o.medPrnt_root h hx] at hu
      obtain ⟨hA₁, hC₀, _⟩ := o.rootImg_node h hx hu
      rw [medCtrl_of_none hA₁]
      exact hC₀
    | inr v =>
      have hv := hw v rfl
      obtain ⟨hA₁v, hC₀v⟩ := medCtrl_ne_none hv
      cases hm : medCtrl A₁ C₀ v with
      | none => exact absurd hm hv
      | some c =>
        rw [medPrnt_node hm] at hu
        rw [medCtrl_of_none (o.prnt_off_v₁ hA₁v hC₀v hu)]
        exact C₀.closed (.inr v) u (fun x hx => by cases hx; exact hC₀v) hu
  acyclic := by
    obtain ⟨d, hd⟩ := C₀.acyclic
    refine ⟨d, fun v u hv hu => ?_⟩
    obtain ⟨_, hC₀v⟩ := medCtrl_ne_none hv
    cases hm : medCtrl A₁ C₀ v with
    | none => exact absurd hm hv
    | some c =>
      rw [medPrnt_node hm] at hu
      exact hd v u hC₀v hu
  atomic := by
    intro w u c hw hu hc
    obtain ⟨_, hC₀u⟩ := medCtrl_eq_some hc
    cases w with
    | inl y =>
      obtain ⟨x, hx⟩ := h.hat_surj y
      rw [o.medPrnt_root h hx] at hu
      cases x with
      | inl r => exact C₀.atomic (.inl r) u c (fun _ h' => nomatch h') hu hC₀u
      | inr r =>
        obtain ⟨_, _, e⟩ := o.rootImg_node h hx hu
        exact C₁.atomic (.inl r) u c (fun _ h' => nomatch h') hu (e.trans hC₀u)
    | inr v =>
      have hv := hw v rfl
      obtain ⟨_, hC₀v⟩ := medCtrl_ne_none hv
      cases hm : medCtrl A₁ C₀ v with
      | none => exact absurd hm hv
      | some c' =>
        rw [medPrnt_node hm] at hu
        exact C₀.atomic (.inr v) u c (fun x hx => by cases hx; exact hC₀v) hu hC₀u

namespace Univ

/-- `B₀` sends a site in `m′₀` to its class. -/
theorem legBody_site (h : Hyp A₀ A₁ D₀ D₁ hat) {r : Fin m₀} {y : Fin k}
    (hy : hat (.inl r) = some y) : legBody A₁ D₀ hat (.inl r) = .inr y := by
  have hs := h.hat_some (.inl r)
  rw [hy] at hs
  rw [legBody_of_outer (hs.symm : Outer D₀ A₁ (D₀.prnt (.inl r)) = true)]
  exact orph_some' hy

section Props

variable (o : OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C)
include o

/-! ## `Ĉ ∘ B₀ = C₀` -/

/-- `Ĉ ∘ B₀` agrees with `C₀` on a place of `B₀` whose `C₀`-parent is in
    `V₄ ⊎ n`: the place is orphaned in `B₀`, and its new root goes back to
    its `C₀`-parent. -/
theorem OtherBound.lift_legBody_outer (h : Hyp A₀ A₁ D₀ D₁ hat) {w : Fin m₀ ⊕ Nat}
    (hw : ∀ v, w = .inr v → A₀.ctrl v = none ∧ A₁.ctrl v ≠ none)
    (hD : D₀.prnt w = lift C (C₀.prnt w))
    (hx : ∀ u, C₀.prnt w = .inl u → C₀.ctrl u ≠ none ∧ A₁.ctrl u = none) :
    lift (mediator h o) (legBody A₁ D₀ hat w) = C₀.prnt w := by
  have ho := o.outer_lift h hx
  rw [legBody_of_outer (by rw [hD]; exact ho.1)]
  have key : ∃ x y, anchor A₁ w = some x ∧ hat x = some y ∧ rootImg C₀ C₁ x = C₀.prnt w := by
    cases w with
    | inl r =>
      have hs := h.hat_some (.inl r)
      have hout : Outer D₀ A₁ (D₀.prnt (.inl r)) = true := by rw [hD]; exact ho.1
      cases hy : hat (.inl r) with
      | none => rw [hy] at hs; exact nomatch hs.trans hout
      | some y => exact ⟨.inl r, y, rfl, hy, rfl⟩
    | inr v =>
      obtain ⟨hA₀, hA₁⟩ := hw v rfl
      cases hc : A₁.ctrl v with
      | none => exact absurd hc hA₁
      | some c =>
        have e := o.prnt_eq (.inr v)
        rw [compPrnt_of_none C₀ A₀ hA₀, compPrnt_of_some C₁ A₁ hc] at e
        cases hq : A₁.prnt (.inr v) with
        | inl u' =>
          rw [hq] at e
          exact absurd (hx u' e).2
            (A₁.closed (.inr v) u' (fun x hx' => by cases hx'; exact some_ne_none' hc) hq)
        | inr r' =>
          rw [hq] at e
          have e' : C₀.prnt (.inr v) = C₁.prnt (.inl r') := e
          have hs := h.hat_some (.inr r')
          have hout : Outer D₁ A₀ (D₁.prnt (.inl r')) = true := by
            rw [o.prnt₁_site r', ← e']; exact ho.2
          cases hy : hat (.inr r') with
          | none => rw [hy] at hs; exact nomatch hs.trans hout
          | some y =>
            refine ⟨.inr r', y, ?_, hy, e'.symm⟩
            show (match A₁.prnt (.inr v) with
              | .inr r => (some (.inr r) : Option (Fin m₀ ⊕ Fin m₁))
              | .inl _ => none) = _
            rw [hq]
  obtain ⟨x, y, ha, hy, hr⟩ := key
  rw [ha, orph_some' hy]
  show medPrnt A₁ C₀ C₁ hat (.inl y) = C₀.prnt w
  rw [o.medPrnt_root h hy, hr]

/-- `Ĉ ∘ B₀` agrees with `C₀` on a place of `B₀` (a site, or a node of
    `V₁ − V₂`). -/
theorem OtherBound.lift_legBody (h : Hyp A₀ A₁ D₀ D₁ hat) {w : Fin m₀ ⊕ Nat}
    (hw : ∀ v, w = .inr v → A₀.ctrl v = none ∧ A₁.ctrl v ≠ none) :
    lift (mediator h o) (legBody A₁ D₀ hat w) = C₀.prnt w := by
  have hwC : ∀ v, w = .inr v → C₀.ctrl v ≠ none := by
    intro v hv
    obtain ⟨hA₀, hA₁⟩ := hw v hv
    cases hc : A₁.ctrl v with
    | none => exact absurd hc hA₁
    | some c => exact some_ne_none' (o.ctrl_of_v₁ hA₀ hc)
  have hD : D₀.prnt w = lift C (C₀.prnt w) := by
    cases w with
    | inl r => exact o.prnt₀_site r
    | inr v =>
      cases hc : C₀.ctrl v with
      | none => exact absurd hc (hwC v rfl)
      | some c => exact o.prnt₀_node hc
  cases hp : C₀.prnt w with
  | inr s =>
    have e := o.lift_legBody_outer h hw hD (fun u hu => by rw [hp] at hu; exact nomatch hu)
    rw [hp] at e
    exact e
  | inl u =>
    have hCu : C₀.ctrl u ≠ none := C₀.closed w u hwC hp
    cases hA : A₁.ctrl u with
    | some c =>
      have hD' : D₀.prnt w = .inl u := hD.trans (congrArg (lift C) hp)
      rw [legBody_of_inner hD' hA]
      rfl
    | none =>
      have e := o.lift_legBody_outer h hw hD
        (fun u' hu' => by rw [hp] at hu'; cases hu'; exact ⟨hCu, hA⟩)
      rw [hp] at e
      exact e

/-- **`Ĉ ∘ B₀ = C₀`.** -/
theorem OtherBound.comp_leg (h : Hyp A₀ A₁ D₀ D₁ hat) :
    (PLG S).Comp (mediator h o) (leg h) C₀ := by
  have hd : (leg h).Disjoint (mediator h o) := by
    intro v ⟨h1, h2⟩
    exact (legCtrl_ne_none' h1).2 (medCtrl_ne_none h2).1
  refine ⟨hd, ?_⟩
  apply PlG.ext
  · funext v
    show C₀.ctrl v = compCtrl (mediator h o) (leg h) v
    cases hA₀ : A₀.ctrl v with
    | some c₀ =>
      rw [compCtrl_of_none (mediator h o) (leg h) (legCtrl_of_some' hA₀ : legCtrl A₀ A₁ v = none)]
      show C₀.ctrl v = medCtrl A₁ C₀ v
      cases hA₁ : A₁.ctrl v with
      | some c₁ =>
        rw [medCtrl_of_some hA₁]
        exact none_of_disjoint_fst o.a₀ (some_ne_none' hA₀)
      | none => rw [medCtrl_of_none hA₁]
    | none =>
      cases hA₁ : A₁.ctrl v with
      | some c₁ =>
        rw [compCtrl_of_some (mediator h o) (leg h)
          ((legCtrl_of_none' hA₀).trans hA₁ : legCtrl A₀ A₁ v = some c₁)]
        exact o.ctrl_of_v₁ hA₀ hA₁
      | none =>
        rw [compCtrl_of_none (mediator h o) (leg h)
          ((legCtrl_of_none' hA₀).trans hA₁ : legCtrl A₀ A₁ v = none)]
        show C₀.ctrl v = medCtrl A₁ C₀ v
        rw [medCtrl_of_none hA₁]
  · funext w
    show C₀.prnt w = compPrnt (mediator h o) (leg h) w
    cases w with
    | inl r => exact (o.lift_legBody h (w := .inl r) (fun _ h' => nomatch h')).symm
    | inr v =>
      cases hl : legCtrl A₀ A₁ v with
      | some c =>
        rw [compPrnt_of_some (mediator h o) (leg h) hl]
        show C₀.prnt (.inr v) = lift (mediator h o) (legPrnt A₀ A₁ D₀ hat (.inr v))
        rw [legPrnt_of_node' hl]
        exact (o.lift_legBody h (w := .inr v)
          (fun v' hv' => by cases hv'; exact legCtrl_ne_none' (some_ne_none' hl))).symm
      | none =>
        rw [compPrnt_of_none (mediator h o) (leg h) hl]
        show C₀.prnt (.inr v) = medPrnt A₁ C₀ C₁ hat (.inr v)
        cases hm : medCtrl A₁ C₀ v with
        | some c => rw [medPrnt_node hm]
        | none => rw [medPrnt_junk hm]; exact C₀.junk v (o.c₀_none hl hm)

/-! ## The mediator from either side -/

/-- `Ĉ` has the same nodes built from either side. -/
theorem OtherBound.medCtrl_swap (v : Nat) : medCtrl A₀ C₁ v = medCtrl A₁ C₀ v := by
  cases hA₀ : A₀.ctrl v with
  | some c =>
    rw [medCtrl_of_some hA₀]
    cases hA₁ : A₁.ctrl v with
    | some _ => rw [medCtrl_of_some hA₁]
    | none =>
      rw [medCtrl_of_none hA₁]
      exact (none_of_disjoint_fst o.a₀ (some_ne_none' hA₀)).symm
  | none =>
    rw [medCtrl_of_none hA₀]
    cases hA₁ : A₁.ctrl v with
    | some c =>
      rw [medCtrl_of_some hA₁]
      exact none_of_disjoint_fst o.a₁ (some_ne_none' hA₁)
    | none =>
      rw [medCtrl_of_none hA₁]
      exact (o.ctrl_off hA₀ hA₁).symm

/-- **`Ĉ` is the same built from either side.** -/
theorem OtherBound.mediator_swap (h : Hyp A₀ A₁ D₀ D₁ hat) :
    mediator h.swap o.swap = mediator h o := by
  apply PlG.ext
  · funext v
    exact o.medCtrl_swap v
  · funext w
    cases w with
    | inl y =>
      obtain ⟨x, hx⟩ := h.hat_surj y
      have hx' : (fun x => hat x.swap) x.swap = some y := by
        show hat x.swap.swap = some y
        rw [Sum.swap_swap]
        exact hx
      show medPrnt A₀ C₁ C₀ (fun x => hat x.swap) (.inl y) = medPrnt A₁ C₀ C₁ hat (.inl y)
      rw [o.swap.medPrnt_root h.swap hx', o.medPrnt_root h hx]
      cases x <;> rfl
    | inr v =>
      show medPrnt A₀ C₁ C₀ (fun x => hat x.swap) (.inr v) = medPrnt A₁ C₀ C₁ hat (.inr v)
      cases hm : medCtrl A₁ C₀ v with
      | none =>
        rw [medPrnt_junk hm, medPrnt_junk ((o.medCtrl_swap v).trans hm)]
      | some c =>
        rw [medPrnt_node hm, medPrnt_node ((o.medCtrl_swap v).trans hm)]
        obtain ⟨hA₁, hC₀⟩ := medCtrl_eq_some hm
        have hA₀ : A₀.ctrl v = none := none_of_disjoint_snd o.a₀ (some_ne_none' hC₀)
        have e := o.prnt_eq (.inr v)
        rw [compPrnt_of_none C₀ A₀ hA₀, compPrnt_of_none C₁ A₁ hA₁] at e
        exact e.symm

/-! ## `C ∘ Ĉ = B` -/

/-- **`C ∘ Ĉ = B`.** -/
theorem OtherBound.comp_top (h : Hyp A₀ A₁ D₀ D₁ hat) :
    (PLG S).Comp C (mediator h o) (top h) := by
  have hd : (mediator h o).Disjoint C := by
    intro v ⟨h1, h2⟩
    exact o.c₀ v ⟨(medCtrl_ne_none h1).2, h2⟩
  refine ⟨hd, ?_⟩
  apply PlG.ext
  · funext v
    show topCtrl A₁ D₀ v = compCtrl C (mediator h o) v
    cases hA₁ : A₁.ctrl v with
    | some c =>
      rw [topCtrl_of_some' hA₁,
        compCtrl_of_none C (mediator h o) (medCtrl_of_some hA₁ : medCtrl A₁ C₀ v = none)]
      exact (o.c_of_a₁ h hA₁).symm
    | none =>
      rw [topCtrl_of_none' hA₁, o.ctrl₀ v]
      cases hC₀ : C₀.ctrl v with
      | some c =>
        rw [compCtrl_of_some C C₀ hC₀, compCtrl_of_some C (mediator h o)
          ((medCtrl_of_none hA₁).trans hC₀ : medCtrl A₁ C₀ v = some c)]
      | none =>
        rw [compCtrl_of_none C C₀ hC₀, compCtrl_of_none C (mediator h o)
          ((medCtrl_of_none hA₁).trans hC₀ : medCtrl A₁ C₀ v = none)]
  · funext w
    show topPrnt A₁ D₀ D₁ hat w = compPrnt C (mediator h o) w
    cases w with
    | inl y =>
      obtain ⟨x, hx⟩ := h.hat_surj y
      obtain ⟨x', hr⟩ := rep_exists' hx
      show topPrnt A₁ D₀ D₁ hat (.inl y) = lift C (medPrnt A₁ C₀ C₁ hat (.inl y))
      rw [medPrnt_rep hr]
      cases x' with
      | inl r => rw [topPrnt_rep_inl hr]; exact o.prnt₀ (.inl r)
      | inr r => rw [topPrnt_rep_inr hr]; exact o.prnt₁ (.inl r)
    | inr v =>
      cases hA₁ : A₁.ctrl v with
      | some c =>
        rw [topPrnt_of_junk' (topCtrl_of_some' hA₁),
          compPrnt_of_none C (mediator h o) (medCtrl_of_some hA₁ : medCtrl A₁ C₀ v = none),
          C.junk v (o.c_of_a₁ h hA₁)]
      | none =>
        cases hC₀ : C₀.ctrl v with
        | some c =>
          have hm : medCtrl A₁ C₀ v = some c := (medCtrl_of_none hA₁).trans hC₀
          rw [topPrnt_of_node' ((topCtrl_of_none' hA₁).trans
              ((o.ctrl₀ v).trans (compCtrl_of_some C C₀ hC₀))),
            compPrnt_of_some C (mediator h o) hm]
          show D₀.prnt (.inr v) = lift C (medPrnt A₁ C₀ C₁ hat (.inr v))
          rw [medPrnt_node hm]
          exact o.prnt₀_node hC₀
        | none =>
          have hm : medCtrl A₁ C₀ v = none := (medCtrl_of_none hA₁).trans hC₀
          have ht : topCtrl A₁ D₀ v = C.ctrl v :=
            (topCtrl_of_none' hA₁).trans ((o.ctrl₀ v).trans (compCtrl_of_none C C₀ hC₀))
          rw [compPrnt_of_none C (mediator h o) hm]
          cases hC : C.ctrl v with
          | some c =>
            rw [topPrnt_of_node' (ht.trans hC), o.prnt₀ (.inr v), compPrnt_of_none C C₀ hC₀]
          | none => rw [topPrnt_of_junk' (ht.trans hC), C.junk v hC]

/-! ## Uniqueness -/

/-- **`Ĉ` is the only mediator**: `Ĉ ∘ B₀ = C₀` and `Ĉ ∘ B₁ = C₁` force it. -/
theorem OtherBound.mediator_unique (h : Hyp A₀ A₁ D₀ D₁ hat) (j' : PlG S k n)
    (hj : MedTo h C₀ C₁ C j') : j' = mediator h o := by
  obtain ⟨⟨hd₀, e₀⟩, ⟨_, e₁⟩, _⟩ := hj
  have hc0 : ∀ v, C₀.ctrl v = compCtrl j' (leg h) v := fun v =>
    congrFun (congrArg PlG.ctrl e₀) v
  have hp0 : ∀ w, C₀.prnt w = compPrnt j' (leg h) w := fun w =>
    congrFun (congrArg PlG.prnt e₀) w
  have hp1 : ∀ w, C₁.prnt w = compPrnt j' (leg h.swap) w := fun w =>
    congrFun (congrArg PlG.prnt e₁) w
  have hl : ∀ v, A₁.ctrl v = none → legCtrl A₀ A₁ v = none := by
    intro v hA₁
    cases hA₀ : A₀.ctrl v with
    | some c₀ => exact legCtrl_of_some' hA₀
    | none => exact (legCtrl_of_none' hA₀).trans hA₁
  have hctrl : ∀ v, j'.ctrl v = medCtrl A₁ C₀ v := by
    intro v
    cases hA₁ : A₁.ctrl v with
    | some c =>
      rw [medCtrl_of_some hA₁]
      cases hA₀ : A₀.ctrl v with
      | none =>
        exact none_of_disjoint_fst hd₀
          (some_ne_none' ((legCtrl_of_none' hA₀).trans hA₁ : legCtrl A₀ A₁ v = some c))
      | some c₀ =>
        have e := hc0 v
        rw [compCtrl_of_none j' (leg h) (legCtrl_of_some' hA₀ : legCtrl A₀ A₁ v = none)] at e
        rw [← e]
        exact none_of_disjoint_fst o.a₀ (some_ne_none' hA₀)
    | none =>
      rw [medCtrl_of_none hA₁, hc0 v]
      exact (compCtrl_of_none j' (leg h) (hl v hA₁)).symm
  apply PlG.ext (funext hctrl)
  funext w
  cases w with
  | inl y =>
    obtain ⟨x, hx⟩ := h.hat_surj y
    show j'.prnt (.inl y) = medPrnt A₁ C₀ C₁ hat (.inl y)
    rw [o.medPrnt_root h hx]
    cases x with
    | inl r =>
      have e : C₀.prnt (.inl r) = lift j' (legBody A₁ D₀ hat (.inl r)) := hp0 (.inl r)
      rw [legBody_site h hx] at e
      exact e.symm
    | inr r =>
      have e : C₁.prnt (.inl r) = lift j' (legBody A₀ D₁ (fun x => hat x.swap) (.inl r)) :=
        hp1 (.inl r)
      rw [legBody_site h.swap (r := r) (y := y) hx] at e
      exact e.symm
  | inr v =>
    show j'.prnt (.inr v) = medPrnt A₁ C₀ C₁ hat (.inr v)
    cases hm : medCtrl A₁ C₀ v with
    | none => rw [medPrnt_junk hm]; exact j'.junk v ((hctrl v).trans hm)
    | some c =>
      rw [medPrnt_node hm]
      obtain ⟨hA₁, _⟩ := medCtrl_eq_some hm
      rw [hp0 (.inr v), compPrnt_of_none j' (leg h) (hl v hA₁)]

end Props

end Univ

end Mediator

/-- **A unique mediator to every other relative bound.** -/
theorem leg_univ (h : Hyp A₀ A₁ D₀ D₁ hat) {n : Nat} (C₀ : PlG S m₀ n) (C₁ : PlG S m₁ n)
    (C : PlG S n p) (hb : (PLG S).IsBound A₀ A₁ C₀ C₁) (hc₀ : (PLG S).Comp C C₀ D₀)
    (hc₁ : (PLG S).Comp C C₁ D₁) :
    ∃ j, MedTo h C₀ C₁ C j ∧ ∀ j', MedTo h C₀ C₁ C j' → j' = j := by
  have o : Univ.OtherBound A₀ A₁ D₀ D₁ C₀ C₁ C := Univ.OtherBound.of hb hc₀ hc₁
  have h₁ := o.swap.comp_leg h.swap
  rw [o.mediator_swap h] at h₁
  exact ⟨mediator h o, ⟨o.comp_leg h, h₁, o.comp_top h⟩, fun j' hj => o.mediator_unique h j' hj⟩

end PlaceRPO

end Bigraph.Concrete

