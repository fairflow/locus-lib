/-
  **Concrete place graphs and their precategory ´PLG** (TR-580 Defs 7.1,
  7.2).

  Nodes are drawn from one supply, `Nat`, so two place graphs can SHARE a
  node; this is what TR-580's RPO construction is built on (`V₂ = V₀ ∩ V₁`,
  Construction 7.7).  The library's own place graphs (`Bigraph/Basic.lean`)
  take each node set as a type of its own, composing by `V₀ ⊕ V₁`, so they
  cannot say that two arrows share a node.  Here composition is defined
  exactly when the two node sets are disjoint, as in TR-580.

  A place graph `m → n` gives every `v : Nat` a control or none (`v` is a
  node iff it has a control), and every site and node a parent, a node or
  a root.  A non-node is its own parent: one fixed junk value, so that two
  place graphs are equal iff they have the same nodes, controls and
  parents (`PlG.ext`).
-/
import Bigraph.Basic
import Bigraph.Concrete.PreCat

set_option autoImplicit false

namespace Bigraph.Concrete

/-- The least `B ≤ N` beyond which `c` is `none`, given that it is beyond
    `N`: one past the largest `v < N` with `c v ≠ none`, or `0`. -/
def tightBound {α : Type} (c : Nat → Option α) : Nat → Nat
  | 0 => 0
  | N + 1 => match c N with
    | some _ => N + 1
    | none => tightBound c N

theorem tightBound_spec {α : Type} (c : Nat → Option α) :
    ∀ N : Nat, (∀ v, N ≤ v → c v = none) → ∀ v, tightBound c N ≤ v → c v = none
  | 0, hN, v, _ => hN v (Nat.zero_le v)
  | N + 1, hN, v, hv => by
      cases hc : c N with
      | some _ =>
          have e : tightBound c (N + 1) = N + 1 := by show (match c N with | some _ => N + 1 | none => _) = _; rw [hc]
          exact hN v (e ▸ hv)
      | none =>
          have e : tightBound c (N + 1) = tightBound c N := by
            show (match c N with | some _ => N + 1 | none => _) = _; rw [hc]
          refine tightBound_spec c N (fun u hu => ?_) v (e ▸ hv)
          rcases Nat.lt_or_ge u (N + 1) with h | h
          · have : u = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hu
            rw [this]; exact hc
          · exact hN u h

theorem tightBound_tight {α : Type} (c : Nat → Option α) :
    ∀ N : Nat, tightBound c N = 0 ∨ c (tightBound c N - 1) ≠ none
  | 0 => .inl rfl
  | N + 1 => by
      cases hc : c N with
      | some _ =>
          have e : tightBound c (N + 1) = N + 1 := by
            show (match c N with | some _ => N + 1 | none => _) = _; rw [hc]
          rw [e]; exact .inr (by rw [Nat.add_sub_cancel, hc]; exact fun h => nomatch h)
      | none =>
          have e : tightBound c (N + 1) = tightBound c N := by
            show (match c N with | some _ => N + 1 | none => _) = _; rw [hc]
          rw [e]; exact tightBound_tight c N

/-- Two tight bounds of one map agree. -/
theorem bound_unique {α : Type} {c : Nat → Option α} {B B' : Nat}
    (h : ∀ v, B ≤ v → c v = none) (ht : B = 0 ∨ c (B - 1) ≠ none)
    (h' : ∀ v, B' ≤ v → c v = none) (ht' : B' = 0 ∨ c (B' - 1) ≠ none) : B = B' := by
  have le : ∀ {B B' : Nat}, (∀ v, B ≤ v → c v = none) → (B' = 0 ∨ c (B' - 1) ≠ none) → B' ≤ B := by
    intro B B' h ht'
    rcases ht' with h0 | hne
    · rw [h0]; exact Nat.zero_le B
    · refine Nat.le_of_not_lt fun hlt => hne (h _ ?_)
      exact Nat.le_sub_one_of_lt hlt
  exact Nat.le_antisymm (le h' ht) (le h ht')

variable {Ctrl : Type} (S : Sig Ctrl)

/-- **A concrete place graph** `m → n` (TR-580 Def 7.1). -/
structure PlG (m n : Nat) where
  ctrl : Nat → Option Ctrl
  prnt : Fin m ⊕ Nat → Nat ⊕ Fin n
  /-- Finitely many nodes: none at or beyond `bound`… -/
  bound : Nat
  bound_spec : ∀ v, bound ≤ v → ctrl v = none
  /-- …and `bound` is the least such, so it is determined by the nodes. -/
  bound_tight : bound = 0 ∨ ctrl (bound - 1) ≠ none
  /-- A non-node is its own parent. -/
  junk : ∀ v, ctrl v = none → prnt (.inr v) = .inl v
  /-- A site or node has a node or a root as its parent. -/
  closed : ∀ (w : Fin m ⊕ Nat) (u : Nat), (∀ v, w = .inr v → ctrl v ≠ none) →
    prnt w = .inl u → ctrl u ≠ none
  /-- `prnt` is acyclic: a depth strictly decreases towards the roots. -/
  acyclic : ∃ d : Nat → Nat, ∀ v u, ctrl v ≠ none → prnt (.inr v) = .inl u → d u < d v
  /-- An atomic node is not a parent. -/
  atomic : ∀ (w : Fin m ⊕ Nat) (u : Nat) (c : Ctrl), (∀ v, w = .inr v → ctrl v ≠ none) →
    prnt w = .inl u → ctrl u = some c → S.atomic c = false

namespace PlG

variable {S}

/-- `v` is a node. -/
def IsNode {m n : Nat} (A : PlG S m n) (v : Nat) : Prop := A.ctrl v ≠ none

/-- No node in common. -/
def Disjoint {m n n' p : Nat} (A : PlG S m n) (B : PlG S n' p) : Prop :=
  ∀ v, ¬ (A.IsNode v ∧ B.IsNode v)

/-- Finitely many nodes. -/
theorem finite {m n : Nat} (A : PlG S m n) : ∃ N, ∀ v, N ≤ v → A.ctrl v = none :=
  ⟨A.bound, A.bound_spec⟩

/-- **Equal nodes, controls and parents: equal place graphs.** -/
theorem ext {m n : Nat} {A B : PlG S m n} (hc : A.ctrl = B.ctrl) (hp : A.prnt = B.prnt) :
    A = B := by
  have hb : A.bound = B.bound := by
    refine bound_unique A.bound_spec A.bound_tight (fun v hv => ?_) ?_
    · rw [hc]; exact B.bound_spec v hv
    · rw [hc]; exact B.bound_tight
  cases A; cases B
  cases hc; cases hp
  simp only at hb
  subst hb
  rfl

/-- A bound on the depths of the nodes, for a finite node set. -/
theorem depth_bound {m n : Nat} (A : PlG S m n) (d : Nat → Nat) :
    ∃ K, ∀ v, A.ctrl v ≠ none → d v < K := by
  obtain ⟨N, hN⟩ := A.finite
  have key : ∀ N' : Nat, ∃ K, ∀ v, v < N' → d v < K := by
    intro N'
    induction N' with
    | zero => exact ⟨0, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
    | succ N' ih =>
        obtain ⟨K, hK⟩ := ih
        refine ⟨K + d N' + 1, fun v hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | h
        · exact Nat.lt_of_lt_of_le (hK v h) (Nat.le_trans (Nat.le_add_right K (d N')) (Nat.le_succ _))
        · rw [h]; exact Nat.lt_succ_of_le (Nat.le_add_left (d N') K)
  obtain ⟨K, hK⟩ := key N
  exact ⟨K, fun v hv => hK v (Nat.lt_of_not_le fun hle => hv (hN v hle))⟩

/-! ## The identity -/

/-- **The identity** `id_m` (Def 7.2): no nodes, each site its own root. -/
def id (m : Nat) : PlG S m m where
  ctrl := fun _ => none
  prnt := fun
    | .inl s => .inr s
    | .inr v => .inl v
  bound := 0
  bound_spec := fun _ _ => rfl
  bound_tight := .inl rfl
  junk := fun _ _ => rfl
  closed := fun
    | .inl _, _, _, h => nomatch h
    | .inr v, _, hw, _ => absurd rfl (hw v rfl)
  acyclic := ⟨fun _ => 0, fun _ _ hv _ => absurd rfl hv⟩
  atomic := fun
    | .inl _, _, _, _, h, _ => nomatch h
    | .inr v, _, _, hw, _, _ => absurd rfl (hw v rfl)

/-! ## Composition -/

/-- A parent in `A`, read in `B ∘ A`: a root of `A` is a site of `B`. -/
def lift {n p : Nat} (B : PlG S n p) : Nat ⊕ Fin n → Nat ⊕ Fin p
  | .inl u => .inl u
  | .inr r => B.prnt (.inl r)

/-- The controls of `B ∘ A`: `A`'s, then `B`'s. -/
def compCtrl {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (v : Nat) : Option Ctrl :=
  match A.ctrl v with
  | some c => some c
  | none => B.ctrl v

/-- The parents of `B ∘ A`: `prnt = (Id_{V₀} ⊎ prnt₁) ∘ (prnt₀ ⊎ Id_{V₁})`. -/
def compPrnt {m n p : Nat} (B : PlG S n p) (A : PlG S m n) : Fin m ⊕ Nat → Nat ⊕ Fin p
  | .inl s => lift B (A.prnt (.inl s))
  | .inr v => match A.ctrl v with
    | some _ => lift B (A.prnt (.inr v))
    | none => B.prnt (.inr v)

theorem compCtrl_of_some {m n p : Nat} (B : PlG S n p) (A : PlG S m n) {v : Nat} {c : Ctrl}
    (h : A.ctrl v = some c) : compCtrl B A v = some c := by
  unfold compCtrl; rw [h]

theorem compCtrl_of_none {m n p : Nat} (B : PlG S n p) (A : PlG S m n) {v : Nat}
    (h : A.ctrl v = none) : compCtrl B A v = B.ctrl v := by
  unfold compCtrl; rw [h]

theorem compPrnt_of_some {m n p : Nat} (B : PlG S n p) (A : PlG S m n) {v : Nat} {c : Ctrl}
    (h : A.ctrl v = some c) : compPrnt B A (.inr v) = lift B (A.prnt (.inr v)) := by
  show (match A.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem compPrnt_of_none {m n p : Nat} (B : PlG S n p) (A : PlG S m n) {v : Nat}
    (h : A.ctrl v = none) : compPrnt B A (.inr v) = B.prnt (.inr v) := by
  show (match A.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem compCtrl_ne_none {m n p : Nat} (B : PlG S n p) (A : PlG S m n) {v : Nat}
    (h : compCtrl B A v ≠ none) : A.ctrl v ≠ none ∨ (A.ctrl v = none ∧ B.ctrl v ≠ none) := by
  cases hA : A.ctrl v with
  | some c => exact .inl (fun h' => nomatch h')
  | none => exact .inr ⟨rfl, by rw [compCtrl_of_none B A hA] at h; exact h⟩

/-- In `B ∘ A`, the parent of a place of `A` read through `lift`. -/
theorem lift_closed {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (w : Fin m ⊕ Nat)
    (hw : ∀ v, w = .inr v → A.ctrl v ≠ none) (u : Nat) (h : lift B (A.prnt w) = .inl u) :
    (A.prnt w = .inl u ∧ A.ctrl u ≠ none) ∨
      (∃ r, A.prnt w = .inr r ∧ B.prnt (.inl r) = .inl u ∧ B.ctrl u ≠ none) := by
  cases hp : A.prnt w with
  | inl u' =>
      rw [hp] at h
      have e : u' = u := Sum.inl.inj h
      subst e
      exact .inl ⟨rfl, A.closed w _ hw hp⟩
  | inr r =>
      rw [hp] at h
      exact .inr ⟨r, rfl, h, B.closed (.inl r) u (fun _ h' => nomatch h') h⟩

/-- **Composition** `B ∘ A` (Def 7.2), for disjoint node sets. -/
def comp {m n p : Nat} (B : PlG S n p) (A : PlG S m n) (hd : A.Disjoint B) : PlG S m p where
  ctrl := compCtrl B A
  prnt := compPrnt B A
  bound := tightBound (compCtrl B A) (A.bound + B.bound)
  bound_spec := tightBound_spec _ _ (fun v hv => by
    rw [compCtrl_of_none B A (A.bound_spec v (Nat.le_trans (Nat.le_add_right _ _) hv))]
    exact B.bound_spec v (Nat.le_trans (Nat.le_add_left _ _) hv))
  bound_tight := tightBound_tight _ _
  junk := by
    intro v hv
    cases hA : A.ctrl v with
    | some c => rw [compCtrl_of_some B A hA] at hv; cases hv
    | none =>
        rw [compCtrl_of_none B A hA] at hv
        rw [compPrnt_of_none B A hA]
        exact B.junk v hv
  closed := by
    intro w u hw h
    have toComp : ∀ x, A.ctrl x ≠ none → compCtrl B A x ≠ none := by
      intro x hx
      cases hA : A.ctrl x with
      | none => exact absurd hA hx
      | some c => rw [compCtrl_of_some B A hA]; exact fun h' => nomatch h'
    have toCompB : ∀ x, B.ctrl x ≠ none → compCtrl B A x ≠ none := by
      intro x hx
      cases hA : A.ctrl x with
      | none => rw [compCtrl_of_none B A hA]; exact hx
      | some c => rw [compCtrl_of_some B A hA]; exact fun h' => nomatch h'
    have viaA : ∀ w', (∀ v, w' = .inr v → A.ctrl v ≠ none) → lift B (A.prnt w') = .inl u →
        compCtrl B A u ≠ none := by
      intro w' hw' h'
      rcases lift_closed B A w' hw' u h' with ⟨_, hu⟩ | ⟨_, _, _, hu⟩
      · exact toComp u hu
      · exact toCompB u hu
    cases w with
    | inl s => exact viaA (.inl s) (fun _ h' => nomatch h') h
    | inr v =>
        cases hA : A.ctrl v with
        | some c =>
            rw [compPrnt_of_some B A hA] at h
            exact viaA (.inr v) (fun x hx => by cases hx; rw [hA]; exact fun h' => nomatch h') h
        | none =>
            rw [compPrnt_of_none B A hA] at h
            have hvB : B.ctrl v ≠ none := by
              have := hw v rfl
              rw [compCtrl_of_none B A hA] at this
              exact this
            exact toCompB u (B.closed (.inr v) u (fun x hx => by cases hx; exact hvB) h)
  acyclic := by
    obtain ⟨dA, hdA⟩ := A.acyclic
    obtain ⟨dB, hdB⟩ := B.acyclic
    obtain ⟨K, hK⟩ := B.depth_bound dB
    refine ⟨fun v => match A.ctrl v with | some _ => dA v + K | none => dB v, ?_⟩
    intro v u hv h
    have dA_eq : ∀ x c, A.ctrl x = some c →
        (match A.ctrl x with | some _ => dA x + K | none => dB x) = dA x + K := by
      intro x c hx; rw [hx]
    have dB_eq : ∀ x, A.ctrl x = none →
        (match A.ctrl x with | some _ => dA x + K | none => dB x) = dB x := by
      intro x hx; rw [hx]
    have uB : ∀ x, B.ctrl x ≠ none → A.ctrl x = none := by
      intro x hx
      cases hA : A.ctrl x with
      | none => rfl
      | some c => exact absurd ⟨(show A.ctrl x ≠ none by rw [hA]; exact fun h' => nomatch h'), hx⟩ (hd x)
    show (match A.ctrl u with | some _ => dA u + K | none => dB u) <
      (match A.ctrl v with | some _ => dA v + K | none => dB v)
    cases hAv : A.ctrl v with
    | some c =>
        rw [compPrnt_of_some B A hAv] at h
        have hvA : A.ctrl v ≠ none := by rw [hAv]; exact fun h' => nomatch h'
        show (match A.ctrl u with | some _ => dA u + K | none => dB u) < dA v + K
        rcases lift_closed B A (.inr v) (fun x hx => by cases hx; exact hvA) u h with
          ⟨hp, hu⟩ | ⟨r, _, _, hu⟩
        · cases hAu : A.ctrl u with
          | none => exact absurd hAu hu
          | some c' =>
              show dA u + K < dA v + K
              exact Nat.add_lt_add_right (hdA v u hvA hp) K
        · rw [dB_eq u (uB u hu)]
          exact Nat.lt_of_lt_of_le (hK u hu) (Nat.le_add_left K (dA v))
    | none =>
        rw [compPrnt_of_none B A hAv] at h
        have hvB : B.ctrl v ≠ none := by
          rw [compCtrl_of_none B A hAv] at hv; exact hv
        have hu : B.ctrl u ≠ none := B.closed (.inr v) u (fun x hx => by cases hx; exact hvB) h
        show (match A.ctrl u with | some _ => dA u + K | none => dB u) < dB v
        rw [dB_eq u (uB u hu)]
        exact hdB v u hvB h
  atomic := by
    intro w u c hw h hc
    have uB : ∀ x, B.ctrl x ≠ none → A.ctrl x = none := by
      intro x hx
      cases hA : A.ctrl x with
      | none => rfl
      | some c => exact absurd ⟨(show A.ctrl x ≠ none by rw [hA]; exact fun h' => nomatch h'), hx⟩ (hd x)
    have viaA : ∀ w', (∀ v, w' = .inr v → A.ctrl v ≠ none) → lift B (A.prnt w') = .inl u →
        S.atomic c = false := by
      intro w' hw' h'
      cases hp : A.prnt w' with
      | inl u' =>
          rw [hp] at h'; cases h'
          have hu := A.closed w' u hw' hp
          cases hAu : A.ctrl u with
          | none => exact absurd hAu hu
          | some c' =>
              rw [compCtrl_of_some B A hAu] at hc
              have e : c' = c := Option.some.inj hc
              subst e
              exact A.atomic w' u _ hw' hp hAu
      | inr r =>
          rw [hp] at h'
          have hu := B.closed (.inl r) u (fun _ h'' => nomatch h'') h'
          rw [compCtrl_of_none B A (uB u hu)] at hc
          exact B.atomic (.inl r) u c (fun _ h'' => nomatch h'') h' hc
    cases w with
    | inl s => exact viaA (.inl s) (fun _ h' => nomatch h') h
    | inr v =>
        cases hA : A.ctrl v with
        | some c' =>
            rw [compPrnt_of_some B A hA] at h
            exact viaA (.inr v) (fun x hx => by cases hx; rw [hA]; exact fun h' => nomatch h') h
        | none =>
            rw [compPrnt_of_none B A hA] at h
            have hvB : B.ctrl v ≠ none := by
              have := hw v rfl
              rw [compCtrl_of_none B A hA] at this
              exact this
            have hu := B.closed (.inr v) u (fun x hx => by cases hx; exact hvB) h
            rw [compCtrl_of_none B A (uB u hu)] at hc
            exact B.atomic (.inr v) u c (fun x hx => by cases hx; exact hvB) h hc

/-! ## The precategory laws -/

theorem disjoint_id_left {m n : Nat} (A : PlG S m n) : A.Disjoint (id n) :=
  fun _ h => h.2 rfl

theorem disjoint_id_right {m n : Nat} (A : PlG S m n) : (id m).Disjoint A :=
  fun _ h => h.1 rfl

theorem comp_id_left {m n : Nat} (A : PlG S m n) (h : A.Disjoint (id n)) :
    (id n).comp A h = A := by
  apply ext
  · funext v
    show compCtrl (id n) A v = A.ctrl v
    cases hA : A.ctrl v with
    | some c => exact compCtrl_of_some _ A hA
    | none => exact compCtrl_of_none _ A hA
  · funext w
    show compPrnt (id n) A w = A.prnt w
    have hl : ∀ x : Nat ⊕ Fin n, lift (id (S := S) n) x = x := fun
      | .inl _ => rfl
      | .inr _ => rfl
    cases w with
    | inl s => exact hl _
    | inr v =>
        cases hA : A.ctrl v with
        | some c => rw [compPrnt_of_some _ A hA]; exact hl _
        | none => rw [compPrnt_of_none _ A hA, A.junk v hA]; rfl

theorem comp_id_right {m n : Nat} (B : PlG S m n) (h : (id m).Disjoint B) :
    B.comp (id m) h = B := by
  apply ext
  · funext v
    exact compCtrl_of_none B (id m) rfl
  · funext w
    cases w with
    | inl s => rfl
    | inr v => exact compPrnt_of_none B (id m) rfl

/-- Disjoint from a composite iff from both parts. -/
theorem disjoint_comp_left {m n p q : Nat} (B : PlG S n p) (A : PlG S m n) (h : A.Disjoint B)
    (C : PlG S p q) : (B.comp A h).Disjoint C ↔ A.Disjoint C ∧ B.Disjoint C := by
  constructor
  · intro hc
    refine ⟨fun v ⟨hA, hC⟩ => hc v ⟨?_, hC⟩, fun v ⟨hB, hC⟩ => hc v ⟨?_, hC⟩⟩
    · show compCtrl B A v ≠ none
      cases hA' : A.ctrl v with
      | none => exact absurd hA' hA
      | some c => rw [compCtrl_of_some B A hA']; exact fun h' => nomatch h'
    · show compCtrl B A v ≠ none
      cases hA' : A.ctrl v with
      | none => rw [compCtrl_of_none B A hA']; exact hB
      | some c => rw [compCtrl_of_some B A hA']; exact fun h' => nomatch h'
  · intro ⟨hA, hB⟩ v ⟨hv, hC⟩
    rcases compCtrl_ne_none B A hv with h' | ⟨_, h'⟩
    · exact hA v ⟨h', hC⟩
    · exact hB v ⟨h', hC⟩

theorem disjoint_comp_right {m n p q : Nat} (C : PlG S p q) (B : PlG S n p) (h : B.Disjoint C)
    (A : PlG S m n) : A.Disjoint (C.comp B h) ↔ A.Disjoint B ∧ A.Disjoint C := by
  constructor
  · intro hc
    refine ⟨fun v ⟨hA, hB⟩ => hc v ⟨hA, ?_⟩, fun v ⟨hA, hC⟩ => hc v ⟨hA, ?_⟩⟩
    · show compCtrl C B v ≠ none
      cases hB' : B.ctrl v with
      | none => exact absurd hB' hB
      | some c => rw [compCtrl_of_some C B hB']; exact fun h' => nomatch h'
    · show compCtrl C B v ≠ none
      cases hB' : B.ctrl v with
      | none => rw [compCtrl_of_none C B hB']; exact hC
      | some c => rw [compCtrl_of_some C B hB']; exact fun h' => nomatch h'
  · intro ⟨hB, hC⟩ v ⟨hA, hv⟩
    rcases compCtrl_ne_none C B hv with h' | ⟨_, h'⟩
    · exact hB v ⟨hA, h'⟩
    · exact hC v ⟨hA, h'⟩

theorem comp_assoc {m n p q : Nat} (A : PlG S m n) (B : PlG S n p) (C : PlG S p q)
    (hAB : A.Disjoint B) (hABC : (B.comp A hAB).Disjoint C) (hBC : B.Disjoint C)
    (hA_BC : A.Disjoint (C.comp B hBC)) :
    C.comp (B.comp A hAB) hABC = (C.comp B hBC).comp A hA_BC := by
  apply ext
  · funext v
    show compCtrl C (B.comp A hAB) v = compCtrl (C.comp B hBC) A v
    cases hA : A.ctrl v with
    | some c =>
        rw [compCtrl_of_some _ A hA]
        exact compCtrl_of_some C (B.comp A hAB) (compCtrl_of_some B A hA)
    | none =>
        rw [compCtrl_of_none _ A hA]
        show compCtrl C (B.comp A hAB) v = compCtrl C B v
        cases hB : B.ctrl v with
        | some c =>
            rw [compCtrl_of_some C B hB]
            exact compCtrl_of_some C (B.comp A hAB) ((compCtrl_of_none B A hA).trans hB)
        | none =>
            rw [compCtrl_of_none C B hB]
            exact compCtrl_of_none C (B.comp A hAB) ((compCtrl_of_none B A hA).trans hB)
  · have hl : ∀ x : Nat ⊕ Fin n, lift C (lift B x) = lift (C.comp B hBC) x := fun
      | .inl _ => rfl
      | .inr _ => rfl
    funext w
    show compPrnt C (B.comp A hAB) w = compPrnt (C.comp B hBC) A w
    cases w with
    | inl s => exact hl _
    | inr v =>
        cases hA : A.ctrl v with
        | some c =>
            rw [compPrnt_of_some _ A hA,
              compPrnt_of_some C (B.comp A hAB) (compCtrl_of_some B A hA)]
            show lift C (compPrnt B A (.inr v)) = _
            rw [compPrnt_of_some B A hA]
            exact hl _
        | none =>
            rw [compPrnt_of_none _ A hA]
            show compPrnt C (B.comp A hAB) (.inr v) = compPrnt C B (.inr v)
            cases hB : B.ctrl v with
            | some c =>
                rw [compPrnt_of_some C B hB,
                  compPrnt_of_some C (B.comp A hAB) ((compCtrl_of_none B A hA).trans hB)]
                show lift C (compPrnt B A (.inr v)) = _
                rw [compPrnt_of_none B A hA]
            | none =>
                rw [compPrnt_of_none C B hB,
                  compPrnt_of_none C (B.comp A hAB) ((compCtrl_of_none B A hA).trans hB)]

end PlG

/-- **The precategory ´PLG** (TR-580 Def 7.2): finite ordinals, concrete
    place graphs, composition defined iff the node sets are disjoint. -/
def PLG : PreCat.{0, 0} where
  Obj := Nat
  Hom := PlG S
  id := PlG.id
  Comp := fun B A C => ∃ h : A.Disjoint B, C = B.comp A h
  comp_fun := fun ⟨_, h⟩ ⟨_, h'⟩ => h.trans h'.symm
  id_left := fun A => ⟨PlG.disjoint_id_left A, (PlG.comp_id_left A _).symm⟩
  id_right := fun B => ⟨PlG.disjoint_id_right B, (PlG.comp_id_right B _).symm⟩
  assoc := by
    intro a b c d A B C X
    constructor
    · rintro ⟨BA, ⟨hAB, rfl⟩, ⟨hABC, rfl⟩⟩
      have ⟨hAC, hBC⟩ := (PlG.disjoint_comp_left B A hAB C).mp hABC
      have hA_BC := (PlG.disjoint_comp_right C B hBC A).mpr ⟨hAB, hAC⟩
      exact ⟨C.comp B hBC, ⟨hBC, rfl⟩, ⟨hA_BC, PlG.comp_assoc A B C hAB hABC hBC hA_BC⟩⟩
    · rintro ⟨CB, ⟨hBC, rfl⟩, ⟨hA_BC, rfl⟩⟩
      have ⟨hAB, hAC⟩ := (PlG.disjoint_comp_right C B hBC A).mp hA_BC
      have hABC := (PlG.disjoint_comp_left B A hAB C).mpr ⟨hAC, hBC⟩
      exact ⟨B.comp A hAB, ⟨hAB, rfl⟩, ⟨hABC, (PlG.comp_assoc A B C hAB hABC hBC hA_BC).symm⟩⟩

end Bigraph.Concrete

