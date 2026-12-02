/-
  **Merge and closure on concrete bigraphs, with their laws** (moved from
  the project's logic library, 2026-10-10.  `LiG.closure1` is formalised
  from the sources; `Big.mergeN`, `LiG.closure` and `Big.closure` are
  related to their source forms by the bridge lemmas `Big.mergeId`,
  `closureEmpty`, `closureSingle`, `closureCons` and `closureSnoc`; the
  helpers are new.  All were audited against the sources independently.)

  * `Big.mergeN` — the DIRECT form of [BiCoq, §2.2.2]: `merge_n` is the
      bigraph `⟨n,∅⟩→⟨1,∅⟩` with no nodes, no edges and no names, sending
      every site `s` to the root 0 (`⟨∅,∅,∅, s↦0, ∅⟩`),
      tensored with the identity wiring `id_X` (as BiCoq's merge product uses
      it; the abstract layer's `Bg.merge` / `Bg.mergeWrap` do the same).
      TR-580 §10 is cited only for the name and the type `merge_m : m → 1`;
      its recursion `merge_{m+1} ≝ merge ∘ (id₁ ⊗ merge_m)` is NOT used and is
      not to be defined here (it needs casts between 1 + m and m + 1;
      a design decision of 2026-10-10).
  * `LiG.closure`, `Big.closure` — TR-580 §9, the multiple closure
      `/X = /x₁⊗···⊗/xₙ`, where the closure `/x : x→ϵ` closes the single
      name `x`, tensored with `id_m` and `id_Y`: each name of `X` becomes
      an edge of its own; the names of `Y` pass through.
  (Sources: [JM04, pp. 49, 59, 60, 64]; [BiCoq, §2.2.2, §2.2.5].)

  Concreteness. The source's `/x` has ONE edge (BiCoq §2.2.5's clause;
  TR-580 gives `/x` only a type and a name), whose identity is
  immaterial up to support equivalence. A concrete bigraph must name it:
  `closure` takes the edge numbers as a function `ed` on names, injective on
  `X` (distinct names, distinct edges).
-/
import Bigraph.Concrete.Same
import Bigraph.Concrete.Hard

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

namespace Big

/-! ## Merge (TR-580 §10, `merge_m : m → 1`) -/

/-- **`merge_m ⊗ id_X : ⟨m, X⟩ → ⟨1, X⟩`**: no nodes, every site in the one
    root, every name linked to itself. For `X = ∅` this is BiCoq §2.2.2's
    `merge_m = ⟨∅,∅,∅, s↦0, ∅⟩`, component by component. For general `X` it
    is the object `merge ⊗ id_X` of TR-580 §9 p. 59 and BiCoq §6.2, which no
    source defines as a primitive; the law relating the two is
    `Big.mergeId` (`MergeIdStatement`). For `m = 0` and `X = ∅` this is the
    barren root `1` (for general `X`, `1 ⊗ id_X`); neither is hard. -/
def mergeN (m : Nat) (X : NSet) : Big S ⟨m, X⟩ ⟨1, X⟩ :=
  ⟨PlG.placing (fun _ => (0 : Fin 1)), LiG.id X, rfl⟩

end Big

/-! ## Closure (TR-580 §9, `/X`) -/

namespace LiG

/-- Some number below `n` passes the test. -/
def anyBelow (c : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => c n || anyBelow c n

theorem anyBelow_of {c : Nat → Bool} {x : Nat} (hc : c x = true) :
    ∀ {n : Nat}, x < n → anyBelow c n = true
  | 0, h => absurd h (Nat.not_lt_zero x)
  | n + 1, h => by
      show (c n || anyBelow c n) = true
      cases Nat.lt_or_ge x n with
      | inl h' => rw [anyBelow_of hc h']; cases c n <;> rfl
      | inr h' =>
          have e : x = n := Nat.le_antisymm (Nat.lt_succ_iff.mp h) h'
          rw [← e, hc]; rfl

theorem exists_of_anyBelow {c : Nat → Bool} :
    ∀ {n : Nat}, anyBelow c n = true → ∃ x, x < n ∧ c x = true
  | 0, h => nomatch h
  | n + 1, h => by
      have h' : (c n || anyBelow c n) = true := h
      cases hc : c n with
      | true => exact ⟨n, Nat.lt_succ_self n, hc⟩
      | false =>
          rw [hc] at h'
          obtain ⟨x, hx, hcx⟩ := exists_of_anyBelow (n := n) h'
          exact ⟨x, Nat.lt_succ_of_lt hx, hcx⟩

/-- The edges of a closure: the numbers `ed x` for `x ∈ X`. -/
def closureEdge (X : NSet) (ed : Nat → Nat) (v : Nat) : Bool :=
  anyBelow (fun x => X.mem x && Nat.beq (ed x) v) X.bound

/-- One past the largest `ed x` for `x < n`. -/
def edBound (ed : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (ed n + 1) (edBound ed n)

theorem lt_edBound (ed : Nat → Nat) {x : Nat} : ∀ {n : Nat}, x < n → ed x < edBound ed n
  | 0, h => absurd h (Nat.not_lt_zero x)
  | n + 1, h => by
      show ed x < max (ed n + 1) (edBound ed n)
      cases Nat.lt_or_ge x n with
      | inl h' => exact Nat.lt_of_lt_of_le (lt_edBound ed h') (Nat.le_max_right _ _)
      | inr h' =>
          have e : x = n := Nat.le_antisymm (Nat.lt_succ_iff.mp h) h'
          rw [e]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)

/-- A bound on the edges of a closure. -/
def closureBound (X : NSet) (ed : Nat → Nat) : Nat := edBound ed X.bound

theorem closureEdge_of_mem {X : NSet} {ed : Nat → Nat} {x : Nat} (h : X.mem x = true) :
    closureEdge X ed (ed x) = true := by
  have hx : x < X.bound := by
    cases Nat.lt_or_ge x X.bound with
    | inl h' => exact h'
    | inr h' => rw [X.bound_spec x h'] at h; exact nomatch h
  refine anyBelow_of (c := fun x' => X.mem x' && Nat.beq (ed x') (ed x)) ?_ hx
  show (X.mem x && Nat.beq (ed x) (ed x)) = true
  rw [h, Nat.beq_refl]; rfl

theorem closureEdge_lt {X : NSet} {ed : Nat → Nat} {v : Nat} (h : closureEdge X ed v = true) :
    v < closureBound X ed := by
  obtain ⟨x, hx, hv⟩ := exists_of_anyBelow h
  have hv' : (X.mem x && Nat.beq (ed x) v) = true := hv
  have hb : Nat.beq (ed x) v = true := by
    cases hm : X.mem x with
    | false => rw [hm] at hv'; exact nomatch hv'
    | true => rw [hm] at hv'; exact hv'
  have e : ed x = v := Nat.eq_of_beq_eq_true hb
  rw [← e]
  exact lt_edBound ed hx

/-- **The multiple closure** `/X ⊗ id_Y : X ∪ Y → Y` (TR-580 §9: the
    closure `/x : x→ϵ`, and `/X = /x₁⊗···⊗/xₙ`), for disjoint
    `X`, `Y`: no nodes; one edge `ed x` for each name `x ∈ X`, to which `x`
    is linked; each name of `Y` linked to itself. The edges are distinct
    when `ed` is injective on `X` (the hypothesis `_hinj`, a definedness
    condition: with a non-injective `ed` this would be a closure after a
    substitution). -/
def closure (X Y : NSet) (ed : Nat → Nat) (_hXY : X.Disjoint Y)
    (_hinj : ∀ x x', X.mem x = true → X.mem x' = true → ed x = ed x' → x = x') :
    LiG S (X.union Y) Y where
  ctrl := fun _ => none
  edge := closureEdge X ed
  link := fun
    | .name x => if X.mem x = true then some (.edge (ed x))
        else if Y.mem x = true then some (.name x) else none
    | .port _ _ => none
  bound := tightB (closureEdge X ed) (closureBound X ed)
  bound_spec := tightB_spec _ _ (fun v hv => by
    cases h : closureEdge X ed v with
    | false => rfl
    | true => exact absurd (closureEdge_lt h) (Nat.not_lt.mpr hv))
  bound_tight := tightB_tight _ _
  node_edge := fun _ h => absurd rfl h
  dom_name := fun x => by
    show (if X.mem x = true then some (Lk.edge (ed x))
      else if Y.mem x = true then some (Lk.name x) else none).isSome = (X.mem x || Y.mem x)
    cases X.mem x <;> cases Y.mem x <;> rfl
  dom_port := fun _ _ => rfl
  cod_edge := fun
    | .name x, e, h => by
        have h' : (if X.mem x = true then some (Lk.edge (ed x))
            else if Y.mem x = true then some (Lk.name x) else none) = some (Lk.edge e) := h
        cases hx : X.mem x with
        | true =>
            rw [hx] at h'
            have h'' : some (Lk.edge (ed x)) = some (Lk.edge e) := h'
            cases h''
            exact closureEdge_of_mem hx
        | false =>
            rw [hx] at h'
            cases hy : Y.mem x with
            | true =>
                rw [hy] at h'
                have h'' : some (Lk.name x) = some (Lk.edge e) := h'
                exact nomatch h''
            | false =>
                rw [hy] at h'
                have h'' : (none : Option Lk) = some (Lk.edge e) := h'
                exact nomatch h''
    | .port _ _, _, h => nomatch h
  cod_name := fun
    | .name x, y, h => by
        have h' : (if X.mem x = true then some (Lk.edge (ed x))
            else if Y.mem x = true then some (Lk.name x) else none) = some (Lk.name y) := h
        cases hx : X.mem x with
        | true =>
            rw [hx] at h'
            have h'' : some (Lk.edge (ed x)) = some (Lk.name y) := h'
            exact nomatch h''
        | false =>
            rw [hx] at h'
            cases hy : Y.mem x with
            | true =>
                rw [hy] at h'
                have h'' : some (Lk.name x) = some (Lk.name y) := h'
                cases h''
                exact hy
            | false =>
                rw [hy] at h'
                have h'' : (none : Option Lk) = some (Lk.name y) := h'
                exact nomatch h''
    | .port _ _, _, h => nomatch h

/-- **The one-name set** `{x}`. -/
def _root_.Bigraph.Concrete.NSet.single (x : Nat) : NSet :=
  NSet.ofTest (fun y => Nat.beq y x) (x + 1) (fun y hy => by
    cases h : Nat.beq y x with
    | false => rfl
    | true =>
        have e : y = x := Nat.eq_of_beq_eq_true h
        rw [e] at hy
        exact absurd hy (Nat.not_succ_le_self x))

/-- **The closure `/x : {x} → ∅`** (TR-580 §9, `/x : x→ϵ`; one
    of the six elementary bigraphs of §10), as a concrete link graph: no
    nodes, ONE edge, numbered `e`, to which the inner name `x` is linked.
    (The source's edge has no identity up to support equivalence; a concrete
    link graph must number it.) -/
def closure1 (x e : Nat) : LiG S (NSet.single x) NSet.empty where
  ctrl := fun _ => none
  edge := fun v => Nat.beq v e
  link := fun
    | .name y => if Nat.beq y x = true then some (.edge e) else none
    | .port _ _ => none
  bound := tightB (fun v => Nat.beq v e) (e + 1)
  bound_spec := tightB_spec _ _ (fun v hv => by
    cases h : Nat.beq v e with
    | false => rfl
    | true =>
        have e' : v = e := Nat.eq_of_beq_eq_true h
        rw [e'] at hv
        exact absurd hv (Nat.not_succ_le_self e))
  bound_tight := tightB_tight _ _
  node_edge := fun _ h => absurd rfl h
  dom_name := fun y => by
    show (if Nat.beq y x = true then some (Lk.edge e) else none).isSome = Nat.beq y x
    cases Nat.beq y x <;> rfl
  dom_port := fun _ _ => rfl
  cod_edge := fun
    | .name y, e', h => by
        have h' : (if Nat.beq y x = true then some (Lk.edge e) else none) = some (Lk.edge e') := h
        cases hy : Nat.beq y x with
        | true =>
            rw [hy] at h'
            have h'' : some (Lk.edge e) = some (Lk.edge e') := h'
            cases h''
            exact Nat.beq_refl e
        | false =>
            rw [hy] at h'
            have h'' : (none : Option Lk) = some (Lk.edge e') := h'
            exact nomatch h''
    | .port _ _, _, h => nomatch h
  cod_name := fun
    | .name y, z, h => by
        have h' : (if Nat.beq y x = true then some (Lk.edge e) else none) = some (Lk.name z) := h
        cases hy : Nat.beq y x with
        | true =>
            rw [hy] at h'
            have h'' : some (Lk.edge e) = some (Lk.name z) := h'
            exact nomatch h''
        | false =>
            rw [hy] at h'
            have h'' : (none : Option Lk) = some (Lk.name z) := h'
            exact nomatch h''
    | .port _ _, _, h => nomatch h

end LiG

namespace Big

/-- **`id_m ⊗ /X ⊗ id_Y : ⟨m, X ∪ Y⟩ → ⟨m, Y⟩`**: the closure of the names
    `X` of an interface of width `m`, the names `Y` kept. -/
def closure (m : Nat) (X Y : NSet) (ed : Nat → Nat) (hXY : X.Disjoint Y)
    (hinj : ∀ x x', X.mem x = true → X.mem x' = true → ed x = ed x' → x = x') :
    Big S ⟨m, X.union Y⟩ ⟨m, Y⟩ :=
  ⟨PlG.id m, LiG.closure X Y ed hXY hinj, rfl⟩

end Big

end Bigraph.Concrete


/-! ## The closure laws (statements; PROVED below)

  The three laws that say `LiG.closure X Y ed` is the tensor of the single
  closures `/x` (`closure1`), for `x ∈ X`, with the identity on `Y`
  (laws (C-a)–(C-c)). They are stated with
  `LiG.Same`, not `=`: the two sides have faces such as `∅ ∪ Y` and `Y`.
  All three are PROVED (`closureEmpty`, `closureSingle`, `closureCons`,
  axioms within [propext, Quot.sound]); the statements are unchanged. -/

namespace Bigraph.Concrete.LiG

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **(C-a)** `/∅ ⊗ id_Y = id_Y`. PROVED: `closureEmpty`. -/
def ClosureEmptyStatement (S : Sig Ctrl) : Prop :=
  ∀ (Y : NSet) (ed : Nat → Nat) (hXY : NSet.empty.Disjoint Y)
    (hinj : ∀ x x', NSet.empty.mem x = true → NSet.empty.mem x' = true → ed x = ed x' → x = x'),
    Same (closure (S := S) NSet.empty Y ed hXY hinj) (LiG.id (S := S) Y)

/-- **(C-b)** `/{x} ⊗ id_∅ = /x`, the edge being `ed x`. PROVED:
    `closureSingle`. -/
def ClosureSingleStatement (S : Sig Ctrl) : Prop :=
  ∀ (x : Nat) (ed : Nat → Nat) (hXY : (NSet.single x).Disjoint NSet.empty)
    (hinj : ∀ y y', (NSet.single x).mem y = true → (NSet.single x).mem y' = true →
      ed y = ed y' → y = y'),
    Same (closure (S := S) (NSet.single x) NSet.empty ed hXY hinj) (closure1 (S := S) x (ed x))

/-- **(C-c)** for `x ∉ X`: `/({x} ∪ X) ⊗ id_Y = /x ⊗ (/X ⊗ id_Y)`, the right
    side the library's tensor of link graphs. Every definedness condition of
    either side is a hypothesis. PROVED: `closureCons`; the hypotheses `h₂`,
    `i₂`, `hd`, `hX`, `hY` follow from the first three
    (`closureCons_derived`). -/
def ClosureConsStatement (S : Sig Ctrl) : Prop :=
  ∀ (x : Nat) (X Y : NSet) (ed : Nat → Nat),
    X.mem x = false →
    ∀ (h₁ : ((NSet.single x).union X).Disjoint Y)
      (i₁ : ∀ y y', ((NSet.single x).union X).mem y = true →
        ((NSet.single x).union X).mem y' = true → ed y = ed y' → y = y')
      (h₂ : X.Disjoint Y)
      (i₂ : ∀ y y', X.mem y = true → X.mem y' = true → ed y = ed y' → y = y')
      (hd : (closure1 (S := S) x (ed x)).Disjoint (closure (S := S) X Y ed h₂ i₂))
      (hX : (NSet.single x).Disjoint (X.union Y)) (hY : NSet.empty.Disjoint Y),
      Same (closure (S := S) ((NSet.single x).union X) Y ed h₁ i₁)
        ((closure1 (S := S) x (ed x)).tensor (closure (S := S) X Y ed h₂ i₂) hd hX hY)

end Bigraph.Concrete.LiG



namespace Bigraph.Concrete.LiG

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## The closure laws (proofs) -/

/-- Two booleans that are `true` together are equal. -/
theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact h.mpr rfl
  · exact (h.mp rfl).symm
  · rfl

/-- **The edges of a closure** are exactly the numbers `ed x`, `x ∈ X`. -/
theorem closureEdge_iff {X : NSet} {ed : Nat → Nat} {v : Nat} :
    closureEdge X ed v = true ↔ ∃ x, X.mem x = true ∧ ed x = v := by
  constructor
  · intro h
    obtain ⟨x, _, hv⟩ := exists_of_anyBelow h
    have hv' : (X.mem x && Nat.beq (ed x) v) = true := hv
    cases hm : X.mem x with
    | false => rw [hm] at hv'; exact nomatch hv'
    | true => rw [hm] at hv'; exact ⟨x, hm, Nat.eq_of_beq_eq_true hv'⟩
  · intro ⟨x, hx, e⟩
    rw [← e]
    exact closureEdge_of_mem hx

/-- A name of `X` is linked by the closure to its edge. -/
theorem closure_link_name_mem {X Y : NSet} {ed : Nat → Nat} (hXY : X.Disjoint Y)
    (hinj : ∀ x x', X.mem x = true → X.mem x' = true → ed x = ed x' → x = x') {y : Nat}
    (hy : X.mem y = true) :
    (closure (S := S) X Y ed hXY hinj).link (.name y) = some (.edge (ed y)) := by
  show (if X.mem y = true then some (Lk.edge (ed y))
    else if Y.mem y = true then some (Lk.name y) else none) = _
  rw [if_pos hy]

/-- A name outside `X` is linked by the closure as by `id_Y`. -/
theorem closure_link_name_not {X Y : NSet} {ed : Nat → Nat} (hXY : X.Disjoint Y)
    (hinj : ∀ x x', X.mem x = true → X.mem x' = true → ed x = ed x' → x = x') {y : Nat}
    (hy : X.mem y = false) :
    (closure (S := S) X Y ed hXY hinj).link (.name y) =
      if Y.mem y = true then some (.name y) else none := by
  show (if X.mem y = true then some (Lk.edge (ed y))
    else if Y.mem y = true then some (Lk.name y) else none) = _
  rw [hy]
  rfl

/-- `/x` links `x` to its edge. -/
theorem closure1_link_name_self (x e : Nat) :
    (closure1 (S := S) x e).link (.name x) = some (.edge e) := by
  show (if Nat.beq x x = true then some (Lk.edge e) else none) = _
  rw [Nat.beq_refl]
  rfl

/-- `/x` links no other name. -/
theorem closure1_link_name_ne {x y : Nat} (e : Nat) (h : Nat.beq y x = false) :
    (closure1 (S := S) x e).link (.name y) = none := by
  show (if Nat.beq y x = true then some (Lk.edge e) else none) = _
  rw [h]
  rfl

/-- Distinct numbers fail the equality test. -/
theorem beq_false_of_ne {y x : Nat} (h : y ≠ x) : Nat.beq y x = false := by
  cases hb : Nat.beq y x with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- `x ∈ {x} ∪ X`. -/
theorem mem_single_union_self (x : Nat) (X : NSet) : ((NSet.single x).union X).mem x = true := by
  show (Nat.beq x x || X.mem x) = true
  rw [Nat.beq_refl]
  rfl

/-- `X ⊆ {x} ∪ X`. -/
theorem mem_single_union_of_mem (x : Nat) {X : NSet} {y : Nat} (h : X.mem y = true) :
    ((NSet.single x).union X).mem y = true := by
  show (Nat.beq y x || X.mem y) = true
  rw [h]
  cases Nat.beq y x <;> rfl

/-- **The edges of `/({x} ∪ X)`**: the edge of `x`, and the edges of `/X`. -/
theorem closureEdge_single_union (x : Nat) (X : NSet) (ed : Nat → Nat) (v : Nat) :
    closureEdge ((NSet.single x).union X) ed v = (Nat.beq v (ed x) || closureEdge X ed v) := by
  refine bool_eq_of_iff ?_
  rw [bor_true]
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := closureEdge_iff.mp h
    have hy' : (Nat.beq y x || X.mem y) = true := hy
    rcases bor_true.mp hy' with h' | h'
    · left
      rw [← e, Nat.eq_of_beq_eq_true h']
      exact Nat.beq_refl _
    · exact .inr (closureEdge_iff.mpr ⟨y, h', e⟩)
  · intro h
    rcases h with h | h
    · exact closureEdge_iff.mpr ⟨x, mem_single_union_self x X, (Nat.eq_of_beq_eq_true h).symm⟩
    · obtain ⟨y, hy, e⟩ := closureEdge_iff.mp h
      exact closureEdge_iff.mpr ⟨y, mem_single_union_of_mem x hy, e⟩

/-- **(C-a) PROVED**: `/∅ ⊗ id_Y = id_Y`. -/
theorem closureEmpty : ClosureEmptyStatement S := by
  intro Y ed hXY hinj
  refine ⟨funext fun _ => rfl, rfl, rfl, funext fun _ => rfl, funext fun p => ?_⟩
  cases p with
  | name x => rfl
  | port v i => rfl

/-- **(C-b) PROVED**: `/{x} ⊗ id_∅ = /x`, the edge being `ed x`. -/
theorem closureSingle : ClosureSingleStatement S := by
  intro x ed hXY hinj
  refine ⟨funext fun y => ?_, rfl, rfl, funext fun v => ?_, funext fun p => ?_⟩
  · show (Nat.beq y x || false) = Nat.beq y x
    cases Nat.beq y x <;> rfl
  · show closureEdge (NSet.single x) ed v = Nat.beq v (ed x)
    refine bool_eq_of_iff ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy, e⟩ := closureEdge_iff.mp h
      have hy' : Nat.beq y x = true := hy
      rw [← e, Nat.eq_of_beq_eq_true hy']
      exact Nat.beq_refl _
    · exact closureEdge_iff.mpr ⟨x, Nat.beq_refl x, (Nat.eq_of_beq_eq_true h).symm⟩
  · cases p with
    | name y =>
        rcases Nat.decEq y x with hne | heq
        · have hb : Nat.beq y x = false := beq_false_of_ne hne
          rw [closure_link_name_not hXY hinj (show (NSet.single x).mem y = false from hb),
            closure1_link_name_ne _ hb]
          rfl
        · rw [heq, closure_link_name_mem hXY hinj (show (NSet.single x).mem x = true from
            Nat.beq_refl x), closure1_link_name_self]
    | port v i => rfl

/-- **(C-c) PROVED**: for `x ∉ X`, `/({x} ∪ X) ⊗ id_Y = /x ⊗ (/X ⊗ id_Y)`. -/
theorem closureCons : ClosureConsStatement S := by
  intro x X Y ed hx h₁ i₁ h₂ i₂ hd hX hY
  refine ⟨funext fun y => ?_, funext fun _ => rfl, funext fun _ => rfl,
    funext fun v => closureEdge_single_union x X ed v, funext fun p => ?_⟩
  · show ((Nat.beq y x || X.mem y) || Y.mem y) = (Nat.beq y x || (X.mem y || Y.mem y))
    cases Nat.beq y x <;> cases X.mem y <;> cases Y.mem y <;> rfl
  · cases p with
    | name y =>
        show (closure (S := S) ((NSet.single x).union X) Y ed h₁ i₁).link (.name y) =
          tensorLink (closure1 (S := S) x (ed x)) (closure (S := S) X Y ed h₂ i₂) (.name y)
        rcases Nat.decEq y x with hne | heq
        · have hb : Nat.beq y x = false := beq_false_of_ne hne
          rw [tensorLink_name_right _ _ (show (NSet.single x).mem y = false from hb)]
          cases hy : X.mem y with
          | true =>
              rw [closure_link_name_mem h₁ i₁ (mem_single_union_of_mem x hy),
                closure_link_name_mem h₂ i₂ hy]
          | false =>
              rw [closure_link_name_not h₁ i₁ (show ((NSet.single x).union X).mem y = false by
                show (Nat.beq y x || X.mem y) = false
                rw [hb, hy]
                rfl), closure_link_name_not h₂ i₂ hy]
        · rw [heq, tensorLink_name_left _ _ (show (NSet.single x).mem x = true from
            Nat.beq_refl x), closure_link_name_mem h₁ i₁ (mem_single_union_self x X),
            closure1_link_name_self]
    | port v i => rfl

/-! ## The extra hypotheses of (C-c) follow from `x ∉ X`, `h₁`, `i₁` -/

/-- `h₂`: `X` is disjoint from `Y`, since `{x} ∪ X` is. -/
theorem rest_disjoint_of_cons {x : Nat} {X Y : NSet}
    (h₁ : ((NSet.single x).union X).Disjoint Y) : X.Disjoint Y :=
  fun y h => h₁ y ⟨mem_single_union_of_mem x h.1, h.2⟩

/-- `i₂`: `ed` is injective on `X`, since it is on `{x} ∪ X`. -/
theorem rest_injective_of_cons {x : Nat} {X : NSet} {ed : Nat → Nat}
    (i₁ : ∀ y y', ((NSet.single x).union X).mem y = true →
      ((NSet.single x).union X).mem y' = true → ed y = ed y' → y = y') :
    ∀ y y', X.mem y = true → X.mem y' = true → ed y = ed y' → y = y' :=
  fun y y' h h' e => i₁ y y' (mem_single_union_of_mem x h) (mem_single_union_of_mem x h') e

/-- `hd`: the supports of `/x` and `/X ⊗ id_Y` are disjoint: the edge of
    `x` is not an edge of `/X`, by `x ∉ X` and the injectivity of `ed`. -/
theorem closure1_disjoint_closure {x : Nat} {X Y : NSet} {ed : Nat → Nat}
    (hx : X.mem x = false)
    (i₁ : ∀ y y', ((NSet.single x).union X).mem y = true →
      ((NSet.single x).union X).mem y' = true → ed y = ed y' → y = y')
    (h₂ : X.Disjoint Y)
    (i₂ : ∀ y y', X.mem y = true → X.mem y' = true → ed y = ed y' → y = y') :
    (closure1 (S := S) x (ed x)).Disjoint (closure (S := S) X Y ed h₂ i₂) := by
  intro v h
  have h1 : Nat.beq v (ed x) = true := h.1
  have h2 : closureEdge X ed v = true := h.2
  obtain ⟨y, hy, e⟩ := closureEdge_iff.mp h2
  have e' : y = x := i₁ y x (mem_single_union_of_mem x hy) (mem_single_union_self x X)
    (e.trans (Nat.eq_of_beq_eq_true h1))
  rw [e', hx] at hy
  exact nomatch hy

/-- `hX`: `{x}` is disjoint from `X ∪ Y`, by `x ∉ X` and `h₁` (`x ∉ Y`). -/
theorem single_disjoint_rest {x : Nat} {X Y : NSet} (hx : X.mem x = false)
    (h₁ : ((NSet.single x).union X).Disjoint Y) : (NSet.single x).Disjoint (X.union Y) := by
  intro y h
  have e : y = x := Nat.eq_of_beq_eq_true h.1
  have h' : (X.mem y || Y.mem y) = true := h.2
  rw [e, hx] at h'
  exact h₁ x ⟨mem_single_union_self x X, h'⟩

/-- `hY`: `∅` is disjoint from every `Y`. -/
theorem empty_disjoint (Y : NSet) : NSet.empty.Disjoint Y := fun _ h => nomatch h.1

/-- **(C-c) with only its three proper hypotheses** `x ∉ X`, `h₁`, `i₁`: the
    other five definedness conditions are derived. PROVED. -/
theorem closureCons_derived (x : Nat) (X Y : NSet) (ed : Nat → Nat) (hx : X.mem x = false)
    (h₁ : ((NSet.single x).union X).Disjoint Y)
    (i₁ : ∀ y y', ((NSet.single x).union X).mem y = true →
      ((NSet.single x).union X).mem y' = true → ed y = ed y' → y = y') :
    Same (closure (S := S) ((NSet.single x).union X) Y ed h₁ i₁)
      ((closure1 (S := S) x (ed x)).tensor
        (closure (S := S) X Y ed (rest_disjoint_of_cons h₁) (rest_injective_of_cons i₁))
        (closure1_disjoint_closure hx i₁ (rest_disjoint_of_cons h₁) (rest_injective_of_cons i₁))
        (single_disjoint_rest hx h₁) (empty_disjoint Y)) :=
  closureCons x X Y ed hx h₁ i₁ _ _ _ _ _

end Bigraph.Concrete.LiG


/-! ## A concrete instance of (C-c): `x = 0`, `X = {1}`, `Y = {2}`, `ed n = n + 10`

  The hypotheses of `closureCons_derived` are dischargeable, and both sides
  are the intended link graph: no nodes; the edges are exactly 10 and 11;
  name 0 is linked to edge 10, name 1 to edge 11, name 2 to the outer name
  2; no other name is linked. Every `example` is checked by the kernel
  (`rfl`, `decide`); none uses `native_decide`. -/

namespace Bigraph.Concrete.LiG.ClosureInstance

variable {Ctrl : Type} (S : Sig Ctrl)

/-- `{0} ∪ {1}` is disjoint from `{2}`. -/
theorem names_disjoint : ((NSet.single 0).union (NSet.single 1)).Disjoint (NSet.single 2) := by
  intro y h
  have e : y = 2 := Nat.eq_of_beq_eq_true h.2
  have h' := h.1
  rw [e] at h'
  exact absurd h' (by decide)

/-- `n ↦ n + 10` is injective (on `{0} ∪ {1}`). -/
theorem edges_injective : ∀ y y', ((NSet.single 0).union (NSet.single 1)).mem y = true →
    ((NSet.single 0).union (NSet.single 1)).mem y' = true →
    (fun n => n + 10) y = (fun n => n + 10) y' → y = y' :=
  fun _ _ _ _ e => Nat.add_right_cancel e

/-- The left side of (C-c): `/{0, 1} ⊗ id_{2}`. -/
def whole : LiG S (((NSet.single 0).union (NSet.single 1)).union (NSet.single 2)) (NSet.single 2) :=
  closure ((NSet.single 0).union (NSet.single 1)) (NSet.single 2) (fun n => n + 10)
    names_disjoint edges_injective

/-- The right side of (C-c): `/0 ⊗ (/{1} ⊗ id_{2})`. -/
def parts : LiG S ((NSet.single 0).union ((NSet.single 1).union (NSet.single 2)))
    (NSet.empty.union (NSet.single 2)) :=
  (closure1 0 10).tensor
    (closure (NSet.single 1) (NSet.single 2) (fun n => n + 10)
      (rest_disjoint_of_cons names_disjoint) (rest_injective_of_cons edges_injective))
    (closure1_disjoint_closure (ed := fun n => n + 10) rfl edges_injective
      (rest_disjoint_of_cons names_disjoint) (rest_injective_of_cons edges_injective))
    (single_disjoint_rest rfl names_disjoint) (empty_disjoint _)

/-- **(C-c) applies**: its three hypotheses hold here, and the derived form
    gives `whole` and `parts` the same link graph. -/
theorem whole_same_parts : Same (whole S) (parts S) :=
  closureCons_derived 0 (NSet.single 1) (NSet.single 2) (fun n => n + 10) rfl
    names_disjoint edges_injective

/-! The links of both sides. -/

example : (whole S).link (.name 0) = some (.edge 10) := rfl
example : (whole S).link (.name 1) = some (.edge 11) := rfl
example : (whole S).link (.name 2) = some (.name 2) := rfl
example : (whole S).link (.name 3) = none := rfl
example : (parts S).link (.name 0) = some (.edge 10) := rfl
example : (parts S).link (.name 1) = some (.edge 11) := rfl
example : (parts S).link (.name 2) = some (.name 2) := rfl
example : (parts S).link (.name 3) = none := rfl

/-! The edges of both sides, at sample numbers… -/

example : (whole S).edge 9 = false := rfl
example : (whole S).edge 10 = true := rfl
example : (whole S).edge 11 = true := rfl
example : (whole S).edge 12 = false := rfl
example : (parts S).edge 9 = false := rfl
example : (parts S).edge 10 = true := rfl
example : (parts S).edge 11 = true := rfl
example : (parts S).edge 12 = false := rfl

/-- …and at every number: the edges of `whole` are exactly 10 and 11. -/
theorem whole_edge_iff (v : Nat) : (whole S).edge v = true ↔ v = 10 ∨ v = 11 := by
  show closureEdge ((NSet.single 0).union (NSet.single 1)) (fun n => n + 10) v = true ↔ _
  rw [closureEdge_iff]
  constructor
  · intro ⟨y, hy, e⟩
    have hy' : (Nat.beq y 0 || Nat.beq y 1) = true := hy
    rcases bor_true.mp hy' with h | h
    · left; rw [← e, Nat.eq_of_beq_eq_true h]
    · right; rw [← e, Nat.eq_of_beq_eq_true h]
  · intro h
    rcases h with h | h
    · exact ⟨0, rfl, h.symm⟩
    · exact ⟨1, rfl, h.symm⟩

/-- The edges of `parts` are exactly 10 and 11. -/
theorem parts_edge_iff (v : Nat) : (parts S).edge v = true ↔ v = 10 ∨ v = 11 := by
  rw [← (whole_same_parts S).2.2.2.1]
  exact whole_edge_iff S v

/-- Neither side has a node. -/
example (v : Nat) : (whole S).ctrl v = none := rfl
example (v : Nat) : (parts S).ctrl v = none := rfl

end Bigraph.Concrete.LiG.ClosureInstance

/-! ## (C-c) with `/x` on the right, and its form on bigraphs

  `Big.closure m X Y ed` is `⟨id_m, /X ⊗ id_Y⟩`. With `/x` as a bigraph of
  width 0 (`Big.closure1`), the bigraph form of (C-c) as stated, `/x` on the
  LEFT, would be

      Big.closure m ({x} ∪ X) Y ed  ~  (Big.closure1 x (ed x)) ⊗ (Big.closure m X Y ed)

  whose right side has faces of width `0 + m`. `0 + m` is not `m` by
  computation (`Nat.add` recurses on its second argument), so the place
  graphs of the two sides, `id_m : PlG S m m` and
  `id_0 ⊗ id_m : PlG S (0 + m) (0 + m)`, have different types, and the law
  cannot be stated without either a transport along `0 + m = m` or a relation
  between place graphs of propositionally equal widths (their parent maps
  compared through `Fin.val`), with a lemma `id_0 ⊗ A ~ A` for it. Neither
  is in the library; that form is NOT stated here and is OPEN.

  With `/x` on the RIGHT the widths are `m + 0`, which is `m` by computation
  (`Face.tensor_zero_width`), the library has `PlG.tensor_id_zero`
  (`A ⊗ id_0 = A`), and the law is immediate from the link-graph law in the
  same order (`LiG.closureSnoc`). That form is PROVED: `Big.closureSnoc`. -/

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

namespace LiG

/-- The supports of `/X ⊗ id_Y` and `/x` are disjoint (`closure1_disjoint_closure`, turned). -/
theorem closure_disjoint_closure1 {x : Nat} {X Y : NSet} {ed : Nat → Nat}
    (hx : X.mem x = false)
    (i₁ : ∀ y y', ((NSet.single x).union X).mem y = true →
      ((NSet.single x).union X).mem y' = true → ed y = ed y' → y = y')
    (h₂ : X.Disjoint Y)
    (i₂ : ∀ y y', X.mem y = true → X.mem y' = true → ed y = ed y' → y = y') :
    (closure (S := S) X Y ed h₂ i₂).Disjoint (closure1 (S := S) x (ed x)) :=
  fun v h => closure1_disjoint_closure hx i₁ h₂ i₂ v ⟨h.2, h.1⟩

/-- `X ∪ Y` is disjoint from `{x}` (`single_disjoint_rest`, turned). -/
theorem rest_disjoint_single {x : Nat} {X Y : NSet} (hx : X.mem x = false)
    (h₁ : ((NSet.single x).union X).Disjoint Y) : (X.union Y).Disjoint (NSet.single x) :=
  fun y h => single_disjoint_rest hx h₁ y ⟨h.2, h.1⟩

/-- Every `Y` is disjoint from `∅`. -/
theorem disjoint_empty (Y : NSet) : Y.Disjoint NSet.empty := fun _ h => nomatch h.2

/-- **(C-c) with `/x` on the right**: for `x ∉ X`,
    `/({x} ∪ X) ⊗ id_Y = (/X ⊗ id_Y) ⊗ /x`. PROVED. -/
theorem closureSnoc (x : Nat) (X Y : NSet) (ed : Nat → Nat) (hx : X.mem x = false)
    (h₁ : ((NSet.single x).union X).Disjoint Y)
    (i₁ : ∀ y y', ((NSet.single x).union X).mem y = true →
      ((NSet.single x).union X).mem y' = true → ed y = ed y' → y = y')
    (h₂ : X.Disjoint Y)
    (i₂ : ∀ y y', X.mem y = true → X.mem y' = true → ed y = ed y' → y = y')
    (hd : (closure (S := S) X Y ed h₂ i₂).Disjoint (closure1 (S := S) x (ed x)))
    (hX : (X.union Y).Disjoint (NSet.single x)) (hY : Y.Disjoint NSet.empty) :
    Same (closure (S := S) ((NSet.single x).union X) Y ed h₁ i₁)
      ((closure (S := S) X Y ed h₂ i₂).tensor (closure1 (S := S) x (ed x)) hd hX hY) := by
  have hxY : Y.mem x = false := by
    cases h : Y.mem x with
    | false => rfl
    | true => exact absurd ⟨mem_single_union_self x X, h⟩ (h₁ x)
  refine ⟨funext fun y => ?_, funext fun y => ?_, funext fun _ => rfl, funext fun v => ?_,
    funext fun p => ?_⟩
  · show ((Nat.beq y x || X.mem y) || Y.mem y) = ((X.mem y || Y.mem y) || Nat.beq y x)
    cases Nat.beq y x <;> cases X.mem y <;> cases Y.mem y <;> rfl
  · show Y.mem y = (Y.mem y || false)
    cases Y.mem y <;> rfl
  · show closureEdge ((NSet.single x).union X) ed v = (closureEdge X ed v || Nat.beq v (ed x))
    rw [closureEdge_single_union]
    cases Nat.beq v (ed x) <;> cases closureEdge X ed v <;> rfl
  · cases p with
    | name y =>
        show (closure (S := S) ((NSet.single x).union X) Y ed h₁ i₁).link (.name y) =
          tensorLink (closure (S := S) X Y ed h₂ i₂) (closure1 (S := S) x (ed x)) (.name y)
        rcases Nat.decEq y x with hne | heq
        · have hb : Nat.beq y x = false := beq_false_of_ne hne
          cases hy : X.mem y with
          | true =>
              rw [tensorLink_name_left _ _ (show (X.union Y).mem y = true by
                show (X.mem y || Y.mem y) = true
                rw [hy]
                rfl), closure_link_name_mem h₁ i₁ (mem_single_union_of_mem x hy),
                closure_link_name_mem h₂ i₂ hy]
          | false =>
              have hn : ((NSet.single x).union X).mem y = false := by
                show (Nat.beq y x || X.mem y) = false
                rw [hb, hy]
                rfl
              cases hy' : Y.mem y with
              | true =>
                  rw [tensorLink_name_left _ _ (show (X.union Y).mem y = true by
                    show (X.mem y || Y.mem y) = true
                    rw [hy, hy']
                    rfl), closure_link_name_not h₁ i₁ hn, closure_link_name_not h₂ i₂ hy]
              | false =>
                  rw [tensorLink_name_right _ _ (show (X.union Y).mem y = false by
                    show (X.mem y || Y.mem y) = false
                    rw [hy, hy']
                    rfl), closure_link_name_not h₁ i₁ hn, closure1_link_name_ne _ hb]
                  exact if_neg (by rw [hy']; exact Bool.false_ne_true)
        · rw [heq, tensorLink_name_right _ _ (show (X.union Y).mem x = false by
            show (X.mem x || Y.mem x) = false
            rw [hx, hxY]
            rfl), closure_link_name_mem h₁ i₁ (mem_single_union_self x X),
            closure1_link_name_self]
    | port v i => rfl

end LiG

namespace Big


/-- **The closure `/x` as a bigraph of width 0**: `⟨id_0, /x⟩ : ⟨0, {x}⟩ → ⟨0, ∅⟩`. -/
def closure1 (x e : Nat) : Big S ⟨0, NSet.single x⟩ ⟨0, NSet.empty⟩ :=
  ⟨PlG.id 0, LiG.closure1 x e, rfl⟩

/-- **(C-c) on bigraphs, `/x` on the right**: for `x ∉ X`,
    `id_m ⊗ /({x} ∪ X) ⊗ id_Y = (id_m ⊗ /X ⊗ id_Y) ⊗ /x`, the right side the
    library's tensor of bigraphs, of widths `m + 0`. PROVED. -/
theorem closureSnoc (m x : Nat) (X Y : NSet) (ed : Nat → Nat) (hx : X.mem x = false)
    (h₁ : ((NSet.single x).union X).Disjoint Y)
    (i₁ : ∀ y y', ((NSet.single x).union X).mem y = true →
      ((NSet.single x).union X).mem y' = true → ed y = ed y' → y = y')
    (h₂ : X.Disjoint Y)
    (i₂ : ∀ y y', X.mem y = true → X.mem y' = true → ed y = ed y' → y = y')
    (hd : (closure (S := S) m X Y ed h₂ i₂).L.Disjoint (closure1 (S := S) x (ed x)).L)
    (hX : (X.union Y).Disjoint (NSet.single x)) (hY : Y.Disjoint NSet.empty) :
    Same (closure (S := S) m ((NSet.single x).union X) Y ed h₁ i₁)
      ((closure (S := S) m X Y ed h₂ i₂).tensor (closure1 (S := S) x (ed x)) hd hX hY) :=
  ⟨(PlG.tensor_id_zero (PlG.id m) (disjointP hd)).symm, LiG.closureSnoc x X Y ed hx h₁ i₁ h₂ i₂ hd hX hY⟩

/-- `Big.closureSnoc` with only the three proper hypotheses. PROVED. -/
theorem closureSnoc_derived (m x : Nat) (X Y : NSet) (ed : Nat → Nat) (hx : X.mem x = false)
    (h₁ : ((NSet.single x).union X).Disjoint Y)
    (i₁ : ∀ y y', ((NSet.single x).union X).mem y = true →
      ((NSet.single x).union X).mem y' = true → ed y = ed y' → y = y') :
    Same (closure (S := S) m ((NSet.single x).union X) Y ed h₁ i₁)
      ((closure (S := S) m X Y ed (LiG.rest_disjoint_of_cons h₁)
          (LiG.rest_injective_of_cons i₁)).tensor (closure1 (S := S) x (ed x))
        (LiG.closure_disjoint_closure1 hx i₁ (LiG.rest_disjoint_of_cons h₁)
          (LiG.rest_injective_of_cons i₁))
        (LiG.rest_disjoint_single hx h₁) (LiG.disjoint_empty Y)) :=
  closureSnoc m x X Y ed hx h₁ i₁ _ _ _ _ _

end Big

end Bigraph.Concrete


/-! ## The merge law

  `mergeN m X` is the tensor of `mergeN m ∅` (BiCoq §2.2.2's `merge_m`) with
  the identity `id_⟨0,X⟩`. The widths of the right side are `m + 0` and
  `1 + 0`, which are `m` and `1` by computation, so no cast arises; the name
  sets `∅ ∪ X` and `X` are compared by `Big.Same`. -/

namespace Bigraph.Concrete.Big

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **The merge law**: `mergeN m X ≐ mergeN m ∅ ⊗ id_⟨0,X⟩`. -/
def MergeIdStatement (S : Sig Ctrl) : Prop :=
  ∀ (m : Nat) (X : NSet)
    (h : (mergeN (S := S) m NSet.empty).L.Disjoint (Big.id (S := S) ⟨0, X⟩).L)
    (hX : NSet.empty.Disjoint X),
    Same (mergeN (S := S) m X)
      ((mergeN (S := S) m NSet.empty).tensor (Big.id ⟨0, X⟩) h hX hX)

/-- **The merge law, PROVED.** -/
theorem mergeId (S : Sig Ctrl) : MergeIdStatement S := by
  intro m X h hX
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
  · exact (PlG.tensor_id_zero (S := S) (PlG.placing (fun _ => (0 : Fin 1)) : PlG S m 1)
      (Big.disjointP h)).symm
  · funext p
    cases p <;> rfl

/-- The definedness conditions of the right side always hold. -/
theorem mergeId_derived (S : Sig Ctrl) (m : Nat) (X : NSet) :
    ∃ (h : (mergeN (S := S) m NSet.empty).L.Disjoint (Big.id (S := S) ⟨0, X⟩).L)
      (hX : NSet.empty.Disjoint X),
      Same (mergeN (S := S) m X)
        ((mergeN (S := S) m NSet.empty).tensor (Big.id ⟨0, X⟩) h hX hX) :=
  ⟨fun _ hv => Bool.noConfusion hv.1, fun _ hv => Bool.noConfusion hv.1,
    mergeId S m X (fun _ hv => Bool.noConfusion hv.1) (fun _ hv => Bool.noConfusion hv.1)⟩

/-- The width-0 bigraph carrying a multiple closure: `⟨id₀, /X ⊗ id_Y⟩`. -/
def closureW (X Y : NSet) (ed : Nat → Nat) (hXY : X.Disjoint Y)
    (hinj : ∀ x x', X.mem x = true → X.mem x' = true → ed x = ed x' → x = x') :
    Big S ⟨0, X.union Y⟩ ⟨0, Y⟩ :=
  ⟨PlG.id 0, LiG.closure X Y ed hXY hinj, rfl⟩

/-- **The bigraph-level closure is `id_⟨m,∅⟩ ⊗ ⟨id₀, /X ⊗ id_Y⟩`**: the width
    `m` of `Big.closure` is a tensor with an identity. Widths `m + 0` are `m`
    by computation; the name sets are compared by `Big.Same`. -/
theorem closure_same_id_tensor (m : Nat) (X Y : NSet) (ed : Nat → Nat) (hXY : X.Disjoint Y)
    (hinj : ∀ x x', X.mem x = true → X.mem x' = true → ed x = ed x' → x = x')
    (h : (Big.id (S := S) ⟨m, NSet.empty⟩).L.Disjoint (closureW (S := S) X Y ed hXY hinj).L)
    (hX : NSet.empty.Disjoint (X.union Y)) (hY : NSet.empty.Disjoint Y) :
    Same (closure (S := S) m X Y ed hXY hinj)
      ((Big.id ⟨m, NSet.empty⟩).tensor (closureW X Y ed hXY hinj) h hX hY) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
  · exact (PlG.tensor_id_zero (S := S) (PlG.id m) (Big.disjointP h)).symm
  · funext p
    cases p <;> rfl

end Bigraph.Concrete.Big

