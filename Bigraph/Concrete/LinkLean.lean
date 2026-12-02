/-
  **Idle edges and leanness for concrete link graphs** (TR-580 Def 8.2 and
  p. 57).

  An edge is idle when no point is linked to it, and a link graph is lean
  when it has no idle edge.  `A.lean` discards the idle edges of `A`, and
  `A.addE E` adds a finite set `E` of fresh idle edges (TR-580's `A^E`).
  Every link graph is its lean part with its idle edges added back
  (`eq_addE_lean`), and discarding idle edges commutes with composition up
  to a second discarding (`lean_comp`): composition can make an edge idle
  (an edge reached only through an inner name that the inner factor does
  not use), never the reverse.

  Whether an edge is used is decided by listing the points (`points`).
-/
import Bigraph.Concrete.Link

set_option autoImplicit false

namespace Bigraph.Concrete

/-- `(a && b) = true` splits. -/
theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact ⟨rfl, rfl⟩

namespace LiG

variable {Ctrl : Type} {S : Sig Ctrl} {X Y : NSet}

/-! ## Listing the points -/

/-- The ports of `v`, listed. -/
def portsOf (A : LiG S X Y) (v : Nat) : List Pt :=
  match A.ctrl v with
  | some c => (List.range (S.ar c)).map (Pt.port v)
  | none => []

/-- The points of `A`, listed: the inner names, then the ports. -/
def points (A : LiG S X Y) : List Pt :=
  ((List.range X.bound).filter X.mem).map Pt.name ++ (List.range A.bound).flatMap A.portsOf

/-- An edge is not a node. -/
theorem ctrl_none_of_edge (A : LiG S X Y) {v : Nat} (h : A.edge v = true) : A.ctrl v = none := by
  cases hc : A.ctrl v with
  | none => rfl
  | some c =>
      have := A.node_edge v (by rw [hc]; exact fun h' => nomatch h')
      rw [h] at this; exact nomatch this

/-- A node is below the bound. -/
theorem lt_bound_of_node (A : LiG S X Y) {v : Nat} {c : Ctrl} (h : A.ctrl v = some c) :
    v < A.bound :=
  Nat.lt_of_not_le fun hle => by
    have := A.bound_spec v hle
    rw [h] at this
    exact nomatch this

/-- An edge is below the bound. -/
theorem lt_bound_of_edge (A : LiG S X Y) {v : Nat} (h : A.edge v = true) : v < A.bound :=
  Nat.lt_of_not_le fun hle => by
    have := (bor_false (A.bound_spec v hle)).2
    rw [h] at this
    exact nomatch this

/-- **Every linked point is listed.** -/
theorem mem_points (A : LiG S X Y) {p : Pt} (h : (A.link p).isSome = true) : p ∈ A.points := by
  cases p with
  | name x =>
      rw [A.dom_name x] at h
      have hx : x < X.bound := Nat.lt_of_not_le fun hle => by
        rw [X.bound_spec x hle] at h; exact nomatch h
      exact List.mem_append.mpr
        (.inl (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr hx, h⟩, rfl⟩))
  | port v i =>
      rw [A.dom_port v i] at h
      cases hc : A.ctrl v with
      | none =>
          have : portB S A.ctrl v i = false := by unfold portB; rw [hc]
          rw [this] at h; exact nomatch h
      | some c =>
          have hi : i < S.ar c := by
            have : portB S A.ctrl v i = decide (i < S.ar c) := by unfold portB; rw [hc]
            rw [this] at h; exact of_decide_eq_true h
          refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr
            ⟨v, List.mem_range.mpr (A.lt_bound_of_node hc), ?_⟩))
          show Pt.port v i ∈ (match A.ctrl v with
            | some c => (List.range (S.ar c)).map (Pt.port v) | none => [])
          rw [hc]
          exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-! ## Used and idle edges -/

/-- `e` is used: some point is linked to it. -/
def usedB (A : LiG S X Y) (e : Nat) : Bool :=
  A.points.any fun p => decide (A.link p = some (.edge e))

theorem usedB_iff (A : LiG S X Y) (e : Nat) :
    A.usedB e = true ↔ ∃ p, A.link p = some (.edge e) := by
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    exact ⟨p, of_decide_eq_true hp⟩
  · rintro ⟨p, hp⟩
    exact List.any_eq_true.mpr ⟨p, A.mem_points (by rw [hp]; rfl), decide_eq_true hp⟩

/-- Whether an edge is used depends only on the links. -/
theorem usedB_congr {X' Y' : NSet} {A : LiG S X Y} {B : LiG S X' Y'} (h : A.link = B.link)
    (e : Nat) : A.usedB e = B.usedB e := by
  cases hA : A.usedB e <;> cases hB : B.usedB e
  · rfl
  · have := (B.usedB_iff e).mp hB
    rw [← h] at this
    rw [(A.usedB_iff e).mpr this] at hA; exact nomatch hA
  · have := (A.usedB_iff e).mp hA
    rw [h] at this
    rw [(B.usedB_iff e).mpr this] at hB; exact nomatch hB
  · rfl

/-- **`A` is lean**: no idle edge (TR-580 Def 8.2). -/
def IsLean (A : LiG S X Y) : Prop := ∀ e, A.edge e = true → ∃ p, A.link p = some (.edge e)

/-- **`A` has no idle names**: every name of its outer face is linked to. -/
def NoIdleNames (A : LiG S X Y) : Prop := ∀ y, Y.mem y = true → ∃ p, A.link p = some (.name y)

/-! ## Discarding the idle edges -/

/-- **`A` without its idle edges.** -/
def lean (A : LiG S X Y) : LiG S X Y where
  ctrl := A.ctrl
  edge := fun e => A.edge e && A.usedB e
  link := A.link
  bound := tightB (fun v => (A.ctrl v).isSome || (A.edge v && A.usedB v)) A.bound
  bound_spec := tightB_spec _ _ (fun v hv => by
    have h := bor_false (A.bound_spec v hv)
    show ((A.ctrl v).isSome || (A.edge v && A.usedB v)) = false
    rw [h.1, h.2]; rfl)
  bound_tight := tightB_tight _ _
  node_edge := fun v hv => by
    show (A.edge v && A.usedB v) = false
    rw [A.node_edge v hv]; rfl
  dom_name := A.dom_name
  dom_port := A.dom_port
  cod_edge := fun p e h => by
    show (A.edge e && A.usedB e) = true
    rw [A.cod_edge p e h, (A.usedB_iff e).mpr ⟨p, h⟩]; rfl
  cod_name := A.cod_name

/-- `A.lean` is lean. -/
theorem lean_isLean (A : LiG S X Y) : A.lean.IsLean :=
  fun e h => (A.usedB_iff e).mp (band_true h).2

/-- A lean link graph is its own lean part. -/
theorem lean_eq_self {A : LiG S X Y} (h : A.IsLean) : A.lean = A := by
  refine ext rfl ?_ rfl (A := A.lean) (B := A)
  funext e
  show (A.edge e && A.usedB e) = A.edge e
  cases he : A.edge e with
  | false => rfl
  | true => rw [(A.usedB_iff e).mpr (h e he)]; rfl

/-- The support of `A.lean` is in that of `A`. -/
theorem supp_lean (A : LiG S X Y) {v : Nat} (h : A.lean.supp v = true) : A.supp v = true := by
  rcases bor_true.mp h with h' | h'
  · exact bor_true.mpr (.inl h')
  · exact bor_true.mpr (.inr (band_true h').1)

/-! ## Adding fresh idle edges -/

/-- **`A` with a finite set `E` of fresh edges added, all idle**: TR-580's
    `A^E`. -/
def addE (A : LiG S X Y) (E : NSet) (hE : ∀ v, E.mem v = true → A.supp v = false) :
    LiG S X Y where
  ctrl := A.ctrl
  edge := fun e => A.edge e || E.mem e
  link := A.link
  bound := tightB (fun v => (A.ctrl v).isSome || (A.edge v || E.mem v)) (A.bound + E.bound)
  bound_spec := tightB_spec _ _ (fun v hv => by
    have h := bor_false (A.bound_spec v (Nat.le_trans (Nat.le_add_right _ _) hv))
    show ((A.ctrl v).isSome || (A.edge v || E.mem v)) = false
    rw [h.1, h.2, E.bound_spec v (Nat.le_trans (Nat.le_add_left _ _) hv)]; rfl)
  bound_tight := tightB_tight _ _
  node_edge := fun v hv => by
    show (A.edge v || E.mem v) = false
    rw [A.node_edge v hv]
    cases hEv : E.mem v with
    | false => rfl
    | true =>
        have := hE v hEv
        rw [A.supp_of_node hv] at this; exact nomatch this
  dom_name := A.dom_name
  dom_port := A.dom_port
  cod_edge := fun p e h => by
    show (A.edge e || E.mem e) = true
    rw [A.cod_edge p e h]; rfl
  cod_name := A.cod_name

/-- The idle edges of `A`, as a finite set. -/
def idleSet (A : LiG S X Y) : NSet :=
  NSet.ofTest (fun e => A.edge e && !A.usedB e) A.bound (fun e he => by
    show (A.edge e && !A.usedB e) = false
    rw [(bor_false (A.bound_spec e he)).2]; rfl)

/-- The idle edges are fresh for the lean part. -/
theorem idleSet_fresh (A : LiG S X Y) :
    ∀ v, A.idleSet.mem v = true → A.lean.supp v = false := by
  intro v hv
  have h := band_true hv
  show ((A.ctrl v).isSome || (A.edge v && A.usedB v)) = false
  rw [A.ctrl_none_of_edge h.1]
  cases hu : A.usedB v with
  | false => rw [h.1]; rfl
  | true => rw [hu] at h; exact nomatch h.2

/-- **A link graph is its lean part with its idle edges added back.** -/
theorem eq_addE_lean (A : LiG S X Y) : A = A.lean.addE A.idleSet A.idleSet_fresh := by
  refine ext rfl ?_ rfl (A := A) (B := A.lean.addE A.idleSet A.idleSet_fresh)
  funext e
  show A.edge e = ((A.edge e && A.usedB e) || (A.edge e && !A.usedB e))
  cases A.edge e <;> cases A.usedB e <;> rfl

/-- Adding fresh idle edges and discarding them again gives the lean part. -/
theorem lean_addE (A : LiG S X Y) (E : NSet) (hE : ∀ v, E.mem v = true → A.supp v = false) :
    (A.addE E hE).lean = A.lean := by
  refine ext rfl ?_ rfl (A := (A.addE E hE).lean) (B := A.lean)
  funext e
  show ((A.edge e || E.mem e) && (A.addE E hE).usedB e) = (A.edge e && A.usedB e)
  rw [usedB_congr (A := A.addE E hE) (B := A) rfl e]
  cases hEe : E.mem e with
  | false => cases A.edge e <;> rfl
  | true =>
      have hs := hE e hEe
      have hAe : A.edge e = false := (bor_false hs).2
      rw [hAe]
      cases hu : A.usedB e with
      | false => rfl
      | true =>
          obtain ⟨p, hp⟩ := (A.usedB_iff e).mp hu
          rw [A.cod_edge p e hp] at hAe; exact nomatch hAe

/-- The lean part is idempotent. -/
theorem lean_lean (A : LiG S X Y) : A.lean.lean = A.lean :=
  lean_eq_self A.lean_isLean

/-! ## Composition and idle edges -/

variable {Z : NSet}

/-- An edge used in `B ∘ A` is used in `A` or in `B`. -/
theorem used_of_comp (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) {e : Nat}
    (h : (B.comp A hd).usedB e = true) :
    (A.edge e = true ∧ A.usedB e = true) ∨ (B.edge e = true ∧ B.usedB e = true) := by
  obtain ⟨p, hp⟩ := ((B.comp A hd).usedB_iff e).mp h
  have viaA : ∀ q, (A.link q).bind (liftL B) = some (.edge e) →
      (A.edge e = true ∧ A.usedB e = true) ∨ (B.edge e = true ∧ B.usedB e = true) := by
    intro q hq
    rcases bind_liftL_some B hq with ⟨h1, _⟩ | ⟨y, _, h2⟩
    · exact .inl ⟨A.cod_edge q e h1, (A.usedB_iff e).mpr ⟨q, h1⟩⟩
    · exact .inr ⟨B.cod_edge _ e h2, (B.usedB_iff e).mpr ⟨_, h2⟩⟩
  cases p with
  | name x => exact viaA _ hp
  | port v i =>
      cases hA : A.ctrl v with
      | some c =>
          have hp' : compLink B A (.port v i) = some (.edge e) := hp
          rw [compLink_port_of_some B A hA] at hp'
          exact viaA _ hp'
      | none =>
          have hp' : compLink B A (.port v i) = some (.edge e) := hp
          rw [compLink_port_of_none B A hA] at hp'
          exact .inr ⟨B.cod_edge _ e hp', (B.usedB_iff e).mpr ⟨_, hp'⟩⟩

/-- The lean parts of disjoint link graphs are disjoint. -/
theorem disjoint_lean {X' Y' : NSet} {A : LiG S X Y} {B : LiG S X' Y'} (h : A.Disjoint B) :
    A.lean.Disjoint B.lean :=
  fun v ⟨hA, hB⟩ => h v ⟨A.supp_lean hA, B.supp_lean hB⟩

/-- **Discarding idle edges commutes with composition**, up to a second
    discarding: `(B ∘ A)ᴸ = (Bᴸ ∘ Aᴸ)ᴸ`. -/
theorem lean_comp (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) :
    (B.comp A hd).lean = (B.lean.comp A.lean (disjoint_lean hd)).lean := by
  have hl : (B.comp A hd).link = (B.lean.comp A.lean (disjoint_lean hd)).link := rfl
  refine ext rfl ?_ hl (A := (B.comp A hd).lean) (B := (B.lean.comp A.lean (disjoint_lean hd)).lean)
  funext e
  show ((A.edge e || B.edge e) && (B.comp A hd).usedB e) =
    (((A.edge e && A.usedB e) || (B.edge e && B.usedB e)) &&
      (B.lean.comp A.lean (disjoint_lean hd)).usedB e)
  rw [← usedB_congr hl e]
  cases hu : (B.comp A hd).usedB e with
  | false => cases A.edge e <;> cases B.edge e <;> cases A.usedB e <;> cases B.usedB e <;> rfl
  | true =>
      rcases used_of_comp B A hd hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]; cases A.edge e <;> cases A.usedB e <;> rfl

end LiG

end Bigraph.Concrete

