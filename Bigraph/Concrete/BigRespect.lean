/-
  **Lean-support equivalence respects the standard transitions** (TR-580
  Prop 9.11(2), Prop 12.5 and Def 9.12; Milner's book draft,
  [Mil08, Def 8.5 and Prop 8.9]).

  Three results about idle edges and IPOs in ´BIG, and the transfer they
  give.

  * **Prop 9.11(2)** (`ipo_addE`): extending `A₀` and the opposite leg
    `B₁` by one set `E` of fresh idle edges preserves and reflects IPOs.  `E` is
    fresh for all four arrows of the square.
  * **Labels are lean** (Prop 12.5(1), `label_isLean`).
  * **`≎` respects the standard transitions** (Prop 12.5(2),
    `leanCong_respects`), with `≎` a static congruence including `≏`
    (`leanCong`, Def 9.12).

  **The hypothesis on redexes.**  TR-580 assumes only that every redex is
  lean.  Here every ground redex is lean AND has no idle names, Milner's
  condition (book draft, Def 8.5: no root or name of `R` may be idle).
  Leanness alone does not suffice, REFUTED by a kernel-checked
  counterexample (`IdleNameCounter.lean`): a redex with an idle outer name
  `y` has IPOs whose context `D` links `y` to an idle edge of the agent, so
  an agent can have a transition that its lean part lacks.  With both conditions, an
  idle edge of the composite `L ∘ a = D ∘ r` of a transition is never an
  edge of `r` (which is lean) and is idle in `D` (whose inner names, the
  outer names of `r`, are all used by `r`): `idle_left_of_comp`.  That gives
  (i) the labels are lean: an idle edge of `L` makes `(Lᴸ, D − E)` with
  `id^E` a relative bound whose mediator `j` would satisfy
  `id^E ∘ j = id`, impossible; and (ii) the idle edges `E` of the agent are
  idle edges of `D`, so `D = D'^E` and Prop 9.11(2) moves the transition
  from `a` to its lean part.
-/
import Bigraph.Concrete.BigLean
import Bigraph.Concrete.Transfer

set_option autoImplicit false

namespace Bigraph.Concrete

/-- `(a || false) = a`. -/
theorem bor_false_right (a : Bool) : (a || false) = a := by
  cases a <;> rfl

/-- `(!b) = true` gives `b = false`. -/
theorem eq_false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact nomatch h

/-- Two booleans true together are equal. -/
theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) (fun h' => nomatch h')
  · exact absurd (h.mp rfl) (fun h' => nomatch h')
  · rfl

namespace LiG

variable {Ctrl : Type} {S : Sig Ctrl} {X Y Z : NSet}

/-! ## Idle edges -/

/-- **`e` is idle in `A`**: no point of `A` is linked to it. -/
def Idle (A : LiG S X Y) (e : Nat) : Prop := ∀ p, A.link p ≠ some (.edge e)

/-- An unused edge is idle. -/
theorem idle_of_usedB {A : LiG S X Y} {e : Nat} (h : A.usedB e = false) : A.Idle e :=
  fun p hp => by
    rw [(A.usedB_iff e).mpr ⟨p, hp⟩] at h
    exact nomatch h

/-- A non-edge is idle. -/
theorem idle_of_edge_false {A : LiG S X Y} {e : Nat} (h : A.edge e = false) : A.Idle e :=
  fun p hp => by
    rw [A.cod_edge p e hp] at h
    exact nomatch h

/-- A member of the idle set is an idle edge. -/
theorem idleSet_spec (A : LiG S X Y) {e : Nat} (h : A.idleSet.mem e = true) :
    A.edge e = true ∧ A.Idle e :=
  ⟨(band_true h).1, idle_of_usedB (eq_false_of_not_true (band_true h).2)⟩

/-! ## Removing idle edges -/

/-- **`A` with the idle edges `E` removed**: the inverse of `addE`. -/
def subE (A : LiG S X Y) (E : NSet) (hE : ∀ e, E.mem e = true → A.Idle e) : LiG S X Y where
  ctrl := A.ctrl
  edge := fun e => A.edge e && !E.mem e
  link := A.link
  bound := tightB (fun v => (A.ctrl v).isSome || (A.edge v && !E.mem v)) A.bound
  bound_spec := tightB_spec _ _ (fun v hv => by
    have h := bor_false (A.bound_spec v hv)
    show ((A.ctrl v).isSome || (A.edge v && !E.mem v)) = false
    rw [h.1, h.2]; rfl)
  bound_tight := tightB_tight _ _
  node_edge := fun v hv => by
    show (A.edge v && !E.mem v) = false
    rw [A.node_edge v hv]; rfl
  dom_name := A.dom_name
  dom_port := A.dom_port
  cod_edge := fun p e h => by
    show (A.edge e && !E.mem e) = true
    cases hm : E.mem e with
    | true => exact absurd h (hE e hm p)
    | false => rw [A.cod_edge p e h]; rfl
  cod_name := A.cod_name

/-- The removed edges are fresh for `A − E`, when they are edges of `A`. -/
theorem fresh_subE (A : LiG S X Y) (E : NSet) (hE : ∀ e, E.mem e = true → A.Idle e)
    (hEd : ∀ e, E.mem e = true → A.edge e = true) :
    ∀ v, E.mem v = true → (A.subE E hE).supp v = false := by
  intro v hv
  show ((A.ctrl v).isSome || (A.edge v && !E.mem v)) = false
  rw [A.ctrl_none_of_edge (hEd v hv), hv]
  cases A.edge v <;> rfl

/-- **Removing idle edges and adding them back gives `A`.** -/
theorem subE_addE (A : LiG S X Y) (E : NSet) (hE : ∀ e, E.mem e = true → A.Idle e)
    (hEd : ∀ e, E.mem e = true → A.edge e = true)
    (h' : ∀ v, E.mem v = true → (A.subE E hE).supp v = false) :
    (A.subE E hE).addE E h' = A := by
  refine ext rfl ?_ rfl (A := (A.subE E hE).addE E h') (B := A)
  funext e
  show ((A.edge e && !E.mem e) || E.mem e) = A.edge e
  cases hm : E.mem e with
  | true => rw [hEd e hm]; rfl
  | false => cases A.edge e <;> rfl

/-- The support of `A^E` is that of `A` with `E`. -/
theorem supp_addE (A : LiG S X Y) (E : NSet) (h : ∀ v, E.mem v = true → A.supp v = false)
    (v : Nat) : (A.addE E h).supp v = (A.supp v || E.mem v) := by
  show ((A.ctrl v).isSome || (A.edge v || E.mem v)) = (((A.ctrl v).isSome || A.edge v) || E.mem v)
  cases (A.ctrl v).isSome <;> cases A.edge v <;> cases E.mem v <;> rfl

/-- **Adding the same fresh edges is injective.** -/
theorem addE_inj {A B : LiG S X Y} {E : NSet} {hA : ∀ v, E.mem v = true → A.supp v = false}
    {hB : ∀ v, E.mem v = true → B.supp v = false} (h : A.addE E hA = B.addE E hB) : A = B := by
  have hc' : (A.addE E hA).ctrl = (B.addE E hB).ctrl := congrArg LiG.ctrl h
  have hl' : (A.addE E hA).link = (B.addE E hB).link := congrArg LiG.link h
  have hc : A.ctrl = B.ctrl := hc'
  have hl : A.link = B.link := hl'
  refine ext hc ?_ hl
  funext e
  have he : (A.edge e || E.mem e) = (B.edge e || E.mem e) := congrFun (congrArg LiG.edge h) e
  cases hm : E.mem e with
  | true => rw [(bor_false (hA e hm)).2, (bor_false (hB e hm)).2]
  | false =>
      rw [hm, bor_false_right, bor_false_right] at he
      exact he

/-! ## Composition and idle edges -/

/-- **`B ∘ A^E = (B ∘ A)^E`.** -/
theorem comp_addE_right (B : LiG S Y Z) (A : LiG S X Y) (E : NSet)
    (hA : ∀ v, E.mem v = true → A.supp v = false) (hd : (A.addE E hA).Disjoint B)
    (hd' : A.Disjoint B) (hx : ∀ v, E.mem v = true → (B.comp A hd').supp v = false) :
    B.comp (A.addE E hA) hd = (B.comp A hd').addE E hx := by
  refine ext rfl ?_ rfl (A := B.comp (A.addE E hA) hd) (B := (B.comp A hd').addE E hx)
  funext v
  show ((A.edge v || E.mem v) || B.edge v) = ((A.edge v || B.edge v) || E.mem v)
  cases A.edge v <;> cases E.mem v <;> cases B.edge v <;> rfl

/-- **`B^E ∘ A = (B ∘ A)^E`.** -/
theorem comp_addE_left (B : LiG S Y Z) (A : LiG S X Y) (E : NSet)
    (hB : ∀ v, E.mem v = true → B.supp v = false) (hd : A.Disjoint (B.addE E hB))
    (hd' : A.Disjoint B) (hx : ∀ v, E.mem v = true → (B.comp A hd').supp v = false) :
    (B.addE E hB).comp A hd = (B.comp A hd').addE E hx := by
  refine ext rfl ?_ rfl (A := (B.addE E hB).comp A hd) (B := (B.comp A hd').addE E hx)
  funext v
  show (A.edge v || (B.edge v || E.mem v)) = ((A.edge v || B.edge v) || E.mem v)
  cases A.edge v <;> cases E.mem v <;> cases B.edge v <;> rfl

/-- A linked point of `A` is linked in `B ∘ A` through `B`. -/
theorem comp_link_of_isSome (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) {p : Pt}
    (h : (A.link p).isSome = true) : (B.comp A hd).link p = (A.link p).bind (liftL B) := by
  cases p with
  | name x => rfl
  | port v i =>
      cases hc : A.ctrl v with
      | some c => exact compLink_port_of_some B A hc i
      | none =>
          rw [A.link_port_none hc i] at h
          exact nomatch h

/-- A point of `A` linked to an edge is linked to it in `B ∘ A`. -/
theorem comp_link_edge (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) {p : Pt} {e : Nat}
    (h : A.link p = some (.edge e)) : (B.comp A hd).link p = some (.edge e) := by
  rw [comp_link_of_isSome B A hd (by rw [h]; rfl), h]
  rfl

/-- A point of `A` linked to the name `y` is linked in `B ∘ A` as `y` is in `B`. -/
theorem comp_link_name (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) {p : Pt} {y : Nat}
    (h : A.link p = some (.name y)) : (B.comp A hd).link p = B.link (.name y) := by
  rw [comp_link_of_isSome B A hd (by rw [h]; rfl), h]
  rfl

/-- A port of a node of `B` is linked in `B ∘ A` as in `B`. -/
theorem comp_link_port_left (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) {v : Nat}
    (hv : B.ctrl v ≠ none) (i : Nat) : (B.comp A hd).link (.port v i) = B.link (.port v i) := by
  cases hA : A.ctrl v with
  | some c =>
      exact absurd ⟨A.supp_of_node (by rw [hA]; exact fun h => nomatch h), B.supp_of_node hv⟩
        (hd v)
  | none => exact compLink_port_of_none B A hA i

/-- **An edge idle in both factors is idle in the composite.** -/
theorem idle_comp (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) {e : Nat}
    (hA : A.Idle e) (hB : B.Idle e) : (B.comp A hd).Idle e := by
  have viaA : ∀ q, (A.link q).bind (liftL B) ≠ some (.edge e) := by
    intro q hq
    rcases bind_liftL_some B hq with ⟨h1, _⟩ | ⟨y, _, h2⟩
    · exact hA q h1
    · exact hB _ h2
  intro p hp
  cases p with
  | name x => exact viaA _ hp
  | port v i =>
      have hp' : compLink B A (.port v i) = some (.edge e) := hp
      cases hc : A.ctrl v with
      | some c =>
          rw [compLink_port_of_some B A hc] at hp'
          exact viaA _ hp'
      | none =>
          rw [compLink_port_of_none B A hc] at hp'
          exact hB _ hp'

/-- An edge idle in `B ∘ A` is idle in `A`. -/
theorem idle_of_comp_right (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) {e : Nat}
    (h : (B.comp A hd).Idle e) : A.Idle e :=
  fun p hp => h p (comp_link_edge B A hd hp)

/-- **An idle edge of `B ∘ A`, for `A` lean without idle names, is an idle
    edge of `B`**: it is not `A`'s, since `A` uses all its edges, and no
    point of `B` is linked to it, since `A` uses all `B`'s inner names. -/
theorem idle_left_of_comp (B : LiG S Y Z) (A : LiG S X Y) (hd : A.Disjoint B) (hl : A.IsLean)
    (hn : A.NoIdleNames) {e : Nat} (he : (B.comp A hd).edge e = true)
    (hi : (B.comp A hd).Idle e) : B.edge e = true ∧ B.Idle e := by
  have hAe : A.edge e = false := by
    cases h : A.edge e with
    | false => rfl
    | true =>
        obtain ⟨p, hp⟩ := hl e h
        exact absurd (comp_link_edge B A hd hp) (hi p)
  refine ⟨?_, ?_⟩
  · have h : (A.edge e || B.edge e) = true := he
    rw [hAe] at h
    exact h
  · intro p hp
    cases p with
    | name y =>
        have hy : Y.mem y = true := by
          rw [← B.dom_name y, hp]
          rfl
        obtain ⟨q, hq⟩ := hn y hy
        exact hi q ((comp_link_name B A hd hq).trans hp)
    | port v i =>
        have hc : B.ctrl v ≠ none := fun hc => by
          rw [B.link_port_none hc i] at hp
          exact nomatch hp
        exact hi _ ((comp_link_port_left B A hd hc i).trans hp)

/-! ## Translation and idle edges -/

/-- A point of `A`, read in `A.tr π`: the inverse of `trPt`. -/
def untrPt (π : Perm) : Pt → Pt
  | .name x => .name x
  | .port v i => .port (π.f v) i

/-- `untrPt` is a right inverse of `trPt`. -/
theorem trPt_untrPt (π : Perm) (q : Pt) : trPt π (untrPt π q) = q := by
  cases q with
  | name x => rfl
  | port v i =>
      show Pt.port (π.g (π.f v)) i = Pt.port v i
      rw [π.gf]

/-- `e` is used in `A.tr π` iff `π⁻¹ e` is used in `A`. -/
theorem usedB_tr (π : Perm) (A : LiG S X Y) (e : Nat) : (A.tr π).usedB e = A.usedB (π.g e) := by
  apply bool_eq_of_iff
  constructor
  · intro h
    obtain ⟨p, hp⟩ := ((A.tr π).usedB_iff e).mp h
    exact (A.usedB_iff _).mpr ⟨trPt π p, renameL_eq_edge π hp⟩
  · intro h
    obtain ⟨q, hq⟩ := (A.usedB_iff _).mp h
    refine ((A.tr π).usedB_iff e).mpr ⟨untrPt π q, ?_⟩
    show renameL π (A.link (trPt π (untrPt π q))) = _
    rw [trPt_untrPt, hq]
    show some (Lk.edge (π.f (π.g e))) = _
    rw [π.fg]

/-- **Discarding idle edges commutes with translation.** -/
theorem lean_tr (π : Perm) (A : LiG S X Y) : (A.tr π).lean = A.lean.tr π := by
  refine ext rfl ?_ rfl (A := (A.tr π).lean) (B := A.lean.tr π)
  funext e
  show (A.edge (π.g e) && (A.tr π).usedB e) = (A.edge (π.g e) && A.usedB (π.g e))
  rw [usedB_tr]

end LiG

namespace Big

variable {Ctrl : Type} {S : Sig Ctrl} {I J K : Face}

/-! ## Freshness, removal of idle edges, and composition in ´BIG -/

/-- **`E` is fresh for `A`**: no member of `E` is a node or an edge of `A`. -/
def Fresh (E : NSet) (A : Big S I J) : Prop := ∀ v, E.mem v = true → A.L.supp v = false

/-- **`A` with the idle edges `E` removed.** -/
def subE (A : Big S I J) (E : NSet) (hE : ∀ e, E.mem e = true → A.L.Idle e) : Big S I J :=
  ⟨A.P, A.L.subE E hE, A.ctrl_eq⟩

/-- A lean bigraph is its own lean part. -/
theorem lean_eq_self {A : Big S I J} (h : A.IsLean) : A.lean = A :=
  ext rfl (LiG.lean_eq_self h)

/-- The support of `A^E`. -/
theorem supp_addE (A : Big S I J) (E : NSet) (h : Fresh E A) (v : Nat) :
    (A.addE E h).L.supp v = (A.L.supp v || E.mem v) :=
  LiG.supp_addE A.L E h v

/-- The removed edges are fresh for `A − E`. -/
theorem fresh_subE (A : Big S I J) (E : NSet) (hE : ∀ e, E.mem e = true → A.L.Idle e)
    (hEd : ∀ e, E.mem e = true → A.L.edge e = true) : Fresh E (A.subE E hE) :=
  LiG.fresh_subE A.L E hE hEd

/-- **`(A − E)^E = A`**, for idle edges `E` of `A`. -/
theorem subE_addE (A : Big S I J) (E : NSet) (hE : ∀ e, E.mem e = true → A.L.Idle e)
    (hEd : ∀ e, E.mem e = true → A.L.edge e = true) (h' : Fresh E (A.subE E hE)) :
    (A.subE E hE).addE E h' = A :=
  ext rfl (LiG.subE_addE A.L E hE hEd h')

/-- **Adding the same fresh edges is injective.** -/
theorem addE_inj {A B : Big S I J} {E : NSet} {hA : Fresh E A} {hB : Fresh E B}
    (h : A.addE E hA = B.addE E hB) : A = B :=
  have hP : (A.addE E hA).P = (B.addE E hB).P := congrArg Big.P h
  have hL : A.L.addE E hA = B.L.addE E hB := congrArg Big.L h
  ext hP (LiG.addE_inj hL)

/-- The support of a composite: `|B ∘ A| = |A| ∪ |B|`. -/
theorem supp_of_comp {B : Big S J K} {A : Big S I J} {x : Big S I K} (hc : (BIG S).Comp B A x)
    (v : Nat) : x.L.supp v = (A.L.supp v || B.L.supp v) := by
  obtain ⟨hd, rfl⟩ := hc
  exact LiG.supp_comp B.L A.L hd v

/-- A composite contains its left factor's support. -/
theorem supp_comp_of_left {B : Big S J K} {A : Big S I J} {x : Big S I K}
    (hc : (BIG S).Comp B A x) {v : Nat} (h : B.L.supp v = true) : x.L.supp v = true := by
  rw [supp_of_comp hc, h]
  cases A.L.supp v <;> rfl

/-- A composite contains its right factor's support. -/
theorem supp_comp_of_right {B : Big S J K} {A : Big S I J} {x : Big S I K}
    (hc : (BIG S).Comp B A x) {v : Nat} (h : A.L.supp v = true) : x.L.supp v = true := by
  rw [supp_of_comp hc, h]
  rfl

/-- The factors of a composite share no support. -/
theorem supp_false_of_comp {B : Big S J K} {A : Big S I J} {x : Big S I K}
    (hc : (BIG S).Comp B A x) {v : Nat} (h : B.L.supp v = true) : A.L.supp v = false := by
  obtain ⟨hd, rfl⟩ := hc
  cases hA : A.L.supp v with
  | false => rfl
  | true => exact absurd ⟨hA, h⟩ (hd v)

/-- The edges of a composite: `E(B ∘ A) = E(A) ∪ E(B)`. -/
theorem edge_of_comp {B : Big S J K} {A : Big S I J} {x : Big S I K} (hc : (BIG S).Comp B A x)
    (e : Nat) : x.L.edge e = (A.L.edge e || B.L.edge e) := by
  obtain ⟨hd, rfl⟩ := hc
  rfl

/-- Fresh for both factors: fresh for the composite. -/
theorem fresh_comp {B : Big S J K} {A : Big S I J} {x : Big S I K} (hc : (BIG S).Comp B A x)
    {E : NSet} (hB : Fresh E B) (hA : Fresh E A) : Fresh E x := by
  intro v hv
  rw [supp_of_comp hc, hA v hv, hB v hv]
  rfl

/-- Fresh for a composite: fresh for its left factor. -/
theorem fresh_of_comp_left {B : Big S J K} {A : Big S I J} {x : Big S I K}
    (hc : (BIG S).Comp B A x) {E : NSet} (hx : Fresh E x) : Fresh E B := by
  intro v hv
  cases h : B.L.supp v with
  | false => rfl
  | true =>
      have := hx v hv
      rw [supp_comp_of_left hc h] at this
      exact nomatch this

/-- Fresh for a composite: fresh for its right factor. -/
theorem fresh_of_comp_right {B : Big S J K} {A : Big S I J} {x : Big S I K}
    (hc : (BIG S).Comp B A x) {E : NSet} (hx : Fresh E x) : Fresh E A := by
  intro v hv
  cases h : A.L.supp v with
  | false => rfl
  | true =>
      have := hx v hv
      rw [supp_comp_of_right hc h] at this
      exact nomatch this

/-- **`B ∘ A = x` gives `B^E ∘ A = x^E`.** -/
theorem comp_addE_left {B : Big S J K} {A : Big S I J} {x : Big S I K} (hc : (BIG S).Comp B A x)
    {E : NSet} (hB : Fresh E B) (hA : Fresh E A) (hx : Fresh E x) :
    (BIG S).Comp (B.addE E hB) A (x.addE E hx) := by
  obtain ⟨hd, rfl⟩ := hc
  have hd' : A.L.Disjoint (B.addE E hB).L := fun v ⟨h1, h2⟩ => by
    rw [supp_addE] at h2
    rcases bor_true.mp h2 with h | h
    · exact hd v ⟨h1, h⟩
    · rw [hA v h] at h1
      exact nomatch h1
  exact ⟨hd', ext rfl (LiG.comp_addE_left B.L A.L E hB hd' hd hx).symm⟩

/-- **`B ∘ A = x` gives `B ∘ A^E = x^E`.** -/
theorem comp_addE_right {B : Big S J K} {A : Big S I J} {x : Big S I K} (hc : (BIG S).Comp B A x)
    {E : NSet} (hB : Fresh E B) (hA : Fresh E A) (hx : Fresh E x) :
    (BIG S).Comp B (A.addE E hA) (x.addE E hx) := by
  obtain ⟨hd, rfl⟩ := hc
  have hd' : (A.addE E hA).L.Disjoint B.L := fun v ⟨h1, h2⟩ => by
    rw [supp_addE] at h1
    rcases bor_true.mp h1 with h | h
    · exact hd v ⟨h, h2⟩
    · rw [hB v h] at h2
      exact nomatch h2
  exact ⟨hd', ext rfl (LiG.comp_addE_right B.L A.L E hA hd' hd hx).symm⟩

/-- **`B^E ∘ A = x'` gives `B ∘ A = x` with `x' = x^E`.** -/
theorem comp_of_addE_left {B : Big S J K} {A : Big S I J} {E : NSet} {hB : Fresh E B}
    {x' : Big S I K} (hc : (BIG S).Comp (B.addE E hB) A x') :
    ∃ x, ∃ hx : Fresh E x, (BIG S).Comp B A x ∧ x' = x.addE E hx := by
  obtain ⟨hd, rfl⟩ := hc
  have hA : Fresh E A := fun v hv => by
    cases h : A.L.supp v with
    | false => rfl
    | true =>
        refine absurd ⟨h, ?_⟩ (hd v)
        rw [supp_addE, hv]
        cases B.L.supp v <;> rfl
  have hd' : A.L.Disjoint B.L := fun v ⟨h1, h2⟩ => hd v ⟨h1, by rw [supp_addE, h2]; rfl⟩
  have hx : Fresh E (B.comp A hd') := fresh_comp ⟨hd', rfl⟩ hB hA
  exact ⟨B.comp A hd', hx, ⟨hd', rfl⟩, ext rfl (LiG.comp_addE_left B.L A.L E hB hd hd' hx)⟩

/-- **`B ∘ A^E = x'` gives `B ∘ A = x` with `x' = x^E`.** -/
theorem comp_of_addE_right {B : Big S J K} {A : Big S I J} {E : NSet} {hA : Fresh E A}
    {x' : Big S I K} (hc : (BIG S).Comp B (A.addE E hA) x') :
    ∃ x, ∃ hx : Fresh E x, (BIG S).Comp B A x ∧ x' = x.addE E hx := by
  obtain ⟨hd, rfl⟩ := hc
  have hB : Fresh E B := fun v hv => by
    cases h : B.L.supp v with
    | false => rfl
    | true =>
        refine absurd ⟨?_, h⟩ (hd v)
        rw [supp_addE, hv]
        cases A.L.supp v <;> rfl
  have hd' : A.L.Disjoint B.L := fun v ⟨h1, h2⟩ => hd v ⟨by rw [supp_addE, h1]; rfl, h2⟩
  have hx : Fresh E (B.comp A hd') := fresh_comp ⟨hd', rfl⟩ hB hA
  exact ⟨B.comp A hd', hx, ⟨hd', rfl⟩, ext rfl (LiG.comp_addE_right B.L A.L E hA hd hd' hx)⟩

/-- **A left inverse of an identity has empty support**: `C ∘ j = id` gives `|j| = ∅`. -/
theorem supp_empty_of_comp_id {C : Big S J K} {j : Big S K J}
    (hc : (BIG S).Comp C j (id K)) (v : Nat) : j.L.supp v = false := by
  have h := supp_of_comp hc v
  have h0 : (id K : Big S K K).L.supp v = false := rfl
  rw [h0] at h
  exact (bor_false h.symm).1

/-- An edge idle in both factors is idle in the composite. -/
theorem idle_comp {B : Big S J K} {A : Big S I J} {x : Big S I K} (hc : (BIG S).Comp B A x)
    {e : Nat} (hA : A.L.Idle e) (hB : B.L.Idle e) : x.L.Idle e := by
  obtain ⟨hd, rfl⟩ := hc
  exact LiG.idle_comp B.L A.L hd hA hB

/-- **An idle edge of `B ∘ A`, for `A` lean without idle names, is an idle
    edge of `B`.** -/
theorem idle_left_of_comp {B : Big S J K} {A : Big S I J} {x : Big S I K}
    (hc : (BIG S).Comp B A x) (hl : A.IsLean) (hn : A.NoIdleNames) {e : Nat}
    (he : x.L.edge e = true) (hi : x.L.Idle e) : B.L.edge e = true ∧ B.L.Idle e := by
  obtain ⟨hd, rfl⟩ := hc
  exact LiG.idle_left_of_comp B.L A.L hd hl hn he hi

/-- An idle edge of `B ∘ A` that is not `B`'s is an idle edge of `A`. -/
theorem idle_right_of_comp {B : Big S J K} {A : Big S I J} {x : Big S I K}
    (hc : (BIG S).Comp B A x) {e : Nat} (hBe : B.L.edge e = false) (he : x.L.edge e = true)
    (hi : x.L.Idle e) : A.L.edge e = true ∧ A.L.Idle e := by
  obtain ⟨hd, rfl⟩ := hc
  refine ⟨?_, LiG.idle_of_comp_right B.L A.L hd hi⟩
  have h : (A.L.edge e || B.L.edge e) = true := he
  rw [hBe, bor_false_right] at h
  exact h

/-! ## Translation and lean parts -/

/-- **Discarding idle edges commutes with translation.** -/
theorem lean_tr (π : Perm) (A : Big S I J) : (A.tr π).lean = A.lean.tr π :=
  ext rfl (LiG.lean_tr π A.L)

/-- **`(B ∘ A)ᴸ = (Bᴸ ∘ Aᴸ)ᴸ`.** -/
theorem lean_comp (B : Big S J K) (A : Big S I J) (hd : A.L.Disjoint B.L) :
    (B.comp A hd).lean = (B.lean.comp A.lean (LiG.disjoint_lean hd)).lean :=
  ext rfl (LiG.lean_comp B.L A.L hd)

/-- `≎` is reflexive. -/
theorem LeanEquiv.refl (A : Big S I J) : LeanEquiv A A :=
  ⟨Perm.one, tr_fix_eq Perm.one _ (fun _ _ => rfl)⟩

/-- `≎` is symmetric. -/
theorem LeanEquiv.symm {A B : Big S I J} (h : LeanEquiv A B) : LeanEquiv B A := by
  obtain ⟨π, e⟩ := h
  refine ⟨π.inv, ?_⟩
  rw [← e, tr_mul_eq]
  exact tr_fix_eq _ _ (fun v _ => π.gf v)

/-- `≎` is transitive. -/
theorem LeanEquiv.trans {A B C : Big S I J} (h₁ : LeanEquiv A B) (h₂ : LeanEquiv B C) :
    LeanEquiv A C := by
  obtain ⟨π, e₁⟩ := h₁
  obtain ⟨σ, e₂⟩ := h₂
  exact ⟨σ.mul π, by rw [← tr_mul_eq, e₁, e₂]⟩

/-- **`≏ ⊆ ≎`**: a translate is lean-support equivalent. -/
theorem LeanEquiv.of_tr {A B : Big S I J} (π : Perm) (h : A.tr π = B) : LeanEquiv A B :=
  ⟨π, by rw [← lean_tr, h]⟩

/-- A node or edge of `A` is one of `A^E`. -/
theorem supp_addE_of_supp {A : Big S I J} {E : NSet} {h : Fresh E A} {v : Nat}
    (hv : A.L.supp v = true) : (A.addE E h).L.supp v = true := by
  rw [supp_addE, hv]
  rfl

/-- A member of `E` is an edge of `A^E`. -/
theorem supp_addE_of_mem {A : Big S I J} {E : NSet} {h : Fresh E A} {v : Nat}
    (hv : E.mem v = true) : (A.addE E h).L.supp v = true := by
  rw [supp_addE, hv]
  cases A.L.supp v <;> rfl

/-- **`≎` is preserved by composition**, given a translation carrying
    `gᴸ ∘ fᴸ` to `g'ᴸ ∘ f'ᴸ`. -/
theorem leanEquiv_comp_of_tr {g g' : Big S J K} {f f' : Big S I J} (hd : f.L.Disjoint g.L)
    (hd' : f'.L.Disjoint g'.L) (τ : Perm)
    (hτ : (g.lean.comp f.lean (LiG.disjoint_lean hd)).tr τ =
      g'.lean.comp f'.lean (LiG.disjoint_lean hd')) :
    LeanEquiv (g.comp f hd) (g'.comp f' hd') := by
  refine ⟨τ, ?_⟩
  rw [lean_comp g f hd, lean_comp g' f' hd', ← lean_tr, hτ]

end Big

open Big

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## TR-580 Prop 9.11(2) -/

/-- **TR-580 Prop 9.11(2)**: adding fresh idle edges `E` to `A₀` and to `B₁`
    preserves and reflects IPOs: `(B₀, B₁^E)` is an IPO for `(A₀^E, A₁)`
    exactly when `(B₀, B₁)` is one for `(A₀, A₁)`.  `E` is fresh for all
    four arrows. -/
theorem ipo_addE {H I₀ I₁ K : Face} {A₀ : Big S H I₀} {A₁ : Big S H I₁} {B₀ : Big S I₀ K}
    {B₁ : Big S I₁ K} (E : NSet)
    (hE : ∀ v, E.mem v = true → A₀.L.supp v = false ∧ A₁.L.supp v = false ∧
      B₀.L.supp v = false ∧ B₁.L.supp v = false) :
    (BIG S).IsIPO A₀ A₁ B₀ B₁ ↔
      (BIG S).IsIPO (A₀.addE E (fun v hv => (hE v hv).1)) A₁ B₀
        (B₁.addE E (fun v hv => (hE v hv).2.2.2)) := by
  have hA₀ : Fresh E A₀ := fun v hv => (hE v hv).1
  have hA₁ : Fresh E A₁ := fun v hv => (hE v hv).2.1
  have hB₀ : Fresh E B₀ := fun v hv => (hE v hv).2.2.1
  have hB₁ : Fresh E B₁ := fun v hv => (hE v hv).2.2.2
  constructor
  · rintro ⟨⟨x, hx₀, hx₁⟩, hrpo⟩
    have hx : Fresh E x := fresh_comp hx₀ hB₀ hA₀
    refine ⟨⟨x.addE E hx, comp_addE_right hx₀ hB₀ hA₀ hx, comp_addE_left hx₁ hB₁ hA₁ hx⟩, ?_⟩
    rintro ⟨M, C₀, C₁, C, ⟨y, hy₀, hy₁⟩, c₀, c₁⟩
    have hC : Fresh E C := fresh_of_comp_left c₀ hB₀
    -- the edges `E` are idle edges of `C₁`
    have hEC₁ : ∀ e, E.mem e = true → C₁.L.edge e = true ∧ C₁.L.Idle e := by
      intro e he
      refine idle_right_of_comp c₁ (bor_false (hC e he)).2 ?_ ?_
      · show (B₁.L.edge e || E.mem e) = true
        rw [he]
        cases B₁.L.edge e <;> rfl
      · exact (LiG.idle_of_edge_false (A := B₁.L) (bor_false (hB₁ e he)).2 : B₁.L.Idle e)
    obtain ⟨C₁', hC₁', rfl⟩ : ∃ C₁' : Big S I₁ M, ∃ h : Fresh E C₁', C₁ = C₁'.addE E h :=
      ⟨C₁.subE E (fun e he => (hEC₁ e he).2),
        fresh_subE C₁ E _ (fun e he => (hEC₁ e he).1),
        (subE_addE C₁ E _ (fun e he => (hEC₁ e he).1) _).symm⟩
    obtain ⟨y₀, hy₀', hy₀c, rfl⟩ := comp_of_addE_right hy₀
    obtain ⟨y₁, hy₁', hy₁c, hyy⟩ := comp_of_addE_left hy₁
    have e01 : y₀ = y₁ := addE_inj hyy
    subst e01
    obtain ⟨z, hz, hzc, hzz⟩ := comp_of_addE_right c₁
    have ez : B₁ = z := addE_inj hzz
    subst ez
    obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ := hrpo ⟨M, C₀, C₁', C, ⟨y₀, hy₀c, hy₁c⟩, c₀, hzc⟩
    have hj : Fresh E j := fun v _ => supp_empty_of_comp_id m₂ v
    refine ⟨j, ⟨m₀, comp_addE_right m₁ hj hB₁ hC₁', m₂⟩, ?_⟩
    rintro j' ⟨n₀, n₁, n₂⟩
    have hj' : Fresh E j' := fun v _ => supp_empty_of_comp_id n₂ v
    obtain ⟨w, hw, hwc, hww⟩ := comp_of_addE_right n₁
    have ew : C₁' = w := addE_inj hww
    subst ew
    exact hu j' ⟨n₀, hwc, n₂⟩
  · rintro ⟨⟨x, hx₀, hx₁⟩, hrpo⟩
    obtain ⟨x₀, hx₀', hx₀c, rfl⟩ := comp_of_addE_right hx₀
    obtain ⟨x₁, hx₁', hx₁c, hxx⟩ := comp_of_addE_left hx₁
    have e01 : x₀ = x₁ := addE_inj hxx
    subst e01
    refine ⟨⟨x₀, hx₀c, hx₁c⟩, ?_⟩
    rintro ⟨M, C₀, C₁, C, ⟨y, hy₀, hy₁⟩, c₀, c₁⟩
    have hC : Fresh E C := fresh_of_comp_left c₀ hB₀
    have hC₀ : Fresh E C₀ := fresh_of_comp_right c₀ hB₀
    have hC₁ : Fresh E C₁ := fresh_of_comp_right c₁ hB₁
    have hy : Fresh E y := fresh_comp hy₀ hC₀ hA₀
    obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ := hrpo ⟨M, C₀, C₁.addE E hC₁, C,
      ⟨y.addE E hy, comp_addE_right hy₀ hC₀ hA₀ hy, comp_addE_left hy₁ hC₁ hA₁ hy⟩, c₀,
      comp_addE_right c₁ hC hC₁ hB₁⟩
    obtain ⟨w, hw, hwc, hww⟩ := comp_of_addE_right m₁
    have ew : C₁ = w := addE_inj hww
    subst ew
    refine ⟨j, ⟨m₀, hwc, m₂⟩, ?_⟩
    rintro j' ⟨n₀, n₁, n₂⟩
    have hj' : Fresh E j' := fun v _ => supp_empty_of_comp_id n₂ v
    exact hu j' ⟨n₀, comp_addE_right n₁ hj' hB₁ hC₁, n₂⟩

/-! ## The congruence `≎` -/

/-- **`≎` is a static congruence on `BIGW`, including `≏`** (TR-580 Def 9.12,
    where this is stated as evident). -/
def leanCong (R : {J : Face} → Big S Face.origin J → Big S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ)) :
    (BIGW S R hR).StaticCong where
  r f g := Big.LeanEquiv f g
  refl f := LeanEquiv.refl f
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂
  supp := by
    intro a b f g h
    obtain ⟨π, e⟩ := h
    exact LeanEquiv.of_tr π e
  comp := by
    intro a b c g g' f f' h h' hg hf hc hc'
    obtain ⟨hd, rfl⟩ := hc
    obtain ⟨hd', rfl⟩ := hc'
    obtain ⟨τ, hτ⟩ := (BIGW S R hR).suppEquiv_comp (g := g.lean) (g' := g'.lean) (f := f.lean)
      (f' := f'.lean) hg hf ⟨LiG.disjoint_lean hd, rfl⟩ ⟨LiG.disjoint_lean hd', rfl⟩
    exact leanEquiv_comp_of_tr hd hd' τ hτ

/-! ## Labels are lean -/

variable {R : {J : Face} → Big S Face.origin J → Big S Face.origin J → Prop}
  {hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ)}

/-- **Labels are lean** (TR-580 Prop 12.5(1)), for lean redexes without idle
    names.  An idle edge of `L` is an idle edge of `L ∘ a = D ∘ r`, hence an
    idle edge of `D`; removing the idle edges `E` of `L` from `L` and `D`
    gives a relative bound `(Lᴸ, D − E)` with `id^E`, and the mediator `j`
    of the IPO would satisfy `id^E ∘ j = id`, which has no edge. -/
theorem label_isLean
    (hRl : ∀ {J} {r r' : Big S Face.origin J}, R r r' → r.IsLean ∧ r.NoIdleNames)
    {I J} {a : Big S Face.origin I} {L : Big S I J} {loc} {a'}
    (h : (BIGW S R hR).Trans a L loc a') : L.IsLean := by
  obtain ⟨K, r, r', D, y, hr, -, hipo, -, -, -⟩ := h
  obtain ⟨hrl, hrn⟩ := hRl hr
  have hipo' : (BIG S).IsIPO a r L D := hipo
  obtain ⟨⟨x, hLa, hDr⟩, hrpo⟩ := hipo'
  intro e he
  cases hu : L.L.usedB e with
  | true => exact (L.L.usedB_iff e).mp hu
  | false =>
    exfalso
    have hEL : ∀ f, L.L.idleSet.mem f = true → L.L.edge f = true ∧ L.L.Idle f :=
      fun f hf => L.L.idleSet_spec hf
    -- the idle edges of `L` are idle edges of `D`
    have hED : ∀ f, L.L.idleSet.mem f = true → D.L.edge f = true ∧ D.L.Idle f := by
      intro f hf
      have ha : a.L.supp f = false :=
        supp_false_of_comp hLa (L.L.supp_of_edge (hEL f hf).1)
      refine idle_left_of_comp hDr hrl hrn ?_ ?_
      · rw [edge_of_comp hLa, (hEL f hf).1]
        cases a.L.edge f <;> rfl
      · exact idle_comp hLa (LiG.idle_of_edge_false (bor_false ha).2) (hEL f hf).2
    have hD' : Fresh L.L.idleSet (D.subE L.L.idleSet (fun f hf => (hED f hf).2)) :=
      fresh_subE D _ _ (fun f hf => (hED f hf).1)
    have eD : (D.subE L.L.idleSet (fun f hf => (hED f hf).2)).addE L.L.idleSet hD' = D :=
      subE_addE D _ _ (fun f hf => (hED f hf).1) hD'
    have eL : L.lean.addE L.L.idleSet L.L.idleSet_fresh = L := (eq_addE_lean L).symm
    have hid : Fresh L.L.idleSet (Big.id J : Big S J J) := fun _ _ => rfl
    -- the relative bound `(Lᴸ, D − E, id^E)`
    have hLa' : (BIG S).Comp (L.lean.addE L.L.idleSet L.L.idleSet_fresh) a x := by
      rw [eL]; exact hLa
    have hDr' : (BIG S).Comp ((D.subE L.L.idleSet (fun f hf => (hED f hf).2)).addE
        L.L.idleSet hD') r x := by
      rw [eD]; exact hDr
    obtain ⟨z, hz, hzc, rfl⟩ := comp_of_addE_left hLa'
    obtain ⟨z', hz', hzc', hzz⟩ := comp_of_addE_left hDr'
    have ez : z = z' := addE_inj hzz
    subst ez
    have c₀ : (BIG S).Comp ((Big.id J).addE L.L.idleSet hid) L.lean L := by
      have := comp_addE_left ((BIG S).id_left L.lean) hid L.L.idleSet_fresh L.L.idleSet_fresh
      rw [eL] at this
      exact this
    have c₁ : (BIG S).Comp ((Big.id J).addE L.L.idleSet hid)
        (D.subE L.L.idleSet (fun f hf => (hED f hf).2)) D := by
      have := comp_addE_left ((BIG S).id_left (D.subE L.L.idleSet (fun f hf => (hED f hf).2)))
        hid hD' hD'
      rw [eD] at this
      exact this
    obtain ⟨j, ⟨-, -, m₂⟩, -⟩ := hrpo ⟨J, L.lean, D.subE L.L.idleSet (fun f hf => (hED f hf).2),
      (Big.id J).addE L.L.idleSet hid, ⟨z, hzc, hzc'⟩, c₀, c₁⟩
    -- `id^E ∘ j = id`, but `e ∈ E` is an edge of `id^E`
    have he' : ((Big.id J : Big S J J).addE L.L.idleSet hid).L.supp e = true := by
      rw [supp_addE]
      show (false || (L.L.edge e && !L.L.usedB e)) = true
      rw [he, hu]
      rfl
    have := supp_comp_of_left m₂ he'
    exact nomatch this

/-! ## Moving a transition between `a` and its lean part -/

/-- **A transition of `a` is a transition of its lean part** (TR-580 Prop
    12.5(2), first step), for lean redexes without idle names: the idle
    edges `E` of `a` are idle edges of the context `D` of the IPO, so
    `(L, D)` is `(L, (D − E)^E)` for `(aᴸ^E, r)`, and Prop 9.11(2) gives the
    IPO `(L, D − E)` for `(aᴸ, r)`. -/
theorem trans_lean
    (hRl : ∀ {J} {r r' : Big S Face.origin J}, R r r' → r.IsLean ∧ r.NoIdleNames)
    {I J} {a : Big S Face.origin I} {L : Big S I J} {loc} {a'}
    (h : (BIGW S R hR).Trans a L loc a') :
    ∃ a₁, (BIGW S R hR).Trans a.lean L loc a₁ ∧ Big.LeanEquiv a' a₁ := by
  obtain ⟨K, r, r', D, y, hr, hD, hipo, hloc, hy, ha'⟩ := h
  obtain ⟨hrl, hrn⟩ := hRl hr
  have hipo' : (BIG S).IsIPO a r L D := hipo
  obtain ⟨x, hLa, hDr⟩ := hipo'.1
  have hEa : ∀ f, a.L.idleSet.mem f = true → a.L.edge f = true ∧ a.L.Idle f :=
    fun f hf => a.L.idleSet_spec hf
  have hLf : ∀ f, a.L.idleSet.mem f = true → L.L.supp f = false := by
    intro f hf
    cases h : L.L.supp f with
    | false => rfl
    | true =>
        have := supp_false_of_comp hLa h
        rw [a.L.supp_of_edge (hEa f hf).1] at this
        exact nomatch this
  -- the idle edges of `a` are idle edges of `D`
  have hED : ∀ f, a.L.idleSet.mem f = true → D.L.edge f = true ∧ D.L.Idle f := by
    intro f hf
    refine idle_left_of_comp hDr hrl hrn ?_ ?_
    · rw [edge_of_comp hLa, (hEa f hf).1]
      rfl
    · exact idle_comp hLa (hEa f hf).2 (LiG.idle_of_edge_false (bor_false (hLf f hf)).2)
  have hD' : Fresh a.L.idleSet (D.subE a.L.idleSet (fun f hf => (hED f hf).2)) :=
    fresh_subE D _ _ (fun f hf => (hED f hf).1)
  have eD : (D.subE a.L.idleSet (fun f hf => (hED f hf).2)).addE a.L.idleSet hD' = D :=
    subE_addE D _ _ (fun f hf => (hED f hf).1) hD'
  have hfr : ∀ v, a.L.idleSet.mem v = true → a.lean.L.supp v = false ∧ r.L.supp v = false ∧
      L.L.supp v = false ∧ (D.subE a.L.idleSet (fun f hf => (hED f hf).2)).L.supp v = false :=
    fun v hv => ⟨a.L.idleSet_fresh v hv, supp_false_of_comp hDr (D.L.supp_of_edge (hED v hv).1),
      hLf v hv, hD' v hv⟩
  have hipo₁ : (BIG S).IsIPO a.lean r L (D.subE a.L.idleSet (fun f hf => (hED f hf).2)) := by
    refine (ipo_addE a.L.idleSet hfr).mpr ?_
    have ea : a.lean.addE a.L.idleSet (fun v hv => (hfr v hv).1) = a := (eq_addE_lean a).symm
    rw [ea, eD]
    exact hipo'
  have hy' : (BIG S).Comp ((D.subE a.L.idleSet (fun f hf => (hED f hf).2)).addE a.L.idleSet hD')
      r' y := by
    rw [eD]; exact hy
  obtain ⟨a₁, ha₁f, ha₁c, rfl⟩ := comp_of_addE_left hy'
  refine ⟨a₁, ⟨K, r, r', D.subE a.L.idleSet (fun f hf => (hED f hf).2), a₁, hr, hD, hipo₁, hloc,
    ha₁c, SPreCat.SuppEquiv.refl _⟩, ?_⟩
  obtain ⟨π, hπ⟩ := ha'
  exact (LeanEquiv.of_tr π hπ).trans (leanEquiv_addE a₁ a.L.idleSet ha₁f)

/-- A rule with its reactum translated is a rule. -/
theorem rule_tr_right
    (hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ))
    {K : Face} {r r' g : Big S Face.origin K} (π : Perm) (hπ : r'.tr π = g) (hr : R r r') :
    R r g := by
  have := hR Perm.one π hr
  rwa [Big.tr_fix_eq Perm.one r (fun _ _ => rfl), hπ] at this

/-- **Adding fresh idle edges to an agent keeps its transitions** (TR-580
    Prop 12.5(2), last step): a transition `A —M▷_λ A'` with `F` fresh for
    `A` and `M` gives `A^F —M▷_λ B'`, `A' ≎ B'`, by Prop 9.11(2) and a
    translation of the reactum away from `F`. -/
theorem trans_addE {I J} {A : Big S Face.origin I} {M : Big S I J} {loc} {A'}
    (h : (BIGW S R hR).Trans A M loc A') (F : NSet) (hA : Fresh F A) (hM : Fresh F M)
    {C : Big S Face.origin I} (hC : A.addE F hA = C) :
    ∃ B', (BIGW S R hR).Trans C M loc B' ∧ Big.LeanEquiv A' B' := by
  subst hC
  obtain ⟨K, r, r', D, y, hr, hD, hipo, hloc, hy, hA'⟩ := h
  have hipo' : (BIG S).IsIPO A r M D := hipo
  obtain ⟨x, hMA, hDr⟩ := hipo'.1
  have hx : Fresh F x := fresh_comp hMA hM hA
  have hr' : Fresh F r := fresh_of_comp_right hDr hx
  have hDF : Fresh F D := fresh_of_comp_left hDr hx
  have hipoF : (BIG S).IsIPO (A.addE F hA) r M (D.addE F hDF) :=
    (ipo_addE F (fun v hv => ⟨hA v hv, hr' v hv, hM v hv, hDF v hv⟩)).mp hipo'
  -- translate the reactum away from `D^F`
  obtain ⟨g, ⟨π, hπ⟩, hfar⟩ := WRS.exists_far (W := BIGW S R hR) r' (D.addE F hDF).L.bound
  have hgF : Fresh F g := by
    intro v hv
    cases h : g.L.supp v with
    | false => rfl
    | true =>
        have h1 : (D.addE F hDF).L.supp v = true := supp_addE_of_mem hv
        exact absurd (Nat.lt_of_lt_of_le (LiG.lt_bound _ h1) (hfar v h)) (Nat.lt_irrefl v)
  obtain ⟨b', hb'⟩ : ∃ x, (BIGW S R hR).Comp (D.addE F hDF) g x :=
    WRS.comp_of_disj fun v h1 h2 =>
      Nat.lt_irrefl v (Nat.lt_of_lt_of_le (LiG.lt_bound _ h1) (hfar v h2))
  obtain ⟨z, hz⟩ : ∃ x, (BIGW S R hR).Comp D g x :=
    WRS.comp_of_disj fun v h1 h2 => by
      have h1' : (D.addE F hDF).L.supp v = true := supp_addE_of_supp h1
      exact Nat.lt_irrefl v (Nat.lt_of_lt_of_le (LiG.lt_bound _ h1') (hfar v h2))
  have hrule : R r g := rule_tr_right hR π hπ hr
  refine ⟨b', ⟨K, r, g, D.addE F hDF, b', hrule, hD, hipoF, hloc, hb', SPreCat.SuppEquiv.refl _⟩, ?_⟩
  -- `A' ≏ D ∘ r' ≏ D ∘ g ≎ (D ∘ g)^F = D^F ∘ g`
  have hyz : (BIGW S R hR).SuppEquiv y z :=
    (BIGW S R hR).suppEquiv_comp (SPreCat.SuppEquiv.refl D) ⟨π, hπ⟩ hy hz
  have hzF : Fresh F z := fresh_comp hz hDF hgF
  have eb : z.addE F hzF = b' := (BIG S).comp_fun (comp_addE_left hz hDF hgF hzF) hb'
  obtain ⟨ρ₁, h₁⟩ := hA'
  obtain ⟨ρ₂, h₂⟩ := hyz
  refine ((LeanEquiv.of_tr ρ₁ h₁).trans (LeanEquiv.of_tr ρ₂ h₂)).trans ?_
  rw [← eb]
  exact (leanEquiv_addE z F hzF).symm

/-! ## TR-580 Prop 12.5(2) -/

/-- **TR-580 Prop 12.5(2)**, with redexes lean and without idle names:
    lean-support equivalence `≎` respects the standard transitions.  A
    transition `a —L▷_λ a'`, `a ≎ b`, `L ≎ M` with `M` a label and `M ∘ b`
    defined: the labels are lean, so `L ≏ M`; the transition moves to `aᴸ`
    (`trans_lean`), across `aᴸ ≏ bᴸ` and `L ≏ M` (`trans_respects`), and to
    `b = bᴸ^F` (`trans_addE`), the reacta staying `≎`. -/
theorem leanCong_respects
    (hRl : ∀ {J} {r r' : Big S Face.origin J}, R r r' → r.IsLean ∧ r.NoIdleNames) :
    (BIGW S R hR).Respects (leanCong R hR) := by
  intro I J a b L M loc a' htr hab hLM hlab hMb
  obtain ⟨a₀, loc₀, a₀', htr₀⟩ := hlab
  have hL : L.IsLean := label_isLean hRl htr
  have hM : M.IsLean := label_isLean hRl htr₀
  obtain ⟨σ, hσ⟩ := hLM
  have hσ' : (BIGW S R hR).SuppEquiv L M := by
    refine ⟨σ, ?_⟩
    have e : L.lean.tr σ = M.lean := hσ
    rw [lean_eq_self hL, lean_eq_self hM] at e
    exact e
  obtain ⟨ρ, hρ⟩ := hab
  obtain ⟨a₁, htr₁, ha'a₁⟩ := trans_lean hRl htr
  have hMbl : ∃ x, (BIGW S R hR).Comp M b.lean x := by
    obtain ⟨x, hx⟩ := hMb
    exact WRS.comp_of_disj fun v h1 h2 => WRS.disj_of_comp hx v h1 (LiG.supp_lean _ h2)
  obtain ⟨b₁, htrb₁, ⟨τ, hτ⟩⟩ := WRS.trans_respects htr₁ ⟨ρ, hρ⟩ hσ' hMbl
  have hFM : Fresh b.L.idleSet M := by
    intro v hv
    obtain ⟨x, hx⟩ := hMb
    cases h : M.L.supp v with
    | false => rfl
    | true =>
        have := supp_false_of_comp hx h
        rw [b.L.supp_of_edge (b.L.idleSet_spec hv).1] at this
        exact nomatch this
  obtain ⟨b', htrb', hb₁b'⟩ :=
    trans_addE htrb₁ b.L.idleSet b.L.idleSet_fresh hFM (eq_addE_lean b).symm
  exact ⟨b', htrb', ha'a₁.trans ((LeanEquiv.of_tr τ hτ).trans hb₁b')⟩

/-- **TR-580 Cor 12.6(1)**, with redexes lean and without idle names: `a ∼ b`
    in concrete bigraphs iff `⟦a⟧ ∼ ⟦b⟧` in the lean-support quotient
    (Theorem 5.7 with `leanCong_respects`). -/
theorem lean_transfer
    (hRl : ∀ {J} {r r' : Big S Face.origin J}, R r r' → r.IsLean ∧ r.NoIdleNames)
    {I : Face} (a b : Big S Face.origin I) :
    (BIGW S R hR).Bisim a b ↔
      (BIGW S R hR).QBisim (leanCong R hR) ((BIGW S R hR).cls (leanCong R hR) a)
        ((BIGW S R hR).cls (leanCong R hR) b) :=
  (BIGW S R hR).transfer (leanCong R hR) (leanCong_respects hRl) a b

end Bigraph.Concrete

