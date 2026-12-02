/-
  **Hard place graphs and hard bigraphs, and the wide reactive system
  ´BIG_h** (TR-580 Def 7.13, Def 9.1, Cor 9.6 and Thm 9.4 for ´BIG_h).

  A place (a node or a root) is barren when it has no children; a place
  graph is hard when no root and no non-atomic node is barren (Def 7.13),
  and a bigraph is hard when its place graph is (Def 9.1).  Identities and
  composites of hard place graphs are hard, and so is the outer factor of a
  hard composite.

  **One claim of TR-580 is false as printed.**  TR-580 p. 46 claims that
  when `B ∘ A` is hard, `A` and `B` are both hard.  For `B` this holds
  (`hard_of_comp_left`); for `A` it fails, the roots of `A` being sites of
  `B`, invisible in `B ∘ A`: `merge₂ ∘ (1 ⊗ id₁) = id₁` is hard while
  `1 ⊗ id₁` has a barren root (`not_hard_of_comp`, a kernel-checked
  countermodel, over every signature).  What holds of `A` is that its nodes
  are never barren when those of `B ∘ A` are not, so `A` is hard as soon as
  its roots are not barren (`hard_of_comp_right`).  We have found no record
  of this error: TR-614 and Milner's book (Def 6.2) define hardness
  differently and do not repeat the claim.

  So TR-580's route to RPOs in ´BIG_h (Cor 9.6, stated for ´BIG and ´BIG_h alike)
  does not show that the legs of the RPO are hard.  They are, by another
  argument: a root `r̂` barren in one leg is barren in the other, the bounded
  pair being hard (`barren_leg`); a root barren in both legs can be doubled,
  and the doubled interface is a second relative bound with two mediators
  from the RPO, sending `r̂` to either copy (`rpo_leg_root`).  The top of the
  RPO and every mediator are outer factors of hard composites.
-/
import Bigraph.Concrete.BigCongr

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

namespace PlG

/-! ## Barren places and hard place graphs -/

/-- **The place `x`, a node or a root, is barren** (TR-580 Def 7.3): no site
    and no node has `x` as its parent. -/
def Barren {m n : Nat} (A : PlG S m n) (x : Nat ⊕ Fin n) : Prop :=
  ∀ w : Fin m ⊕ Nat, (∀ v, w = .inr v → A.ctrl v ≠ none) → A.prnt w ≠ x

/-- **A hard place graph** (TR-580 Def 7.13): no root and no non-atomic node
    is barren. -/
def Hard {m n : Nat} (A : PlG S m n) : Prop :=
  (∀ r : Fin n, ¬ A.Barren (.inr r)) ∧
    ∀ v c, A.ctrl v = some c → S.atomic c = false → ¬ A.Barren (.inl v)

/-- **Identities are hard**: each root has its own site as a child. -/
theorem hard_id (m : Nat) : (id m : PlG S m m).Hard :=
  ⟨fun r hb => hb (.inl r) (fun _ e => nomatch e) rfl, fun _ _ hc => nomatch hc⟩

/-! ## Barren places of a composite -/

/-- A site or node of `A` is a site or node of `B ∘ A`. -/
theorem comp_place_A {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {w : Fin m ⊕ Nat} (hw : ∀ v, w = .inr v → A.ctrl v ≠ none) :
    ∀ v, w = .inr v → (B.comp A hd).ctrl v ≠ none := by
  intro v e
  have hv := hw v e
  cases hA : A.ctrl v with
  | none => exact absurd hA hv
  | some c =>
      show compCtrl B A v ≠ none
      rw [compCtrl_of_some B A hA]
      exact fun h => nomatch h

/-- A node of `B` is a node of `B ∘ A`. -/
theorem comp_node_B {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {u : Nat} (hu : B.ctrl u ≠ none) : (B.comp A hd).ctrl u ≠ none := by
  show compCtrl B A u ≠ none
  rw [compCtrl_of_none B A (none_of_disjoint hd hu)]
  exact hu

/-- **The sites and nodes of `B ∘ A`**: a site or node of `A`, with its
    parent read through `lift`, or a node of `B`, with its parent in `B`. -/
theorem comp_place_cases {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    (w : Fin m ⊕ Nat) (hw : ∀ v, w = .inr v → (B.comp A hd).ctrl v ≠ none) :
    ((∀ v, w = .inr v → A.ctrl v ≠ none) ∧ (B.comp A hd).prnt w = lift B (A.prnt w)) ∨
      (∃ u, w = .inr u ∧ B.ctrl u ≠ none ∧ (B.comp A hd).prnt w = B.prnt (.inr u)) := by
  cases w with
  | inl s => exact .inl ⟨(fun _ e => nomatch e), rfl⟩
  | inr v =>
      cases hA : A.ctrl v with
      | some c =>
          refine .inl ⟨fun v' e => ?_, compPrnt_of_some B A hA⟩
          cases e
          rw [hA]
          exact fun h => nomatch h
      | none =>
          have hv := hw v rfl
          have hB : B.ctrl v ≠ none := by
            have e : (B.comp A hd).ctrl v = B.ctrl v := compCtrl_of_none B A hA
            rw [← e]
            exact hv
          exact .inr ⟨v, rfl, hB, compPrnt_of_none B A hA⟩

/-- **A place barren in `B ∘ A` is barren in `B`**, when no root of `A` is
    barren. -/
theorem barren_of_comp_left {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {x : Nat ⊕ Fin p} (hb : (B.comp A hd).Barren x) (hA : ∀ r, ¬ A.Barren (.inr r)) :
    B.Barren x := by
  intro w hw hp
  cases w with
  | inl r =>
      refine hA r (fun w' hw' hp' => hb w' (comp_place_A hd hw') ?_)
      rw [comp_prnt_A hd w' hw', hp']
      exact hp
  | inr u =>
      have hu := hw u rfl
      exact hb (.inr u) (fun v e => by cases e; exact comp_node_B hd hu)
        ((comp_prnt_B hd hu).trans hp)

/-- **A node barren in `B ∘ A` is barren in `A`.** -/
theorem barren_of_comp_right {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {v : Nat} (hb : (B.comp A hd).Barren (.inl v)) : A.Barren (.inl v) := by
  intro w hw hp
  refine hb w (comp_place_A hd hw) ?_
  rw [comp_prnt_A hd w hw, hp]
  rfl

/-- **A root or a node of `B`, barren in `B`, is barren in `B ∘ A`.** -/
theorem barren_comp_of_left {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {x : Nat ⊕ Fin p} (hb : B.Barren x) (hx : ∀ u, x = .inl u → A.ctrl u = none) :
    (B.comp A hd).Barren x := by
  intro w hw hp
  rcases comp_place_cases hd w hw with ⟨hwA, e⟩ | ⟨u, rfl, hu, e⟩
  · rw [e] at hp
    cases hAw : A.prnt w with
    | inl u =>
        rw [hAw] at hp
        exact A.closed w u hwA hAw (hx u hp.symm)
    | inr r =>
        rw [hAw] at hp
        exact hb (.inl r) (fun _ e' => nomatch e') hp
  · rw [e] at hp
    exact hb (.inr u) (fun v e' => by cases e'; exact hu) hp

/-- **A node of `A`, barren in `A`, is barren in `B ∘ A`.** -/
theorem barren_comp_of_right {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {v : Nat} (hb : A.Barren (.inl v)) (hv : A.ctrl v ≠ none) :
    (B.comp A hd).Barren (.inl v) := by
  intro w hw hp
  rcases comp_place_cases hd w hw with ⟨hwA, e⟩ | ⟨u, rfl, hu, e⟩
  · rw [e] at hp
    cases hAw : A.prnt w with
    | inl u =>
        rw [hAw] at hp
        exact hb w hwA (by rw [hAw, Sum.inl.inj hp])
    | inr r =>
        rw [hAw] at hp
        exact hd v ⟨hv, B.closed (.inl r) v (fun _ e' => nomatch e') hp⟩
  · rw [e] at hp
    exact hd v ⟨hv, B.closed (.inr u) v (fun x e' => by cases e'; exact hu) hp⟩

/-! ## Composites and factors -/

/-- **Composites of hard place graphs are hard** (TR-580 Def 7.13: ´PLG_h is
    a sub-precategory). -/
theorem hard_comp {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    (hA : A.Hard) (hB : B.Hard) : (B.comp A hd).Hard := by
  refine ⟨fun r hb => hB.1 r (barren_of_comp_left hd hb hA.1), fun v c hc ha hb => ?_⟩
  cases hAv : A.ctrl v with
  | some c' =>
      have e : c' = c := Option.some.inj ((compCtrl_of_some B A hAv).symm.trans hc)
      subst e
      exact hA.2 v c' hAv ha (barren_of_comp_right hd hb)
  | none =>
      have hBv : B.ctrl v = some c := (compCtrl_of_none B A hAv).symm.trans hc
      exact hB.2 v c hBv ha (barren_of_comp_left hd hb hA.1)

/-- **The outer factor of a hard place graph is hard** (TR-580 p. 46, for
    `B`). -/
theorem hard_of_comp_left {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    (h : (B.comp A hd).Hard) : B.Hard := by
  refine ⟨fun r hb => h.1 r (barren_comp_of_left hd hb (fun _ e => nomatch e)),
    fun v c hc ha hb => ?_⟩
  have hv : B.ctrl v ≠ none := by rw [hc]; exact fun h' => nomatch h'
  have hAv : A.ctrl v = none := none_of_disjoint hd hv
  exact h.2 v c ((compCtrl_of_none B A hAv).trans hc) ha
    (barren_comp_of_left hd hb (fun u e => by cases e; exact hAv))

/-- **The inner factor of a hard place graph is hard if its roots are not
    barren** (TR-580 p. 46, for `A`, with the hypothesis on roots that the
    printed claim omits; see `not_hard_of_comp`). -/
theorem hard_of_comp_right {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    (h : (B.comp A hd).Hard) (hr : ∀ r, ¬ A.Barren (.inr r)) : A.Hard := by
  refine ⟨hr, fun v c hc ha hb => ?_⟩
  have hv : A.ctrl v ≠ none := by rw [hc]; exact fun h' => nomatch h'
  exact h.2 v c (compCtrl_of_some B A hc) ha (barren_comp_of_right hd hb hv)

/-! ## Placings -/

/-- **A placing** `m → n`: a place graph with no nodes, the site `s` in the
    root `f s`. -/
def placing {m n : Nat} (f : Fin m → Fin n) : PlG S m n where
  ctrl := fun _ => none
  prnt := fun
    | .inl s => .inr (f s)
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

/-- The identity is a placing. -/
theorem placing_id (m : Nat) : (placing (fun s => s) : PlG S m m) = id m := rfl

/-- **Placings compose as maps**: `placing g ∘ placing f = placing (g ∘ f)`. -/
theorem placing_comp {m n p : Nat} (f : Fin m → Fin n) (g : Fin n → Fin p)
    (h : (placing f : PlG S m n).Disjoint (placing g)) :
    (placing g).comp (placing f) h = placing (fun s => g (f s)) := by
  apply ext
  · rfl
  · funext w
    cases w with
    | inl s => rfl
    | inr v => exact compPrnt_of_none (placing (S := S) g) (placing f) rfl

/-- **A placing after `B` reads only the roots of `B` with children**: two
    placings agreeing on them give the same composite. -/
theorem placing_comp_congr {m n p : Nat} (B : PlG S m n) (f g : Fin n → Fin p)
    (hfg : ∀ (w : Fin m ⊕ Nat) (r : Fin n), (∀ v, w = .inr v → B.ctrl v ≠ none) →
      B.prnt w = .inr r → f r = g r)
    (h : B.Disjoint (placing f : PlG S n p)) (h' : B.Disjoint (placing g : PlG S n p)) :
    (placing f).comp B h = (placing g).comp B h' := by
  have hl : ∀ w : Fin m ⊕ Nat, (∀ v, w = .inr v → B.ctrl v ≠ none) →
      lift (placing f : PlG S n p) (B.prnt w) = lift (placing g : PlG S n p) (B.prnt w) := by
    intro w hw
    cases hp : B.prnt w with
    | inl u => rfl
    | inr r =>
        show Sum.inr (f r) = Sum.inr (g r)
        rw [hfg w r hw hp]
  apply ext
  · funext v
    show compCtrl (placing f) B v = compCtrl (placing g) B v
    cases hB : B.ctrl v with
    | some c => rw [compCtrl_of_some _ B hB, compCtrl_of_some _ B hB]
    | none => rw [compCtrl_of_none _ B hB, compCtrl_of_none _ B hB]; rfl
  · funext w
    show compPrnt (placing f) B w = compPrnt (placing g) B w
    cases w with
    | inl s => exact hl (.inl s) (fun _ e => nomatch e)
    | inr v =>
        cases hB : B.ctrl v with
        | some c =>
            rw [compPrnt_of_some _ B hB, compPrnt_of_some _ B hB]
            exact hl (.inr v) (fun x e => by cases e; rw [hB]; exact fun h'' => nomatch h'')
        | none => rw [compPrnt_of_none _ B hB, compPrnt_of_none _ B hB]; rfl

/-- **TR-580's claim that `A` is hard whenever `B ∘ A` is, is false** (p. 46): over
    every signature, `merge₂ ∘ (1 ⊗ id₁) = id₁` is hard, and `1 ⊗ id₁`, its
    root `0` barren, is not. -/
theorem not_hard_of_comp :
    ∃ (A : PlG S 1 2) (B : PlG S 2 1) (hd : A.Disjoint B), (B.comp A hd).Hard ∧ ¬ A.Hard := by
  refine ⟨placing (fun _ => ⟨1, Nat.lt_succ_self 1⟩), placing (fun _ => ⟨0, Nat.zero_lt_one⟩),
    fun _ h => h.1 rfl, ?_, ?_⟩
  · refine ⟨fun r hb => hb (.inl ⟨0, Nat.zero_lt_one⟩) (fun _ e => nomatch e) ?_,
      fun v c hc => nomatch hc⟩
    match r with
    | ⟨0, _⟩ => rfl
  · intro hA
    refine hA.1 ⟨0, Nat.zero_lt_succ 1⟩ (fun w hw hp => ?_)
    cases w with
    | inl s => exact nomatch (Fin.val_eq_of_eq (Sum.inr.inj hp))
    | inr v => exact hw v rfl rfl

/-! ## Translation -/

/-- A place barren in a translate is barren in the original. -/
theorem barren_of_tr (π : Perm) {m n : Nat} {A : PlG S m n} {x : Nat ⊕ Fin n}
    (hb : (A.tr π).Barren (rename π x)) : A.Barren x := by
  intro w hw hp
  cases w with
  | inl s =>
      refine hb (.inl s) (fun _ e => nomatch e) ?_
      show rename π (A.prnt (.inl s)) = rename π x
      rw [hp]
  | inr v =>
      refine hb (.inr (π.f v)) (fun v' e => ?_) ?_
      · cases e
        show A.ctrl (π.g (π.f v)) ≠ none
        rw [π.gf]
        exact hw v rfl
      · show rename π (A.prnt (.inr (π.g (π.f v)))) = rename π x
        rw [π.gf, hp]

/-- **Translation keeps hardness.** -/
theorem hard_tr (π : Perm) {m n : Nat} {A : PlG S m n} (h : A.Hard) : (A.tr π).Hard := by
  refine ⟨fun r hb => h.1 r (barren_of_tr π (x := .inr r) hb), fun v c hc ha hb => ?_⟩
  refine h.2 (π.g v) c hc ha (barren_of_tr π (x := .inl (π.g v)) ?_)
  show (A.tr π).Barren (.inl (π.f (π.g v)))
  rw [π.fg]
  exact hb

/-! ## Roots of RPO legs -/

/-- **A root barren in one leg is barren in the other**: if
    `B₀ ∘ A₀ = B₁ ∘ A₁`, no root of `A₁` is barren, and `r` is barren in
    `B₀`, then `r` is barren in `B₁`. -/
theorem barren_leg {ℓ m₀ m₁ k : Nat} {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {B₀ : PlG S m₀ k}
    {B₁ : PlG S m₁ k} (h₀ : A₀.Disjoint B₀) (h₁ : A₁.Disjoint B₁)
    (hE : B₀.comp A₀ h₀ = B₁.comp A₁ h₁) (hA₁ : ∀ r, ¬ A₁.Barren (.inr r)) {r : Fin k}
    (hb : B₀.Barren (.inr r)) : B₁.Barren (.inr r) := by
  have hE₀ : (B₀.comp A₀ h₀).Barren (.inr r) := barren_comp_of_left h₀ hb (fun _ e => nomatch e)
  rw [hE] at hE₀
  exact barren_of_comp_left h₁ hE₀ hA₁

end PlG

/-! ## Hard bigraphs -/

variable (S)

/-- **A hard bigraph** `I → J` (TR-580 Def 9.1, ´BIG_h): a pure bigraph whose
    place graph is hard. -/
structure BigH (I J : Face) where
  /-- The underlying pure bigraph. -/
  big : Big S I J
  /-- Its place graph is hard. -/
  hard : big.P.Hard

variable {S}

namespace BigH

/-- **Equal underlying bigraphs: equal hard bigraphs.** -/
theorem ext {I J : Face} {A B : BigH S I J} (h : A.big = B.big) : A = B := by
  cases A; cases B
  cases h
  rfl

/-- **Support translation** of a hard bigraph. -/
def tr (π : Perm) {I J : Face} (A : BigH S I J) : BigH S I J :=
  ⟨A.big.tr π, PlG.hard_tr π A.hard⟩

end BigH

/-- **The precategory ´BIG_h** (TR-580 Def 9.1): hard bigraphs, composed as
    bigraphs. -/
def BIGH (S : Sig Ctrl) : PreCat.{0, 0} where
  Obj := Face
  Hom := BigH S
  id := fun I => ⟨Big.id I, PlG.hard_id I.width⟩
  Comp := fun B A C => (BIG S).Comp B.big A.big C.big
  comp_fun := fun h h' => BigH.ext ((BIG S).comp_fun h h')
  id_left := fun A => (BIG S).id_left A.big
  id_right := fun B => (BIG S).id_right B.big
  assoc := by
    intro a b c d f g h x
    constructor
    · rintro ⟨gf, h₁, h₂⟩
      obtain ⟨hg, ⟨hd, rfl⟩, h₄⟩ := ((BIG S).assoc f.big g.big h.big x.big).mp ⟨gf.big, h₁, h₂⟩
      exact ⟨⟨h.big.comp g.big hd, PlG.hard_comp (Big.disjointP hd) g.hard h.hard⟩, ⟨hd, rfl⟩, h₄⟩
    · rintro ⟨hg, h₁, h₂⟩
      obtain ⟨gf, ⟨hd, rfl⟩, h₄⟩ := ((BIG S).assoc f.big g.big h.big x.big).mpr ⟨hg.big, h₁, h₂⟩
      exact ⟨⟨g.big.comp f.big hd, PlG.hard_comp (Big.disjointP hd) f.hard g.hard⟩, ⟨hd, rfl⟩, h₄⟩

/-- **Hard bigraphs as a wide reactive system** (TR-580 Thm 9.4 and Prop 12.3
    for ´BIG_h), over ground rules `R` closed under translation. -/
def BIGHW (S : Sig Ctrl)
    (R : {J : Face} → BigH S Face.origin J → BigH S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : BigH S Face.origin J} (π σ : Perm), R r r' →
      R (r.tr π) (r'.tr σ)) : WRS.{0, 0} where
  Obj := Face
  Hom := BigH S
  id := (BIGH S).id
  Comp := (BIGH S).Comp
  comp_fun := (BIGH S).comp_fun
  id_left := (BIGH S).id_left
  id_right := (BIGH S).id_right
  assoc := (BIGH S).assoc
  supp := fun A v => A.big.L.supp v
  supp_bound := fun A => ⟨A.big.L.bound, fun _ hv => A.big.L.lt_bound hv⟩
  defined_iff := fun B A =>
    ⟨fun ⟨_, hd, _⟩ v ⟨hB, hA⟩ => hd v ⟨hA, hB⟩,
      fun h =>
        have hd : A.big.L.Disjoint B.big.L := fun v ⟨hA, hB⟩ => h v ⟨hB, hA⟩
        ⟨⟨B.big.comp A.big hd, PlG.hard_comp (Big.disjointP hd) A.hard B.hard⟩, hd, rfl⟩⟩
  supp_comp := by
    intro a b c B A C hC v
    obtain ⟨hd, e⟩ := hC
    show C.big.L.supp v = true ↔ B.big.L.supp v = true ∨ A.big.L.supp v = true
    rw [e]
    exact LiG.supp_comp_iff B.big.L A.big.L hd v
  supp_id := fun _ _ => rfl
  tr := fun π A => A.tr π
  tr_comp := by
    intro a b c π B A C hC
    obtain ⟨hd, e⟩ := hC
    refine ⟨LiG.disjoint_tr π hd, ?_⟩
    show C.big.tr π = (B.big.tr π).comp (A.big.tr π) (LiG.disjoint_tr π hd)
    rw [e]
    exact Big.tr_comp_eq π B.big A.big hd
  tr_fix := fun π A h => BigH.ext (Big.tr_fix_eq π A.big h)
  tr_mul := fun π σ A => BigH.ext (Big.tr_mul_eq π σ A.big)
  supp_tr := fun π A v => LiG.supp_tr π A.big.L v
  width := Face.width
  wid := fun A => A.big.P.root
  wid_id := fun _ _ => PlG.root_eq (.here rfl)
  wid_comp := by
    intro a b c B A C hC s
    obtain ⟨hd, e⟩ := hC
    show C.big.P.root s = B.big.P.root (A.big.P.root s)
    rw [e]
    exact PlG.root_comp B.big.P A.big.P (Big.disjointP hd) s
  wid_tr := fun π A s => PlG.root_tr π A.big.P s
  act := fun A => A.big.P.ActiveAt
  act_id := fun I s => PlG.activeAt_id I.width s
  act_comp := by
    intro a b c B A C hC s
    obtain ⟨hd, e⟩ := hC
    show C.big.P.ActiveAt s ↔ A.big.P.ActiveAt s ∧ B.big.P.ActiveAt (A.big.P.root s)
    rw [e]
    exact PlG.activeAt_comp B.big.P A.big.P (Big.disjointP hd) s
  act_tr := fun π A s => PlG.activeAt_tr π A.big.P s
  origin := Face.origin
  origin_width := rfl
  Rule := R
  rule_tr := hR

/-! ## RPOs in ´BIG_h -/

/-- The place graph of a ´BIG composite is the composite of the place
    graphs. -/
theorem big_comp_P {I J K : Face} {B : Big S J K} {A : Big S I J} {C : Big S I K}
    (h : (BIG S).Comp B A C) : ∃ hd : A.P.Disjoint B.P, C.P = B.P.comp A.P hd := by
  obtain ⟨hd, rfl⟩ := h
  exact ⟨Big.disjointP hd, rfl⟩

/-- **The outer factor of a hard ´BIG composite is hard.** -/
theorem hard_of_big_comp_left {I J K : Face} {B : Big S J K} {A : Big S I J} {C : Big S I K}
    (h : (BIG S).Comp B A C) (hC : C.P.Hard) : B.P.Hard := by
  obtain ⟨hd, e⟩ := big_comp_P h
  rw [e] at hC
  exact PlG.hard_of_comp_left hd hC

/-- **A root barren in both legs of an RPO is impossible**: doubling it
    gives a relative bound with two mediators from the RPO. -/
theorem rpo_leg_root {I I₀ I₁ K : Face} {A₀ : Big S I I₀} {A₁ : Big S I I₁}
    {D₀ : Big S I₀ K} {D₁ : Big S I₁ K} (b : (BIG S).RelBound A₀ A₁ D₀ D₁)
    (hb : (BIG S).IsRPO b) (r : Fin b.obj.width) (h₀ : b.h₀.P.Barren (.inr r))
    (h₁ : b.h₁.P.Barren (.inr r)) : False := by
  -- the doubled interface `O'`, and the placings between it and `O`
  let k := b.obj.width
  let X := b.obj.names
  let O' : Face := ⟨k + 1, X⟩
  let f₂ : Fin k → Fin (k + 1) := fun i => if i = r then Fin.last k else Fin.castSucc i
  let g : Fin (k + 1) → Fin k := fun i => if h : i.val < k then ⟨i.val, h⟩ else r
  have hg₁ : ∀ i : Fin k, g (Fin.castSucc i) = i := fun i => by
    show (if h : i.val < k then (⟨i.val, h⟩ : Fin k) else r) = i
    rw [dif_pos i.isLt]
  have hg₂ : ∀ i : Fin k, g (f₂ i) = i := fun i => by
    show g (if i = r then Fin.last k else Fin.castSucc i) = i
    match decEq i r with
    | isTrue e =>
        rw [if_pos e]
        show (if h : k < k then (⟨k, h⟩ : Fin k) else r) = i
        rw [dif_neg (Nat.lt_irrefl k), e]
    | isFalse e => rw [if_neg e]; exact hg₁ i
  let up : Big S b.obj O' := ⟨PlG.placing Fin.castSucc, LiG.id X, rfl⟩
  let up₂ : Big S b.obj O' := ⟨PlG.placing f₂, LiG.id X, rfl⟩
  let down : Big S O' b.obj := ⟨PlG.placing g, LiG.id X, rfl⟩
  -- `down ∘ up = id = down ∘ up₂`
  have hid : ∀ (f : Fin k → Fin (k + 1)), (∀ i, g (f i) = i) →
      (BIG S).Comp down ⟨PlG.placing f, LiG.id X, rfl⟩ (Big.id b.obj) := by
    intro f hf
    refine ⟨LiG.disjoint_id_left _, Big.ext ?_
      (LiG.comp_id_left (LiG.id X) (LiG.disjoint_id_left (LiG.id X))).symm⟩
    have hdj : (PlG.placing (S := S) f).Disjoint (PlG.placing g) := fun _ h => h.1 rfl
    exact ((PlG.placing_comp f g hdj).trans (congrArg PlG.placing (funext hf))).symm
  have hdu : (BIG S).Comp down up (Big.id b.obj) := hid Fin.castSucc hg₁
  have hdu₂ : (BIG S).Comp down up₂ (Big.id b.obj) := hid f₂ hg₂
  -- the candidate `(up ∘ B₀, up ∘ B₁, B ∘ down)`
  let K₀ : Big S I₀ O' := up.comp b.h₀ (LiG.disjoint_id_left b.h₀.L)
  let K₁ : Big S I₁ O' := up.comp b.h₁ (LiG.disjoint_id_left b.h₁.L)
  let KB : Big S O' K := b.h.comp down (LiG.disjoint_id_right b.h.L)
  have hK₀ : (BIG S).Comp up b.h₀ K₀ := ⟨_, rfl⟩
  have hK₁ : (BIG S).Comp up b.h₁ K₁ := ⟨_, rfl⟩
  have hKB : (BIG S).Comp b.h down KB := ⟨_, rfl⟩
  have hbound : (BIG S).IsBound A₀ A₁ K₀ K₁ := by
    obtain ⟨x, hx₀, hx₁⟩ := b.bound
    have hy : (BIG S).Comp up x (up.comp x (LiG.disjoint_id_left x.L)) := ⟨_, rfl⟩
    exact ⟨_, PreCat.comp_assoc_left hx₀ hy hK₀, PreCat.comp_assoc_left hx₁ hy hK₁⟩
  have hc : ∀ {J : Face} {A : Big S J b.obj} {D : Big S J K} {KA : Big S J O'},
      (BIG S).Comp b.h A D → (BIG S).Comp up A KA → (BIG S).Comp KB KA D := by
    intro J A D KA hD hKA
    have e₁ : (BIG S).Comp down KA A :=
      PreCat.comp_assoc_right hdu ((BIG S).id_left A) hKA
    exact PreCat.comp_assoc_left e₁ hD hKB
  let kb : (BIG S).RelBound A₀ A₁ D₀ D₁ := ⟨O', K₀, K₁, KB, hbound, hc b.c₀ hK₀, hc b.c₁ hK₁⟩
  -- `up` and `up₂` both mediate
  have hmed : ∀ (u : Big S b.obj O'), (BIG S).Comp down u (Big.id b.obj) →
      (BIG S).Comp KB u b.h :=
    fun u hu => PreCat.comp_assoc_left hu ((BIG S).id_right b.h) hKB
  have hcong : ∀ {J : Face} (B : Big S J b.obj), B.P.Barren (.inr r) →
      (BIG S).Comp up₂ B (up.comp B (LiG.disjoint_id_left B.L)) := by
    intro J B hB
    refine ⟨LiG.disjoint_id_left B.L, Big.ext ?_ rfl⟩
    refine PlG.placing_comp_congr B.P _ _ (fun w i hw hp => ?_) (fun _ h => h.2 rfl)
      (fun _ h => h.2 rfl)
    match decEq i r with
    | isTrue e => exact (hB w hw (by rw [← e]; exact hp)).elim
    | isFalse e => exact (if_neg e).symm
  obtain ⟨j, _, hu⟩ := hb kb
  have e₁ : up = j := hu up ⟨hK₀, hK₁, hmed up hdu⟩
  have e₂ : up₂ = j := hu up₂ ⟨hcong b.h₀ h₀, hcong b.h₁ h₁, hmed up₂ hdu₂⟩
  have e : (Sum.inr (Fin.castSucc r) : Nat ⊕ Fin (k + 1)) = Sum.inr (f₂ r) :=
    congrArg (fun B : Big S b.obj O' => B.P.prnt (.inl r)) (e₁.trans e₂.symm)
  have e' : Fin.castSucc r = Fin.last k := by
    have := Sum.inr.inj e
    rw [this]
    exact if_pos rfl
  exact absurd r.isLt (by rw [show r.val = k from Fin.val_eq_of_eq e']; exact Nat.lt_irrefl k)

/-- **The roots of an RPO's legs are not barren**, when no root of the
    bounded pair is barren. -/
theorem rpo_legs_roots {I I₀ I₁ K : Face} {A₀ : Big S I I₀} {A₁ : Big S I I₁}
    {D₀ : Big S I₀ K} {D₁ : Big S I₁ K} (b : (BIG S).RelBound A₀ A₁ D₀ D₁)
    (hb : (BIG S).IsRPO b) (hA₀ : ∀ r, ¬ A₀.P.Barren (.inr r))
    (hA₁ : ∀ r, ¬ A₁.P.Barren (.inr r)) :
    (∀ r, ¬ b.h₀.P.Barren (.inr r)) ∧ (∀ r, ¬ b.h₁.P.Barren (.inr r)) := by
  obtain ⟨x, hx₀, hx₁⟩ := b.bound
  obtain ⟨d₀, e₀⟩ := big_comp_P hx₀
  obtain ⟨d₁, e₁⟩ := big_comp_P hx₁
  have hE : b.h₀.P.comp A₀.P d₀ = b.h₁.P.comp A₁.P d₁ := e₀.symm.trans e₁
  exact ⟨fun r h₀ => rpo_leg_root b hb r h₀ (PlG.barren_leg d₀ d₁ hE hA₁ h₀),
    fun r h₁ => rpo_leg_root b hb r (PlG.barren_leg d₁ d₀ hE.symm hA₀ h₁) h₁⟩

/-- **A leg of an RPO for a hard pair to a hard bound is hard.** -/
theorem rpo_leg_hard {J O K : Face} {B₀ : Big S J O} {B : Big S O K} {D₀ : Big S J K}
    (hc : (BIG S).Comp B B₀ D₀) (hD₀ : D₀.P.Hard) (hr : ∀ r, ¬ B₀.P.Barren (.inr r)) :
    B₀.P.Hard := by
  obtain ⟨hd, e⟩ := big_comp_P hc
  rw [e] at hD₀
  exact PlG.hard_of_comp_right hd hD₀ hr

section Computed

variable {I I₀ I₁ K : Face} {A₀ : BigH S I I₀} {A₁ : BigH S I I₁} {D₀ : BigH S I₀ K}
  {D₁ : BigH S I₁ K}

/-- The bound of bigraphs under a bound of hard bigraphs. -/
theorem BigH.isBound_big (hD : (BIGH S).IsBound A₀ A₁ D₀ D₁) :
    (BIG S).IsBound A₀.big A₁.big D₀.big D₁.big := by
  obtain ⟨x, hx₀, hx₁⟩ := hD
  exact ⟨x.big, hx₀, hx₁⟩

/-- **The RPO of a bound of hard bigraphs, computed** (TR-580 Cor 9.6 for
    ´BIG_h): `Big.rpo` of the underlying bigraphs, whose arrows are hard —
    its top an outer factor of a hard bound, its legs with no barren
    non-atomic node for the same reason and no barren root by
    `rpo_legs_roots`. -/
def BigH.rpo (hD : (BIGH S).IsBound A₀ A₁ D₀ D₁) : (BIGH S).RelBound A₀ A₁ D₀ D₁ :=
  let b := Big.rpo (BigH.isBound_big hD)
  have hr := rpo_legs_roots b (Big.rpo_isRPO (BigH.isBound_big hD)) A₀.hard.1 A₁.hard.1
  let B₀ : BigH S I₀ b.obj := ⟨b.h₀, rpo_leg_hard b.c₀ D₀.hard hr.1⟩
  let B₁ : BigH S I₁ b.obj := ⟨b.h₁, rpo_leg_hard b.c₁ D₁.hard hr.2⟩
  let B : BigH S b.obj K := ⟨b.h, hard_of_big_comp_left b.c₀ D₀.hard⟩
  have hbound : (BIGH S).IsBound A₀ A₁ B₀ B₁ := by
    obtain ⟨y, hy₀, hy₁⟩ := b.bound
    obtain ⟨hd, e⟩ := big_comp_P hy₀
    have hy : y.P.Hard := by rw [e]; exact PlG.hard_comp hd A₀.hard B₀.hard
    exact ⟨⟨y, hy⟩, hy₀, hy₁⟩
  ⟨b.obj, B₀, B₁, B, hbound, b.c₀, b.c₁⟩

/-- The top of `BigH.rpo` is the top of `Big.rpo`. -/
theorem BigH.rpo_h (hD : (BIGH S).IsBound A₀ A₁ D₀ D₁) :
    (BigH.rpo hD).h.big = (Big.rpo (BigH.isBound_big hD)).h := rfl

/-- **It is an RPO in ´BIG_h**: every mediator is hard, an outer factor of
    a hard leg. -/
theorem BigH.rpo_isRPO (hD : (BIGH S).IsBound A₀ A₁ D₀ D₁) : (BIGH S).IsRPO (BigH.rpo hD) := by
  intro k
  obtain ⟨⟨y, hy⟩, hy₀, hy₁⟩ := k.bound
  obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ :=
    Big.rpo_isRPO (BigH.isBound_big hD) ⟨k.obj, k.h₀.big, k.h₁.big, k.h.big, ⟨y, hy₀, hy₁⟩, k.c₀, k.c₁⟩
  refine ⟨⟨j, hard_of_big_comp_left m₀ k.h₀.hard⟩, ⟨m₀, m₁, m₂⟩, ?_⟩
  intro j' ⟨n₀, n₁, n₂⟩
  exact BigH.ext (hu j'.big ⟨n₀, n₁, n₂⟩)

end Computed

/-- **TR-580 Corollary 9.6 for ´BIG_h (RPOs for hard bigraphs)**: whenever a
    pair of hard bigraphs has a hard bound, the RPO of the underlying pure
    bigraphs (`big_rpo`) is hard, and it is an RPO in ´BIG_h (`BigH.rpo`,
    as an `∃`). -/
theorem bigh_rpo {I I₀ I₁ K : Face} (A₀ : BigH S I I₀) (A₁ : BigH S I I₁) (D₀ : BigH S I₀ K)
    (D₁ : BigH S I₁ K) (hD : (BIGH S).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (BIGH S).RelBound A₀ A₁ D₀ D₁, (BIGH S).IsRPO b :=
  ⟨BigH.rpo hD, BigH.rpo_isRPO hD⟩

/-- **´BIG_h has RPOs** (TR-580 Cor 9.6, hard), in the form Theorem 5.5 asks
    for: the RPO of the underlying bigraphs is hard, its top being an outer
    factor of the hard bound, its legs having no barren non-atomic node for
    the same reason and no barren root by `rpo_legs_roots`, and every
    mediator is hard, an outer factor of a hard leg. -/
theorem bighw_hasRPOs (R : {J : Face} → BigH S Face.origin J → BigH S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : BigH S Face.origin J} (π σ : Perm), R r r' →
      R (r.tr π) (r'.tr σ)) :
    (BIGHW S R hR).HasRPOs := by
  intro H I₀ I₁ K f₀ f₁ g₀ g₁ hb
  exact bigh_rpo f₀ f₁ g₀ g₁ hb

/-- **Wide bisimilarity of hard bigraph agents is a congruence** (TR-580
    Thm 5.5 with Cor 9.6, for ´BIG_h). -/
theorem bigh_bisim_congr
    (R : {J : Face} → BigH S Face.origin J → BigH S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : BigH S Face.origin J} (π σ : Perm), R r r' →
      R (r.tr π) (r'.tr σ))
    {I J : Face} {a₀ a₁ : BigH S Face.origin I} (C : BigH S I J)
    {x₀ x₁ : BigH S Face.origin J} (h : (BIGHW S R hR).Bisim a₀ a₁)
    (h₀ : (BIGHW S R hR).Comp C a₀ x₀) (h₁ : (BIGHW S R hR).Comp C a₁ x₁) :
    (BIGHW S R hR).Bisim x₀ x₁ :=
  WRS.bisim_congr (bighw_hasRPOs R hR) C h h₀ h₁

end Bigraph.Concrete

