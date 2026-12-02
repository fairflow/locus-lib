/-
  **TR-580 Theorem 7.12: characterising IPOs for place graphs**
  (after the outline of its proof in [JM04, §7]).

  Both directions go through Construction 7.7 (`PlaceRPO`), as the source's
  outline does.  The hinge is `leg_eq_cons`: for a bound `(D₀, D₁)` with the
  hypotheses of Construction 7.7 (`Hyp`, numbering `hat`), and data of
  Construction 7.11 with the same numbering whose elisions agree with `D₀`,
  the leg `B₀` of the RPO IS `C₀`.

  * (⇐) `cons_isIPO`: `(C₀, C₁) = cons d` is a bound (`cons_bound`), its own
    numbering `hat` satisfies `Hyp` relative to `(C₀, C₁)` (`m′ᵢ = k′ᵢ`), so the RPO
    of `(A₀, A₁)` relative to `(C₀, C₁)` has legs `(C₀, C₁)`, and the legs of an RPO are an IPO
    (`PreCat.ipo_of_rpo`).
  * (⇒) `isIPO_cons`: for an IPO `(C₀, C₁)`, take the RPO relative to `(C₀, C₁)`; its top
    `B` is an iso (`iso_of_rpo_ipo`) with `B ∘ Bᵢ = Cᵢ`, and `(B₀, B₁) = cons d` for
    the elisions read off `(C₀, C₁)` (`readOff`: TR-580's `ℓᵢ ≝ {r ∈ mᵢ | r barren
    in Aᵢ, Dᵢ(r) ∈ Vı}`, `ηᵢ ≝ Dᵢ ↾ ℓᵢ`).

  "Up to isomorphism" is composition with an iso `ι` of ´PLG (`Iso`).  The
  isos of ´PLG are exactly the node-free place graphs `ofFun σ` for a
  bijection `σ` (`iso_eq_ofFun`), and composing one with `cons d` renumbers
  its classes (`Data.renum`, `comp_ofFun_cons`); two numberings of the same
  classes differ by such a bijection (`transfer`), whence `epi_ipo_unique`.
-/
import Bigraph.Concrete.PlaceIPOBound

set_option autoImplicit false

namespace Bigraph.Concrete

namespace PlaceIPO

open PlG
open PlaceRPO (Hyp Gen InM Outer legCtrl leg top cand cand_rpo top_leg hyp_of_bound rep
  ne_none_of_eq_some ctrl_none_of_node_snd ctrl_none_of_node_fst outer_inl)

universe u v

/-! ## Isos -/

/-- **An iso** of ´PLG: `ι ∘ j = id` and `j ∘ ι = id`, both defined. -/
def Iso {Ctrl : Type} {S : Sig Ctrl} {n n' : Nat} (ι : PlG S n n') : Prop :=
  ∃ j : PlG S n' n, (PLG S).Comp ι j ((PLG S).id n') ∧ (PLG S).Comp j ι ((PLG S).id n)

/-- **The top of an RPO relative to an IPO is an iso.**  The IPO gives a
    mediator `j` with `b.h ∘ j = id`; `j ∘ b.h` mediates from the RPO to
    itself, as `id` does, so `j ∘ b.h = id`. -/
theorem iso_of_rpo_ipo {𝒞 : PreCat.{u, v}} {H I₀ I₁ J : 𝒞.Obj} {f₀ : 𝒞.Hom H I₀}
    {f₁ : 𝒞.Hom H I₁} {g₀ : 𝒞.Hom I₀ J} {g₁ : 𝒞.Hom I₁ J} (b : 𝒞.RelBound f₀ f₁ g₀ g₁)
    (hb : 𝒞.IsRPO b) (hi : 𝒞.IsIPO f₀ f₁ g₀ g₁) :
    ∃ j, 𝒞.Comp b.h j (𝒞.id J) ∧ 𝒞.Comp j b.h (𝒞.id b.obj) := by
  obtain ⟨_, hr⟩ := hi
  obtain ⟨j, ⟨j₀, j₁, j₂⟩, -⟩ := hr b
  obtain ⟨jh, hjh, hjh₀⟩ := PreCat.comp_assoc_left_exists b.c₀ j₀
  have hjh₁ : 𝒞.Comp jh b.h₁ b.h₁ := PreCat.comp_assoc_left b.c₁ j₁ hjh
  have hjh₂ : 𝒞.Comp b.h jh b.h := PreCat.comp_assoc_right j₂ (𝒞.id_left b.h) hjh
  obtain ⟨e, -, eu⟩ := hb b
  have e₁ : jh = e := eu jh ⟨hjh₀, hjh₁, hjh₂⟩
  have e₂ : 𝒞.id b.obj = e := eu _ ⟨𝒞.id_left _, 𝒞.id_left _, 𝒞.id_right _⟩
  exact ⟨j, j₂, (e₁.trans e₂.symm) ▸ hjh⟩

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **The node-free place graph of a map** `σ : k → k'`: site `y` goes to
    root `σ y`. -/
def ofFun {k k' : Nat} (σ : Fin k → Fin k') : PlG S k k' where
  ctrl := fun _ => none
  prnt := fun
    | .inl y => .inr (σ y)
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

/-- **Composing with `ofFun σ` relabels the roots by `σ`.** -/
theorem comp_ofFun_of {m k k' : Nat} (σ : Fin k → Fin k') {C : PlG S m k} {C' : PlG S m k'}
    (hc : ∀ v, C'.ctrl v = C.ctrl v) (hp : ∀ w, C'.prnt w = lift (ofFun (S := S) σ) (C.prnt w)) :
    (PLG S).Comp (ofFun σ) C C' := by
  have hd : C.Disjoint (ofFun (S := S) σ) := fun _ h => h.2 rfl
  refine ⟨hd, PlG.ext (funext fun v => ?_) (funext fun w => ?_)⟩
  · show C'.ctrl v = compCtrl (ofFun σ) C v
    cases h : C.ctrl v with
    | some c => rw [compCtrl_of_some _ C h, hc v, h]
    | none => rw [compCtrl_of_none _ C h, hc v, h]; rfl
  · show C'.prnt w = compPrnt (ofFun σ) C w
    rw [hp w]
    cases w with
    | inl s => rfl
    | inr v =>
        cases h : C.ctrl v with
        | some c => rw [compPrnt_of_some _ C h]
        | none => rw [compPrnt_of_none _ C h, C.junk v h]; rfl

/-- **`ofFun σ` is an iso** for a bijection `σ`. -/
theorem iso_ofFun {k k' : Nat} (σ : Fin k → Fin k') (τ : Fin k' → Fin k)
    (h₁ : ∀ y, τ (σ y) = y) (h₂ : ∀ y, σ (τ y) = y) : Iso (ofFun (S := S) σ) := by
  refine ⟨ofFun τ, comp_ofFun_of σ (fun _ => rfl) (fun w => ?_),
    comp_ofFun_of τ (fun _ => rfl) (fun w => ?_)⟩
  · cases w with
    | inl y => exact congrArg Sum.inr (h₂ y).symm
    | inr v => rfl
  · cases w with
    | inl y => exact congrArg Sum.inr (h₁ y).symm
    | inr v => rfl

/-- The root a parent is, given that it is not a node. -/
def theRoot {k : Nat} : (x : Nat ⊕ Fin k) → (∀ u, x ≠ .inl u) → Fin k
  | .inr t, _ => t
  | .inl u, h => absurd rfl (h u)

/-- `theRoot` is the root. -/
theorem theRoot_spec {k : Nat} : ∀ (x : Nat ⊕ Fin k) (h : ∀ u, x ≠ .inl u), x = .inr (theRoot x h)
  | .inr _, _ => rfl
  | .inl u, h => absurd rfl (h u)

/-- **A node-free place graph is `ofFun σ`**, `σ` its map from sites to roots. -/
theorem eq_ofFun {k k' : Nat} {ι : PlG S k k'} (h : ∀ v, ι.ctrl v = none) :
    ∃ σ : Fin k → Fin k', ι = ofFun σ := by
  have hr : ∀ y u, ι.prnt (.inl y) ≠ .inl u := fun y u hu =>
    ι.closed (.inl y) u (fun _ h' => nomatch h') hu (h u)
  refine ⟨fun y => theRoot (ι.prnt (.inl y)) (hr y), PlG.ext (funext h) (funext fun w => ?_)⟩
  cases w with
  | inl y => exact theRoot_spec _ (hr y)
  | inr v => exact ι.junk v (h v)

/-- In `ι ∘ j = id`, neither has a node. -/
theorem nodeFree_of_comp_id {k k' : Nat} {ι : PlG S k k'} {j : PlG S k' k}
    (h : (PLG S).Comp ι j ((PLG S).id k')) (v : Nat) : ι.ctrl v = none ∧ j.ctrl v = none := by
  obtain ⟨hd, e⟩ := h
  have hc : (PlG.id k' : PlG S k' k').ctrl v = compCtrl ι j v := congrFun (congrArg PlG.ctrl e) v
  cases hj : j.ctrl v with
  | some c => rw [compCtrl_of_some ι j hj] at hc; exact nomatch hc
  | none => rw [compCtrl_of_none ι j hj] at hc; exact ⟨hc.symm, rfl⟩

/-- **The isos of ´PLG are the `ofFun σ` for a bijection `σ`.** -/
theorem iso_eq_ofFun {k k' : Nat} {ι : PlG S k k'} (hι : Iso ι) :
    ∃ (σ : Fin k → Fin k') (τ : Fin k' → Fin k),
      (∀ y, τ (σ y) = y) ∧ (∀ y, σ (τ y) = y) ∧ ι = ofFun σ := by
  obtain ⟨j, h₁, h₂⟩ := hι
  obtain ⟨σ, hσ⟩ := eq_ofFun fun v => (nodeFree_of_comp_id h₁ v).1
  obtain ⟨τ, hτ⟩ := eq_ofFun fun v => (nodeFree_of_comp_id h₁ v).2
  subst hσ hτ
  obtain ⟨_, e₁⟩ := h₁
  obtain ⟨_, e₂⟩ := h₂
  refine ⟨σ, τ, fun y => ?_, fun y => ?_, rfl⟩
  · have := congrFun (congrArg PlG.prnt e₂) (.inl y)
    change (Sum.inr y : Nat ⊕ Fin k) = Sum.inr (τ (σ y)) at this
    exact (Sum.inr.inj this).symm
  · have := congrFun (congrArg PlG.prnt e₁) (.inl y)
    change (Sum.inr y : Nat ⊕ Fin k') = Sum.inr (σ (τ y)) at this
    exact (Sum.inr.inj this).symm

/-! ## Renumbering -/

section Renum

variable {ℓ m₀ m₁ n : Nat} {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {η₀ : Fin m₀ → Option Nat}
  {η₁ : Fin m₁ → Option Nat} {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)}

/-- **Renumbering the classes** along a bijection `σ`. -/
theorem Data.renum (d : Data A₀ A₁ η₀ η₁ hat) {k' : Nat} (σ : Fin n → Fin k')
    (τ : Fin k' → Fin n) (h₁ : ∀ y, τ (σ y) = y) (h₂ : ∀ y, σ (τ y) = y) :
    Data A₀ A₁ η₀ η₁ (fun x => (hat x).map σ) where
  con := d.con
  el₀ := d.el₀
  el₁ := d.el₁
  hat_some x := by
    show ((hat x).map σ).isSome = true ↔ _
    have := d.hat_some x
    cases e : hat x with
    | none => rw [e] at this; exact this
    | some y => rw [e] at this; exact this
  hat_gen x y g := by
    show (hat x).map σ = (hat y).map σ
    rw [d.hat_gen x y g]
  hat_ker x x' y hx hx' := by
    have back : ∀ z, (hat z).map σ = some y → hat z = some (τ y) := by
      intro z hz
      cases e : hat z with
      | none => rw [e] at hz; exact nomatch hz
      | some y' =>
          rw [e] at hz
          have e' : σ y' = y := Option.some.inj hz
          rw [← e', h₁]
    exact d.hat_ker x x' (τ y) (back x hx) (back x' hx')
  hat_surj y := by
    obtain ⟨x, hx⟩ := d.hat_surj (τ y)
    refine ⟨x, ?_⟩
    show (hat x).map σ = some y
    rw [hx]
    exact congrArg some (h₂ y)

/-- **Composing `ofFun σ` with `C₀` renumbers its classes.** -/
theorem comp_ofFun_cons {k' : Nat} {hat' : Fin m₀ ⊕ Fin m₁ → Option (Fin k')}
    (d : Data A₀ A₁ η₀ η₁ hat) (d' : Data A₀ A₁ η₀ η₁ hat') (σ : Fin n → Fin k')
    (he : ∀ x, hat' x = (hat x).map σ) : (PLG S).Comp (ofFun σ) (consLeg d) (consLeg d') := by
  refine comp_ofFun_of σ (fun _ => rfl) (fun w => ?_)
  show consPrnt A₀ A₁ η₀ hat' w = lift (ofFun σ) (consPrnt A₀ A₁ η₀ hat w)
  have hcls : ∀ x, cls hat' x = lift (ofFun (S := S) σ) (cls hat x) := by
    intro x
    unfold cls
    rw [he x]
    cases hat x <;> rfl
  cases w with
  | inl r =>
      show consRoot A₀ A₁ η₀ hat' r = lift (ofFun σ) (consRoot A₀ A₁ η₀ hat r)
      cases e : η₀ r with
      | some u => rw [consRoot_elided e, consRoot_elided e]; rfl
      | none =>
          cases ea : across A₀ A₁ r with
          | some u => rw [consRoot_across e ea, consRoot_across e ea]; rfl
          | none => rw [consRoot_cls e ea, consRoot_cls e ea]; exact hcls _
  | inr v =>
      cases hl : legCtrl A₀ A₁ v with
      | none => rw [consPrnt_junk hl, consPrnt_junk hl]; rfl
      | some c =>
          rw [consPrnt_node hl, consPrnt_node hl]
          unfold consNode
          cases A₁.prnt (.inr v) with
          | inl u => rfl
          | inr r => exact hcls (.inr r)

/-- The class numbered `y` by `hat₁`, numbered by `hat₂`. -/
def pick {k₁ k₂ : Nat} (hat₁ : Fin m₀ ⊕ Fin m₁ → Option (Fin k₁))
    (hat₂ : Fin m₀ ⊕ Fin m₁ → Option (Fin k₂)) (y : Fin k₁) : Option (Fin k₂) :=
  match rep hat₁ y with
  | some x => hat₂ x
  | none => none

/-- `pick` reads `hat₂` on any member of the class `y`. -/
theorem pick_spec {k₁ k₂ : Nat} {hat₁ : Fin m₀ ⊕ Fin m₁ → Option (Fin k₁)}
    {hat₂ : Fin m₀ ⊕ Fin m₁ → Option (Fin k₂)} (d₁ : Data A₀ A₁ η₀ η₁ hat₁)
    (d₂ : Data A₀ A₁ η₀ η₁ hat₂) {x : Fin m₀ ⊕ Fin m₁} {y : Fin k₁} (hx : hat₁ x = some y) :
    pick hat₁ hat₂ y = hat₂ x ∧ (hat₂ x).isSome = true := by
  obtain ⟨x', hx'⟩ := PlaceRPO.rep_some ⟨x, hx⟩
  have e : hat₂ x' = hat₂ x :=
    Eqv.kernel hat₂ d₂.hat_gen (d₁.hat_ker x' x y (PlaceRPO.hat_of_rep hx') hx)
  refine ⟨?_, (d₂.hat_some x).mpr ((d₁.hat_some x).mp (by rw [hx]; rfl))⟩
  unfold pick
  rw [hx']
  exact e

/-- **Two numberings of the same classes differ by a bijection.** -/
theorem transfer {k₁ k₂ : Nat} {hat₁ : Fin m₀ ⊕ Fin m₁ → Option (Fin k₁)}
    {hat₂ : Fin m₀ ⊕ Fin m₁ → Option (Fin k₂)} (d₁ : Data A₀ A₁ η₀ η₁ hat₁)
    (d₂ : Data A₀ A₁ η₀ η₁ hat₂) :
    ∃ (σ : Fin k₁ → Fin k₂) (τ : Fin k₂ → Fin k₁), (∀ y, τ (σ y) = y) ∧ (∀ y, σ (τ y) = y) ∧
      ∀ x, hat₂ x = (hat₁ x).map σ := by
  have hs : ∀ y, (pick hat₁ hat₂ y).isSome = true := by
    intro y
    obtain ⟨x, hx⟩ := d₁.hat_surj y
    obtain ⟨e, h⟩ := pick_spec d₁ d₂ hx
    rw [e]
    exact h
  have hs' : ∀ y, (pick hat₂ hat₁ y).isSome = true := by
    intro y
    obtain ⟨x, hx⟩ := d₂.hat_surj y
    obtain ⟨e, h⟩ := pick_spec d₂ d₁ hx
    rw [e]
    exact h
  have hσ : ∀ x y, hat₁ x = some y → hat₂ x = some ((pick hat₁ hat₂ y).get (hs y)) := by
    intro x y hx
    rw [Option.some_get, (pick_spec d₁ d₂ hx).1]
  have hτ : ∀ x y, hat₂ x = some y → hat₁ x = some ((pick hat₂ hat₁ y).get (hs' y)) := by
    intro x y hx
    rw [Option.some_get, (pick_spec d₂ d₁ hx).1]
  refine ⟨fun y => (pick hat₁ hat₂ y).get (hs y), fun y => (pick hat₂ hat₁ y).get (hs' y),
    fun y => ?_, fun y => ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := d₁.hat_surj y
    have := hτ x _ (hσ x y hx)
    rw [hx] at this
    exact (Option.some.inj this).symm
  · obtain ⟨x, hx⟩ := d₂.hat_surj y
    have := hσ x _ (hτ x y hx)
    rw [hx] at this
    exact (Option.some.inj this).symm
  · cases e : hat₁ x with
    | some y => exact hσ x y e
    | none =>
        cases e₂ : hat₂ x with
        | none => rfl
        | some y₂ =>
            have := hτ x y₂ e₂
            rw [e] at this
            exact nomatch this

end Renum

/-! ## The legs of Construction 7.7 are those of Construction 7.11 -/

section Coincide

variable {ℓ m₀ m₁ n p : Nat} {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {η₀ : Fin m₀ → Option Nat}
  {η₁ : Fin m₁ → Option Nat} {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)}
  {D₀ : PlG S m₀ p} {D₁ : PlG S m₁ p}

/-- **The coincidence lemma.**  If `(D₀, D₁)` is a bound with the hypotheses of
    Construction 7.7 (`h`), and `d` are data of Construction 7.11 with the
    same numbering whose elisions are `D₀`'s parents, then the leg `B₀` of
    the RPO relative to `(D₀, D₁)` is `C₀`. -/
theorem leg_eq_cons (h : Hyp A₀ A₁ D₀ D₁ hat) (d : Data A₀ A₁ η₀ η₁ hat)
    (compat : ∀ r u, η₀ r = some u → D₀.prnt (.inl r) = .inl u) : leg h = consLeg d := by
  refine PlG.ext rfl (funext fun w => ?_)
  cases w with
  | inl r =>
      show PlaceRPO.legBody A₁ D₀ hat (.inl r) = consRoot A₀ A₁ η₀ hat r
      cases e : η₀ r with
      | some u =>
          rw [consRoot_elided e]
          obtain ⟨_, _, c, hc, _⟩ := d.el₀ r u e
          exact PlaceRPO.Cand.legBody_keep (compat r u e) (ne_none_of_eq_some hc)
      | none =>
          cases ea : across A₀ A₁ r with
          | some u =>
              rw [consRoot_across e ea]
              obtain ⟨w, hs, h₀, h₁⟩ := across_some ea
              have pe := h.prnt_eq w
              rw [compPrnt_place D₀ A₀ hs.place₀, compPrnt_place D₁ A₁ hs.place₁, h₀, h₁] at pe
              exact PlaceRPO.Cand.legBody_keep (w := .inl r) (pe : D₀.prnt (.inl r) = .inl u)
                (A₁.closed w u hs.place₁ h₁)
          | none =>
              obtain ⟨y, hy⟩ := d.hat_of_inK ((inK_inl_iff r).mpr ⟨e, ea⟩)
              rw [consRoot_hat e ea hy]
              have ho : Outer D₀ A₁ (D₀.prnt (.inl r)) = true := by
                have := h.hat_some (.inl r)
                rw [hy] at this
                exact this.symm
              have hno : ∀ u, D₀.prnt (.inl r) = .inl u → A₁.ctrl u = none := by
                intro u eu
                rw [eu] at ho
                exact (outer_inl.mp ho).2
              rw [PlaceRPO.Cand.legBody_orph hno]
              exact PlaceRPO.Cand.orph_of_hat hy
  | inr v =>
      show PlaceRPO.legPrnt A₀ A₁ D₀ hat (.inr v) = consPrnt A₀ A₁ η₀ hat (.inr v)
      cases hl : legCtrl A₀ A₁ v with
      | none => rw [PlaceRPO.Cand.legPrnt_of_junk hl, consPrnt_junk hl]
      | some c =>
          rw [PlaceRPO.Cand.legPrnt_of_node hl, consPrnt_node hl]
          obtain ⟨h₀, h₁⟩ := PlaceRPO.legCtrl_node (ne_none_of_eq_some hl)
          have hpl : IsPlace A₁ (.inr v) := fun x hx => by cases hx; exact h₁
          have pe := h.prnt_eq (.inr v)
          rw [compPrnt_of_none D₀ A₀ h₀, compPrnt_place D₁ A₁ hpl] at pe
          cases e : A₁.prnt (.inr v) with
          | inl u =>
              rw [consNode_node e]
              rw [e] at pe
              exact PlaceRPO.Cand.legBody_keep (w := .inr v) pe (A₁.closed (.inr v) u hpl e)
          | inr r =>
              rw [e] at pe
              change D₀.prnt (.inr v) = D₁.prnt (.inl r) at pe
              obtain ⟨y, hy⟩ := d.hat_of_inK (d.inK_of_child h₀ e)
              rw [consNode_root e hy]
              have hno : ∀ u, D₀.prnt (.inr v) = .inl u → A₁.ctrl u = none := by
                intro u eu
                exact ctrl_none_of_node_snd h.d₁
                  (D₁.closed (.inl r) u (fun _ h' => nomatch h') (pe.symm.trans eu))
              rw [PlaceRPO.Cand.legBody_orph hno]
              have ea : PlaceRPO.anchor A₁ (Sum.inr v : Fin m₀ ⊕ Nat) = some (.inr r) := by
                show (match A₁.prnt (.inr v) with
                  | .inr r => some (Sum.inr r : Fin m₀ ⊕ Fin m₁)
                  | .inl _ => none) = _
                rw [e]
              rw [ea]
              exact PlaceRPO.Cand.orph_of_hat hy

end Coincide

/-! ## (⇐) Every pair built by Construction 7.11 is an IPO -/

section Cons

variable {ℓ m₀ m₁ n : Nat} {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁} {η₀ : Fin m₀ → Option Nat}
  {η₁ : Fin m₁ → Option Nat} {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)}

/-- `m′₀ = k′₀` relative to `(C₀, C₁)`: a root of `A₀` goes outside the pair in `C₀`
    (to a root of `n`, `C₀` having no other nodes) iff it is numbered. -/
theorem Data.inM_cons (d : Data A₀ A₁ η₀ η₁ hat) (D₁ : PlG S m₁ n) (r : Fin m₀) :
    InM A₀ A₁ (consLeg d) D₁ (.inl r) = (hat (.inl r)).isSome := by
  show Outer (consLeg d) A₁ (consRoot A₀ A₁ η₀ hat r) = (hat (.inl r)).isSome
  have hnot : ¬ InK A₀ A₁ η₀ η₁ (.inl r) → (hat (.inl r)).isSome = false := by
    intro hn
    cases e : (hat (.inl r)).isSome with
    | false => rfl
    | true => exact absurd ((d.hat_some _).mp e) hn
  have node : ∀ u, A₁.ctrl u ≠ none → Outer (consLeg d) A₁ (.inl u) = false := by
    intro u hu
    show ((legCtrl A₀ A₁ u).isSome && (A₁.ctrl u).isNone) = false
    cases h1 : A₁.ctrl u with
    | none => exact absurd h1 hu
    | some c => cases (legCtrl A₀ A₁ u).isSome <;> rfl
  cases e : η₀ r with
  | some u =>
      obtain ⟨_, _, c, hc, _⟩ := d.el₀ r u e
      rw [consRoot_elided e, node u (ne_none_of_eq_some hc)]
      refine (hnot fun hk => ?_).symm
      rw [hk.1] at e
      exact nomatch e
  | none =>
      cases ea : across A₀ A₁ r with
      | some u =>
          obtain ⟨_, c, hc, _⟩ := d.across_node ea
          rw [consRoot_across e ea, node u (ne_none_of_eq_some hc)]
          refine (hnot fun hk => ?_).symm
          rw [((inK_inl_iff r).mp hk).2] at ea
          exact nomatch ea
      | none =>
          obtain ⟨y, hy⟩ := d.hat_of_inK ((inK_inl_iff r).mpr ⟨e, ea⟩)
          rw [consRoot_hat e ea hy, hy]
          rfl

/-- **`(C₀, C₁)` with its own numbering satisfies the hypotheses of
    Construction 7.7** relative to itself. -/
theorem Data.hyp (d : Data A₀ A₁ η₀ η₁ hat) : Hyp A₀ A₁ (consLeg d) (consLeg d.swap) hat := by
  obtain ⟨X, ⟨d₀, e₀⟩, ⟨d₁, e₁⟩⟩ := cons_bound d
  have heq := e₀.symm.trans e₁
  exact {
    d₀ := d₀
    d₁ := d₁
    ctrl_eq := fun v => congrFun (congrArg PlG.ctrl heq) v
    prnt_eq := fun w => congrFun (congrArg PlG.prnt heq) w
    hat_some := fun x => by
      cases x with
      | inl r => exact (d.inM_cons (consLeg d.swap) r).symm
      | inr r => exact (d.swap.inM_cons (consLeg d) r).symm
    hat_gen := d.hat_gen
    hat_ker := d.hat_ker
    hat_surj := d.hat_surj }

/-- **TR-580 Theorem 7.12 (⇐)**: every pair built by Construction 7.11 is
    an IPO. -/
theorem cons_isIPO (d : Data A₀ A₁ η₀ η₁ hat) : (PLG S).IsIPO A₀ A₁ (cons d).1 (cons d).2 := by
  have h := d.hyp
  have e₀ : leg h = consLeg d := leg_eq_cons h d (fun _ _ e => consRoot_elided e)
  have e₁ : leg h.swap = consLeg d.swap :=
    leg_eq_cons h.swap d.swap (fun r u e =>
      show consRoot A₁ A₀ η₁ (fun x => hat x.swap) r = .inl u from consRoot_elided e)
  have hi := PreCat.ipo_of_rpo (cand h) (cand_rpo h)
  change (PLG S).IsIPO A₀ A₁ (leg h) (leg h.swap) at hi
  rw [e₀, e₁] at hi
  exact hi

end Cons

/-! ## (⇒) Every IPO is built by Construction 7.11 -/

section ReadOff

variable {ℓ m₀ m₁ n p : Nat} {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁}
  {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)} {D₀ : PlG S m₀ p} {D₁ : PlG S m₁ p}

/-- A parent that is a node of `A₁`. -/
def nodeIn {k : Nat} (A₁ : PlG S ℓ m₁) : Nat ⊕ Fin k → Option Nat
  | .inl u => match A₁.ctrl u with
    | some _ => some u
    | none => none
  | .inr _ => none

/-- What `nodeIn` returns. -/
theorem nodeIn_some {k : Nat} {x : Nat ⊕ Fin k} {u : Nat} (h : nodeIn A₁ x = some u) :
    x = .inl u ∧ A₁.ctrl u ≠ none := by
  cases x with
  | inr _ => exact nomatch h
  | inl u' =>
      change (match A₁.ctrl u' with | some _ => some u' | none => none) = some u at h
      cases e : A₁.ctrl u' with
      | none => rw [e] at h; exact nomatch h
      | some c =>
          rw [e] at h
          have e' : u' = u := Option.some.inj h
          subst e'
          exact ⟨rfl, ne_none_of_eq_some e⟩

/-- `nodeIn` on a node of `A₁`. -/
theorem nodeIn_of {k : Nat} {u : Nat} (h : A₁.ctrl u ≠ none) :
    nodeIn (k := k) A₁ (.inl u) = some u := by
  show (match A₁.ctrl u with | some _ => some u | none => none) = some u
  cases e : A₁.ctrl u with
  | none => exact absurd e h
  | some c => rfl

/-- **The elisions read off a bound** (TR-580's `ℓ₀ ≝ {r ∈ m₀ | r barren in
    A₀, D₀(r) ∈ V₁}`, `η₀ ≝ D₀ ↾ ℓ₀`). -/
def readOff (A₀ : PlG S ℓ m₀) (A₁ : PlG S ℓ m₁) (D₀ : PlG S m₀ p) (r : Fin m₀) : Option Nat :=
  match hasChild A₀ r with
  | true => none
  | false => nodeIn A₁ (D₀.prnt (.inl r))

/-- `readOff` on a root with a child. -/
theorem readOff_true {r : Fin m₀} (h : hasChild A₀ r = true) : readOff A₀ A₁ D₀ r = none := by
  unfold readOff; rw [h]

/-- `readOff` on a root without a child. -/
theorem readOff_false {r : Fin m₀} (h : hasChild A₀ r = false) :
    readOff A₀ A₁ D₀ r = nodeIn A₁ (D₀.prnt (.inl r)) := by
  unfold readOff; rw [h]

/-- What `readOff` returns. -/
theorem readOff_some {r : Fin m₀} {u : Nat} (h : readOff A₀ A₁ D₀ r = some u) :
    hasChild A₀ r = false ∧ D₀.prnt (.inl r) = .inl u ∧ A₁.ctrl u ≠ none := by
  cases hc : hasChild A₀ r with
  | true => rw [readOff_true hc] at h; exact nomatch h
  | false =>
      rw [readOff_false hc] at h
      obtain ⟨hp, hu⟩ := nodeIn_some h
      exact ⟨rfl, hp, hu⟩

/-- **The read-off elisions are elisions.** -/
theorem readOff_elision (h : Hyp A₀ A₁ D₀ D₁ hat) : Elision A₀ A₁ (readOff A₀ A₁ D₀) := by
  intro r u e
  obtain ⟨hc, hp, hu⟩ := readOff_some e
  have hD : D₀.ctrl u ≠ none := D₀.closed (.inl r) u (fun _ h' => nomatch h') hp
  have h₀ : A₀.ctrl u = none := ctrl_none_of_node_snd h.d₀ hD
  refine ⟨barren_of_hasChild hc, h₀, ?_⟩
  cases e1 : A₁.ctrl u with
  | none => exact absurd e1 hu
  | some c =>
      exact ⟨c, rfl, D₀.atomic (.inl r) u c (fun _ h' => nomatch h') hp
        (PlaceRPO.Cand.D₀_ctrl_of_V₁ h h₀ e1)⟩

/-- **`m′₀ = k′₀`** for the read-off elisions: a root's parent in the bound
    lies outside the pair iff it is not elided and no shared place under
    it has a node parent in `A₁`. -/
theorem inM_iff_inK (h : Hyp A₀ A₁ D₀ D₁ hat) (η₁ : Fin m₁ → Option Nat) (r : Fin m₀) :
    InM A₀ A₁ D₀ D₁ (.inl r) = true ↔ InK A₀ A₁ (readOff A₀ A₁ D₀) η₁ (.inl r) := by
  change Outer D₀ A₁ (D₀.prnt (.inl r)) = true ↔ _
  constructor
  · intro ho
    refine ⟨?_, fun w u hs h₀ h₁ => ?_⟩
    · cases hc : hasChild A₀ r with
      | true => exact readOff_true hc
      | false =>
          rw [readOff_false hc]
          cases e : D₀.prnt (.inl r) with
          | inr _ => rfl
          | inl u =>
              rw [e] at ho
              show (match A₁.ctrl u with | some _ => some u | none => none) = none
              rw [(outer_inl.mp ho).2]
    · have pe := h.prnt_eq w
      rw [compPrnt_place D₀ A₀ hs.place₀, compPrnt_place D₁ A₁ hs.place₁, h₀, h₁] at pe
      change D₀.prnt (.inl r) = .inl u at pe
      rw [pe] at ho
      exact absurd (outer_inl.mp ho).2 (A₁.closed w u hs.place₁ h₁)
  · intro ⟨hη, hall⟩
    cases e : D₀.prnt (.inl r) with
    | inr _ => rfl
    | inl u =>
        have hD : D₀.ctrl u ≠ none := D₀.closed (.inl r) u (fun _ h' => nomatch h') e
        refine outer_inl.mpr ⟨hD, ?_⟩
        cases e1 : A₁.ctrl u with
        | none => rfl
        | some c =>
            exfalso
            cases hc : hasChild A₀ r with
            | false =>
                rw [readOff_false hc, e, nodeIn_of (ne_none_of_eq_some e1)] at hη
                exact nomatch hη
            | true =>
                obtain ⟨w, hw⟩ := (hasChild_iff A₀ r).mp hc
                have hpl := isPlace_of_root hw
                have hD₁u : D₁.ctrl u = none := ctrl_none_of_node_fst h.d₁ (ne_none_of_eq_some e1)
                have pe := h.prnt_eq w
                rw [compPrnt_place D₀ A₀ hpl, hw] at pe
                change D₀.prnt (.inl r) = compPrnt D₁ A₁ w at pe
                rw [e] at pe
                have hs : Shared A₀ A₁ w := by
                  intro v hv
                  cases hv
                  refine ⟨hpl v rfl, fun h1 => ?_⟩
                  rw [compPrnt_of_none D₁ A₁ h1] at pe
                  have hv₁ : D₁.ctrl v ≠ none :=
                    (BoundEq.mk h.d₀ h.d₁ h.ctrl_eq h.prnt_eq).d₁_node (hpl v rfl) h1
                  exact (D₁.closed (.inr v) u (fun x hx => by cases hx; exact hv₁) pe.symm) hD₁u
                rw [compPrnt_place D₁ A₁ hs.place₁] at pe
                cases e2 : A₁.prnt w with
                | inl u' =>
                    rw [e2] at pe
                    change (Sum.inl u : Nat ⊕ Fin p) = Sum.inl u' at pe
                    have e' : u = u' := Sum.inl.inj pe
                    subst e'
                    exact hall w u hs hw e2
                | inr r₁ =>
                    rw [e2] at pe
                    exact (D₁.closed (.inl r₁) u (fun _ h' => nomatch h') pe.symm) hD₁u

end ReadOff

section Main

variable {ℓ m₀ m₁ : Nat} {A₀ : PlG S ℓ m₀} {A₁ : PlG S ℓ m₁}

/-- **TR-580 Theorem 7.12 (⇒)**: every IPO is, up to an iso of its
    codomain, built by Construction 7.11. -/
theorem isIPO_cons {n : Nat} {C₀ : PlG S m₀ n} {C₁ : PlG S m₁ n}
    (hi : (PLG S).IsIPO A₀ A₁ C₀ C₁) :
    ∃ (η₀ : Fin m₀ → Option Nat) (η₁ : Fin m₁ → Option Nat) (k : Nat)
      (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin k)) (d : Data A₀ A₁ η₀ η₁ hat) (ι : PlG S k n),
      Iso ι ∧ (PLG S).Comp ι (cons d).1 C₀ ∧ (PLG S).Comp ι (cons d).2 C₁ := by
  have hb : (PLG S).IsBound A₀ A₁ C₀ C₁ := by
    obtain ⟨hb, _⟩ := hi
    exact hb
  obtain ⟨k, hat, h⟩ := hyp_of_bound hb
  have d : Data A₀ A₁ (readOff A₀ A₁ C₀) (readOff A₁ A₀ C₁) hat := {
    con := consistent_of_bound hb
    el₀ := readOff_elision h
    el₁ := readOff_elision h.swap
    hat_some := fun x => by
      rw [h.hat_some x]
      cases x with
      | inl r => exact inM_iff_inK h (readOff A₁ A₀ C₁) r
      | inr r => exact inM_iff_inK h.swap (readOff A₀ A₁ C₀) r
    hat_gen := h.hat_gen
    hat_ker := h.hat_ker
    hat_surj := h.hat_surj }
  have e₀ : leg h = consLeg d := leg_eq_cons h d (fun _ _ e => (readOff_some e).2.1)
  have e₁ : leg h.swap = consLeg d.swap :=
    leg_eq_cons h.swap d.swap (fun _ _ e => (readOff_some e).2.1)
  obtain ⟨j, hj₁, hj₂⟩ := iso_of_rpo_ipo (cand h) (cand_rpo h) hi
  refine ⟨_, _, k, hat, d, top h, ⟨j, hj₁, hj₂⟩, ?_, ?_⟩
  · show (PLG S).Comp (top h) (consLeg d) C₀
    rw [← e₀]
    exact top_leg h
  · show (PLG S).Comp (top h) (consLeg d.swap) C₁
    rw [← e₁]
    exact (cand h).c₁

/-- **TR-580 Theorem 7.12 (characterising IPOs for place graphs)**: a pair
    `Cᵢ : mᵢ → n` is an IPO for `Aᵢ : ℓ → mᵢ` iff it is generated, up to an
    iso of `n`, by Construction 7.11. -/
theorem plg_ipo_iff {n : Nat} {C₀ : PlG S m₀ n} {C₁ : PlG S m₁ n} :
    (PLG S).IsIPO A₀ A₁ C₀ C₁ ↔
      ∃ (η₀ : Fin m₀ → Option Nat) (η₁ : Fin m₁ → Option Nat) (k : Nat)
        (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin k)) (d : Data A₀ A₁ η₀ η₁ hat) (ι : PlG S k n),
        Iso ι ∧ (PLG S).Comp ι (cons d).1 C₀ ∧ (PLG S).Comp ι (cons d).2 C₁ := by
  refine ⟨isIPO_cons, ?_⟩
  intro ⟨η₀, η₁, k, hat, d, ι, hι, c₀, c₁⟩
  obtain ⟨σ, τ, h₁, h₂, rfl⟩ := iso_eq_ofFun hι
  have d' := d.renum σ τ h₁ h₂
  have e₀ := (PLG S).comp_fun c₀ (comp_ofFun_cons d d' σ (fun _ => rfl))
  have e₁ := (PLG S).comp_fun c₁ (comp_ofFun_cons d.swap d'.swap σ (fun _ => rfl))
  subst e₀ e₁
  exact cons_isIPO d'

/-- **Consistency suffices for an IPO**: Construction 7.11 with no elision
    (TR-580, before Construction 7.11, notes that this also shows
    consistency to be sufficient for a bound, every IPO being a bound). -/
theorem ipo_of_consistent (con : Consistent A₀ A₁) :
    ∃ (n : Nat) (C₀ : PlG S m₀ n) (C₁ : PlG S m₁ n), (PLG S).IsIPO A₀ A₁ C₀ C₁ := by
  obtain ⟨n, hat, d⟩ := data_exists (η₀ := fun _ => none) (η₁ := fun _ => none) con
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
  exact ⟨n, _, _, cons_isIPO d⟩

/-- **A pair has a bound iff it is consistent** (Prop 7.10 and its converse). -/
theorem bound_iff_consistent :
    (∃ (p : Nat) (D₀ : PlG S m₀ p) (D₁ : PlG S m₁ p), (PLG S).IsBound A₀ A₁ D₀ D₁) ↔
      Consistent A₀ A₁ := by
  constructor
  · intro ⟨_, _, _, hD⟩
    exact consistent_of_bound hD
  · intro con
    obtain ⟨n, C₀, C₁, hb, _⟩ := ipo_of_consistent con
    exact ⟨n, C₀, C₁, hb⟩

/-- A root that is not barren is not elided. -/
theorem Data.eta_none_of_not_barren {n : Nat} {η₀ : Fin m₀ → Option Nat}
    {η₁ : Fin m₁ → Option Nat} {hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n)}
    (d : Data A₀ A₁ η₀ η₁ hat) {r : Fin m₀} (hb : ¬ Barren A₀ r) : η₀ r = none := by
  cases e : η₀ r with
  | none => rfl
  | some u => exact absurd (d.barren e) hb

/-- **Epi pairs have one IPO, up to iso** (TR-580, after Construction 7.11:
    the IPO is unique when `ℓᵢ = ∅` is forced, for instance when the `Aᵢ`
    have no barren roots): if neither `A₀` nor `A₁` has a barren root, any two
    IPOs for `(A₀, A₁)` differ by an iso. -/
theorem epi_ipo_unique (e₀ : ∀ r, ¬ Barren A₀ r) (e₁ : ∀ r, ¬ Barren A₁ r)
    {n n' : Nat} {C₀ : PlG S m₀ n} {C₁ : PlG S m₁ n} {C₀' : PlG S m₀ n'} {C₁' : PlG S m₁ n'}
    (h : (PLG S).IsIPO A₀ A₁ C₀ C₁) (h' : (PLG S).IsIPO A₀ A₁ C₀' C₁') :
    ∃ ι : PlG S n n', Iso ι ∧ (PLG S).Comp ι C₀ C₀' ∧ (PLG S).Comp ι C₁ C₁' := by
  have norm : ∀ {n : Nat} {C₀ : PlG S m₀ n} {C₁ : PlG S m₁ n}, (PLG S).IsIPO A₀ A₁ C₀ C₁ →
      ∃ (hat : Fin m₀ ⊕ Fin m₁ → Option (Fin n))
        (d : Data A₀ A₁ (fun _ => none) (fun _ => none) hat),
        C₀ = consLeg d ∧ C₁ = consLeg d.swap := by
    intro n C₀ C₁ hi
    obtain ⟨η₀, η₁, k, hat, d, ι, hι, c₀, c₁⟩ := isIPO_cons hi
    obtain ⟨σ, τ, h₁, h₂, rfl⟩ := iso_eq_ofFun hι
    have hη₀ : η₀ = fun _ => none := funext fun r => d.eta_none_of_not_barren (e₀ r)
    have hη₁ : η₁ = fun _ => none := funext fun r => d.swap.eta_none_of_not_barren (e₁ r)
    subst hη₀ hη₁
    have d' := d.renum σ τ h₁ h₂
    exact ⟨_, d', (PLG S).comp_fun c₀ (comp_ofFun_cons d d' σ (fun _ => rfl)),
      (PLG S).comp_fun c₁ (comp_ofFun_cons d.swap d'.swap σ (fun _ => rfl))⟩
  obtain ⟨hat, d, rfl, rfl⟩ := norm h
  obtain ⟨hat', d', rfl, rfl⟩ := norm h'
  obtain ⟨σ, τ, h₁, h₂, he⟩ := transfer d d'
  exact ⟨ofFun σ, iso_ofFun σ τ h₁ h₂, comp_ofFun_cons d d' σ he,
    comp_ofFun_cons d.swap d'.swap σ (fun x => he x.swap)⟩

end Main

end PlaceIPO

end Bigraph.Concrete

