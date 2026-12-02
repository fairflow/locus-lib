/-
  **Transitions induced by a quotient functor** (TR-580 Defs 3.5, 3.6, 5.2,
  5.6 and Theorem 5.7).

  A static congruence `≡` including support equivalence (Defs 3.5, 3.6) has
  a quotient `´A/≡`, a category: its arrows are the classes `[f]≡`, and
  `[g]≡ ∘ [f]≡ = [g ∘ f]≡`, always defined because a representative can be
  translated away from any other.  The quotient functor `[·]≡` induces
  transitions on the quotient (Def 5.6): `[a] —[L]▷_λ [a']` whenever
  `a —L▷_λ a'`.  Theorem 5.7 says that when `≡` respects the standard
  transitions (Def 5.2), the quotient functor reflects and preserves
  bisimilarity, so bisimilarity in the quotient is a congruence whenever it
  is one upstairs (Theorem 5.5); and support equivalence is such a `≡`.

  Departures from TR-580, stated here.  (1) Theorem 5.7 is stated for a full
  WRS functor `F` that is the identity on objects; it is formalised here for
  the quotient functor `[·]≡` of a static congruence including `≏`, the case
  Def 3.6 sets up and part (3) of the theorem uses.  (2) Composition in the
  quotient is a relation `QComp`, proved total (`qcomp_total`) and functional
  (`qcomp_fun`), rather than a function: a function would have to choose a
  translated representative.  (3) Bisimulation in the quotient (Def 5.3 in a
  category) carries no definedness side condition, since every composite is
  defined there.
-/
import Bigraph.Concrete.Wide

set_option autoImplicit false

namespace Bigraph.Concrete

universe u v

namespace WRS

variable (W : WRS.{u, v})

/-- **A static congruence including support equivalence** (TR-580 Defs 3.5, 3.6). -/
structure StaticCong where
  /-- `f ≡ g`. -/
  r : {a b : W.Obj} → W.Hom a b → W.Hom a b → Prop
  /-- `≡` is reflexive. -/
  refl : ∀ {a b : W.Obj} (f : W.Hom a b), r f f
  /-- `≡` is symmetric. -/
  symm : ∀ {a b : W.Obj} {f g : W.Hom a b}, r f g → r g f
  /-- `≡` is transitive. -/
  trans : ∀ {a b : W.Obj} {f g h : W.Hom a b}, r f g → r g h → r f h
  /-- `≏ ⊆ ≡` (Def 3.6). -/
  supp : ∀ {a b : W.Obj} {f g : W.Hom a b}, W.SuppEquiv f g → r f g
  /-- `≡` is preserved by composition, whenever both composites are defined (Def 3.5). -/
  comp : ∀ {a b c : W.Obj} {g g' : W.Hom b c} {f f' : W.Hom a b} {h h' : W.Hom a c},
    r g g' → r f f' → W.Comp g f h → W.Comp g' f' h' → r h h'

/-- `L` labels some transition. -/
def IsLabel {I J : W.Obj} (L : W.Hom I J) : Prop :=
  ∃ (a : W.Hom W.origin I) (loc : Fin (W.width J) → Prop) (a' : W.Hom W.origin J),
    W.Trans a L loc a'

/-- **`≡` respects the standard transitions** (TR-580 Def 5.2): `M` ranges over labels. -/
def Respects (E : W.StaticCong) : Prop :=
  ∀ {I J : W.Obj} {a b : W.Hom W.origin I} {L M : W.Hom I J} {loc : Fin (W.width J) → Prop}
    {a' : W.Hom W.origin J}, W.Trans a L loc a' → E.r a b → E.r L M → W.IsLabel M →
      (∃ x, W.Comp M b x) → ∃ b', W.Trans b M loc b' ∧ E.r a' b'

/-- The congruence `≡` on the homset `I → J`, as a setoid. -/
def setoid (E : W.StaticCong) (I J : W.Obj) : Setoid (W.Hom I J) :=
  ⟨fun f g => E.r f g, ⟨fun f => E.refl f, fun h => E.symm h, fun h₁ h₂ => E.trans h₁ h₂⟩⟩

/-- **A homset of the quotient category** `´A/≡` (TR-580 Def 3.6): the classes
    `[f]≡` of arrows `f : I → J`. -/
def Q (E : W.StaticCong) (I J : W.Obj) : Type v := Quotient (W.setoid E I J)

/-- **The quotient functor** on arrows, `f ↦ [f]≡`. -/
def cls (E : W.StaticCong) {I J : W.Obj} (f : W.Hom I J) : W.Q E I J :=
  Quotient.mk (W.setoid E I J) f

/-- **Composition in the quotient** (TR-580 Def 3.6): `G ∘ F = H` when
    `g ∘ f = h` for some representatives. -/
def QComp (E : W.StaticCong) {a b c : W.Obj} (G : W.Q E b c) (F : W.Q E a b)
    (H : W.Q E a c) : Prop :=
  ∃ (g : W.Hom b c) (f : W.Hom a b) (h : W.Hom a c),
    W.cls E g = G ∧ W.cls E f = F ∧ W.cls E h = H ∧ W.Comp g f h

/-- **The transitions induced by the quotient functor** (TR-580 Def 5.6):
    `[a] —[L]▷_λ [a']` whenever `a —L▷_λ a'`. -/
def QTrans (E : W.StaticCong) {I J : W.Obj} (p : W.Q E W.origin I) (M : W.Q E I J)
    (loc : Fin (W.width J) → Prop) (p' : W.Q E W.origin J) : Prop :=
  ∃ (a : W.Hom W.origin I) (L : W.Hom I J) (a' : W.Hom W.origin J),
    W.cls E a = p ∧ W.cls E L = M ∧ W.cls E a' = p' ∧ W.Trans a L loc a'

/-- **A bisimulation in the quotient** (TR-580 Def 5.3, in a category, so with
    no definedness side condition): symmetric, and every induced transition is
    matched at the same label and location. -/
def QIsBisim (E : W.StaticCong)
    (S : {I : W.Obj} → W.Q E W.origin I → W.Q E W.origin I → Prop) : Prop :=
  (∀ {I : W.Obj} (p q : W.Q E W.origin I), S p q → S q p) ∧
  ∀ {I J : W.Obj} (p q : W.Q E W.origin I) (M : W.Q E I J) (loc : Fin (W.width J) → Prop)
    (p' : W.Q E W.origin J), S p q → W.QTrans E p M loc p' →
      ∃ q', W.QTrans E q M loc q' ∧ S p' q'

/-- **Bisimilarity in the quotient**. -/
def QBisim (E : W.StaticCong) {I : W.Obj} (p q : W.Q E W.origin I) : Prop :=
  ∃ S : {I : W.Obj} → W.Q E W.origin I → W.Q E W.origin I → Prop, W.QIsBisim E S ∧ S p q

/-! ### Classes -/

/-- Congruent arrows have the same class. -/
theorem cls_eq (E : W.StaticCong) {I J : W.Obj} {f g : W.Hom I J} (h : E.r f g) :
    W.cls E f = W.cls E g :=
  Quotient.sound h

/-- Arrows with the same class are congruent. -/
theorem r_of_cls_eq (E : W.StaticCong) {I J : W.Obj} {f g : W.Hom I J}
    (h : W.cls E f = W.cls E g) : E.r f g :=
  Quotient.exact h

/-- Every class has a representative: the quotient functor is full. -/
theorem cls_surj (E : W.StaticCong) {I J : W.Obj} (F : W.Q E I J) : ∃ f, W.cls E f = F :=
  Quotient.exists_rep F

/-- The quotient is a category: composites always exist… -/
theorem qcomp_total (E : W.StaticCong) {a b c : W.Obj} (G : W.Q E b c) (F : W.Q E a b) :
    ∃ H, W.QComp E G F H := by
  obtain ⟨g, rfl⟩ := W.cls_surj E G
  obtain ⟨f, rfl⟩ := W.cls_surj E F
  obtain ⟨N, hN⟩ := W.supp_bound f
  obtain ⟨g', hgg', hfar⟩ := exists_far g N
  obtain ⟨h, hh⟩ := comp_far hfar hN
  exact ⟨W.cls E h, g', f, h, (W.cls_eq E (E.supp hgg')).symm, rfl, rfl, hh⟩

/-- …and are unique. -/
theorem qcomp_fun (E : W.StaticCong) {a b c : W.Obj} {G : W.Q E b c} {F : W.Q E a b}
    {H H' : W.Q E a c} : W.QComp E G F H → W.QComp E G F H' → H = H' := by
  rintro ⟨g, f, h, rfl, rfl, rfl, hc⟩ ⟨g', f', h', hg, hf, rfl, hc'⟩
  exact W.cls_eq E (E.comp (W.r_of_cls_eq E hg.symm) (W.r_of_cls_eq E hf.symm) hc hc')

/-! ### Theorem 5.7 -/

/-- **The matching step of Theorem 5.7 (1) (⇒)**: if `a ∼ b`, an induced
    transition `[a] —M▷_λ p'` is matched by `[b] —M▷_λ [b']` with
    `p' = [a']` and `a' ∼ b'`. -/
theorem transfer_step (E : W.StaticCong) (hE : W.Respects E) {I J : W.Obj}
    (a b : W.Hom W.origin I) (M : W.Q E I J) (loc : Fin (W.width J) → Prop)
    (p' : W.Q E W.origin J) (hab : W.Bisim a b) (htr : W.QTrans E (W.cls E a) M loc p') :
    ∃ b', W.QTrans E (W.cls E b) M loc (W.cls E b') ∧ ∃ a', W.cls E a' = p' ∧ W.Bisim a' b' := by
  obtain ⟨a₁, L₁, a₁', ha₁, rfl, rfl, htr₁⟩ := htr
  -- translate the label `L₁` away from `a`, `b` and `a₁`
  obtain ⟨Na, hNa⟩ := W.supp_bound a
  obtain ⟨Nb, hNb⟩ := W.supp_bound b
  obtain ⟨N₁, hN₁⟩ := W.supp_bound a₁
  obtain ⟨L, hL₁L, hfar⟩ := exists_far L₁ (Na + Nb + N₁)
  have hLa : ∃ x, W.Comp L a x := comp_far hfar fun v hv =>
    Nat.lt_of_lt_of_le (hNa v hv) (Nat.le_trans (Nat.le_add_right Na Nb) (Nat.le_add_right _ N₁))
  have hLb : ∃ x, W.Comp L b x := comp_far hfar fun v hv =>
    Nat.lt_of_lt_of_le (hNb v hv) (Nat.le_trans (Nat.le_add_left Nb Na) (Nat.le_add_right _ N₁))
  have hLa₁ : ∃ x, W.Comp L a₁ x := comp_far hfar fun v hv =>
    Nat.lt_of_lt_of_le (hN₁ v hv) (Nat.le_add_left N₁ (Na + Nb))
  -- `L` is a label (Prop 5.4), so `≡` moves the transition from `a₁` to `a`
  obtain ⟨a₂, htr₂, -⟩ := trans_respects htr₁ (SPreCat.SuppEquiv.refl a₁) hL₁L hLa₁
  obtain ⟨a', htra, ha'⟩ :=
    hE htr₁ (W.r_of_cls_eq E ha₁) (E.supp hL₁L) ⟨a₁, loc, a₂, htr₂⟩ hLa
  -- `a ∼ b` matches it
  obtain ⟨S, hS, hSab⟩ := hab
  obtain ⟨b', htrb, hSa'b'⟩ := hS.2 a b L loc a' hSab htra hLb
  exact ⟨b', ⟨b, L, b', rfl, (W.cls_eq E (E.supp hL₁L)).symm, rfl, htrb⟩, a',
    (W.cls_eq E ha').symm, S, hS, hSa'b'⟩

/-- **Theorem 5.7 (1) (⇒)**: the quotient functor preserves bisimilarity. -/
theorem transfer_mp (E : W.StaticCong) (hE : W.Respects E) {I : W.Obj}
    {a b : W.Hom W.origin I} (h : W.Bisim a b) : W.QBisim E (W.cls E a) (W.cls E b) := by
  refine ⟨fun {I} (p q : W.Q E W.origin I) =>
      ∃ (a b : W.Hom W.origin I), W.cls E a = p ∧ W.cls E b = q ∧ W.Bisim a b,
    ⟨?_, ?_⟩, a, b, rfl, rfl, h⟩
  · rintro I p q ⟨a, b, rfl, rfl, h⟩
    exact ⟨b, a, rfl, rfl, h.symm⟩
  · rintro I J p q M loc p' ⟨a, b, rfl, rfl, h⟩ htr
    obtain ⟨b', htrb, a', rfl, h'⟩ := W.transfer_step E hE a b M loc p' h htr
    exact ⟨W.cls E b', htrb, a', b', rfl, rfl, h'⟩

/-- **Theorem 5.7 (1) (⇐)**: the quotient functor reflects bisimilarity. -/
theorem transfer_mpr (E : W.StaticCong) (hE : W.Respects E) {I : W.Obj}
    {a b : W.Hom W.origin I} (h : W.QBisim E (W.cls E a) (W.cls E b)) : W.Bisim a b := by
  refine ⟨fun {I} (a b : W.Hom W.origin I) => W.QBisim E (W.cls E a) (W.cls E b),
    ⟨?_, ?_⟩, h⟩
  · rintro I a b ⟨S, hS, hab⟩
    exact ⟨S, hS, hS.1 _ _ hab⟩
  · rintro I J a b L loc a' ⟨S, hS, hab⟩ htr hLb
    -- the quotient answers `[a] —[L]▷_λ [a']` with some `b₁ —L₁▷_λ b₁'`, `b₁ ≡ b`, `L₁ ≡ L`
    obtain ⟨q', ⟨b₁, L₁, b₁', hb₁, hL₁, rfl, htr₁⟩, hS'⟩ :=
      hS.2 _ _ (W.cls E L) loc (W.cls E a') hab ⟨a, L, a', rfl, rfl, rfl, htr⟩
    -- `≡` respects the transitions, and `L` is a label
    obtain ⟨b', htrb, hb'⟩ :=
      hE htr₁ (W.r_of_cls_eq E hb₁) (W.r_of_cls_eq E hL₁) ⟨a, loc, a', htr⟩ hLb
    refine ⟨b', htrb, S, hS, ?_⟩
    rw [← W.cls_eq E hb']
    exact hS'

/-- **Theorem 5.7 (1)**: `a ∼ b` iff `[a]≡ ∼ [b]≡`. -/
theorem transfer (E : W.StaticCong) (hE : W.Respects E) {I : W.Obj} (a b : W.Hom W.origin I) :
    W.Bisim a b ↔ W.QBisim E (W.cls E a) (W.cls E b) :=
  ⟨W.transfer_mp E hE, W.transfer_mpr E hE⟩

/-- **Theorem 5.7 (2)**, with Theorem 5.5: bisimilarity is a congruence in the quotient. -/
theorem transfer_congr (E : W.StaticCong) (hE : W.Respects E) (hR : W.HasRPOs) {I J : W.Obj}
    {p q : W.Q E W.origin I} (G : W.Q E I J) {x y : W.Q E W.origin J}
    (h : W.QBisim E p q) (hx : W.QComp E G p x) (hy : W.QComp E G q y) : W.QBisim E x y := by
  obtain ⟨g, a, x₀, rfl, rfl, rfl, hx₀⟩ := hx
  obtain ⟨g', b, y₀, hg', rfl, rfl, hy₀⟩ := hy
  -- representatives: `a ∼ b` by (1) (⇐)
  have hab : W.Bisim a b := W.transfer_mpr E hE h
  -- a common context `C ≏ g`, translated away from both agents
  obtain ⟨Na, hNa⟩ := W.supp_bound a
  obtain ⟨Nb, hNb⟩ := W.supp_bound b
  obtain ⟨C, hgC, hfar⟩ := exists_far g (Na + Nb)
  obtain ⟨x₁, hx₁⟩ := comp_far hfar fun v hv =>
    Nat.lt_of_lt_of_le (hNa v hv) (Nat.le_add_right Na Nb)
  obtain ⟨y₁, hy₁⟩ := comp_far hfar fun v hv =>
    Nat.lt_of_lt_of_le (hNb v hv) (Nat.le_add_left Nb Na)
  -- Theorem 5.5, then (1) (⇒)
  have hxy : W.Bisim x₁ y₁ := bisim_congr hR C hab hx₁ hy₁
  have ex : W.cls E x₁ = W.cls E x₀ :=
    W.cls_eq E (E.comp (E.symm (E.supp hgC)) (E.refl a) hx₁ hx₀)
  have ey : W.cls E y₁ = W.cls E y₀ :=
    W.cls_eq E (E.comp (E.trans (E.symm (E.supp hgC)) (W.r_of_cls_eq E hg'.symm))
      (E.refl b) hy₁ hy₀)
  rw [← ex, ← ey]
  exact W.transfer_mp E hE hxy

/-! ### Support equivalence -/

/-- **Support equivalence is preserved by composition**: if `g ≏ g'`,
    `f ≏ f'` and both `g ∘ f`, `g' ∘ f'` are defined, then
    `g ∘ f ≏ g' ∘ f'`. -/
theorem suppEquiv_comp {a b c : W.Obj} {g g' : W.Hom b c} {f f' : W.Hom a b}
    {h h' : W.Hom a c} (hg : W.SuppEquiv g g') (hf : W.SuppEquiv f f') (hc : W.Comp g f h)
    (hc' : W.Comp g' f' h') : W.SuppEquiv h h' := by
  obtain ⟨σ, rfl⟩ := hg
  obtain ⟨π, rfl⟩ := hf
  obtain ⟨τ, hτf, hτg⟩ := exists_common_tr π σ ⟨h, hc⟩ ⟨h', hc'⟩
  have hτ := W.tr_comp τ hc
  rw [hτf, hτg] at hτ
  exact ⟨τ, W.comp_fun hτ hc'⟩

/-- **Support equivalence as a static congruence** (TR-580 Theorem 5.7 (3)). -/
def suppCong : W.StaticCong where
  r f g := W.SuppEquiv f g
  refl f := SPreCat.SuppEquiv.refl f
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂
  supp h := h
  comp hg hf hc hc' := W.suppEquiv_comp hg hf hc hc'

/-- **Theorem 5.7 (3)**: support equivalence respects the standard transitions
    (Prop 5.4). -/
theorem suppCong_respects : W.Respects W.suppCong := by
  intro I J a b L M loc a' htr hab hLM _ hM
  exact trans_respects htr hab hLM hM

end WRS

end Bigraph.Concrete

