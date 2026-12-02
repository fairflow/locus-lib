/-
  **Theorem 5.7 through a faithful representation of the quotient**
  (TR-580 Defs 3.6, 5.6, Theorem 5.7).

  `Transfer.lean` proves Theorem 5.7 for the quotient `´A/≡` built as a
  Lean quotient.  An existing model of the quotient, such as the library's
  abstract bigraphs, is a single type `T` of arrows of every interface, with
  a partial composition.  A *faithful representation* of `´A/≡` in `T` maps
  arrows into `T` so that two arrows of one homset have the same image iff
  they are congruent, the image determines the homset, composites go to
  composites, and anything composable with an image is itself an image.

  On `T` the induced transitions (Def 5.6) are `F a —F L▷_λ F a'` for every
  `a —L▷_λ a'`, and a bisimulation relates images of agents of one
  interface (Def 5.3; no definedness side condition, `T` being a model of a
  category).  Theorem 5.7 then holds in `T`: `a ∼ b` iff `F a ∼ F b`, and
  bisimilarity in `T` is a congruence when the WRS has RPOs.  The proofs
  follow `Transfer.lean`.
-/
import Bigraph.Concrete.Transfer

set_option autoImplicit false

namespace Bigraph.Concrete

universe u v w

namespace WRS

variable (W : WRS.{u, v})

/-- **A faithful representation of `´A/≡`** in a type `T` with a partial
    composition. -/
structure Rep (E : W.StaticCong) (T : Type w) where
  /-- The map on arrows. -/
  F : {I J : W.Obj} → W.Hom I J → T
  /-- Two arrows of one homset have the same image iff they are congruent. -/
  ker : ∀ {I J : W.Obj} (f g : W.Hom I J), F f = F g ↔ E.r f g
  /-- An image determines its homset. -/
  obj : ∀ {I J I' J' : W.Obj} (f : W.Hom I J) (g : W.Hom I' J'), F f = F g → I = I' ∧ J = J'
  /-- The composition of `T`, where defined. -/
  comp : T → T → Option T
  /-- Composites go to composites. -/
  comp_F : ∀ {a b c : W.Obj} {g : W.Hom b c} {f : W.Hom a b} {h : W.Hom a c},
    W.Comp g f h → comp (F g) (F f) = some (F h)
  /-- Anything composable with an image is an image. -/
  comp_inv : ∀ {a b : W.Obj} (f : W.Hom a b) (G X : T), comp G (F f) = some X →
    ∃ (c : W.Obj) (g : W.Hom b c), F g = G

variable {W} {E : W.StaticCong} {T : Type w}

/-- **The transitions induced on `T`** (TR-580 Def 5.6): `F a —F L▷_λ F a'`
    whenever `a —L▷_λ a'`; the outer face `J` of the label is recorded, as the
    location is a set of its roots. -/
def RTrans (ρ : W.Rep E T) (p M : T) (J : W.Obj) (loc : Fin (W.width J) → Prop) (p' : T) :
    Prop :=
  ∃ (I : W.Obj) (a : W.Hom W.origin I) (L : W.Hom I J) (a' : W.Hom W.origin J),
    ρ.F a = p ∧ ρ.F L = M ∧ ρ.F a' = p' ∧ W.Trans a L loc a'

/-- **A bisimulation on `T`** (TR-580 Def 5.3): it relates images of agents
    of one interface, is symmetric, and every induced transition is matched
    at the same label and location. -/
def RIsBisim (ρ : W.Rep E T) (S : T → T → Prop) : Prop :=
  (∀ p q, S p q → ∃ (I : W.Obj) (a b : W.Hom W.origin I), ρ.F a = p ∧ ρ.F b = q) ∧
  (∀ p q, S p q → S q p) ∧
  ∀ p q M (J : W.Obj) (loc : Fin (W.width J) → Prop) p', S p q → RTrans ρ p M J loc p' →
    ∃ q', RTrans ρ q M J loc q' ∧ S p' q'

/-- **Bisimilarity on `T`**. -/
def RBisim (ρ : W.Rep E T) (p q : T) : Prop := ∃ S, RIsBisim ρ S ∧ S p q

/-- Congruent arrows have the same image. -/
theorem Rep.F_eq (ρ : W.Rep E T) {I J : W.Obj} {f g : W.Hom I J} (h : E.r f g) : ρ.F f = ρ.F g :=
  (ρ.ker f g).mpr h

/-- **Theorem 5.7 (1) (⇒) on `T`**: `F` preserves bisimilarity. -/
theorem rep_transfer_mp (ρ : W.Rep E T) (hE : W.Respects E) {I : W.Obj}
    {a b : W.Hom W.origin I} (h : W.Bisim a b) : RBisim ρ (ρ.F a) (ρ.F b) := by
  refine ⟨fun p q => ∃ (I : W.Obj) (a b : W.Hom W.origin I),
      ρ.F a = p ∧ ρ.F b = q ∧ W.Bisim a b, ⟨?_, ?_, ?_⟩, I, a, b, rfl, rfl, h⟩
  · rintro p q ⟨I, a, b, rfl, rfl, _⟩
    exact ⟨I, a, b, rfl, rfl⟩
  · rintro p q ⟨I, a, b, rfl, rfl, h⟩
    exact ⟨I, b, a, rfl, rfl, h.symm⟩
  · rintro p q M J loc p' ⟨I, a, b, rfl, rfl, hab⟩ ⟨I₁, a₁, L₁, a₁', ha₁, rfl, rfl, htr₁⟩
    obtain ⟨-, hI⟩ := ρ.obj a₁ a ha₁
    subst hI
    have ra₁ : E.r a₁ a := (ρ.ker a₁ a).mp ha₁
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
    obtain ⟨a₂, htr₂, -⟩ := trans_respects htr₁ (SPreCat.SuppEquiv.refl a₁) hL₁L hLa₁
    obtain ⟨a', htra, ha'⟩ := hE htr₁ ra₁ (E.supp hL₁L) ⟨a₁, loc, a₂, htr₂⟩ hLa
    obtain ⟨S, hS, hSab⟩ := hab
    obtain ⟨b', htrb, hSa'b'⟩ := hS.2 a b L loc a' hSab htra hLb
    refine ⟨ρ.F b', ⟨I₁, b, L, b', rfl, (ρ.F_eq (E.supp hL₁L)).symm, rfl, htrb⟩,
      J, a', b', (ρ.F_eq ha').symm, rfl, S, hS, hSa'b'⟩

/-- **Theorem 5.7 (1) (⇐) on `T`**: `F` reflects bisimilarity. -/
theorem rep_transfer_mpr (ρ : W.Rep E T) (hE : W.Respects E) {I : W.Obj}
    {a b : W.Hom W.origin I} (h : RBisim ρ (ρ.F a) (ρ.F b)) : W.Bisim a b := by
  refine ⟨fun {I} (a b : W.Hom W.origin I) => RBisim ρ (ρ.F a) (ρ.F b), ⟨?_, ?_⟩, h⟩
  · rintro I a b ⟨S, hS, hab⟩
    exact ⟨S, hS, hS.2.1 _ _ hab⟩
  · rintro I J a b L loc a' ⟨S, hS, hab⟩ htr hLb
    obtain ⟨q', ⟨I₁, b₁, L₁, b₁', hb₁, hL₁, rfl, htr₁⟩, hS'⟩ :=
      hS.2.2 _ _ (ρ.F L) J loc (ρ.F a') hab ⟨I, a, L, a', rfl, rfl, rfl, htr⟩
    obtain ⟨-, hI⟩ := ρ.obj b₁ b hb₁
    subst hI
    obtain ⟨b', htrb, hb'⟩ :=
      hE htr₁ ((ρ.ker b₁ b).mp hb₁) ((ρ.ker L₁ L).mp hL₁) ⟨a, loc, a', htr⟩ hLb
    refine ⟨b', htrb, S, hS, ?_⟩
    rw [← ρ.F_eq hb']
    exact hS'

/-- **Theorem 5.7 (1) on `T`**: `a ∼ b` iff `F a ∼ F b`. -/
theorem rep_transfer (ρ : W.Rep E T) (hE : W.Respects E) {I : W.Obj}
    (a b : W.Hom W.origin I) : W.Bisim a b ↔ RBisim ρ (ρ.F a) (ρ.F b) :=
  ⟨rep_transfer_mp ρ hE, rep_transfer_mpr ρ hE⟩

/-- **Theorem 5.7 (2) on `T`**, with Theorem 5.5: bisimilarity on `T` is a
    congruence. -/
theorem rep_congr (ρ : W.Rep E T) (hE : W.Respects E) (hR : W.HasRPOs) {p q G x y : T}
    (h : RBisim ρ p q) (hx : ρ.comp G p = some x) (hy : ρ.comp G q = some y) : RBisim ρ x y := by
  obtain ⟨S, hS, hpq⟩ := h
  obtain ⟨I, a, b, rfl, rfl⟩ := hS.1 _ _ hpq
  have hab : W.Bisim a b := rep_transfer_mpr ρ hE ⟨S, hS, hpq⟩
  obtain ⟨c, g, rfl⟩ := ρ.comp_inv a G x hx
  -- a common context `C ≏ g`, translated away from both agents
  obtain ⟨Na, hNa⟩ := W.supp_bound a
  obtain ⟨Nb, hNb⟩ := W.supp_bound b
  obtain ⟨C, hgC, hfar⟩ := exists_far g (Na + Nb)
  obtain ⟨x₁, hx₁⟩ := comp_far hfar fun v hv =>
    Nat.lt_of_lt_of_le (hNa v hv) (Nat.le_add_right Na Nb)
  obtain ⟨y₁, hy₁⟩ := comp_far hfar fun v hv =>
    Nat.lt_of_lt_of_le (hNb v hv) (Nat.le_add_left Nb Na)
  have hgC' : ρ.F g = ρ.F C := ρ.F_eq (E.supp hgC)
  have ex : x = ρ.F x₁ := by
    rw [hgC', ρ.comp_F hx₁] at hx; exact (Option.some.inj hx).symm
  have ey : y = ρ.F y₁ := by
    rw [hgC', ρ.comp_F hy₁] at hy; exact (Option.some.inj hy).symm
  rw [ex, ey]
  exact rep_transfer_mp ρ hE (bisim_congr hR C hab hx₁ hy₁)

end WRS

end Bigraph.Concrete

