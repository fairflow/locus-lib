/-
  **RPOs and IPOs in a precategory** (TR-580 Prop 3.10 (2) and (4)).  The
  same three facts `Bigraph/Reactive.lean` proves for a category
  (Leifer–Milner Props 1–2),
  here for a precategory, whose composites need not be defined: every
  equation between composites below asserts that they are defined.  TR-580
  gives no proof, remarking that the proofs for categories adapt routinely;
  these follow Leifer's ([Lei01, Props 2.7, 2.9]).

  The adaptation: every re-bracketing of a threefold composite is an
  application of `assoc` (`comp_assoc_left`, `comp_assoc_right` and their
  `_exists` forms, which also yield the DEFINEDNESS of the re-bracketed
  inner composite), and every equality of two composites is `comp_fun`.
-/
import Bigraph.Concrete.PreCat

set_option autoImplicit false

namespace Bigraph.Concrete

namespace PreCat

universe u v

variable {𝒞 : PreCat.{u, v}}

/-! ## Re-bracketing threefold composites -/

/-- If `h ∘ (g ∘ f)` is defined, so are `h ∘ g` and `(h ∘ g) ∘ f`, with the
    same value. -/
theorem comp_assoc_left_exists {a b c d : 𝒞.Obj} {f : 𝒞.Hom a b} {g : 𝒞.Hom b c}
    {h : 𝒞.Hom c d} {gf : 𝒞.Hom a c} {x : 𝒞.Hom a d}
    (hgf : 𝒞.Comp g f gf) (hx : 𝒞.Comp h gf x) : ∃ hg, 𝒞.Comp h g hg ∧ 𝒞.Comp hg f x :=
  (𝒞.assoc f g h x).mp ⟨gf, hgf, hx⟩

/-- If `(h ∘ g) ∘ f` is defined, so are `g ∘ f` and `h ∘ (g ∘ f)`, with the
    same value. -/
theorem comp_assoc_right_exists {a b c d : 𝒞.Obj} {f : 𝒞.Hom a b} {g : 𝒞.Hom b c}
    {h : 𝒞.Hom c d} {hg : 𝒞.Hom b d} {x : 𝒞.Hom a d}
    (hhg : 𝒞.Comp h g hg) (hx : 𝒞.Comp hg f x) : ∃ gf, 𝒞.Comp g f gf ∧ 𝒞.Comp h gf x :=
  (𝒞.assoc f g h x).mpr ⟨hg, hhg, hx⟩

/-- `h ∘ (g ∘ f) = x` and `h ∘ g = hg` give `hg ∘ f = x`. -/
theorem comp_assoc_left {a b c d : 𝒞.Obj} {f : 𝒞.Hom a b} {g : 𝒞.Hom b c}
    {h : 𝒞.Hom c d} {gf : 𝒞.Hom a c} {hg : 𝒞.Hom b d} {x : 𝒞.Hom a d}
    (hgf : 𝒞.Comp g f gf) (hx : 𝒞.Comp h gf x) (hhg : 𝒞.Comp h g hg) : 𝒞.Comp hg f x := by
  obtain ⟨hg', e₁, e₂⟩ := comp_assoc_left_exists hgf hx
  exact 𝒞.comp_fun e₁ hhg ▸ e₂

/-- `(h ∘ g) ∘ f = x` and `g ∘ f = gf` give `h ∘ gf = x`. -/
theorem comp_assoc_right {a b c d : 𝒞.Obj} {f : 𝒞.Hom a b} {g : 𝒞.Hom b c}
    {h : 𝒞.Hom c d} {gf : 𝒞.Hom a c} {hg : 𝒞.Hom b d} {x : 𝒞.Hom a d}
    (hhg : 𝒞.Comp h g hg) (hx : 𝒞.Comp hg f x) (hgf : 𝒞.Comp g f gf) : 𝒞.Comp h gf x := by
  obtain ⟨gf', e₁, e₂⟩ := comp_assoc_right_exists hhg hx
  exact 𝒞.comp_fun e₁ hgf ▸ e₂

/-! ## Proposition 3.10 (2) and (4) -/

/-- **Prop 3.10(2)**: the legs of an RPO are an IPO. -/
theorem ipo_of_rpo {H I₀ I₁ K : 𝒞.Obj} {f₀ : 𝒞.Hom H I₀} {f₁ : 𝒞.Hom H I₁}
    {g₀ : 𝒞.Hom I₀ K} {g₁ : 𝒞.Hom I₁ K} (b : 𝒞.RelBound f₀ f₁ g₀ g₁) (hb : 𝒞.IsRPO b) :
    𝒞.IsIPO f₀ f₁ b.h₀ b.h₁ := by
  refine ⟨b.bound, ?_⟩
  intro k
  -- `b.h ∘ k.h` is defined: it is the leg of `k` relative to `(g₀, g₁)`
  obtain ⟨hk, hhk, hk₀⟩ := comp_assoc_left_exists k.c₀ b.c₀
  have hk₁ : 𝒞.Comp hk k.h₁ g₁ := comp_assoc_left k.c₁ b.c₁ hhk
  obtain ⟨c, ⟨c₀, c₁, c₂⟩, cu⟩ := hb ⟨k.obj, k.h₀, k.h₁, hk, k.bound, hk₀, hk₁⟩
  obtain ⟨e, -, eu⟩ := hb b
  -- `k.h ∘ c` is defined, and mediates from `b` to itself, as `id` does
  obtain ⟨x, hx, hx'⟩ := comp_assoc_right_exists hhk c₂
  have ex : x = e := eu x ⟨comp_assoc_left c₀ k.c₀ hx, comp_assoc_left c₁ k.c₁ hx, hx'⟩
  have eid : 𝒞.id b.obj = e := eu _ ⟨𝒞.id_left _, 𝒞.id_left _, 𝒞.id_right _⟩
  have xid : 𝒞.id b.obj = x := eid.trans ex.symm
  refine ⟨c, ⟨c₀, c₁, xid ▸ hx⟩, ?_⟩
  intro c' ⟨d₀, d₁, d₂⟩
  exact cu c' ⟨d₀, d₁, comp_assoc_left d₂ (𝒞.id_right b.h) hhk⟩

/-- If the outer square commutes, so does the rectangle: a bound
    `(F ∘ C, E ∘ D')` for `(a, l)` is a bound `(F, E ∘ D')` for `(C ∘ a, l)`. -/
theorem isBound_rect_of_isBound {k m m₂ m' n : 𝒞.Obj} {a : 𝒞.Hom k m} {l : 𝒞.Hom k m'}
    {C : 𝒞.Hom m m₂} {F : 𝒞.Hom m₂ n} {FC : 𝒞.Hom m n} {ED' : 𝒞.Hom m' n} {Ca : 𝒞.Hom k m₂}
    (hFC : 𝒞.Comp F C FC) (hCa : 𝒞.Comp C a Ca) (hbd : 𝒞.IsBound a l FC ED') :
    𝒞.IsBound Ca l F ED' := by
  obtain ⟨z, hz₀, hz₁⟩ := hbd
  exact ⟨z, comp_assoc_right hFC hz₀ hCa, hz₁⟩

/-- **Prop 3.10(4a), IPO pasting**: in the diagram

        k --a--> m --C--> m₂
        |l       |F'      |F
        m' -D'-> n' --E--> n

    if the diagram commutes (`hrc`: the rectangle, `F ∘ (C ∘ a) = (E ∘ D') ∘ l`
    with both sides defined), both squares are IPOs, and the left square's
    span `(a, l)` has an RPO relative to the outer bound `(F ∘ C, E ∘ D')`,
    then the rectangle is an IPO.  TR-580 assumes that the diagram
    commutes; without it the statement is false in a
    precategory (`PasteCounter.ipo_paste_needs_commuting` below).
    `isBound_rect_of_isBound` supplies `hrc` when `(F ∘ C, E ∘ D')` bounds
    `(a, l)`, the presupposition of Def 3.8. -/
theorem ipo_paste {k m m₂ m' n' n : 𝒞.Obj} {a : 𝒞.Hom k m} {l : 𝒞.Hom k m'}
    {C : 𝒞.Hom m m₂} {F' : 𝒞.Hom m n'} {F : 𝒞.Hom m₂ n} {D' : 𝒞.Hom m' n'} {E : 𝒞.Hom n' n}
    {FC : 𝒞.Hom m n} {ED' : 𝒞.Hom m' n} {Ca : 𝒞.Hom k m₂}
    (hFC : 𝒞.Comp F C FC) (hED : 𝒞.Comp E D' ED') (hCa : 𝒞.Comp C a Ca)
    (hrc : 𝒞.IsBound Ca l F ED')
    (P : 𝒞.RelBound a l FC ED') (hP : 𝒞.IsRPO P)
    (hleft : 𝒞.IsIPO a l F' D') (hright : 𝒞.IsIPO C F' F E) :
    𝒞.IsIPO Ca l F ED' := by
  obtain ⟨hl1, hlR⟩ := hleft
  obtain ⟨⟨x, hx₁, hx₂⟩, hrR⟩ := hright
  have hEF : 𝒞.Comp E F' FC := 𝒞.comp_fun hx₁ hFC ▸ hx₂
  -- `cc : P.obj → n'`, the mediator from the RPO to the bound `(F', D', E)`
  obtain ⟨cc, ⟨cc₀, cc₁, cc₂⟩, -⟩ := hP ⟨n', F', D', E, hl1, hEF, hED⟩
  -- `d : n' → P.obj`, the mediator from the left IPO to `(P.h₀, P.h₁, cc)`
  obtain ⟨d, ⟨d₀, d₁, d₂⟩, -⟩ := hlR ⟨P.obj, P.h₀, P.h₁, cc, P.bound, cc₀, cc₁⟩
  have pd : 𝒞.Comp P.h d E := comp_assoc_left d₂ (𝒞.id_right E) cc₂
  refine ⟨hrc, ?_⟩
  intro K
  obtain ⟨X, h₀, h₁, h', ⟨z, hz₀, hz₁⟩, e₀, e₁⟩ := K
  -- `w = h₀ ∘ C`, defined since `h₀ ∘ (C ∘ a)` is
  obtain ⟨w, hw, hwa⟩ := comp_assoc_left_exists hCa hz₀
  -- `k : P.obj → X`, the mediator from the RPO to `(w, h₁, h')`
  obtain ⟨k, ⟨k₀, k₁, k₂⟩, ku⟩ :=
    hP ⟨X, w, h₁, h', ⟨z, hwa, hz₁⟩, comp_assoc_right e₀ hFC hw, e₁⟩
  -- `kd = k ∘ d`, defined since `k ∘ (d ∘ F')` is
  obtain ⟨kd, hkd, hkdF⟩ := comp_assoc_left_exists d₀ k₀
  -- `c : n → X`, the mediator from the right IPO to `(h₀, kd, h')`
  obtain ⟨c, ⟨c₀, c₁, c₂⟩, cu⟩ :=
    hrR ⟨X, h₀, kd, h', ⟨w, hw, hkdF⟩, e₀, comp_assoc_right k₂ pd hkd⟩
  refine ⟨c, ⟨c₀, comp_assoc_right c₁ (comp_assoc_left d₁ k₁ hkd) hED, c₂⟩, ?_⟩
  intro c'' ⟨u₀, u₁, u₂⟩
  -- `e = c'' ∘ E` and `ec = e ∘ cc` are defined, and `ec` mediates to `(w, h₁, h')`
  obtain ⟨e, he, heD⟩ := comp_assoc_left_exists hED u₁
  obtain ⟨ec, hec, hec₁⟩ := comp_assoc_left_exists cc₁ heD
  have heF : 𝒞.Comp e F' w := comp_assoc_left hEF (comp_assoc_right u₀ hw hFC) he
  have hec₂ : 𝒞.Comp h' ec P.h :=
    comp_assoc_right (comp_assoc_right u₂ (𝒞.id_left E) he) cc₂ hec
  have eck : ec = k := ku ec ⟨comp_assoc_left cc₀ heF hec, hec₁, hec₂⟩
  -- so `e = ec ∘ d = k ∘ d = kd`
  have ekd : e = kd := 𝒞.comp_fun (eck ▸ comp_assoc_left d₂ (𝒞.id_right e) hec) hkd
  exact cu c'' ⟨u₀, ekd ▸ he, u₂⟩

/-- **Prop 3.10(4b)**: an IPO rectangle whose left square is an IPO has an
    IPO right square, given the same RPO and that the right square commutes. -/
theorem ipo_unpaste {k m m₂ m' n' n : 𝒞.Obj} {a : 𝒞.Hom k m} {l : 𝒞.Hom k m'}
    {C : 𝒞.Hom m m₂} {F' : 𝒞.Hom m n'} {F : 𝒞.Hom m₂ n} {D' : 𝒞.Hom m' n'} {E : 𝒞.Hom n' n}
    {FC : 𝒞.Hom m n} {ED' : 𝒞.Hom m' n} {Ca : 𝒞.Hom k m₂}
    (hFC : 𝒞.Comp F C FC) (hED : 𝒞.Comp E D' ED') (hCa : 𝒞.Comp C a Ca)
    (P : 𝒞.RelBound a l FC ED') (hP : 𝒞.IsRPO P)
    (hrect : 𝒞.IsIPO Ca l F ED') (hleft : 𝒞.IsIPO a l F' D')
    (hcomm : 𝒞.IsBound C F' F E) : 𝒞.IsIPO C F' F E := by
  obtain ⟨⟨y, hy₀, hy₁⟩, hlR⟩ := hleft
  obtain ⟨⟨z, hz₀, hz₁⟩, hrR⟩ := hrect
  have hEF : 𝒞.Comp E F' FC := by
    obtain ⟨x, hx₁, hx₂⟩ := hcomm
    exact 𝒞.comp_fun hx₁ hFC ▸ hx₂
  -- `cc : P.obj → n'`, the mediator from the RPO to the bound `(F', D', E)`
  obtain ⟨cc, ⟨cc₀, cc₁, cc₂⟩, -⟩ := hP ⟨n', F', D', E, ⟨y, hy₀, hy₁⟩, hEF, hED⟩
  -- `d : n' → P.obj`, the mediator from the left IPO to `(P.h₀, P.h₁, cc)`
  obtain ⟨d, ⟨-, -, d₂⟩, -⟩ := hlR ⟨P.obj, P.h₀, P.h₁, cc, P.bound, cc₀, cc₁⟩
  refine ⟨hcomm, ?_⟩
  intro K
  obtain ⟨X, h₀, h₁, h', ⟨w, hw₀, hw₁⟩, e₀, e₁⟩ := K
  -- `g = h₀ ∘ (C ∘ a)`, defined since `F ∘ (C ∘ a)` is
  obtain ⟨g, hg, -⟩ := comp_assoc_right_exists e₀ hz₀
  have hwa : 𝒞.Comp w a g := comp_assoc_left hCa hg hw₀
  -- `v = h₁ ∘ D'`, defined since `h₁ ∘ (D' ∘ l) = h₁ ∘ (F' ∘ a)` is
  obtain ⟨v, hv, hvl⟩ := comp_assoc_left_exists hy₁ (comp_assoc_right hw₁ hwa hy₀)
  have hv' : 𝒞.Comp h' v ED' := comp_assoc_right e₁ hED hv
  -- `c : n → X`, the mediator from the rectangle IPO to `(h₀, v, h')`
  obtain ⟨c, ⟨c₀, c₁, c₂⟩, cu⟩ := hrR ⟨X, h₀, v, h', ⟨g, hg, hvl⟩, e₀, hv'⟩
  -- `k : P.obj → X`, the unique mediator from the RPO to `(w, v, h')`
  obtain ⟨k, -, ku⟩ := hP ⟨X, w, v, h', ⟨g, hwa, hvl⟩, comp_assoc_right e₀ hFC hw₀, hv'⟩
  -- `cE = c ∘ E` and `cEcc = cE ∘ cc` are defined, and `cEcc` mediates
  obtain ⟨cE, hcE, hcED⟩ := comp_assoc_left_exists hED c₁
  have hcEF : 𝒞.Comp cE F' w := comp_assoc_left hEF (comp_assoc_right c₀ hw₀ hFC) hcE
  obtain ⟨cEcc, hcEcc, hcEcc₀⟩ := comp_assoc_left_exists cc₀ hcEF
  have x1 : cEcc = k := ku cEcc ⟨hcEcc₀, comp_assoc_left cc₁ hcED hcEcc,
    comp_assoc_right (comp_assoc_right c₂ (𝒞.id_left E) hcE) cc₂ hcEcc⟩
  -- `h₁cc = h₁ ∘ cc` is defined, and mediates
  obtain ⟨h₁cc, hh₁cc, hh₁cc₁⟩ := comp_assoc_left_exists cc₁ hv
  have x2 : h₁cc = k := ku h₁cc ⟨comp_assoc_left cc₀ hw₁ hh₁cc, hh₁cc₁,
    comp_assoc_right e₁ cc₂ hh₁cc⟩
  -- so `cE = cEcc ∘ d = h₁cc ∘ d = h₁`
  have y1 : 𝒞.Comp cEcc d cE := comp_assoc_left d₂ (𝒞.id_right cE) hcEcc
  have y2 : 𝒞.Comp h₁cc d h₁ := comp_assoc_left d₂ (𝒞.id_right h₁) hh₁cc
  have cEh : cE = h₁ := 𝒞.comp_fun y1 ((x1.trans x2.symm) ▸ y2)
  refine ⟨c, ⟨c₀, cEh ▸ hcE, c₂⟩, ?_⟩
  intro c'' ⟨u₀, u₁, u₂⟩
  exact cu c'' ⟨u₀, comp_assoc_right u₁ hv hED, u₂⟩

end PreCat

end Bigraph.Concrete

/-! ## Why the diagram must commute

REFUTED: IPO pasting without `hrc`.  The countermodel is the free
precategory on the pasting diagram with both squares commuting and no
arrow `k → n`, so `F ∘ (C ∘ a)` is undefined: every other hypothesis holds,
and the rectangle is not even a bound. -/

namespace Bigraph.Concrete.PreCat.PasteCounter

/-- The six vertices of the pasting diagram. -/
inductive O : Type
  | k | m | m₂ | m' | n' | n

/-- The arrows: identities, the seven edges, and the four composites
    `C ∘ a`, `F' ∘ a = D' ∘ l`, `F ∘ C = E ∘ F'`, `E ∘ D'`.  No arrow `k → n`. -/
inductive H : O → O → Type
  | id (x : O) : H x x
  | a : H .k .m
  | l : H .k .m'
  | C : H .m .m₂
  | F' : H .m .n'
  | D' : H .m' .n'
  | F : H .m₂ .n
  | E : H .n' .n
  | Ca : H .k .m₂
  | y : H .k .n'
  | FC : H .m .n
  | ED' : H .m' .n

/-- Composition: identities, and the four defined composites. -/
inductive Cm : {x y z : O} → H y z → H x y → H x z → Prop
  | idl {x y : O} (f : H x y) : Cm (.id y) f f
  | idr {x y : O} (f : H x y) : Cm f (.id x) f
  | Ca : Cm .C .a .Ca
  | F'a : Cm .F' .a .y
  | D'l : Cm .D' .l .y
  | FC : Cm .F .C .FC
  | EF' : Cm .E .F' .FC
  | ED' : Cm .E .D' .ED'

theorem cm_fun {x y z : O} {g : H y z} {f : H x y} {h h' : H x z}
    (h₁ : Cm g f h) (h₂ : Cm g f h') : h = h' := by
  cases h₁ <;> cases h₂ <;> rfl

theorem cm_assoc {a b c d : O} (f : H a b) (g : H b c) (h : H c d) (x : H a d) :
    (∃ gf, Cm g f gf ∧ Cm h gf x) ↔ (∃ hg, Cm h g hg ∧ Cm hg f x) := by
  constructor
  · rintro ⟨gf, h₁, h₂⟩
    cases h₁ <;> cases h₂ <;> exact ⟨_, by constructor, by constructor⟩
  · rintro ⟨hg, h₁, h₂⟩
    cases h₁ <;> cases h₂ <;> exact ⟨_, by constructor, by constructor⟩

/-- The countermodel precategory. -/
def M : PreCat.{0, 0} where
  Obj := O
  Hom := H
  id := H.id
  Comp := Cm
  comp_fun := cm_fun
  id_left := Cm.idl
  id_right := Cm.idr
  assoc := cm_assoc

/-- The RPO: `(F', D', E)` for `(a, l)` relative to `(F ∘ C, E ∘ D')`. -/
def P0 : M.RelBound (H.a) (H.l) H.FC H.ED' :=
  ⟨O.n', H.F', H.D', H.E, ⟨H.y, Cm.F'a, Cm.D'l⟩, Cm.EF', Cm.ED'⟩

/-- `P0` is an RPO: it is the only relative bound, since `(F ∘ C) ∘ a` is undefined. -/
theorem P0_isRPO : M.IsRPO P0 := by
  intro K
  obtain ⟨X, h₀, h₁, h, ⟨z, hz₀, hz₁⟩, c₀, c₁⟩ := K
  cases h₀ <;> cases h₁ <;> cases h <;> cases z
  exact ⟨H.id _, ⟨Cm.idl _, Cm.idl _, Cm.idr _⟩, fun j' _ => by cases j'; rfl⟩

/-- The left square is an IPO. -/
theorem left_isIPO : M.IsIPO (H.a) (H.l) H.F' H.D' := by
  refine ⟨⟨H.y, Cm.F'a, Cm.D'l⟩, ?_⟩
  intro K
  obtain ⟨X, h₀, h₁, h, ⟨z, hz₀, hz₁⟩, c₀, c₁⟩ := K
  cases h₀ <;> cases h₁ <;> cases h
  exact ⟨H.id _, ⟨Cm.idl _, Cm.idl _, Cm.idl _⟩, fun j' _ => by cases j'; rfl⟩

/-- The right square is an IPO. -/
theorem right_isIPO : M.IsIPO (H.C) (H.F') H.F H.E := by
  refine ⟨⟨H.FC, Cm.FC, Cm.EF'⟩, ?_⟩
  intro K
  obtain ⟨X, h₀, h₁, h, ⟨z, hz₀, hz₁⟩, c₀, c₁⟩ := K
  cases h₀ <;> cases h₁ <;> cases h
  exact ⟨H.id _, ⟨Cm.idl _, Cm.idl _, Cm.idl _⟩, fun j' _ => by cases j'; rfl⟩

/-- **`ipo_paste` needs its commuting hypothesis**: with it left out, every
    other hypothesis holds in `M`, but the rectangle is not even a bound, as
    there is no arrow `k → n`.  This refutes a first formalisation that
    dropped the hypothesis.  TR-580 Prop 3.10(4) assumes that the diagram
    commutes, so it is not an erratum of TR-580. -/
theorem ipo_paste_needs_commuting : ¬ ∀ (𝒞 : PreCat.{0, 0}) {k m m₂ m' n' n : 𝒞.Obj}
    {a : 𝒞.Hom k m} {l : 𝒞.Hom k m'}
    {C : 𝒞.Hom m m₂} {F' : 𝒞.Hom m n'} {F : 𝒞.Hom m₂ n} {D' : 𝒞.Hom m' n'} {E : 𝒞.Hom n' n}
    {FC : 𝒞.Hom m n} {ED' : 𝒞.Hom m' n} {Ca : 𝒞.Hom k m₂},
    𝒞.Comp F C FC → 𝒞.Comp E D' ED' → 𝒞.Comp C a Ca →
    ∀ (P : 𝒞.RelBound a l FC ED'), 𝒞.IsRPO P →
    𝒞.IsIPO a l F' D' → 𝒞.IsIPO C F' F E → 𝒞.IsIPO Ca l F ED' := by
  intro hyp
  obtain ⟨⟨x, -, -⟩, -⟩ := hyp M (F' := H.F') (D' := H.D') Cm.FC Cm.ED' Cm.Ca P0 P0_isRPO
    left_isIPO right_isIPO
  cases x

end Bigraph.Concrete.PreCat.PasteCounter

