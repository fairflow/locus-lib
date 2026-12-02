/-
  **Precategories and relative pushouts** ([JM04], Jensen & Milner, UCAM-CL-TR-580,
  §3, Defs 3.1, 3.7–3.9).

  Concrete bigraphs compose only when their node sets are disjoint, so
  they form a PRECATEGORY: a category whose composition need not be
  defined.  Composition is a relation here, `Comp g f h` saying that
  `g ∘ f` is defined and is `h`: composition with an identity is always
  defined, and `h ∘ (g ∘ f)`, `(h ∘ g) ∘ f` are equal or both undefined.
  In a precategory every equation between composites asserts that the
  composites are defined.  `Bigraph/Reactive.lean` has the same notions
  for a category, where every composite is defined.
-/

set_option autoImplicit false

namespace Bigraph.Concrete

universe u v

set_option linter.checkUnivs false in
/-- **A precategory** (TR-580 Def 3.1). -/
structure PreCat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (a : Obj) → Hom a a
  /-- `g ∘ f` is defined and is `h`. -/
  Comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c → Prop
  comp_fun : ∀ {a b c : Obj} {g : Hom b c} {f : Hom a b} {h h' : Hom a c},
    Comp g f h → Comp g f h' → h = h'
  id_left : ∀ {a b : Obj} (f : Hom a b), Comp (id b) f f
  id_right : ∀ {a b : Obj} (f : Hom a b), Comp f (id a) f
  assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d) (x : Hom a d),
    (∃ gf, Comp g f gf ∧ Comp h gf x) ↔ (∃ hg, Comp h g hg ∧ Comp hg f x)

namespace PreCat

variable (𝒞 : PreCat.{u, v})

/-- **A bound** for the pair `(f₀, f₁)` (TR-580 Def 3.7): a pair `(g₀, g₁)` with
    `g₀ ∘ f₀ = g₁ ∘ f₁`, both composites defined. -/
def IsBound {H I₀ I₁ K : 𝒞.Obj} (f₀ : 𝒞.Hom H I₀) (f₁ : 𝒞.Hom H I₁)
    (g₀ : 𝒞.Hom I₀ K) (g₁ : 𝒞.Hom I₁ K) : Prop :=
  ∃ x, 𝒞.Comp g₀ f₀ x ∧ 𝒞.Comp g₁ f₁ x

/-- **A bound for `(f₀, f₁)` relative to `(g₀, g₁)`** (TR-580 Def 3.8): a
    bound `(h₀, h₁)` for `(f₀, f₁)` and an arrow `h` with `h ∘ hᵢ = gᵢ`. -/
structure RelBound {H I₀ I₁ K : 𝒞.Obj} (f₀ : 𝒞.Hom H I₀) (f₁ : 𝒞.Hom H I₁)
    (g₀ : 𝒞.Hom I₀ K) (g₁ : 𝒞.Hom I₁ K) where
  obj : 𝒞.Obj
  h₀ : 𝒞.Hom I₀ obj
  h₁ : 𝒞.Hom I₁ obj
  h : 𝒞.Hom obj K
  bound : 𝒞.IsBound f₀ f₁ h₀ h₁
  c₀ : 𝒞.Comp h h₀ g₀
  c₁ : 𝒞.Comp h h₁ g₁

/-- `j` mediates from one relative bound to another. -/
def Mediates {H I₀ I₁ K : 𝒞.Obj} {f₀ : 𝒞.Hom H I₀} {f₁ : 𝒞.Hom H I₁}
    {g₀ : 𝒞.Hom I₀ K} {g₁ : 𝒞.Hom I₁ K} (b k : 𝒞.RelBound f₀ f₁ g₀ g₁)
    (j : 𝒞.Hom b.obj k.obj) : Prop :=
  𝒞.Comp j b.h₀ k.h₀ ∧ 𝒞.Comp j b.h₁ k.h₁ ∧ 𝒞.Comp k.h j b.h

/-- **An RPO** (TR-580 Def 3.8): a relative bound with a unique mediator to
    every other. -/
def IsRPO {H I₀ I₁ K : 𝒞.Obj} {f₀ : 𝒞.Hom H I₀} {f₁ : 𝒞.Hom H I₁}
    {g₀ : 𝒞.Hom I₀ K} {g₁ : 𝒞.Hom I₁ K} (b : 𝒞.RelBound f₀ f₁ g₀ g₁) : Prop :=
  ∀ k : 𝒞.RelBound f₀ f₁ g₀ g₁, ∃ j, 𝒞.Mediates b k j ∧ ∀ j', 𝒞.Mediates b k j' → j' = j

/-- **An IPO** (TR-580 Def 3.9): the pair `(h₀, h₁)`, with the identity, is an
    RPO for `(f₀, f₁)` relative to `(h₀, h₁)`. -/
def IsIPO {H I₀ I₁ J : 𝒞.Obj} (f₀ : 𝒞.Hom H I₀) (f₁ : 𝒞.Hom H I₁)
    (h₀ : 𝒞.Hom I₀ J) (h₁ : 𝒞.Hom I₁ J) : Prop :=
  ∃ hb : 𝒞.IsBound f₀ f₁ h₀ h₁,
    𝒞.IsRPO (⟨J, h₀, h₁, 𝒞.id J, hb, 𝒞.id_left h₀, 𝒞.id_left h₁⟩ : 𝒞.RelBound f₀ f₁ h₀ h₁)

end PreCat

/-- `g ◦ f ≃ h`: in a precategory, `g ◦ f` is defined and equals `h`
    (`PreCat.Comp g f h`); the precategory is left implicit. -/
scoped syntax:50 term:51 " ◦ " term:51 " ≃ " term:51 : term

scoped macro_rules
  | `($g ◦ $f ≃ $h) => `(PreCat.Comp _ $g $f $h)

@[scoped app_unexpander PreCat.Comp]
def unexpandComp : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $g $f $h) => `($g ◦ $f ≃ $h)
  | _ => throw ()

end Bigraph.Concrete
