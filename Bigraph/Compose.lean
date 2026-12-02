/-
  Composition of place graphs — Definition 7.2.

  [JM04, Def. 7.2], in outline: for `Aᵢ = (Vᵢ, ctrlᵢ, prntᵢ) : mᵢ→mᵢ₊₁`
  (`i = 0,1`), the composite `A₁◦A₀ : m₀→m₂` exists **only if `V₀` and `V₁`
  are disjoint**, and is then `(V₀⨄V₁, ctrl₀⨄ctrl₁, prnt)` with
  `prnt = (Id_{V₀} ⨄ prnt₁) ◦ (prnt₀ ⨄ Id_{V₁})`.

  **The disjointness side condition does not appear below**, and its
  absence is the point: the composite's node set IS `V₀ ⊕ V₁`, so there is
  nothing to require and nothing to re-establish.  TR-580 needs the
  condition because its node sets are drawn from a common universe; a
  precategory rather than a category is the price he pays for it.  Taking
  node sets as types pays it once, in the representation.

  What is NOT free is acyclicity.  A chain of parents in the composite can
  climb through `V₀`, cross at a root of `A₀` — which is a site of `A₁` —
  and go on climbing through `V₁`.  `comp_acyclic` below is that argument.
-/
import Bigraph.Basic

namespace Bigraph
namespace PlaceGraph

variable {Ctrl : Type} {S : Sig Ctrl} {m₀ m₁ m₂ : Nat}

/-! ## The parent map of a composite

Built in the two halves TR-580's formula factors into.  Keeping them named
is what makes the acyclicity argument legible: each is a step of the
climb, and each has its own lemma below. -/

/-- The right half of `(Id_{V₀} ⨄ prnt₁) ◦ (prnt₀ ⨄ Id_{V₁})`, applied to a
    result of `A₁`: a node of `A₁` is a node of the composite, a root of
    `A₁` is a root of the composite. -/
def liftR (V₀ : Type) {V₁ : Type} : Parent V₁ m₂ → Parent (V₀ ⊕ V₁) m₂
  | .inl v₁ => .inl (.inr v₁)
  | .inr r  => .inr r

/-- The left half, applied to a result of `A₀`: a node of `A₀` is a node of
    the composite, but **a root of `A₀` is a site of `A₁`**, so the climb
    continues into `A₁`. -/
def liftL (A₁ : PlaceGraph S m₁ m₂) {V₀ : Type} :
    Parent V₀ m₁ → Parent (V₀ ⊕ A₁.V) m₂
  | .inl v₀ => .inl (.inl v₀)
  | .inr r₁ => liftR V₀ (A₁.prnt (.inl r₁))

/-- `prnt = (Id_{V₀} ⨄ prnt₁) ◦ (prnt₀ ⨄ Id_{V₁})` (Def 7.2). -/
def compPrnt (A₁ : PlaceGraph S m₁ m₂) (A₀ : PlaceGraph S m₀ m₁) :
    Place m₀ (A₀.V ⊕ A₁.V) → Parent (A₀.V ⊕ A₁.V) m₂
  | .inl s          => liftL A₁ (A₀.prnt (.inl s))
  | .inr (.inl v₀)  => liftL A₁ (A₀.prnt (.inr v₀))
  | .inr (.inr v₁)  => liftR A₀.V (A₁.prnt (.inr v₁))

/-! ## Acyclicity of a composite

Two lemmas, in the order the climb goes: first that everything in `V₁` is
accessible, then that everything in `V₀` is — because a chain leaving `V₀`
lands in `V₁`, which the first lemma has already settled. -/

/-- **Nodes of `A₁` are accessible.**  A parent step from a node of `A₁`
    in the composite is a parent step in `A₁`, so this is `A₁.acyclic`
    transported. -/
theorem acc_inr (A₁ : PlaceGraph S m₁ m₂) (A₀ : PlaceGraph S m₀ m₁) (v₁ : A₁.V) :
    Acc (Above (compPrnt A₁ A₀)) (.inr v₁) := by
  induction A₁.acyclic v₁ with
  | intro x _ ih =>
      refine Acc.intro _ (fun p hp => ?_)
      have hp' : liftR A₀.V (A₁.prnt (.inr x)) = .inl p := hp
      cases hx : A₁.prnt (.inr x) with
      | inl y =>
          rw [hx] at hp'
          cases hp'
          exact ih y hx
      | inr r => rw [hx] at hp'; exact absurd hp' (by simp [liftR])

/-- **Nodes of `A₀` are accessible.**  The climb stays in `V₀` while the
    parent is a node of `A₀`; when it reaches a root of `A₀` it crosses
    into `A₁` at the corresponding site, and `acc_inr` takes over. -/
theorem acc_inl (A₁ : PlaceGraph S m₁ m₂) (A₀ : PlaceGraph S m₀ m₁) (v₀ : A₀.V) :
    Acc (Above (compPrnt A₁ A₀)) (.inl v₀) := by
  induction A₀.acyclic v₀ with
  | intro x _ ih =>
      refine Acc.intro _ (fun p hp => ?_)
      have hp' : liftL A₁ (A₀.prnt (.inr x)) = .inl p := hp
      cases hx : A₀.prnt (.inr x) with
      | inl y =>
          rw [hx] at hp'
          simp only [liftL] at hp'
          cases hp'
          exact ih y hx
      | inr r₁ =>
          -- the climb has left A₀ through one of its roots; that root is a
          -- site of A₁, and from here on we are inside A₁.
          rw [hx] at hp'
          simp only [liftL] at hp'
          cases hr : A₁.prnt (.inl r₁) with
          | inl w₁ =>
              rw [hr] at hp'
              cases hp'
              exact acc_inr A₁ A₀ w₁
          | inr r₂ =>
              rw [hr] at hp'
              exact absurd hp' (by simp [liftR])

/-- Def 7.1's acyclicity, for the composite. -/
theorem comp_acyclic (A₁ : PlaceGraph S m₁ m₂) (A₀ : PlaceGraph S m₀ m₁) :
    ∀ v, Acc (Above (compPrnt A₁ A₀)) v := by
  intro v
  cases v with
  | inl v₀ => exact acc_inl A₁ A₀ v₀
  | inr v₁ => exact acc_inr A₁ A₀ v₁

/-! ## The composite -/

/-- `A₁ ◦ A₀` (Def 7.2).

    Total, with no disjointness hypothesis — see the header. -/
def comp (A₁ : PlaceGraph S m₁ m₂) (A₀ : PlaceGraph S m₀ m₁) : PlaceGraph S m₀ m₂ where
  V := A₀.V ⊕ A₁.V
  fin := A₀.fin.sum A₁.fin
  ctrl := Sum.elim A₀.ctrl A₁.ctrl
  prnt := compPrnt A₁ A₀
  acyclic := comp_acyclic A₁ A₀
  atomic_childless := by
    intro v w h
    -- whichever node the composite names as a parent, it was already a
    -- parent in the factor it came from, so its factor's own side
    -- condition applies.
    cases w with
    | inl s =>
        have h' : liftL A₁ (A₀.prnt (.inl s)) = .inl v := h
        exact atomic_childless_aux A₁ A₀ (.inl s) v h'
    | inr u =>
        cases u with
        | inl v₀ =>
            have h' : liftL A₁ (A₀.prnt (.inr v₀)) = .inl v := h
            exact atomic_childless_aux A₁ A₀ (.inr v₀) v h'
        | inr v₁ =>
            have h' : liftR A₀.V (A₁.prnt (.inr v₁)) = .inl v := h
            cases hx : A₁.prnt (.inr v₁) with
            | inl w₁ =>
                rw [hx] at h'; cases h'
                exact A₁.atomic_childless w₁ (.inr v₁) hx
            | inr r => rw [hx] at h'; exact absurd h' (by simp [liftR])
where
  /-- The `A₀` side of the side condition, shared by the two cases that go
      through `liftL`. -/
  atomic_childless_aux
      (A₁ : PlaceGraph S m₁ m₂) (A₀ : PlaceGraph S m₀ m₁)
      (w : Place m₀ A₀.V) (v : A₀.V ⊕ A₁.V)
      (h : liftL A₁ (A₀.prnt w) = .inl v) :
      S.atomic (Sum.elim A₀.ctrl A₁.ctrl v) = false := by
    cases hx : A₀.prnt w with
    | inl y =>
        rw [hx] at h
        simp only [liftL] at h
        cases h
        exact A₀.atomic_childless y w hx
    | inr r₁ =>
        rw [hx] at h
        simp only [liftL] at h
        cases hr : A₁.prnt (.inl r₁) with
        | inl w₁ =>
            rw [hr] at h; cases h
            exact A₁.atomic_childless w₁ (.inl r₁) hr
        | inr r₂ => rw [hr] at h; exact absurd h (by simp [liftR])

/-! ## Identities, and the category laws

Def 7.2 takes the identity at `m` to be `id_m ≝ (∅, ∅_K, Id_m) : m→m`, and
leaves the unit laws `A◦id = A = id◦A` and associativity to the reader as
easy checks.

An easy check is still a check to be made, so: -/

/-- The empty type has an enumeration — the node set of an identity. -/
def emptyFin : Finite Empty where
  elems := []
  complete := fun v => v.elim
  nodup := List.nodup_nil
  decEq := fun v => v.elim

/-- `id_m ≝ (∅, ∅_K, Id_m) : m→m` (Def 7.2). -/
def id' (S : Sig Ctrl) (m : Nat) : PlaceGraph S m m where
  V := Empty
  fin := emptyFin
  ctrl := fun v => v.elim
  prnt := fun w => match w with
    | .inl s => .inr s
    | .inr v => v.elim
  acyclic := fun v => v.elim
  atomic_childless := by intro v; exact v.elim

/-! ## The category laws

TR-580 (Def 7.2) states the unit laws `A◦id = A = id◦A` and associativity
as easy checks.  An easy check is still a check to be made, and there is a
wrinkle worth naming: **these are not equalities on the nose.**
`comp A (id' S m)` has node set `Empty ⊕ A.V`, not `A.V`.  TR-580 has the
same wrinkle — it is why PLG is *supported*, with node sets as support, and
why the structure is a precategory.

So the laws are stated up to a translation of node sets, which is the
term-level shadow of his support equivalence. -/

/-- Transport a place along a map of node sets. -/
def mapPlace {V W : Type} (f : V → W) : Place m₀ V → Place m₀ W
  | .inl s => .inl s
  | .inr v => .inr (f v)

/-- Transport a parent along a map of node sets. -/
def mapParent {V W : Type} (f : V → W) : Parent V m₀ → Parent W m₀
  | .inl v => .inl (f v)
  | .inr r => .inr r

theorem mapPlace_id {V : Type} (w : Place m₀ V) : mapPlace id w = w := by
  cases w <;> rfl

theorem mapParent_id {V : Type} (p : Parent V m₀) : mapParent id p = p := by
  cases p <;> rfl

theorem mapPlace_comp {U V W : Type} (f : U → V) (g : V → W) (w : Place m₀ U) :
    mapPlace g (mapPlace f w) = mapPlace (fun x => g (f x)) w := by
  cases w <;> rfl

theorem mapParent_comp {U V W : Type} (f : U → V) (g : V → W) (p : Parent U m₀) :
    mapParent g (mapParent f p) = mapParent (fun x => g (f x)) p := by
  cases p <;> rfl

theorem mapPlace_congr {V W : Type} {f g : V → W} (h : ∀ v, f v = g v)
    (w : Place m₀ V) : mapPlace f w = mapPlace g w := by
  cases w with
  | inl _ => rfl
  | inr v => simp [mapPlace, h v]

theorem mapParent_congr {V W : Type} {f g : V → W} (h : ∀ v, f v = g v)
    (p : Parent V m₀) : mapParent f p = mapParent g p := by
  cases p with
  | inl v => simp [mapParent, h v]
  | inr _ => rfl

/-- An isomorphism of place graphs: a bijection of node sets commuting with
    the control and parent maps.  **Proposition 7.4** characterises the
    isomorphisms `ι : m→m` of PLG as the node-free place graphs whose parent
    map is a bijection — that is the isomorphism *object*; this is the relation
    between two place graphs at one interface, which is what the laws
    below need. -/
structure Iso (A B : PlaceGraph S m₀ m₁) where
  toFun     : A.V → B.V
  invFun    : B.V → A.V
  left_inv  : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  ctrl_eq   : ∀ v, B.ctrl (toFun v) = A.ctrl v
  prnt_eq   : ∀ w, B.prnt (mapPlace toFun w) = mapParent toFun (A.prnt w)

/-- **`id ◦ A ≅ A`** — the left unit law.  Composing on the left with the
    identity adds `Empty` to the node set on the right and changes nothing
    else. -/
def compIdLeft (A : PlaceGraph S m₀ m₁) : Iso (comp (id' S m₁) A) A where
  toFun := Sum.elim id Empty.elim
  invFun := .inl
  left_inv := by intro v; cases v with | inl _ => rfl | inr e => exact e.elim
  right_inv := by intro _; rfl
  ctrl_eq := by intro v; cases v with | inl _ => rfl | inr e => exact e.elim
  prnt_eq := by
    intro w
    cases w with
    | inl s =>
        simp only [comp, compPrnt, liftL, liftR, mapPlace, mapParent, id',
          Sum.elim_inl, Sum.elim_inr, id_eq]
        cases hx : A.prnt (.inl s) <;> simp [hx]
    | inr v =>
        cases v with
        | inl v₀ =>
            simp only [comp, compPrnt, liftL, liftR, mapPlace, mapParent, id',
          Sum.elim_inl, Sum.elim_inr, id_eq]
            cases hx : A.prnt (.inr v₀) <;> simp [hx]
        | inr e => exact e.elim

/-- **`A ◦ id ≅ A`** — the right unit law. -/
def compIdRight (A : PlaceGraph S m₀ m₁) : Iso (comp A (id' S m₀)) A where
  toFun := Sum.elim Empty.elim id
  invFun := .inr
  left_inv := by intro v; cases v with | inl e => exact e.elim | inr _ => rfl
  right_inv := by intro _; rfl
  ctrl_eq := by intro v; cases v with | inl e => exact e.elim | inr _ => rfl
  prnt_eq := by
    intro w
    cases w with
    | inl s =>
        simp only [comp, compPrnt, liftL, liftR, mapPlace, mapParent, id',
          Sum.elim_inl, Sum.elim_inr, id_eq]
        cases hx : A.prnt (.inl s) <;> simp [hx]
    | inr v =>
        cases v with
        | inl e => exact e.elim
        | inr v₁ =>
            simp only [comp, compPrnt, liftL, liftR, mapPlace, mapParent, id',
          Sum.elim_inl, Sum.elim_inr, id_eq]
            cases hx : A.prnt (.inr v₁) <;> simp [hx]

/-! ## (C2) — associativity

The node sets differ by association: `comp h (comp g f)` has
`(f.V ⊕ g.V) ⊕ h.V` and `comp (comp h g) f` has `f.V ⊕ (g.V ⊕ h.V)`.  So
again an `Iso`, mediated by the evident shuffle. -/

def sumAssoc {A B C : Type} : (A ⊕ B) ⊕ C → A ⊕ (B ⊕ C)
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr c        => .inr (.inr c)

def sumAssoc' {A B C : Type} : A ⊕ (B ⊕ C) → (A ⊕ B) ⊕ C
  | .inl a        => .inl (.inl a)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr c) => .inr c

theorem sumAssoc'_sumAssoc {A B C : Type} (x : (A ⊕ B) ⊕ C) :
    sumAssoc' (sumAssoc x) = x := by
  cases x with
  | inl y => cases y <;> rfl
  | inr _ => rfl

theorem sumAssoc_sumAssoc' {A B C : Type} (x : A ⊕ (B ⊕ C)) :
    sumAssoc (sumAssoc' x) = x := by
  cases x with
  | inl _ => rfl
  | inr y => cases y <;> rfl

/-- **(C2)** — composition is associative, up to the node-set shuffle. -/
def compAssoc {m₃ : Nat}
    (h : PlaceGraph S m₂ m₃) (g : PlaceGraph S m₁ m₂) (f : PlaceGraph S m₀ m₁) :
    Iso (comp h (comp g f)) (comp (comp h g) f) where
  toFun := sumAssoc
  invFun := sumAssoc'
  left_inv := sumAssoc'_sumAssoc
  right_inv := sumAssoc_sumAssoc'
  ctrl_eq := by
    intro v
    cases v with
    | inl y => cases y <;> rfl
    | inr _ => rfl
  prnt_eq := by
    intro w
    simp only [comp, compPrnt, liftL, liftR, mapPlace, mapParent, sumAssoc]
    cases w with
    | inl s =>
        cases hf : f.prnt (.inl s) with
        | inl _ => simp [hf]
        | inr r =>
            cases hg : g.prnt (.inl r) with
            | inl _ => simp [hf, hg]
            | inr r' => cases hh : h.prnt (.inl r') <;> simp [hf, hg, hh]
    | inr u =>
        cases u with
        | inl y =>
            cases y with
            | inl vf =>
                cases hf : f.prnt (.inr vf) with
                | inl _ => simp [hf]
                | inr r =>
                    cases hg : g.prnt (.inl r) with
                    | inl _ => simp [hf, hg]
                    | inr r' => cases hh : h.prnt (.inl r') <;> simp [hf, hg, hh]
            | inr vg =>
                cases hg : g.prnt (.inr vg) with
                | inl _ => simp [hg]
                | inr r' => cases hh : h.prnt (.inl r') <;> simp [hg, hh]
        | inr vh => cases hh : h.prnt (.inr vh) <;> simp [hh]

end PlaceGraph
end Bigraph
