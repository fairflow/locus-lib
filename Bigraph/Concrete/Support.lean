/-
  **Supported precategories** (TR-580 Defs 3.3, 3.4 and Prop 3.10(5)).
  Every arrow has a finite support (for bigraphs, its nodes), two arrows
  compose exactly when their supports
  are disjoint, and an arrow can be translated along a renaming of the
  supply.  Two arrows are support equivalent when one translates to the
  other.

  One departure, stated here: TR-580 translates along any injective map
  whose domain includes the support; here the renamings are permutations of
  the supply (`Perm`).  Every injective renaming of a finite support extends
  to a permutation, so the two give the same support equivalence; with
  permutations, translation is an automorphism, and IPO sliding (Prop
  3.10(5)) is that automorphisms preserve IPOs.
-/
import Bigraph.Concrete.PreCat

set_option autoImplicit false

namespace Bigraph.Concrete

universe u v

/-- A permutation of the supply. -/
structure Perm where
  f : Nat → Nat
  g : Nat → Nat
  fg : ∀ n, f (g n) = n
  gf : ∀ n, g (f n) = n

namespace Perm

/-- The identity. -/
def one : Perm := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- `σ` first, then `π`. -/
def mul (π σ : Perm) : Perm :=
  ⟨fun n => π.f (σ.f n), fun n => σ.g (π.g n),
    fun n => by rw [σ.fg, π.fg], fun n => by rw [π.gf, σ.gf]⟩

/-- The inverse. -/
def inv (π : Perm) : Perm := ⟨π.g, π.f, π.gf, π.fg⟩

/-- The swap behind a fresh renaming: `v ↔ v + B` for every `v < M` with
    `fix v = false`, everything else fixed. -/
def swapFresh (fix : Nat → Bool) (M B : Nat) (v : Nat) : Nat :=
  if v < M ∧ fix v = false then v + B
  else if B ≤ v ∧ v - B < M ∧ fix (v - B) = false then v - B
  else v

/-- For `M ≤ B`, `swapFresh fix M B` is an involution:
    `swapFresh (swapFresh v) = v`. -/
theorem swapFresh_swapFresh (fix : Nat → Bool) (M B : Nat) (hMB : M ≤ B) (v : Nat) :
    swapFresh fix M B (swapFresh fix M B v) = v := by
  unfold swapFresh
  if h₁ : v < M ∧ fix v = false then
    rw [if_pos h₁]
    have h₂ : ¬ (v + B < M ∧ fix (v + B) = false) := fun h =>
      Nat.not_lt.mpr (Nat.le_trans hMB (Nat.le_add_left B v)) h.1
    have h₃ : B ≤ v + B ∧ v + B - B < M ∧ fix (v + B - B) = false := by
      rw [Nat.add_sub_cancel]; exact ⟨Nat.le_add_left B v, h₁⟩
    rw [if_neg h₂, if_pos h₃, Nat.add_sub_cancel]
  else
    rw [if_neg h₁]
    if h₂ : B ≤ v ∧ v - B < M ∧ fix (v - B) = false then
      rw [if_pos h₂, if_pos h₂.2, Nat.sub_add_cancel h₂.1]
    else
      rw [if_neg h₂, if_neg h₁, if_neg h₂]

/-- The fresh-renaming permutation `swapFresh fix M B` (an involution, so its
    own inverse), for `M ≤ B`. -/
def fresh (fix : Nat → Bool) (M B : Nat) (hMB : M ≤ B) : Perm :=
  ⟨swapFresh fix M B, swapFresh fix M B,
    swapFresh_swapFresh fix M B hMB, swapFresh_swapFresh fix M B hMB⟩

end Perm

set_option linter.checkUnivs false in
/-- **A supported precategory** (TR-580 Def 3.3), translating along
    permutations of the supply.  `supp f v` says the supply element `v` is
    in the support of `f`. -/
structure SPreCat extends PreCat.{u, v} where
  supp : {a b : Obj} → Hom a b → Nat → Bool
  /-- Supports are finite. -/
  supp_bound : ∀ {a b : Obj} (f : Hom a b), ∃ N, ∀ v, supp f v = true → v < N
  /-- `g ∘ f` is defined iff `|g| ∩ |f| = ∅`. -/
  defined_iff : ∀ {a b c : Obj} (g : Hom b c) (f : Hom a b),
    (∃ h, Comp g f h) ↔ ∀ v, ¬ (supp g v = true ∧ supp f v = true)
  /-- `|g ∘ f| = |g| ⊎ |f|`. -/
  supp_comp : ∀ {a b c : Obj} {g : Hom b c} {f : Hom a b} {h : Hom a c}, Comp g f h →
    ∀ v, supp h v = true ↔ (supp g v = true ∨ supp f v = true)
  /-- `|id| = ∅`. -/
  supp_id : ∀ (a : Obj) (v : Nat), supp (id a) v = false
  /-- Support translation `π • f`. -/
  tr : {a b : Obj} → Perm → Hom a b → Hom a b
  /-- (2) `π • (g ∘ f) = π • g ∘ π • f`. -/
  tr_comp : ∀ {a b c : Obj} (π : Perm) {g : Hom b c} {f : Hom a b} {h : Hom a c},
    Comp g f h → Comp (tr π g) (tr π f) (tr π h)
  /-- (3), (5) a translation fixing the support does nothing. -/
  tr_fix : ∀ {a b : Obj} (π : Perm) (f : Hom a b), (∀ v, supp f v = true → π.f v = v) →
    tr π f = f
  /-- (4) translations compose. -/
  tr_mul : ∀ {a b : Obj} (π σ : Perm) (f : Hom a b), tr π (tr σ f) = tr (π.mul σ) f
  /-- (6) `|π • f| = π(|f|)`. -/
  supp_tr : ∀ {a b : Obj} (π : Perm) (f : Hom a b) (v : Nat), supp (tr π f) v = supp f (π.g v)

namespace SPreCat

variable (𝒮 : SPreCat.{u, v})

/-- **Support equivalence** `f ≏ g` (TR-580 Def 3.4). -/
def SuppEquiv {a b : 𝒮.Obj} (f g : 𝒮.Hom a b) : Prop := ∃ π, 𝒮.tr π f = g

variable {𝒮}

theorem SuppEquiv.refl {a b : 𝒮.Obj} (f : 𝒮.Hom a b) : 𝒮.SuppEquiv f f :=
  ⟨Perm.one, 𝒮.tr_fix _ _ (fun _ _ => rfl)⟩

theorem SuppEquiv.symm {a b : 𝒮.Obj} {f g : 𝒮.Hom a b} (h : 𝒮.SuppEquiv f g) :
    𝒮.SuppEquiv g f := by
  obtain ⟨π, e⟩ := h
  refine ⟨π.inv, ?_⟩
  rw [← e, 𝒮.tr_mul]
  exact 𝒮.tr_fix _ _ (fun v _ => π.gf v)

theorem SuppEquiv.trans {a b : 𝒮.Obj} {f g k : 𝒮.Hom a b} (h₁ : 𝒮.SuppEquiv f g)
    (h₂ : 𝒮.SuppEquiv g k) : 𝒮.SuppEquiv f k := by
  obtain ⟨π, e₁⟩ := h₁
  obtain ⟨σ, e₂⟩ := h₂
  exact ⟨σ.mul π, by rw [← 𝒮.tr_mul, e₁, e₂]⟩

/-- A translation can be undone. -/
theorem tr_inv {a b : 𝒮.Obj} (π : Perm) (f : 𝒮.Hom a b) : 𝒮.tr π.inv (𝒮.tr π f) = f := by
  rw [𝒮.tr_mul]
  exact 𝒮.tr_fix _ _ (fun v _ => π.gf v)

/-- A translation undoes its inverse: `π • (π⁻¹ • f) = f`. -/
theorem tr_tr_inv {a b : 𝒮.Obj} (π : Perm) (f : 𝒮.Hom a b) : 𝒮.tr π (𝒮.tr π.inv f) = f := by
  rw [𝒮.tr_mul]
  exact 𝒮.tr_fix _ _ (fun v _ => π.fg v)

/-- Translation fixes identities: `π • id a = id a`. -/
theorem tr_id (π : Perm) (a : 𝒮.Obj) : 𝒮.tr π (𝒮.id a) = 𝒮.id a :=
  𝒮.tr_fix _ _ (fun v hv => by rw [𝒮.supp_id] at hv; nomatch hv)

/-- **IPO sliding** (TR-580 Prop 3.10(5)): IPOs are preserved by support
    translation. -/
theorem ipo_tr {H I₀ I₁ J : 𝒮.Obj} {f₀ : 𝒮.Hom H I₀} {f₁ : 𝒮.Hom H I₁}
    {h₀ : 𝒮.Hom I₀ J} {h₁ : 𝒮.Hom I₁ J} (π : Perm) (h : 𝒮.IsIPO f₀ f₁ h₀ h₁) :
    𝒮.IsIPO (𝒮.tr π f₀) (𝒮.tr π f₁) (𝒮.tr π h₀) (𝒮.tr π h₁) := by
  obtain ⟨⟨x, hx₀, hx₁⟩, hrpo⟩ := h
  refine ⟨⟨𝒮.tr π x, 𝒮.tr_comp π hx₀, 𝒮.tr_comp π hx₁⟩, ?_⟩
  intro k
  obtain ⟨K, k₀, k₁, kh, ⟨y, hy₀, hy₁⟩, kc₀, kc₁⟩ := k
  -- pull the relative bound back along `π⁻¹`
  have py₀ := 𝒮.tr_comp π.inv hy₀
  have py₁ := 𝒮.tr_comp π.inv hy₁
  have pc₀ := 𝒮.tr_comp π.inv kc₀
  have pc₁ := 𝒮.tr_comp π.inv kc₁
  rw [tr_inv π f₀] at py₀
  rw [tr_inv π f₁] at py₁
  rw [tr_inv π h₀] at pc₀
  rw [tr_inv π h₁] at pc₁
  obtain ⟨j, ⟨hj₀, hj₁, hj⟩, huniq⟩ :=
    hrpo ⟨K, 𝒮.tr π.inv k₀, 𝒮.tr π.inv k₁, 𝒮.tr π.inv kh, ⟨𝒮.tr π.inv y, py₀, py₁⟩, pc₀, pc₁⟩
  have hj₀' : 𝒮.Comp j h₀ (𝒮.tr π.inv k₀) := hj₀
  have hj₁' : 𝒮.Comp j h₁ (𝒮.tr π.inv k₁) := hj₁
  have hj' : 𝒮.Comp (𝒮.tr π.inv kh) j (𝒮.id J) := hj
  -- push the mediator forward along `π`
  have m₀ := 𝒮.tr_comp π hj₀'
  have m₁ := 𝒮.tr_comp π hj₁'
  have m := 𝒮.tr_comp π hj'
  rw [tr_tr_inv π k₀] at m₀
  rw [tr_tr_inv π k₁] at m₁
  rw [tr_tr_inv π kh, tr_id π J] at m
  refine ⟨𝒮.tr π j, ⟨m₀, m₁, m⟩, ?_⟩
  intro j' ⟨hj'₀, hj'₁, hj'⟩
  have e₀ : 𝒮.Comp j' (𝒮.tr π h₀) k₀ := hj'₀
  have e₁ : 𝒮.Comp j' (𝒮.tr π h₁) k₁ := hj'₁
  have e : 𝒮.Comp kh j' (𝒮.id J) := hj'
  have q₀ := 𝒮.tr_comp π.inv e₀
  have q₁ := 𝒮.tr_comp π.inv e₁
  have q := 𝒮.tr_comp π.inv e
  rw [tr_inv π h₀] at q₀
  rw [tr_inv π h₁] at q₁
  rw [tr_id π.inv J] at q
  have hu := huniq (𝒮.tr π.inv j') ⟨q₀, q₁, q⟩
  rw [← hu, tr_tr_inv π j']

/-- **A fresh renaming**: a permutation fixing a finite set of the supply
    pointwise and sending everything else below `M` to `N` or beyond. -/
theorem exists_fresh (fix : Nat → Bool) (F : Nat) (hF : ∀ v, fix v = true → v < F)
    (M N : Nat) : ∃ π : Perm, (∀ v, fix v = true → π.f v = v) ∧
      ∀ v, v < M → fix v = false → N ≤ π.f v := by
  have hFB : F ≤ F + M + N := Nat.le_trans (Nat.le_add_right F M) (Nat.le_add_right (F + M) N)
  have hMB : M ≤ F + M + N := Nat.le_trans (Nat.le_add_left M F) (Nat.le_add_right (F + M) N)
  refine ⟨Perm.fresh fix M (F + M + N) hMB, ?_, ?_⟩
  · intro v hv
    show Perm.swapFresh fix M (F + M + N) v = v
    unfold Perm.swapFresh
    have h₁ : ¬ (v < M ∧ fix v = false) := fun h => nomatch hv.symm.trans h.2
    have h₂ : ¬ (F + M + N ≤ v ∧ v - (F + M + N) < M ∧ fix (v - (F + M + N)) = false) :=
      fun h => Nat.not_le.mpr (Nat.lt_of_lt_of_le (hF v hv) hFB) h.1
    rw [if_neg h₁, if_neg h₂]
  · intro v hvM hv
    show N ≤ Perm.swapFresh fix M (F + M + N) v
    unfold Perm.swapFresh
    rw [if_pos ⟨hvM, hv⟩]
    exact Nat.le_trans (Nat.le_add_left N (F + M)) (Nat.le_add_left (F + M + N) v)

end SPreCat

/-- `f ≏ g`: `g` is a translate of `f` (`SPreCat.SuppEquiv`), the
    precategory left implicit; the symbol of `Bg.SupportEquiv`. -/
scoped syntax:50 term:51 " ≏ " term:51 : term

scoped macro_rules
  | `($f ≏ $g) => `(SPreCat.SuppEquiv _ $f $g)

@[scoped app_unexpander SPreCat.SuppEquiv]
def unexpandSuppEquiv : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $f $g) => `($f ≏ $g)
  | _ => throw ()

end Bigraph.Concrete

