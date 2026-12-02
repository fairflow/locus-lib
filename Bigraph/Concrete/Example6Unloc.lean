/-
  **Without locations, `a ∼̇ b`** (TR-580 Example 6, p. 30,
  §5, with Def 7.9, Construction 7.11 and
  Thm 7.12, §7).  `Example6.lean` proves the located half of the example
  (`a ≁ b`) and the second unlocated half (`C ∘ a ≁̇ C ∘ b`).  This module
  proves the first unlocated half, TR-580's claim that `a ∼̇ b`, and
  so that bisimilarity on unlocated transitions is not a congruence.

  **The bisimulation.**  Relate two agents `x, y : 0 → n` when every
  `K`-node of each lies directly in a root, and their `K`-nodes are in
  bijection (`Rel`).  No other shape is asked for: the argument below never
  looks at the rest of the agent.  `(a, b)` is related, and `Rel` is
  closed under support translation.

  **The transitions.**  A transition `x —L▷ x'` is an IPO `(L, D)` for
  `(x, r)`, `r` a `K`-atom at a node `v`, with `D` active and
  `x' ≏ D ∘ r'`, `r'` an `L`-atom.  Two cases.

  1. `v` is a node of `x`.  It is a `K` (the bound `L ∘ x = D ∘ r` says
     so), and `x = D_x ∘ r` with `D_x` the agent with `v` cut out and a
     site in its place (`excise`).  Then `(id, D_x)` is a PUSHOUT for
     `(x, r)`, by right cancellation of the atom (`pushout_old`).
  2. `v` is not a node of `x`.  Then `(id_n ⊗ K_v, x ⊗ id_1)` is a pushout
     for `(x, r)` (`pushout_new`): a bound `(L', D')` factors through it by
     cutting `v` out of `L'`, and the factorisation is unique since
     `id_n ⊗ K_v` is right-cancellable.

  In any precategory an IPO for a span with a pushout is that pushout
  followed by an iso (`iso_of_pushout_ipo`), and a pushout followed by an
  iso is again a pushout, hence an IPO (`pushout_iso`, `ipo_of_pushout`).
  So every label of `x` is `ι ∘ g₀` with `ι` an iso and `g₀` the pushout's
  first leg, which is `id_n` in case 1 and `id_n ⊗ K_v` in case 2; neither
  depends on `x`.  For a related `y`, the same construction gives a
  pushout `(g₀, A_y)` for `(y, r_y)` (in case 1 at the `K`-node of `y`
  matched to `v`; in case 2 at `v` itself, which is not a node of `y`
  because `L ∘ y` is defined), hence an IPO `(L, ι ∘ A_y)`, and the
  transition `y —L▷ y'` with the SAME label (`match_of_pushouts`).  An iso
  has no nodes, so composing with it changes no control: the reacta lose
  the matched `K`s (case 1) or none (case 2), and stay related.

  This is TR-580's remark after Construction 7.11 at work: when `A₀` and
  `A₁` are both epi, the IPO is unique, and in fact
  a pushout.  Only the
  pushouts are constructed here, not the whole family of Construction 7.11.
-/
import Bigraph.Concrete.Example6

set_option autoImplicit false

namespace Bigraph.Concrete

namespace Example6

/-! ## Pushouts in a precategory -/

section Pushouts

universe u v

variable (𝒞 : PreCat.{u, v})

/-- `r` is **right-cancellable**: `f ∘ r = g ∘ r` forces `f = g`. -/
def RCancel {H I : 𝒞.Obj} (r : 𝒞.Hom H I) : Prop :=
  ∀ {K : 𝒞.Obj} (f g : 𝒞.Hom I K) (x : 𝒞.Hom H K), 𝒞.Comp f r x → 𝒞.Comp g r x → f = g

/-- **A pushout** for `(f₀, f₁)`: a bound `(g₀, g₁)` through which every bound `(k₀, k₁)` factors
    uniquely, `kᵢ = h ∘ gᵢ`. -/
def IsPushout {H I₀ I₁ J : 𝒞.Obj} (f₀ : 𝒞.Hom H I₀) (f₁ : 𝒞.Hom H I₁) (g₀ : 𝒞.Hom I₀ J)
    (g₁ : 𝒞.Hom I₁ J) : Prop :=
  𝒞.IsBound f₀ f₁ g₀ g₁ ∧
    ∀ {K : 𝒞.Obj} (k₀ : 𝒞.Hom I₀ K) (k₁ : 𝒞.Hom I₁ K), 𝒞.IsBound f₀ f₁ k₀ k₁ →
      ∃ h, (𝒞.Comp h g₀ k₀ ∧ 𝒞.Comp h g₁ k₁) ∧ ∀ h', 𝒞.Comp h' g₀ k₀ → 𝒞.Comp h' g₁ k₁ → h' = h

variable {𝒞}

/-- An identity is right-cancellable. -/
theorem rcancel_id (I : 𝒞.Obj) : RCancel 𝒞 (𝒞.id I) :=
  fun f g _ hf hg => (𝒞.comp_fun hf (𝒞.id_right f)).symm.trans (𝒞.comp_fun hg (𝒞.id_right g))

/-- **A pushout is an IPO**: the mediator to a relative bound `(k₀, k₁, k)` is the
    factorisation of `(k₀, k₁)`, and `k ∘ h = id` since both factor `(g₀, g₁)` through
    itself. -/
theorem ipo_of_pushout {H I₀ I₁ J : 𝒞.Obj} {f₀ : 𝒞.Hom H I₀} {f₁ : 𝒞.Hom H I₁}
    {g₀ : 𝒞.Hom I₀ J} {g₁ : 𝒞.Hom I₁ J} (hP : IsPushout 𝒞 f₀ f₁ g₀ g₁) :
    𝒞.IsIPO f₀ f₁ g₀ g₁ := by
  obtain ⟨hb, hfac⟩ := hP
  refine ⟨hb, ?_⟩
  intro k
  obtain ⟨K, k₀, k₁, kh, kb, kc₀, kc₁⟩ := k
  obtain ⟨j, ⟨hj₀, hj₁⟩, hju⟩ := hfac k₀ k₁ kb
  obtain ⟨e, -, heu⟩ := hfac g₀ g₁ hb
  obtain ⟨khj, hkhj, hkhj₀⟩ := PreCat.comp_assoc_left_exists hj₀ kc₀
  have hkhj₁ : 𝒞.Comp khj g₁ g₁ := PreCat.comp_assoc_left hj₁ kc₁ hkhj
  have e₁ : khj = e := heu khj hkhj₀ hkhj₁
  have e₂ : 𝒞.id J = e := heu _ (𝒞.id_left g₀) (𝒞.id_left g₁)
  refine ⟨j, ⟨hj₀, hj₁, ?_⟩, fun j' hj' => hju j' hj'.1 hj'.2.1⟩
  show 𝒞.Comp kh j (𝒞.id J)
  rw [e₂, ← e₁]
  exact hkhj

/-- **A pushout followed by an iso is a pushout**: if `(g₀, g₁)` is a pushout for
    `(f₀, f₁)` and `ι` is an iso with inverse `κ`, then `(ι ∘ g₀, ι ∘ g₁)` is one too, given
    that it is a bound. -/
theorem pushout_iso {H I₀ I₁ J J' : 𝒞.Obj} {f₀ : 𝒞.Hom H I₀} {f₁ : 𝒞.Hom H I₁}
    {g₀ : 𝒞.Hom I₀ J} {g₁ : 𝒞.Hom I₁ J} {g₀' : 𝒞.Hom I₀ J'} {g₁' : 𝒞.Hom I₁ J'}
    {ι : 𝒞.Hom J J'} {κ : 𝒞.Hom J' J} (hP : IsPushout 𝒞 f₀ f₁ g₀ g₁)
    (h₀ : 𝒞.Comp ι g₀ g₀') (h₁ : 𝒞.Comp ι g₁ g₁') (hικ : 𝒞.Comp ι κ (𝒞.id J'))
    (hκι : 𝒞.Comp κ ι (𝒞.id J)) (hb : 𝒞.IsBound f₀ f₁ g₀' g₁') :
    IsPushout 𝒞 f₀ f₁ g₀' g₁' := by
  obtain ⟨-, hfac⟩ := hP
  refine ⟨hb, ?_⟩
  intro K k₀ k₁ kb
  obtain ⟨h, ⟨hh₀, hh₁⟩, hhu⟩ := hfac k₀ k₁ kb
  obtain ⟨hκ, hhκ, hhκι⟩ := PreCat.comp_assoc_left_exists hκι (𝒞.id_right h)
  refine ⟨hκ, ⟨PreCat.comp_assoc_right hhκι hh₀ h₀, PreCat.comp_assoc_right hhκι hh₁ h₁⟩, ?_⟩
  intro h'' e₀ e₁
  obtain ⟨h''ι, hh''ι, hh''ι₀⟩ := PreCat.comp_assoc_left_exists h₀ e₀
  have hh''ι₁ : 𝒞.Comp h''ι g₁ k₁ := PreCat.comp_assoc_left h₁ e₁ hh''ι
  have e : h''ι = h := hhu h''ι hh''ι₀ hh''ι₁
  have h3 : 𝒞.Comp h''ι κ h'' := PreCat.comp_assoc_left hικ (𝒞.id_right h'') hh''ι
  rw [e] at h3
  exact 𝒞.comp_fun h3 hhκ

/-- **An IPO for a span with a pushout is the pushout followed by an iso**:
    if `(g₀, g₁)` is a pushout and `(c₀, c₁)` an IPO for `(f₀, f₁)`, the factorisation `ι` of
    `(c₀, c₁)` through `(g₀, g₁)` is an iso, its inverse `κ` the IPO's mediator to the
    relative bound `(g₀, g₁, ι)`.
    $$\frac{\vec g\ \text{pushout for}\ \vec f \qquad \vec c\ \text{IPO for}\ \vec f}
      {\exists \iota\,\kappa.\ c_i = \iota \circ g_i,\ \iota \circ \kappa = \mathrm{id},\
        \kappa \circ \iota = \mathrm{id}}$$ -/
theorem iso_of_pushout_ipo {H I₀ I₁ J J' : 𝒞.Obj} {f₀ : 𝒞.Hom H I₀} {f₁ : 𝒞.Hom H I₁}
    {g₀ : 𝒞.Hom I₀ J} {g₁ : 𝒞.Hom I₁ J} {c₀ : 𝒞.Hom I₀ J'} {c₁ : 𝒞.Hom I₁ J'}
    (hP : IsPushout 𝒞 f₀ f₁ g₀ g₁) (hI : 𝒞.IsIPO f₀ f₁ c₀ c₁) :
    ∃ (ι : 𝒞.Hom J J') (κ : 𝒞.Hom J' J), 𝒞.Comp ι g₀ c₀ ∧ 𝒞.Comp ι g₁ c₁ ∧
      𝒞.Comp ι κ (𝒞.id J') ∧ 𝒞.Comp κ ι (𝒞.id J) := by
  obtain ⟨hb, hfac⟩ := hP
  obtain ⟨hcb, hrpo⟩ := hI
  obtain ⟨ι, ⟨hι₀, hι₁⟩, -⟩ := hfac c₀ c₁ hcb
  obtain ⟨κ, ⟨hκ₀, hκ₁, hικ⟩, -⟩ := hrpo ⟨J, g₀, g₁, ι, hb, hι₀, hι₁⟩
  obtain ⟨κι, hκι, hκι₀⟩ := PreCat.comp_assoc_left_exists hι₀ hκ₀
  have hκι₁ : 𝒞.Comp κι g₁ g₁ := PreCat.comp_assoc_left hι₁ hκ₁ hκι
  obtain ⟨e, -, heu⟩ := hfac g₀ g₁ hb
  have e₁ : κι = e := heu κι hκι₀ hκι₁
  have e₂ : 𝒞.id J = e := heu _ (𝒞.id_left g₀) (𝒞.id_left g₁)
  refine ⟨ι, κ, hι₀, hι₁, hικ, ?_⟩
  rw [e₂, ← e₁]
  exact hκι

/-- **A pushout from right cancellation**: a commuting square `g₀ ∘ f₀ =
    g₁ ∘ f₁` is a pushout if `g₀` and `f₁` are right-cancellable and every
    bound's first leg factors through `g₀`. -/
theorem pushout_of_rcancel {H I₀ I₁ J : 𝒞.Obj} {f₀ : 𝒞.Hom H I₀} {f₁ : 𝒞.Hom H I₁}
    {g₀ : 𝒞.Hom I₀ J} {g₁ : 𝒞.Hom I₁ J} {z : 𝒞.Hom H J}
    (h₀ : 𝒞.Comp g₀ f₀ z) (h₁ : 𝒞.Comp g₁ f₁ z) (rc₀ : RCancel 𝒞 g₀) (rc₁ : RCancel 𝒞 f₁)
    (fac : ∀ {K : 𝒞.Obj} (k₀ : 𝒞.Hom I₀ K) (k₁ : 𝒞.Hom I₁ K), 𝒞.IsBound f₀ f₁ k₀ k₁ →
      ∃ h, 𝒞.Comp h g₀ k₀) :
    IsPushout 𝒞 f₀ f₁ g₀ g₁ := by
  refine ⟨⟨z, h₀, h₁⟩, ?_⟩
  intro K k₀ k₁ kb
  obtain ⟨h, hh₀⟩ := fac k₀ k₁ kb
  obtain ⟨y, hy₀, hy₁⟩ := kb
  have hz : 𝒞.Comp h z y := PreCat.comp_assoc_right hh₀ hy₀ h₀
  obtain ⟨hg₁, hhg₁, hhg₁f⟩ := PreCat.comp_assoc_left_exists h₁ hz
  have e : hg₁ = k₁ := rc₁ _ _ _ hhg₁f hy₁
  rw [e] at hhg₁
  exact ⟨h, ⟨hh₀, hhg₁⟩, fun h' e₀ _ => rc₀ _ _ _ e₀ hh₀⟩

end Pushouts

/-! ## Place graphs: cutting out an atom, and `id ⊗ K` -/

section PlaceGraphs

variable {Ctrl : Type} {S : Sig Ctrl}

/-- Every site of `A` lies directly in a root. -/
def SitesAtRoots {m n : Nat} (A : PlG S m n) : Prop := ∀ i, ∃ j, A.prnt (.inl i) = .inr j

/-- `A` has no nodes. -/
def NodeFree {m n : Nat} (A : PlG S m n) : Prop := ∀ u, A.ctrl u = none

/-- A place graph without nodes puts its sites in roots. -/
theorem sitesAtRoots_of_nodeFree {m n : Nat} {A : PlG S m n} (h : NodeFree A) :
    SitesAtRoots A := by
  intro i
  cases hp : A.prnt (.inl i) with
  | inl u => exact absurd (h u) (A.closed (.inl i) u (fun _ e => nomatch e) hp)
  | inr j => exact ⟨j, rfl⟩

/-- Anything is disjoint from a place graph without nodes. -/
theorem disjoint_of_nodeFree {m n n' p : Nat} {A : PlG S m n} {B : PlG S n' p}
    (h : NodeFree B) : A.Disjoint B :=
  fun u hu => hu.2 (h u)

/-- **An iso has no nodes**: if `ι ∘ κ = id` then `ι` has none. -/
theorem nodeFree_of_comp_id {k l : Nat} {ι : PlG S l k} {κ : PlG S k l}
    (h : ∃ hd : κ.Disjoint ι, PlG.id k = ι.comp κ hd) : NodeFree ι := by
  obtain ⟨hd, e⟩ := h
  intro u
  have h1 : (PlG.id k : PlG S k k).ctrl u = (ι.comp κ hd).ctrl u :=
    congrArg (fun A : PlG S k k => A.ctrl u) e
  cases hκ : κ.ctrl u with
  | some c =>
      have h2 : PlG.compCtrl ι κ u = some c := PlG.compCtrl_of_some ι κ hκ
      exact nomatch h1.trans h2
  | none => exact (PlG.compCtrl_of_none ι κ hκ).symm.trans h1.symm

/-- The controls of a composite, at a node of the inner factor. -/
theorem ctrl_comp_some {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {u : Nat} {c : Ctrl} (h : A.ctrl u = some c) : (B.comp A hd).ctrl u = some c :=
  PlG.compCtrl_of_some B A h

/-- The controls of a composite, off the inner factor. -/
theorem ctrl_comp_none {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {u : Nat} (h : A.ctrl u = none) : (B.comp A hd).ctrl u = B.ctrl u :=
  PlG.compCtrl_of_none B A h

/-- The parents of a composite, at a node of the inner factor. -/
theorem prnt_comp_some {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {u : Nat} {c : Ctrl} (h : A.ctrl u = some c) :
    (B.comp A hd).prnt (.inr u) = PlG.lift B (A.prnt (.inr u)) :=
  PlG.compPrnt_of_some B A h

/-- The parents of a composite, off the inner factor. -/
theorem prnt_comp_none {m n p : Nat} {A : PlG S m n} {B : PlG S n p} (hd : A.Disjoint B)
    {u : Nat} (h : A.ctrl u = none) : (B.comp A hd).prnt (.inr u) = B.prnt (.inr u) :=
  PlG.compPrnt_of_none B A h

/-- **Sites in roots compose**: if `A` and `B` put their sites in roots, so
    does `B ∘ A`. -/
theorem sitesAtRoots_comp {m n p : Nat} {A : PlG S m n} {B : PlG S n p} {hd : A.Disjoint B}
    (hA : SitesAtRoots A) (hB : SitesAtRoots B) : SitesAtRoots (B.comp A hd) := by
  intro i
  obtain ⟨j, hj⟩ := hA i
  obtain ⟨k, hk⟩ := hB j
  refine ⟨k, ?_⟩
  show PlG.lift B (A.prnt (.inl i)) = _
  rw [hj]
  exact hk

/-- **`id_m ⊗ c_v`**: the `m` sites each in its own root, and one more root
    holding the single node `v`, with control `c`.  For `m = 0` it is the
    atom `c_v`. -/
def extAtom (m : Nat) (c : Ctrl) (v : Nat) : PlG S m (m + 1) where
  ctrl := fun u => if u = v then some c else none
  prnt := fun
    | .inl s => .inr s.castSucc
    | .inr u => if u = v then .inr (Fin.last m) else .inl u
  bound := v + 1
  bound_spec := by
    intro u hu
    show (if u = v then some c else none) = none
    rw [if_neg (Nat.ne_of_gt hu)]
  bound_tight := .inr (by
    show (if v + 1 - 1 = v then some c else none) ≠ none
    rw [if_pos (Nat.add_sub_cancel v 1)]
    exact fun h => nomatch h)
  junk := by
    intro u hu
    show (if u = v then (.inr (Fin.last m) : Nat ⊕ Fin (m + 1)) else .inl u) = .inl u
    have hu' : (if u = v then some c else none) = none := hu
    if h : u = v then
      rw [if_pos h] at hu'
      exact nomatch hu'
    else
      rw [if_neg h]
  closed := by
    intro w u hw hp
    cases w with
    | inl s => exact nomatch hp
    | inr x =>
        have hx : (if x = v then some c else none) ≠ none := hw x rfl
        have hp' : (if x = v then (.inr (Fin.last m) : Nat ⊕ Fin (m + 1)) else .inl x) =
            .inl u := hp
        if h : x = v then
          rw [if_pos h] at hp'
          exact nomatch hp'
        else
          rw [if_neg h] at hx
          exact absurd rfl hx
  acyclic := by
    refine ⟨fun _ => 0, ?_⟩
    intro x u hx hp
    have hx : (if x = v then some c else none) ≠ none := hx
    have hp' : (if x = v then (.inr (Fin.last m) : Nat ⊕ Fin (m + 1)) else .inl x) = .inl u := hp
    if h : x = v then
      rw [if_pos h] at hp'
      exact nomatch hp'
    else
      rw [if_neg h] at hx
      exact absurd rfl hx
  atomic := by
    intro w u _ hw hp _
    cases w with
    | inl s => exact nomatch hp
    | inr x =>
        have hx : (if x = v then some c else none) ≠ none := hw x rfl
        have hp' : (if x = v then (.inr (Fin.last m) : Nat ⊕ Fin (m + 1)) else .inl x) =
            .inl u := hp
        if h : x = v then
          rw [if_pos h] at hp'
          exact nomatch hp'
        else
          rw [if_neg h] at hx
          exact absurd rfl hx

/-- `v` is the node of `extAtom m c v`, with control `c`. -/
theorem extAtom_ctrl_self (m : Nat) (c : Ctrl) (v : Nat) :
    (extAtom (S := S) m c v).ctrl v = some c :=
  if_pos rfl

/-- `extAtom m c v` has no node other than `v`. -/
theorem extAtom_ctrl_ne (m : Nat) (c : Ctrl) {u v : Nat} (h : u ≠ v) :
    (extAtom (S := S) m c v).ctrl u = none :=
  if_neg h

/-- The node `v` lies in the last root of `extAtom m c v`. -/
theorem extAtom_prnt_self (m : Nat) (c : Ctrl) (v : Nat) :
    (extAtom (S := S) m c v).prnt (.inr v) = .inr (Fin.last m) :=
  if_pos rfl

/-- A non-node of `extAtom m c v` is its own parent. -/
theorem extAtom_prnt_ne (m : Nat) (c : Ctrl) {u v : Nat} (h : u ≠ v) :
    (extAtom (S := S) m c v).prnt (.inr u) = .inl u :=
  if_neg h

/-- `extAtom m c v` composes under any place graph without the node `v`. -/
theorem extAtom_disjoint {m n' p : Nat} {c : Ctrl} {v : Nat} {B : PlG S n' p}
    (h : B.ctrl v = none) : (extAtom m c v).Disjoint B := by
  intro u ⟨hE, hB⟩
  if e : u = v then
    rw [e] at hB
    exact hB h
  else
    exact hE (extAtom_ctrl_ne m c e)

/-- Any place graph without the node `v` composes under `extAtom m c v`. -/
theorem disjoint_extAtom {m n : Nat} {c : Ctrl} {v : Nat} {A : PlG S m n}
    (h : A.ctrl v = none) : A.Disjoint (extAtom n c v) := by
  intro u ⟨hA, hE⟩
  if e : u = v then
    rw [e] at hA
    exact hA h
  else
    exact hE (extAtom_ctrl_ne n c e)

/-- **`id_m ⊗ c_v` is right-cancellable** in `´PLG`: a place graph
    `f : m + 1 → n` without the node `v` is determined by
    `f ∘ (id_m ⊗ c_v)`, which has no barren root.
    $$\frac{f \circ (\mathrm{id}_m \otimes c_v) = g \circ (\mathrm{id}_m \otimes c_v)}{f = g}$$ -/
theorem extAtom_rcancel {m n : Nat} {c : Ctrl} {v : Nat} {f g : PlG S (m + 1) n}
    (hf : (extAtom m c v).Disjoint f) (hg : (extAtom m c v).Disjoint g)
    (h : f.comp (extAtom m c v) hf = g.comp (extAtom m c v) hg) : f = g := by
  have off : ∀ k : PlG S (m + 1) n, (extAtom m c v).Disjoint k → k.ctrl v = none := by
    intro k hk
    cases e : k.ctrl v with
    | none => rfl
    | some _ =>
        refine absurd ⟨?_, ?_⟩ (hk v)
        · show (extAtom (S := S) m c v).ctrl v ≠ none
          rw [extAtom_ctrl_self]
          exact fun h => nomatch h
        · show k.ctrl v ≠ none
          rw [e]
          exact fun h => nomatch h
  have hfv := off f hf
  have hgv := off g hg
  apply PlG.ext
  · funext u
    if hu : u = v then
      rw [hu, hfv, hgv]
    else
      have h1 : (f.comp _ hf).ctrl u = (g.comp _ hg).ctrl u :=
        congrArg (fun A : PlG S m n => A.ctrl u) h
      rwa [ctrl_comp_none hf (extAtom_ctrl_ne m c hu),
        ctrl_comp_none hg (extAtom_ctrl_ne m c hu)] at h1
  · funext w
    cases w with
    | inl s =>
        if hs : s.val < m then
          have h1 : (f.comp _ hf).prnt (.inl ⟨s.val, hs⟩) =
              (g.comp _ hg).prnt (.inl ⟨s.val, hs⟩) :=
            congrArg (fun A : PlG S m n => A.prnt (.inl ⟨s.val, hs⟩)) h
          have h2 : f.prnt (.inl (⟨s.val, hs⟩ : Fin m).castSucc) =
              g.prnt (.inl (⟨s.val, hs⟩ : Fin m).castSucc) := h1
          have e : (⟨s.val, hs⟩ : Fin m).castSucc = s := Fin.ext rfl
          rw [e] at h2
          exact h2
        else
          have e : Fin.last m = s :=
            Fin.ext (Nat.le_antisymm (Nat.not_lt.mp hs) (Nat.le_of_lt_succ s.isLt))
          have h1 : (f.comp _ hf).prnt (.inr v) = (g.comp _ hg).prnt (.inr v) :=
            congrArg (fun A : PlG S m n => A.prnt (.inr v)) h
          rw [prnt_comp_some hf (extAtom_ctrl_self m c v),
            prnt_comp_some hg (extAtom_ctrl_self m c v), extAtom_prnt_self] at h1
          rw [← e]
          exact h1
    | inr u =>
        if hu : u = v then
          rw [hu, f.junk v hfv, g.junk v hgv]
        else
          have h1 : (f.comp _ hf).prnt (.inr u) = (g.comp _ hg).prnt (.inr u) :=
            congrArg (fun A : PlG S m n => A.prnt (.inr u)) h
          rwa [prnt_comp_none hf (extAtom_ctrl_ne m c hu),
            prnt_comp_none hg (extAtom_ctrl_ne m c hu)] at h1

/-- The place of `A` that a place of `excise A v` stands for: the new site
    `m` stands for the node `v`. -/
def exPlace (m v : Nat) : Fin (m + 1) ⊕ Nat → Fin m ⊕ Nat
  | .inl s => if h : s.val < m then .inl ⟨s.val, h⟩ else .inr v
  | .inr u => .inr u

/-- The controls of `excise A v`: `A`'s, without `v`. -/
def exCtrl {m n : Nat} (A : PlG S m n) (v u : Nat) : Option Ctrl :=
  if u = v then none else A.ctrl u

/-- The parents of `excise A v`: the new site where `v` was. -/
def exPrnt {m n : Nat} (A : PlG S m n) (v : Nat) : Fin (m + 1) ⊕ Nat → Nat ⊕ Fin n
  | .inl s => A.prnt (exPlace m v (.inl s))
  | .inr u => if u = v then .inl u else A.prnt (.inr u)

/-- A place of `excise A v` stands for a place of `A`, with the same
    parent. -/
theorem exPlace_spec {m n : Nat} (A : PlG S m n) {v : Nat} {c : Ctrl}
    (hv : A.ctrl v = some c) (w : Fin (m + 1) ⊕ Nat)
    (hw : ∀ x, w = .inr x → exCtrl A v x ≠ none) :
    exPrnt A v w = A.prnt (exPlace m v w) ∧ ∀ x, exPlace m v w = .inr x → A.ctrl x ≠ none := by
  cases w with
  | inl s =>
      refine ⟨rfl, fun x hx => ?_⟩
      have hx' : (if h : s.val < m then (.inl ⟨s.val, h⟩ : Fin m ⊕ Nat) else .inr v) = .inr x := hx
      if h : s.val < m then
        rw [dif_pos h] at hx'
        exact nomatch hx'
      else
        rw [dif_neg h] at hx'
        cases hx'
        rw [hv]
        exact fun e => nomatch e
  | inr u =>
      have hu : exCtrl A v u ≠ none := hw u rfl
      have hne : u ≠ v := fun e => hu (by
        show (if u = v then none else A.ctrl u) = none
        rw [if_pos e])
      have hc : exCtrl A v u = A.ctrl u := if_neg hne
      refine ⟨?_, fun x hx => ?_⟩
      · show (if u = v then .inl u else A.prnt (.inr u)) = A.prnt (.inr u)
        rw [if_neg hne]
      · cases hx
        rw [← hc]
        exact hu

/-- A node with an atomic control is nobody's parent. -/
theorem ne_of_atomic_parent {m n : Nat} (A : PlG S m n) {v : Nat} {c : Ctrl}
    (hv : A.ctrl v = some c) (hc : S.atomic c = true) (w : Fin m ⊕ Nat)
    (hw : ∀ x, w = .inr x → A.ctrl x ≠ none) {u : Nat} (hp : A.prnt w = .inl u) : u ≠ v := by
  intro e
  rw [e] at hp
  have h := A.atomic w v c hw hp hv
  rw [hc] at h
  exact nomatch h

/-- **Cutting out an atom**: `A` with its atomic node `v` removed and a new
    site `m` put where `v` was.  `excise A v ∘ (id_m ⊗ c_v) = A`
    (`excise_comp`). -/
def excise {m n : Nat} (A : PlG S m n) (v : Nat) {c : Ctrl} (hv : A.ctrl v = some c)
    (hc : S.atomic c = true) : PlG S (m + 1) n where
  ctrl := exCtrl A v
  prnt := exPrnt A v
  bound := tightBound (exCtrl A v) A.bound
  bound_spec := tightBound_spec _ _ (fun u hu => by
    show (if u = v then none else A.ctrl u) = none
    if h : u = v then
      rw [if_pos h]
    else
      rw [if_neg h]
      exact A.bound_spec u hu)
  bound_tight := tightBound_tight _ _
  junk := fun u hu => by
    show (if u = v then .inl u else A.prnt (.inr u)) = .inl u
    if h : u = v then
      rw [if_pos h]
    else
      rw [if_neg h]
      have hu' : (if u = v then none else A.ctrl u) = none := hu
      rw [if_neg h] at hu'
      exact A.junk u hu'
  closed := fun w u hw hp => by
    obtain ⟨e, hw'⟩ := exPlace_spec A hv w hw
    have hp' : A.prnt (exPlace m v w) = .inl u := e.symm.trans hp
    have hne := ne_of_atomic_parent A hv hc _ hw' hp'
    show (if u = v then none else A.ctrl u) ≠ none
    rw [if_neg hne]
    exact A.closed _ u hw' hp'
  acyclic := by
    obtain ⟨d, hd⟩ := A.acyclic
    refine ⟨d, fun z u hz hp => ?_⟩
    obtain ⟨e, hw'⟩ := exPlace_spec A hv (.inr z) (fun x hx => by cases hx; exact hz)
    exact hd z u (hw' z rfl) (e.symm.trans hp)
  atomic := fun w u c' hw hp hc' => by
    obtain ⟨e, hw'⟩ := exPlace_spec A hv w hw
    have hp' : A.prnt (exPlace m v w) = .inl u := e.symm.trans hp
    have hne := ne_of_atomic_parent A hv hc _ hw' hp'
    have hc'' : (if u = v then none else A.ctrl u) = some c' := hc'
    rw [if_neg hne] at hc''
    exact A.atomic _ u c' hw' hp' hc''

section Excise

variable {m n : Nat} (A : PlG S m n) {v : Nat} {c : Ctrl} (hv : A.ctrl v = some c)
  (hc : S.atomic c = true)

/-- `v` is not a node of `excise A v`. -/
theorem excise_ctrl_self : (excise A v hv hc).ctrl v = none := if_pos rfl

/-- Every other node of `A` is a node of `excise A v`. -/
theorem excise_ctrl_ne {u : Nat} (h : u ≠ v) : (excise A v hv hc).ctrl u = A.ctrl u := if_neg h

/-- Every other node of `A` keeps its parent in `excise A v`. -/
theorem excise_prnt_ne {u : Nat} (h : u ≠ v) :
    (excise A v hv hc).prnt (.inr u) = A.prnt (.inr u) :=
  if_neg h

/-- The old sites keep their parents in `excise A v`. -/
theorem excise_prnt_castSucc (s : Fin m) :
    (excise A v hv hc).prnt (.inl s.castSucc) = A.prnt (.inl s) := by
  have h : s.castSucc.val < m := s.isLt
  have e : exPlace m v (.inl s.castSucc) = .inl ⟨s.castSucc.val, h⟩ := dif_pos h
  exact congrArg A.prnt e

/-- The new site of `excise A v` has `v`'s parent. -/
theorem excise_prnt_last : (excise A v hv hc).prnt (.inl (Fin.last m)) = A.prnt (.inr v) := by
  have h : ¬ (Fin.last m).val < m := Nat.lt_irrefl m
  have e : exPlace m v (.inl (Fin.last m)) = .inr v := dif_neg h
  exact congrArg A.prnt e

/-- **`excise A v ∘ (id_m ⊗ c_v) = A`.** -/
theorem excise_comp (hd : (extAtom m c v).Disjoint (excise A v hv hc)) :
    (excise A v hv hc).comp (extAtom m c v) hd = A := by
  apply PlG.ext
  · funext u
    if h : u = v then
      rw [h, ctrl_comp_some hd (extAtom_ctrl_self m c v), hv]
    else
      rw [ctrl_comp_none hd (extAtom_ctrl_ne m c h), excise_ctrl_ne A hv hc h]
  · funext w
    cases w with
    | inl s =>
        show (excise A v hv hc).prnt (.inl s.castSucc) = A.prnt (.inl s)
        exact excise_prnt_castSucc A hv hc s
    | inr u =>
        if h : u = v then
          rw [h, prnt_comp_some hd (extAtom_ctrl_self m c v), extAtom_prnt_self]
          exact excise_prnt_last A hv hc
        else
          rw [prnt_comp_none hd (extAtom_ctrl_ne m c h), excise_prnt_ne A hv hc h]

/-- If `A` puts its sites and `v` in roots, `excise A v` puts its sites in
    roots. -/
theorem sitesAtRoots_excise (hA : SitesAtRoots A) {j : Fin n} (hj : A.prnt (.inr v) = .inr j) :
    SitesAtRoots (excise A v hv hc) := by
  intro i
  show ∃ k, A.prnt (exPlace m v (.inl i)) = .inr k
  if h : i.val < m then
    have e : exPlace m v (.inl i) = .inl ⟨i.val, h⟩ := dif_pos h
    rw [e]
    exact hA _
  else
    have e : exPlace m v (.inl i) = .inr v := dif_neg h
    rw [e]
    exact ⟨j, hj⟩

end Excise

/-- The parents of `A ⊗ id_1`: `A`'s roots are its first `n`. -/
def castR {n : Nat} : Nat ⊕ Fin n → Nat ⊕ Fin (n + 1)
  | .inl u => .inl u
  | .inr j => .inr j.castSucc

/-- `castR` keeps node parents. -/
theorem castR_inl {n : Nat} {x : Nat ⊕ Fin n} {u : Nat} (h : castR x = .inl u) : x = .inl u := by
  cases x with
  | inl u' =>
      have e : u' = u := Sum.inl.inj h
      rw [e]
  | inr j => exact nomatch h

/-- **`A ⊗ id_1`**, for an agent `A : 0 → n`: `A` beside one more root
    holding the single site. -/
def tensorId {n : Nat} (A : PlG S 0 n) : PlG S 1 (n + 1) where
  ctrl := A.ctrl
  prnt := fun
    | .inl _ => .inr (Fin.last n)
    | .inr u => castR (A.prnt (.inr u))
  bound := A.bound
  bound_spec := A.bound_spec
  bound_tight := A.bound_tight
  junk := fun u hu => by
    show castR (A.prnt (.inr u)) = .inl u
    rw [A.junk u hu]
    rfl
  closed := fun w u hw hp => by
    cases w with
    | inl _ => exact nomatch hp
    | inr z => exact A.closed (.inr z) u (fun x hx => hw x (by cases hx; rfl)) (castR_inl hp)
  acyclic := by
    obtain ⟨d, hd⟩ := A.acyclic
    exact ⟨d, fun z u hz hp => hd z u hz (castR_inl hp)⟩
  atomic := fun w u c hw hp hc => by
    cases w with
    | inl _ => exact nomatch hp
    | inr z =>
        exact A.atomic (.inr z) u c (fun x hx => hw x (by cases hx; rfl)) (castR_inl hp) hc

/-- `A ⊗ id_1` puts its site in a root. -/
theorem sitesAtRoots_tensorId {n : Nat} (A : PlG S 0 n) : SitesAtRoots (tensorId A) :=
  fun _ => ⟨Fin.last n, rfl⟩

/-- Reading a parent of `A` through `id_n ⊗ c_v` is `castR`. -/
theorem lift_extAtom {n : Nat} {c : Ctrl} {v : Nat} (x : Nat ⊕ Fin n) :
    PlG.lift (extAtom (S := S) n c v) x = castR x := by
  cases x <;> rfl

/-- **The square**: `(id_n ⊗ c_v) ∘ A = (A ⊗ id_1) ∘ c_v`, both `A ⊗ c_v`,
    for `v` not a node of `A`. -/
theorem square {n : Nat} (A : PlG S 0 n) {c : Ctrl} {v : Nat} (hA : A.ctrl v = none)
    (hd₁ : A.Disjoint (extAtom n c v)) (hd₂ : (extAtom 0 c v).Disjoint (tensorId A)) :
    (extAtom n c v).comp A hd₁ = (tensorId A).comp (extAtom 0 c v) hd₂ := by
  apply PlG.ext
  · funext u
    if h : u = v then
      rw [h, ctrl_comp_none hd₁ hA, ctrl_comp_some hd₂ (extAtom_ctrl_self 0 c v),
        extAtom_ctrl_self]
    else
      rw [ctrl_comp_none hd₂ (extAtom_ctrl_ne 0 c h)]
      show _ = A.ctrl u
      cases hAu : A.ctrl u with
      | some c' => exact ctrl_comp_some hd₁ hAu
      | none => rw [ctrl_comp_none hd₁ hAu, extAtom_ctrl_ne n c h]
  · funext w
    cases w with
    | inl s => exact s.elim0
    | inr u =>
        if h : u = v then
          rw [h, prnt_comp_none hd₁ hA, prnt_comp_some hd₂ (extAtom_ctrl_self 0 c v),
            extAtom_prnt_self, extAtom_prnt_self]
          rfl
        else
          rw [prnt_comp_none hd₂ (extAtom_ctrl_ne 0 c h)]
          show _ = castR (A.prnt (.inr u))
          cases hAu : A.ctrl u with
          | some c' =>
              rw [prnt_comp_some hd₁ hAu]
              exact lift_extAtom _
          | none =>
              rw [prnt_comp_none hd₁ hAu, extAtom_prnt_ne n c h, A.junk u hAu]
              rfl

end PlaceGraphs

/-! ## The relation -/

/-- `u` is a `K`-node of `A`. -/
def isK {m n : Nat} (A : PlG sig m n) (u : Nat) : Prop := A.ctrl u = some .K

/-- Every `K`-node of `A` lies directly in a root. -/
def RootK {m n : Nat} (A : PlG sig m n) : Prop :=
  ∀ u, isK A u → ∃ j, A.prnt (.inr u) = .inr j

/-- **Equinumerous**: a bijection between the elements of the supply
    satisfying `P` and those satisfying `Q`. -/
def EqP (P Q : Nat → Prop) : Prop :=
  ∃ f g : Nat → Nat, (∀ z, P z → Q (f z) ∧ g (f z) = z) ∧ (∀ z, Q z → P (g z) ∧ f (g z) = z)

/-- `EqP` is symmetric. -/
theorem EqP.symm {P Q : Nat → Prop} (h : EqP P Q) : EqP Q P :=
  let ⟨f, g, h₁, h₂⟩ := h
  ⟨g, f, h₂, h₁⟩

/-- `EqP` respects equivalence of predicates. -/
theorem EqP.congr {P Q P' Q' : Nat → Prop} (h : EqP P Q) (hP : ∀ z, P' z ↔ P z)
    (hQ : ∀ z, Q' z ↔ Q z) : EqP P' Q' := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  refine ⟨f, g, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨a, b⟩ := h₁ z ((hP z).mp hz)
    exact ⟨(hQ _).mpr a, b⟩
  · obtain ⟨a, b⟩ := h₂ z ((hQ z).mp hz)
    exact ⟨(hP _).mpr a, b⟩

/-- `EqP` survives renaming the supply on one side. -/
theorem EqP.perm {P Q : Nat → Prop} (h : EqP P Q) (σ : Perm) : EqP (fun z => P (σ.g z)) Q := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  refine ⟨fun z => f (σ.g z), fun z => σ.f (g z), fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨a, b⟩ := h₁ _ hz
    refine ⟨a, ?_⟩
    show σ.f (g (f (σ.g z))) = z
    rw [b, σ.fg]
  · obtain ⟨a, b⟩ := h₂ _ hz
    refine ⟨?_, ?_⟩
    · show P (σ.g (σ.f (g z)))
      rw [σ.gf]
      exact a
    · show f (σ.g (σ.f (g z))) = z
      rw [σ.gf]
      exact b

/-- **Removing a matched pair**: if `P v`, then `v` and its partner `u`
    can be removed from both sides. -/
theorem EqP.remove {P Q : Nat → Prop} {v : Nat} (h : EqP P Q) (hv : P v) :
    ∃ u, Q u ∧ EqP (fun z => P z ∧ z ≠ v) (fun z => Q z ∧ z ≠ u) := by
  obtain ⟨f, g, h₁, h₂⟩ := h
  refine ⟨f v, (h₁ v hv).1, f, g, fun z ⟨hz, hzv⟩ => ?_, fun z ⟨hz, hzu⟩ => ?_⟩
  · obtain ⟨a, b⟩ := h₁ z hz
    refine ⟨⟨a, fun e => hzv ?_⟩, b⟩
    rw [← b, e, (h₁ v hv).2]
  · obtain ⟨a, b⟩ := h₂ z hz
    refine ⟨⟨a, fun e => hzu ?_⟩, b⟩
    rw [← b, e]

/-- **The bisimulation**: every `K`-node of either agent lies directly in a
    root, and the two have equally many `K`-nodes. -/
def Rel : W.ARel := fun {I} (x y : PlG sig 0 I) => RootK x ∧ RootK y ∧ EqP (isK x) (isK y)

/-- The `K`-nodes of a composite are those of its factors. -/
theorem isK_comp {m n p : Nat} {A : PlG sig m n} {B : PlG sig n p} (hd : A.Disjoint B) (u : Nat) :
    isK (B.comp A hd) u ↔ isK A u ∨ isK B u := by
  constructor
  · intro h
    cases hA : A.ctrl u with
    | some c => exact .inl (hA.trans ((ctrl_comp_some hd hA).symm.trans h))
    | none => exact .inr ((ctrl_comp_none hd hA).symm.trans h)
  · rintro (h | h)
    · exact ctrl_comp_some hd h
    · have hB : B.ctrl u ≠ none := by
        rw [h]
        exact fun e => nomatch e
      exact (ctrl_comp_none hd (PlG.none_of_disjoint hd hB)).trans h

/-- **`K`-nodes in roots compose**, when the outer factor puts its sites in
    roots. -/
theorem rootK_comp {m n p : Nat} {A : PlG sig m n} {B : PlG sig n p} {hd : A.Disjoint B}
    (hA : RootK A) (hB : RootK B) (hBs : SitesAtRoots B) : RootK (B.comp A hd) := by
  intro u hu
  cases hAu : A.ctrl u with
  | some c =>
      have hK : isK A u := hAu.trans ((ctrl_comp_some hd hAu).symm.trans hu)
      obtain ⟨j, hj⟩ := hA u hK
      obtain ⟨k, hk⟩ := hBs j
      refine ⟨k, ?_⟩
      rw [prnt_comp_some hd hAu, hj]
      exact hk
  | none =>
      have hK : isK B u := (ctrl_comp_none hd hAu).symm.trans hu
      obtain ⟨j, hj⟩ := hB u hK
      exact ⟨j, (prnt_comp_none hd hAu).trans hj⟩

/-- A place graph without nodes has no `K`-node. -/
theorem not_isK_of_nodeFree {m n : Nat} {A : PlG sig m n} (h : NodeFree A) (u : Nat) :
    ¬ isK A u :=
  fun hu => nomatch (h u).symm.trans hu

/-- A place graph without nodes has its `K`-nodes in roots, vacuously. -/
theorem rootK_of_nodeFree {m n : Nat} {A : PlG sig m n} (h : NodeFree A) : RootK A :=
  fun u hu => absurd hu (not_isK_of_nodeFree h u)

/-- Translation keeps the `K`-nodes in roots. -/
theorem rootK_tr {m n : Nat} {A : PlG sig m n} (h : RootK A) (π : Perm) : RootK (A.tr π) := by
  intro u hu
  obtain ⟨j, hj⟩ := h (π.g u) hu
  refine ⟨j, ?_⟩
  show PlG.rename π (A.prnt (.inr (π.g u))) = _
  rw [hj]
  rfl

/-- The `K`-nodes of `excise A v` are those of `A` but `v`. -/
theorem isK_excise {m n : Nat} (A : PlG sig m n) {v : Nat} {c : Ctl} (hv : A.ctrl v = some c)
    (hc : sig.atomic c = true) (u : Nat) : isK (excise A v hv hc) u ↔ isK A u ∧ u ≠ v := by
  if e : u = v then
    rw [e]
    exact ⟨fun h => (nomatch (excise_ctrl_self A hv hc).symm.trans h), fun h => absurd rfl h.2⟩
  else
    unfold isK
    rw [excise_ctrl_ne A hv hc e]
    exact ⟨fun h => ⟨h, e⟩, fun h => h.1⟩

/-- Cutting out an atom keeps the `K`-nodes in roots. -/
theorem rootK_excise {m n : Nat} {A : PlG sig m n} (hA : RootK A) {v : Nat} {c : Ctl}
    (hv : A.ctrl v = some c) (hc : sig.atomic c = true) : RootK (excise A v hv hc) := by
  intro u hu
  obtain ⟨hK, hne⟩ := (isK_excise A hv hc u).mp hu
  obtain ⟨j, hj⟩ := hA u hK
  exact ⟨j, (excise_prnt_ne A hv hc hne).trans hj⟩

/-- `A ⊗ id_1` keeps the `K`-nodes in roots. -/
theorem rootK_tensorId {n : Nat} {A : PlG sig 0 n} (hA : RootK A) : RootK (tensorId A) := by
  intro u hu
  obtain ⟨j, hj⟩ := hA u hu
  refine ⟨j.castSucc, ?_⟩
  show castR (A.prnt (.inr u)) = _
  rw [hj]
  rfl

/-- An `L`-atom has no `K`-node. -/
theorem not_isK_of_isAtomL {r' : PlG sig 0 1} {w : Nat} (h : IsAtom r' .L w) (z : Nat) :
    ¬ isK r' z := by
  intro hz
  have e := (h.2.1 z).symm.trans hz
  if hzw : z = w then
    rw [if_pos hzw] at e
    exact nomatch e
  else
    rw [if_neg hzw] at e
    exact nomatch e

/-- `extAtom 0 c v` is the atom `c_v`. -/
theorem isAtom_extAtom (c : Ctl) (v : Nat) : IsAtom (extAtom (S := sig) 0 c v) c v :=
  ⟨rfl, fun _ => rfl, Fin.last 0, if_pos rfl⟩

/-- **Every atom is an `extAtom`.** -/
theorem eq_extAtom_of_isAtom {r : PlG sig 0 1} {c : Ctl} {v : Nat} (h : IsAtom r c v) :
    r = extAtom 0 c v := by
  obtain ⟨_, hc, ρ, hp⟩ := h
  apply PlG.ext
  · funext u
    exact hc u
  · funext w
    cases w with
    | inl s => exact s.elim0
    | inr u =>
        if e : u = v then
          rw [e, hp, extAtom_prnt_self]
          exact congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.mp ρ.isLt))
        else
          have hu : r.ctrl u = none := by
            rw [hc u, if_neg e]
          rw [r.junk u hu, extAtom_prnt_ne 0 c e]

/-! ## The two pushouts -/

/-- **A site in a root is active**: a place graph putting its sites in
    roots is an active context. -/
theorem active_of_sitesAtRoots {m n : Nat} {D : PlG sig m n} (h : SitesAtRoots D) :
    W.Active (a := m) (b := n) D :=
  fun i => let ⟨_, hj⟩ := h i; activeAt_of_prnt hj

/-- `id_m ⊗ c_v` is right-cancellable in `W`. -/
theorem rcancel_extAtom (m : Nat) (c : Ctl) (v : Nat) :
    RCancel W.toPreCat (extAtom (S := sig) m c v) := by
  intro K f g x hf hg
  obtain ⟨hdf, ef⟩ := hf
  obtain ⟨hdg, eg⟩ := hg
  exact extAtom_rcancel hdf hdg (ef.symm.trans eg)

/-- **Case 1: the redex is a node of the agent.**  If `v` is a `K`-node of
    `x`, then `(id, excise x v)` is a pushout for `(x, K_v)`. -/
theorem pushout_old {n : Nat} (x : PlG sig 0 n) {v : Nat} (hxv : x.ctrl v = some .K) :
    IsPushout W.toPreCat x (extAtom 0 Ctl.K v) (W.id n) (excise x v hxv rfl) :=
  pushout_of_rcancel (W.id_left x)
    ⟨extAtom_disjoint (excise_ctrl_self x hxv rfl), (excise_comp x hxv rfl _).symm⟩
    (rcancel_id (𝒞 := W.toPreCat) n) (rcancel_extAtom 0 Ctl.K v) (fun k₀ _ _ => ⟨k₀, W.id_right k₀⟩)

/-- In case 2, every bound's first leg factors through `id_n ⊗ K_v`, by
    cutting `v` out of it. -/
theorem fac_new {n : Nat} {x : PlG sig 0 n} {v : Nat} (hxv : x.ctrl v = none) {K : Nat}
    (k₀ : PlG sig n K) (k₁ : PlG sig 1 K) (hb : W.IsBound x (extAtom 0 Ctl.K v) k₀ k₁) :
    ∃ h, W.Comp h (extAtom n Ctl.K v) k₀ := by
  obtain ⟨z, ⟨hd₀, e₀⟩, ⟨hd₁, e₁⟩⟩ := hb
  have hk : k₀.ctrl v = some .K := by
    have h1 : z.ctrl v = some .K := by
      rw [e₁]
      exact ctrl_comp_some hd₁ (extAtom_ctrl_self 0 Ctl.K v)
    rw [e₀, ctrl_comp_none hd₀ hxv] at h1
    exact h1
  exact ⟨excise k₀ v hk rfl, extAtom_disjoint (excise_ctrl_self k₀ hk rfl),
    (excise_comp k₀ hk rfl _).symm⟩

/-- **Case 2: the redex is fresh.**  If `v` is not a node of `x`, then
    `(id_n ⊗ K_v, x ⊗ id_1)` is a pushout for `(x, K_v)`. -/
theorem pushout_new {n : Nat} (x : PlG sig 0 n) {v : Nat} (hxv : x.ctrl v = none) :
    IsPushout W.toPreCat x (extAtom 0 Ctl.K v) (extAtom n Ctl.K v) (tensorId x) :=
  pushout_of_rcancel (z := (extAtom n Ctl.K v).comp x (disjoint_extAtom hxv)) ⟨_, rfl⟩
    ⟨extAtom_disjoint hxv, square x hxv _ _⟩ (rcancel_extAtom n Ctl.K v) (rcancel_extAtom 0 Ctl.K v)
    (fun k₀ k₁ hb => fac_new hxv k₀ k₁ hb)

/-! ## Matching a transition -/

/-- **A transition from a pushout**: if `(g₀, P)` is a pushout for
    `(y, K_u)` and `L = ι ∘ g₀`, `P' = ι ∘ P` with `ι` an iso and `P'` an
    active context, then `y —L▷ P' ∘ L_{u'}`. -/
theorem utrans_of_pushout {n J k : Nat} {y : PlG sig 0 n} {L : PlG sig n J} {g₀ : PlG sig n k}
    {P : PlG sig 1 k} {ι : PlG sig k J} {κ : PlG sig J k} {P' : PlG sig 1 J} {u u' : Nat}
    (hP : IsPushout W.toPreCat y (extAtom 0 Ctl.K u) g₀ P) (h₀ : W.Comp ι g₀ L)
    (h₁ : W.Comp ι P P') (hικ : W.Comp ι κ (W.id J)) (hκι : W.Comp κ ι (W.id k))
    (hb : W.IsBound y (extAtom 0 Ctl.K u) L P') (hs : SitesAtRoots P') (hu' : P'.ctrl u' = none) :
    W.UTrans y L (P'.comp (extAtom 0 Ctl.L u') (extAtom_disjoint hu')) :=
  ⟨_, (1 : Nat), extAtom 0 Ctl.K u, extAtom 0 Ctl.L u', P', P'.comp (extAtom 0 Ctl.L u') (extAtom_disjoint hu'),
    ⟨u, u', isAtom_extAtom .K u, isAtom_extAtom .L u'⟩, active_of_sitesAtRoots hs,
    ipo_of_pushout (pushout_iso hP h₀ h₁ hικ hκι hb), rfl, ⟨extAtom_disjoint hu', rfl⟩,
    SPreCat.SuppEquiv.refl _⟩

/-- **The reactum `(ι ∘ A) ∘ r'`**, `ι` an iso and `r'` an `L`-atom, has
    the `K`-nodes of `A`, in roots if `A`'s are. -/
theorem reactum_facts {k J : Nat} {r' : PlG sig 0 1} {w : Nat} {ι : PlG sig k J}
    {A : PlG sig 1 k} (hr' : IsAtom r' .L w) (hF : NodeFree ι) (hA : RootK A)
    (hAs : SitesAtRoots A) (hd₁ : A.Disjoint ι) (hd₂ : r'.Disjoint (ι.comp A hd₁)) :
    RootK ((ι.comp A hd₁).comp r' hd₂) ∧ ∀ z, isK ((ι.comp A hd₁).comp r' hd₂) z ↔ isK A z := by
  refine ⟨rootK_comp (fun u hu => absurd hu (not_isK_of_isAtomL hr' u))
    (rootK_comp hA (rootK_of_nodeFree hF) (sitesAtRoots_of_nodeFree hF))
    (sitesAtRoots_comp hAs (sitesAtRoots_of_nodeFree hF)), fun z => ?_⟩
  rw [isK_comp, isK_comp]
  constructor
  · rintro (h | h | h)
    · exact absurd h (not_isK_of_isAtomL hr' z)
    · exact h
    · exact absurd h (not_isK_of_nodeFree hF z)
  · intro h
    exact .inr (.inl h)

/-- **The matching step.**  Let `(g₀, A_x)` be a pushout for `(x, K_v)` and
    `(g₀, A_y)` one for `(y, K_u)`, with the same first leg.  Every
    transition `x —L▷` underlain by `K_v` is matched by `y —L▷ Y`, and the
    reacta have the `K`-nodes of `A_x` and `A_y`, in roots. -/
theorem match_of_pushouts {n J k : Nat} {x y : PlG sig 0 n} {L : PlG sig n J}
    {D : PlG sig 1 J} {r' : PlG sig 0 1} {X : PlG sig 0 J} {v u u' w : Nat}
    {g₀ : PlG sig n k} {Ax Ay : PlG sig 1 k}
    (hPx : IsPushout W.toPreCat x (extAtom 0 Ctl.K v) g₀ Ax)
    (hPy : IsPushout W.toPreCat y (extAtom 0 Ctl.K u) g₀ Ay)
    (hipo : W.IsIPO x (extAtom 0 Ctl.K v) L D) (hLy : ∃ z, W.Comp L y z)
    (hr' : IsAtom r' .L w) (hX : W.Comp D r' X)
    (hAx : RootK Ax) (hAxs : SitesAtRoots Ax) (hAy : RootK Ay) (hAys : SitesAtRoots Ay)
    (hu' : Ay.ctrl u' = none) :
    ∃ Y, W.UTrans y L Y ∧ RootK X ∧ RootK Y ∧ (∀ z, isK X z ↔ isK Ax z) ∧
      (∀ z, isK Y z ↔ isK Ay z) := by
  obtain ⟨ι, κ, hι₀, hι₁, hικ, hκι⟩ := iso_of_pushout_ipo hPx hipo
  have hF : NodeFree ι := nodeFree_of_comp_id hικ
  obtain ⟨zy, hzy⟩ := hLy
  have hP' : W.Comp ι Ay (ι.comp Ay (disjoint_of_nodeFree hF)) := ⟨_, rfl⟩
  have hb : W.IsBound y (extAtom 0 Ctl.K u) L (ι.comp Ay (disjoint_of_nodeFree hF)) := by
    have ⟨⟨q, hq₀, hq₁⟩, _⟩ := hPy
    exact ⟨zy, hzy, PreCat.comp_assoc_left hq₁ (PreCat.comp_assoc_right hι₀ hzy hq₀) hP'⟩
  have hu'' : (ι.comp Ay (disjoint_of_nodeFree hF)).ctrl u' = none :=
    (ctrl_comp_none _ hu').trans (hF u')
  refine ⟨_, utrans_of_pushout hPy hι₀ hP' hικ hκι hb
    (sitesAtRoots_comp hAys (sitesAtRoots_of_nodeFree hF)) hu'', ?_⟩
  obtain ⟨hdD, rfl⟩ := hι₁
  obtain ⟨hdX, rfl⟩ := hX
  obtain ⟨h1, h2⟩ := reactum_facts hr' hF hAx hAxs hdD hdX
  obtain ⟨h3, h4⟩ := reactum_facts (isAtom_extAtom .L u') hF hAy hAys
    (disjoint_of_nodeFree hF) (extAtom_disjoint hu'')
  exact ⟨h1, h3, h2, h4⟩

/-- `Rel` is closed under support equivalence on the left. -/
theorem rel_of_equiv {J : Nat} {x' X Y : PlG sig 0 J} (hx' : W.SuppEquiv x' X) (hX : RootK X)
    (hY : RootK Y) (hXY : EqP (isK X) (isK Y)) : Rel x' Y := by
  obtain ⟨π, hπ⟩ := hx'
  have e : x' = X.tr π.inv := by
    rw [← hπ]
    exact (SPreCat.tr_inv (𝒮 := W.toSPreCat) π x').symm
  rw [e]
  exact ⟨rootK_tr hX π.inv, hY, hXY.perm π.inv⟩

/-- **Every unlocated transition of `x` is matched by `y`**, with the same
    label, when `x Rel y`. -/
theorem rel_step {n J : Nat} (x y : PlG sig 0 n) (L : PlG sig n J) (x' : PlG sig 0 J)
    (hxy : Rel x y) (htr : W.UTrans x L x') (hLy : ∃ z, W.Comp L y z) :
    ∃ y', W.UTrans y L y' ∧ Rel x' y' := by
  obtain ⟨hx, hy, hk⟩ := hxy
  obtain ⟨_, K, r, r', D, X, ⟨v, w, hr, hr'⟩, _, hipo, _, hX, hx'⟩ := htr
  have hK : K = (1 : Nat) := hr.1
  subst hK
  have er : r = extAtom 0 Ctl.K v := eq_extAtom_of_isAtom hr
  subst er
  have ⟨⟨z, ⟨hd₀, hz₀⟩, ⟨hd₁, hz₁⟩⟩, _⟩ := hipo
  have hzv : z.ctrl v = some .K := by
    rw [hz₁]
    exact ctrl_comp_some hd₁ (extAtom_ctrl_self 0 Ctl.K v)
  cases hxv : x.ctrl v with
  | some c =>
      have hc : c = .K := by
        rw [hz₀, ctrl_comp_some hd₀ hxv] at hzv
        exact Option.some.inj hzv
      subst hc
      obtain ⟨j, hj⟩ := hx v hxv
      obtain ⟨u, hyu, hrest⟩ := hk.remove hxv
      obtain ⟨j', hj'⟩ := hy u hyu
      obtain ⟨Y, hY, hX₁, hY₁, eX, eY⟩ := match_of_pushouts (pushout_old x hxv)
        (pushout_old y hyu) hipo hLy hr' hX (rootK_excise hx hxv rfl)
        (sitesAtRoots_excise x hxv rfl (fun i => i.elim0) hj) (rootK_excise hy hyu rfl)
        (sitesAtRoots_excise y hyu rfl (fun i => i.elim0) hj') (excise_ctrl_self y hyu rfl)
      exact ⟨Y, hY, rel_of_equiv hx' hX₁ hY₁ (hrest.congr
        (fun z => (eX z).trans (isK_excise x hxv rfl z))
        (fun z => (eY z).trans (isK_excise y hyu rfl z)))⟩
  | none =>
      have hLv : L.ctrl v = some .K := by
        rw [hz₀, ctrl_comp_none hd₀ hxv] at hzv
        exact hzv
      have ⟨_, hdy, _⟩ := hLy
      have hyv : y.ctrl v = none := PlG.none_of_disjoint hdy (by
        rw [hLv]
        exact fun e => nomatch e)
      obtain ⟨Y, hY, hX₁, hY₁, eX, eY⟩ := match_of_pushouts (pushout_new x hxv)
        (pushout_new y hyv) hipo hLy hr' hX (rootK_tensorId hx) (sitesAtRoots_tensorId x)
        (rootK_tensorId hy) (sitesAtRoots_tensorId y) hyv
      exact ⟨Y, hY, rel_of_equiv hx' hX₁ hY₁ (hk.congr eX eY)⟩

/-- **`Rel` is a bisimulation on unlocated transitions.** -/
theorem rel_isUBisim : W.IsUBisim Rel :=
  ⟨fun _ _ ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃.symm⟩,
    fun x y L x' hxy htr hLy => rel_step x y L x' hxy htr hLy⟩

/-! ## Example 6 -/

/-- The `K`-nodes of `c₀ ⊗ c₁` lie in roots. -/
theorem rootK_pair (c₀ c₁ : Ctl) : RootK (pair c₀ c₁) := by
  intro u hu
  match u, hu with
  | 0, _ => exact ⟨0, rfl⟩
  | 1, _ => exact ⟨1, rfl⟩
  | k + 2, h =>
      have e : (pair c₀ c₁).ctrl (k + 2) = none := rfl
      exact nomatch e.symm.trans h

/-- `a` and `b` have one `K` each. -/
theorem eqK_ab : EqP (isK a) (isK b) := by
  refine ⟨fun _ => 1, fun _ => 0, fun z hz => ?_, fun z hz => ?_⟩
  · match z, hz with
    | 0, _ => exact ⟨rfl, rfl⟩
    | 1, h =>
        have e : a.ctrl 1 = some .L := rfl
        exact nomatch e.symm.trans h
    | k + 2, h =>
        have e : a.ctrl (k + 2) = none := rfl
        exact nomatch e.symm.trans h
  · match z, hz with
    | 0, h =>
        have e : b.ctrl 0 = some .L := rfl
        exact nomatch e.symm.trans h
    | 1, _ => exact ⟨rfl, rfl⟩
    | k + 2, h =>
        have e : b.ctrl (k + 2) = none := rfl
        exact nomatch e.symm.trans h

/-- **TR-580's claim**: without locations, `a ∼̇ b`. -/
theorem a_ubisim_b : W.UBisim a b :=
  ⟨Rel, rel_isUBisim, rootK_pair .K .L, rootK_pair .L .K, eqK_ab⟩

/-- **Unlocated bisimilarity is not a congruence**: `a ∼̇ b` but
    `C ∘ a ≁̇ C ∘ b`. -/
theorem ubisim_not_congr : W.UBisim a b ∧ ¬ W.UBisim ca cb :=
  ⟨a_ubisim_b, ctx_not_ubisim⟩

end Example6

end Bigraph.Concrete

