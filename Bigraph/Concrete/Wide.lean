/-
  **Wide reactive systems, located transitions, and the congruence of wide
  bisimilarity** (TR-580 Defs 4.1–4.3, 5.1–5.3, Prop 5.4, Thm 5.5).

  A wide reactive system is a supported precategory with a width for each
  interface (the number of its places), a width map for each arrow (which
  site lies in which root), and an activity map (which sites are active), and
  a set of ground reaction rules.  A transition `a —L▷_λ a'` is an IPO
  `L ∘ a = D ∘ r` for a rule `(r, r')` and an active `D`, with
  `a' ≏ D ∘ r'`; it is LOCATED at `λ`, the roots of `L ∘ a` where the redex
  lies.  Wide bisimilarity is bisimilarity over these transitions, matching
  locations, and Theorem 5.5 says it is a congruence whenever every bounded
  pair has an RPO.

  Departures from TR-580, stated here.  (1) A WRS is given by its GROUND
  rules: TR-580's parameters and transforms (Def 4.3) enter the theory only
  through the ground rules they generate, and TR-580 (p. 27) notes that the
  congruence theorem places no condition on the parameters or on how they
  are transformed.  (2) The symmetries `π_I` of
  Def 4.1 are not asked for: Theorem 5.5 does not use them.
-/
import Bigraph.Concrete.Support
import Bigraph.Concrete.Paste

set_option autoImplicit false

namespace Bigraph.Concrete

universe u v

set_option linter.checkUnivs false in
/-- **A wide reactive system** (TR-580 Defs 4.1, 4.3), given by its ground
    rules. -/
structure WRS extends SPreCat.{u, v} where
  /-- The width of an interface. -/
  width : Obj → Nat
  /-- The width of an arrow: the root each site lies in. -/
  wid : {a b : Obj} → Hom a b → Fin (width a) → Fin (width b)
  wid_id : ∀ (a : Obj) (i : Fin (width a)), wid (id a) i = i
  wid_comp : ∀ {a b c : Obj} {g : Hom b c} {f : Hom a b} {h : Hom a c}, Comp g f h →
    ∀ i, wid h i = wid g (wid f i)
  wid_tr : ∀ {a b : Obj} (π : Perm) (f : Hom a b) (i : Fin (width a)), wid (tr π f) i = wid f i
  /-- The activity map: the sites at which an arrow is active. -/
  act : {a b : Obj} → Hom a b → Fin (width a) → Prop
  /-- Def 4.3 (1). -/
  act_id : ∀ (a : Obj) (i : Fin (width a)), act (id a) i
  /-- Def 4.3 (2): `act(D ∘ C) = act(C) ∩ width(C)⁻¹(act(D))`. -/
  act_comp : ∀ {a b c : Obj} {g : Hom b c} {f : Hom a b} {h : Hom a c}, Comp g f h →
    ∀ i, act h i ↔ act f i ∧ act g (wid f i)
  act_tr : ∀ {a b : Obj} (π : Perm) (f : Hom a b) (i : Fin (width a)), act (tr π f) i ↔ act f i
  /-- The origin `ε`; agents are its arrows. -/
  origin : Obj
  origin_width : width origin = 0
  /-- The ground reaction rules, closed under support translation. -/
  Rule : {J : Obj} → Hom origin J → Hom origin J → Prop
  rule_tr : ∀ {J : Obj} {r r' : Hom origin J} (π σ : Perm), Rule r r' → Rule (tr π r) (tr σ r')

namespace WRS

variable (W : WRS.{u, v})

/-- `C` is active at every site. -/
def Active {a b : W.Obj} (C : W.Hom a b) : Prop := ∀ i, W.act C i

/-- **A standard transition** `a —L▷_λ a'` (TR-580 Def 5.1, minimal): an
    IPO `L ∘ a = D ∘ r` for a ground rule `(r, r')` and an active `D`, at the
    location `λ = width(D)(m)`, with `a' ≏ D ∘ r'`. -/
def Trans {I J : W.Obj} (a : W.Hom W.origin I) (L : W.Hom I J) (loc : Fin (W.width J) → Prop)
    (a' : W.Hom W.origin J) : Prop :=
  ∃ (K : W.Obj) (r r' : W.Hom W.origin K) (D : W.Hom K J) (y : W.Hom W.origin J),
    W.Rule r r' ∧ W.Active D ∧ W.IsIPO a r L D ∧ loc = (fun j => ∃ i, W.wid D i = j) ∧
      W.Comp D r' y ∧ W.SuppEquiv a' y

/-- **The reaction relation** `a —▷ a'` (TR-580 Def 4.3): `a = D ∘ r` for a
    ground rule `(r, r')` and an active `D`, and `a' ≏ D ∘ r'`. -/
def React {I : W.Obj} (a a' : W.Hom W.origin I) : Prop :=
  ∃ (K : W.Obj) (r r' : W.Hom W.origin K) (D : W.Hom K I) (y : W.Hom W.origin I),
    W.Rule r r' ∧ W.Active D ∧ W.Comp D r a ∧ W.Comp D r' y ∧ W.SuppEquiv a' y

/-- A relation between agents of each interface. -/
abbrev ARel := {I : W.Obj} → W.Hom W.origin I → W.Hom W.origin I → Prop

/-- **A wide bisimulation** (TR-580 Def 5.3): symmetric, and every
    transition `a —L▷_λ a'` is matched, whenever `L ∘ b` is defined, by a
    transition `b —L▷_λ b'` at the same location, `a' S b'`. -/
def IsBisim (S : W.ARel) : Prop :=
  (∀ {I : W.Obj} (a b : W.Hom W.origin I), S a b → S b a) ∧
  ∀ {I J : W.Obj} (a b : W.Hom W.origin I) (L : W.Hom I J) (loc : Fin (W.width J) → Prop)
    (a' : W.Hom W.origin J), S a b → W.Trans a L loc a' → (∃ x, W.Comp L b x) →
      ∃ b', W.Trans b L loc b' ∧ S a' b'

/-- **Wide bisimilarity** `∼`. -/
def Bisim {I : W.Obj} (a b : W.Hom W.origin I) : Prop := ∃ S : W.ARel, W.IsBisim S ∧ S a b

/-- **An unlocated transition** `a —L▷ a'` (Leifer and Milner's, TR-580
    p. 30): a standard transition at some location, the location forgotten. -/
def UTrans {I J : W.Obj} (a : W.Hom W.origin I) (L : W.Hom I J) (a' : W.Hom W.origin J) : Prop :=
  ∃ loc, W.Trans a L loc a'

/-- **A bisimulation on unlocated transitions**: as `IsBisim`, with `UTrans`
    for `Trans`. -/
def IsUBisim (S : W.ARel) : Prop :=
  (∀ {I : W.Obj} (a b : W.Hom W.origin I), S a b → S b a) ∧
  ∀ {I J : W.Obj} (a b : W.Hom W.origin I) (L : W.Hom I J) (a' : W.Hom W.origin J),
    S a b → W.UTrans a L a' → (∃ x, W.Comp L b x) → ∃ b', W.UTrans b L b' ∧ S a' b'

/-- **Bisimilarity on unlocated transitions**, TR-580's `∼̇` (Example 6). -/
def UBisim {I : W.Obj} (a b : W.Hom W.origin I) : Prop := ∃ S : W.ARel, W.IsUBisim S ∧ S a b

/-- **Enough RPOs**: every pair with a bound has an RPO relative to it. -/
def HasRPOs : Prop :=
  ∀ {H I₀ I₁ K : W.Obj} (f₀ : W.Hom H I₀) (f₁ : W.Hom H I₁) (g₀ : W.Hom I₀ K)
    (g₁ : W.Hom I₁ K), W.IsBound f₀ f₁ g₀ g₁ → ∃ b : W.RelBound f₀ f₁ g₀ g₁, W.IsRPO b

variable {W}

/-! ### Auxiliary facts about permutations and supports -/

/-- A permutation of the supply is injective. -/
theorem perm_inj (π : Perm) {x y : Nat} (h : π.f x = π.f y) : x = y := by
  have := congrArg π.g h
  rwa [π.gf, π.gf] at this

/-- **A transposition** of the supply exchanges `x` and `y` and fixes every
    other element. -/
theorem exists_swap (x y : Nat) :
    ∃ s : Perm, s.f x = y ∧ s.f y = x ∧ ∀ v, v ≠ x → v ≠ y → s.f v = v := by
  have hsw : ∀ n, (fun n => if n = x then y else if n = y then x else n)
      ((fun n => if n = x then y else if n = y then x else n) n) = n := by
    intro n
    show (if (if n = x then y else if n = y then x else n) = x then y
      else if (if n = x then y else if n = y then x else n) = y then x
      else (if n = x then y else if n = y then x else n)) = n
    by_cases h1 : n = x
    · rw [if_pos h1]
      by_cases h2 : y = x
      · rw [if_pos h2, h1, h2]
      · rw [if_neg h2, if_pos rfl, h1]
    · rw [if_neg h1]
      by_cases h2 : n = y
      · rw [if_pos h2, if_pos rfl, h2]
      · rw [if_neg h2, if_neg h1, if_neg h2]
  refine ⟨⟨fun n => if n = x then y else if n = y then x else n,
    fun n => if n = x then y else if n = y then x else n, hsw, hsw⟩, ?_, ?_, ?_⟩
  · show (if x = x then y else if x = y then x else x) = y
    rw [if_pos rfl]
  · show (if y = x then y else if y = y then x else y) = x
    by_cases h : y = x
    · rw [if_pos h, h]
    · rw [if_neg h, if_pos rfl]
  · intro v hx hy
    show (if v = x then y else if v = y then x else v) = v
    rw [if_neg hx, if_neg hy]

/-- **Gluing two renamings**: if `A` and `B` are disjoint, `B` is finite,
    and `π(A)` and `σ(B)` are disjoint, there is one permutation agreeing
    with `π` on `A` and with `σ` on `B`. -/
theorem exists_glue (A B : Nat → Bool) (NB : Nat) (hB : ∀ v, B v = true → v < NB)
    (π σ : Perm) (hAB : ∀ v, A v = true → B v = true → False)
    (hπσ : ∀ v w, A v = true → B w = true → π.f v = σ.f w → False) :
    ∃ τ : Perm, (∀ v, A v = true → τ.f v = π.f v) ∧ (∀ v, B v = true → τ.f v = σ.f v) := by
  have key : ∀ n, ∃ τ : Perm, (∀ v, A v = true → τ.f v = π.f v) ∧
      (∀ v, B v = true → v < n → τ.f v = σ.f v) := by
    intro n
    induction n with
    | zero => exact ⟨π, fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨τ, hτA, hτB⟩ := ih
      cases hBn : B n with
      | false =>
        refine ⟨τ, hτA, fun v hv hlt => hτB v hv ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
        · exact h
        · subst h; rw [hBn] at hv; cases hv
      | true =>
        obtain ⟨s, hs1, hs2, hs3⟩ := exists_swap (τ.f n) (σ.f n)
        refine ⟨s.mul τ, fun v hv => ?_, fun v hv hlt => ?_⟩
        · show s.f (τ.f v) = π.f v
          rw [hτA v hv]
          refine hs3 _ (fun h => ?_) (fun h => hπσ v n hv hBn h)
          rw [← hτA v hv] at h
          exact hAB n (perm_inj τ h ▸ hv) hBn
        · show s.f (τ.f v) = σ.f v
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
          · rw [hτB v hv h]
            refine hs3 _ (fun h' => ?_) (fun h' => ?_)
            · rw [← hτB v hv h] at h'
              exact Nat.lt_irrefl n (perm_inj τ h' ▸ h)
            · exact Nat.lt_irrefl n (perm_inj σ h' ▸ h)
          · subst h; exact hs1
  obtain ⟨τ, hτA, hτB⟩ := key NB
  exact ⟨τ, hτA, fun v hv => hτB v hv (hB v hv)⟩

/-- Two translations agreeing on the support of `f` agree on `f`. -/
theorem tr_congr {a b : W.Obj} (φ ψ : Perm) (f : W.Hom a b)
    (h : ∀ v, W.supp f v = true → φ.f v = ψ.f v) : W.tr φ f = W.tr ψ f := by
  have e : W.tr φ f = W.tr (φ.mul ψ.inv) (W.tr ψ f) := by
    rw [← W.tr_mul, SPreCat.tr_inv]
  rw [e]
  refine W.tr_fix _ _ (fun v hv => ?_)
  rw [W.supp_tr] at hv
  show φ.f (ψ.g v) = v
  rw [h _ hv, ψ.fg]

/-- A composite contains the support of its left factor. -/
theorem supp_of_comp_left {a b c : W.Obj} {g : W.Hom b c} {f : W.Hom a b} {x : W.Hom a c}
    (h : W.Comp g f x) {v : Nat} (hv : W.supp g v = true) : W.supp x v = true :=
  (W.supp_comp h v).2 (Or.inl hv)

/-- A composite contains the support of its right factor. -/
theorem supp_of_comp_right {a b c : W.Obj} {g : W.Hom b c} {f : W.Hom a b} {x : W.Hom a c}
    (h : W.Comp g f x) {v : Nat} (hv : W.supp f v = true) : W.supp x v = true :=
  (W.supp_comp h v).2 (Or.inr hv)

/-- The factors of a defined composite have disjoint supports. -/
theorem disj_of_comp {a b c : W.Obj} {g : W.Hom b c} {f : W.Hom a b} {x : W.Hom a c}
    (h : W.Comp g f x) (v : Nat) (hg : W.supp g v = true) (hf : W.supp f v = true) : False :=
  (W.defined_iff g f).1 ⟨x, h⟩ v ⟨hg, hf⟩

/-- Arrows with disjoint supports compose. -/
theorem comp_of_disj {a b c : W.Obj} {g : W.Hom b c} {f : W.Hom a b}
    (h : ∀ v, W.supp g v = true → W.supp f v = true → False) : ∃ x, W.Comp g f x :=
  (W.defined_iff g f).2 (fun v hv => h v hv.1 hv.2)

/-- **A common translation**: if `L ∘ a` and `σ•L ∘ π•a` are both defined,
    one permutation `τ` carries `a` to `π•a` and `L` to `σ•L`. -/
theorem exists_common_tr {I J K : W.Obj} {a : W.Hom K I} {L : W.Hom I J} (π σ : Perm)
    (hLa : ∃ x, W.Comp L a x) (hM : ∃ x, W.Comp (W.tr σ L) (W.tr π a) x) :
    ∃ τ : Perm, W.tr τ a = W.tr π a ∧ W.tr τ L = W.tr σ L := by
  obtain ⟨NB, hNB⟩ := W.supp_bound L
  obtain ⟨xa, hxa⟩ := hLa
  obtain ⟨xm, hxm⟩ := hM
  obtain ⟨τ, hτA, hτB⟩ := exists_glue (W.supp a) (W.supp L) NB hNB π σ
    (fun v ha hL => disj_of_comp hxa v hL ha)
    (fun v w ha hL he => by
      refine disj_of_comp hxm (π.f v) ?_ ?_
      · rw [W.supp_tr, he, σ.gf]; exact hL
      · rw [W.supp_tr, π.gf]; exact ha)
  exact ⟨τ, tr_congr τ π a hτA, tr_congr τ σ L hτB⟩

/-- **Moving an arrow away**: every arrow is support equivalent to one whose
    support lies at or beyond any given `N`. -/
theorem exists_far {a b : W.Obj} (f : W.Hom a b) (N : Nat) :
    ∃ g, W.SuppEquiv f g ∧ ∀ v, W.supp g v = true → N ≤ v := by
  obtain ⟨M, hM⟩ := W.supp_bound f
  obtain ⟨ρ, -, hρ⟩ := SPreCat.exists_fresh (fun _ => false) 0 (fun _ h => by cases h) M N
  refine ⟨W.tr ρ f, ⟨ρ, rfl⟩, fun v hv => ?_⟩
  rw [W.supp_tr] at hv
  have := hρ (ρ.g v) (hM _ hv) rfl
  rwa [ρ.fg] at this

/-- An arrow whose support lies at or beyond `N` composes with one whose
    support lies below `N`. -/
theorem comp_far {a b c : W.Obj} {g : W.Hom b c} {f : W.Hom a b} {N : Nat}
    (hg : ∀ v, W.supp g v = true → N ≤ v) (hf : ∀ v, W.supp f v = true → v < N) :
    ∃ x, W.Comp g f x :=
  comp_of_disj fun v h1 h2 => Nat.lt_irrefl v (Nat.lt_of_lt_of_le (hf v h2) (hg v h1))

/-- **Reaction respects support equivalence** (TR-580 Prop 4.4). -/
theorem react_suppEquiv {I : W.Obj} {g h g' h' : W.Hom W.origin I} (hgh : W.SuppEquiv g h)
    (hg' : W.SuppEquiv g' h') (hr : W.React g g') : W.React h h' := by
  obtain ⟨π, rfl⟩ := hgh
  obtain ⟨K, r, r', D, y, hrule, hD, hDr, hy, hgy⟩ := hr
  exact ⟨K, W.tr π r, W.tr π r', W.tr π D, W.tr π y, W.rule_tr π π hrule,
    fun i => (W.act_tr π D i).2 (hD i), W.tr_comp π hDr, W.tr_comp π hy,
    hg'.symm.trans (hgy.trans ⟨π, rfl⟩)⟩

/-- **A transition with an identity label is a reaction**: the IPO's bound
    gives `a = id ∘ a = D ∘ r`.  (The converse is not claimed: a reaction
    `a = D ∘ r` need not have `(id, D)` as an IPO for `(a, r)`.) -/
theorem react_of_trans_id {I : W.Obj} {a a' : W.Hom W.origin I} {loc : Fin (W.width I) → Prop}
    (h : W.Trans a (W.id I) loc a') : W.React a a' := by
  obtain ⟨K, r, r', D, y, hr, hD, ⟨⟨x, hx, hDx⟩, _⟩, _, hy, ha'⟩ := h
  have e : x = a := W.comp_fun hx (W.id_left a)
  rw [e] at hDx
  exact ⟨K, r, r', D, y, hr, hD, hDx, hy, ha'⟩

/-- **Transitions respect support equivalence** (TR-580 Def 5.2, Prop 5.4). -/
theorem trans_respects {I J : W.Obj} {a b : W.Hom W.origin I} {L M : W.Hom I J}
    {loc : Fin (W.width J) → Prop} {a' : W.Hom W.origin J} (h : W.Trans a L loc a')
    (hab : W.SuppEquiv a b) (hLM : W.SuppEquiv L M) (hM : ∃ x, W.Comp M b x) :
    ∃ b', W.Trans b M loc b' ∧ W.SuppEquiv a' b' := by
  obtain ⟨π, rfl⟩ := hab
  obtain ⟨σ, rfl⟩ := hLM
  obtain ⟨K, r, r', D, y, hr, hD, hipo, hloc, hy, ha'⟩ := h
  have hLa : ∃ x, W.Comp L a x := by
    have ⟨⟨x, hx, _⟩, _⟩ := hipo
    exact ⟨x, hx⟩
  obtain ⟨τ, hτa, hτL⟩ := exists_common_tr π σ hLa hM
  refine ⟨W.tr τ y, ⟨K, W.tr τ r, W.tr τ r', W.tr τ D, W.tr τ y, W.rule_tr τ τ hr,
    fun i => (W.act_tr τ D i).2 (hD i), ?_, ?_, W.tr_comp τ hy, SPreCat.SuppEquiv.refl _⟩,
    ha'.trans ⟨τ, rfl⟩⟩
  · rw [← hτa, ← hτL]
    exact SPreCat.ipo_tr τ hipo
  · subst hloc
    funext j
    simp only [WRS.wid_tr]

/-- Support-equivalent agents are bisimilar. -/
theorem bisim_of_suppEquiv {I : W.Obj} {a b : W.Hom W.origin I} (h : W.SuppEquiv a b) :
    W.Bisim a b :=
  ⟨fun a b => W.SuppEquiv a b,
    ⟨fun _ _ h => h.symm,
      fun _ _ L _ _ hab htr hLb => trans_respects htr hab (SPreCat.SuppEquiv.refl L) hLb⟩, h⟩

/-- `∼` is symmetric. -/
theorem Bisim.symm {I : W.Obj} {a b : W.Hom W.origin I} (h : W.Bisim a b) : W.Bisim b a :=
  let ⟨S, hS, hab⟩ := h
  ⟨S, hS, hS.1 a b hab⟩

/-- **Bisimulation up to `≏`, unfolded**: a symmetric relation whose
    transitions are matched in `≏ S ≏` is contained in `∼`.  (The clauses
    are those of `IsBisimUpTo`, stated before it for use in
    `Bisim.trans`.) -/
theorem bisim_upto_aux {S : W.ARel}
    (hsymm : ∀ {I : W.Obj} (a b : W.Hom W.origin I), S a b → S b a)
    (hsim : ∀ {I J : W.Obj} (a b : W.Hom W.origin I) (L : W.Hom I J)
      (loc : Fin (W.width J) → Prop) (a' : W.Hom W.origin J), S a b → W.Trans a L loc a' →
        (∃ x, W.Comp L b x) →
          ∃ b', W.Trans b L loc b' ∧
            ∃ a'' b'', W.SuppEquiv a' a'' ∧ S a'' b'' ∧ W.SuppEquiv b'' b')
    {I : W.Obj} {a b : W.Hom W.origin I} (h : S a b) : W.Bisim a b := by
  refine ⟨fun {I} (a b : W.Hom W.origin I) =>
      ∃ a₀ b₀, W.SuppEquiv a a₀ ∧ S a₀ b₀ ∧ W.SuppEquiv b₀ b, ⟨?_, ?_⟩,
    a, b, SPreCat.SuppEquiv.refl a, h, SPreCat.SuppEquiv.refl b⟩
  · rintro I a b ⟨a₀, b₀, h₁, h₂, h₃⟩
    exact ⟨b₀, a₀, h₃.symm, hsymm _ _ h₂, h₁.symm⟩
  · rintro I J a b L loc a' ⟨a₀, b₀, haa₀, hS, hb₀b⟩ htr hLb
    obtain ⟨Na, hNa⟩ := W.supp_bound a₀
    obtain ⟨Nb, hNb⟩ := W.supp_bound b₀
    obtain ⟨L', hLL', hfar⟩ := exists_far L (Na + Nb)
    have hL'a₀ : ∃ x, W.Comp L' a₀ x :=
      comp_far hfar fun v hv => Nat.lt_add_right Nb (hNa v hv)
    have hL'b₀ : ∃ x, W.Comp L' b₀ x :=
      comp_far hfar fun v hv => Nat.lt_of_lt_of_le (hNb v hv) (Nat.le_add_left Nb Na)
    obtain ⟨a₀', htr₀, ha'a₀'⟩ := trans_respects htr haa₀ hLL' hL'a₀
    obtain ⟨b₀', htrb₀, a'', b'', h₁, h₂, h₃⟩ := hsim a₀ b₀ L' loc a₀' hS htr₀ hL'b₀
    obtain ⟨b', htrb, hb₀'b'⟩ := trans_respects htrb₀ hb₀b hLL'.symm hLb
    exact ⟨b', htrb, a'', b'', ha'a₀'.trans h₁, h₂, h₃.trans hb₀'b'⟩

/-- **Matching through a composite of bisimulations**: if `a S₁ b S₂ c`,
    a transition `a —L▷_λ a'` with `L ∘ c` defined is matched by
    `c —L▷_λ c'` with `a' ≏ (S₁ ; S₂) ≏ c'`. -/
theorem comp_match {S₁ S₂ : W.ARel} (hS₁ : W.IsBisim S₁) (hS₂ : W.IsBisim S₂)
    {I J : W.Obj} (a b c : W.Hom W.origin I) (L : W.Hom I J) (loc : Fin (W.width J) → Prop)
    (a' : W.Hom W.origin J) (hab : S₁ a b) (hbc : S₂ b c) (htr : W.Trans a L loc a')
    (hLc : ∃ x, W.Comp L c x) :
    ∃ c', W.Trans c L loc c' ∧
      ∃ a'' c'', W.SuppEquiv a' a'' ∧ (∃ b', S₁ a'' b' ∧ S₂ b' c'') ∧ W.SuppEquiv c'' c' := by
  obtain ⟨Na, hNa⟩ := W.supp_bound a
  obtain ⟨Nb, hNb⟩ := W.supp_bound b
  obtain ⟨Nc, hNc⟩ := W.supp_bound c
  obtain ⟨L', hLL', hfar⟩ := exists_far L (Na + Nb + Nc)
  have hL'a : ∃ x, W.Comp L' a x := comp_far hfar fun v hv => by have := hNa v hv; omega
  have hL'b : ∃ x, W.Comp L' b x := comp_far hfar fun v hv => by have := hNb v hv; omega
  have hL'c : ∃ x, W.Comp L' c x := comp_far hfar fun v hv => by have := hNc v hv; omega
  obtain ⟨a₁, htra, ha'a₁⟩ := trans_respects htr (SPreCat.SuppEquiv.refl a) hLL' hL'a
  obtain ⟨b₁, htrb, hab₁⟩ := hS₁.2 a b L' loc a₁ hab htra hL'b
  obtain ⟨c₁, htrc, hbc₁⟩ := hS₂.2 b c L' loc b₁ hbc htrb hL'c
  obtain ⟨c', htrc', hc₁c'⟩ := trans_respects htrc (SPreCat.SuppEquiv.refl c) hLL'.symm hLc
  exact ⟨c', htrc', a₁, c₁, ha'a₁, ⟨b₁, hab₁, hbc₁⟩, hc₁c'⟩

/-- `∼` is transitive. -/
theorem Bisim.trans {I : W.Obj} {a b c : W.Hom W.origin I} (h₁ : W.Bisim a b)
    (h₂ : W.Bisim b c) : W.Bisim a c := by
  obtain ⟨S₁, hS₁, hab⟩ := h₁
  obtain ⟨S₂, hS₂, hbc⟩ := h₂
  refine bisim_upto_aux (S := fun {I} (a c : W.Hom W.origin I) =>
      (∃ b, S₁ a b ∧ S₂ b c) ∨ (∃ b, S₂ a b ∧ S₁ b c)) ?_ ?_ (Or.inl ⟨b, hab, hbc⟩)
  · rintro I a c (⟨b, h₁, h₂⟩ | ⟨b, h₁, h₂⟩)
    · exact Or.inr ⟨b, hS₂.1 _ _ h₂, hS₁.1 _ _ h₁⟩
    · exact Or.inl ⟨b, hS₁.1 _ _ h₂, hS₂.1 _ _ h₁⟩
  · rintro I J a c L loc a' (⟨b, h₁, h₂⟩ | ⟨b, h₁, h₂⟩) htr hLc
    · obtain ⟨c', htrc, a'', c'', e₁, hS, e₂⟩ := comp_match hS₁ hS₂ a b c L loc a' h₁ h₂ htr hLc
      exact ⟨c', htrc, a'', c'', e₁, Or.inl hS, e₂⟩
    · obtain ⟨c', htrc, a'', c'', e₁, hS, e₂⟩ := comp_match hS₂ hS₁ a b c L loc a' h₁ h₂ htr hLc
      exact ⟨c', htrc, a'', c'', e₁, Or.inr hS, e₂⟩

/-- A bisimulation up to support equivalence: matching transitions land in
    `≏ S ≏`. -/
def IsBisimUpTo (S : W.ARel) : Prop :=
  (∀ {I : W.Obj} (a b : W.Hom W.origin I), S a b → S b a) ∧
  ∀ {I J : W.Obj} (a b : W.Hom W.origin I) (L : W.Hom I J) (loc : Fin (W.width J) → Prop)
    (a' : W.Hom W.origin J), S a b → W.Trans a L loc a' → (∃ x, W.Comp L b x) →
      ∃ b', W.Trans b L loc b' ∧
        ∃ a'' b'', W.SuppEquiv a' a'' ∧ S a'' b'' ∧ W.SuppEquiv b'' b'

/-- **A bisimulation up to `≏` is contained in `∼`** (TR-580 Prop 5.4). -/
theorem bisim_upto {S : W.ARel} (hS : W.IsBisimUpTo S) {I : W.Obj}
    {a b : W.Hom W.origin I} (h : S a b) : W.Bisim a b :=
  bisim_upto_aux hS.1 hS.2 h

/-- **The matching step of Theorem 5.5** (TR-580 pp. 32–33): if `a₀ ∼ a₁`,
    a transition `C ∘ a₀ —M▷_μ b₀'` with `M ∘ C ∘ a₁` defined is matched by
    `C ∘ a₁ —M▷_μ b₁'`, where `b₀' ≏ C' ∘ a₀'` and `b₁' = C' ∘ a₁'` for
    some context `C'` and bisimilar agents `a₀' ∼ a₁'`. -/
theorem congr_step (hR : W.HasRPOs) {I J J' : W.Obj} {a₀ a₁ : W.Hom W.origin I}
    (C : W.Hom I J) {x₀ x₁ : W.Hom W.origin J} (M : W.Hom J J')
    (μ : Fin (W.width J') → Prop) (b₀' : W.Hom W.origin J') (hbis : W.Bisim a₀ a₁)
    (h₀ : W.Comp C a₀ x₀) (h₁ : W.Comp C a₁ x₁) (htr : W.Trans x₀ M μ b₀')
    (hM : ∃ z, W.Comp M x₁ z) :
    ∃ b₁', W.Trans x₁ M μ b₁' ∧ ∃ y₀, W.SuppEquiv b₀' y₀ ∧
      ∃ (K : W.Obj) (a₀' a₁' : W.Hom W.origin K) (C' : W.Hom K J'),
        W.Bisim a₀' a₁' ∧ W.Comp C' a₀' y₀ ∧ W.Comp C' a₁' b₁' := by
  obtain ⟨K₀, r₀, r₀', E₀, y₀, hr₀, hE₀, hipo₀, hμ, hy₀, hb₀'⟩ := htr
  obtain ⟨z₁, hz₁⟩ := hM
  have ⟨⟨z₀, hMx₀, hEr₀⟩, _⟩ := hipo₀
  -- (1) `M ∘ C` is defined and bounds `(a₀, r₀)` with `E₀`; take an RPO.
  obtain ⟨MC, hMC, hMCa₀⟩ := (W.assoc a₀ C M z₀).1 ⟨x₀, h₀, hMx₀⟩
  obtain ⟨P, hP⟩ := hR a₀ r₀ MC E₀ ⟨z₀, hMCa₀, hEr₀⟩
  rcases P with ⟨K, L, D₀, C', hbd, hC'L, hC'D₀⟩
  -- (2) both squares of diagram (b) are IPOs.
  have hlow : W.IsIPO a₀ r₀ L D₀ := PreCat.ipo_of_rpo _ hP
  have hup : W.IsIPO C L M C' :=
    PreCat.ipo_unpaste hMC hC'D₀ h₀ _ hP hipo₀ hlow ⟨MC, hMC, hC'L⟩
  -- (3) `D₀` is active, and `C'` is active at its width.
  have hD₀ : W.Active D₀ := fun i => ((W.act_comp hC'D₀ i).1 (hE₀ i)).1
  have hC'act : ∀ i, W.act C' (W.wid D₀ i) := fun i => ((W.act_comp hC'D₀ i).1 (hE₀ i)).2
  -- (4) the lower square underlies `a₀ —L▷_λ a₀'`, `a₀' = D₀ ∘ r₀'`.
  obtain ⟨a₀', ha₀'⟩ : ∃ x, W.Comp D₀ r₀' x := comp_of_disj fun v hv1 hv2 =>
    disj_of_comp hy₀ v (supp_of_comp_right hC'D₀ hv1) hv2
  have htr₀ : W.Trans a₀ L (fun j => ∃ i, W.wid D₀ i = j) a₀' :=
    ⟨K₀, r₀, r₀', D₀, a₀', hr₀, hD₀, hlow, rfl, ha₀', SPreCat.SuppEquiv.refl _⟩
  have hC'a₀' : W.Comp C' a₀' y₀ := by
    obtain ⟨u, hu, hu'⟩ := (W.assoc r₀' D₀ C' y₀).2 ⟨E₀, hC'D₀, hy₀⟩
    rwa [W.comp_fun hu ha₀'] at hu'
  -- (5) `L ∘ a₁` is defined, so `a₁ —L▷_λ a₁'` with `a₀' ∼ a₁'`.
  obtain ⟨MC', hMC', hMCa₁'⟩ := (W.assoc a₁ C M z₁).1 ⟨x₁, h₁, hz₁⟩
  have hMCa₁ : W.Comp MC a₁ z₁ := W.comp_fun hMC' hMC ▸ hMCa₁'
  have hLa₁ : ∃ x, W.Comp L a₁ x := comp_of_disj fun v hv1 hv2 =>
    disj_of_comp hMCa₁ v (supp_of_comp_right hC'L hv1) hv2
  obtain ⟨S₀, hS₀, hS₀a⟩ := hbis
  obtain ⟨a₁', htr₁, hS₀'⟩ := hS₀.2 a₀ a₁ L _ a₀' hS₀a htr₀ hLa₁
  obtain ⟨K₁, r₁, r₁', D₁, y₁, hr₁, hD₁, hipo₁, hlam, hy₁, ha₁'⟩ := htr₁
  have ⟨⟨w, hLa₁w, hD₁r₁w⟩, _⟩ := hipo₁
  -- (6) `E₁ = C' ∘ D₁` is defined, and diagram (d) is an IPO.
  obtain ⟨E₁, hE₁⟩ : ∃ x, W.Comp C' D₁ x := comp_of_disj fun v hv1 hv2 => by
    rcases (W.supp_comp hLa₁w v).1 (supp_of_comp_left hD₁r₁w hv2) with hL | ha
    · exact disj_of_comp hC'L v hv1 hL
    · exact disj_of_comp hMCa₁ v (supp_of_comp_left hC'L hv1) ha
  have hE₁r₁ : W.Comp E₁ r₁ z₁ := by
    obtain ⟨u, hu, hu'⟩ := (W.assoc a₁ L C' z₁).2 ⟨MC, hC'L, hMCa₁⟩
    rw [W.comp_fun hu hLa₁w] at hu'
    obtain ⟨e, he, he'⟩ := (W.assoc r₁ D₁ C' z₁).1 ⟨w, hD₁r₁w, hu'⟩
    rwa [W.comp_fun he hE₁] at he'
  obtain ⟨P₁, hP₁⟩ := hR a₁ r₁ MC E₁ ⟨z₁, hMCa₁, hE₁r₁⟩
  have hipoX : W.IsIPO x₁ r₁ M E₁ :=
    PreCat.ipo_paste hMC hE₁ h₁ ⟨z₁, hz₁, hE₁r₁⟩ P₁ hP₁ hipo₁ hup
  have hE₁act : W.Active E₁ := fun i => (W.act_comp hE₁ i).2 ⟨hD₁ i, by
    obtain ⟨i₀, hi₀⟩ := (congrFun hlam (W.wid D₁ i)).mpr ⟨i, rfl⟩
    rw [← hi₀]
    exact hC'act i₀⟩
  have hloc : μ = fun j => ∃ i, W.wid E₁ i = j := by
    subst hμ
    funext j
    apply propext
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨i₁, hi₁⟩ := (congrFun hlam (W.wid D₀ i)).mp ⟨i, rfl⟩
      exact ⟨i₁, by rw [W.wid_comp hE₁, hi₁, ← W.wid_comp hC'D₀]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨i₀, hi₀⟩ := (congrFun hlam (W.wid D₁ i)).mpr ⟨i, rfl⟩
      exact ⟨i₀, by rw [W.wid_comp hC'D₀, hi₀, ← W.wid_comp hE₁]⟩
  -- (7) rename the reactum `r₁'` away from `C'` and `D₁`, fixing `D₁`.
  obtain ⟨F, hF⟩ := W.supp_bound D₁
  obtain ⟨Nr, hNr⟩ := W.supp_bound r₁'
  obtain ⟨NC, hNC⟩ := W.supp_bound C'
  obtain ⟨ρ, hρfix, hρfar⟩ := SPreCat.exists_fresh (W.supp D₁) F hF Nr (NC + F)
  have hu₁ : W.Comp D₁ (W.tr ρ r₁') (W.tr ρ y₁) := by
    have := W.tr_comp ρ hy₁
    rwa [W.tr_fix ρ D₁ hρfix] at this
  have hfar : ∀ v, W.supp (W.tr ρ r₁') v = true → NC + F ≤ v := by
    intro v hv
    rw [W.supp_tr] at hv
    have hD : W.supp D₁ (ρ.g v) = false := by
      cases hd : W.supp D₁ (ρ.g v) with
      | false => rfl
      | true => exact absurd (disj_of_comp hy₁ _ hd hv) id
    have := hρfar (ρ.g v) (hNr _ hv) hD
    rwa [ρ.fg] at this
  obtain ⟨b₁', hb₁'⟩ : ∃ x, W.Comp E₁ (W.tr ρ r₁') x := comp_of_disj fun v hv1 hv2 => by
    have := hfar v hv2
    rcases (W.supp_comp hE₁ v).1 hv1 with hc | hd
    · have := hNC v hc; omega
    · have := hF v hd; omega
  have hrule : W.Rule r₁ (W.tr ρ r₁') := by
    have := W.rule_tr Perm.one ρ hr₁
    rwa [W.tr_fix Perm.one r₁ (fun _ _ => rfl)] at this
  have hC'u₁ : W.Comp C' (W.tr ρ y₁) b₁' := by
    obtain ⟨u, hu, hu'⟩ := (W.assoc (W.tr ρ r₁') D₁ C' b₁').2 ⟨E₁, hE₁, hb₁'⟩
    rwa [W.comp_fun hu hu₁] at hu'
  have hbis' : W.Bisim a₀' (W.tr ρ y₁) :=
    Bisim.trans ⟨S₀, hS₀, hS₀'⟩ (bisim_of_suppEquiv (ha₁'.trans ⟨ρ, rfl⟩))
  exact ⟨b₁', ⟨K₁, r₁, W.tr ρ r₁', E₁, b₁', hrule, hE₁act, hipoX, hloc, hb₁',
    SPreCat.SuppEquiv.refl _⟩, y₀, hb₀', K, a₀', W.tr ρ y₁, C', hbis', hC'a₀', hC'u₁⟩

/-- **TR-580 Theorem 5.5 (congruence of wide bisimilarity)**: in a wide
    reactive system with RPOs, if `a₀ ∼ a₁` then `C ∘ a₀ ∼ C ∘ a₁`. -/
theorem bisim_congr (hR : W.HasRPOs) {I J : W.Obj} {a₀ a₁ : W.Hom W.origin I}
    (C : W.Hom I J) {x₀ x₁ : W.Hom W.origin J} (h : W.Bisim a₀ a₁) (h₀ : W.Comp C a₀ x₀)
    (h₁ : W.Comp C a₁ x₁) : W.Bisim x₀ x₁ := by
  refine bisim_upto (S := fun {J} (x₀ x₁ : W.Hom W.origin J) =>
      ∃ (I : W.Obj) (a₀ a₁ : W.Hom W.origin I) (C : W.Hom I J),
        W.Bisim a₀ a₁ ∧ W.Comp C a₀ x₀ ∧ W.Comp C a₁ x₁) ⟨?_, ?_⟩ ⟨I, a₀, a₁, C, h, h₀, h₁⟩
  · rintro J x₀ x₁ ⟨I, a₀, a₁, C, h, h₀, h₁⟩
    exact ⟨I, a₁, a₀, C, h.symm, h₁, h₀⟩
  · rintro J J' x₀ x₁ M μ b₀' ⟨I, a₀, a₁, C, h, h₀, h₁⟩ htr hM
    obtain ⟨b₁', htr₁, y₀, hy₀, K, a₀', a₁', C', hbis, hC₀, hC₁⟩ :=
      congr_step hR C M μ b₀' h h₀ h₁ htr hM
    exact ⟨b₁', htr₁, y₀, b₁', hy₀, ⟨K, a₀', a₁', C', hbis, hC₀, hC₁⟩,
      SPreCat.SuppEquiv.refl _⟩

end WRS

/-! ### Notation (scoped: `open Bigraph.Concrete`) -/

/-- `a ⟶[W] a'`: reaction in the wide reactive system `W`. -/
scoped notation:50 a:51 " ⟶[" W "] " b:51 => WRS.React W a b

/-- `a ─[L, λ]→ a'`: a standard transition with label `L` at location `λ`,
    the system left implicit. -/
scoped notation:50 a:51 " ─[" L ", " loc "]→ " b:51 => WRS.Trans _ a L loc b

@[scoped app_unexpander WRS.Trans]
def unexpandTrans : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $a $L $loc $b) => `($a ─[$L, $loc]→ $b)
  | _ => throw ()

/-- `a ─[L]→ a'`: an unlocated transition, the system left implicit. -/
scoped notation:50 a:51 " ─[" L "]→ " b:51 => WRS.UTrans _ a L b

@[scoped app_unexpander WRS.UTrans]
def unexpandUTrans : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $a $L $b) => `($a ─[$L]→ $b)
  | _ => throw ()

/-- `a ∼ b`: wide bisimilarity, the system left implicit. -/
scoped notation:50 a:51 " ∼ " b:51 => WRS.Bisim _ a b

@[scoped app_unexpander WRS.Bisim]
def unexpandBisim : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $a $b) => `($a ∼ $b)
  | _ => throw ()

end Bigraph.Concrete

