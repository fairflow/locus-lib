/-
  **Derived transitions and the congruence of bisimilarity** ([LM00],
  Leifer & Milner, CONCUR 2000), for any category.

  A reactive system has rules `(l, r)` between agents `0 → m` and reactive
  contexts closed under composition and decomposition (Def 3).  An agent
  `a` has a transition labelled by a context `F` when `F ∘ a = D ∘ l` is an
  IDEM PUSHOUT (IPO): the label is just large enough for a rule to apply
  (Defs 1, 2, 5).  If every such square has a RELATIVE PUSHOUT (RPO),
  bisimilarity over these transitions is a congruence: preserved by every
  context (`bisim_cong`, their Thm 1), proved once for every rule set.

  Proved here constructively, with no axioms: Prop 1 (`ipo_of_rpo`), IPO
  pasting in both directions (`ipo_paste`, `ipo_unpaste`; the paper's
  hypothesis that the square of its Fig. 3(2) has an RPO is read as an RPO
  for the square `(a, l; F ∘ C, E ∘ D')`, which redex-RPOs supply at both
  uses), Prop 3 (`react_of_trans`) and Thm 1.  The statements were fixed
  and screened before the proofs.

  What this does NOT give: any category of bigraphs with redex-RPOs.  That
  is the instance question, taken up in `Bigraph/Concrete`.
-/

set_option autoImplicit false

namespace Bigraph.Reactive

universe u v

set_option linter.checkUnivs false in
/-- A category, as far as Leifer and Milner use one.  `comp g f` is `g ∘ f`. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (m : Obj) → Hom m m
  comp : {k m n : Obj} → Hom m n → Hom k m → Hom k n
  id_comp : ∀ {m n : Obj} (f : Hom m n), comp (id n) f = f
  comp_id : ∀ {m n : Obj} (f : Hom m n), comp f (id m) = f
  assoc : ∀ {k l m n : Obj} (h : Hom m n) (g : Hom l m) (f : Hom k l),
    comp h (comp g f) = comp (comp h g) f

variable (𝒞 : Cat.{u, v})

/-- **RPO** (Def 1) for the square `g₀ ∘ f₀ = g₁ ∘ f₁`: a candidate
    `h₀, h₁, h` through which every other candidate factors uniquely. -/
structure RPO {k m₀ m₁ n : 𝒞.Obj} (f₀ : 𝒞.Hom k m₀) (f₁ : 𝒞.Hom k m₁)
    (g₀ : 𝒞.Hom m₀ n) (g₁ : 𝒞.Hom m₁ n) where
  l : 𝒞.Obj
  h₀ : 𝒞.Hom m₀ l
  h₁ : 𝒞.Hom m₁ l
  h : 𝒞.Hom l n
  comm : 𝒞.comp h₀ f₀ = 𝒞.comp h₁ f₁
  left : 𝒞.comp h h₀ = g₀
  right : 𝒞.comp h h₁ = g₁
  univ : ∀ (l' : 𝒞.Obj) (h₀' : 𝒞.Hom m₀ l') (h₁' : 𝒞.Hom m₁ l') (h' : 𝒞.Hom l' n),
    𝒞.comp h₀' f₀ = 𝒞.comp h₁' f₁ → 𝒞.comp h' h₀' = g₀ → 𝒞.comp h' h₁' = g₁ →
    ∃ c : 𝒞.Hom l l', (𝒞.comp h' c = h ∧ 𝒞.comp c h₀ = h₀' ∧ 𝒞.comp c h₁ = h₁') ∧
      ∀ c' : 𝒞.Hom l l', 𝒞.comp h' c' = h → 𝒞.comp c' h₀ = h₀' → 𝒞.comp c' h₁ = h₁' → c' = c

/-- **IPO** (Def 2): the square itself, with `id`, is an RPO for it. -/
def IsIPO {k m₀ m₁ n : 𝒞.Obj} (f₀ : 𝒞.Hom k m₀) (f₁ : 𝒞.Hom k m₁)
    (g₀ : 𝒞.Hom m₀ n) (g₁ : 𝒞.Hom m₁ n) : Prop :=
  𝒞.comp g₀ f₀ = 𝒞.comp g₁ f₁ ∧
  ∀ (l' : 𝒞.Obj) (h₀' : 𝒞.Hom m₀ l') (h₁' : 𝒞.Hom m₁ l') (h' : 𝒞.Hom l' n),
    𝒞.comp h₀' f₀ = 𝒞.comp h₁' f₁ → 𝒞.comp h' h₀' = g₀ → 𝒞.comp h' h₁' = g₁ →
    ∃ c : 𝒞.Hom n l', (𝒞.comp h' c = 𝒞.id n ∧ 𝒞.comp c g₀ = h₀' ∧ 𝒞.comp c g₁ = h₁') ∧
      ∀ c' : 𝒞.Hom n l', 𝒞.comp h' c' = 𝒞.id n → 𝒞.comp c' g₀ = h₀' → 𝒞.comp c' g₁ = h₁' → c' = c

/-- **Reactive system** (Def 3): a distinguished object `0`, reaction rules
    between agents `0 → m`, and reactive contexts forming a subcategory
    closed under decomposition. -/
structure Reactive where
  zero : 𝒞.Obj
  Reacts : {m : 𝒞.Obj} → 𝒞.Hom zero m → 𝒞.Hom zero m → Prop
  D : {m n : 𝒞.Obj} → 𝒞.Hom m n → Prop
  D_id : ∀ m, D (𝒞.id m)
  D_comp : ∀ {k m n : 𝒞.Obj} (g : 𝒞.Hom m n) (f : 𝒞.Hom k m), D g → D f → D (𝒞.comp g f)
  D_decomp : ∀ {k m n : 𝒞.Obj} (g : 𝒞.Hom m n) (f : 𝒞.Hom k m), D (𝒞.comp g f) → D g ∧ D f

variable {𝒞} (R : Reactive 𝒞)

/-- **Reaction** (Def 4). -/
def React {n : 𝒞.Obj} (a a' : 𝒞.Hom R.zero n) : Prop :=
  ∃ (m : 𝒞.Obj) (l r : 𝒞.Hom R.zero m) (D : 𝒞.Hom m n),
    R.Reacts l r ∧ R.D D ∧ a = 𝒞.comp D l ∧ a' = 𝒞.comp D r

/-- **Labelled transition** (Def 5): `a —F→ a'` when `F ∘ a = D ∘ l` is an
    IPO for a rule `(l, r)` and a reactive `D`, and `a' = D ∘ r`. -/
def Trans {m n : 𝒞.Obj} (a : 𝒞.Hom R.zero m) (F : 𝒞.Hom m n) (a' : 𝒞.Hom R.zero n) : Prop :=
  ∃ (m' : 𝒞.Obj) (l r : 𝒞.Hom R.zero m') (D : 𝒞.Hom m' n),
    R.Reacts l r ∧ R.D D ∧ IsIPO 𝒞 a l F D ∧ a' = 𝒞.comp D r

/-- **Bisimulation** (Def 6) over the labelled transitions. -/
def IsBisim (S : {m : 𝒞.Obj} → 𝒞.Hom R.zero m → 𝒞.Hom R.zero m → Prop) : Prop :=
  ∀ {m : 𝒞.Obj} (a b : 𝒞.Hom R.zero m), S a b →
    (∀ {n : 𝒞.Obj} (F : 𝒞.Hom m n) a', Trans R a F a' → ∃ b', Trans R b F b' ∧ S a' b') ∧
    (∀ {n : 𝒞.Obj} (F : 𝒞.Hom m n) b', Trans R b F b' → ∃ a', Trans R a F a' ∧ S a' b')

/-- `~₁`, the largest bisimulation. -/
def Bisimilar {m : 𝒞.Obj} (a b : 𝒞.Hom R.zero m) : Prop :=
  ∃ S : {m : 𝒞.Obj} → 𝒞.Hom R.zero m → 𝒞.Hom R.zero m → Prop, IsBisim R S ∧ S a b

/-- `a ⟶[R] a'`: reaction in the reactive system `R`. -/
scoped notation:50 a:51 " ⟶[" R "] " b:51 => React R a b

/-- `a ─[F]→ a'`: the labelled transition, the system left implicit. -/
scoped notation:50 a:51 " ─[" F "]→ " b:51 => Trans _ a F b

@[scoped app_unexpander Trans]
def unexpandTrans : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $a $F $b) => `($a ─[$F]→ $b)
  | _ => throw ()

/-- `a ∼ b`: bisimilarity, the system left implicit. -/
scoped notation:50 a:51 " ∼ " b:51 => Bisimilar _ a b

@[scoped app_unexpander Bisimilar]
def unexpandBisimilar : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $a $b) => `($a ∼ $b)
  | _ => throw ()

/-- **Redex-RPOs** (Def 7). -/
def HasRedexRPOs : Prop :=
  ∀ {m m' n : 𝒞.Obj} (l r : 𝒞.Hom R.zero m') (a : 𝒞.Hom R.zero m) (F : 𝒞.Hom m n)
    (D : 𝒞.Hom m' n), R.Reacts l r → R.D D → 𝒞.comp F a = 𝒞.comp D l → Nonempty (RPO 𝒞 a l F D)

/-! ## Propositions 1–3 and Theorem 1 -/

/-- **Prop 1**: the square of an RPO's candidate is an IPO. -/
theorem ipo_of_rpo {k m₀ m₁ n : 𝒞.Obj} {f₀ : 𝒞.Hom k m₀} {f₁ : 𝒞.Hom k m₁}
    {g₀ : 𝒞.Hom m₀ n} {g₁ : 𝒞.Hom m₁ n} (P : RPO 𝒞 f₀ f₁ g₀ g₁) :
    IsIPO 𝒞 f₀ f₁ P.h₀ P.h₁ := by
  refine ⟨P.comm, ?_⟩
  intro l' h₀' h₁' h' hc e0 e1
  obtain ⟨c, ⟨c1, c2, c3⟩, cu⟩ := P.univ l' h₀' h₁' (𝒞.comp P.h h') hc
    (by rw [← 𝒞.assoc, e0, P.left]) (by rw [← 𝒞.assoc, e1, P.right])
  obtain ⟨c₀, _, u₀⟩ := P.univ P.l P.h₀ P.h₁ P.h P.comm P.left P.right
  have x1 : 𝒞.comp h' c = c₀ :=
    u₀ _ (by rw [𝒞.assoc, c1]) (by rw [← 𝒞.assoc, c2, e0]) (by rw [← 𝒞.assoc, c3, e1])
  have x2 : 𝒞.id P.l = c₀ := u₀ _ (𝒞.comp_id _) (𝒞.id_comp _) (𝒞.id_comp _)
  refine ⟨c, ⟨x1.trans x2.symm, c2, c3⟩, ?_⟩
  intro c' u1 u2 u3
  exact cu c' (by rw [← 𝒞.assoc, u1, 𝒞.comp_id]) u2 u3

/-- **Prop 2 (i), IPO pasting**: in the diagram
        k --a--> m --C--> m₂
        |l       |F'      |F
        m' -D'-> n' --E--> n
    two IPO squares make an IPO rectangle (top `C ∘ a`, right `F`), given an
    RPO for the square with top `a` and right `F ∘ C`.  (The paper's
    hypothesis is that the square of its Fig. 3(2) has an RPO; reading that
    figure as this square is an interpretation.  Screened on paper: the
    proof goes through with this one, which redex-RPOs supply.) -/
theorem ipo_paste {k m m₂ m' n' n : 𝒞.Obj} {a : 𝒞.Hom k m} {l : 𝒞.Hom k m'}
    {C : 𝒞.Hom m m₂} {F' : 𝒞.Hom m n'} {F : 𝒞.Hom m₂ n} {D' : 𝒞.Hom m' n'} {E : 𝒞.Hom n' n}
    (P : RPO 𝒞 a l (𝒞.comp F C) (𝒞.comp E D'))
    (hleft : IsIPO 𝒞 a l F' D') (hright : IsIPO 𝒞 C F' F E) :
    IsIPO 𝒞 (𝒞.comp C a) l F (𝒞.comp E D') := by
  obtain ⟨q, p₀, p₁, p, pcomm, _, _, puniv⟩ := P
  have hl1 := hleft.1
  have hr1 := hright.1
  -- `cc : q → n'`, the mediator from the RPO to the candidate `(F', D', E)`
  obtain ⟨cc, ⟨cc1, cc2, cc3⟩, _⟩ := puniv n' F' D' E hl1 hr1.symm rfl
  -- `d : n' → q`, the mediator from the left IPO to the candidate `(p₀, p₁, cc)`
  obtain ⟨d, ⟨d1, d2, d3⟩, _⟩ := hleft.2 q p₀ p₁ cc pcomm cc2 cc3
  have pd : 𝒞.comp p d = E := by rw [← cc1, ← 𝒞.assoc, d1, 𝒞.comp_id]
  refine ⟨by rw [𝒞.assoc, hr1, ← 𝒞.assoc, hl1, 𝒞.assoc], ?_⟩
  intro l' h₀ h₁ h' hc e0 e1
  obtain ⟨k, ⟨k1, k2, k3⟩, ku⟩ := puniv l' (𝒞.comp h₀ C) h₁ h'
    (by rw [← 𝒞.assoc, hc]) (by rw [𝒞.assoc, e0]) e1
  obtain ⟨c, ⟨c1, c2, c3⟩, cu⟩ := hright.2 l' h₀ (𝒞.comp k d) h'
    (by rw [← 𝒞.assoc, d2, k2]) e0 (by rw [𝒞.assoc, k1, pd])
  refine ⟨c, ⟨c1, c2, by rw [𝒞.assoc, c3, ← 𝒞.assoc, d3, k3]⟩, ?_⟩
  intro c'' u1 u2 u3
  have hk : 𝒞.comp (𝒞.comp c'' E) cc = k := ku _
    (by rw [𝒞.assoc, 𝒞.assoc, u1, 𝒞.id_comp, cc1])
    (by rw [← 𝒞.assoc, cc2, ← 𝒞.assoc, ← hr1, 𝒞.assoc, u2])
    (by rw [← 𝒞.assoc, cc3, ← 𝒞.assoc, u3])
  exact cu c'' u1 u2 (by rw [← hk, ← 𝒞.assoc, d1, 𝒞.comp_id])

/-- **Prop 2 (ii)**: an IPO rectangle whose left square is an IPO has an
    IPO right square, given an RPO for the rectangle's square. -/
theorem ipo_unpaste {k m m₂ m' n' n : 𝒞.Obj} {a : 𝒞.Hom k m} {l : 𝒞.Hom k m'}
    {C : 𝒞.Hom m m₂} {F' : 𝒞.Hom m n'} {F : 𝒞.Hom m₂ n} {D' : 𝒞.Hom m' n'} {E : 𝒞.Hom n' n}
    (P : RPO 𝒞 a l (𝒞.comp F C) (𝒞.comp E D'))
    (hrect : IsIPO 𝒞 (𝒞.comp C a) l F (𝒞.comp E D')) (hleft : IsIPO 𝒞 a l F' D')
    (hcomm : 𝒞.comp F C = 𝒞.comp E F') : IsIPO 𝒞 C F' F E := by
  obtain ⟨q, p₀, p₁, p, pcomm, _, _, puniv⟩ := P
  have hl1 := hleft.1
  obtain ⟨cc, ⟨cc1, cc2, cc3⟩, _⟩ := puniv n' F' D' E hl1 hcomm.symm rfl
  obtain ⟨d, ⟨d1, _, _⟩, _⟩ := hleft.2 q p₀ p₁ cc pcomm cc2 cc3
  refine ⟨hcomm, ?_⟩
  intro l' h₀ h₁ h' hc e0 e1
  have hc' : 𝒞.comp h₀ (𝒞.comp C a) = 𝒞.comp (𝒞.comp h₁ D') l := by
    rw [𝒞.assoc, hc, ← 𝒞.assoc, hl1, 𝒞.assoc]
  obtain ⟨c, ⟨c1, c2, c3⟩, cu⟩ := hrect.2 l' h₀ (𝒞.comp h₁ D') h' hc' e0
    (by rw [𝒞.assoc, e1])
  obtain ⟨k, _, ku⟩ := puniv l' (𝒞.comp h₀ C) (𝒞.comp h₁ D') h'
    (by rw [← 𝒞.assoc, hc']) (by rw [𝒞.assoc, e0]) (by rw [𝒞.assoc, e1])
  have x1 : 𝒞.comp (𝒞.comp c E) cc = k := ku _
    (by rw [𝒞.assoc, 𝒞.assoc, c1, 𝒞.id_comp, cc1])
    (by rw [← 𝒞.assoc, cc2, ← 𝒞.assoc, ← hcomm, 𝒞.assoc, c2])
    (by rw [← 𝒞.assoc, cc3, ← 𝒞.assoc, c3])
  have x2 : 𝒞.comp h₁ cc = k := ku _
    (by rw [𝒞.assoc, e1, cc1])
    (by rw [← 𝒞.assoc, cc2, hc])
    (by rw [← 𝒞.assoc, cc3])
  have cE : 𝒞.comp c E = h₁ :=
    calc 𝒞.comp c E = 𝒞.comp (𝒞.comp c E) (𝒞.comp cc d) := by rw [d1, 𝒞.comp_id]
      _ = 𝒞.comp (𝒞.comp (𝒞.comp c E) cc) d := 𝒞.assoc _ _ _
      _ = 𝒞.comp (𝒞.comp h₁ cc) d := by rw [x1, x2]
      _ = h₁ := by rw [← 𝒞.assoc, d1, 𝒞.comp_id]
  refine ⟨c, ⟨c1, c2, cE⟩, ?_⟩
  intro c'' u1 u2 u3
  exact cu c'' u1 u2 (by rw [𝒞.assoc, u3])

/-- **Prop 3**: a labelled transition is a reaction in its label. -/
theorem react_of_trans {m n : 𝒞.Obj} {a : 𝒞.Hom R.zero m} {F : 𝒞.Hom m n}
    {a' : 𝒞.Hom R.zero n} (h : Trans R a F a') : React R (𝒞.comp F a) a' := by
  obtain ⟨m', l, r, D, hlr, hD, hipo, ha'⟩ := h
  exact ⟨m', l, r, D, hlr, hD, hipo.1, ha'⟩

/-! ## Helpers for Theorem 1 -/

/-- The converse of a bisimulation is a bisimulation. -/
theorem isBisim_symm {S : {m : 𝒞.Obj} → 𝒞.Hom R.zero m → 𝒞.Hom R.zero m → Prop}
    (hS : IsBisim R S) : IsBisim R (fun x y => S y x) := by
  intro m a b hab
  exact ⟨fun F a' ht => (hS b a hab).2 F a' ht, fun F b' ht => (hS b a hab).1 F b' ht⟩

/-- `~₁` is symmetric. -/
theorem bisimilar_symm {m : 𝒞.Obj} {a b : 𝒞.Hom R.zero m} (h : Bisimilar R a b) :
    Bisimilar R b a := by
  obtain ⟨S, hS, hab⟩ := h
  exact ⟨fun x y => S y x, isBisim_symm R hS, hab⟩

/-- The closure of `~₁` under contexts: `(C ∘ a, C ∘ b)` with `a ~₁ b`. -/
def Ctx {n : 𝒞.Obj} (x y : 𝒞.Hom R.zero n) : Prop :=
  ∃ (m : 𝒞.Obj) (C : 𝒞.Hom m n) (a b : 𝒞.Hom R.zero m),
    Bisimilar R a b ∧ x = 𝒞.comp C a ∧ y = 𝒞.comp C b

/-- One half of the transfer property of `Ctx`. -/
theorem ctx_step (hR : HasRedexRPOs R) {m n : 𝒞.Obj} (C : 𝒞.Hom m n)
    {a b : 𝒞.Hom R.zero m} (h : Bisimilar R a b) {n₂ : 𝒞.Obj} (F : 𝒞.Hom n n₂)
    (a' : 𝒞.Hom R.zero n₂) (ht : Trans R (𝒞.comp C a) F a') :
    ∃ b', Trans R (𝒞.comp C b) F b' ∧ Ctx R a' b' := by
  obtain ⟨m', l, r, D, hlr, hD, hipo, rfl⟩ := ht
  have sq : 𝒞.comp (𝒞.comp F C) a = 𝒞.comp D l := by rw [← 𝒞.assoc, hipo.1]
  obtain ⟨P⟩ := hR l r a (𝒞.comp F C) D hlr hD sq
  obtain ⟨q, F'', D', E, pcomm, pleft, pright, puniv⟩ := P
  subst pright
  let P' : RPO 𝒞 a l (𝒞.comp F C) (𝒞.comp E D') := ⟨q, F'', D', E, pcomm, pleft, rfl, puniv⟩
  have hleftA : IsIPO 𝒞 a l F'' D' := ipo_of_rpo P'
  obtain ⟨hE, hD'⟩ := R.D_decomp E D' hD
  have transA : Trans R a F'' (𝒞.comp D' r) := ⟨m', l, r, D', hlr, hD', hleftA, rfl⟩
  obtain ⟨S, hS, hab⟩ := h
  obtain ⟨b'', htb, hS''⟩ := (hS a b hab).1 F'' (𝒞.comp D' r) transA
  obtain ⟨m'', l', r', D'', hlr', hD'', hipoB, rfl⟩ := htb
  have hright : IsIPO 𝒞 C F'' F E := ipo_unpaste P' hipo hleftA pleft.symm
  have hED : R.D (𝒞.comp E D'') := R.D_comp E D'' hE hD''
  have sqB : 𝒞.comp (𝒞.comp F C) b = 𝒞.comp (𝒞.comp E D'') l' := by
    rw [← pleft, ← 𝒞.assoc, hipoB.1, 𝒞.assoc]
  obtain ⟨PB⟩ := hR l' r' b (𝒞.comp F C) (𝒞.comp E D'') hlr' hED sqB
  have hrectB : IsIPO 𝒞 (𝒞.comp C b) l' F (𝒞.comp E D'') := ipo_paste PB hipoB hright
  exact ⟨𝒞.comp (𝒞.comp E D'') r', ⟨m'', l', r', 𝒞.comp E D'', hlr', hED, hrectB, rfl⟩,
    q, E, 𝒞.comp D' r, 𝒞.comp D'' r', ⟨S, hS, hS''⟩, (𝒞.assoc _ _ _).symm,
    (𝒞.assoc _ _ _).symm⟩

/-- `Ctx` is a bisimulation. -/
theorem ctx_isBisim (hR : HasRedexRPOs R) : IsBisim R (Ctx R) := by
  intro n x y hxy
  obtain ⟨m, C, a, b, h, rfl, rfl⟩ := hxy
  refine ⟨fun F a' ht => ctx_step R hR C h F a' ht, fun F b' ht => ?_⟩
  obtain ⟨a', ht', m₁, C₁, a₁, b₁, h₁, e1, e2⟩ := ctx_step R hR C (bisimilar_symm R h) F b' ht
  exact ⟨a', ht', m₁, C₁, b₁, a₁, bisimilar_symm R h₁, e2, e1⟩

/-- **Theorem 1 (strong congruence)**: with all redex-RPOs, bisimilarity is
    preserved by every context. -/
theorem bisim_cong (hR : HasRedexRPOs R) {m n : 𝒞.Obj} (C : 𝒞.Hom m n)
    {a b : 𝒞.Hom R.zero m} (h : Bisimilar R a b) :
    Bisimilar R (𝒞.comp C a) (𝒞.comp C b) :=
  ⟨Ctx R, ctx_isBisim R hR, m, C, a, b, h, rfl, rfl⟩

end Bigraph.Reactive

