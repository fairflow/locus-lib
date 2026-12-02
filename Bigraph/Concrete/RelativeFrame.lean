/-
  **The frame of TR-580 Theorem 13.7's proof**: a transition of `C ∘ a₀`
  splits through an RPO into a transition of `a₀` and a context, and a
  relation is contained in bisimilarity once every transition of one side
  is matched with the reacta related by the chain closure of its context
  closure ([JM04, §13, pp. 85–86]).

  `lift_step` is the part of Theorem 5.5's matching step that does not use
  bisimilarity: from `C ∘ a₀ —M▷_μ b₀'` it extracts `a₀ —L▷_λ a₀'` and a
  context `E` with `b₀' ≏ E ∘ a₀'`, and lifts EVERY transition
  `a₁ —L▷_λ a₁'` back to `C ∘ a₁ —M▷_μ E ∘ a₁''`, `a₁'' ≏ a₁'`.

  `CtxRel P` is TR-580's `S = {(C ∘ a₀, C ∘ a₁) | P a₀ a₁}`; its chain
  closure `(S^≏)*` is closed under contexts (`chain_context`), and
  `bisim_of_match` is the argument of p. 85: if each transition of `a₀` is
  matched by `a₁` with the reacta in `(S^≏)*`, then `S` is a bisimulation up
  to `≏` and transitive closure, and `P ⊆ ∼`.

  Relative bisimilarity for a sub-transition system that respects `≏`
  respects `≏` on each side (`relBisim_suppEquiv`).
-/
import Bigraph.Concrete.Relative

set_option autoImplicit false

namespace Bigraph.Concrete

universe u v

namespace WRS

variable {W : WRS.{u, v}}

/-- **The RPO split of a transition in a context** (the steps of TR-580
    Thm 5.5's proof that do not use bisimilarity): a transition of
    `C ∘ a₀` yields a transition `a₀ —L▷_λ a₀'` and a context `E` with
    `b₀' ≏ E ∘ a₀'`; `L ∘ a₁` is defined; and every transition
    `a₁ —L▷_λ a₁'` lifts to `C ∘ a₁ —M▷_μ b₁'` with `b₁' = E ∘ a₁''`,
    `a₁'' ≏ a₁'`. -/
theorem lift_step (hR : W.HasRPOs) {I J J' : W.Obj} {a₀ a₁ : W.Hom W.origin I}
    (C : W.Hom I J) {x₀ x₁ : W.Hom W.origin J} (M : W.Hom J J')
    (μ : Fin (W.width J') → Prop) (b₀' : W.Hom W.origin J')
    (h₀ : W.Comp C a₀ x₀) (h₁ : W.Comp C a₁ x₁) (htr : W.Trans x₀ M μ b₀')
    (hM : ∃ z, W.Comp M x₁ z) :
    ∃ (K : W.Obj) (L : W.Hom I K) (lam : Fin (W.width K) → Prop) (a₀' : W.Hom W.origin K)
      (E : W.Hom K J'), W.Trans a₀ L lam a₀' ∧ (∃ x, W.Comp L a₁ x) ∧
      (∃ y₀, W.SuppEquiv b₀' y₀ ∧ W.Comp E a₀' y₀) ∧
      ∀ a₁', W.Trans a₁ L lam a₁' → ∃ b₁', W.Trans x₁ M μ b₁' ∧
        ∃ a₁'', W.SuppEquiv a₁' a₁'' ∧ W.Comp E a₁'' b₁' := by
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
  refine ⟨K, L, _, a₀', C', htr₀, hLa₁, ⟨y₀, hb₀', hC'a₀'⟩, ?_⟩
  intro a₁' htr₁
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
  exact ⟨b₁', ⟨K₁, r₁, W.tr ρ r₁', E₁, b₁', hrule, hE₁act, hipoX, hloc, hb₁',
    SPreCat.SuppEquiv.refl _⟩, W.tr ρ y₁, ha₁'.trans ⟨ρ, rfl⟩, hC'u₁⟩

/-! ## Chains in contexts -/

/-- `S` is closed under contexts. -/
def CtxClosed (S : W.ARel) : Prop :=
  ∀ {I J : W.Obj} {x y : W.Hom W.origin I} (E : W.Hom I J) {x' y' : W.Hom W.origin J},
    S x y → W.Comp E x x' → W.Comp E y y' → S x' y'

/-- `S` is closed under translating both sides at once. -/
def TrClosed (S : W.ARel) : Prop :=
  ∀ {I : W.Obj} {x y : W.Hom W.origin I} (π : Perm), S x y → S (W.tr π x) (W.tr π y)

/-- **Chains are closed under contexts**, the context taken up to `≏`: if
    `a (S^≏)* c` then `E ∘ a (S^≏)* E' ∘ c` for `E ≏ E'`, when `S` is closed
    under contexts and under translation. -/
theorem chain_context {S : W.ARel} (hC : CtxClosed S) (hT : TrClosed S) {I J : W.Obj}
    {a c : W.Hom W.origin I} (h : Chain S a c) :
    ∀ (E E' : W.Hom I J), W.SuppEquiv E E' → ∀ {x y : W.Hom W.origin J},
      W.Comp E a x → W.Comp E' c y → Chain S x y := by
  induction h with
  | supp hac =>
      intro E E' hE x y hx hy
      obtain ⟨π, rfl⟩ := hac
      obtain ⟨σ, rfl⟩ := hE
      obtain ⟨τ, hτa, hτE⟩ := exists_common_tr π σ ⟨x, hx⟩ ⟨y, hy⟩
      have hτ := W.tr_comp τ hx
      rw [hτa, hτE] at hτ
      exact .supp ⟨τ, W.comp_fun hτ hy⟩
  | @rel a c hac =>
      intro E E' hE x y hx hy
      obtain ⟨σ, rfl⟩ := hE
      obtain ⟨NE, hNE⟩ := W.supp_bound E
      obtain ⟨NE', hNE'⟩ := W.supp_bound (W.tr σ E)
      obtain ⟨Na, hNa⟩ := W.supp_bound a
      obtain ⟨Nc, hNc⟩ := W.supp_bound c
      obtain ⟨π, -, hπ⟩ :=
        SPreCat.exists_fresh (fun _ => false) 0 (fun _ h => by cases h) (Na + Nc) (NE + NE')
      have far : ∀ (f : W.Hom W.origin I) (N : Nat), (∀ v, W.supp f v = true → v < N) →
          N ≤ Na + Nc → ∀ v, W.supp (W.tr π f) v = true → NE + NE' ≤ v := by
        intro f N hN hle v hv
        rw [W.supp_tr] at hv
        have := hπ (π.g v) (Nat.lt_of_lt_of_le (hN _ hv) hle) rfl
        rwa [π.fg] at this
      have fa := far a Na hNa (Nat.le_add_right Na Nc)
      have fc := far c Nc hNc (Nat.le_add_left Nc Na)
      obtain ⟨x', hx'⟩ : ∃ z, W.Comp E (W.tr π a) z := comp_of_disj fun v h1 h2 => by
        have := fa v h2; have := hNE v h1; omega
      obtain ⟨y', hy'⟩ : ∃ z, W.Comp E (W.tr π c) z := comp_of_disj fun v h1 h2 => by
        have := fc v h2; have := hNE v h1; omega
      have hS' : S x' y' := hC E (hT π hac) hx' hy'
      -- `x ≏ x'`
      have hx'' : W.Comp (W.tr Perm.one E) (W.tr π a) x' := by
        rwa [W.tr_fix Perm.one E (fun _ _ => rfl)]
      obtain ⟨τ, hτa, hτE⟩ := exists_common_tr π Perm.one ⟨x, hx⟩ ⟨x', hx''⟩
      have hτ := W.tr_comp τ hx
      rw [hτa, hτE] at hτ
      have exx' : W.SuppEquiv x x' := ⟨τ, W.comp_fun hτ hx''⟩
      -- `y ≏ y'`
      have hy'' : W.Comp (W.tr σ.inv (W.tr σ E)) (W.tr π c) y' := by
        rwa [SPreCat.tr_inv]
      obtain ⟨τ', hτc, hτE'⟩ := exists_common_tr π σ.inv ⟨y, hy⟩ ⟨y', hy''⟩
      have hτ' := W.tr_comp τ' hy
      rw [hτc, hτE'] at hτ'
      have eyy' : W.SuppEquiv y y' := ⟨τ', W.comp_fun hτ' hy''⟩
      exact .trans (.supp exx') (.trans (.rel hS') (.supp eyy'.symm))
  | @trans a b c _ _ ih₁ ih₂ =>
      intro E E' hE x y hx hy
      obtain ⟨Nb, hNb⟩ := W.supp_bound b
      obtain ⟨E'', hEE'', hfar⟩ := exists_far E Nb
      obtain ⟨z, hz⟩ : ∃ z, W.Comp E'' b z := comp_far hfar fun v hv => hNb v hv
      exact .trans (ih₁ E E'' hEE'' hx hz) (ih₂ E'' E' (hEE''.symm.trans hE) hz hy)

/-! ## The frame of Theorem 13.7 -/

/-- **The context closure** `S = {(C ∘ a₀, C ∘ a₁) | P a₀ a₁}` (TR-580
    p. 85). -/
def CtxRel (P : W.ARel) : W.ARel := fun {J} x₀ x₁ =>
  ∃ (I : W.Obj) (a₀ a₁ : W.Hom W.origin I) (C : W.Hom I J),
    P a₀ a₁ ∧ W.Comp C a₀ x₀ ∧ W.Comp C a₁ x₁

/-- **The frame of TR-580 Theorem 13.7's proof**: if every transition of
    `a₀` is matched by `a₁`, whenever `P a₀ a₁`, with the reacta related by
    `(S^≏)*` for `S = CtxRel P`, then `S` is a bisimulation up to `≏` and
    transitive closure, and `P ⊆ ∼`.
    $$\frac{P\ \text{symmetric, closed under}\ \pi\bullet \qquad
      P\,a_0\,a_1,\ a_0 \xrightarrow{L}_\lambda a_0',\ L\circ a_1\downarrow \;\Rightarrow\;
      \exists a_1'.\ a_1 \xrightarrow{L}_\lambda a_1',\ a_0' \mathrel{(S^{\doteq})^*} a_1'}
      {P \subseteq\ \sim}$$ -/
theorem bisim_of_match (hR : W.HasRPOs) {P : W.ARel}
    (hsymm : ∀ {I : W.Obj} (a b : W.Hom W.origin I), P a b → P b a)
    (htr : ∀ {I : W.Obj} (a b : W.Hom W.origin I) (π : Perm), P a b → P (W.tr π a) (W.tr π b))
    (hmatch : ∀ {I K : W.Obj} (a₀ a₁ : W.Hom W.origin I) (L : W.Hom I K)
      (lam : Fin (W.width K) → Prop) (a₀' : W.Hom W.origin K), P a₀ a₁ →
        W.Trans a₀ L lam a₀' → (∃ x, W.Comp L a₁ x) →
          ∃ a₁', W.Trans a₁ L lam a₁' ∧ Chain (CtxRel P) a₀' a₁')
    {I : W.Obj} {a b : W.Hom W.origin I} (h : P a b) : W.Bisim a b := by
  have hCC : CtxClosed (CtxRel P) := by
    rintro I J x y E x' y' ⟨K, a₀, a₁, C, hP, h₀, h₁⟩ hx hy
    obtain ⟨EC, hEC, hECa₀⟩ := (W.assoc a₀ C E x').1 ⟨x, h₀, hx⟩
    obtain ⟨EC', hEC', hECa₁⟩ := (W.assoc a₁ C E y').1 ⟨y, h₁, hy⟩
    rw [W.comp_fun hEC' hEC] at hECa₁
    exact ⟨K, a₀, a₁, EC, hP, hECa₀, hECa₁⟩
  have hTC : TrClosed (CtxRel P) := by
    rintro J x y π ⟨K, a₀, a₁, C, hP, h₀, h₁⟩
    exact ⟨K, W.tr π a₀, W.tr π a₁, W.tr π C, htr a₀ a₁ π hP, W.tr_comp π h₀, W.tr_comp π h₁⟩
  refine bisim_upto_chain (S := CtxRel P) ⟨?_, ?_⟩ ⟨I, a, b, W.id I, h, W.id_left a, W.id_left b⟩
  · rintro J x y ⟨K, a₀, a₁, C, hP, h₀, h₁⟩
    exact ⟨K, a₁, a₀, C, hsymm _ _ hP, h₁, h₀⟩
  · rintro J J' x₀ x₁ M μ b₀' ⟨K, a₀, a₁, C, hP, h₀, h₁⟩ htr' hM
    obtain ⟨K', L, lam, a₀', E, htr₀, hLa₁, ⟨y₀, hb₀y₀, hEy₀⟩, hlift⟩ :=
      lift_step hR C M μ b₀' h₀ h₁ htr' hM
    obtain ⟨a₁', htr₁, hch⟩ := hmatch a₀ a₁ L lam a₀' hP htr₀ hLa₁
    obtain ⟨b₁', htrb₁, a₁'', ha₁', hEb₁⟩ := hlift a₁' htr₁
    exact ⟨b₁', htrb₁, .trans (.supp hb₀y₀)
      (chain_context hCC hTC (.trans hch (.supp ha₁')) E E (SPreCat.SuppEquiv.refl E) hEy₀ hEb₁)⟩

/-! ## Relative bisimilarity and support equivalence -/

/-- A sub-transition system **respects support equivalence**: its
    transitions are carried along `a ≏ b` and `L ≏ L'`. -/
def SubTS.Respects (M : SubTS W) : Prop :=
  ∀ {I J : W.Obj} {a b : W.Hom W.origin I} {L L' : W.Hom I J} {loc : Fin (W.width J) → Prop}
    {a' : W.Hom W.origin J}, M a L loc a' → W.SuppEquiv a b → W.SuppEquiv L L' →
      (∃ x, W.Comp L' b x) → ∃ b', M b L' loc b' ∧ W.SuppEquiv a' b'

/-- **Relative bisimilarity respects support equivalence**, on each side,
    for a sub-transition system of standard transitions that respects it. -/
theorem relBisim_suppEquiv {M : SubTS W} (hM : M.Respects)
    (hMT : ∀ {I J : W.Obj} {a : W.Hom W.origin I} {L : W.Hom I J}
      {loc : Fin (W.width J) → Prop} {a' : W.Hom W.origin J}, M a L loc a' → W.Trans a L loc a')
    {I : W.Obj} {a b a₂ b₂ : W.Hom W.origin I} (h : RelBisim M a b) (ha : W.SuppEquiv a a₂)
    (hb : W.SuppEquiv b b₂) : RelBisim M a₂ b₂ := by
  obtain ⟨T, hT, hab⟩ := h
  refine ⟨fun {I} (u v : W.Hom W.origin I) => ∃ x y, T x y ∧ W.SuppEquiv x u ∧ W.SuppEquiv y v,
    ⟨?_, ?_⟩, a, b, hab, ha, hb⟩
  · rintro I u v ⟨x, y, hxy, hxu, hyv⟩
    exact ⟨y, x, hT.1 x y hxy, hyv, hxu⟩
  · rintro I J u v L loc u' ⟨x, y, hxy, hxu, hyv⟩ - hMu hLv
    obtain ⟨Nx, hNx⟩ := W.supp_bound x
    obtain ⟨Ny, hNy⟩ := W.supp_bound y
    obtain ⟨L', hLL', hfar⟩ := exists_far L (Nx + Ny)
    have hL'x : ∃ z, W.Comp L' x z :=
      comp_far hfar fun v hv => Nat.lt_add_right Ny (hNx v hv)
    have hL'y : ∃ z, W.Comp L' y z :=
      comp_far hfar fun v hv => Nat.lt_of_lt_of_le (hNy v hv) (Nat.le_add_left Ny Nx)
    obtain ⟨x', hMx, hu'x'⟩ := hM hMu hxu.symm hLL' hL'x
    obtain ⟨y', htry, hT'⟩ := hT.2 x y L' loc x' hxy (hMT hMx) hMx hL'y
    obtain ⟨v', htrv, hy'v'⟩ := trans_respects htry hyv hLL'.symm hLv
    exact ⟨v', htrv, x', y', hT', hu'x'.symm, hy'v'⟩

end WRS

end Bigraph.Concrete

