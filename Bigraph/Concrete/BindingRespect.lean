/-
  **Lean-support equivalence for binding bigraphs, and the transfer of
  bisimilarity to abstract binding bigraphs** (TR-580 pp. 73–74 and §12:
  Prop 9.11(2), Prop 12.5, Def 9.12, Cor 12.6 for binding bigraphs).

  TR-580 (p. 73) notes that leanness means the same for binding bigraphs,
  since no idle edge can be bound, and so the results connecting IPOs with
  idle edges and leanness carry over unchanged.  Here that is the
  observation that adding fresh idle edges (`BBig.addE`), removing idle
  edges (`BBig.subE`) and discarding all of them (`BBig.lean`) change only
  the edge set: the controls, the links and the place graph, all that the
  scope rule and the repair `PortsClosed` read, are untouched, so each
  construction stays a binding bigraph, with the same proofs of both.  Then
  the arguments of `BigRespect.lean` go through in ´BBG unchanged, with
  the binding IPOs and RPOs of `BBGW`:

  * Prop 9.11(2) (`bipo_addE`): adding fresh idle edges to `A₀` and `B₁`
    preserves and reflects binding IPOs;
  * Prop 12.5(1) (`blabel_isLean`): labels are lean;
  * Prop 12.5(2) (`bleanCong_respects`): lean-support equivalence of the
    underlying bigraphs (`bleanCong`, a static congruence on `BBGW`
    including `≏`) respects the standard transitions;
  * Cor 12.6 (`blean_transfer`, `blean_congr`): `a ∼ b` iff `⟦a⟧ ∼ ⟦b⟧`, and
    bisimilarity of the abstract binding bigraphs is a congruence.

  As in `BigRespect.lean`, every ground redex is lean AND without idle names
  (Milner's condition; TR-580's "lean" alone is REFUTED for pure bigraphs,
  `IdleNameCounter.lean`, and pure bigraphs are the binding bigraphs over a
  signature with no binding port).
-/
import Bigraph.Concrete.BindingRPO

set_option autoImplicit false

namespace Bigraph.Concrete

open Big

variable {Ctrl : Type} {S : Sig Ctrl} {B : Bg.BindSig S}

namespace BBig

variable {I J K : BFace}

/-! ## Idle edges, in binding bigraphs -/

/-- **`A^E`**: `A` with the fresh idle edges `E` added; links, controls
    and places are unchanged, so the scope rule and the repair hold. -/
def addE (A : BBig B I J) (E : NSet) (h : Fresh E A.big) : BBig B I J :=
  ⟨A.big.addE E h, A.scope, A.closed⟩

/-- **`A − E`**: `A` with the idle edges `E` removed. -/
def subE (A : BBig B I J) (E : NSet) (hE : ∀ e, E.mem e = true → A.big.L.Idle e) : BBig B I J :=
  ⟨A.big.subE E hE, A.scope, A.closed⟩

/-- **`Aᴸ`**: `A` without its idle edges. -/
def lean (A : BBig B I J) : BBig B I J :=
  ⟨A.big.lean, A.scope, A.closed⟩

/-- A ´BBG composite is a ´BIG composite of the underlying bigraphs. -/
theorem comp_big {C : BBig B J K} {A : BBig B I J} {X : BBig B I K} (h : (BBG B).Comp C A X) :
    (BIG S).Comp C.big A.big X.big :=
  h

/-- **`C ∘ A = X` gives `C^E ∘ A = X^E`.** -/
theorem comp_addE_left {C : BBig B J K} {A : BBig B I J} {X : BBig B I K}
    (hc : (BBG B).Comp C A X) {E : NSet} (hC : Fresh E C.big) (hA : Fresh E A.big)
    (hx : Fresh E X.big) : (BBG B).Comp (C.addE E hC) A (X.addE E hx) :=
  Big.comp_addE_left (comp_big hc) hC hA hx

/-- **`C ∘ A = X` gives `C ∘ A^E = X^E`.** -/
theorem comp_addE_right {C : BBig B J K} {A : BBig B I J} {X : BBig B I K}
    (hc : (BBG B).Comp C A X) {E : NSet} (hC : Fresh E C.big) (hA : Fresh E A.big)
    (hx : Fresh E X.big) : (BBG B).Comp C (A.addE E hA) (X.addE E hx) :=
  Big.comp_addE_right (comp_big hc) hC hA hx

/-- **`C^E ∘ A = X'` gives `C ∘ A = X` with `X' = X^E`.** -/
theorem comp_of_addE_left {C : BBig B J K} {A : BBig B I J} {E : NSet} {hC : Fresh E C.big}
    {X' : BBig B I K} (hc : (BBG B).Comp (C.addE E hC) A X') :
    ∃ X : BBig B I K, ∃ hx : Fresh E X.big, (BBG B).Comp C A X ∧ X' = X.addE E hx := by
  obtain ⟨x, hx, ⟨hd, hxe⟩, he⟩ :=
    Big.comp_of_addE_left (B := C.big) (A := A.big) (hB := hC) (x' := X'.big) hc
  subst hxe
  exact ⟨BBig.comp C A hd, hx, ⟨hd, rfl⟩, BBig.ext he⟩

/-- **`C ∘ A^E = X'` gives `C ∘ A = X` with `X' = X^E`.** -/
theorem comp_of_addE_right {C : BBig B J K} {A : BBig B I J} {E : NSet} {hA : Fresh E A.big}
    {X' : BBig B I K} (hc : (BBG B).Comp C (A.addE E hA) X') :
    ∃ X : BBig B I K, ∃ hx : Fresh E X.big, (BBG B).Comp C A X ∧ X' = X.addE E hx := by
  obtain ⟨x, hx, ⟨hd, hxe⟩, he⟩ :=
    Big.comp_of_addE_right (B := C.big) (A := A.big) (hA := hA) (x' := X'.big) hc
  subst hxe
  exact ⟨BBig.comp C A hd, hx, ⟨hd, rfl⟩, BBig.ext he⟩

/-- **Adding the same fresh edges is injective.** -/
theorem addE_inj {A A' : BBig B I J} {E : NSet} {hA : Fresh E A.big} {hA' : Fresh E A'.big}
    (h : A.addE E hA = A'.addE E hA') : A = A' := by
  have h' : A.big.addE E hA = A'.big.addE E hA' := congrArg BBig.big h
  exact BBig.ext (Big.addE_inj h')

/-- **`(A − E)^E = A`**, for idle edges `E` of `A`. -/
theorem subE_addE (A : BBig B I J) (E : NSet) (hE : ∀ e, E.mem e = true → A.big.L.Idle e)
    (hEd : ∀ e, E.mem e = true → A.big.L.edge e = true) (h' : Fresh E (A.subE E hE).big) :
    (A.subE E hE).addE E h' = A :=
  BBig.ext (Big.subE_addE A.big E hE hEd h')

/-- A binding bigraph is its lean part with its idle edges added back. -/
theorem eq_addE_lean (A : BBig B I J) : A = A.lean.addE A.big.L.idleSet A.big.L.idleSet_fresh :=
  BBig.ext (Big.eq_addE_lean A.big)

/-- A lean binding bigraph is its own lean part. -/
theorem lean_eq_self {A : BBig B I J} (h : A.big.IsLean) : A.lean = A :=
  BBig.ext (Big.lean_eq_self h)

/-- The identity translation does nothing. -/
theorem tr_one (A : BBig B I J) : A.tr Perm.one = A :=
  BBig.ext (Big.tr_fix_eq Perm.one A.big (fun _ _ => rfl))

end BBig

/-! ## TR-580 Prop 9.11(2), binding -/

/-- **TR-580 Prop 9.11(2) for binding bigraphs**: adding fresh idle edges
    `E` to `A₀` and to `B₁` preserves and reflects binding IPOs.  `E` is
    fresh for all four arrows.  (The proof of `ipo_addE`, in ´BBG.) -/
theorem bipo_addE {H I₀ I₁ K : BFace} {A₀ : BBig B H I₀} {A₁ : BBig B H I₁} {B₀ : BBig B I₀ K}
    {B₁ : BBig B I₁ K} (E : NSet)
    (hE : ∀ v, E.mem v = true → A₀.big.L.supp v = false ∧ A₁.big.L.supp v = false ∧
      B₀.big.L.supp v = false ∧ B₁.big.L.supp v = false) :
    (BBG B).IsIPO A₀ A₁ B₀ B₁ ↔
      (BBG B).IsIPO (A₀.addE E (fun v hv => (hE v hv).1)) A₁ B₀
        (B₁.addE E (fun v hv => (hE v hv).2.2.2)) := by
  have hA₀ : Fresh E A₀.big := fun v hv => (hE v hv).1
  have hA₁ : Fresh E A₁.big := fun v hv => (hE v hv).2.1
  have hB₀ : Fresh E B₀.big := fun v hv => (hE v hv).2.2.1
  have hB₁ : Fresh E B₁.big := fun v hv => (hE v hv).2.2.2
  constructor
  · rintro ⟨⟨x, hx₀, hx₁⟩, hrpo⟩
    have hx : Fresh E x.big := fresh_comp (BBig.comp_big hx₀) hB₀ hA₀
    refine ⟨⟨x.addE E hx, BBig.comp_addE_right hx₀ hB₀ hA₀ hx,
      BBig.comp_addE_left hx₁ hB₁ hA₁ hx⟩, ?_⟩
    rintro ⟨M, C₀, C₁, C, ⟨y, hy₀, hy₁⟩, c₀, c₁⟩
    have hC : Fresh E C.big := fresh_of_comp_left (BBig.comp_big c₀) hB₀
    -- the edges `E` are idle edges of `C₁`
    have hEC₁ : ∀ e, E.mem e = true → C₁.big.L.edge e = true ∧ C₁.big.L.Idle e := by
      intro e he
      refine idle_right_of_comp (BBig.comp_big c₁) (bor_false (hC e he)).2 ?_ ?_
      · show (B₁.big.L.edge e || E.mem e) = true
        rw [he]
        cases B₁.big.L.edge e <;> rfl
      · exact (LiG.idle_of_edge_false (A := B₁.big.L) (bor_false (hB₁ e he)).2 : B₁.big.L.Idle e)
    obtain ⟨C₁', hC₁', rfl⟩ : ∃ C₁' : BBig B I₁ M, ∃ h : Fresh E C₁'.big, C₁ = C₁'.addE E h :=
      ⟨C₁.subE E (fun e he => (hEC₁ e he).2),
        fresh_subE C₁.big E _ (fun e he => (hEC₁ e he).1),
        (BBig.subE_addE C₁ E _ (fun e he => (hEC₁ e he).1) _).symm⟩
    obtain ⟨y₀, hy₀', hy₀c, rfl⟩ := BBig.comp_of_addE_right hy₀
    obtain ⟨y₁, hy₁', hy₁c, hyy⟩ := BBig.comp_of_addE_left hy₁
    have e01 : y₀ = y₁ := BBig.addE_inj hyy
    subst e01
    obtain ⟨z, hz, hzc, hzz⟩ := BBig.comp_of_addE_right c₁
    have ez : B₁ = z := BBig.addE_inj hzz
    subst ez
    obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ := hrpo ⟨M, C₀, C₁', C, ⟨y₀, hy₀c, hy₁c⟩, c₀, hzc⟩
    have hj : Fresh E j.big := fun v _ => supp_empty_of_comp_id (BBig.comp_big m₂) v
    refine ⟨j, ⟨m₀, BBig.comp_addE_right m₁ hj hB₁ hC₁', m₂⟩, ?_⟩
    rintro j' ⟨n₀, n₁, n₂⟩
    obtain ⟨w, hw, hwc, hww⟩ := BBig.comp_of_addE_right n₁
    have ew : C₁' = w := BBig.addE_inj hww
    subst ew
    exact hu j' ⟨n₀, hwc, n₂⟩
  · rintro ⟨⟨x, hx₀, hx₁⟩, hrpo⟩
    obtain ⟨x₀, hx₀', hx₀c, rfl⟩ := BBig.comp_of_addE_right hx₀
    obtain ⟨x₁, hx₁', hx₁c, hxx⟩ := BBig.comp_of_addE_left hx₁
    have e01 : x₀ = x₁ := BBig.addE_inj hxx
    subst e01
    refine ⟨⟨x₀, hx₀c, hx₁c⟩, ?_⟩
    rintro ⟨M, C₀, C₁, C, ⟨y, hy₀, hy₁⟩, c₀, c₁⟩
    have hC : Fresh E C.big := fresh_of_comp_left (BBig.comp_big c₀) hB₀
    have hC₀ : Fresh E C₀.big := fresh_of_comp_right (BBig.comp_big c₀) hB₀
    have hC₁ : Fresh E C₁.big := fresh_of_comp_right (BBig.comp_big c₁) hB₁
    have hy : Fresh E y.big := fresh_comp (BBig.comp_big hy₀) hC₀ hA₀
    obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ := hrpo ⟨M, C₀, C₁.addE E hC₁, C,
      ⟨y.addE E hy, BBig.comp_addE_right hy₀ hC₀ hA₀ hy, BBig.comp_addE_left hy₁ hC₁ hA₁ hy⟩, c₀,
      BBig.comp_addE_right c₁ hC hC₁ hB₁⟩
    obtain ⟨w, hw, hwc, hww⟩ := BBig.comp_of_addE_right m₁
    have ew : C₁ = w := BBig.addE_inj hww
    subst ew
    refine ⟨j, ⟨m₀, hwc, m₂⟩, ?_⟩
    rintro j' ⟨n₀, n₁, n₂⟩
    have hj' : Fresh E j'.big := fun v _ => supp_empty_of_comp_id (BBig.comp_big n₂) v
    exact hu j' ⟨n₀, BBig.comp_addE_right n₁ hj' hB₁ hC₁, n₂⟩

/-! ## The congruence `≎`, binding -/

/-- **Lean-support equivalence is a static congruence on binding bigraphs,
    including `≏`** (TR-580 p. 73 and Def 9.12): `f ≎ g` when the
    underlying bigraphs are lean-support equivalent. -/
def bleanCong (R : {J : BFace} → BBig B BFace.origin J → BBig B BFace.origin J → Prop)
    (hR : ∀ {J : BFace} {r r' : BBig B BFace.origin J} (π σ : Perm), R r r' →
      R (r.tr π) (r'.tr σ)) :
    (BBGW B R hR).StaticCong where
  r f g := Big.LeanEquiv f.big g.big
  refl f := LeanEquiv.refl f.big
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂
  supp := by
    intro a b f g h
    obtain ⟨π, e⟩ := h
    exact LeanEquiv.of_tr π (congrArg BBig.big e)
  comp := by
    intro a b c g g' f f' h h' hg hf hc hc'
    exact (leanCong (S := S) (fun _ _ => False) (fun _ _ h => h)).comp (g := g.big) (g' := g'.big)
      (f := f.big) (f' := f'.big) (h := h.big) (h' := h'.big) hg hf hc hc'

/-! ## Labels are lean, binding -/

variable {R : {J : BFace} → BBig B BFace.origin J → BBig B BFace.origin J → Prop}
  {hR : ∀ {J : BFace} {r r' : BBig B BFace.origin J} (π σ : Perm), R r r' →
    R (r.tr π) (r'.tr σ)}

/-- **Labels are lean** (TR-580 Prop 12.5(1)) for binding bigraphs, for
    lean redexes without idle names.  (The proof of `label_isLean`, in
    ´BBG: the relative bound `(Lᴸ, D − E, id^E)` is binding.) -/
theorem blabel_isLean
    (hRl : ∀ {J} {r r' : BBig B BFace.origin J}, R r r' → r.big.IsLean ∧ r.big.NoIdleNames)
    {I J} {a : BBig B BFace.origin I} {L : BBig B I J} {loc} {a'}
    (h : (BBGW B R hR).Trans a L loc a') : L.big.IsLean := by
  obtain ⟨K, r, r', D, y, hr, -, hipo, -, -, -⟩ := h
  obtain ⟨hrl, hrn⟩ := hRl hr
  have hipo' : (BBG B).IsIPO a r L D := hipo
  obtain ⟨⟨x, hLa, hDr⟩, hrpo⟩ := hipo'
  intro e he
  cases hu : L.big.L.usedB e with
  | true => exact (L.big.L.usedB_iff e).mp hu
  | false =>
    exfalso
    have hEL : ∀ f, L.big.L.idleSet.mem f = true → L.big.L.edge f = true ∧ L.big.L.Idle f :=
      fun f hf => L.big.L.idleSet_spec hf
    -- the idle edges of `L` are idle edges of `D`
    have hED : ∀ f, L.big.L.idleSet.mem f = true → D.big.L.edge f = true ∧ D.big.L.Idle f := by
      intro f hf
      have ha : a.big.L.supp f = false :=
        supp_false_of_comp (BBig.comp_big hLa) (L.big.L.supp_of_edge (hEL f hf).1)
      refine idle_left_of_comp (BBig.comp_big hDr) hrl hrn ?_ ?_
      · rw [edge_of_comp (BBig.comp_big hLa), (hEL f hf).1]
        cases a.big.L.edge f <;> rfl
      · exact idle_comp (BBig.comp_big hLa) (LiG.idle_of_edge_false (bor_false ha).2) (hEL f hf).2
    have hD' : Fresh L.big.L.idleSet (D.subE L.big.L.idleSet (fun f hf => (hED f hf).2)).big :=
      fresh_subE D.big _ _ (fun f hf => (hED f hf).1)
    have eD : (D.subE L.big.L.idleSet (fun f hf => (hED f hf).2)).addE L.big.L.idleSet hD' = D :=
      BBig.subE_addE D _ _ (fun f hf => (hED f hf).1) hD'
    have eL : L.lean.addE L.big.L.idleSet L.big.L.idleSet_fresh = L := (BBig.eq_addE_lean L).symm
    have hid : Fresh L.big.L.idleSet (BBig.id J : BBig B J J).big := fun _ _ => rfl
    -- the relative bound `(Lᴸ, D − E, id^E)`
    have hLa' : (BBG B).Comp (L.lean.addE L.big.L.idleSet L.big.L.idleSet_fresh) a x := by
      rw [eL]; exact hLa
    have hDr' : (BBG B).Comp ((D.subE L.big.L.idleSet (fun f hf => (hED f hf).2)).addE
        L.big.L.idleSet hD') r x := by
      rw [eD]; exact hDr
    obtain ⟨z, hz, hzc, rfl⟩ := BBig.comp_of_addE_left hLa'
    obtain ⟨z', hz', hzc', hzz⟩ := BBig.comp_of_addE_left hDr'
    have ez : z = z' := BBig.addE_inj hzz
    subst ez
    have c₀ : (BBG B).Comp ((BBig.id J).addE L.big.L.idleSet hid) L.lean L := by
      have := BBig.comp_addE_left ((BBG B).id_left L.lean) hid L.big.L.idleSet_fresh
        L.big.L.idleSet_fresh
      rw [eL] at this
      exact this
    have c₁ : (BBG B).Comp ((BBig.id J).addE L.big.L.idleSet hid)
        (D.subE L.big.L.idleSet (fun f hf => (hED f hf).2)) D := by
      have := BBig.comp_addE_left
        ((BBG B).id_left (D.subE L.big.L.idleSet (fun f hf => (hED f hf).2))) hid hD' hD'
      rw [eD] at this
      exact this
    obtain ⟨j, ⟨-, -, m₂⟩, -⟩ := hrpo ⟨J, L.lean,
      D.subE L.big.L.idleSet (fun f hf => (hED f hf).2),
      (BBig.id J).addE L.big.L.idleSet hid, ⟨z, hzc, hzc'⟩, c₀, c₁⟩
    -- `id^E ∘ j = id`, but `e ∈ E` is an edge of `id^E`
    have hid₀ : Fresh L.big.L.idleSet (Big.id J.face : Big S J.face J.face) := hid
    have he' : ((Big.id J.face : Big S J.face J.face).addE L.big.L.idleSet hid₀).L.supp e = true := by
      rw [supp_addE]
      show (false || (L.big.L.edge e && !L.big.L.usedB e)) = true
      rw [he, hu]
      rfl
    have := supp_comp_of_left (BBig.comp_big m₂) he'
    exact nomatch this

/-! ## Moving a transition between `a` and its lean part, binding -/

/-- **A transition of `a` is a transition of its lean part** (TR-580 Prop
    12.5(2), first step), for binding bigraphs. -/
theorem btrans_lean
    (hRl : ∀ {J} {r r' : BBig B BFace.origin J}, R r r' → r.big.IsLean ∧ r.big.NoIdleNames)
    {I J} {a : BBig B BFace.origin I} {L : BBig B I J} {loc} {a'}
    (h : (BBGW B R hR).Trans a L loc a') :
    ∃ a₁, (BBGW B R hR).Trans a.lean L loc a₁ ∧ Big.LeanEquiv a'.big a₁.big := by
  obtain ⟨K, r, r', D, y, hr, hD, hipo, hloc, hy, ha'⟩ := h
  obtain ⟨hrl, hrn⟩ := hRl hr
  have hipo' : (BBG B).IsIPO a r L D := hipo
  obtain ⟨x, hLa, hDr⟩ := hipo'.1
  have hEa : ∀ f, a.big.L.idleSet.mem f = true → a.big.L.edge f = true ∧ a.big.L.Idle f :=
    fun f hf => a.big.L.idleSet_spec hf
  have hLf : ∀ f, a.big.L.idleSet.mem f = true → L.big.L.supp f = false := by
    intro f hf
    cases h : L.big.L.supp f with
    | false => rfl
    | true =>
        have := supp_false_of_comp (BBig.comp_big hLa) h
        rw [a.big.L.supp_of_edge (hEa f hf).1] at this
        exact nomatch this
  -- the idle edges of `a` are idle edges of `D`
  have hED : ∀ f, a.big.L.idleSet.mem f = true → D.big.L.edge f = true ∧ D.big.L.Idle f := by
    intro f hf
    refine idle_left_of_comp (BBig.comp_big hDr) hrl hrn ?_ ?_
    · rw [edge_of_comp (BBig.comp_big hLa), (hEa f hf).1]
      rfl
    · exact idle_comp (BBig.comp_big hLa) (hEa f hf).2
        (LiG.idle_of_edge_false (bor_false (hLf f hf)).2)
  have hD' : Fresh a.big.L.idleSet (D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)).big :=
    fresh_subE D.big _ _ (fun f hf => (hED f hf).1)
  have eD : (D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)).addE a.big.L.idleSet hD' = D :=
    BBig.subE_addE D _ _ (fun f hf => (hED f hf).1) hD'
  have hfr : ∀ v, a.big.L.idleSet.mem v = true → a.lean.big.L.supp v = false ∧
      r.big.L.supp v = false ∧ L.big.L.supp v = false ∧
      (D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)).big.L.supp v = false :=
    fun v hv => ⟨a.big.L.idleSet_fresh v hv,
      supp_false_of_comp (BBig.comp_big hDr) (D.big.L.supp_of_edge (hED v hv).1), hLf v hv,
      hD' v hv⟩
  have hipo₁ : (BBG B).IsIPO a.lean r L (D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)) := by
    refine (bipo_addE a.big.L.idleSet hfr).mpr ?_
    have ea : a.lean.addE a.big.L.idleSet (fun v hv => (hfr v hv).1) = a :=
      (BBig.eq_addE_lean a).symm
    rw [ea, eD]
    exact hipo'
  have hy' : (BBG B).Comp ((D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)).addE
      a.big.L.idleSet hD') r' y := by
    rw [eD]; exact hy
  obtain ⟨a₁, ha₁f, ha₁c, rfl⟩ := BBig.comp_of_addE_left hy'
  refine ⟨a₁, ⟨K, r, r', D.subE a.big.L.idleSet (fun f hf => (hED f hf).2), a₁, hr, hD, hipo₁,
    hloc, ha₁c, SPreCat.SuppEquiv.refl _⟩, ?_⟩
  obtain ⟨π, hπ⟩ := ha'
  exact (LeanEquiv.of_tr π (congrArg BBig.big hπ)).trans
    (leanEquiv_addE a₁.big a.big.L.idleSet ha₁f)

/-- A binding rule with its reactum translated is a rule. -/
theorem brule_tr_right
    (hR : ∀ {J : BFace} {r r' : BBig B BFace.origin J} (π σ : Perm), R r r' →
      R (r.tr π) (r'.tr σ))
    {K : BFace} {r r' g : BBig B BFace.origin K} (π : Perm) (hπ : r'.tr π = g) (hr : R r r') :
    R r g := by
  have := hR Perm.one π hr
  rwa [BBig.tr_one r, hπ] at this

/-- **Adding fresh idle edges to an agent keeps its transitions** (TR-580
    Prop 12.5(2), last step), for binding bigraphs. -/
theorem btrans_addE {I J} {A : BBig B BFace.origin I} {M : BBig B I J} {loc} {A'}
    (h : (BBGW B R hR).Trans A M loc A') (F : NSet) (hA : Fresh F A.big) (hM : Fresh F M.big)
    {C : BBig B BFace.origin I} (hC : A.addE F hA = C) :
    ∃ B', (BBGW B R hR).Trans C M loc B' ∧ Big.LeanEquiv A'.big B'.big := by
  subst hC
  obtain ⟨K, r, r', D, y, hr, hD, hipo, hloc, hy, hA'⟩ := h
  have hipo' : (BBG B).IsIPO A r M D := hipo
  obtain ⟨x, hMA, hDr⟩ := hipo'.1
  have hx : Fresh F x.big := fresh_comp (BBig.comp_big hMA) hM hA
  have hr' : Fresh F r.big := fresh_of_comp_right (BBig.comp_big hDr) hx
  have hDF : Fresh F D.big := fresh_of_comp_left (BBig.comp_big hDr) hx
  have hipoF : (BBG B).IsIPO (A.addE F hA) r M (D.addE F hDF) :=
    (bipo_addE F (fun v hv => ⟨hA v hv, hr' v hv, hM v hv, hDF v hv⟩)).mp hipo'
  -- translate the reactum away from `D^F`
  obtain ⟨g, ⟨π, hπ⟩, hfar⟩ := WRS.exists_far (W := BBGW B R hR) r' (D.addE F hDF).big.L.bound
  have hgF : Fresh F g.big := by
    intro v hv
    cases h : g.big.L.supp v with
    | false => rfl
    | true =>
        have h1 : (D.big.addE F hDF).L.supp v = true := supp_addE_of_mem hv
        exact absurd (Nat.lt_of_lt_of_le (LiG.lt_bound _ h1) (hfar v h)) (Nat.lt_irrefl v)
  obtain ⟨b', hb'⟩ : ∃ x, (BBGW B R hR).Comp (D.addE F hDF) g x :=
    WRS.comp_of_disj fun v h1 h2 =>
      Nat.lt_irrefl v (Nat.lt_of_lt_of_le (LiG.lt_bound _ h1) (hfar v h2))
  obtain ⟨z, hz⟩ : ∃ x, (BBGW B R hR).Comp D g x :=
    WRS.comp_of_disj fun v h1 h2 => by
      have h1' : (D.big.addE F hDF).L.supp v = true := supp_addE_of_supp h1
      exact Nat.lt_irrefl v (Nat.lt_of_lt_of_le (LiG.lt_bound _ h1') (hfar v h2))
  have hrule : R r g := brule_tr_right hR π hπ hr
  refine ⟨b', ⟨K, r, g, D.addE F hDF, b', hrule, hD, hipoF, hloc, hb', SPreCat.SuppEquiv.refl _⟩,
    ?_⟩
  -- `A' ≏ D ∘ r' ≏ D ∘ g ≎ (D ∘ g)^F = D^F ∘ g`
  have hyz : (BBGW B R hR).SuppEquiv y z :=
    (BBGW B R hR).suppEquiv_comp (SPreCat.SuppEquiv.refl D) ⟨π, hπ⟩ hy hz
  have hzF : Fresh F z.big := fresh_comp (BBig.comp_big hz) hDF hgF
  have eb : z.addE F hzF = b' := (BBG B).comp_fun (BBig.comp_addE_left hz hDF hgF hzF) hb'
  obtain ⟨ρ₁, h₁⟩ := hA'
  obtain ⟨ρ₂, h₂⟩ := hyz
  refine ((LeanEquiv.of_tr ρ₁ (congrArg BBig.big h₁)).trans
    (LeanEquiv.of_tr ρ₂ (congrArg BBig.big h₂))).trans ?_
  subst eb
  exact (leanEquiv_addE z.big F hzF).symm

/-! ## TR-580 Prop 12.5(2) and Cor 12.6, binding -/

/-- **TR-580 Prop 12.5(2) for binding bigraphs**, with redexes lean and
    without idle names: lean-support equivalence `≎` respects the standard
    transitions of `BBGW`. -/
theorem bleanCong_respects
    (hRl : ∀ {J} {r r' : BBig B BFace.origin J}, R r r' → r.big.IsLean ∧ r.big.NoIdleNames) :
    (BBGW B R hR).Respects (bleanCong R hR) := by
  intro I J a b L M loc a' htr hab hLM hlab hMb
  obtain ⟨a₀, loc₀, a₀', htr₀⟩ := hlab
  have hL : L.big.IsLean := blabel_isLean hRl htr
  have hM : M.big.IsLean := blabel_isLean hRl htr₀
  obtain ⟨σ, hσ⟩ := hLM
  have hσ' : (BBGW B R hR).SuppEquiv L M := by
    refine ⟨σ, BBig.ext ?_⟩
    have e : L.big.lean.tr σ = M.big.lean := hσ
    rw [lean_eq_self hL, lean_eq_self hM] at e
    exact e
  obtain ⟨ρ, hρ⟩ := hab
  obtain ⟨a₁, htr₁, ha'a₁⟩ := btrans_lean hRl htr
  have hMbl : ∃ x, (BBGW B R hR).Comp M b.lean x := by
    obtain ⟨x, hx⟩ := hMb
    exact WRS.comp_of_disj fun v h1 h2 => WRS.disj_of_comp hx v h1 (LiG.supp_lean _ h2)
  have hab' : (BBGW B R hR).SuppEquiv a.lean b.lean := ⟨ρ, BBig.ext hρ⟩
  obtain ⟨b₁, htrb₁, ⟨τ, hτ⟩⟩ := WRS.trans_respects htr₁ hab' hσ' hMbl
  have hFM : Fresh b.big.L.idleSet M.big := by
    intro v hv
    obtain ⟨x, hx⟩ := hMb
    cases h : M.big.L.supp v with
    | false => rfl
    | true =>
        have := supp_false_of_comp (BBig.comp_big hx) h
        rw [b.big.L.supp_of_edge (b.big.L.idleSet_spec hv).1] at this
        exact nomatch this
  obtain ⟨b', htrb', hb₁b'⟩ :=
    btrans_addE htrb₁ b.big.L.idleSet b.big.L.idleSet_fresh hFM (BBig.eq_addE_lean b).symm
  exact ⟨b', htrb', ha'a₁.trans ((LeanEquiv.of_tr τ (congrArg BBig.big hτ)).trans hb₁b')⟩

/-- **TR-580 Cor 12.6(1) for binding bigraphs**, with redexes lean and
    without idle names: `a ∼ b` in concrete binding bigraphs iff
    `⟦a⟧ ∼ ⟦b⟧` in the lean-support quotient (Theorem 5.7 with
    `bleanCong_respects`). -/
theorem blean_transfer
    (hRl : ∀ {J} {r r' : BBig B BFace.origin J}, R r r' → r.big.IsLean ∧ r.big.NoIdleNames)
    {I : BFace} (a b : BBig B BFace.origin I) :
    (BBGW B R hR).Bisim a b ↔
      (BBGW B R hR).QBisim (bleanCong R hR) ((BBGW B R hR).cls (bleanCong R hR) a)
        ((BBGW B R hR).cls (bleanCong R hR) b) :=
  (BBGW B R hR).transfer (bleanCong R hR) (bleanCong_respects hRl) a b

/-- **TR-580 Cor 12.6(2) for binding bigraphs**, with redexes lean and
    without idle names: bisimilarity of abstract binding bigraphs (the
    lean-support classes) is a congruence (Theorem 5.7 with Prop 11.5). -/
theorem blean_congr
    (hRl : ∀ {J} {r r' : BBig B BFace.origin J}, R r r' → r.big.IsLean ∧ r.big.NoIdleNames)
    {I J : BFace} {p q : (BBGW B R hR).Q (bleanCong R hR) BFace.origin I}
    (G : (BBGW B R hR).Q (bleanCong R hR) I J)
    {x y : (BBGW B R hR).Q (bleanCong R hR) BFace.origin J}
    (h : (BBGW B R hR).QBisim (bleanCong R hR) p q)
    (hx : (BBGW B R hR).QComp (bleanCong R hR) G p x)
    (hy : (BBGW B R hR).QComp (bleanCong R hR) G q y) :
    (BBGW B R hR).QBisim (bleanCong R hR) x y :=
  (BBGW B R hR).transfer_congr (bleanCong R hR) (bleanCong_respects hRl) (bbgw_hasRPOs R hR) G h
    hx hy

end Bigraph.Concrete

