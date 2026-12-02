/-
  **Idle edges in hard BRSs** (round 10, Part A; TR-580 Props 9.11(2),
  12.5(2) and Cor 12.6(1) for ´BIG_h).

  The ´BIG results of `BigRespect.lean`, for hard bigraphs.  Adding or
  removing idle edges changes only the link graph, so hardness (a property
  of the place graph) is untouched, and the ´BIG proofs carry over with the
  hard wrappers `BigH.addE`, `BigH.subE`, `BigH.lean`.

  * `ipoH_addE` (Prop 9.11(2)): adding fresh idle edges `E` to `A₀` and to
    the opposite leg `B₁` preserves and reflects IPOs in ´BIG_h.
  * `trans_leanH`, `trans_addEH` (Prop 12.5(2)): a transition moves from an
    agent to its lean part and back to any agent with fresh idle edges
    added, the reacta staying lean-support equivalent; the ground redexes
    are lean and have no idle names (Milner's condition, as in ´BIG).
  * `leanH_respects`, `bisimH_of_leanEquiv`: lean-support equivalence `≎`
    respects transitions at a given label, so `≎ ⊆ ∼`.
  * `bisim_of_leanEquiv`: for a BRS whose redexes are simple, `≎ ⊆ ∼`
    (a simple rule's ground redexes are open, hence lean, and have no idle
    names: `genRule_open`).

  Needed by Theorem 13.7 for linear rules: a rule that discards the
  parameter holding the agent leaves the agent's edges behind as idle
  edges of the residual.
-/
import Bigraph.Concrete.BigRespect
import Bigraph.Concrete.Adequacy

set_option autoImplicit false

namespace Bigraph.Concrete

open Big

variable {Ctrl : Type} {S : Sig Ctrl}

namespace BigH

variable {I J K : Face}

/-- **`A` with the fresh idle edges `E` added**, hard. -/
def addE (A : BigH S I J) (E : NSet) (h : Big.Fresh E A.big) : BigH S I J :=
  ⟨A.big.addE E h, A.hard⟩

/-- **`A` with the idle edges `E` removed**, hard. -/
def subE (A : BigH S I J) (E : NSet) (hE : ∀ e, E.mem e = true → A.big.L.Idle e) :
    BigH S I J :=
  ⟨A.big.subE E hE, A.hard⟩

/-- **The lean part of `A`**, hard. -/
def lean (A : BigH S I J) : BigH S I J := ⟨A.big.lean, A.hard⟩

/-- Adding the same fresh edges is injective. -/
theorem addE_inj {A B : BigH S I J} {E : NSet} {hA : Big.Fresh E A.big}
    {hB : Big.Fresh E B.big} (h : A.addE E hA = B.addE E hB) : A = B :=
  ext (Big.addE_inj (congrArg BigH.big h))

/-- **`B^E ∘ A = x'` gives `B ∘ A = x` with `x' = x^E`**, hard. -/
theorem comp_of_addE_left {B : BigH S J K} {A : BigH S I J} {E : NSet}
    {hB : Big.Fresh E B.big} {x' : BigH S I K} (hc : (BIGH S).Comp (B.addE E hB) A x') :
    ∃ x : BigH S I K, ∃ hx : Big.Fresh E x.big, (BIGH S).Comp B A x ∧ x' = x.addE E hx := by
  obtain ⟨x, hx, hxc, e⟩ := Big.comp_of_addE_left hc
  have hP : x.P = x'.big.P := by rw [e]; rfl
  exact ⟨⟨x, by rw [hP]; exact x'.hard⟩, hx, hxc, ext e⟩

/-- **`B ∘ A^E = x'` gives `B ∘ A = x` with `x' = x^E`**, hard. -/
theorem comp_of_addE_right {B : BigH S J K} {A : BigH S I J} {E : NSet}
    {hA : Big.Fresh E A.big} {x' : BigH S I K} (hc : (BIGH S).Comp B (A.addE E hA) x') :
    ∃ x : BigH S I K, ∃ hx : Big.Fresh E x.big, (BIGH S).Comp B A x ∧ x' = x.addE E hx := by
  obtain ⟨x, hx, hxc, e⟩ := Big.comp_of_addE_right hc
  have hP : x.P = x'.big.P := by rw [e]; rfl
  exact ⟨⟨x, by rw [hP]; exact x'.hard⟩, hx, hxc, ext e⟩

/-- A hard bigraph is its lean part with its idle edges added back. -/
theorem eq_addE_lean (A : BigH S I J) : A = A.lean.addE A.big.L.idleSet A.big.L.idleSet_fresh :=
  ext (Big.eq_addE_lean A.big)

end BigH

/-! ## TR-580 Prop 9.11(2) in ´BIG_h -/

/-- **TR-580 Prop 9.11(2) for ´BIG_h**: adding fresh idle edges `E` to `A₀`
    and to `B₁` preserves and reflects IPOs: `(B₀, B₁^E)` is an IPO for
    `(A₀^E, A₁)` exactly when `(B₀, B₁)` is one for `(A₀, A₁)`.  `E` is
    fresh for all four arrows. -/
theorem ipoH_addE {H I₀ I₁ K : Face} {A₀ : BigH S H I₀} {A₁ : BigH S H I₁}
    {B₀ : BigH S I₀ K} {B₁ : BigH S I₁ K} (E : NSet)
    (hE : ∀ v, E.mem v = true → A₀.big.L.supp v = false ∧ A₁.big.L.supp v = false ∧
      B₀.big.L.supp v = false ∧ B₁.big.L.supp v = false) :
    (BIGH S).IsIPO A₀ A₁ B₀ B₁ ↔
      (BIGH S).IsIPO (A₀.addE E (fun v hv => (hE v hv).1)) A₁ B₀
        (B₁.addE E (fun v hv => (hE v hv).2.2.2)) := by
  have hA₀ : Fresh E A₀.big := fun v hv => (hE v hv).1
  have hA₁ : Fresh E A₁.big := fun v hv => (hE v hv).2.1
  have hB₀ : Fresh E B₀.big := fun v hv => (hE v hv).2.2.1
  have hB₁ : Fresh E B₁.big := fun v hv => (hE v hv).2.2.2
  constructor
  · rintro ⟨⟨x, hx₀, hx₁⟩, hrpo⟩
    have hx : Fresh E x.big := fresh_comp hx₀ hB₀ hA₀
    refine ⟨⟨x.addE E hx, comp_addE_right hx₀ hB₀ hA₀ hx, comp_addE_left hx₁ hB₁ hA₁ hx⟩, ?_⟩
    rintro ⟨M, C₀, C₁, C, ⟨y, hy₀, hy₁⟩, c₀, c₁⟩
    have hC : Fresh E C.big := fresh_of_comp_left c₀ hB₀
    -- the edges `E` are idle edges of `C₁`
    have hEC₁ : ∀ e, E.mem e = true → C₁.big.L.edge e = true ∧ C₁.big.L.Idle e := by
      intro e he
      refine idle_right_of_comp c₁ (bor_false (hC e he)).2 ?_ ?_
      · show (B₁.big.L.edge e || E.mem e) = true
        rw [he]
        cases B₁.big.L.edge e <;> rfl
      · exact (LiG.idle_of_edge_false (A := B₁.big.L) (bor_false (hB₁ e he)).2 : B₁.big.L.Idle e)
    obtain ⟨C₁', hC₁', rfl⟩ : ∃ C₁' : BigH S I₁ M, ∃ h : Fresh E C₁'.big, C₁ = C₁'.addE E h :=
      ⟨C₁.subE E (fun e he => (hEC₁ e he).2),
        fresh_subE C₁.big E _ (fun e he => (hEC₁ e he).1),
        BigH.ext (subE_addE C₁.big E _ (fun e he => (hEC₁ e he).1) _).symm⟩
    obtain ⟨y₀, hy₀', hy₀c, rfl⟩ := BigH.comp_of_addE_right hy₀
    obtain ⟨y₁, hy₁', hy₁c, hyy⟩ := BigH.comp_of_addE_left hy₁
    have e01 : y₀ = y₁ := BigH.addE_inj hyy
    subst e01
    obtain ⟨z, hz, hzc, hzz⟩ := BigH.comp_of_addE_right c₁
    have ez : B₁ = z := BigH.addE_inj hzz
    subst ez
    obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ := hrpo ⟨M, C₀, C₁', C, ⟨y₀, hy₀c, hy₁c⟩, c₀, hzc⟩
    have hj : Fresh E j.big := fun v _ => supp_empty_of_comp_id m₂ v
    refine ⟨j, ⟨m₀, comp_addE_right m₁ hj hB₁ hC₁', m₂⟩, ?_⟩
    rintro j' ⟨n₀, n₁, n₂⟩
    obtain ⟨w, hw, hwc, hww⟩ := BigH.comp_of_addE_right n₁
    have ew : C₁' = w := BigH.addE_inj hww
    subst ew
    exact hu j' ⟨n₀, hwc, n₂⟩
  · rintro ⟨⟨x, hx₀, hx₁⟩, hrpo⟩
    obtain ⟨x₀, hx₀', hx₀c, rfl⟩ := BigH.comp_of_addE_right hx₀
    obtain ⟨x₁, hx₁', hx₁c, hxx⟩ := BigH.comp_of_addE_left hx₁
    have e01 : x₀ = x₁ := BigH.addE_inj hxx
    subst e01
    refine ⟨⟨x₀, hx₀c, hx₁c⟩, ?_⟩
    rintro ⟨M, C₀, C₁, C, ⟨y, hy₀, hy₁⟩, c₀, c₁⟩
    have hC : Fresh E C.big := fresh_of_comp_left c₀ hB₀
    have hC₀ : Fresh E C₀.big := fresh_of_comp_right c₀ hB₀
    have hC₁ : Fresh E C₁.big := fresh_of_comp_right c₁ hB₁
    have hy : Fresh E y.big := fresh_comp hy₀ hC₀ hA₀
    obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ := hrpo ⟨M, C₀, C₁.addE E hC₁, C,
      ⟨y.addE E hy, comp_addE_right hy₀ hC₀ hA₀ hy, comp_addE_left hy₁ hC₁ hA₁ hy⟩, c₀,
      comp_addE_right c₁ hC hC₁ hB₁⟩
    obtain ⟨w, hw, hwc, hww⟩ := BigH.comp_of_addE_right m₁
    have ew : C₁ = w := BigH.addE_inj hww
    subst ew
    refine ⟨j, ⟨m₀, hwc, m₂⟩, ?_⟩
    rintro j' ⟨n₀, n₁, n₂⟩
    have hj' : Fresh E j'.big := fun v _ => supp_empty_of_comp_id n₂ v
    exact hu j' ⟨n₀, comp_addE_right n₁ hj' hB₁ hC₁, n₂⟩

/-! ## Moving a transition across idle edges (TR-580 Prop 12.5(2)) -/

variable {R : {J : Face} → BigH S Face.origin J → BigH S Face.origin J → Prop}
  {hR : ∀ {J : Face} {r r' : BigH S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ)}

/-- **A transition of `a` is a transition of its lean part**, in ´BIG_h,
    for lean redexes without idle names: the idle edges `E` of `a` are idle
    edges of the context `D` of the IPO, so Prop 9.11(2) gives the IPO
    `(L, D − E)` for `(aᴸ, r)`. -/
theorem trans_leanH
    (hRl : ∀ {J} {r r' : BigH S Face.origin J}, R r r' → r.big.IsLean ∧ r.big.NoIdleNames)
    {I J} {a : BigH S Face.origin I} {L : BigH S I J} {loc} {a'}
    (h : (BIGHW S R hR).Trans a L loc a') :
    ∃ a₁, (BIGHW S R hR).Trans a.lean L loc a₁ ∧ Big.LeanEquiv a'.big a₁.big := by
  obtain ⟨K, r, r', D, y, hr, hD, hipo, hloc, hy, ha'⟩ := h
  obtain ⟨hrl, hrn⟩ := hRl hr
  have hipo' : (BIGH S).IsIPO a r L D := hipo
  obtain ⟨x, hLa, hDr⟩ := hipo'.1
  have hEa : ∀ f, a.big.L.idleSet.mem f = true → a.big.L.edge f = true ∧ a.big.L.Idle f :=
    fun f hf => a.big.L.idleSet_spec hf
  have hLf : ∀ f, a.big.L.idleSet.mem f = true → L.big.L.supp f = false := by
    intro f hf
    cases h : L.big.L.supp f with
    | false => rfl
    | true =>
        have := supp_false_of_comp hLa h
        rw [a.big.L.supp_of_edge (hEa f hf).1] at this
        exact nomatch this
  -- the idle edges of `a` are idle edges of `D`
  have hED : ∀ f, a.big.L.idleSet.mem f = true → D.big.L.edge f = true ∧ D.big.L.Idle f := by
    intro f hf
    refine idle_left_of_comp hDr hrl hrn ?_ ?_
    · rw [edge_of_comp hLa, (hEa f hf).1]
      rfl
    · exact idle_comp hLa (hEa f hf).2 (LiG.idle_of_edge_false (bor_false (hLf f hf)).2)
  have hD' : Fresh a.big.L.idleSet (D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)).big :=
    fresh_subE D.big _ _ (fun f hf => (hED f hf).1)
  have eD : (D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)).addE a.big.L.idleSet hD' = D :=
    BigH.ext (subE_addE D.big _ _ (fun f hf => (hED f hf).1) hD')
  have hfr : ∀ v, a.big.L.idleSet.mem v = true → a.lean.big.L.supp v = false ∧
      r.big.L.supp v = false ∧ L.big.L.supp v = false ∧
      (D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)).big.L.supp v = false :=
    fun v hv => ⟨a.big.L.idleSet_fresh v hv,
      supp_false_of_comp hDr (D.big.L.supp_of_edge (hED v hv).1), hLf v hv, hD' v hv⟩
  have hipo₁ : (BIGH S).IsIPO a.lean r L (D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)) := by
    refine (ipoH_addE a.big.L.idleSet hfr).mpr ?_
    have ea : a.lean.addE a.big.L.idleSet (fun v hv => (hfr v hv).1) = a :=
      (BigH.eq_addE_lean a).symm
    rw [ea, eD]
    exact hipo'
  have hy' : (BIGH S).Comp ((D.subE a.big.L.idleSet (fun f hf => (hED f hf).2)).addE
      a.big.L.idleSet hD') r' y := by
    rw [eD]; exact hy
  obtain ⟨a₁, ha₁f, ha₁c, rfl⟩ := BigH.comp_of_addE_left hy'
  refine ⟨a₁, ⟨K, r, r', D.subE a.big.L.idleSet (fun f hf => (hED f hf).2), a₁, hr, hD, hipo₁,
    hloc, ha₁c, SPreCat.SuppEquiv.refl _⟩, ?_⟩
  obtain ⟨π, hπ⟩ := ha'
  exact (LeanEquiv.of_tr π (congrArg BigH.big hπ)).trans (leanEquiv_addE a₁.big _ ha₁f)

/-- A rule with its reactum translated is a rule, in ´BIG_h. -/
theorem rule_tr_rightH
    (hR : ∀ {J : Face} {r r' : BigH S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ))
    {K : Face} {r r' g : BigH S Face.origin K} (π : Perm)
    (hπ : r'.tr π = g) (hr : R r r') : R r g := by
  have := hR Perm.one π hr
  have e : r.tr Perm.one = r := BigH.ext (Big.tr_fix_eq Perm.one r.big (fun _ _ => rfl))
  rwa [e, hπ] at this

/-- **Adding fresh idle edges to an agent keeps its transitions**, in
    ´BIG_h: a transition `A —M▷_λ A'` with `F` fresh for `A` and `M` gives
    `A^F —M▷_λ B'`, `A' ≎ B'`, by Prop 9.11(2) and a translation of the
    reactum away from `F`. -/
theorem trans_addEH {I J} {A : BigH S Face.origin I} {M : BigH S I J} {loc} {A'}
    (h : (BIGHW S R hR).Trans A M loc A') (F : NSet) (hA : Fresh F A.big) (hM : Fresh F M.big)
    {C : BigH S Face.origin I} (hC : A.addE F hA = C) :
    ∃ B', (BIGHW S R hR).Trans C M loc B' ∧ Big.LeanEquiv A'.big B'.big := by
  subst hC
  obtain ⟨K, r, r', D, y, hr, hD, hipo, hloc, hy, hA'⟩ := h
  have hipo' : (BIGH S).IsIPO A r M D := hipo
  obtain ⟨x, hMA, hDr⟩ := hipo'.1
  have hx : Fresh F x.big := fresh_comp hMA hM hA
  have hr' : Fresh F r.big := fresh_of_comp_right hDr hx
  have hDF : Fresh F D.big := fresh_of_comp_left hDr hx
  have hipoF : (BIGH S).IsIPO (A.addE F hA) r M (D.addE F hDF) :=
    (ipoH_addE F (fun v hv => ⟨hA v hv, hr' v hv, hM v hv, hDF v hv⟩)).mp hipo'
  -- translate the reactum away from `D^F`
  obtain ⟨g, ⟨π, hπ⟩, hfar⟩ :=
    WRS.exists_far (W := BIGHW S R hR) r' (D.addE F hDF).big.L.bound
  have hgF : Fresh F g.big := by
    intro v hv
    cases h : g.big.L.supp v with
    | false => rfl
    | true =>
        have h1 : (D.addE F hDF).big.L.supp v = true := supp_addE_of_mem hv
        exact absurd (Nat.lt_of_lt_of_le (LiG.lt_bound _ h1) (hfar v h)) (Nat.lt_irrefl v)
  obtain ⟨b', hb'⟩ : ∃ x, (BIGHW S R hR).Comp (D.addE F hDF) g x :=
    WRS.comp_of_disj fun v h1 h2 =>
      Nat.lt_irrefl v (Nat.lt_of_lt_of_le (LiG.lt_bound _ h1) (hfar v h2))
  obtain ⟨z, hz⟩ : ∃ x, (BIGHW S R hR).Comp D g x :=
    WRS.comp_of_disj fun v h1 h2 => by
      have h1' : (D.addE F hDF).big.L.supp v = true := supp_addE_of_supp h1
      exact Nat.lt_irrefl v (Nat.lt_of_lt_of_le (LiG.lt_bound _ h1') (hfar v h2))
  have hrule : R r g := rule_tr_rightH hR π hπ hr
  refine ⟨b', ⟨K, r, g, D.addE F hDF, b', hrule, hD, hipoF, hloc, hb',
    SPreCat.SuppEquiv.refl _⟩, ?_⟩
  -- `A' ≏ D ∘ r' ≏ D ∘ g ≎ (D ∘ g)^F = D^F ∘ g`
  have hyz : (BIGHW S R hR).SuppEquiv y z :=
    (BIGHW S R hR).suppEquiv_comp (SPreCat.SuppEquiv.refl D) ⟨π, hπ⟩ hy hz
  have hzF : Fresh F z.big := fresh_comp hz hDF hgF
  have eb : z.addE F hzF = b' := BigH.ext ((BIG S).comp_fun (comp_addE_left hz hDF hgF hzF) hb')
  obtain ⟨ρ₁, h₁⟩ := hA'
  obtain ⟨ρ₂, h₂⟩ := hyz
  refine ((LeanEquiv.of_tr ρ₁ (congrArg BigH.big h₁)).trans
    (LeanEquiv.of_tr ρ₂ (congrArg BigH.big h₂))).trans ?_
  rw [← eb]
  exact (leanEquiv_addE z.big F hzF).symm

/-! ## `≎ ⊆ ∼` -/

/-- **Lean-support equivalence respects the transitions at a label**, in
    ´BIG_h, for lean redexes without idle names: a transition
    `a —L▷_λ a'` and `a ≎ b` with `L ∘ b` defined give `b —L▷_λ b'`,
    `a' ≎ b'`.  The transition moves to `aᴸ` (`trans_leanH`), across
    `aᴸ ≏ bᴸ` (`trans_respects`), and to `b = bᴸ^F` (`trans_addEH`). -/
theorem leanH_respects
    (hRl : ∀ {J} {r r' : BigH S Face.origin J}, R r r' → r.big.IsLean ∧ r.big.NoIdleNames)
    {I J} {a b : BigH S Face.origin I} {L : BigH S I J} {loc} {a'}
    (htr : (BIGHW S R hR).Trans a L loc a') (hab : Big.LeanEquiv a.big b.big)
    (hLb : ∃ x, (BIGHW S R hR).Comp L b x) :
    ∃ b', (BIGHW S R hR).Trans b L loc b' ∧ Big.LeanEquiv a'.big b'.big := by
  obtain ⟨ρ, hρ⟩ := hab
  obtain ⟨a₁, htr₁, ha'a₁⟩ := trans_leanH hRl htr
  have hLbl : ∃ x, (BIGHW S R hR).Comp L b.lean x := by
    obtain ⟨x, hx⟩ := hLb
    exact WRS.comp_of_disj fun v h1 h2 => WRS.disj_of_comp hx v h1 (LiG.supp_lean _ h2)
  have hρ' : (BIGHW S R hR).SuppEquiv a.lean b.lean := ⟨ρ, BigH.ext hρ⟩
  obtain ⟨b₁, htrb₁, ⟨τ, hτ⟩⟩ :=
    WRS.trans_respects htr₁ hρ' (SPreCat.SuppEquiv.refl (𝒮 := (BIGHW S R hR).toSPreCat) L) hLbl
  have hFL : Fresh b.big.L.idleSet L.big := by
    intro v hv
    obtain ⟨x, hx⟩ := hLb
    cases h : L.big.L.supp v with
    | false => rfl
    | true =>
        have := supp_false_of_comp hx h
        rw [b.big.L.supp_of_edge (b.big.L.idleSet_spec hv).1] at this
        exact nomatch this
  obtain ⟨b', htrb', hb₁b'⟩ :=
    trans_addEH htrb₁ b.big.L.idleSet b.big.L.idleSet_fresh hFL (BigH.eq_addE_lean b).symm
  exact ⟨b', htrb', ha'a₁.trans ((LeanEquiv.of_tr τ (congrArg BigH.big hτ)).trans hb₁b')⟩

/-- **`≎ ⊆ ∼` in ´BIG_h** (TR-580 Cor 12.6(1), one direction), for lean
    redexes without idle names: `≎` is itself a bisimulation. -/
theorem bisimH_of_leanEquiv
    (hRl : ∀ {J} {r r' : BigH S Face.origin J}, R r r' → r.big.IsLean ∧ r.big.NoIdleNames)
    {I : Face} {a b : BigH S Face.origin I} (h : Big.LeanEquiv a.big b.big) :
    (BIGHW S R hR).Bisim a b :=
  ⟨fun {_} x y => Big.LeanEquiv x.big y.big,
    ⟨fun _ _ hxy => hxy.symm,
      fun _ _ _ _ _ hxy htr hLb => leanH_respects hRl htr hxy hLb⟩, h⟩

/-- **Lean-support equivalent agents are bisimilar** in a BRS whose
    redexes are simple: the ground redexes are open, hence lean, and have
    no idle names (`genRule_open`). -/
theorem bisim_of_leanEquiv {rules : PRule S → Prop} (hs : ∀ ρ, rules ρ → Simple ρ.R)
    {I : Face} {a b : BigH S Face.origin I} (h : Big.LeanEquiv a.big b.big) :
    (BRS rules).Bisim a b :=
  bisimH_of_leanEquiv (fun ⟨_, hg⟩ =>
    ⟨Big.isLean_of_isOpen (genRule_open hs hg).1, (genRule_open hs hg).2⟩) h

end Bigraph.Concrete

