/-
  TR-580 Theorem 13.7 for LINEAR simple rules (round 10, Part C).

  **Credit.** The theorem is not new: on paper it is Jensen's ([Jen06,
  Thm 5.30(2)], for affine simple BRSs) and Milner's ([Mil08, Thm 8.19],
  for nice BRSs). This file mechanises it in TR-580's setting, with
  TR-580's simple redexes (Def 13.1), which differ in detail from Jensen's (Def 5.24), and
  follows TR-580's proof.

  `param_match` is Case 3 of the proof: a transition of a prime agent `a₀`
  that is not engaged but whose redex meets `a₀` (so `a₀` lies inside the
  parameter) is replayed by any prime `a₁` with `L ∘ a₁` defined. The redex's
  translation is normalised away, the square becomes a `Replay.Data`, the
  replay is `a₁`'s transition through the IPO `ipo₁` (B6), and the residuals
  are compared by `resid_once` or `resid_discard` (B7), depending on whether
  `a₀`'s parameter region is copied (once: `η` is injective) or discarded.

  `adequacy_of_linear` assembles the three cases through the frame
  `WRS.bisim_of_match`, with `P = (prime ∧ ∼^FPE) ∨ ≎`; the second disjunct
  carries the discard case, and `≎` is matched by `leanH_respects` (Part A).
-/
import Bigraph.Concrete.Adequacy
import Bigraph.Concrete.ParamResidual

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

namespace BigH

/-- Translating back undoes a translation. -/
theorem tr_inv_tr {I J : Face} (A : BigH S I J) (π : Perm) : (A.tr π).tr π.inv = A :=
  ext ((Big.tr_mul_eq π.inv π A.big).trans (Big.tr_fix_eq _ _ (fun v _ => π.gf v)))

/-- Translating forth undoes a translation back. -/
theorem tr_tr_inv {I J : Face} (A : BigH S I J) (π : Perm) : (A.tr π.inv).tr π = A :=
  ext ((Big.tr_mul_eq π π.inv A.big).trans (Big.tr_fix_eq _ _ (fun v _ => π.fg v)))

end BigH

/-- **Whether a region is copied**, decided without choice. -/
theorem copied_or_not {m m' : Nat} (η : Fin m' → Fin m) (j : Fin m) :
    (∃ j', η j' = j) ∨ ∀ j', η j' ≠ j := by
  by_cases h : ∃ j', η j' = j
  · exact .inl h
  · exact .inr fun j' e => h ⟨j', e⟩

/-- A node or edge of a ground agent meeting an open redex in a commuting
    square is a node of both. -/
theorem node_of_meet {I K₀ K : Face} {a : BigH S Face.origin I} {r : BigH S Face.origin K₀}
    {L : BigH S I K} {D : BigH S K₀ K} {x : BigH S Face.origin K}
    (hLa : (BIGH S).Comp L a x) (hDr : (BIGH S).Comp D r x) (hro : r.big.IsOpen) {v : Nat}
    (ha : a.big.L.supp v = true) (hr : r.big.L.supp v = true) :
    a.big.P.ctrl v ≠ none ∧ r.big.P.ctrl v ≠ none := by
  have hrn : r.big.P.ctrl v ≠ none := by
    intro e
    change ((r.big.L.ctrl v).isSome || r.big.L.edge v) = true at hr
    rw [← r.big.ctrl_eq, e, hro v] at hr
    exact nomatch hr
  refine ⟨fun e => ?_, hrn⟩
  change ((a.big.L.ctrl v).isSome || a.big.L.edge v) = true at ha
  rw [← a.big.ctrl_eq, e] at ha
  have hxe : x.big.L.edge v = true := edge_of_comp_right hLa ha
  obtain ⟨c, hc⟩ := ParamCase.ex_some hrn
  have hxn : x.big.P.ctrl v = some c := by
    rw [congrArg Big.P hDr.2]
    exact PlG.compCtrl_of_some _ _ hc
  have := x.big.L.node_edge v (by rw [← x.big.ctrl_eq, hxn]; exact fun e => nomatch e)
  rw [hxe] at this
  exact nomatch this

/-- **B4. Case 3 of TR-580 Thm 13.7, for linear simple rules**: a
    transition of a prime `a₀` that is not engaged but whose redex meets
    `a₀` is replayed by any prime `a₁` with `L ∘ a₁` defined. The residuals
    are `G ∘ π•a₀` and `G ∘ π•a₁` up to `≏` when `a₀`'s parameter region is
    copied, and lean-support equivalent when it is discarded. -/
theorem param_match {rules : PRule S → Prop} (hs : ∀ ρ, rules ρ → Simple ρ.R)
    (hl : ∀ ρ, rules ρ → ρ.Linear) {I K₀ K : Face} (hI : I.width = 1)
    {a₀ a₁ : BigH S Face.origin I} {L : BigH S I K} {r₀ r₀' : BigH S Face.origin K₀}
    {Rs : Nat → Bool} {D₀ : BigH S K₀ K} {y₀ : BigH S Face.origin K}
    (hg : GenRule rules r₀ r₀' Rs) (hD : (BRS rules).Active D₀)
    (hipo : (BIGH S).IsIPO a₀ r₀ L D₀) (hy : (BIGH S).Comp D₀ r₀' y₀)
    (hne : ∀ v, a₀.big.L.supp v = true → Rs v = false)
    (hov : ∃ v, a₀.big.L.supp v = true ∧ r₀.big.L.supp v = true)
    (hL : ∃ x, (BIGH S).Comp L a₁ x) :
    ∃ a₁', (BRS rules).Trans a₁ L (fun j => ∃ i, (BRS rules).wid D₀ i = j) a₁' ∧
      ((∃ (π : Perm) (G : BigH S I K) (z₀ z₁ : BigH S Face.origin K),
          (BRS rules).SuppEquiv y₀ z₀ ∧ (BIGH S).Comp G (a₀.tr π) z₀ ∧
            (BIGH S).Comp G (a₁.tr π) z₁ ∧ (BRS rules).SuppEquiv z₁ a₁') ∨
        y₀.big.LeanEquiv a₁'.big) := by
  have hro := (genRule_open hs hg).1
  cases hg with
  | @mk ρ hρ X hX d hd r₀₀ y hr₀ τ hy' π σ _ _ hr hr' _ hRs =>
    subst hr hr'
    let W := BRS rules
    -- the square, translated by `π⁻¹`: its redex is `(R ⊗ id_X) ∘ d`
    have hipoP : (BIGH S).IsIPO (a₀.tr π.inv) r₀₀ (L.tr π.inv) (D₀.tr π.inv) := by
      have := SPreCat.ipo_tr (𝒮 := W.toSPreCat) π.inv hipo
      rw [show W.tr π.inv (r₀₀.tr π) = r₀₀ from BigH.tr_inv_tr r₀₀ π] at this
      exact this
    obtain ⟨x₀, hLa₀, hDr⟩ := hipoP.1
    obtain ⟨x₁', hLa₁'⟩ := hL
    have hLa₁ : (BIGH S).Comp (L.tr π.inv) (a₁.tr π.inv) (x₁'.tr π.inv) := W.tr_comp π.inv hLa₁'
    have hR := hs ρ hρ
    -- not engaged: `a₀` has no node of `R`
    have hne' : ∀ v, (a₀.tr π.inv).big.P.ctrl v ≠ none → ρ.R.big.P.ctrl v = none := by
      intro v hv
      have hsupp : a₀.big.L.supp (π.f v) = true := Replay.Data.a_node_supp (a := a₀) hv
      have e := hne _ hsupp
      rw [hRs, π.gf] at e
      cases hc : ρ.R.big.P.ctrl v with
      | none => rfl
      | some c =>
          have : ρ.R.big.L.supp v = true := by
            show ((ρ.R.big.L.ctrl v).isSome || _) = true
            rw [← ρ.R.big.ctrl_eq, hc]; rfl
          rw [this] at e; exact nomatch e
    -- the agent meets the redex
    have hov' : ∃ v, (a₀.tr π.inv).big.P.ctrl v ≠ none ∧ r₀₀.big.P.ctrl v ≠ none := by
      obtain ⟨v, hav, hrv⟩ := hov
      obtain ⟨⟨x, hLa, hDr'⟩, -⟩ := hipo
      obtain ⟨ha, hr⟩ := node_of_meet hLa hDr' hro hav hrv
      refine ⟨π.g v, ?_, hr⟩
      show a₀.big.P.ctrl (π.f (π.g v)) ≠ none
      rw [π.fg]; exact ha
    -- the Case 3 square, and the parent `q` of `a₀`'s top nodes
    have hshape : ParamCase.Shape (a₀.tr π.inv) (ρ.redexX X hX) d r₀₀ (L.tr π.inv)
        (D₀.tr π.inv) :=
      { hr := hr₀, ipo := hipoP, prime := hI, guard := PRule.redexX_guard X hX hR,
        sib := PRule.redexX_sib X hX hR,
        ne := fun v hv => (PRule.redexX_ctrl ρ X hX v).trans (hne' v hv), ov := hov' }
    obtain ⟨q, hqtop, hqnode⟩ := hshape.top_parent hLa₀ hDr
    have h : Replay.Data ρ X hX d r₀₀ (a₀.tr π.inv) (a₁.tr π.inv) (L.tr π.inv) (D₀.tr π.inv) x₀
        (x₁'.tr π.inv) q :=
      { simple := hR, disc := hd, hr := hr₀, ipo := hipoP, hLa₀ := hLa₀, hDr := hDr,
        hLa₁ := hLa₁, prime := hI, ne := hne', ov := hov', qtop := hqtop, qnode := hqnode }
    obtain ⟨j, hq⟩ := h.exists_qIn
    -- the residual, translated alike
    have hyP : (BIGH S).Comp (D₀.tr π.inv) (y.tr (π.inv.mul σ)) (y₀.tr π.inv) := by
      have := W.tr_comp π.inv hy
      rw [show W.tr π.inv (y.tr σ) = y.tr (π.inv.mul σ) from BigH.tr_tr π.inv σ y] at this
      exact this
    -- the replay is a transition of `a₁`, translated back
    have trans₁ : ∀ {τ₁ σ₁ : Perm}
        {y₁ : BigH S Face.origin (Face.tensor ρ.J ⟨0, Replay.X₁ ρ X d (a₀.tr π.inv) (a₁.tr π.inv)⟩)}
        {a₁'' : BigH S Face.origin K},
        (BIGH S).Comp (ρ.reactumX (Replay.X₁ ρ X d (a₀.tr π.inv) (a₁.tr π.inv))
          (Replay.Data.hX₁ (hX := hX))) ((BigH.inst ρ.η h.d₁).tr τ₁) y₁ →
        (BIGH S).Comp h.D₁ (y₁.tr σ₁) a₁'' →
        ∃ b', W.Trans a₁ L (fun j => ∃ i, W.wid D₀ i = j) b' ∧ W.SuppEquiv a₁'' b' := by
      intro τ₁ σ₁ y₁ a₁'' hy₁ hW₁
      have hloc : (fun j => ∃ i, W.wid D₀ i = j) = (fun j => ∃ i, W.wid h.D₁ i = j) := by
        have e : ∀ i, W.wid h.D₁ i = W.wid D₀ i := fun i => W.wid_tr π.inv D₀ i
        funext j
        exact propext ⟨fun ⟨i, hi⟩ => ⟨i, (e i).trans hi⟩, fun ⟨i, hi⟩ => ⟨i, (e i).symm.trans hi⟩⟩
      have htr : W.Trans (a₁.tr π.inv) (L.tr π.inv) (fun j => ∃ i, W.wid D₀ i = j) a₁'' :=
        ⟨_, h.r₁, y₁.tr σ₁, h.D₁, a₁'',
          ⟨_, .mk hρ (Replay.Data.hX₁ (hX := hX)) h.d₁_discrete h.hr₁ τ₁ hy₁ Perm.one σ₁
            (BigH.ext (Big.tr_fix_eq Perm.one _ (fun _ _ => rfl))) rfl (fun _ => rfl)⟩,
          fun i => (W.act_tr π.inv D₀ i).2 (hD i), h.ipo₁, hloc, hW₁,
          SPreCat.SuppEquiv.refl (𝒮 := W.toSPreCat) _⟩
      exact WRS.trans_respects htr ⟨π, BigH.tr_tr_inv a₁ π⟩ ⟨π, BigH.tr_tr_inv L π⟩ ⟨x₁', hLa₁'⟩
    rcases copied_or_not ρ.η j with ⟨j', hj'⟩ | hj
    · -- the region is copied once
      obtain ⟨τ₁, σ₁, y₁, a₁'', G, z₀, hy₁, hW₁, ⟨ρ', hρ'⟩, hG₀, hG₁⟩ :=
        h.resid_once (hl ρ hρ) hq hj' hy' hyP
      obtain ⟨b', htr, hb'⟩ := trans₁ hy₁ hW₁
      exact ⟨b', htr, .inl ⟨π.inv, G, z₀, a₁'', ⟨ρ'.mul π.inv, (BigH.tr_tr ρ' π.inv y₀).symm.trans hρ'⟩,
        hG₀, hG₁, hb'⟩⟩
    · -- the region is discarded
      obtain ⟨τ₁, σ₁, y₁, a₁'', hy₁, hW₁, hle⟩ :=
        h.resid_discard (hl ρ hρ) hq hj hy' hyP
      obtain ⟨b', htr, ⟨ρ', hρ'⟩⟩ := trans₁ hy₁ hW₁
      exact ⟨b', htr, .inr ((Big.LeanEquiv.of_tr π.inv rfl).trans
        (hle.trans (Big.LeanEquiv.of_tr ρ' (congrArg BigH.big hρ'))))⟩

/-- **TR-580 Theorem 13.7 for linear simple rules**: in a BRS over ´BIG_h
    whose parametric redexes are simple and whose instantiations are
    injective (each parameter copied at most once), relative
    FPE-bisimilarity coincides with bisimilarity on prime agents.
    $$\frac{\forall\rho.\ \rho.R\ \text{simple},\ \rho.\eta\ \text{injective}
      \qquad \mathrm{width}(I) = 1}{a \sim^{\mathrm{FPE}} b \iff a \sim b}$$
    Supersedes `adequacy_of_m`: `ρ.m = 0` makes `η` injective
    (`PRule.linear_of_m`). The source's statement, without linearity, is
    REFUTED by Jensen's counterexample (`AdequacyCounter.lean`). On paper
    the theorem is Jensen's (2006, Thm 5.30(2)) and Milner's (book,
    Thm 8.19); here it is mechanised. The proof is TR-580's, through the frame
    `WRS.bisim_of_match`, with `P = (prime ∧ ∼^FPE) ∨ ≎`: an engaged
    transition is in FPE (Case 1); a redex missing the agent is replayed
    with `G ∘ a₀`, `G ∘ a₁` (Case 2, `disjoint_match`); a redex meeting the
    agent only in the parameter is replayed by `param_match` (Case 3), with
    `G ∘ π•a₀`, `G ∘ π•a₁` when the agent's region is copied and `≎` when it
    is discarded; `≎` is matched by `leanH_respects`. -/
theorem adequacy_of_linear {rules : PRule S → Prop} (hs : ∀ ρ, rules ρ → Simple ρ.R)
    (hl : ∀ ρ, rules ρ → ρ.Linear) {I : Face} (hI : I.width = 1)
    (a b : BigH S Face.origin I) :
    WRS.RelBisim (FPE rules) a b ↔ (BRS rules).Bisim a b := by
  refine ⟨fun h => ?_, fun h => relBisim_FPE_of_bisim h⟩
  have hRl : ∀ {J : Face} {r r' : BigH S Face.origin J}, GRule rules r r' →
      r.big.IsLean ∧ r.big.NoIdleNames := fun ⟨_, hg⟩ =>
    ⟨Big.isLean_of_isOpen (genRule_open hs hg).1, (genRule_open hs hg).2⟩
  refine WRS.bisim_of_match (brs_hasRPOs rules)
    (P := fun {I} a b => ((BRS rules).width I = 1 ∧ WRS.RelBisim (FPE rules) a b) ∨
      a.big.LeanEquiv b.big)
    ?_ ?_ ?_ (.inl ⟨hI, h⟩)
  · rintro I a b (⟨hw, T, hT, hab⟩ | hle)
    · exact .inl ⟨hw, T, hT, hT.1 a b hab⟩
    · exact .inr hle.symm
  · rintro I a b π (⟨hw, h⟩ | hle)
    · exact .inl ⟨hw, WRS.relBisim_suppEquiv fpe_respects (fun h => fpe_trans h) h ⟨π, rfl⟩ ⟨π, rfl⟩⟩
    · exact .inr ((Big.LeanEquiv.of_tr π.inv (congrArg BigH.big (BigH.tr_inv_tr a π))).trans
        (hle.trans (Big.LeanEquiv.of_tr π rfl)))
  · rintro I K a₀ a₁ L lam a₀' (⟨hw, T, hT, hab⟩ | hle) htr hLa₁
    · obtain ⟨K₀, r₀, r₀', D₀, y₀, ⟨Rs, hg⟩, hD, hipo, hloc, hy, ha'⟩ := htr
      obtain ⟨N, hN⟩ := (BRS rules).supp_bound a₀
      by_cases heng : ∃ v, v < N ∧ (a₀.big.L.supp v && Rs v) = true
      · -- Case 1: the transition is engaged, hence in FPE.
        obtain ⟨v, -, hv⟩ := heng
        rw [Bool.and_eq_true] at hv
        have hE : Engaged rules a₀ L lam a₀' :=
          ⟨K₀, r₀, r₀', D₀, y₀, Rs, hg, hD, hipo, hloc, hy, ha', v, hv.1, hv.2⟩
        have hF := fpe_of_engaged hs hw hE
        obtain ⟨a₁', htr₁, hT'⟩ := hT.2 a₀ a₁ L lam a₀' hab (fpe_trans hF) hF hLa₁
        exact ⟨a₁', htr₁, .rel ⟨K, a₀', a₁', (BRS rules).id K, .inl ⟨hF.2.1, T, hT, hT'⟩,
          (BRS rules).id_left a₀', (BRS rules).id_left a₁'⟩⟩
      · have hne : ∀ v, a₀.big.L.supp v = true → Rs v = false := fun v hv => by
          cases e : Rs v with
          | false => rfl
          | true => exact absurd ⟨v, hN v hv, by rw [hv, e]; rfl⟩ heng
        by_cases hov : ∃ v, v < N ∧ (a₀.big.L.supp v && r₀.big.L.supp v) = true
        · -- Case 3: the redex meets the agent, in the parameter only.
          obtain ⟨v, -, hv⟩ := hov
          rw [Bool.and_eq_true] at hv
          obtain ⟨a₁', htr₁, hres⟩ := param_match hs hl hw hg hD hipo hy hne ⟨v, hv⟩ hLa₁
          refine ⟨a₁', by rw [hloc]; exact htr₁, ?_⟩
          rcases hres with ⟨π, G, z₀, z₁, hz₀, hG₀, hG₁, hz₁⟩ | hle
          · have hP : WRS.RelBisim (FPE rules) (a₀.tr π) (a₁.tr π) :=
              WRS.relBisim_suppEquiv fpe_respects (fun h => fpe_trans h) ⟨T, hT, hab⟩
                ⟨π, rfl⟩ ⟨π, rfl⟩
            exact .trans (.supp (ha'.trans hz₀))
              (.trans (.rel ⟨I, a₀.tr π, a₁.tr π, G, .inl ⟨hw, hP⟩, hG₀, hG₁⟩) (.supp hz₁))
          · exact .trans (.supp ha') (.rel ⟨K, y₀, a₁', (BRS rules).id K, .inr hle,
              (BRS rules).id_left y₀, (BRS rules).id_left a₁'⟩)
        · -- Case 2: the redex misses the agent.
          have hdisj : ∀ v, a₀.big.L.supp v = true → r₀.big.L.supp v = true → False :=
            fun v hv hr => hov ⟨v, hN v hv, by rw [hv, hr]; rfl⟩
          obtain ⟨G, a₁', htr₁, ⟨y, hy₀y, hGy⟩, hGa₁⟩ :=
            Jux.disjoint_match (fun r r' => GRule rules r r') (fun π σ h => gRule_tr π σ h)
              ⟨Rs, hg⟩ hD hipo hy hdisj (genRule_open hs hg).1 (genRule_open hs hg).2 hLa₁
          refine ⟨a₁', ?_, .trans (.supp (ha'.trans hy₀y))
            (.rel ⟨I, a₀, a₁, G, .inl ⟨hw, T, hT, hab⟩, hGy, hGa₁⟩)⟩
          rw [hloc]
          exact htr₁
    · -- `≎` respects the transitions
      obtain ⟨b', htr', hle'⟩ := leanH_respects (R := fun r r' => GRule rules r r') hRl htr hle hLa₁
      exact ⟨b', htr', .rel ⟨K, a₀', b', (BRS rules).id K, .inr hle',
        (BRS rules).id_left a₀', (BRS rules).id_left b'⟩⟩

end Bigraph.Concrete

