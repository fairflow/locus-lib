/-
  **TR-580 Theorem 13.7 for parameter-free simple rules** (`adequacy_of_m`;
  [JM04, §13]).

  The source's statement, for all simple rules, is REFUTED
  (`AdequacyCounter.adequacy_fails`, gate item 9): its Case 2 treats the
  copies of a parameter as independent, which they are not when they
  share a closure. This file proves the statement WEAKENED to rules
  without parameters (`ρ.m = 0`), by the source's argument:

  * the frame `WRS.bisim_of_match` (`RelativeFrame.lean`) with
    `P = ∼^FPE` on prime interfaces;
  * Case 1: an engaged transition of a prime agent is in FPE
    (`fpe_of_engaged`, `EngagedPrime.lean`), so `a₁` matches it;
  * Case 2: any other transition has a redex disjoint from the agent
    (without parameters the ground redex's support is the parametric
    redex's, `genRule_supp_of_m`), the redex is open with no idle names
    (`genRule_open`, Prop 13.2 and 13.3's hypotheses), and `a₁` replays it
    with residuals `G ∘ a₀ ≏ a₀'` and `G ∘ a₁` (`Jux.disjoint_match`,
    `DisjointIPO.lean`).

  `engaged_respects` / `fpe_respects`: engaged and FPE transitions are
  carried along support equivalence, which the frame needs to close
  `∼^FPE` under translation.
-/
import Bigraph.Concrete.Parametric
import Bigraph.Concrete.RelativeFrame
import Bigraph.Concrete.EngagedPrime
import Bigraph.Concrete.DisjointIPO

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **A ground redex of a simple parametric redex is open and has no idle
    names** (TR-580 Prop 13.2 (1), and the discreteness of parameters): its
    links are those of `ρ.R` and the names `X`, each of which a discrete
    parameter links to exactly one point. -/
theorem genRule_open {rules : PRule S → Prop} (hs : ∀ ρ, rules ρ → Simple ρ.R) {J : Face}
    {r r' : BigH S Face.origin J} {Rs : Nat → Bool} (h : GenRule rules r r' Rs) :
    r.big.IsOpen ∧ r.big.NoIdleNames := by
  cases h with
  | @mk ρ hρ X hX d hd r₀ y hr₀ τ hy π σ _ _ hr hr' _ hRs =>
    subst hr
    obtain ⟨hdj, e⟩ := hr₀
    have hR := hs ρ hρ
    refine ⟨fun e' => ?_, fun yn hyn => ?_⟩
    · show r₀.big.L.edge (π.g e') = false
      rw [e]
      show (d.big.L.edge (π.g e') || (ρ.R.big.L.edge (π.g e') || false)) = false
      rw [hd.1, hR.isOpen]
      rfl
    · have hyn' : (ρ.J.names.mem yn || X.mem yn) = true := hyn
      cases hJ : ρ.J.names.mem yn with
      | true =>
          obtain ⟨p, hp⟩ := hR.noIdleNames yn hJ
          cases p with
          | name x =>
              have := ρ.R.big.L.dom_name x
              rw [hp] at this
              exact nomatch this
          | port v i =>
              have hv : ρ.R.big.L.ctrl v ≠ none := by
                have h1 := ρ.R.big.L.dom_port v i
                rw [hp] at h1
                intro hc
                unfold portB at h1
                rw [hc] at h1
                exact nomatch h1
              obtain ⟨c, hc⟩ : ∃ c, ρ.R.big.L.ctrl v = some c := by
                cases h' : ρ.R.big.L.ctrl v with
                | none => exact absurd h' hv
                | some c => exact ⟨c, rfl⟩
              have hdv : d.big.L.ctrl v = none := by
                cases h' : d.big.L.ctrl v with
                | none => rfl
                | some c' =>
                    exact absurd ⟨by simp [LiG.supp, h'], by
                      show ((orCtrl ρ.R.big.L.ctrl _ v).isSome || _) = true
                      rw [orCtrl_of_some hc]; rfl⟩ (hdj v)
              refine ⟨.port (π.f v) i, ?_⟩
              show LiG.renameL π (r₀.big.L.link (.port (π.g (π.f v)) i)) = _
              rw [π.gf, e]
              show LiG.renameL π (LiG.compLink _ d.big.L (.port v i)) = _
              simp only [LiG.compLink, hdv]
              rw [show (ρ.redexX X hX).big.L.link (.port v i) =
                ρ.R.big.L.link (.port v i) from LiG.tensorLink_port_of_some _ _ hc i, hp]
              rfl
      | false =>
          have hXy : X.mem yn = true := by rw [hJ] at hyn'; exact hyn'
          obtain ⟨p, hp, -⟩ := hd.2 yn (show (NSet.empty.mem yn || X.mem yn) = true by
            rw [hXy]; rfl)
          cases p with
          | name x =>
              have := d.big.L.dom_name x
              rw [hp] at this
              exact nomatch this
          | port v i =>
              obtain ⟨c, hc⟩ : ∃ c, d.big.L.ctrl v = some c := by
                have h1 := d.big.L.dom_port v i
                rw [hp] at h1
                cases h' : d.big.L.ctrl v with
                | none => unfold portB at h1; rw [h'] at h1; exact nomatch h1
                | some c => exact ⟨c, rfl⟩
              refine ⟨.port (π.f v) i, ?_⟩
              show LiG.renameL π (r₀.big.L.link (.port (π.g (π.f v)) i)) = _
              rw [π.gf, e]
              show LiG.renameL π (LiG.compLink _ d.big.L (.port v i)) = _
              simp only [LiG.compLink, hc, hp, Option.bind, LiG.liftL]
              rw [show (ρ.redexX X hX).big.L.link (.name yn) =
                (LiG.id (S := S) X).link (.name yn) from LiG.tensorLink_name_right _ _ rfl,
                LiG.id_link_name X hXy]
              rfl

/-- **Engaged transitions respect support equivalence**: the witnessing
    rule, IPO and parametric support are carried by one translation. -/
theorem engaged_respects {rules : PRule S → Prop} : WRS.SubTS.Respects (Engaged rules) := by
  intro I J a b L M loc a' h hab hLM hM
  obtain ⟨π, rfl⟩ := hab
  obtain ⟨σ, rfl⟩ := hLM
  obtain ⟨K, r, r', D, y, Rs, hg, hD, hipo, hloc, hy, ha', v, hva, hRs⟩ := h
  have hLa : ∃ x, (BRS rules).Comp L a x := by
    have ⟨⟨x, hx, _⟩, _⟩ := hipo
    exact ⟨x, hx⟩
  obtain ⟨τ, hτa, hτL⟩ := WRS.exists_common_tr π σ hLa hM
  have hg' : GenRule rules (r.tr τ) (r'.tr τ) (fun w => Rs (τ.g w)) := by
    cases hg with
    | mk hρ hX hd hr₀ τ₀ hy₀ π₀ σ₀ hr hr' hRs₀ =>
        subst hr
        subst hr'
        exact .mk hρ hX hd hr₀ τ₀ hy₀ (τ.mul π₀) (τ.mul σ₀) (BigH.tr_tr τ π₀ _).symm
          (BigH.tr_tr τ σ₀ _).symm (fun w => hRs₀ (τ.g w))
  refine ⟨(BRS rules).tr τ y, ⟨K, (BRS rules).tr τ r, (BRS rules).tr τ r', (BRS rules).tr τ D,
    (BRS rules).tr τ y, fun w => Rs (τ.g w), hg', fun i => ((BRS rules).act_tr τ D i).2 (hD i),
    ?_, ?_, (BRS rules).tr_comp τ hy, SPreCat.SuppEquiv.refl _, τ.f v, ?_, ?_⟩,
    ha'.trans ⟨τ, rfl⟩⟩
  · rw [← hτa, ← hτL]
    exact SPreCat.ipo_tr τ hipo
  · subst hloc
    funext j
    simp only [WRS.wid_tr]
  · rw [← hτa, (BRS rules).supp_tr, τ.gf]
    exact hva
  · show Rs (τ.g (τ.f v)) = true
    rw [τ.gf]
    exact hRs

/-- **FPE transitions respect support equivalence.** -/
theorem fpe_respects {rules : PRule S → Prop} : WRS.SubTS.Respects (FPE rules) := by
  intro I J a b L M loc a' h hab hLM hM
  obtain ⟨hI, hJ, h⟩ := h
  obtain ⟨b', hb', e⟩ := engaged_respects h hab hLM hM
  exact ⟨b', ⟨hI, hJ, hb'⟩, e⟩

/-- **TR-580 Theorem 13.7 for parameter-free rules** (a weakening of the
    source's statement, which is REFUTED in `AdequacyCounter.lean`): in a
    BRS over ´BIG_h whose parametric redexes are simple and have no sites,
    relative FPE-bisimilarity coincides with bisimilarity on prime agents.
    $$\frac{\forall\rho.\ \rho.R\ \text{simple},\ \rho.m = 0 \qquad
      \mathrm{width}(I) = 1}{a \sim^{\mathrm{FPE}} b \iff a \sim b}$$
    The proof is TR-580's, through the frame `WRS.bisim_of_match` with
    `P = ∼^FPE` on prime interfaces: an engaged transition of `a₀` is in
    FPE (Case 1, `fpe_of_engaged`) and is matched by `a₁` with the reacta
    again in `P`; any other transition has a redex disjoint from `a₀`
    (no parameters, `genRule_supp_of_m`) and is replayed by `a₁` with the
    reacta `G ∘ a₀` and `G ∘ a₁` (Case 2, `disjoint_match`). -/
theorem adequacy_of_m {rules : PRule S → Prop} (hs : ∀ ρ, rules ρ → Simple ρ.R)
    (hm : ∀ ρ, rules ρ → ρ.m = 0) {I : Face} (hI : I.width = 1)
    (a b : BigH S Face.origin I) :
    WRS.RelBisim (FPE rules) a b ↔ (BRS rules).Bisim a b := by
  refine ⟨fun h => ?_, fun h => relBisim_FPE_of_bisim h⟩
  refine WRS.bisim_of_match (brs_hasRPOs rules)
    (P := fun {I} a b => (BRS rules).width I = 1 ∧ WRS.RelBisim (FPE rules) a b)
    ?_ ?_ ?_ ⟨hI, h⟩
  · rintro I a b ⟨hw, T, hT, hab⟩
    exact ⟨hw, T, hT, hT.1 a b hab⟩
  · rintro I a b π ⟨hw, h⟩
    exact ⟨hw, WRS.relBisim_suppEquiv fpe_respects (fun h => fpe_trans h) h ⟨π, rfl⟩ ⟨π, rfl⟩⟩
  · rintro I K a₀ a₁ L lam a₀' ⟨hw, T, hT, hab⟩ htr hLa₁
    obtain ⟨K₀, r₀, r₀', D₀, y₀, ⟨Rs, hg⟩, hD, hipo, hloc, hy, ha'⟩ := htr
    obtain ⟨N, hN⟩ := (BRS rules).supp_bound a₀
    by_cases heng : ∃ v, v < N ∧ (a₀.big.L.supp v && Rs v) = true
    · -- Case 1: the transition is engaged, hence in FPE.
      obtain ⟨v, -, hv⟩ := heng
      rw [Bool.and_eq_true] at hv
      have hE : Engaged rules a₀ L lam a₀' :=
        ⟨K₀, r₀, r₀', D₀, y₀, Rs, hg, hD, hipo, hloc, hy, ha', v, hv.1, hv.2⟩
      have hF := fpe_of_engaged hs hw hE
      obtain ⟨a₁', htr₁, hT'⟩ := hT.2 a₀ a₁ L lam a₀' hab (fpe_trans hF) hF hLa₁
      exact ⟨a₁', htr₁, .rel ⟨K, a₀', a₁', (BRS rules).id K, ⟨hF.2.1, T, hT, hT'⟩,
        (BRS rules).id_left a₀', (BRS rules).id_left a₁'⟩⟩
    · -- Case 2: the redex misses the agent.
      have hdisj : ∀ v, a₀.big.L.supp v = true → r₀.big.L.supp v = true → False :=
        fun v hv hr => heng ⟨v, hN v hv, by rw [hv, genRule_supp_of_m hm hg v hr]; rfl⟩
      obtain ⟨G, a₁', htr₁, ⟨y, hy₀y, hGy⟩, hGa₁⟩ :=
        Jux.disjoint_match (fun r r' => GRule rules r r') (fun π σ h => gRule_tr π σ h) ⟨Rs, hg⟩
          hD hipo hy hdisj (genRule_open hs hg).1 (genRule_open hs hg).2 hLa₁
      refine ⟨a₁', ?_, .trans (.supp (ha'.trans hy₀y))
        (.rel ⟨I, a₀, a₁, G, ⟨hw, T, hT, hab⟩, hGy, hGa₁⟩)⟩
      rw [hloc]
      exact htr₁

end Bigraph.Concrete

