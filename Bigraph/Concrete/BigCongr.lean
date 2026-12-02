/-
  **Behavioural congruence for concrete pure bigraphs, and its transfer to
  abstract bigraphs** (TR-580 Cor 9.6, Cor 12.4, Cor 12.6;
  [JM04, §§9, 12]).

  * Cor 9.6: bigraphs have RPOs, pairing the place-graph RPO (Thm 7.8) with
    the link-graph RPO (Thm 8.9), whose legs and tops have the same nodes.
  * Cor 12.4: wide bisimilarity of bigraph agents is a congruence, for any
    ground rules closed under translation (Thm 5.5).
  * Cor 12.6, for the quotient by lean-support equivalence `≎`, under
    Milner's condition on redexes (lean, no idle names; TR-580's "lean"
    alone is REFUTED in `IdleNameCounter.lean`): `a ∼ b` iff `[a] ∼ [b]`,
    and bisimilarity is a congruence on the classes.
-/
import Bigraph.Concrete.BigRPO
import Bigraph.Concrete.BigRespect
import Bigraph.Concrete.LinkRPOMain

set_option autoImplicit false

namespace Bigraph.Concrete

variable {Ctrl : Type} {S : Sig Ctrl}

/-- **Link-graph RPOs with their node sets** (TR-580 Thm 8.9 and
    Construction 8.8): the link half of Cor 9.6. -/
theorem lig_rpo_ctrl : LinkRPOCtrl S := by
  intro W X₀ X₁ Z A₀ A₁ D₀ D₁ hD
  have h := LinkRPO.boundHyp hD
  exact ⟨LinkRPO.cand h, LinkRPO.cand_rpo h, funext (LinkRPO.cand_ctrl₀ h),
    funext (LinkRPO.cand_ctrl₁ h), funext (LinkRPO.cand_ctrl h)⟩

section Computed

variable {I I₀ I₁ K : Face} {A₀ : Big S I I₀} {A₁ : Big S I I₁} {D₀ : Big S I₀ K}
  {D₁ : Big S I₁ K}

/-- The legs of Constructions 7.7 and 8.8 have the same nodes (left leg). -/
theorem Big.rpo_ctrl₀ (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) :
    (PlaceRPO.cand (PlaceRPO.boundHyp (Big.isBound_P hD))).h₀.ctrl =
      (LinkRPO.cand (LinkRPO.boundHyp (Big.isBound_L hD))).h₀.ctrl := by
  funext v
  rw [LinkRPO.cand_ctrl₀]
  show PlaceRPO.legCtrl A₀.P A₁.P v = _
  unfold PlaceRPO.legCtrl
  rw [A₀.ctrl_eq, A₁.ctrl_eq]
  rfl

/-- The legs of Constructions 7.7 and 8.8 have the same nodes (right leg). -/
theorem Big.rpo_ctrl₁ (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) :
    (PlaceRPO.cand (PlaceRPO.boundHyp (Big.isBound_P hD))).h₁.ctrl =
      (LinkRPO.cand (LinkRPO.boundHyp (Big.isBound_L hD))).h₁.ctrl := by
  funext v
  rw [LinkRPO.cand_ctrl₁]
  show PlaceRPO.legCtrl A₁.P A₀.P v = _
  unfold PlaceRPO.legCtrl
  rw [A₀.ctrl_eq, A₁.ctrl_eq]
  rfl

/-- The tops of Constructions 7.7 and 8.8 have the same nodes. -/
theorem Big.rpo_ctrl (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) :
    (PlaceRPO.cand (PlaceRPO.boundHyp (Big.isBound_P hD))).h.ctrl =
      (LinkRPO.cand (LinkRPO.boundHyp (Big.isBound_L hD))).h.ctrl := by
  funext v
  rw [LinkRPO.cand_ctrl]
  show PlaceRPO.topCtrl A₁.P D₀.P v = _
  unfold PlaceRPO.topCtrl
  rw [A₁.ctrl_eq, D₀.ctrl_eq]
  rfl

/-- **The RPO of a bound of bigraphs, computed** (TR-580 Cor 9.6):
    Constructions 7.7 and 8.8 on the two halves, with their numberings
    computed (`PlaceRPO.boundHat`, `LinkRPO.boundHat`), paired. -/
def Big.rpo (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) : (BIG S).RelBound A₀ A₁ D₀ D₁ :=
  Big.pairRB (PlaceRPO.cand (PlaceRPO.boundHyp (Big.isBound_P hD)))
    (LinkRPO.cand (LinkRPO.boundHyp (Big.isBound_L hD))) (Big.rpo_ctrl₀ hD) (Big.rpo_ctrl₁ hD)
    (Big.rpo_ctrl hD)

/-- **It is an RPO.** -/
theorem Big.rpo_isRPO (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) : (BIG S).IsRPO (Big.rpo hD) :=
  Big.pairRB_rpo _ _ _ _ _ (PlaceRPO.cand_rpo _) (LinkRPO.cand_rpo _)

end Computed

/-- **TR-580 Corollary 9.6 (RPOs for bigraphs)**: whenever a pair of concrete
    pure bigraphs has a bound, it has an RPO relative to that bound
    (`Big.rpo`, as an `∃`). -/
theorem big_rpo {I I₀ I₁ K : Face} (A₀ : Big S I I₀) (A₁ : Big S I I₁) (D₀ : Big S I₀ K)
    (D₁ : Big S I₁ K) (hD : (BIG S).IsBound A₀ A₁ D₀ D₁) :
    ∃ b : (BIG S).RelBound A₀ A₁ D₀ D₁, (BIG S).IsRPO b :=
  ⟨Big.rpo hD, Big.rpo_isRPO hD⟩

/-- **Bigraphs have RPOs**, in the form Theorem 5.5 asks for. -/
theorem bigw_hasRPOs (R : {J : Face} → Big S Face.origin J → Big S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ)) :
    (BIGW S R hR).HasRPOs := by
  intro H I₀ I₁ K f₀ f₁ g₀ g₁ hb
  exact big_rpo f₀ f₁ g₀ g₁ hb

/-- **TR-580 Corollary 12.4 (congruence of wide bisimilarity)**, for pure
    bigraphs: in any concrete BRS, wide bisimilarity of agents is a
    congruence. -/
theorem big_bisim_congr (R : {J : Face} → Big S Face.origin J → Big S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ))
    {I J : Face} {a₀ a₁ : Big S Face.origin I} (C : Big S I J) {x₀ x₁ : Big S Face.origin J}
    (h : (BIGW S R hR).Bisim a₀ a₁) (h₀ : (BIGW S R hR).Comp C a₀ x₀)
    (h₁ : (BIGW S R hR).Comp C a₁ x₁) : (BIGW S R hR).Bisim x₀ x₁ :=
  WRS.bisim_congr (bigw_hasRPOs R hR) C h h₀ h₁

/-- **TR-580 Corollary 12.6 (2)** in the quotient by `≎`, with Milner's
    condition on redexes: bisimilarity of lean-support classes is a
    congruence.  (Part (1) is `lean_transfer`.) -/
theorem lean_congr (R : {J : Face} → Big S Face.origin J → Big S Face.origin J → Prop)
    (hR : ∀ {J : Face} {r r' : Big S Face.origin J} (π σ : Perm), R r r' → R (r.tr π) (r'.tr σ))
    (hRl : ∀ {J} {r r' : Big S Face.origin J}, R r r' → r.IsLean ∧ r.NoIdleNames)
    {I J : Face} {p q : (BIGW S R hR).Q (leanCong R hR) Face.origin I}
    (G : (BIGW S R hR).Q (leanCong R hR) I J) {x y : (BIGW S R hR).Q (leanCong R hR) Face.origin J}
    (h : (BIGW S R hR).QBisim (leanCong R hR) p q) (hx : (BIGW S R hR).QComp (leanCong R hR) G p x)
    (hy : (BIGW S R hR).QComp (leanCong R hR) G q y) : (BIGW S R hR).QBisim (leanCong R hR) x y :=
  (BIGW S R hR).transfer_congr (leanCong R hR) (leanCong_respects hRl) (bigw_hasRPOs R hR) G h hx hy

end Bigraph.Concrete

