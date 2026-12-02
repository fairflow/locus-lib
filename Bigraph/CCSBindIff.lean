/-
  **The CCS check, stage 2: the encoding agrees with CCS** on every closed
  process, restriction anywhere, replicated bodies included.

      Red p q  ⟹  agentB p ⊿ agentB q                        (red_soundB)
      agentB p ⊿ b  ⟹  ∃ q, Red p q ∧ b = agentB q            (react_completeB)

  The proof of completeness is stage 1's (`Bigraph/CCSFullIff.lean`): the
  rule's nodes are read back as positions of the process, the process is
  rearranged around them (`Bigraph/CCSBindCanon.lean`), the CCS reduction
  is read off, and the given reaction is carried to the canonical instance
  of that reduction by occurrence determinacy, here with bound edges
  copied (`occEquivB`, `Bigraph/CCSBindComplete.lean`).  The contexts are
  arbitrary active contexts and the parameters arbitrary binding-discrete
  ones: no condition beyond the ground rules' own.

  CLOSED processes, as in stage 1, for the same reason: a dangling index is
  named by the environment.  No `WF`: nothing here needs a replicated body
  to be free of restriction.
-/
import Bigraph.CCSBindCanon

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-! ## The frame: from the positions of the rule to the reduct -/

/-- **The frame of completeness, stage 2.**  Given the process rearranged
    as `ν^K (T | rest)` by `e₃`, `T` named being the rule plugged with a
    binding-discrete `M` (by `e`), and the rule's nodes in the given
    reaction landing, through the given equivalence and `e₃`, on the
    positions `e` sends to them, the given reactum is the canonical one,
    which is the reduct `ν^K (T′ | rest)`. -/
theorem frameB {m m' : Nat} (R : SShape sig m) (hsite : ∀ j, ∃ r, R.site j = some r)
    (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
    (R' : SShape sig m') (ϱ : Fin m' → Fin m) (rport : R.V) (iport : Fin (sig.ar (R.ctl rport)))
    (rtop : R.V) (htop : R.up rtop = none)
    (X : NameSet Nat) (ρ : Nat → Nat) (s : Shape sig) (hs : s.Names X ρ)
    (a : Nat) {X' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩) (hb : BDiscrete ob d)
    {K' : Iface Nat} (D : Bg sig (ruleFace a X') K')
    {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin} {κ : IfaceIso ⟨1, X⟩ K'}
    (φ : SupportEquivI ι κ (s.bg X ρ hs).lean (Gx R a d D).lean) (hι : ι.Keeps) (hκ : κ.Keeps)
    (T Sr : Shape sig) (K : Nat) (e₃ : Iso s (Tc T Sr K)) (a₀ : Nat) (M : MShape sig m) (hL : M.Loc)
    (hB : M.s.Bound) (hM : M.s.Names (Xo X Sr K) ρ)
    (e : Iso (T.cls (ρo X ρ Sr K)) (plug a₀ R M))
    (hpos : ∀ r, ∃ t, e₃.to (φ.nodeFrom (rN R a d D r)) = .inl t ∧ e.to t = .inr r)
    (T' : Shape sig) (e' : Iso (T'.cls (ρo X ρ Sr K)) (plug a₀ R' (M.copyB ϱ hL)))
    (h' : (Tc T' Sr K).Names X ρ) :
    Abstract.mk (GyB R' ϱ a d hb D) = Abstract.mk ((Tc T' Sr K).bg X ρ h') := by
  have hTc : (Tc T Sr K).Names X ρ := e₃.names hs
  let hS := names_cutS X ρ Sr K T hTc ρ
  let φ₀ := canonEquivB X ρ Sr K T hTc a₀ R M hM e
  let ψ := φ.symm.trans ((leanCongrI (e₃.equiv hs hTc).toSelfI).trans φ₀)
  have hψ : ∀ r, ψ.nodeTo (rN R a d D r) =
      rN R a₀ (M.bg (Xo X Sr K) ρ hM) (DcB X ρ Sr K hS a₀) r := by
    intro r
    obtain ⟨t, h1, h2⟩ := hpos r
    show φ₀.nodeTo (e₃.to (φ.nodeFrom (rN R a d D r))) = _
    rw [h1]
    exact canonEquivB_rN X ρ Sr K T hTc a₀ R M hM e h2
  refine (mk_eq_of_lean (occEquivB R hsite hinj R' ϱ d hb (M.bg (Xo X Sr K) ρ hM)
    (M.bdiscrete hL hB (Xo X Sr K) ρ hM) D (DcB X ρ Sr K hS a₀) ψ hψ rport iport rtop htop)
    (keeps_trans (keeps_symm hι) ⟨fun _ => rfl, fun _ => rfl⟩)
    (keeps_trans (keeps_symm hκ) ⟨fun _ => rfl, fun _ => rfl⟩)).trans
    (canon_reactumB X ρ Sr K T' h' hS a₀ R' ϱ M hL hB hM e').symm

/-! ## Two sums -/

/-- **Completeness for two sums**, stage 2. -/
theorem complete_ssB (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (hcl : Closed p)
    (hp : NamesIn X.names ρ p) (b : Bool) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨4, X'⟩) (hb : BDiscrete ob d) {K' : Iface Nat}
    (D : Bg sig (ruleFace a X') K') (hD : D.Active)
    (ha : agentB X ρ p hp = Abstract.mk (Gx (ssRedex b) a d D)) :
    ∃ q, ∃ hr : Red p q,
      Abstract.mk (GyB ssReactum ssInst a d hb D) = agentB X ρ q (NamesIn.of_red hr hp) := by
  have hφ : LeanSetEquiv ⟨_, _, encB X ρ p hp⟩ ⟨_, _, Gx (ssRedex b) a d D⟩ := Quotient.exact ha
  cases hφ with
  | mk hI hJ e =>
  obtain ⟨φ⟩ : Nonempty (SupportEquivI (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2)
    (encB X ρ p hp).lean (Gx (ssRedex b) a d D).lean) := e
  have hs := namesB_of X ρ p hp
  -- the rule's nodes, in the process
  let x : SSNode → (shapeB p).V := fun r => φ.nodeFrom (rN (ssRedex b) a d D r)
  have hx_ctl : ∀ r, (shapeB p).ctl (x r) = (ssRedex b).ctl r := fun r => occS_ctl φ _
  have hx_top : ∀ r, (ssRedex b).up r = none → (shapeB p).up (x r) = none := fun r hr => by
    obtain ⟨k, hk⟩ := Gx_rn_root (ssRedex b) a d D hD hr
    exact occS_up_none φ hk
  have hx_up : ∀ r u, (ssRedex b).up r = some u → (shapeB p).up (x r) = some (x u) :=
    fun r u hr => occS_up_some φ (Gx_prnt_rn_some (ssRedex b) a d D hr)
  have hx_inj : ∀ r r', x r = x r' → r = r' := fun r r' h => by
    have h2 := (φ.node_right _).symm.trans ((congrArg φ.nodeTo h).trans (φ.node_right _))
    exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h2))
  -- the prenex form, binders beside the body, and the two components
  obtain ⟨K, body, noTop, sc₀, -⟩ := pnf p
  obtain ⟨isc⟩ := sc_isoB sc₀
  let iso₀ := isc.trans (resNB K body)
  obtain ⟨u₁, hu₁, hu₁t⟩ := top_body iso₀ (hx_top .alt₁ rfl)
    (by rw [hx_ctl]; intro h; cases h)
  obtain ⟨u₂, hu₂, hu₂t⟩ := top_body iso₀ (hx_top .alt₂ rfl)
    (by rw [hx_ctl]; intro h; cases h)
  have hne : u₁ ≠ u₂ := fun h => by
    have := hx_inj _ _ (iso₀.to_inj (hu₁.trans ((congrArg Sum.inl h).trans hu₂.symm)))
    cases this
  obtain ⟨c₁, c₂, rest, sc₁, iso₁, iso_u, iso_v⟩ := split2TopB body noTop _ _ hu₁t hu₂t hne
  have hc₁ : (shapeB (compProc c₁)).ctl (compTopB c₁) = .alt := by
    have h1 := iso₁.ctl_eq u₁
    rw [iso_u] at h1
    have h0 := iso₀.ctl_eq (x .alt₁)
    rw [hu₁] at h0
    exact h1.trans (h0.trans (hx_ctl .alt₁))
  have hc₂ : (shapeB (compProc c₂)).ctl (compTopB c₂) = .alt := by
    have h1 := iso₁.ctl_eq u₂
    rw [iso_v] at h1
    have h0 := iso₀.ctl_eq (x .alt₂)
    rw [hu₂] at h0
    exact h1.trans (h0.trans (hx_ctl .alt₂))
  obtain ⟨m₁, rfl⟩ : ∃ m₁, c₁ = .inl m₁ := by
    cases c₁ with
    | inl m₁ => exact ⟨m₁, rfl⟩
    | inr c =>
        exfalso
        obtain ⟨α, q⟩ := c
        have h : (Lab.rep α).ctl = .alt := hc₁
        cases α <;> cases h
  obtain ⟨m₂, rfl⟩ : ∃ m₂, c₂ = .inl m₂ := by
    cases c₂ with
    | inl m₂ => exact ⟨m₂, rfl⟩
    | inr c =>
        exfalso
        obtain ⟨α, q⟩ := c
        have h : (Lab.rep α).ctl = .alt := hc₂
        cases α <;> cases h
  -- the two summands
  obtain ⟨w₁, hw₁, hw₁u⟩ := child_body iso₀ (hx_up .pre₁ .alt₁ rfl) hu₁
  obtain ⟨w₂, hw₂, hw₂u⟩ := child_body iso₀ (hx_up .pre₂ .alt₂ rfl) hu₂
  have hw₁' := ((iso₁.up_eq _).trans (congrArg (Option.map iso₁.to) hw₁u)).trans (congrArg some iso_u)
  have hw₂' := ((iso₁.up_eq _).trans (congrArg (Option.map iso₁.to) hw₂u)).trans (congrArg some iso_v)
  obtain ⟨s₁, hs₁w, hs₁⟩ := child_inl (A := shapeBS m₁) (l := Lab.alt.lab) _ hw₁'
  obtain ⟨s₂, hs₂w, hs₂⟩ := child_inr (B := shapeBS m₂) (l := Lab.alt.lab) _ hw₂'
  obtain ⟨α₁, cont₁, R₁, ins₁, isoS₁, isoS₁_s⟩ := splitSumB m₁ s₁ hs₁
  obtain ⟨α₂, cont₂, R₂, ins₂, isoS₂, isoS₂_s⟩ := splitSumB m₂ s₂ hs₂
  have hctl₁ : (Lab.pre α₁).ctl = preCtl b := by
    have h1 := isoS₁.ctl_eq s₁
    rw [isoS₁_s] at h1
    have h2 := iso₁.ctl_eq w₁
    rw [hs₁w] at h2
    have h0 := iso₀.ctl_eq (x .pre₁)
    rw [hw₁] at h0
    exact h1.trans (h2.trans (h0.trans (hx_ctl .pre₁)))
  have hctl₂ : (Lab.pre α₂).ctl = preCtl (!b) := by
    have h1 := isoS₂.ctl_eq s₂
    rw [isoS₂_s] at h1
    have h2 := iso₁.ctl_eq w₂
    rw [hs₂w] at h2
    have h0 := iso₀.ctl_eq (x .pre₂)
    rw [hw₂] at h0
    exact h1.trans (h2.trans (h0.trans (hx_ctl .pre₂)))
  have hbα : b = isSnd α₁ := preCtl_inj (hctl₁.symm.trans (ctl_pre α₁))
  have hβ : isSnd α₂ = !isSnd α₁ := by
    rw [← hbα]; exact (preCtl_inj ((ctl_pre α₂).symm.trans hctl₂))
  -- the canonical shape
  let T := ssT α₁ α₂ (shapeB cont₁) R₁ (shapeB cont₂) R₂
  let Sr := (shapeB rest).par (nus K)
  let e₃ : Iso (shapeB p) (Tc T Sr K) := iso₀.trans ((Iso.resN K (Iso.par iso₁ (Iso.refl (nus K)))).trans
    ((Iso.resN K (Iso.parAssoc _ _ _)).trans
      (Iso.resN K (Iso.par (Iso.par (Iso.node' Lab.alt.lab isoS₁) (Iso.node' Lab.alt.lab isoS₂)) (Iso.refl Sr)))))
  have he₃ : ∀ v u, iso₀.to v = .inl u → ∀ y, iso₁.to u = .inl y →
      e₃.to v = .inl (Sum.map (Option.map isoS₁.to) (Option.map isoS₂.to) y) := by
    intro v u hv y hy
    show Sum.map (Sum.map (Option.map isoS₁.to) (Option.map isoS₂.to)) id
      (Iso.assocTo (Sum.map iso₁.to id (iso₀.to v))) = _
    rw [hv]
    show Sum.map _ id (Iso.assocTo (Sum.inl (iso₁.to u))) = _
    rw [hy]
    rfl
  have hP_alt₁ : e₃.to (x .alt₁) = .inl (.inl none) := he₃ _ _ hu₁ _ iso_u
  have hP_alt₂ : e₃.to (x .alt₂) = .inl (.inr none) := he₃ _ _ hu₂ _ iso_v
  have hP_pre₁ : e₃.to (x .pre₁) = .inl (.inl (some (.inl none))) := by
    rw [he₃ _ _ hw₁ _ hs₁w]
    show Sum.inl (Sum.inl (some (isoS₁.to s₁))) = _
    rw [isoS₁_s]
    rfl
  have hP_pre₂ : e₃.to (x .pre₂) = .inl (.inr (some (.inl none))) := by
    rw [he₃ _ _ hw₂ _ hs₂w]
    show Sum.inl (Sum.inr (some (isoS₂.to s₂))) = _
    rw [isoS₂_s]
    rfl
  have hTc : (Tc T Sr K).Names X ρ := e₃.names hs
  -- the channel
  have hcl' : Closed (Proc.resN K (.par (.par (.sum m₁) (.sum m₂)) rest)) :=
    Closed.of_sc (sc₀.trans (SC.resNCong sc₁ K)) hcl
  have hb₁ : ∀ i, α₁.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_left _ (InSum.chan_fv ins₁ K n hn)))
  have hb₂ : ∀ i, α₂.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_right _ (InSum.chan_fv ins₂ K n hn)))
  have hlink := occS_link φ (y₁ := rN (ssRedex b) a d D .pre₁) (y₂ := rN (ssRedex b) a d D .pre₂)
    ⟨0, preCtl_ar b⟩ ⟨0, preCtl_ar (!b)⟩ rfl
    ⟨0, by rw [hx_ctl]; exact preCtl_ar b⟩ ⟨0, by rw [hx_ctl]; exact preCtl_ar (!b)⟩ rfl rfl
  have hlink' := iso_link e₃ hs hTc _ _ hlink
    ⟨0, by rw [hP_pre₁]; exact pre_ar α₁⟩ ⟨0, by rw [hP_pre₂]; exact pre_ar α₂⟩ rfl rfl
  have hc : α₂.chan = α₁.chan := Chan.toS_inj (chan_of_link X ρ K
    (Chan.toS_bound hb₁) (Chan.toS_bound hb₂)
    ((Shape.port_congr _ hP_pre₁ _ ⟨0, pre_ar α₁⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE3 _ _ _ α₁.chan.toS)))
    ((Shape.port_congr _ hP_pre₂ _ ⟨0, pre_ar α₂⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE3 _ _ _ α₂.chan.toS))) _ _ hlink').symm
  -- the reduction
  let q := Proc.resN K (.par (.par cont₁ cont₂) rest)
  have hr : Red p q := .struct (sc₀.trans (SC.resNCong sc₁ K))
    (Red.resN (.parL rest (.comm ins₁ ins₂ (act_co_of hβ hc))) K) (.refl _)
  refine ⟨q, hr, ?_⟩
  have hq := NamesIn.of_red hr hp
  let iq : Iso (shapeB q) (Tc ((shapeB cont₁).par (shapeB cont₂)) Sr K) :=
    (resNB K _).trans (Iso.resN K (Iso.parAssoc _ _ _))
  have h' : (Tc ((shapeB cont₁).par (shapeB cont₂)) Sr K).Names X ρ := iq.names (namesB_of X ρ q hq)
  refine Eq.trans ?_ (Abstract.sound (iq.equiv (namesB_of X ρ q hq) h')).symm
  -- the parameter, its edges kept
  let ρ' := ρo X ρ Sr K
  have hTK := (Shape.NamesK.of_resN hTc).par_left
  have hA := hTK.par_left.node
  have hB' := hTK.par_right.node
  have hR₁ : R₁.Bound := (Shape.Bound.iso isoS₁ (bound_shapeBS m₁)).par_right
  have hR₂ : R₂.Bound := (Shape.Bound.iso isoS₂ (bound_shapeBS m₂)).par_right
  let M := ssParamB ((shapeB cont₁).cls ρ') (R₁.cls ρ') ((shapeB cont₂).cls ρ') (R₂.cls ρ')
  have hM : M.s.Names (Xo X Sr K) ρ :=
    MShape.cons_names (NamesK.clsO X ρ Sr K hA.par_left.node ρ)
      (MShape.cons_names (NamesK.clsO X ρ Sr K hA.par_right ρ)
        (MShape.cons_names (NamesK.clsO X ρ Sr K hB'.par_left.node ρ)
          (MShape.cons_names (NamesK.clsO X ρ Sr K hB'.par_right ρ)
            (MShape.nil_names _ ρ))))
  have hB : M.s.Bound :=
    MShape.bound_cons ((bound_shapeB cont₁).cls ρ') (MShape.bound_cons (hR₁.cls ρ')
      (MShape.bound_cons ((bound_shapeB cont₂).cls ρ') (MShape.bound_cons (hR₂.cls ρ')
        MShape.bound_nil)))
  subst hbα
  exact frameB (ssRedex (isSnd α₁)) (ssRedex_site _) (ssRedex_inj _) ssReactum ssInst .pre₁
    ⟨0, preCtl_ar _⟩ .alt₁ rfl X ρ (shapeB p) hs a d hb D φ ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => rfl, fun _ => rfl⟩ T Sr K e₃ _ M (ssLoc _ _ _ _) hB hM
    (ssRedexIsoB α₁ α₂ _ _ _ _ hβ hc ρ')
    (fun r => by
      cases r
      · exact ⟨_, hP_alt₁, rfl⟩
      · exact ⟨_, hP_pre₁, rfl⟩
      · exact ⟨_, hP_alt₂, rfl⟩
      · exact ⟨_, hP_pre₂, rfl⟩)
    _ (ssReactumIsoB _ _ _ _ _ ρ') h'

/-! ## A replicated prefix and a sum -/

/-- **Completeness for a replicated prefix and a sum**, stage 2: the body
    may hold restrictions; each copy gets its own. -/
theorem complete_rsB (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (hcl : Closed p)
    (hp : NamesIn X.names ρ p) (b : Bool) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨3, X'⟩) (hb : BDiscrete ob d) {K' : Iface Nat}
    (D : Bg sig (ruleFace a X') K') (hD : D.Active)
    (ha : agentB X ρ p hp = Abstract.mk (Gx (rsRedex b) a d D)) :
    ∃ q, ∃ hr : Red p q,
      Abstract.mk (GyB (rsReactum b) rsInst a d hb D) = agentB X ρ q (NamesIn.of_red hr hp) := by
  have hφ : LeanSetEquiv ⟨_, _, encB X ρ p hp⟩ ⟨_, _, Gx (rsRedex b) a d D⟩ := Quotient.exact ha
  cases hφ with
  | mk hI hJ e =>
  obtain ⟨φ⟩ : Nonempty (SupportEquivI (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2)
    (encB X ρ p hp).lean (Gx (rsRedex b) a d D).lean) := e
  have hs := namesB_of X ρ p hp
  -- the rule's nodes, in the process
  let x : RSNode → (shapeB p).V := fun r => φ.nodeFrom (rN (rsRedex b) a d D r)
  have hx_ctl : ∀ r, (shapeB p).ctl (x r) = (rsRedex b).ctl r := fun r => occS_ctl φ _
  have hx_top : ∀ r, (rsRedex b).up r = none → (shapeB p).up (x r) = none := fun r hr => by
    obtain ⟨k, hk⟩ := Gx_rn_root (rsRedex b) a d D hD hr
    exact occS_up_none φ hk
  have hx_up : ∀ r u, (rsRedex b).up r = some u → (shapeB p).up (x r) = some (x u) :=
    fun r u hr => occS_up_some φ (Gx_prnt_rn_some (rsRedex b) a d D hr)
  have hx_inj : ∀ r r', x r = x r' → r = r' := fun r r' h => by
    have h2 := (φ.node_right _).symm.trans ((congrArg φ.nodeTo h).trans (φ.node_right _))
    exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h2))
  -- the prenex form, binders beside the body, and the two components
  obtain ⟨K, body, noTop, sc₀, -⟩ := pnf p
  obtain ⟨isc⟩ := sc_isoB sc₀
  let iso₀ := isc.trans (resNB K body)
  obtain ⟨u₁, hu₁, hu₁t⟩ := top_body iso₀ (hx_top .rep rfl)
    (by rw [hx_ctl]; intro h; cases b <;> cases h)
  obtain ⟨u₂, hu₂, hu₂t⟩ := top_body iso₀ (hx_top .alt rfl)
    (by rw [hx_ctl]; intro h; cases h)
  have hne : u₁ ≠ u₂ := fun h => by
    have := hx_inj _ _ (iso₀.to_inj (hu₁.trans ((congrArg Sum.inl h).trans hu₂.symm)))
    cases this
  obtain ⟨c₁, c₂, rest, sc₁, iso₁, iso_u, iso_v⟩ := split2TopB body noTop _ _ hu₁t hu₂t hne
  have hc₁ : (shapeB (compProc c₁)).ctl (compTopB c₁) = repCtl b := by
    have h1 := iso₁.ctl_eq u₁
    rw [iso_u] at h1
    have h0 := iso₀.ctl_eq (x .rep)
    rw [hu₁] at h0
    exact h1.trans (h0.trans (hx_ctl .rep))
  have hc₂ : (shapeB (compProc c₂)).ctl (compTopB c₂) = .alt := by
    have h1 := iso₁.ctl_eq u₂
    rw [iso_v] at h1
    have h0 := iso₀.ctl_eq (x .alt)
    rw [hu₂] at h0
    exact h1.trans (h0.trans (hx_ctl .alt))
  obtain ⟨α₁, q₁, rfl⟩ : ∃ α₁ q₁, c₁ = .inr (α₁, q₁) := by
    cases c₁ with
    | inr c => exact ⟨c.1, c.2, rfl⟩
    | inl m =>
        exfalso
        have h : Ctl.alt = repCtl b := hc₁
        cases b <;> cases h
  obtain ⟨m₂, rfl⟩ : ∃ m₂, c₂ = .inl m₂ := by
    cases c₂ with
    | inl m₂ => exact ⟨m₂, rfl⟩
    | inr c =>
        exfalso
        obtain ⟨α, q⟩ := c
        have h : (Lab.rep α).ctl = .alt := hc₂
        cases α <;> cases h
  -- the summand
  obtain ⟨w₂, hw₂, hw₂u⟩ := child_body iso₀ (hx_up .pre .alt rfl) hu₂
  have hw₂' := ((iso₁.up_eq _).trans (congrArg (Option.map iso₁.to) hw₂u)).trans (congrArg some iso_v)
  obtain ⟨s₂, hs₂w, hs₂⟩ := child_inr (B := shapeBS m₂) (l := Lab.alt.lab) _ hw₂'
  obtain ⟨α₂, cont₂, R₂, ins₂, isoS₂, isoS₂_s⟩ := splitSumB m₂ s₂ hs₂
  have hctl₂ : (Lab.pre α₂).ctl = preCtl (!b) := by
    have h1 := isoS₂.ctl_eq s₂
    rw [isoS₂_s] at h1
    have h2 := iso₁.ctl_eq w₂
    rw [hs₂w] at h2
    have h0 := iso₀.ctl_eq (x .pre)
    rw [hw₂] at h0
    exact h1.trans (h2.trans (h0.trans (hx_ctl .pre)))
  have hbα : b = isSnd α₁ := repCtl_inj (hc₁.symm.trans (ctl_rep α₁))
  have hβ : isSnd α₂ = !isSnd α₁ := by
    rw [← hbα]; exact (preCtl_inj ((ctl_pre α₂).symm.trans hctl₂))
  -- the canonical shape
  let T := rsT α₁ α₂ (shapeB q₁) (shapeB cont₂) R₂
  let Sr := (shapeB rest).par (nus K)
  let e₃ : Iso (shapeB p) (Tc T Sr K) := iso₀.trans ((Iso.resN K (Iso.par iso₁ (Iso.refl (nus K)))).trans
    ((Iso.resN K (Iso.parAssoc _ _ _)).trans
      (Iso.resN K (Iso.par (Iso.par (Iso.refl _) (Iso.node' Lab.alt.lab isoS₂)) (Iso.refl Sr)))))
  have he₃ : ∀ v u, iso₀.to v = .inl u → ∀ y, iso₁.to u = .inl y →
      e₃.to v = .inl (Sum.map id (Option.map isoS₂.to) y) := by
    intro v u hv y hy
    show Sum.map (Sum.map id (Option.map isoS₂.to)) id
      (Iso.assocTo (Sum.map iso₁.to id (iso₀.to v))) = _
    rw [hv]
    show Sum.map _ id (Iso.assocTo (Sum.inl (iso₁.to u))) = _
    rw [hy]
    rfl
  have hP_rep : e₃.to (x .rep) = .inl (.inl none) := he₃ _ _ hu₁ _ iso_u
  have hP_alt : e₃.to (x .alt) = .inl (.inr none) := he₃ _ _ hu₂ _ iso_v
  have hP_pre : e₃.to (x .pre) = .inl (.inr (some (.inl none))) := by
    rw [he₃ _ _ hw₂ _ hs₂w]
    show Sum.inl (Sum.inr (some (isoS₂.to s₂))) = _
    rw [isoS₂_s]
    rfl
  have hTc : (Tc T Sr K).Names X ρ := e₃.names hs
  -- the channel
  have hsc : SC p (Proc.resN K (.par (.par (.rep α₁ q₁) (.sum m₂)) rest)) :=
    sc₀.trans (SC.resNCong sc₁ K)
  have hcl' := Closed.of_sc hsc hcl
  have hb₁ : ∀ i, α₁.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hn)))
  have hb₂ : ∀ i, α₂.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_right _ (InSum.chan_fv ins₂ K n hn)))
  have hlink := occS_link φ (y₁ := rN (rsRedex b) a d D .rep) (y₂ := rN (rsRedex b) a d D .pre)
    ⟨0, repCtl_ar b⟩ ⟨0, preCtl_ar (!b)⟩ rfl
    ⟨0, by rw [hx_ctl]; exact repCtl_ar b⟩ ⟨0, by rw [hx_ctl]; exact preCtl_ar (!b)⟩ rfl rfl
  have hlink' := iso_link e₃ hs hTc _ _ hlink
    ⟨0, by rw [hP_rep]; exact rep_ar α₁⟩ ⟨0, by rw [hP_pre]; exact pre_ar α₂⟩ rfl rfl
  have hc : α₂.chan = α₁.chan := Chan.toS_inj (chan_of_link X ρ K
    (Chan.toS_bound hb₁) (Chan.toS_bound hb₂)
    ((Shape.port_congr _ hP_rep _ ⟨0, rep_ar α₁⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE2 _ _ α₁.chan.toS)))
    ((Shape.port_congr _ hP_pre _ ⟨0, pre_ar α₂⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE3 _ _ _ α₂.chan.toS))) _ _ hlink').symm
  -- the reduction
  let q := Proc.resN K (.par (.par (.par (.rep α₁ q₁) q₁) cont₂) rest)
  have hr : Red p q := .struct hsc
    (Red.resN (.parL rest (.repSum ins₂ (act_co_of hβ hc))) K) (.refl _)
  refine ⟨q, hr, ?_⟩
  have hq := NamesIn.of_red hr hp
  let iq : Iso (shapeB q) (Tc ((((shapeB q₁).node (Lab.rep α₁)).par (shapeB q₁)).par (shapeB cont₂)) Sr K) :=
    (resNB K _).trans (Iso.resN K (Iso.parAssoc _ _ _))
  have h' : (Tc ((((shapeB q₁).node (Lab.rep α₁)).par (shapeB q₁)).par (shapeB cont₂)) Sr K).Names X ρ :=
    iq.names (namesB_of X ρ q hq)
  refine Eq.trans ?_ (Abstract.sound (iq.equiv (namesB_of X ρ q hq) h')).symm
  -- the parameter, its edges kept
  let ρ' := ρo X ρ Sr K
  have hTK := (Shape.NamesK.of_resN hTc).par_left
  have hA := hTK.par_left
  have hB' := hTK.par_right.node
  have hR₂ : R₂.Bound := (Shape.Bound.iso isoS₂ (bound_shapeBS m₂)).par_right
  let M := rsParamB ((shapeB q₁).cls ρ') ((shapeB cont₂).cls ρ') (R₂.cls ρ')
  have hM : M.s.Names (Xo X Sr K) ρ :=
    MShape.cons_names (NamesK.clsO X ρ Sr K hA.node ρ)
      (MShape.cons_names (NamesK.clsO X ρ Sr K hB'.par_left.node ρ)
        (MShape.cons_names (NamesK.clsO X ρ Sr K hB'.par_right ρ)
          (MShape.nil_names _ ρ)))
  have hB : M.s.Bound :=
    MShape.bound_cons ((bound_shapeB q₁).cls ρ') (MShape.bound_cons ((bound_shapeB cont₂).cls ρ')
      (MShape.bound_cons (hR₂.cls ρ') MShape.bound_nil))
  subst hbα
  exact frameB (rsRedex (isSnd α₁)) (rsRedex_site _) (rsRedex_inj _) (rsReactum (isSnd α₁)) rsInst
    .rep ⟨0, repCtl_ar _⟩ .rep rfl X ρ (shapeB p) hs a d hb D φ ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => rfl, fun _ => rfl⟩ T Sr K e₃ _ M (rsLoc _ _ _) hB hM
    (rsRedexIsoB α₁ α₂ _ _ _ hβ hc ρ')
    (fun r => by
      cases r
      · exact ⟨_, hP_rep, rfl⟩
      · exact ⟨_, hP_alt, rfl⟩
      · exact ⟨_, hP_pre, rfl⟩)
    _ (rsReactumIsoB α₁ _ _ _ ρ') h'

/-! ## Two replicated prefixes -/

/-- **Completeness for two replicated prefixes**, stage 2. -/
theorem complete_rrB (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (hcl : Closed p)
    (hp : NamesIn X.names ρ p) (b : Bool) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨2, X'⟩) (hb : BDiscrete ob d) {K' : Iface Nat}
    (D : Bg sig (ruleFace a X') K') (hD : D.Active)
    (ha : agentB X ρ p hp = Abstract.mk (Gx (rrRedex b) a d D)) :
    ∃ q, ∃ hr : Red p q,
      Abstract.mk (GyB (rrReactum b) rrInst a d hb D) = agentB X ρ q (NamesIn.of_red hr hp) := by
  have hφ : LeanSetEquiv ⟨_, _, encB X ρ p hp⟩ ⟨_, _, Gx (rrRedex b) a d D⟩ := Quotient.exact ha
  cases hφ with
  | mk hI hJ e =>
  obtain ⟨φ⟩ : Nonempty (SupportEquivI (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2)
    (encB X ρ p hp).lean (Gx (rrRedex b) a d D).lean) := e
  have hs := namesB_of X ρ p hp
  -- the rule's nodes, in the process
  let x : Bool → (shapeB p).V := fun r => φ.nodeFrom (rN (rrRedex b) a d D r)
  have hx_ctl : ∀ r, (shapeB p).ctl (x r) = (rrRedex b).ctl r := fun r => occS_ctl φ _
  have hx_top : ∀ r, (shapeB p).up (x r) = none := fun r => by
    obtain ⟨k, hk⟩ := Gx_rn_root (rrRedex b) a d D hD (r := r) rfl
    exact occS_up_none φ hk
  have hx_inj : ∀ r r', x r = x r' → r = r' := fun r r' h => by
    have h2 := (φ.node_right _).symm.trans ((congrArg φ.nodeTo h).trans (φ.node_right _))
    exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h2))
  -- the prenex form, binders beside the body, and the two components
  obtain ⟨K, body, noTop, sc₀, -⟩ := pnf p
  obtain ⟨isc⟩ := sc_isoB sc₀
  let iso₀ := isc.trans (resNB K body)
  obtain ⟨u₁, hu₁, hu₁t⟩ := top_body iso₀ (hx_top false)
    (by rw [hx_ctl]; intro h; cases b <;> cases h)
  obtain ⟨u₂, hu₂, hu₂t⟩ := top_body iso₀ (hx_top true)
    (by rw [hx_ctl]; intro h; cases b <;> cases h)
  have hne : u₁ ≠ u₂ := fun h => by
    have := hx_inj _ _ (iso₀.to_inj (hu₁.trans ((congrArg Sum.inl h).trans hu₂.symm)))
    cases this
  obtain ⟨c₁, c₂, rest, sc₁, iso₁, iso_u, iso_v⟩ := split2TopB body noTop _ _ hu₁t hu₂t hne
  have hc₁ : (shapeB (compProc c₁)).ctl (compTopB c₁) = repCtl b := by
    have h1 := iso₁.ctl_eq u₁
    rw [iso_u] at h1
    have h0 := iso₀.ctl_eq (x false)
    rw [hu₁] at h0
    exact h1.trans (h0.trans (hx_ctl false))
  have hc₂ : (shapeB (compProc c₂)).ctl (compTopB c₂) = repCtl (!b) := by
    have h1 := iso₁.ctl_eq u₂
    rw [iso_v] at h1
    have h0 := iso₀.ctl_eq (x true)
    rw [hu₂] at h0
    exact h1.trans (h0.trans (hx_ctl true))
  obtain ⟨α₁, q₁, rfl⟩ : ∃ α₁ q₁, c₁ = .inr (α₁, q₁) := by
    cases c₁ with
    | inr c => exact ⟨c.1, c.2, rfl⟩
    | inl m =>
        exfalso
        have h : Ctl.alt = repCtl b := hc₁
        cases b <;> cases h
  obtain ⟨α₂, q₂, rfl⟩ : ∃ α₂ q₂, c₂ = .inr (α₂, q₂) := by
    cases c₂ with
    | inr c => exact ⟨c.1, c.2, rfl⟩
    | inl m =>
        exfalso
        have h : Ctl.alt = repCtl (!b) := hc₂
        cases b <;> cases h
  have hbα : b = isSnd α₁ := repCtl_inj (hc₁.symm.trans (ctl_rep α₁))
  have hβ : isSnd α₂ = !isSnd α₁ := by
    rw [← hbα]; exact (repCtl_inj ((ctl_rep α₂).symm.trans hc₂))
  -- the canonical shape
  let T := rrT α₁ α₂ (shapeB q₁) (shapeB q₂)
  let Sr := (shapeB rest).par (nus K)
  let e₃ : Iso (shapeB p) (Tc T Sr K) := iso₀.trans ((Iso.resN K (Iso.par iso₁ (Iso.refl (nus K)))).trans
    (Iso.resN K (Iso.parAssoc _ _ _)))
  have he₃ : ∀ v u, iso₀.to v = .inl u → ∀ y, iso₁.to u = .inl y → e₃.to v = .inl y := by
    intro v u hv y hy
    show Iso.assocTo (Sum.map iso₁.to id (iso₀.to v)) = _
    rw [hv]
    show Iso.assocTo (Sum.inl (iso₁.to u)) = _
    rw [hy]
    rfl
  have hP_f : e₃.to (x false) = .inl (.inl none) := he₃ _ _ hu₁ _ iso_u
  have hP_t : e₃.to (x true) = .inl (.inr none) := he₃ _ _ hu₂ _ iso_v
  have hTc : (Tc T Sr K).Names X ρ := e₃.names hs
  -- the channel
  have hsc : SC p (Proc.resN K (.par (.par (.rep α₁ q₁) (.rep α₂ q₂)) rest)) :=
    sc₀.trans (SC.resNCong sc₁ K)
  have hcl' := Closed.of_sc hsc hcl
  have hb₁ : ∀ i, α₁.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hn)))
  have hb₂ : ∀ i, α₂.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hn)))
  have hlink := occS_link φ (y₁ := rN (rrRedex b) a d D false) (y₂ := rN (rrRedex b) a d D true)
    ⟨0, repCtl_ar b⟩ ⟨0, repCtl_ar (!b)⟩ rfl
    ⟨0, by rw [hx_ctl]; exact repCtl_ar b⟩ ⟨0, by rw [hx_ctl]; exact repCtl_ar (!b)⟩ rfl rfl
  have hlink' := iso_link e₃ hs hTc _ _ hlink
    ⟨0, by rw [hP_f]; exact rep_ar α₁⟩ ⟨0, by rw [hP_t]; exact rep_ar α₂⟩ rfl rfl
  have hc : α₂.chan = α₁.chan := Chan.toS_inj (chan_of_link X ρ K
    (Chan.toS_bound hb₁) (Chan.toS_bound hb₂)
    ((Shape.port_congr _ hP_f _ ⟨0, rep_ar α₁⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE2 _ _ α₁.chan.toS)))
    ((Shape.port_congr _ hP_t _ ⟨0, rep_ar α₂⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE2 _ _ α₂.chan.toS))) _ _ hlink').symm
  -- the reduction
  let q := Proc.resN K (.par (.par (.par (.rep α₁ q₁) (.rep α₂ q₂)) (.par q₁ q₂)) rest)
  have hr : Red p q := .struct hsc
    (Red.resN (.parL rest (.repRep (act_co_of hβ hc))) K) (.refl _)
  refine ⟨q, hr, ?_⟩
  have hq := NamesIn.of_red hr hp
  let iq : Iso (shapeB q) (Tc ((((shapeB q₁).node (Lab.rep α₁)).par ((shapeB q₂).node (Lab.rep α₂))).par
      ((shapeB q₁).par (shapeB q₂))) Sr K) :=
    (resNB K _).trans (Iso.resN K (Iso.parAssoc _ _ _))
  have h' : (Tc ((((shapeB q₁).node (Lab.rep α₁)).par ((shapeB q₂).node (Lab.rep α₂))).par
      ((shapeB q₁).par (shapeB q₂))) Sr K).Names X ρ := iq.names (namesB_of X ρ q hq)
  refine Eq.trans ?_ (Abstract.sound (iq.equiv (namesB_of X ρ q hq) h')).symm
  -- the parameter, its edges kept
  let ρ' := ρo X ρ Sr K
  have hTK := (Shape.NamesK.of_resN hTc).par_left
  let M := rrParamB ((shapeB q₁).cls ρ') ((shapeB q₂).cls ρ')
  have hM : M.s.Names (Xo X Sr K) ρ :=
    MShape.cons_names (NamesK.clsO X ρ Sr K hTK.par_left.node ρ)
      (MShape.cons_names (NamesK.clsO X ρ Sr K hTK.par_right.node ρ)
        (MShape.nil_names _ ρ))
  have hB : M.s.Bound :=
    MShape.bound_cons ((bound_shapeB q₁).cls ρ') (MShape.bound_cons ((bound_shapeB q₂).cls ρ')
      MShape.bound_nil)
  subst hbα
  exact frameB (rrRedex (isSnd α₁)) (rrRedex_site _) (rrRedex_inj _) (rrReactum (isSnd α₁)) rrInst
    false ⟨0, repCtl_ar _⟩ false rfl X ρ (shapeB p) hs a d hb D φ ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => rfl, fun _ => rfl⟩ T Sr K e₃ _ M (rrLoc _ _) hB hM
    (rrRedexIsoB α₁ α₂ _ _ hβ hc ρ')
    (fun r => by
      cases r
      · exact ⟨_, hP_f, rfl⟩
      · exact ⟨_, hP_t, rfl⟩)
    _ (rrReactumIsoB α₁ α₂ _ _ hβ hc ρ') h'

/-! ## Completeness, and the correspondence -/

/-- **Completeness, stage 2: every reaction of the encoding of a closed
    process is the encoding of one of its reductions.**  No fragment:
    restriction may occur anywhere, replicated bodies included. -/
theorem react_completeB (X : NameSet Nat) (ρ : Nat → Nat) {p : Proc} (hcl : Closed p)
    (hp : NamesIn X.names ρ p) {b : Abstract sig Nat} (h : React ccsRulesB (agentB X ρ p hp) b) :
    ∃ q, ∃ hr : Red p q, b = agentB X ρ q (NamesIn.of_red hr hp) := by
  obtain ⟨ρg, K', D, ⟨P, X', d, hb, ⟨pol, a, hP⟩, rfl⟩, hD, ha, rfl⟩ := h
  rcases hP with rfl | rfl | rfl
  · obtain ⟨q, hr, h⟩ := complete_ssB X ρ p hcl hp pol a d hb D hD ha
    exact ⟨q, hr, h⟩
  · obtain ⟨q, hr, h⟩ := complete_rsB X ρ p hcl hp pol a d hb D hD ha
    exact ⟨q, hr, h⟩
  · obtain ⟨q, hr, h⟩ := complete_rrB X ρ p hcl hp pol a d hb D hD ha
    exact ⟨q, hr, h⟩

/-- **The second encoding agrees with CCS**: on every closed process, the
    reactions of its agent are exactly the agents of its reducts. -/
theorem react_iffB (X : NameSet Nat) (ρ : Nat → Nat) {p : Proc} (hcl : Closed p)
    (hp : NamesIn X.names ρ p) (b : Abstract sig Nat) :
    React ccsRulesB (agentB X ρ p hp) b ↔
      ∃ q, ∃ hr : Red p q, b = agentB X ρ q (NamesIn.of_red hr hp) :=
  ⟨react_completeB X ρ hcl hp, fun ⟨_, hr, hb⟩ => hb ▸ red_soundB hr X ρ hp⟩

end Bigraph.CCSFull

/-! ## Axiom bounds -/

