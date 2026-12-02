/-
  **The widened CCS check: the encoding agrees with CCS** on the closed
  processes of the stage-1 fragment.

      Red p q  ⟹  agent p ⊿ agent q                       (red_sound)
      agent p ⊿ b  ⟹  ∃ q, Red p q ∧ b = agent q           (react_complete)

  Completeness reads the rule's nodes back as positions of the process
  (through the given equivalence), rearranges the process around them
  (`Bigraph/CCSFullCanon.lean`), reads off the CCS reduction, and carries
  the given reaction to the canonical instance of that reduction by
  occurrence determinacy (`occEquiv`, `Bigraph/CCSFullComplete.lean`).

  CLOSED processes: no de Bruijn index escapes its binders.  The encoding
  names a dangling index by the environment, which may give it the name of
  a free channel (`ρ 0 = n` links `bound 0` and `free n` alike), where CCS
  keeps the two apart.  Closedness is what the proof uses (`Closed.bound_lt`,
  then `chan_of_link`); no countermodel for open processes is built.
-/
import Bigraph.CCSFullCanon

set_option autoImplicit false

namespace Bigraph.CCSFull

open Bigraph Bg
open Bigraph.Shapes hiding Chan
open Locus.CCSFull (Chan Act Proc Sum SC SCS Red InSum co NamesIn)

/-! ## Closed processes -/

/-- **A closed process**: its free names do not depend on the environment,
    so no index escapes its binders. -/
def Closed (p : Proc) : Prop := ∀ (ρ ρ' : Nat → Nat) (n : Nat), n ∈ p.fn ρ 0 → n ∈ p.fn ρ' 0

theorem Closed.of_sc {p q : Proc} (h : SC p q) (hp : Closed p) : Closed q :=
  fun ρ ρ' n hn =>
    (Locus.CCSFull.SC.fn_iff h 0 n).mp (hp ρ ρ' n ((Locus.CCSFull.SC.fn_iff h 0 n).mpr hn))

theorem Proc.fn_resN (ρ : Nat → Nat) : ∀ (K k : Nat) (P : Proc),
    (Proc.resN K P).fn ρ k = P.fn ρ (k + K)
  | 0, _, _ => rfl
  | K + 1, k, P => by
      show (Proc.resN K P).fn ρ (k + 1) = _
      rw [Proc.fn_resN ρ K (k + 1) P, show k + 1 + K = k + (K + 1) by omega]

theorem InSum.chan_fv {ρ : Nat → Nat} {α : Act} {p : Proc} {m : Sum} (h : InSum α p m)
    (k n : Nat) (hn : n ∈ α.chan.fv ρ k) : n ∈ m.fn ρ k := by
  induction h with
  | here => exact List.mem_append_left _ hn
  | left _ ih => exact List.mem_append_left _ ih
  | right _ ih => exact List.mem_append_right _ ih

/-- **In a closed process, a channel at depth `K` is bound below `K`.** -/
theorem Closed.bound_lt {P : Proc} {K : Nat} (hP : Closed (Proc.resN K P)) {c : Chan}
    (hc : ∀ ρ n, n ∈ c.fv ρ K → n ∈ P.fn ρ K) : ∀ i, c = .bound i → i < K := by
  intro i hi
  subst hi
  refine Nat.lt_of_not_le (fun hKi => ?_)
  let N := above ((Proc.resN K P).fn (fun _ => 0) 0)
  have h1 : N ∈ (Proc.resN K P).fn (fun _ => N) 0 := by
    rw [Proc.fn_resN, Nat.zero_add]
    apply hc
    show N ∈ (if i < K then [] else [N])
    rw [if_neg (Nat.not_lt.mpr hKi)]
    exact List.mem_singleton_self _
  exact Nat.lt_irrefl _ (lt_above (hP _ (fun _ => 0) N h1))

/-! ## Prefixes -/

theorem act_co_of {α β : Act} (h1 : isSnd β = !isSnd α) (h2 : β.chan = α.chan) : β = co α := by
  cases α with
  | snd c =>
      cases β with
      | snd _ => cases h1
      | rcv _ => exact congrArg Act.rcv h2
  | rcv c =>
      cases β with
      | snd _ => exact congrArg Act.snd h2
      | rcv _ => cases h1

theorem preCtl_inj {b b' : Bool} (h : preCtl b = preCtl b') : b = b' := by
  cases b <;> cases b' <;> first | rfl | cases h

theorem repCtl_inj {b b' : Bool} (h : repCtl b = repCtl b') : b = b' := by
  cases b <;> cases b' <;> first | rfl | cases h

theorem Red.resN {P Q : Proc} (h : Red P Q) : ∀ K : Nat, Red (Proc.resN K P) (Proc.resN K Q)
  | 0 => h
  | K + 1 => .res (Red.resN h K)

theorem Proc.wf_resN {P : Proc} : ∀ K : Nat, (Proc.resN K P).WF → P.WF
  | 0, h => h
  | K + 1, h => Proc.wf_resN K h

/-! ## The rule's nodes, read back in the process -/

section Occ

variable {X : NameSet Nat} {ρ : Nat → Nat} {p : Proc} {hp : NamesIn X.names ρ p}
  {J : Iface Nat} {G : Bg sig Iface.origin J} {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin}
  {κ : IfaceIso ⟨1, X⟩ J} (φ : SupportEquivI ι κ (enc X ρ p hp).lean G.lean)

theorem occ_ctl (y : G.V) : (shapeP p).ctl (φ.nodeFrom y) = G.ctrl y := by
  have h2 := congrArg G.lean.ctrl (φ.node_right y)
  exact (h2.symm.trans (φ.ctrl_eq (φ.nodeFrom y))).symm

theorem occ_prnt (y : G.V) :
    (shapeP p).prntR (fun _ => (0 : Fin 1)) (.inr (φ.nodeFrom y)) =
      mapParentI κ.symm φ.nodeFrom (G.prnt (.inr y)) :=
  φ.symm.prnt_eq (.inr y)

theorem occ_up_some {y y' : G.V} (h : G.prnt (.inr y) = .inl y') :
    (shapeP p).up (φ.nodeFrom y) = some (φ.nodeFrom y') := by
  have h1 := occ_prnt φ y
  rw [h] at h1
  exact Shape.prntR_up _ _ h1

theorem occ_up_none {y : G.V} {k : Fin J.width} (h : G.prnt (.inr y) = .inr k) :
    (shapeP p).up (φ.nodeFrom y) = none := by
  have h1 := occ_prnt φ y
  rw [h] at h1
  exact Shape.prntR_none _ _ h1

/-- **Ports linked alike in the bigraph are linked alike in the process.** -/
theorem occ_link {y₁ y₂ : G.V} (i₁ : Fin (sig.ar (G.ctrl y₁))) (i₂ : Fin (sig.ar (G.ctrl y₂)))
    (h : G.link (.inr ⟨y₁, i₁⟩) = G.link (.inr ⟨y₂, i₂⟩))
    (j₁ : Fin (sig.ar ((shapeP p).ctl (φ.nodeFrom y₁))))
    (j₂ : Fin (sig.ar ((shapeP p).ctl (φ.nodeFrom y₂))))
    (hj₁ : j₁.val = i₁.val) (hj₂ : j₂.val = i₂.val) :
    ((shapeP p).port (φ.nodeFrom y₁) j₁).link X ρ (names_of X ρ p hp _ j₁) =
      ((shapeP p).port (φ.nodeFrom y₂) j₂).link X ρ (names_of X ρ p hp _ j₂) := by
  have l₁ := φ.link_eq (.inr ⟨φ.nodeFrom y₁, j₁⟩) (.inr ⟨y₁, i₁⟩)
    (.port _ _ (φ.node_right y₁) j₁ i₁ hj₁)
  have l₂ := φ.link_eq (.inr ⟨φ.nodeFrom y₂, j₂⟩) (.inr ⟨y₂, i₂⟩)
    (.port _ _ (φ.node_right y₂) j₂ i₂ hj₂)
  have hG : G.lean.link (.inr ⟨y₁, i₁⟩) = G.lean.link (.inr ⟨y₂, i₂⟩) :=
    mapLink_val_injective (by rw [lean_link_val, lean_link_val]; exact h)
  have h3 := congrArg (mapLinkI κ.symm φ.edgeFrom) (l₁.symm.trans (hG.trans l₂))
  rw [mapLinkI_symm κ φ.edgeTo φ.edgeFrom φ.edge_left,
    mapLinkI_symm κ φ.edgeTo φ.edgeFrom φ.edge_left] at h3
  have h4 := congrArg (mapLink Subtype.val) h3
  rw [lean_link_val, lean_link_val] at h4
  exact h4

end Occ

/-- In an active context, the rule's top nodes sit in a region. -/
theorem Gx_rn_root {m : Nat} (R : SShape sig m) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨m, X'⟩) {K : Iface Nat} (D : Bg sig (ruleFace a X') K)
    (hD : D.Active) {r : R.V} (hr : R.up r = none) :
    ∃ k, (Gx R a d D).prnt (.inr (rN R a d D r)) = .inr k := by
  obtain ⟨k, hk⟩ := active_flat D hD ⟨0, Nat.one_pos⟩
  refine ⟨k, (Gx_prnt_rn_none R a d D hr).trans ?_⟩
  show PlaceGraph.liftR _ (D.prnt (.inl ⟨0, Nat.one_pos⟩)) = _
  rw [hk]; rfl

/-! ## The frame: from the positions of the rule to the reduct -/

/-- **The frame of completeness.**  Given the process rearranged as
    `ν^K (T | rest)` by an isomorphism `e₃`, `T` opened being the rule
    plugged with `M` (by `e`), and the rule's nodes in the given reaction
    landing, through the given equivalence and `e₃`, on the positions `e`
    sends to them, the given reactum is the canonical one, which is the
    reduct `ν^K (T′ | rest)`. -/
theorem frame {m m' : Nat} (R : SShape sig m) (hsite : ∀ j, ∃ r, R.site j = some r)
    (hinj : ∀ j j' r, R.site j = some r → R.site j' = some r → j = j')
    (R' : SShape sig m') (ϱ : Fin m' → Fin m) (rport : R.V) (iport : Fin (sig.ar (R.ctl rport)))
    (rtop : R.V) (htop : R.up rtop = none)
    (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (hp : NamesIn X.names ρ p)
    (a : Nat) {X' : NameSet Nat} (d : Bg sig Iface.origin ⟨m, X'⟩) (hd : d.NoEdges)
    {K' : Iface Nat} (D : Bg sig (ruleFace a X') K')
    {ι : IfaceIso (Iface.origin : Iface Nat) Iface.origin} {κ : IfaceIso ⟨1, X⟩ K'}
    (φ : SupportEquivI ι κ (enc X ρ p hp).lean (Gx R a d D).lean) (hι : ι.Keeps) (hκ : κ.Keeps)
    (T Sr : Shape sig) (K : Nat) (e₃ : Iso (shapeP p) (Tc T Sr K)) (a₀ : Nat) (M : MShape sig m)
    (hM : M.s.Names (Xc X T Sr K) ρ) (hE : M.s.E → False)
    (e : Iso (T.opn (σT X T Sr K) (ρK X ρ T Sr K)) (plug a₀ R M))
    (hpos : ∀ r, ∃ t, e₃.to (φ.nodeFrom (rN R a d D r)) = .inl t ∧ e.to t = .inr r)
    (T' : Shape sig) (emb : T'.E → T.E) (hemb : ∀ x y, emb x = emb y → x = y)
    (e' : Iso (T'.opn (fun x => σT X T Sr K (emb x)) (ρK X ρ T Sr K)) (plug a₀ R' (M.copy ϱ)))
    (h' : (Tc T' Sr K).Names X ρ) :
    Abstract.mk (Gy R' ϱ a d hd D) = Abstract.mk ((Tc T' Sr K).bg X ρ h') := by
  have hTc : (Tc T Sr K).Names X ρ := e₃.names (names_of X ρ p hp)
  let φ₀ := canonEquiv X ρ T Sr K hTc a₀ R M hM e
  let ψ := φ.symm.trans ((leanCongrI (e₃.equiv (names_of X ρ p hp) hTc).toSelfI).trans φ₀)
  have hψ : ∀ r, ψ.nodeTo (rN R a d D r) =
      rN R a₀ (M.bg (Xc X T Sr K) ρ hM) (Dc X ρ T Sr K hTc a₀) r := by
    intro r
    obtain ⟨t, h1, h2⟩ := hpos r
    show φ₀.nodeTo (e₃.to (φ.nodeFrom (rN R a d D r))) = _
    rw [h1]
    exact canonEquiv_rN X ρ T Sr K hTc a₀ R M hM e h2
  refine (mk_eq_of_lean (occEquiv R hsite hinj R' ϱ d hd (M.bg (Xc X T Sr K) ρ hM)
    (fun e _ => hE e) D (Dc X ρ T Sr K hTc a₀) ψ hψ rport iport rtop htop)
    (keeps_trans (keeps_symm hι) ⟨fun _ => rfl, fun _ => rfl⟩)
    (keeps_trans (keeps_symm hκ) ⟨fun _ => rfl, fun _ => rfl⟩)).trans
    (canon_reactum X ρ T Sr K hTc a₀ R' ϱ M hM hE T' emb hemb e' h').symm

/-! ## Positions in the rearranged process -/

/-- A part of the canonical shape, opened, has its names among the parameter's. -/
theorem opnc {X : NameSet Nat} {ρ : Nat → Nat} {T Sr : Shape sig} {K : Nat} {s : Shape sig}
    (hs : s.Names (Xc X T Sr K) (ρK X ρ T Sr K)) (f : s.E → T.E) :
    (s.opn (fun e => σT X T Sr K (f e)) (ρK X ρ T Sr K)).Names (Xc X T Sr K) ρ :=
  Shape.opn_names hs (fun _ h => h) _ (fun _ => fresh_mem_param X _ _) ρ

theorem preCtl_ar (b : Bool) : 0 < sig.ar (preCtl b) := by cases b <;> exact Nat.one_pos

theorem repCtl_ar (b : Bool) : 0 < sig.ar (repCtl b) := by cases b <;> exact Nat.one_pos

/-! ## Two sums -/

theorem ssRedex_site (b : Bool) (j : Fin 4) : ∃ r, (ssRedex b).site j = some r := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem ssRedex_inj (b : Bool) :
    ∀ j j' r, (ssRedex b).site j = some r → (ssRedex b).site j' = some r → j = j' := by
  intro j j' r h h'
  have h2 := h.trans h'.symm
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j' with rfl | rfl | rfl | rfl <;>
    first | rfl | cases h2

/-- **Completeness for two sums.** -/
theorem complete_ss (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (hcl : Closed p)
    (hp : NamesIn X.names ρ p) (b : Bool) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨4, X'⟩) (hd : d.NoEdges) {K' : Iface Nat}
    (D : Bg sig (ruleFace a X') K') (hD : D.Active)
    (ha : agent X ρ p hp = Abstract.mk (Gx (ssRedex b) a d D)) :
    ∃ q, ∃ hr : Red p q,
      Abstract.mk (Gy ssReactum ssInst a d hd D) = agent X ρ q (NamesIn.of_red hr hp) := by
  have hφ : LeanSetEquiv ⟨_, _, enc X ρ p hp⟩ ⟨_, _, Gx (ssRedex b) a d D⟩ := Quotient.exact ha
  cases hφ with
  | mk hI hJ e =>
  obtain ⟨φ⟩ : Nonempty (SupportEquivI (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2)
    (enc X ρ p hp).lean (Gx (ssRedex b) a d D).lean) := e
  -- the rule's nodes, in the process
  let x : SSNode → (shapeP p).V := fun r => φ.nodeFrom (rN (ssRedex b) a d D r)
  have hx_ctl : ∀ r, (shapeP p).ctl (x r) = (ssRedex b).ctl r := fun r => occ_ctl φ _
  have hx_top : ∀ r, (ssRedex b).up r = none → (shapeP p).up (x r) = none := fun r hr => by
    obtain ⟨k, hk⟩ := Gx_rn_root (ssRedex b) a d D hD hr
    exact occ_up_none φ hk
  have hx_up : ∀ r u, (ssRedex b).up r = some u → (shapeP p).up (x r) = some (x u) :=
    fun r u hr => occ_up_some φ (Gx_prnt_rn_some (ssRedex b) a d D hr)
  have hx_inj : ∀ r r', x r = x r' → r = r' := fun r r' h => by
    have h2 := (φ.node_right _).symm.trans ((congrArg φ.nodeTo h).trans (φ.node_right _))
    exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h2))
  -- the prenex form, and the two components
  obtain ⟨K, body, noTop, sc₀, iso₀⟩ := pnf p
  have hu : (shapeP body).up (iso₀.to (x .alt₁)) = none := iso₀.up_none (hx_top .alt₁ rfl)
  have hv : (shapeP body).up (iso₀.to (x .alt₂)) = none := iso₀.up_none (hx_top .alt₂ rfl)
  have hne : iso₀.to (x .alt₁) ≠ iso₀.to (x .alt₂) := fun h => by
    have := hx_inj _ _ (iso₀.to_inj h)
    cases this
  obtain ⟨c₁, c₂, rest, sc₁, iso₁, iso_u, iso_v⟩ := split2Top body noTop _ _ hu hv hne
  have hc₁ : (shapeP (compProc c₁)).ctl (compTop c₁) = .alt := by
    have h1 := iso₁.ctl_eq (iso₀.to (x .alt₁))
    rw [iso_u] at h1
    exact h1.trans ((iso₀.ctl_eq _).trans (hx_ctl .alt₁))
  have hc₂ : (shapeP (compProc c₂)).ctl (compTop c₂) = .alt := by
    have h1 := iso₁.ctl_eq (iso₀.to (x .alt₂))
    rw [iso_v] at h1
    exact h1.trans ((iso₀.ctl_eq _).trans (hx_ctl .alt₂))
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
  have h0₁ : (shapeP body).up (iso₀.to (x .pre₁)) = some (iso₀.to (x .alt₁)) :=
    (iso₀.up_eq _).trans (by rw [hx_up .pre₁ .alt₁ rfl]; rfl)
  have h0₂ : (shapeP body).up (iso₀.to (x .pre₂)) = some (iso₀.to (x .alt₂)) :=
    (iso₀.up_eq _).trans (by rw [hx_up .pre₂ .alt₂ rfl]; rfl)
  have hw₁ := ((iso₁.up_eq _).trans (congrArg (Option.map iso₁.to) h0₁)).trans (congrArg some iso_u)
  have hw₂ := ((iso₁.up_eq _).trans (congrArg (Option.map iso₁.to) h0₂)).trans (congrArg some iso_v)
  obtain ⟨s₁, hs₁w, hs₁⟩ := child_inl (A := shapeS m₁) (l := Lab.alt.lab) _ hw₁
  obtain ⟨s₂, hs₂w, hs₂⟩ := child_inr (B := shapeS m₂) (l := Lab.alt.lab) _ hw₂
  obtain ⟨α₁, cont₁, R₁, ins₁, isoS₁, isoS₁_s⟩ := splitSum m₁ s₁ hs₁
  obtain ⟨α₂, cont₂, R₂, ins₂, isoS₂, isoS₂_s⟩ := splitSum m₂ s₂ hs₂
  have hctl₁ : (Lab.pre α₁).ctl = preCtl b := by
    have h1 := isoS₁.ctl_eq s₁
    rw [isoS₁_s] at h1
    have h2 := iso₁.ctl_eq (iso₀.to (x .pre₁))
    rw [hs₁w] at h2
    exact h1.trans (h2.trans ((iso₀.ctl_eq _).trans (hx_ctl .pre₁)))
  have hctl₂ : (Lab.pre α₂).ctl = preCtl (!b) := by
    have h1 := isoS₂.ctl_eq s₂
    rw [isoS₂_s] at h1
    have h2 := iso₁.ctl_eq (iso₀.to (x .pre₂))
    rw [hs₂w] at h2
    exact h1.trans (h2.trans ((iso₀.ctl_eq _).trans (hx_ctl .pre₂)))
  have hbα : b = isSnd α₁ := preCtl_inj (hctl₁.symm.trans (ctl_pre α₁))
  have hβ : isSnd α₂ = !isSnd α₁ := by
    rw [← hbα]; exact (preCtl_inj ((ctl_pre α₂).symm.trans hctl₂))
  -- the canonical shape
  let T := ssT α₁ α₂ (shapeP cont₁) R₁ (shapeP cont₂) R₂
  let Sr := shapeP rest
  let e₃ : Iso (shapeP p) (Tc T Sr K) := iso₀.trans ((Iso.resN K iso₁).trans
    (Iso.resN K (Iso.par (Iso.par (Iso.node' Lab.alt.lab isoS₁) (Iso.node' Lab.alt.lab isoS₂)) (Iso.refl Sr))))
  have he₃ : ∀ v, e₃.to v =
      Sum.map (Sum.map (Option.map isoS₁.to) (Option.map isoS₂.to)) id (iso₁.to (iso₀.to v)) :=
    fun _ => rfl
  have hP_alt₁ : e₃.to (x .alt₁) = .inl (.inl none) := by rw [he₃, iso_u]; rfl
  have hP_alt₂ : e₃.to (x .alt₂) = .inl (.inr none) := by rw [he₃, iso_v]; rfl
  have hP_pre₁ : e₃.to (x .pre₁) = .inl (.inl (some (.inl none))) := by
    rw [he₃, hs₁w]
    show Sum.inl (Sum.inl (some (isoS₁.to s₁))) = _
    rw [isoS₁_s]
    rfl
  have hP_pre₂ : e₃.to (x .pre₂) = .inl (.inr (some (.inl none))) := by
    rw [he₃, hs₂w]
    show Sum.inl (Sum.inr (some (isoS₂.to s₂))) = _
    rw [isoS₂_s]
    rfl
  have hTc : (Tc T Sr K).Names X ρ := e₃.names (names_of X ρ p hp)
  -- the channel
  have hcl' : Closed (Proc.resN K (.par (.par (.sum m₁) (.sum m₂)) rest)) :=
    Closed.of_sc (sc₀.trans (SC.resNCong sc₁ K)) hcl
  have hb₁ : ∀ i, α₁.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_left _ (InSum.chan_fv ins₁ K n hn)))
  have hb₂ : ∀ i, α₂.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_right _ (InSum.chan_fv ins₂ K n hn)))
  have hlink := occ_link φ (y₁ := rN (ssRedex b) a d D .pre₁) (y₂ := rN (ssRedex b) a d D .pre₂)
    ⟨0, preCtl_ar b⟩ ⟨0, preCtl_ar (!b)⟩ rfl
    ⟨0, by rw [hx_ctl]; exact preCtl_ar b⟩ ⟨0, by rw [hx_ctl]; exact preCtl_ar (!b)⟩ rfl rfl
  have hlink' := iso_link e₃ (names_of X ρ p hp) hTc _ _ hlink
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
  have h' : (Tc ((shapeP cont₁).par (shapeP cont₂)) Sr K).Names X ρ :=
    (resNP K (.par (.par cont₁ cont₂) rest)).names (names_of X ρ q hq)
  refine Eq.trans ?_ (Abstract.sound ((resNP K (.par (.par cont₁ cont₂) rest)).equiv
    (names_of X ρ q hq) h')).symm
  -- the parameter
  have hT : T.Names (Xc X T Sr K) (ρK X ρ T Sr K) := Shape.names_of_opn (hTopn X ρ T Sr K hTc)
  have hA' := Shape.names_node (Shape.names_par_left hT)
  have hB' := Shape.names_node (Shape.names_par_right hT)
  let M := ssParam α₁ α₂ (shapeP cont₁) R₁ (shapeP cont₂) R₂ (σT X T Sr K) (ρK X ρ T Sr K)
  have hM : M.s.Names (Xc X T Sr K) ρ :=
    MShape.cons_names (opnc (Shape.names_node (Shape.names_par_left hA')) _)
      (MShape.cons_names (opnc (Shape.names_par_right hA') _)
        (MShape.cons_names (opnc (Shape.names_node (Shape.names_par_left hB')) _)
          (MShape.cons_names (opnc (Shape.names_par_right hB') _)
            (MShape.nil_names _ ρ))))
  have hE : M.s.E → False := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr (.inl e)) => e.elim
    | .inr (.inr (.inr (.inl e))) => e.elim
    | .inr (.inr (.inr (.inr e))) => e.elim
  subst hbα
  exact frame (ssRedex (isSnd α₁)) (ssRedex_site _) (ssRedex_inj _) ssReactum ssInst .pre₁
    ⟨0, preCtl_ar _⟩ .alt₁ rfl X ρ p hp a d hd D φ ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => rfl, fun _ => rfl⟩ T Sr K e₃ _ M hM hE
    (ssRedexIso α₁ α₂ _ _ _ _ hβ hc (σT X T Sr K) (ρK X ρ T Sr K))
    (fun r => by
      cases r
      · exact ⟨_, hP_alt₁, rfl⟩
      · exact ⟨_, hP_pre₁, rfl⟩
      · exact ⟨_, hP_alt₂, rfl⟩
      · exact ⟨_, hP_pre₂, rfl⟩)
    _ (ssEmb α₁ α₂ _ _ _ _) (ssEmb_inj α₁ α₂ _ _ _ _)
    (ssReactumIso α₁ α₂ _ _ _ _ _ (σT X T Sr K) (ρK X ρ T Sr K)) h'

/-! ## A replicated prefix and a sum -/

theorem rsRedex_site (b : Bool) (j : Fin 3) : ∃ r, (rsRedex b).site j = some r := by
  rcases fin3_cases j with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem rsRedex_inj (b : Bool) :
    ∀ j j' r, (rsRedex b).site j = some r → (rsRedex b).site j' = some r → j = j' := by
  intro j j' r h h'
  have h2 := h.trans h'.symm
  rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases j' with rfl | rfl | rfl <;>
    first | rfl | cases h2

/-- **Completeness for a replicated prefix and a sum.** -/
theorem complete_rs (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (hwf : p.WF) (hcl : Closed p)
    (hp : NamesIn X.names ρ p) (b : Bool) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨3, X'⟩) (hd : d.NoEdges) {K' : Iface Nat}
    (D : Bg sig (ruleFace a X') K') (hD : D.Active)
    (ha : agent X ρ p hp = Abstract.mk (Gx (rsRedex b) a d D)) :
    ∃ q, ∃ hr : Red p q,
      Abstract.mk (Gy (rsReactum b) rsInst a d hd D) = agent X ρ q (NamesIn.of_red hr hp) := by
  have hφ : LeanSetEquiv ⟨_, _, enc X ρ p hp⟩ ⟨_, _, Gx (rsRedex b) a d D⟩ := Quotient.exact ha
  cases hφ with
  | mk hI hJ e =>
  obtain ⟨φ⟩ : Nonempty (SupportEquivI (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2)
    (enc X ρ p hp).lean (Gx (rsRedex b) a d D).lean) := e
  -- the rule's nodes, in the process
  let x : RSNode → (shapeP p).V := fun r => φ.nodeFrom (rN (rsRedex b) a d D r)
  have hx_ctl : ∀ r, (shapeP p).ctl (x r) = (rsRedex b).ctl r := fun r => occ_ctl φ _
  have hx_top : ∀ r, (rsRedex b).up r = none → (shapeP p).up (x r) = none := fun r hr => by
    obtain ⟨k, hk⟩ := Gx_rn_root (rsRedex b) a d D hD hr
    exact occ_up_none φ hk
  have hx_up : ∀ r u, (rsRedex b).up r = some u → (shapeP p).up (x r) = some (x u) :=
    fun r u hr => occ_up_some φ (Gx_prnt_rn_some (rsRedex b) a d D hr)
  have hx_inj : ∀ r r', x r = x r' → r = r' := fun r r' h => by
    have h2 := (φ.node_right _).symm.trans ((congrArg φ.nodeTo h).trans (φ.node_right _))
    exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h2))
  -- the prenex form, and the two components
  obtain ⟨K, body, noTop, sc₀, iso₀⟩ := pnf p
  have hu : (shapeP body).up (iso₀.to (x .rep)) = none := iso₀.up_none (hx_top .rep rfl)
  have hv : (shapeP body).up (iso₀.to (x .alt)) = none := iso₀.up_none (hx_top .alt rfl)
  have hne : iso₀.to (x .rep) ≠ iso₀.to (x .alt) := fun h => by
    have := hx_inj _ _ (iso₀.to_inj h)
    cases this
  obtain ⟨c₁, c₂, rest, sc₁, iso₁, iso_u, iso_v⟩ := split2Top body noTop _ _ hu hv hne
  have hc₁ : (shapeP (compProc c₁)).ctl (compTop c₁) = repCtl b := by
    have h1 := iso₁.ctl_eq (iso₀.to (x .rep))
    rw [iso_u] at h1
    exact h1.trans ((iso₀.ctl_eq _).trans (hx_ctl .rep))
  have hc₂ : (shapeP (compProc c₂)).ctl (compTop c₂) = .alt := by
    have h1 := iso₁.ctl_eq (iso₀.to (x .alt))
    rw [iso_v] at h1
    exact h1.trans ((iso₀.ctl_eq _).trans (hx_ctl .alt))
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
  have h0₂ : (shapeP body).up (iso₀.to (x .pre)) = some (iso₀.to (x .alt)) :=
    (iso₀.up_eq _).trans (by rw [hx_up .pre .alt rfl]; rfl)
  have hw₂ := ((iso₁.up_eq _).trans (congrArg (Option.map iso₁.to) h0₂)).trans (congrArg some iso_v)
  obtain ⟨s₂, hs₂w, hs₂⟩ := child_inr (B := shapeS m₂) (l := Lab.alt.lab) _ hw₂
  obtain ⟨α₂, cont₂, R₂, ins₂, isoS₂, isoS₂_s⟩ := splitSum m₂ s₂ hs₂
  have hctl₂ : (Lab.pre α₂).ctl = preCtl (!b) := by
    have h1 := isoS₂.ctl_eq s₂
    rw [isoS₂_s] at h1
    have h2 := iso₁.ctl_eq (iso₀.to (x .pre))
    rw [hs₂w] at h2
    exact h1.trans (h2.trans ((iso₀.ctl_eq _).trans (hx_ctl .pre)))
  have hbα : b = isSnd α₁ := repCtl_inj (hc₁.symm.trans (ctl_rep α₁))
  have hβ : isSnd α₂ = !isSnd α₁ := by
    rw [← hbα]; exact (preCtl_inj ((ctl_pre α₂).symm.trans hctl₂))
  -- the canonical shape
  let T := rsT α₁ α₂ (shapeP q₁) (shapeP cont₂) R₂
  let Sr := shapeP rest
  let e₃ : Iso (shapeP p) (Tc T Sr K) := iso₀.trans ((Iso.resN K iso₁).trans
    (Iso.resN K (Iso.par (Iso.par (Iso.refl _) (Iso.node' Lab.alt.lab isoS₂)) (Iso.refl Sr))))
  have he₃ : ∀ v, e₃.to v =
      Sum.map (Sum.map id (Option.map isoS₂.to)) id (iso₁.to (iso₀.to v)) :=
    fun _ => rfl
  have hP_rep : e₃.to (x .rep) = .inl (.inl none) := by rw [he₃, iso_u]; rfl
  have hP_alt : e₃.to (x .alt) = .inl (.inr none) := by rw [he₃, iso_v]; rfl
  have hP_pre : e₃.to (x .pre) = .inl (.inr (some (.inl none))) := by
    rw [he₃, hs₂w]
    show Sum.inl (Sum.inr (some (isoS₂.to s₂))) = _
    rw [isoS₂_s]
    rfl
  have hTc : (Tc T Sr K).Names X ρ := e₃.names (names_of X ρ p hp)
  -- the channel
  have hsc : SC p (Proc.resN K (.par (.par (.rep α₁ q₁) (.sum m₂)) rest)) :=
    sc₀.trans (SC.resNCong sc₁ K)
  have hcl' := Closed.of_sc hsc hcl
  have hb₁ : ∀ i, α₁.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hn)))
  have hb₂ : ∀ i, α₂.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_right _ (InSum.chan_fv ins₂ K n hn)))
  have hlink := occ_link φ (y₁ := rN (rsRedex b) a d D .rep) (y₂ := rN (rsRedex b) a d D .pre)
    ⟨0, repCtl_ar b⟩ ⟨0, preCtl_ar (!b)⟩ rfl
    ⟨0, by rw [hx_ctl]; exact repCtl_ar b⟩ ⟨0, by rw [hx_ctl]; exact preCtl_ar (!b)⟩ rfl rfl
  have hlink' := iso_link e₃ (names_of X ρ p hp) hTc _ _ hlink
    ⟨0, by rw [hP_rep]; exact rep_ar α₁⟩ ⟨0, by rw [hP_pre]; exact pre_ar α₂⟩ rfl rfl
  have hc : α₂.chan = α₁.chan := Chan.toS_inj (chan_of_link X ρ K
    (Chan.toS_bound hb₁) (Chan.toS_bound hb₂)
    ((Shape.port_congr _ hP_rep _ ⟨0, rep_ar α₁⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE2 _ _ α₁.chan.toS)))
    ((Shape.port_congr _ hP_pre _ ⟨0, pre_ar α₂⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE3 _ _ _ α₂.chan.toS))) _ _ hlink').symm
  -- the replicated body has no edges
  have hwP := Proc.wf_resN K ((Locus.CCSFull.SC.wf_iff hsc).mp hwf)
  have h₀ : (shapeP q₁).E → False := edges_resFree q₁ hwP.1.1
  -- the reduction
  let q := Proc.resN K (.par (.par (.par (.rep α₁ q₁) q₁) cont₂) rest)
  have hr : Red p q := .struct hsc
    (Red.resN (.parL rest (.repSum ins₂ (act_co_of hβ hc))) K) (.refl _)
  refine ⟨q, hr, ?_⟩
  have hq := NamesIn.of_red hr hp
  have h' : (Tc ((((shapeP q₁).node (Lab.rep α₁)).par (shapeP q₁)).par (shapeP cont₂)) Sr K).Names X ρ :=
    (resNP K (.par (.par (.par (.rep α₁ q₁) q₁) cont₂) rest)).names (names_of X ρ q hq)
  refine Eq.trans ?_ (Abstract.sound ((resNP K (.par (.par (.par (.rep α₁ q₁) q₁) cont₂) rest)).equiv
    (names_of X ρ q hq) h')).symm
  -- the parameter
  have hT : T.Names (Xc X T Sr K) (ρK X ρ T Sr K) := Shape.names_of_opn (hTopn X ρ T Sr K hTc)
  have hA := Shape.names_par_left hT
  have hB' := Shape.names_node (Shape.names_par_right hT)
  let M := rsParam α₁ α₂ (shapeP q₁) (shapeP cont₂) R₂ (σT X T Sr K) (ρK X ρ T Sr K)
  have hM : M.s.Names (Xc X T Sr K) ρ :=
    MShape.cons_names (opnc (Shape.names_node hA) _)
      (MShape.cons_names (opnc (Shape.names_node (Shape.names_par_left hB')) _)
        (MShape.cons_names (opnc (Shape.names_par_right hB') _)
          (MShape.nil_names _ ρ)))
  have hE : M.s.E → False := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr (.inl e)) => e.elim
    | .inr (.inr (.inr e)) => e.elim
  subst hbα
  exact frame (rsRedex (isSnd α₁)) (rsRedex_site _) (rsRedex_inj _) (rsReactum (isSnd α₁)) rsInst
    .rep ⟨0, repCtl_ar _⟩ .rep rfl X ρ p hp a d hd D φ ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => rfl, fun _ => rfl⟩ T Sr K e₃ _ M hM hE
    (rsRedexIso α₁ α₂ _ _ _ hβ hc (σT X T Sr K) (ρK X ρ T Sr K))
    (fun r => by
      cases r
      · exact ⟨_, hP_rep, rfl⟩
      · exact ⟨_, hP_alt, rfl⟩
      · exact ⟨_, hP_pre, rfl⟩)
    _ (rsEmb α₁ α₂ _ _ _) (rsEmb_inj α₁ α₂ _ _ _ h₀)
    (rsReactumIso α₁ α₂ _ _ _ (σT X T Sr K) (ρK X ρ T Sr K)) h'

/-! ## Two replicated prefixes -/

theorem rrRedex_site (b : Bool) (j : Fin 2) : ∃ r, (rrRedex b).site j = some r := by
  rcases fin2_cases j with rfl | rfl <;> exact ⟨_, rfl⟩

theorem rrRedex_inj (b : Bool) :
    ∀ j j' r, (rrRedex b).site j = some r → (rrRedex b).site j' = some r → j = j' := by
  intro j j' r h h'
  have h2 := h.trans h'.symm
  rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases j' with rfl | rfl <;>
    first | rfl | cases h2

/-- **Completeness for two replicated prefixes.** -/
theorem complete_rr (X : NameSet Nat) (ρ : Nat → Nat) (p : Proc) (hwf : p.WF) (hcl : Closed p)
    (hp : NamesIn X.names ρ p) (b : Bool) (a : Nat) {X' : NameSet Nat}
    (d : Bg sig Iface.origin ⟨2, X'⟩) (hd : d.NoEdges) {K' : Iface Nat}
    (D : Bg sig (ruleFace a X') K') (hD : D.Active)
    (ha : agent X ρ p hp = Abstract.mk (Gx (rrRedex b) a d D)) :
    ∃ q, ∃ hr : Red p q,
      Abstract.mk (Gy (rrReactum b) rrInst a d hd D) = agent X ρ q (NamesIn.of_red hr hp) := by
  have hφ : LeanSetEquiv ⟨_, _, enc X ρ p hp⟩ ⟨_, _, Gx (rrRedex b) a d D⟩ := Quotient.exact ha
  cases hφ with
  | mk hI hJ e =>
  obtain ⟨φ⟩ : Nonempty (SupportEquivI (IfaceIso.ofMem hI.1 hI.2) (IfaceIso.ofMem hJ.1 hJ.2)
    (enc X ρ p hp).lean (Gx (rrRedex b) a d D).lean) := e
  -- the rule's nodes, in the process
  let x : Bool → (shapeP p).V := fun r => φ.nodeFrom (rN (rrRedex b) a d D r)
  have hx_ctl : ∀ r, (shapeP p).ctl (x r) = (rrRedex b).ctl r := fun r => occ_ctl φ _
  have hx_top : ∀ r, (shapeP p).up (x r) = none := fun r => by
    obtain ⟨k, hk⟩ := Gx_rn_root (rrRedex b) a d D hD (r := r) rfl
    exact occ_up_none φ hk
  have hx_inj : ∀ r r', x r = x r' → r = r' := fun r r' h => by
    have h2 := (φ.node_right _).symm.trans ((congrArg φ.nodeTo h).trans (φ.node_right _))
    exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h2))
  -- the prenex form, and the two components
  obtain ⟨K, body, noTop, sc₀, iso₀⟩ := pnf p
  have hu : (shapeP body).up (iso₀.to (x false)) = none := iso₀.up_none (hx_top false)
  have hv : (shapeP body).up (iso₀.to (x true)) = none := iso₀.up_none (hx_top true)
  have hne : iso₀.to (x false) ≠ iso₀.to (x true) := fun h => by
    have := hx_inj _ _ (iso₀.to_inj h)
    cases this
  obtain ⟨c₁, c₂, rest, sc₁, iso₁, iso_u, iso_v⟩ := split2Top body noTop _ _ hu hv hne
  have hc₁ : (shapeP (compProc c₁)).ctl (compTop c₁) = repCtl b := by
    have h1 := iso₁.ctl_eq (iso₀.to (x false))
    rw [iso_u] at h1
    exact h1.trans ((iso₀.ctl_eq _).trans (hx_ctl false))
  have hc₂ : (shapeP (compProc c₂)).ctl (compTop c₂) = repCtl (!b) := by
    have h1 := iso₁.ctl_eq (iso₀.to (x true))
    rw [iso_v] at h1
    exact h1.trans ((iso₀.ctl_eq _).trans (hx_ctl true))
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
  let T := rrT α₁ α₂ (shapeP q₁) (shapeP q₂)
  let Sr := shapeP rest
  let e₃ : Iso (shapeP p) (Tc T Sr K) := iso₀.trans (Iso.resN K iso₁)
  have hP_f : e₃.to (x false) = .inl (.inl none) := iso_u
  have hP_t : e₃.to (x true) = .inl (.inr none) := iso_v
  have hTc : (Tc T Sr K).Names X ρ := e₃.names (names_of X ρ p hp)
  -- the channel
  have hsc : SC p (Proc.resN K (.par (.par (.rep α₁ q₁) (.rep α₂ q₂)) rest)) :=
    sc₀.trans (SC.resNCong sc₁ K)
  have hcl' := Closed.of_sc hsc hcl
  have hb₁ : ∀ i, α₁.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hn)))
  have hb₂ : ∀ i, α₂.chan = .bound i → i < K := Closed.bound_lt hcl'
    (fun _ n hn => List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hn)))
  have hlink := occ_link φ (y₁ := rN (rrRedex b) a d D false) (y₂ := rN (rrRedex b) a d D true)
    ⟨0, repCtl_ar b⟩ ⟨0, repCtl_ar (!b)⟩ rfl
    ⟨0, by rw [hx_ctl]; exact repCtl_ar b⟩ ⟨0, by rw [hx_ctl]; exact repCtl_ar (!b)⟩ rfl rfl
  have hlink' := iso_link e₃ (names_of X ρ p hp) hTc _ _ hlink
    ⟨0, by rw [hP_f]; exact rep_ar α₁⟩ ⟨0, by rw [hP_t]; exact rep_ar α₂⟩ rfl rfl
  have hc : α₂.chan = α₁.chan := Chan.toS_inj (chan_of_link X ρ K
    (Chan.toS_bound hb₁) (Chan.toS_bound hb₂)
    ((Shape.port_congr _ hP_f _ ⟨0, rep_ar α₁⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE2 _ _ α₁.chan.toS)))
    ((Shape.port_congr _ hP_t _ ⟨0, rep_ar α₂⟩ rfl).trans
      (congrArg (Ref.resN K) (ofChan_mapE2 _ _ α₂.chan.toS))) _ _ hlink').symm
  -- the replicated bodies have no edges
  have hwP := Proc.wf_resN K ((Locus.CCSFull.SC.wf_iff hsc).mp hwf)
  have h₀ : (shapeP q₁).E → False := edges_resFree q₁ hwP.1.1
  have h₁ : (shapeP q₂).E → False := edges_resFree q₂ hwP.1.2
  -- the reduction
  let q := Proc.resN K (.par (.par (.par (.rep α₁ q₁) (.rep α₂ q₂)) (.par q₁ q₂)) rest)
  have hr : Red p q := .struct hsc
    (Red.resN (.parL rest (.repRep (act_co_of hβ hc))) K) (.refl _)
  refine ⟨q, hr, ?_⟩
  have hq := NamesIn.of_red hr hp
  have h' : (Tc ((((shapeP q₁).node (Lab.rep α₁)).par ((shapeP q₂).node (Lab.rep α₂))).par
      ((shapeP q₁).par (shapeP q₂))) Sr K).Names X ρ :=
    (resNP K (.par (.par (.par (.rep α₁ q₁) (.rep α₂ q₂)) (.par q₁ q₂)) rest)).names
      (names_of X ρ q hq)
  refine Eq.trans ?_ (Abstract.sound ((resNP K
    (.par (.par (.par (.rep α₁ q₁) (.rep α₂ q₂)) (.par q₁ q₂)) rest)).equiv
    (names_of X ρ q hq) h')).symm
  -- the parameter
  have hT : T.Names (Xc X T Sr K) (ρK X ρ T Sr K) := Shape.names_of_opn (hTopn X ρ T Sr K hTc)
  let M := rrParam α₁ α₂ (shapeP q₁) (shapeP q₂) (σT X T Sr K) (ρK X ρ T Sr K)
  have hM : M.s.Names (Xc X T Sr K) ρ :=
    MShape.cons_names (opnc (Shape.names_node (Shape.names_par_left hT)) _)
      (MShape.cons_names (opnc (Shape.names_node (Shape.names_par_right hT)) _)
        (MShape.nil_names _ ρ))
  have hE : M.s.E → False := fun
    | .inl e => e.elim
    | .inr (.inl e) => e.elim
    | .inr (.inr e) => e.elim
  subst hbα
  exact frame (rrRedex (isSnd α₁)) (rrRedex_site _) (rrRedex_inj _) (rrReactum (isSnd α₁)) rrInst
    false ⟨0, repCtl_ar _⟩ false rfl X ρ p hp a d hd D φ ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => rfl, fun _ => rfl⟩ T Sr K e₃ _ M hM hE
    (rrRedexIso α₁ α₂ _ _ hβ hc (σT X T Sr K) (ρK X ρ T Sr K))
    (fun r => by
      cases r
      · exact ⟨_, hP_f, rfl⟩
      · exact ⟨_, hP_t, rfl⟩)
    _ (rrEmb α₁ α₂ _ _) (rrEmb_inj α₁ α₂ _ _ h₀ h₁)
    (rrReactumIso α₁ α₂ _ _ hβ hc (σT X T Sr K) (ρK X ρ T Sr K)) h'

/-! ## Completeness, and the correspondence -/

/-- **Completeness: every reaction of the encoding of a closed process of
    the fragment is the encoding of one of its reductions.** -/
theorem react_complete (X : NameSet Nat) (ρ : Nat → Nat) {p : Proc} (hwf : p.WF) (hcl : Closed p)
    (hp : NamesIn X.names ρ p) {b : Abstract sig Nat} (h : React ccsRules (agent X ρ p hp) b) :
    ∃ q, ∃ hr : Red p q, b = agent X ρ q (NamesIn.of_red hr hp) := by
  obtain ⟨ρg, K', D, ⟨P, X', d, hd, ⟨pol, a, hP⟩, rfl⟩, hD, ha, rfl⟩ := h
  rcases hP with rfl | rfl | rfl
  · obtain ⟨q, hr, h⟩ := complete_ss X ρ p hcl hp pol a d hd D hD ha
    exact ⟨q, hr, h⟩
  · obtain ⟨q, hr, h⟩ := complete_rs X ρ p hwf hcl hp pol a d hd D hD ha
    exact ⟨q, hr, h⟩
  · obtain ⟨q, hr, h⟩ := complete_rr X ρ p hwf hcl hp pol a d hd D hD ha
    exact ⟨q, hr, h⟩

/-- **The encoding agrees with CCS**: on a closed process of the fragment,
    the reactions of its agent are exactly the agents of its reducts. -/
theorem react_iff (X : NameSet Nat) (ρ : Nat → Nat) {p : Proc} (hwf : p.WF) (hcl : Closed p)
    (hp : NamesIn X.names ρ p) (b : Abstract sig Nat) :
    React ccsRules (agent X ρ p hp) b ↔ ∃ q, ∃ hr : Red p q, b = agent X ρ q (NamesIn.of_red hr hp) :=
  ⟨react_complete X ρ hwf hcl hp, fun ⟨_, hr, hb⟩ => hb ▸ red_sound hr X ρ hwf hp⟩

/-! ## Why stage 1 forbids `ν` inside a replicated body

Pure bigraphs cannot tell `ν !α.P` from `!α.νP`: an edge has no place, so
the restriction's edge is the same edge whether its binder is outside the
replicated prefix or inside it.  Copying the replicated body then cannot
give each copy a private name, which is why the fragment `WF` keeps `ν` out
of replicated bodies.  The two processes are not structurally congruent:
`WF` is invariant under `SC`, and only the first is in the fragment.  This
is Milner's remark that closure cannot encode a restriction inside a
replicated process (UCAM-CL-TR-614, p. 51); the gate is
`LocusGate/Restriction.lean`. -/

/-- `ν (l s) ≅ l (ν s)`, when `l`'s channels are not the bound one. -/
def Iso.resNode (l : Lab) (s : Shape sig)
    (hl : ∀ i, (Ref.ofChan (l.chan i) : Ref s.E).res = Ref.ofChan (l.chan i)) :
    Iso ((s.node l).res) ((s.res).node l) where
  to := id
  fro := id
  left := fun _ => rfl
  right := fun _ => rfl
  eto := id
  efro := id
  eleft := fun _ => rfl
  eright := fun _ => rfl
  ctl_eq := fun
    | none => rfl
    | some _ => rfl
  up_eq := fun
    | none => rfl
    | some _ => rfl
  port_eq := fun
    | none, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show Ref.ofChan (l.chan i) = ((Ref.ofChan (l.chan i) : Ref s.E).res).mapE id
        rw [Ref.mapE_id]
        exact (hl i).symm
    | some v, i, j, hij => by
        have : i = j := Fin.ext hij
        subst this
        show (s.port v i).res = ((s.port v i).res).mapE id
        rw [Ref.mapE_id]

/-- **The encoding identifies `ν !α.P` with `!α.νP`**, for a prefix on a
    free channel. -/
theorem res_rep_agent (X : NameSet Nat) (ρ : Nat → Nat) (α : Act) (n : Nat)
    (hα : α.chan = .free n) (P : Proc) (h₁ : NamesIn X.names ρ (.res (.rep α P)))
    (h₂ : NamesIn X.names ρ (.rep α (.res P))) :
    agent X ρ (.res (.rep α P)) h₁ = agent X ρ (.rep α (.res P)) h₂ :=
  Abstract.sound ((Iso.resNode (.rep α) (shapeP P)
    (fun _ => by
      show (Ref.ofChan α.chan.toS : Ref (shapeP P).E).res = Ref.ofChan α.chan.toS
      rw [hα]; rfl)).equiv
    (names_of X ρ _ h₁) (names_of X ρ _ h₂))

/-- **…which are not structurally congruent**: the first is in the
    fragment, the second is not. -/
theorem res_rep_not_sc (α : Act) (P : Proc) (hP : P.ResFree) :
    ¬ SC (.res (.rep α P)) (.rep α (.res P)) :=
  fun h => (Locus.CCSFull.SC.wf_iff h).mp hP

end Bigraph.CCSFull

/-! ## Axiom bounds -/

