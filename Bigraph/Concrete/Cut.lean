/-
  Cutting an agent out of a ground bigraph: the converse of composition.

  Round 10, Part B, step B3. An OCCURRENCE of a
  ground `a : ε → I` in a ground `z : ε → K` (`Occurs a z p f`) says that
  `a`'s nodes, parents, edges and links are `z`'s, its roots sitting at the
  place `p` of `z` and its outer names sent to the links `f`, with nothing
  else of `z` placed in a node of `a` or linked to an edge of `a`. Then
  `z = G ∘ a` for the context `G = cut a z p f` (`comp_cut`), hard when `z`
  is (`cut_hard`). The context reads only `z` OFF `a`, so two occurrences
  that agree off their agents cut out the same context (`cut_eq`): that is
  how the residuals of a Case 3 transition and of its replay become
  `G ∘ a₀` and `G ∘ a₁` for one `G`.
-/
import Bigraph.Concrete.ParamCase

set_option autoImplicit false

namespace Bigraph.Concrete

namespace Cut

variable {Ctrl : Type} {S : Sig Ctrl}

/-- A link of the agent, read in the whole: an edge is kept, an outer name
    `y` goes to `f y`. -/
def liftF (f : Nat → Option Lk) : Lk → Option Lk
  | .edge e => some (.edge e)
  | .name y => f y

/-- **An occurrence of a ground `a` in a ground `z`**, its roots at the
    place `p` of `z`, its outer names sent to the links `f`. -/
structure Occurs {I K : Face} (a : Big S Face.origin I) (z : Big S Face.origin K)
    (p : Nat ⊕ Fin K.width) (f : Nat → Option Lk) : Prop where
  /-- `a`'s nodes are `z`'s, with their controls… -/
  ctrl : ∀ v c, a.P.ctrl v = some c → z.P.ctrl v = some c
  /-- …their node parents… -/
  prnt : ∀ v u, a.P.ctrl v ≠ none → a.P.prnt (.inr v) = .inl u → z.P.prnt (.inr v) = .inl u
  /-- …and, at a root, the parent `p`. -/
  prnt_root : ∀ v (k : Fin I.width), a.P.ctrl v ≠ none → a.P.prnt (.inr v) = .inr k →
    z.P.prnt (.inr v) = p
  /-- `p` is a root or a node of `z` off `a`… -/
  p_node : ∀ u, p = .inl u → z.P.ctrl u ≠ none ∧ a.P.ctrl u = none
  /-- …of non-atomic control. -/
  p_atomic : ∀ u c, p = .inl u → z.P.ctrl u = some c → S.atomic c = false
  /-- Nothing off `a` has a parent in `a`. -/
  closed : ∀ v u, z.P.ctrl v ≠ none → z.P.prnt (.inr v) = .inl u → a.P.ctrl u ≠ none →
    a.P.ctrl v ≠ none
  /-- `a`'s edges are `z`'s. -/
  edge : ∀ e, a.L.edge e = true → z.L.edge e = true
  /-- `a`'s ports are linked as in `a`, its names read along `f`. -/
  link : ∀ v i, a.P.ctrl v ≠ none → z.L.link (.port v i) = (a.L.link (.port v i)).bind (liftF f)
  /-- `f` is defined on the outer names of `a`… -/
  f_dom : ∀ x, (f x).isSome = I.names.mem x
  /-- …and sends them to edges of `z` off `a`… -/
  f_off : ∀ x e, f x = some (.edge e) → a.L.edge e = false
  f_edge : ∀ x e, f x = some (.edge e) → z.L.edge e = true
  /-- …or to outer names of `z`. -/
  f_name : ∀ x y, f x = some (.name y) → K.names.mem y = true
  /-- No port off `a` is linked to an edge of `a`. -/
  edge_closed : ∀ v i e, a.P.ctrl v = none → z.L.link (.port v i) = some (.edge e) →
    a.L.edge e = false

section Cut

variable {I K : Face} (a : Big S Face.origin I) (z : Big S Face.origin K)
  (p : Nat ⊕ Fin K.width) (f : Nat → Option Lk)

/-- The parents of the context: the sites at `p`, the nodes as in `z`. -/
def cPrnt : Fin I.width ⊕ Nat → Nat ⊕ Fin K.width
  | .inl _ => p
  | .inr v => match a.P.ctrl v with
    | some _ => .inl v
    | none => z.P.prnt (.inr v)

/-- The edges of the context: `z`'s off `a`. -/
def cEdge (e : Nat) : Bool := z.L.edge e && !a.L.edge e

/-- The links of the context: the inner names along `f`, the ports as in
    `z`. -/
def cLink : Pt → Option Lk
  | .name x => f x
  | .port v i => match a.P.ctrl v with
    | some _ => none
    | none => z.L.link (.port v i)

variable {a z p f}

theorem cPrnt_of_some {v : Nat} {c : Ctrl} (h : a.P.ctrl v = some c) :
    cPrnt a z p (.inr v) = .inl v := by
  show (match a.P.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem cPrnt_of_none {v : Nat} (h : a.P.ctrl v = none) :
    cPrnt a z p (.inr v) = z.P.prnt (.inr v) := by
  show (match a.P.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem cLink_of_some {v : Nat} {c : Ctrl} (h : a.P.ctrl v = some c) (i : Nat) :
    cLink a z f (.port v i) = none := by
  show (match a.P.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem cLink_of_none {v : Nat} (h : a.P.ctrl v = none) (i : Nat) :
    cLink a z f (.port v i) = z.L.link (.port v i) := by
  show (match a.P.ctrl v with | some _ => _ | none => _) = _
  rw [h]

theorem off_of_some {c c' : Nat → Option Ctrl} {v : Nat} {x : Ctrl} (h : c v = some x) :
    offCtrl c c' v = none := by
  unfold offCtrl; rw [h]

theorem off_of_none {c c' : Nat → Option Ctrl} {v : Nat} (h : c v = none) :
    offCtrl c c' v = c' v := by
  unfold offCtrl; rw [h]

/-- A node of the context is a node of `z` off `a`. -/
theorem offCtrl_ne_none {c c' : Nat → Option Ctrl} {v : Nat} (h : offCtrl c c' v ≠ none) :
    c v = none ∧ c' v ≠ none := by
  cases hc : c v with
  | some x => rw [off_of_some hc] at h; exact absurd rfl h
  | none => rw [off_of_none hc] at h; exact ⟨rfl, h⟩

/-- A node of the context is a node of `z` off `a`, with its control. -/
theorem off_some {c c' : Nat → Option Ctrl} {v : Nat} {x : Ctrl} (h : offCtrl c c' v = some x) :
    c v = none ∧ c' v = some x := by
  cases hc : c v with
  | some y => rw [off_of_some hc] at h; exact nomatch h
  | none => rw [off_of_none hc] at h; exact ⟨rfl, h⟩

variable (a z p f)

/-- **The place graph of the context.** -/
def cutP (h : Occurs a z p f) : PlG S I.width K.width where
  ctrl := offCtrl a.P.ctrl z.P.ctrl
  prnt := cPrnt a z p
  bound := tightBound (offCtrl a.P.ctrl z.P.ctrl) z.P.bound
  bound_spec := tightBound_spec _ _ (fun v hv => by
    cases ha : a.P.ctrl v with
    | some c => exact off_of_some ha
    | none => rw [off_of_none ha]; exact z.P.bound_spec v hv)
  bound_tight := tightBound_tight _ _
  junk := fun v hv => by
    cases ha : a.P.ctrl v with
    | some c => exact cPrnt_of_some ha
    | none => rw [cPrnt_of_none ha]; rw [off_of_none ha] at hv; exact z.P.junk v hv
  closed := fun w u hw hp => by
    cases w with
    | inl s =>
        obtain ⟨hz, ha⟩ := h.p_node u hp
        show offCtrl _ _ u ≠ none
        rw [off_of_none ha]; exact hz
    | inr v =>
        have hv := hw v rfl
        change offCtrl _ _ v ≠ none at hv
        obtain ⟨ha, hz⟩ := offCtrl_ne_none hv
        change cPrnt a z p (.inr v) = .inl u at hp
        rw [cPrnt_of_none ha] at hp
        have hzu : z.P.ctrl u ≠ none := z.P.closed (.inr v) u (fun y e => by cases e; exact hz) hp
        have hau : a.P.ctrl u = none := by
          cases e : a.P.ctrl u with
          | none => rfl
          | some c => exact absurd ha (h.closed v u hz hp (by rw [e]; exact fun e => nomatch e))
        show offCtrl _ _ u ≠ none
        rw [off_of_none hau]; exact hzu
  acyclic := by
    obtain ⟨δ, hδ⟩ := z.P.acyclic
    refine ⟨δ, fun v u hv hp => ?_⟩
    obtain ⟨ha, hz⟩ := offCtrl_ne_none hv
    change cPrnt a z p (.inr v) = .inl u at hp
    rw [cPrnt_of_none ha] at hp
    exact hδ v u hz hp
  atomic := fun w u c hw hp hc => by
    change offCtrl _ _ u = some c at hc
    obtain ⟨-, hzu⟩ := off_some hc
    cases w with
    | inl s => exact h.p_atomic u c hp hzu
    | inr v =>
        have hv := hw v rfl
        change offCtrl _ _ v ≠ none at hv
        obtain ⟨ha, hz⟩ := offCtrl_ne_none hv
        change cPrnt a z p (.inr v) = .inl u at hp
        rw [cPrnt_of_none ha] at hp
        exact z.P.atomic (.inr v) u c (fun y e => by cases e; exact hz) hp hzu

/-- **The link graph of the context.** -/
def cutL (h : Occurs a z p f) : LiG S I.names K.names where
  ctrl := offCtrl a.P.ctrl z.P.ctrl
  edge := cEdge a z
  link := cLink a z f
  bound := tightB (fun v => (offCtrl a.P.ctrl z.P.ctrl v).isSome || cEdge a z v) z.L.bound
  bound_spec := tightB_spec _ _ (fun v hv => by
    have e := z.L.bound_spec v hv
    rw [← z.ctrl_eq] at e
    cases hz : z.P.ctrl v with
    | some c => rw [hz] at e; exact nomatch e
    | none =>
        rw [hz] at e
        have hze : z.L.edge v = false := by simpa using e
        have h₁ : offCtrl a.P.ctrl z.P.ctrl v = none := by
          cases ha : a.P.ctrl v with
          | some c => exact off_of_some ha
          | none => rw [off_of_none ha]; exact hz
        show ((offCtrl a.P.ctrl z.P.ctrl v).isSome || (z.L.edge v && !a.L.edge v)) = false
        rw [h₁, hze]; rfl)
  bound_tight := tightB_tight _ _
  node_edge := fun v hv => by
    obtain ⟨-, hz⟩ := offCtrl_ne_none hv
    have := z.L.node_edge v (by rw [← z.ctrl_eq]; exact hz)
    show (z.L.edge v && !a.L.edge v) = false
    rw [this]; rfl
  dom_name := fun x => h.f_dom x
  dom_port := fun v i => by
    cases ha : a.P.ctrl v with
    | some c =>
        rw [cLink_of_some ha]
        show false = portB S (offCtrl a.P.ctrl z.P.ctrl) v i
        unfold portB; rw [off_of_some ha]
    | none =>
        rw [cLink_of_none ha, z.L.dom_port v i, ← z.ctrl_eq]
        exact Inst.portB_eq (off_of_none ha).symm i
  cod_edge := fun pt e hl => by
    cases pt with
    | name x =>
        show (z.L.edge e && !a.L.edge e) = true
        rw [h.f_edge x e hl, h.f_off x e hl]; rfl
    | port v i =>
        cases ha : a.P.ctrl v with
        | some c => rw [cLink_of_some ha] at hl; exact nomatch hl
        | none =>
            rw [cLink_of_none ha] at hl
            show (z.L.edge e && !a.L.edge e) = true
            rw [z.L.cod_edge _ e hl, h.edge_closed v i e ha hl]; rfl
  cod_name := fun pt y hl => by
    cases pt with
    | name x => exact h.f_name x y hl
    | port v i =>
        cases ha : a.P.ctrl v with
        | some c => rw [cLink_of_some ha] at hl; exact nomatch hl
        | none => rw [cLink_of_none ha] at hl; exact z.L.cod_name _ y hl

/-- **The context of an occurrence**: `z` with `a` cut out. -/
def cut (h : Occurs a z p f) : Big S I K := ⟨cutP a z p f h, cutL a z p f h, rfl⟩

variable {a z p f}

/-- The agent and its context share no node or edge. -/
theorem disj_cut (h : Occurs a z p f) : a.L.Disjoint (cut a z p f h).L := fun v ⟨ha, hc⟩ => by
  change ((offCtrl a.P.ctrl z.P.ctrl v).isSome || (z.L.edge v && !a.L.edge v)) = true at hc
  change ((a.L.ctrl v).isSome || a.L.edge v) = true at ha
  rw [← a.ctrl_eq] at ha
  cases hav : a.P.ctrl v with
  | some c =>
      have hz := h.ctrl v c hav
      have hze := z.L.node_edge v (by rw [← z.ctrl_eq, hz]; exact fun e => nomatch e)
      rw [off_of_some hav, hze] at hc
      exact nomatch hc
  | none =>
      rw [hav] at ha
      have hae : a.L.edge v = true := by simpa using ha
      rw [hae] at hc
      have hzn : z.P.ctrl v = none := by
        cases e : z.P.ctrl v with
        | none => rfl
        | some c =>
            have := z.L.node_edge v (by rw [← z.ctrl_eq, e]; exact fun e => nomatch e)
            rw [h.edge v hae] at this; exact nomatch this
      rw [off_of_none hav, hzn] at hc
      simp at hc

/-- **B3. Cutting out an occurrence**: `z = cut a z p f ∘ a`. -/
theorem comp_cut (h : Occurs a z p f) : (BIG S).Comp (cut a z p f h) a z := by
  refine ⟨disj_cut h, Big.ext ?_ ?_⟩
  · refine PlG.ext (funext fun v => ?_) (funext fun w => ?_)
    · show z.P.ctrl v = PlG.compCtrl (cutP a z p f h) a.P v
      cases ha : a.P.ctrl v with
      | some c => rw [PlG.compCtrl_of_some _ _ ha]; exact h.ctrl v c ha
      | none =>
          rw [PlG.compCtrl_of_none _ _ ha]
          exact (off_of_none ha).symm
    · show z.P.prnt w = PlG.compPrnt (cutP a z p f h) a.P w
      cases w with
      | inl s => exact s.elim0
      | inr v =>
          cases ha : a.P.ctrl v with
          | some c =>
              rw [PlG.compPrnt_of_some _ _ ha]
              have hv : a.P.ctrl v ≠ none := by rw [ha]; exact fun e => nomatch e
              cases hp : a.P.prnt (.inr v) with
              | inl u => exact h.prnt v u hv hp
              | inr k => exact h.prnt_root v k hv hp
          | none =>
              rw [PlG.compPrnt_of_none _ _ ha]
              exact (cPrnt_of_none (p := p) ha).symm
  · refine LiG.ext (funext fun v => ?_) (funext fun e => ?_) (funext fun pt => ?_)
    · show z.L.ctrl v = LiG.compCtrl (cutL a z p f h) a.L v
      rw [← z.ctrl_eq]
      cases ha : a.L.ctrl v with
      | some c =>
          rw [LiG.compCtrl_of_some _ _ ha]
          exact h.ctrl v c (by rw [a.ctrl_eq]; exact ha)
      | none =>
          rw [LiG.compCtrl_of_none _ _ ha]
          exact (off_of_none (show a.P.ctrl v = none by rw [a.ctrl_eq]; exact ha)).symm
    · show z.L.edge e = (a.L.edge e || (z.L.edge e && !a.L.edge e))
      cases hae : a.L.edge e with
      | true => rw [h.edge e hae]; rfl
      | false => cases z.L.edge e <;> rfl
    · show z.L.link pt = LiG.compLink (cutL a z p f h) a.L pt
      cases pt with
      | name x =>
          have hz : z.L.link (.name x) = none := by
            cases e : z.L.link (.name x) with
            | none => rfl
            | some l => have := z.L.dom_name x; rw [e] at this; exact nomatch this
          have ha : a.L.link (.name x) = none := by
            cases e : a.L.link (.name x) with
            | none => rfl
            | some l => have := a.L.dom_name x; rw [e] at this; exact nomatch this
          show _ = (a.L.link (.name x)).bind _
          rw [hz, ha]; rfl
      | port v i =>
          cases ha : a.P.ctrl v with
          | some c =>
              rw [LiG.compLink_port_of_some _ _ (show a.L.ctrl v = some c by rw [← a.ctrl_eq]; exact ha),
                h.link v i (by rw [ha]; exact fun e => nomatch e)]
              congr 1
          | none =>
              rw [LiG.compLink_port_of_none _ _ (show a.L.ctrl v = none by rw [← a.ctrl_eq]; exact ha)]
              exact (cLink_of_none (f := f) ha i).symm

/-- **The context is hard when `z` is**: a root or non-atomic node barren in
    the context would be barren in `z`, its only children in `z` being top
    nodes of `a`, which the sites replace. -/
theorem cut_hard (h : Occurs a z p f) (hz : z.P.Hard) : (cut a z p f h).P.Hard := by
  have key : ∀ x : Nat ⊕ Fin K.width, (∀ u, x = .inl u → a.P.ctrl u = none) →
      (cut a z p f h).P.Barren x → z.P.Barren x := by
    intro x hx hb w hw hpw
    cases w with
    | inl s => exact s.elim0
    | inr v =>
        have hv := hw v rfl
        cases ha : a.P.ctrl v with
        | none =>
            refine hb (.inr v) (fun y e => ?_) ?_
            · cases e
              show offCtrl _ _ v ≠ none
              rw [off_of_none ha]; exact hv
            · show cPrnt a z p (.inr v) = x
              rw [cPrnt_of_none ha]; exact hpw
        | some c =>
            have hav : a.P.ctrl v ≠ none := by rw [ha]; exact fun e => nomatch e
            cases hp : a.P.prnt (.inr v) with
            | inl u =>
                rw [h.prnt v u hav hp] at hpw
                have hau : a.P.ctrl u ≠ none :=
                  a.P.closed (.inr v) u (fun y e => by cases e; exact hav) hp
                exact hau (hx u hpw.symm)
            | inr k =>
                rw [h.prnt_root v k hav hp] at hpw
                exact hb (.inl k) (fun y e => nomatch e) hpw
  refine ⟨fun r hb => hz.1 r (key _ (fun u e => nomatch e) hb), fun u c hc hat hb => ?_⟩
  change offCtrl _ _ u = some c at hc
  obtain ⟨hau, hzu⟩ := off_some hc
  exact hz.2 u c hzu hat (key _ (fun u' e => by cases e; exact hau) hb)

/-- **Agreeing off the agents: one context.** Two occurrences, at the same
    place along the same links, whose wholes agree off their agents, cut
    out the same context. -/
theorem cut_eq {a₀ a₁ : Big S Face.origin I} {z₀ z₁ : Big S Face.origin K}
    (h₀ : Occurs a₀ z₀ p f) (h₁ : Occurs a₁ z₁ p f)
    (hc : ∀ v, offCtrl a₀.P.ctrl z₀.P.ctrl v = offCtrl a₁.P.ctrl z₁.P.ctrl v)
    (hp : ∀ v, cPrnt a₀ z₀ p (.inr v) = cPrnt a₁ z₁ p (.inr v))
    (he : ∀ e, cEdge a₀ z₀ e = cEdge a₁ z₁ e)
    (hl : ∀ v i, cLink a₀ z₀ f (.port v i) = cLink a₁ z₁ f (.port v i)) :
    cut a₀ z₀ p f h₀ = cut a₁ z₁ p f h₁ := by
  refine Big.ext (PlG.ext (funext hc) (funext fun w => ?_))
    (LiG.ext (funext hc) (funext he) (funext fun pt => ?_))
  · cases w with
    | inl s => rfl
    | inr v => exact hp v
  · cases pt with
    | name x => rfl
    | port v i => exact hl v i

/-- **The context of a hard occurrence**, in ´BIG_h. -/
def cutH {a : BigH S Face.origin I} {z : BigH S Face.origin K} (h : Occurs a.big z.big p f) :
    BigH S I K :=
  ⟨cut a.big z.big p f h, cut_hard h z.hard⟩

/-- **B3 in ´BIG_h**: `z = cutH h ∘ a`. -/
theorem comp_cutH {a : BigH S Face.origin I} {z : BigH S Face.origin K}
    (h : Occurs a.big z.big p f) : (BIGH S).Comp (cutH h) a z :=
  comp_cut h

/-- **One context for two occurrences** in ´BIG_h: agreeing off their
    agents, `z₀ = G ∘ a₀` and `z₁ = G ∘ a₁` for one `G`. -/
theorem comp_cutH_eq {a₀ a₁ : BigH S Face.origin I} {z₀ z₁ : BigH S Face.origin K}
    (h₀ : Occurs a₀.big z₀.big p f) (h₁ : Occurs a₁.big z₁.big p f)
    (hc : ∀ v, offCtrl a₀.big.P.ctrl z₀.big.P.ctrl v = offCtrl a₁.big.P.ctrl z₁.big.P.ctrl v)
    (hp : ∀ v, cPrnt a₀.big z₀.big p (.inr v) = cPrnt a₁.big z₁.big p (.inr v))
    (he : ∀ e, cEdge a₀.big z₀.big e = cEdge a₁.big z₁.big e)
    (hl : ∀ v i, cLink a₀.big z₀.big f (.port v i) = cLink a₁.big z₁.big f (.port v i)) :
    (BIGH S).Comp (cutH h₀) a₁ z₁ := by
  have e : cutH h₀ = cutH h₁ := BigH.ext (cut_eq h₀ h₁ hc hp he hl)
  rw [e]
  exact comp_cutH h₁

end Cut

end Cut

end Bigraph.Concrete

