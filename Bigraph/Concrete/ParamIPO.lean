/-
  **The replayed square is an IPO** (round 10, Part B, step B6): for a
  Case 3 transition of `a₀` and its replay for `a₁` (`ParamReplay.lean`),
  `(L, D₁)` is an IPO for `(a₁, r₁)`.

  The proof transfers IPO-ness from `a₀`'s square: a relative bound
  `(C₀, C₁, C)` for `(a₁, r₁)` becomes one for `(a₀, r₀)`, `(C₀, C₁⁰, C)`,
  with `C₁⁰` the link graph `C₁` with `a₀`'s links put back on the names
  owned by `a₀`'s ports, and the unique mediator `a₀`'s IPO gives is the
  unique mediator for `a₁`.  No linearity is used.

  * `ownerPt`: the port of `a₀` owning a name of `d`, by bounded search;
  * the shape of a relative bound `(C₀, C₁, C)` for `(a₁, r₁)` relative to
    `(L, D₁)`: `C` is empty (`C_empty`), `C₀` has `L`'s nodes and no edges,
    `C₁` has no nodes and `a₁`'s edges;
  * `C₁back` (`C₁⁰`): `C₁`'s place graph, `C₁`'s links on the names of `R`
    and of `d` off `a₀`, and on the name of a port of `a₀` the link
    `C₀ ∘ a₀` gives it; `C ∘ C₁back = D₀` (`back_D₀`) and
    `C₁back ∘ r₀ = C₀ ∘ a₀` (`back_bound`);
  * a mediator for one square is a mediator for the other (`med_D₁`,
    `med_D₀`; mediators are empty, `j_empty`);
  * **`ipo₁`: `(L, D₁)` is an IPO for `(a₁, r₁)`.**
-/
import Bigraph.Concrete.ParamReplay

set_option autoImplicit false

namespace Bigraph.Concrete

namespace Replay

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## The port of `d` owning a name -/

section Owner

variable {n w : Nat} {Y : NSet} (P : PlG S 0 n) (dL : LiG S NSet.empty Y) (A₀ : PlG S 0 w)

/-- The ports of `d`, below its bound. -/
def ports : List (Nat × Nat) :=
  (List.range P.bound).flatMap fun v =>
    (List.range (match dL.ctrl v with | some c => S.ar c | none => 0)).map fun i => (v, i)

/-- **The port of a node of `A₀` linked to `z`**, if any. -/
def ownerPt (z : Nat) : Option (Nat × Nat) :=
  (ports P dL).find? fun p => (A₀.ctrl p.1).isSome && decide (dL.link (.port p.1 p.2) = some (.name z))

variable {P dL A₀}

theorem ownerPt_spec {z : Nat} {p : Nat × Nat} (h : ownerPt P dL A₀ z = some p) :
    A₀.ctrl p.1 ≠ none ∧ dL.link (.port p.1 p.2) = some (.name z) := by
  have := List.find?_some h
  rw [Bool.and_eq_true] at this
  refine ⟨fun e => ?_, of_decide_eq_true this.2⟩
  have h1 := this.1
  rw [e] at h1
  exact nomatch h1

/-- **The owner is found**, and it is the port, when ports linked to one
    name are unique. -/
theorem ownerPt_of (hc : P.ctrl = dL.ctrl)
    (uniq : ∀ y p q, dL.link p = some (.name y) → dL.link q = some (.name y) → p = q)
    (hA : ∀ v, A₀.ctrl v ≠ none → P.ctrl v ≠ none) {v i z : Nat} (h₀ : A₀.ctrl v ≠ none)
    (hl : dL.link (.port v i) = some (.name z)) : ownerPt P dL A₀ z = some (v, i) := by
  have hmem : (v, i) ∈ ports P dL := by
    unfold ports
    rw [List.mem_flatMap]
    have hPv := hA v h₀
    have hd : (dL.link (.port v i)).isSome = true := by rw [hl]; rfl
    rw [dL.dom_port] at hd
    obtain ⟨c, hc'⟩ := ParamCase.ex_some (show dL.ctrl v ≠ none by rw [← hc]; exact hPv)
    have hi : i < S.ar c := by unfold portB at hd; rw [hc'] at hd; exact of_decide_eq_true hd
    refine ⟨v, List.mem_range.mpr ?_, ?_⟩
    · cases Nat.lt_or_ge v P.bound with
      | inl h => exact h
      | inr h => exact absurd (P.bound_spec v h) hPv
    · rw [hc', List.mem_map]
      exact ⟨i, List.mem_range.mpr hi, rfl⟩
  have hsome : (ownerPt P dL A₀ z).isSome = true := by
    unfold ownerPt
    rw [List.find?_isSome]
    refine ⟨(v, i), hmem, ?_⟩
    obtain ⟨c, hc'⟩ := ParamCase.ex_some h₀
    show ((A₀.ctrl v).isSome && decide (dL.link (.port v i) = some (.name z))) = true
    rw [hc', decide_eq_true hl]
    rfl
  cases e : ownerPt P dL A₀ z with
  | none => rw [e] at hsome; exact nomatch hsome
  | some p =>
      obtain ⟨-, hp⟩ := ownerPt_spec e
      have := uniq z _ _ hp hl
      cases this
      rfl

/-- No owner for a name not owned. -/
theorem ownerPt_none {z : Nat} (h : owned P dL A₀ z = false) : ownerPt P dL A₀ z = none := by
  cases e : ownerPt P dL A₀ z with
  | none => rfl
  | some p =>
      exfalso
      obtain ⟨h₀, hl⟩ := ownerPt_spec e
      have hpm := List.mem_of_find?_eq_some e
      unfold ports at hpm
      rw [List.mem_flatMap] at hpm
      obtain ⟨v, hv, hpv⟩ := hpm
      rw [List.mem_map] at hpv
      obtain ⟨i, hi, rfl⟩ := hpv
      unfold owned at h
      rw [List.any_eq_false] at h
      refine h v hv ?_
      obtain ⟨c, hc⟩ := ParamCase.ex_some h₀
      show ((A₀.ctrl v).isSome && _) = true
      rw [hc]
      show (true && _) = true
      rw [Bool.true_and, List.any_eq_true]
      exact ⟨i, hi, decide_eq_true hl⟩

end Owner


/-! ## A relative bound for the replayed square -/

section Bound

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)}

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q) {M : Face} {C₀ : BigH S I M}
  {C₁ : BigH S (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩) M} {C : BigH S M K}
include h

/-- **The top of a relative bound is empty**: its support lies in `L`'s
    (nodes only) and in `D₁`'s (`a₁`'s edges only). -/
theorem C_empty (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) (v : Nat) :
    C.big.L.supp v = false := by
  cases hv : C.big.L.supp v with
  | false => rfl
  | true =>
      exfalso
      have hL : L.big.L.supp v = true := Big.supp_comp_of_left c₀ hv
      have hD : h.D₁.big.L.supp v = true := Big.supp_comp_of_left c₁ hv
      change ((D₀.big.L.ctrl v).isSome || a₁.big.L.edge v) = true at hD
      rw [h.D₀_none] at hD
      replace hD : a₁.big.L.edge v = true := hD
      exact h.hLa₁.1 v ⟨(show ((a₁.big.L.ctrl v).isSome || a₁.big.L.edge v) = true by
        rw [hD, Bool.or_true]), hL⟩

theorem C_ctrl (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) (v : Nat) :
    C.big.P.ctrl v = none := by
  have := h.C_empty c₀ c₁ v
  rw [C.big.ctrl_eq]
  change ((C.big.L.ctrl v).isSome || C.big.L.edge v) = false at this
  cases e : C.big.L.ctrl v with
  | none => rfl
  | some c => rw [e] at this; exact nomatch this

/-- `C₀` has the nodes of `L`. -/
theorem C₀_ctrl (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) (v : Nat) :
    C₀.big.P.ctrl v = L.big.P.ctrl v := by
  have e : L.big.P.ctrl v = PlG.compCtrl C.big.P C₀.big.P v :=
    congrArg (fun P => PlG.ctrl P v) (congrArg Big.P c₀.2)
  rw [e]
  cases hc : C₀.big.P.ctrl v with
  | some c => rw [PlG.compCtrl_of_some _ _ hc]
  | none => rw [PlG.compCtrl_of_none _ _ hc, h.C_ctrl c₀ c₁ v]

/-- `C₀` has no edges, `L` being open. -/
theorem C₀_edge (c₀ : (BIGH S).Comp C C₀ L) (e : Nat) : C₀.big.L.edge e = false := by
  have := Big.edge_of_comp c₀ e
  rw [h.L_open e] at this
  exact (bor_false this.symm).1

/-- `C₁` has no nodes. -/
theorem C₁_ctrl (c₁ : (BIGH S).Comp C C₁ h.D₁) (v : Nat) : C₁.big.P.ctrl v = none := by
  have e : h.D₁.big.P.ctrl v = PlG.compCtrl C.big.P C₁.big.P v :=
    congrArg (fun P => PlG.ctrl P v) (congrArg Big.P c₁.2)
  rw [h.D₁_ctrl] at e
  cases hc : C₁.big.P.ctrl v with
  | none => rfl
  | some c => rw [PlG.compCtrl_of_some _ _ hc] at e; exact nomatch e

/-- An edge of `C₁` is an edge of `a₁`. -/
theorem C₁_edge (c₁ : (BIGH S).Comp C C₁ h.D₁) {e : Nat} (he : C₁.big.L.edge e = true) :
    a₁.big.L.edge e = true := by
  have := Big.edge_of_comp c₁ e
  change a₁.big.L.edge e = _ at this
  rw [this, he]
  rfl

/-- `C₀` puts its site where `L` does, when that is a node: `C` has no
    nodes. -/
theorem C₀_site (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) {s : Fin I.width}
    {u : Nat} (hs : L.big.P.prnt (.inl s) = .inl u) : C₀.big.P.prnt (.inl s) = .inl u := by
  have e : L.big.P.prnt (.inl s) = PlG.lift C.big.P (C₀.big.P.prnt (.inl s)) :=
    congrArg (fun P => PlG.prnt P (.inl s)) (congrArg Big.P c₀.2)
  rw [hs] at e
  cases hp : C₀.big.P.prnt (.inl s) with
  | inl u' =>
      rw [hp] at e
      have e' : (Sum.inl u : Nat ⊕ Fin K.width) = Sum.inl u' := e
      rw [Sum.inl.inj e']
  | inr κ =>
      rw [hp] at e
      have hCu : C.big.P.ctrl u ≠ none :=
        C.big.P.closed (.inl κ) u (fun _ e => nomatch e) e.symm
      exact absurd (h.C_ctrl c₀ c₁ u) hCu

/-- **A name of `R` or of `d` off `a₀` is a name for `C₁`**: `C ∘ C₁ = D₁`
    sends it to a name. -/
theorem C₁_frame (c₁ : (BIGH S).Comp C C₁ h.D₁) {z : Nat} (hz : frameB ρ X d a₀ z = true) :
    ∃ y, C₁.big.L.link (.name z) = some (.name y) := by
  obtain ⟨y', hy'⟩ := h.frame hz
  have e : h.D₁.big.L.link (.name z) = (C₁.big.L.link (.name z)).bind (LiG.liftL C.big.L) :=
    congrArg (fun L' => LiG.link L' (.name z)) (congrArg Big.L c₁.2)
  change D1link ρ X d a₀ a₁ L D₀ (.name z) = _ at e
  rw [D1link_frame hz, hy'] at e
  cases hl : C₁.big.L.link (.name z) with
  | none => rw [hl] at e; exact nomatch e
  | some l =>
      rw [hl] at e
      cases l with
      | name y => exact ⟨y, rfl⟩
      | edge e' => exact nomatch e

end Data

end Bound


/-! ## `D₀` on the names of `a₀`'s ports -/

section Owned

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)}

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- The edges of `D₀` are `a₀`'s: `x₀`'s edges, `L` and `r₀` being open. -/
theorem D₀_edge (e : Nat) : D₀.big.L.edge e = a₀.big.L.edge e := by
  have e₁ := Big.edge_of_comp h.hLa₀ e
  have e₂ := Big.edge_of_comp h.hDr e
  rw [h.L_open e, Bool.or_false] at e₁
  rw [h.r₀_open e, Bool.false_or] at e₂
  exact e₂.symm.trans e₁

omit h in
/-- An owned name has its owner. -/
theorem owned_exists {z : Nat} (ho : owned d.big.P d.big.L a₀.big.P z = true) :
    ∃ v i, a₀.big.P.ctrl v ≠ none ∧ d.big.L.link (.port v i) = some (.name z) := by
  unfold owned at ho
  rw [List.any_eq_true] at ho
  obtain ⟨v, -, hv⟩ := ho
  rw [Bool.and_eq_true] at hv
  obtain ⟨h₀, hi⟩ := hv
  rw [List.any_eq_true] at hi
  obtain ⟨i, -, hl⟩ := hi
  refine ⟨v, i, fun e => ?_, of_decide_eq_true hl⟩
  rw [e] at h₀
  exact nomatch h₀

/-- **`D₀` sends the name of a port of `a₀` where `L ∘ a₀` links that port.** -/
theorem D₀_owned {v i z : Nat} (h₀ : a₀.big.P.ctrl v ≠ none)
    (hl : d.big.L.link (.port v i) = some (.name z)) :
    D₀.big.L.link (.name z) = (a₀.big.L.link (.port v i)).bind (LiG.liftL L.big.L) := by
  obtain ⟨c, hc⟩ := ParamCase.ex_some h₀
  have hcd := h.shape.ctrl_d h.hLa₀ h.hDr hc
  have hcr := h.shape.r_ctrl_d hcd
  have hY : (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z = true := d.big.L.cod_name _ _ hl
  have hr : r₀.big.L.link (.port v i) = some (.name z) := by
    rw [congrArg Big.L h.hr.2]
    show LiG.compLink _ _ (.port v i) = _
    rw [LiG.compLink_port_of_some _ _ (show d.big.L.ctrl v = some c by rw [← d.big.ctrl_eq]; exact hcd),
      hl]
    exact PRule.redexX_link_name ρ X hX hY
  have e₁ : x₀.big.L.link (.port v i) = (a₀.big.L.link (.port v i)).bind (LiG.liftL L.big.L) := by
    rw [congrArg Big.L h.hLa₀.2]
    exact LiG.compLink_port_of_some _ _ (by rw [← a₀.big.ctrl_eq]; exact hc) i
  have e₂ : x₀.big.L.link (.port v i) = D₀.big.L.link (.name z) := by
    rw [congrArg Big.L h.hDr.2]
    show LiG.compLink _ _ (.port v i) = _
    rw [LiG.compLink_port_of_some _ _ (by rw [← r₀.big.ctrl_eq]; exact hcr), hr]
    rfl
  exact e₂.symm.trans e₁

omit h in
/-- A name of `J ⊗ ⟨0, X⟩` that `D₁` does not read as `D₀` is owned by `a₀`. -/
theorem owned_of_not_frame {z : Nat} (hz : (ρ.J.names.union X).mem z = true)
    (hf : frameB ρ X d a₀ z = false) : owned d.big.P d.big.L a₀.big.P z = true := by
  unfold frameB at hf
  rw [Bool.or_eq_false_iff] at hf
  obtain ⟨hJ, hY⟩ := hf
  change (ρ.J.names.mem z || X.mem z) = true at hz
  rw [hJ, Bool.false_or] at hz
  change (X.mem z && !owned d.big.P d.big.L a₀.big.P z) = false at hY
  rw [hz, Bool.true_and] at hY
  cases e : owned d.big.P d.big.L a₀.big.P z with
  | true => rfl
  | false => rw [e] at hY; exact nomatch hY

end Data

end Owned


/-! ## The relative bound for `a₀`: `C₁⁰` -/

section Back

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)} {M : Face} {C₀ : BigH S I M}
  {C₁ : BigH S (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩) M} {C : BigH S M K}

variable (ρ X d a₀ a₁ C₀ C₁) in
/-- **The links of `C₁⁰`**: a name of `R` or of `d` off `a₀` as `C₁` links
    it; the name of a port of `a₀` where `C₀ ∘ a₀` links that port. -/
def C10link : Pt → Option Lk
  | .name z => if frameB ρ X d a₀ z = true then C₁.big.L.link (.name z)
      else match ownerPt d.big.P d.big.L a₀.big.P z with
        | some p => (a₀.big.L.link (.port p.1 p.2)).bind (LiG.liftL C₀.big.L)
        | none => none
  | .port v i => C₁.big.L.link (.port v i)

theorem C10link_frame {z : Nat} (hz : frameB ρ X d a₀ z = true) :
    C10link ρ X d a₀ a₁ C₀ C₁ (.name z) = C₁.big.L.link (.name z) := by
  show (if frameB ρ X d a₀ z = true then _ else _) = _
  rw [if_pos hz]

theorem C10link_owner {z : Nat} {p : Nat × Nat} (hz : frameB ρ X d a₀ z = false)
    (hp : ownerPt d.big.P d.big.L a₀.big.P z = some p) :
    C10link ρ X d a₀ a₁ C₀ C₁ (.name z) = (a₀.big.L.link (.port p.1 p.2)).bind (LiG.liftL C₀.big.L) := by
  show (if frameB ρ X d a₀ z = true then _ else _) = _
  rw [if_neg (by rw [hz]; exact fun e => nomatch e)]
  show (match ownerPt d.big.P d.big.L a₀.big.P z with | some p => _ | none => _) = _
  rw [hp]

theorem C10link_none {z : Nat} (hz : frameB ρ X d a₀ z = false)
    (hp : ownerPt d.big.P d.big.L a₀.big.P z = none) :
    C10link ρ X d a₀ a₁ C₀ C₁ (.name z) = none := by
  show (if frameB ρ X d a₀ z = true then _ else _) = _
  rw [if_neg (by rw [hz]; exact fun e => nomatch e)]
  show (match ownerPt d.big.P d.big.L a₀.big.P z with | some p => _ | none => _) = _
  rw [hp]

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- The owner of a name owned by `a₀` is found. -/
theorem ownerPt_eq {v i z : Nat} (h₀ : a₀.big.P.ctrl v ≠ none)
    (hl : d.big.L.link (.port v i) = some (.name z)) :
    ownerPt d.big.P d.big.L a₀.big.P z = some (v, i) :=
  ownerPt_of d.big.ctrl_eq h.nhyp.uniq h.nhyp.a₀ h₀ hl

/-- A name of `d` owned by `a₀` is not read as `D₀` by `D₁`. -/
theorem frameB_owned {v i z : Nat} (h₀ : a₀.big.P.ctrl v ≠ none)
    (hl : d.big.L.link (.port v i) = some (.name z)) : frameB ρ X d a₀ z = false := by
  have hY : (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z = true := d.big.L.cod_name _ _ hl
  have hJ : ρ.J.names.mem z = false := by
    cases e : ρ.J.names.mem z with
    | false => rfl
    | true => exact (hX z ⟨e, hY⟩).elim
  unfold frameB
  rw [hJ, owned_of h.nhyp h₀ hl]
  cases (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z <;> rfl

/-- A port of `a₀` with a link is a port of `d` linked to a name. -/
theorem d_link_of_a₀ {v i : Nat} {c : Ctrl} (hc : a₀.big.P.ctrl v = some c) (hi : i < S.ar c) :
    ∃ z, d.big.L.link (.port v i) = some (.name z) := by
  have hcd := h.shape.ctrl_d h.hLa₀ h.hDr hc
  have hd : (d.big.L.link (.port v i)).isSome = true := by
    rw [d.big.L.dom_port]; unfold portB; rw [← d.big.ctrl_eq, hcd]; exact decide_eq_true hi
  cases e : d.big.L.link (.port v i) with
  | none => rw [e] at hd; exact nomatch hd
  | some l =>
      cases l with
      | name z => exact ⟨z, rfl⟩
      | edge e' =>
          have := d.big.L.cod_edge _ _ e
          rw [h.disc.1 e'] at this
          exact nomatch this

/-- **The link graph of `C₁⁰`**, for a relative bound `(C₀, C₁, C)` for
    `(a₁, r₁)`. -/
def C10L (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) :
    LiG S (ρ.J.names.union X) M.names where
  ctrl := C₁.big.L.ctrl
  edge := a₀.big.L.edge
  link := C10link ρ X d a₀ a₁ C₀ C₁
  bound := tightB (fun v => (C₁.big.L.ctrl v).isSome || a₀.big.L.edge v)
    (C₁.big.L.bound + a₀.big.L.bound)
  bound_spec := tightB_spec _ _ (fun v hv => by
    have h1 := C₁.big.L.bound_spec v (by omega)
    have h2 := a₀.big.L.bound_spec v (by omega)
    rw [(bor_false h1).1, (bor_false h2).2]; rfl)
  bound_tight := tightB_tight _ _
  node_edge := fun v hv => absurd (by rw [← C₁.big.ctrl_eq]; exact h.C₁_ctrl c₁ v) hv
  dom_name := fun z => by
    cases hf : frameB ρ X d a₀ z with
    | true =>
        rw [C10link_frame hf, C₁.big.L.dom_name]
        unfold frameB at hf
        show (ρ.J.names.mem z || nameTest _ _ _ _ _ _ z) = (ρ.J.names.mem z || X.mem z)
        cases hJ : ρ.J.names.mem z with
        | true => rfl
        | false =>
            rw [hJ, Bool.false_or, Bool.and_eq_true] at hf
            rw [Bool.false_or, Bool.false_or]
            unfold nameTest
            rw [hf.1, hf.2, Bool.true_and, Bool.true_or]
            exact hf.1.symm
    | false =>
        cases ho : ownerPt d.big.P d.big.L a₀.big.P z with
        | some p =>
            obtain ⟨h₀, hl⟩ := ownerPt_spec ho
            obtain ⟨c, hc⟩ := ParamCase.ex_some h₀
            rw [C10link_owner hf ho]
            have hY : (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z = true :=
              d.big.L.cod_name _ _ hl
            have hX' : X.mem z = true := hY
            show _ = (ρ.J.names.mem z || X.mem z)
            rw [hX', Bool.or_true]
            -- the port is a port of `a₀`, linked
            have hd : (d.big.L.link (.port p.1 p.2)).isSome = true := by rw [hl]; rfl
            rw [d.big.L.dom_port] at hd
            unfold portB at hd
            rw [← d.big.ctrl_eq, h.shape.ctrl_d h.hLa₀ h.hDr hc] at hd
            have ha : (a₀.big.L.link (.port p.1 p.2)).isSome = true := by
              rw [a₀.big.L.dom_port]; unfold portB; rw [← a₀.big.ctrl_eq, hc]; exact hd
            cases e : a₀.big.L.link (.port p.1 p.2) with
            | none => rw [e] at ha; exact nomatch ha
            | some l =>
                cases l with
                | edge e' => rfl
                | name y =>
                    show (C₀.big.L.link (.name y)).isSome = true
                    rw [C₀.big.L.dom_name]
                    exact a₀.big.L.cod_name _ _ e
        | none =>
            rw [C10link_none hf ho]
            show false = (ρ.J.names.mem z || X.mem z)
            cases hz : (ρ.J.names.mem z || X.mem z) with
            | false => rfl
            | true =>
                obtain ⟨v, i, h₀, hl⟩ := owned_exists (owned_of_not_frame hz hf)
                rw [h.ownerPt_eq h₀ hl] at ho
                exact nomatch ho
  dom_port := fun v i => C₁.big.L.dom_port v i
  cod_edge := fun p e hp => by
    cases p with
    | port v i =>
        exfalso
        have := C₁.big.L.dom_port v i
        change C₁.big.L.link (.port v i) = _ at hp
        rw [hp] at this
        unfold portB at this
        rw [← C₁.big.ctrl_eq, h.C₁_ctrl c₁ v] at this
        exact nomatch this
    | name z =>
        cases hf : frameB ρ X d a₀ z with
        | true =>
            change C10link ρ X d a₀ a₁ C₀ C₁ (.name z) = _ at hp
            rw [C10link_frame hf] at hp
            obtain ⟨y, hy⟩ := h.C₁_frame c₁ hf
            rw [hy] at hp
            exact nomatch hp
        | false =>
            change C10link ρ X d a₀ a₁ C₀ C₁ (.name z) = _ at hp
            cases ho : ownerPt d.big.P d.big.L a₀.big.P z with
            | none => rw [C10link_none hf ho] at hp; exact nomatch hp
            | some p =>
                rw [C10link_owner hf ho] at hp
                cases ha : a₀.big.L.link (.port p.1 p.2) with
                | none => rw [ha] at hp; exact nomatch hp
                | some l =>
                    rw [ha] at hp
                    cases l with
                    | edge e' => cases hp; exact a₀.big.L.cod_edge _ _ ha
                    | name y =>
                        have := C₀.big.L.cod_edge _ _ hp
                        rw [h.C₀_edge c₀ e] at this
                        exact nomatch this
  cod_name := fun p y hp => by
    cases p with
    | port v i => exact C₁.big.L.cod_name _ _ hp
    | name z =>
        change C10link ρ X d a₀ a₁ C₀ C₁ (.name z) = _ at hp
        cases hf : frameB ρ X d a₀ z with
        | true => rw [C10link_frame hf] at hp; exact C₁.big.L.cod_name _ _ hp
        | false =>
            cases ho : ownerPt d.big.P d.big.L a₀.big.P z with
            | none => rw [C10link_none hf ho] at hp; exact nomatch hp
            | some p =>
                rw [C10link_owner hf ho] at hp
                cases e : a₀.big.L.link (.port p.1 p.2) with
                | none => rw [e] at hp; exact nomatch hp
                | some l =>
                    rw [e] at hp
                    cases l with
                    | edge e' => exact nomatch hp
                    | name y' => exact C₀.big.L.cod_name _ _ hp

/-- **`C₁back : J ⊗ ⟨0, X⟩ → M`** (`C₁⁰` in the notes): `C₁`'s place graph,
    `a₀`'s links put back. -/
def C₁back (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) :
    BigH S (Face.tensor ρ.J ⟨0, X⟩) M :=
  ⟨⟨C₁.big.P, h.C10L c₀ c₁, C₁.big.ctrl_eq⟩, C₁.hard⟩

end Data

end Back


/-! ## The transfer -/

section Transfer

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)} {M : Face} {C₀ : BigH S I M}
  {C₁ : BigH S (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩) M} {C : BigH S M K}

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- `C` has no nodes, as a link graph. -/
theorem C_none (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) (v : Nat) :
    C.big.L.ctrl v = none := by rw [← C.big.ctrl_eq]; exact h.C_ctrl c₀ c₁ v

/-- `C` has no edges. -/
theorem C_edge (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) (e : Nat) :
    C.big.L.edge e = false := by
  have := h.C_empty c₀ c₁ e
  exact (bor_false this).2

omit h in
/-- `C₀` links an inner name, read through `C`, as `L` does. -/
theorem L_name (c₀ : (BIGH S).Comp C C₀ L) (i : Nat) :
    L.big.L.link (.name i) = (C₀.big.L.link (.name i)).bind (LiG.liftL C.big.L) :=
  congrArg (fun L' => LiG.link L' (.name i)) (congrArg Big.L c₀.2)

/-- **`C ∘ C₁back = D₀`**: on a name of `R` or of `d` off `a₀`, as
    `C ∘ C₁ = D₁` and `D₁` reads it as `D₀`; on the name of a port of `a₀`,
    as `C ∘ C₀ ∘ a₀ = L ∘ a₀` links that port. -/
theorem back_D₀ (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) :
    (BIGH S).Comp C (h.C₁back c₀ c₁) D₀ := by
  have hd : (h.C₁back c₀ c₁).big.L.Disjoint C.big.L := fun v ⟨_, h2⟩ => by
    rw [h.C_empty c₀ c₁ v] at h2; exact nomatch h2
  refine ⟨hd, ?_⟩
  have hP : D₀.big.P = (C.big.comp (h.C₁back c₀ c₁).big hd).P := by
    have e := congrArg Big.P c₁.2
    exact e
  refine Big.ext hP (LiG.ext ?_ ?_ ?_)
  · exact D₀.big.ctrl_eq.symm.trans ((congrArg PlG.ctrl hP).trans (Big.ctrl_eq _))
  · funext e
    show D₀.big.L.edge e = (a₀.big.L.edge e || C.big.L.edge e)
    rw [h.D₀_edge, h.C_edge c₀ c₁, Bool.or_false]
  · funext p
    cases p with
    | port v i =>
        show D₀.big.L.link (.port v i) = LiG.compLink C.big.L (h.C10L c₀ c₁) (.port v i)
        rw [LiG.compLink_port_of_none _ _ (show (h.C10L c₀ c₁).ctrl v = none by
              show C₁.big.L.ctrl v = none
              rw [← C₁.big.ctrl_eq]; exact h.C₁_ctrl c₁ v),
          D₀.big.L.link_port_none (h.D₀_none v) i, C.big.L.link_port_none (h.C_none c₀ c₁ v) i]
    | name z =>
        show D₀.big.L.link (.name z) = (C10link ρ X d a₀ a₁ C₀ C₁ (.name z)).bind (LiG.liftL C.big.L)
        cases hf : frameB ρ X d a₀ z with
        | true =>
            rw [C10link_frame hf]
            have e : h.D₁.big.L.link (.name z) =
                (C₁.big.L.link (.name z)).bind (LiG.liftL C.big.L) :=
              congrArg (fun L' => LiG.link L' (.name z)) (congrArg Big.L c₁.2)
            change D1link ρ X d a₀ a₁ L D₀ (.name z) = _ at e
            rw [D1link_frame hf] at e
            exact e
        | false =>
            cases ho : ownerPt d.big.P d.big.L a₀.big.P z with
            | some p =>
                obtain ⟨h₀, hl⟩ := ownerPt_spec ho
                rw [C10link_owner hf ho, h.D₀_owned h₀ hl]
                cases e : a₀.big.L.link (.port p.1 p.2) with
                | none => rfl
                | some l =>
                    cases l with
                    | edge e' => rfl
                    | name i => exact L_name c₀ i
            | none =>
                rw [C10link_none hf ho]
                cases hz : (Face.tensor ρ.J ⟨0, X⟩).names.mem z with
                | true =>
                    obtain ⟨v, i, h₀, hl⟩ := owned_exists (owned_of_not_frame hz hf)
                    rw [h.ownerPt_eq h₀ hl] at ho
                    exact nomatch ho
                | false =>
                    have := D₀.big.L.dom_name z
                    rw [hz] at this
                    cases e : D₀.big.L.link (.name z) with
                    | none => rfl
                    | some l => rw [e] at this; exact nomatch this

end Data


namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- A port of `a₀` is linked in `r₀` to its name in `d`. -/
theorem r₀_link_a₀ {v i z : Nat} {c : Ctrl} (hc : a₀.big.P.ctrl v = some c)
    (hl : d.big.L.link (.port v i) = some (.name z)) :
    r₀.big.L.link (.port v i) = some (.name z) := by
  have hcd := h.shape.ctrl_d h.hLa₀ h.hDr hc
  have hY : (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z = true := d.big.L.cod_name _ _ hl
  rw [congrArg Big.L h.hr.2]
  show LiG.compLink _ _ (.port v i) = _
  rw [LiG.compLink_port_of_some _ _ (show d.big.L.ctrl v = some c by rw [← d.big.ctrl_eq]; exact hcd),
    hl]
  exact PRule.redexX_link_name ρ X hX hY

/-- **`C₁back ∘ r₀ = C₀ ∘ a₀`**: `(C₀, C₁back)` is a bound for `(a₀, r₀)`.
    Off `a₀` the two sides agree because `C₀ ∘ a₁ = C₁ ∘ r₁` and `r₁` is
    `r₀` there; on `a₀`, `C₁back` puts back `a₀`'s links. -/
theorem back_bound (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁)
    {w w₀ : BigH S Face.origin M} (hw₀ : (BIGH S).Comp C₀ a₁ w) (hw₁ : (BIGH S).Comp C₁ h.r₁ w)
    (hv₀ : (BIGH S).Comp C₀ a₀ w₀) : (BIGH S).Comp (h.C₁back c₀ c₁) r₀ w₀ := by
  have hd : r₀.big.L.Disjoint (h.C₁back c₀ c₁).big.L := fun v ⟨h1, h2⟩ => by
    change ((C₁.big.L.ctrl v).isSome || a₀.big.L.edge v) = true at h2
    rw [← C₁.big.ctrl_eq, h.C₁_ctrl c₁ v] at h2
    replace h2 : a₀.big.L.edge v = true := h2
    change ((r₀.big.L.ctrl v).isSome || r₀.big.L.edge v) = true at h1
    rw [h.r₀_open v, Bool.or_false] at h1
    have hrv : r₀.big.P.ctrl v ≠ none := by
      rw [r₀.big.ctrl_eq]; intro e; rw [e] at h1; exact nomatch h1
    cases h₀ : a₀.big.P.ctrl v with
    | some c =>
        have := a₀.big.L.node_edge v (by rw [← a₀.big.ctrl_eq, h₀]; exact fun e => nomatch e)
        rw [this] at h2
        exact nomatch h2
    | none =>
        have hL := h.L_of_x₀ (h.x₀_of_r₀ hrv) h₀
        exact h.hLa₀.1 v ⟨(show ((a₀.big.L.ctrl v).isSome || a₀.big.L.edge v) = true by
          rw [h2, Bool.or_true]), (show ((L.big.L.ctrl v).isSome || L.big.L.edge v) = true by
            rw [← L.big.ctrl_eq]
            cases e : L.big.P.ctrl v with
            | none => exact absurd e hL
            | some c => rfl)⟩
  refine ⟨hd, ?_⟩
  -- the readings of `w`
  have wP₀ : w.big.P = C₀.big.P.comp a₁.big.P (Big.disjointP hw₀.1) := congrArg Big.P hw₀.2
  have wP₁ : w.big.P = C₁.big.P.comp h.r₁.big.P (Big.disjointP hw₁.1) := congrArg Big.P hw₁.2
  have wL₀ : w.big.L = C₀.big.L.comp a₁.big.L hw₀.1 := congrArg Big.L hw₀.2
  have wL₁ : w.big.L = C₁.big.L.comp h.r₁.big.L hw₁.1 := congrArg Big.L hw₁.2
  -- `L`'s nodes are not `a₁`'s
  have h₁L : ∀ {v : Nat}, L.big.P.ctrl v ≠ none → a₁.big.P.ctrl v = none := fun {v} hL => by
    cases e : a₁.big.P.ctrl v with
    | none => rfl
    | some c => exact (h.a₁_off_L (by rw [e]; exact fun e => nomatch e) hL).elim
  have hcP : w₀.big.P.ctrl = (((h.C₁back c₀ c₁).big).comp r₀.big hd).P.ctrl := by
    funext v
    rw [congrArg Big.P hv₀.2]
    show PlG.compCtrl C₀.big.P a₀.big.P v = PlG.compCtrl (h.C₁back c₀ c₁).big.P r₀.big.P v
    cases h₀ : a₀.big.P.ctrl v with
    | some c =>
        rw [PlG.compCtrl_of_some _ _ h₀,
          PlG.compCtrl_of_some _ _ (h.shape.r_ctrl_d (h.shape.ctrl_d h.hLa₀ h.hDr h₀))]
    | none =>
        rw [PlG.compCtrl_of_none _ _ h₀, h.C₀_ctrl c₀ c₁ v, h.L_ctrl_off h₀]
        cases hr : r₀.big.P.ctrl v with
        | some c => rw [PlG.compCtrl_of_some _ _ hr]
        | none =>
            rw [PlG.compCtrl_of_none _ _ hr]
            exact (h.C₁_ctrl c₁ v).symm
  refine Big.ext (PlG.ext hcP ?_) (LiG.ext ?_ ?_ ?_)
  · funext w'
    cases w' with
    | inl s => exact s.elim0
    | inr v =>
        rw [congrArg Big.P hv₀.2]
        show PlG.compPrnt C₀.big.P a₀.big.P (.inr v) =
          PlG.compPrnt (h.C₁back c₀ c₁).big.P r₀.big.P (.inr v)
        cases h₀ : a₀.big.P.ctrl v with
        | some c =>
            have hcd := h.shape.ctrl_d h.hLa₀ h.hDr h₀
            rw [PlG.compPrnt_of_some _ _ h₀, PlG.compPrnt_of_some _ _ (h.shape.r_ctrl_d hcd)]
            have hav : a₀.big.P.ctrl v ≠ none := by rw [h₀]; exact fun e => nomatch e
            cases ha : a₀.big.P.prnt (.inr v) with
            | inl u =>
                rw [h.shape.r_prnt_d hcd, h.shape.a_prnt_d h.hLa₀ h.hDr hav ha]
                rfl
            | inr k =>
                obtain ⟨n, hn, hLn⟩ := h.shape.r_prnt_top h.hLa₀ h.hDr hav ha
                rw [hn]
                exact h.C₀_site c₀ c₁ hLn
        | none =>
            rw [PlG.compPrnt_of_none _ _ h₀]
            cases hr : r₀.big.P.ctrl v with
            | some c =>
                rw [PlG.compPrnt_of_some _ _ hr]
                have hL : L.big.P.ctrl v ≠ none := by
                  rw [h.L_ctrl_off h₀, hr]; exact fun e => nomatch e
                have h₁ := h₁L hL
                have e₀ : w.big.P.prnt (.inr v) = C₀.big.P.prnt (.inr v) := by
                  rw [wP₀]; exact PlG.compPrnt_of_none _ _ h₁
                have e₁ : w.big.P.prnt (.inr v) =
                    PlG.lift (h.C₁back c₀ c₁).big.P (r₀.big.P.prnt (.inr v)) := by
                  rw [wP₁]
                  exact (PlG.compPrnt_of_some _ _ ((h.r₁_ctrl_off h₁ h₀).trans hr)).trans
                    (congrArg (PlG.lift C₁.big.P) (h.r₁_prnt_off h₁ h₀))
                exact e₀.symm.trans e₁
            | none =>
                rw [PlG.compPrnt_of_none _ _ hr, (h.C₁back c₀ c₁).big.P.junk v (h.C₁_ctrl c₁ v)]
                exact C₀.big.P.junk v ((h.C₀_ctrl c₀ c₁ v).trans ((h.L_ctrl_off h₀).trans hr))
  · exact w₀.big.ctrl_eq.symm.trans (hcP.trans (Big.ctrl_eq _))
  · funext e
    rw [congrArg Big.L hv₀.2]
    show (a₀.big.L.edge e || C₀.big.L.edge e) = (r₀.big.L.edge e || a₀.big.L.edge e)
    rw [h.C₀_edge c₀ e, h.r₀_open e, Bool.or_false, Bool.false_or]
  · funext p
    rw [congrArg Big.L hv₀.2]
    cases p with
    | name x =>
        show (a₀.big.L.link (.name x)).bind (LiG.liftL C₀.big.L) =
          (r₀.big.L.link (.name x)).bind (LiG.liftL (h.C₁back c₀ c₁).big.L)
        rw [ground_name a₀ x, ground_name r₀ x]
        rfl
    | port v i =>
        show LiG.compLink C₀.big.L a₀.big.L (.port v i) =
          LiG.compLink (h.C₁back c₀ c₁).big.L r₀.big.L (.port v i)
        cases h₀ : a₀.big.P.ctrl v with
        | some c =>
            have hcr := h.shape.r_ctrl_d (h.shape.ctrl_d h.hLa₀ h.hDr h₀)
            rw [LiG.compLink_port_of_some _ _ (by rw [← a₀.big.ctrl_eq]; exact h₀),
              LiG.compLink_port_of_some _ _ (by rw [← r₀.big.ctrl_eq]; exact hcr)]
            by_cases hi : i < S.ar c
            · obtain ⟨z, hl⟩ := h.d_link_of_a₀ h₀ hi
              have hav : a₀.big.P.ctrl v ≠ none := by rw [h₀]; exact fun e => nomatch e
              rw [h.r₀_link_a₀ h₀ hl]
              show _ = C10link ρ X d a₀ a₁ C₀ C₁ (.name z)
              rw [C10link_owner (h.frameB_owned hav hl) (h.ownerPt_eq hav hl)]
            · have ha : a₀.big.L.link (.port v i) = none := by
                have := a₀.big.L.dom_port v i
                unfold portB at this
                rw [← a₀.big.ctrl_eq, h₀] at this
                replace this : (a₀.big.L.link (.port v i)).isSome = decide (i < S.ar c) := this
                rw [decide_eq_false hi] at this
                cases e : a₀.big.L.link (.port v i) with
                | none => rfl
                | some l => rw [e] at this; exact nomatch this
              have hr : r₀.big.L.link (.port v i) = none := by
                have := r₀.big.L.dom_port v i
                unfold portB at this
                rw [← r₀.big.ctrl_eq, hcr] at this
                replace this : (r₀.big.L.link (.port v i)).isSome = decide (i < S.ar c) := this
                rw [decide_eq_false hi] at this
                cases e : r₀.big.L.link (.port v i) with
                | none => rfl
                | some l => rw [e] at this; exact nomatch this
              rw [ha, hr]
              rfl
        | none =>
            rw [LiG.compLink_port_of_none _ _ (by rw [← a₀.big.ctrl_eq]; exact h₀)]
            cases hr : r₀.big.P.ctrl v with
            | some c =>
                rw [LiG.compLink_port_of_some _ _ (by rw [← r₀.big.ctrl_eq]; exact hr)]
                have hL : L.big.P.ctrl v ≠ none := by
                  rw [h.L_ctrl_off h₀, hr]; exact fun e => nomatch e
                have h₁ := h₁L hL
                have e₀ : w.big.L.link (.port v i) = C₀.big.L.link (.port v i) := by
                  rw [wL₀]; exact LiG.compLink_port_of_none _ _ (by rw [← a₁.big.ctrl_eq]; exact h₁) i
                have e₁ : w.big.L.link (.port v i) =
                    (r₀.big.L.link (.port v i)).bind (LiG.liftL C₁.big.L) := by
                  rw [wL₁, ← h.r₁_link_off h₁ h₀]
                  exact LiG.compLink_port_of_some _ _
                    (by rw [← h.r₁.big.ctrl_eq]; exact (h.r₁_ctrl_off h₁ h₀).trans hr) i
                rw [← e₀, e₁]
                cases hl : r₀.big.L.link (.port v i) with
                | none => rfl
                | some l =>
                    cases l with
                    | edge e =>
                        have := r₀.big.L.cod_edge _ _ hl
                        rw [h.r₀_open e] at this
                        exact nomatch this
                    | name z =>
                        show C₁.big.L.link (.name z) = C10link ρ X d a₀ a₁ C₀ C₁ (.name z)
                        rw [C10link_frame (h.r₀_link_frame h₀ hl)]
            | none =>
                rw [LiG.compLink_port_of_none _ _ (by rw [← r₀.big.ctrl_eq]; exact hr)]
                have hC₀ : C₀.big.L.ctrl v = none := by
                  rw [← C₀.big.ctrl_eq, h.C₀_ctrl c₀ c₁ v, h.L_ctrl_off h₀, hr]
                show C₀.big.L.link (.port v i) = C₁.big.L.link (.port v i)
                rw [C₀.big.L.link_port_none hC₀ i,
                  C₁.big.L.link_port_none (by rw [← C₁.big.ctrl_eq]; exact h.C₁_ctrl c₁ v) i]

end Data


namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- **A mediator out of `L` is empty**: `j ∘ L = C₀`, and `C₀` has only
    `L`'s nodes and no edges. -/
theorem j_empty (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) {j : BigH S K M}
    (m₀ : (BIGH S).Comp j L C₀) (v : Nat) : j.big.L.supp v = false := by
  cases hv : j.big.L.supp v with
  | false => rfl
  | true =>
      exfalso
      have hC := Big.supp_comp_of_left m₀ hv
      change ((C₀.big.L.ctrl v).isSome || C₀.big.L.edge v) = true at hC
      rw [h.C₀_edge c₀ v, Bool.or_false, ← C₀.big.ctrl_eq, h.C₀_ctrl c₀ c₁ v] at hC
      refine m₀.1 v ⟨?_, hv⟩
      show ((L.big.L.ctrl v).isSome || _) = true
      rw [← L.big.ctrl_eq]
      cases e : L.big.P.ctrl v with
      | none => rw [e] at hC; exact nomatch hC
      | some c => rfl

theorem j_none (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) {j : BigH S K M}
    (m₀ : (BIGH S).Comp j L C₀) (v : Nat) : j.big.L.ctrl v = none := by
  have := h.j_empty c₀ c₁ m₀ v
  change ((j.big.L.ctrl v).isSome || j.big.L.edge v) = false at this
  cases e : j.big.L.ctrl v with
  | none => rfl
  | some c => rw [e] at this; exact nomatch this

theorem j_edge (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) {j : BigH S K M}
    (m₀ : (BIGH S).Comp j L C₀) (e : Nat) : j.big.L.edge e = false :=
  (bor_false (h.j_empty c₀ c₁ m₀ e)).2

/-- The edges of `C₁` are `a₁`'s. -/
theorem C₁_edge_eq (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) (e : Nat) :
    C₁.big.L.edge e = a₁.big.L.edge e := by
  have := Big.edge_of_comp c₁ e
  change a₁.big.L.edge e = (C₁.big.L.edge e || C.big.L.edge e) at this
  rw [h.C_edge c₀ c₁ e, Bool.or_false] at this
  exact this.symm

/-- The name of a port of `a₁` is linked by `C₁` where `C₀ ∘ a₁` links the
    port. -/
theorem C₁_new {w : BigH S Face.origin M} (hw₀ : (BIGH S).Comp C₀ a₁ w)
    (hw₁ : (BIGH S).Comp C₁ h.r₁ w) {v i : Nat} {c : Ctrl} (h₁ : a₁.big.P.ctrl v = some c)
    (hi : i < S.ar c) :
    C₁.big.L.link (.name (enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i)) =
      (a₁.big.L.link (.port v i)).bind (LiG.liftL C₀.big.L) := by
  have e₀ : w.big.L.link (.port v i) = (a₁.big.L.link (.port v i)).bind (LiG.liftL C₀.big.L) := by
    rw [congrArg Big.L hw₀.2]
    exact LiG.compLink_port_of_some _ _ (by rw [← a₁.big.ctrl_eq]; exact h₁) i
  have e₁ : w.big.L.link (.port v i) =
      C₁.big.L.link (.name (enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i)) := by
    rw [congrArg Big.L hw₁.2]
    show LiG.compLink _ _ (.port v i) = _
    rw [LiG.compLink_port_of_some _ _ (by rw [← h.r₁.big.ctrl_eq]; exact h.r₁_ctrl_new h₁),
      h.r₁_link_new h₁ hi]
    rfl
  exact e₁.symm.trans e₀

/-- **`a₀`'s mediator mediates for `a₁`**: `j ∘ D₀ = C₁back` and
    `j ∘ L = C₀` give `j ∘ D₁ = C₁`. -/
theorem med_D₁ (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁)
    {w : BigH S Face.origin M} (hw₀ : (BIGH S).Comp C₀ a₁ w) (hw₁ : (BIGH S).Comp C₁ h.r₁ w)
    {j : BigH S K M} (m₀ : (BIGH S).Comp j L C₀) (m₁ : (BIGH S).Comp j D₀ (h.C₁back c₀ c₁)) :
    (BIGH S).Comp j h.D₁ C₁ := by
  have hd : h.D₁.big.L.Disjoint j.big.L := fun v ⟨_, h2⟩ => by
    rw [h.j_empty c₀ c₁ m₀ v] at h2; exact nomatch h2
  refine ⟨hd, ?_⟩
  have hP : C₁.big.P = (j.big.comp h.D₁.big hd).P := by
    have e := congrArg Big.P m₁.2
    exact e
  refine Big.ext hP (LiG.ext ?_ ?_ ?_)
  · exact C₁.big.ctrl_eq.symm.trans ((congrArg PlG.ctrl hP).trans (Big.ctrl_eq _))
  · funext e
    show C₁.big.L.edge e = (a₁.big.L.edge e || j.big.L.edge e)
    rw [h.C₁_edge_eq c₀ c₁, h.j_edge c₀ c₁ m₀, Bool.or_false]
  · funext p
    cases p with
    | port v i =>
        show C₁.big.L.link (.port v i) = LiG.compLink j.big.L h.D1L (.port v i)
        rw [LiG.compLink_port_of_none _ _ (show h.D1L.ctrl v = none from h.D₀_none v),
          C₁.big.L.link_port_none (by rw [← C₁.big.ctrl_eq]; exact h.C₁_ctrl c₁ v) i,
          j.big.L.link_port_none (h.j_none c₀ c₁ m₀ v) i]
    | name z =>
        show C₁.big.L.link (.name z) = (D1link ρ X d a₀ a₁ L D₀ (.name z)).bind (LiG.liftL j.big.L)
        have hj₀ : ∀ y, (L.big.L.link (.name y)).bind (LiG.liftL j.big.L) = C₀.big.L.link (.name y) :=
          fun y => (congrArg (fun L' => LiG.link L' (.name y)) (congrArg Big.L m₀.2)).symm
        cases hf : frameB ρ X d a₀ z with
        | true =>
            rw [D1link_frame hf]
            have e : (h.C₁back c₀ c₁).big.L.link (.name z) =
                (D₀.big.L.link (.name z)).bind (LiG.liftL j.big.L) :=
              congrArg (fun L' => LiG.link L' (.name z)) (congrArg Big.L m₁.2)
            change C10link ρ X d a₀ a₁ C₀ C₁ (.name z) = _ at e
            rw [C10link_frame hf] at e
            exact e
        | false =>
            cases hn : newB ρ X a₁ z with
            | true =>
                rw [D1link_new hf hn]
                unfold newB isNew at hn
                rw [Bool.and_eq_true] at hn
                obtain ⟨hN, hn⟩ := hn
                cases hc : a₁.big.P.ctrl (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z) with
                | none => rw [hc] at hn; exact nomatch hn
                | some c =>
                    rw [hc] at hn
                    have hi := of_decide_eq_true hn
                    have ez := enc_dec (B := Data.B₁ a₁) (of_decide_eq_true hN)
                    have e := h.C₁_new hw₀ hw₁ hc hi
                    rw [ez] at e
                    rw [e]
                    cases hl : a₁.big.L.link (.port (decV (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)
                        (decI (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) z)) with
                    | none => rfl
                    | some l =>
                        cases l with
                        | edge e' => rfl
                        | name y => exact (hj₀ y).symm
            | false =>
                rw [D1link_none hf hn]
                have := C₁.big.L.dom_name z
                have hz : (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩).names.mem z = false := by
                  unfold frameB at hf
                  unfold newB at hn
                  show (ρ.J.names.mem z || nameTest _ _ _ _ _ _ z) = false
                  unfold nameTest
                  rw [Bool.or_eq_false_iff] at hf
                  rw [hf.1, hf.2, hn]
                  rfl
                rw [hz] at this
                cases e : C₁.big.L.link (.name z) with
                | none => rfl
                | some l => rw [e] at this; exact nomatch this

/-- **A mediator for `a₁` mediates for `a₀`**: `j' ∘ D₁ = C₁` and
    `j' ∘ L = C₀` give `j' ∘ D₀ = C₁back`. -/
theorem med_D₀ (c₀ : (BIGH S).Comp C C₀ L) (c₁ : (BIGH S).Comp C C₁ h.D₁) {j : BigH S K M}
    (m₀ : (BIGH S).Comp j L C₀) (m₁ : (BIGH S).Comp j h.D₁ C₁) :
    (BIGH S).Comp j D₀ (h.C₁back c₀ c₁) := by
  have hd : D₀.big.L.Disjoint j.big.L := fun v ⟨_, h2⟩ => by
    rw [h.j_empty c₀ c₁ m₀ v] at h2; exact nomatch h2
  refine ⟨hd, ?_⟩
  have hP : (h.C₁back c₀ c₁).big.P = (j.big.comp D₀.big hd).P := by
    have e := congrArg Big.P m₁.2
    exact e
  refine Big.ext hP (LiG.ext ?_ ?_ ?_)
  · exact (Big.ctrl_eq _).symm.trans ((congrArg PlG.ctrl hP).trans (Big.ctrl_eq _))
  · funext e
    show a₀.big.L.edge e = (D₀.big.L.edge e || j.big.L.edge e)
    rw [h.D₀_edge, h.j_edge c₀ c₁ m₀, Bool.or_false]
  · funext p
    cases p with
    | port v i =>
        show C₁.big.L.link (.port v i) = LiG.compLink j.big.L D₀.big.L (.port v i)
        rw [LiG.compLink_port_of_none _ _ (h.D₀_none v),
          C₁.big.L.link_port_none (by rw [← C₁.big.ctrl_eq]; exact h.C₁_ctrl c₁ v) i,
          j.big.L.link_port_none (h.j_none c₀ c₁ m₀ v) i]
    | name z =>
        show C10link ρ X d a₀ a₁ C₀ C₁ (.name z) = (D₀.big.L.link (.name z)).bind (LiG.liftL j.big.L)
        have hj₀ : ∀ y, (L.big.L.link (.name y)).bind (LiG.liftL j.big.L) = C₀.big.L.link (.name y) :=
          fun y => (congrArg (fun L' => LiG.link L' (.name y)) (congrArg Big.L m₀.2)).symm
        cases hf : frameB ρ X d a₀ z with
        | true =>
            rw [C10link_frame hf]
            have e : C₁.big.L.link (.name z) =
                (h.D₁.big.L.link (.name z)).bind (LiG.liftL j.big.L) :=
              congrArg (fun L' => LiG.link L' (.name z)) (congrArg Big.L m₁.2)
            change _ = (D1link ρ X d a₀ a₁ L D₀ (.name z)).bind _ at e
            rw [D1link_frame hf] at e
            exact e
        | false =>
            cases ho : ownerPt d.big.P d.big.L a₀.big.P z with
            | some p =>
                obtain ⟨h₀, hl⟩ := ownerPt_spec ho
                rw [C10link_owner hf ho, h.D₀_owned h₀ hl]
                cases e : a₀.big.L.link (.port p.1 p.2) with
                | none => rfl
                | some l =>
                    cases l with
                    | edge e' => rfl
                    | name y => exact (hj₀ y).symm
            | none =>
                rw [C10link_none hf ho]
                cases hz : (Face.tensor ρ.J ⟨0, X⟩).names.mem z with
                | true =>
                    obtain ⟨v, i, h₀, hl⟩ := owned_exists (owned_of_not_frame hz hf)
                    rw [h.ownerPt_eq h₀ hl] at ho
                    exact nomatch ho
                | false =>
                    have := D₀.big.L.dom_name z
                    rw [hz] at this
                    cases e : D₀.big.L.link (.name z) with
                    | none => rfl
                    | some l => rw [e] at this; exact nomatch this

/-- **The replayed square is an IPO** (TR-580 Thm 13.7, Case 3): `(L, D₁)`
    is an IPO for `(a₁, r₁)`, its IPO-ness transferred from `a₀`'s square. -/
theorem ipo₁ : (BIGH S).IsIPO a₁ h.r₁ L h.D₁ := by
  refine ⟨⟨x₁, h.hLa₁, h.comp_D₁⟩, ?_⟩
  rintro ⟨M', C₀', C₁', C', ⟨w, hw₀, hw₁⟩, c₀, c₁⟩
  -- the bound `(C₀, C₁back)` for `(a₀, r₀)`
  obtain ⟨w₀, hv₀⟩ : ∃ w₀, (BIGH S).Comp C₀' a₀ w₀ :=
    WRS.comp_of_disj (W := BIGHW S (fun _ _ => True) (fun _ _ _ => trivial)) fun v h1 h2 => by
      have h2' : C₀'.big.L.supp v = true := h1
      change ((C₀'.big.L.ctrl v).isSome || C₀'.big.L.edge v) = true at h2'
      rw [h.C₀_edge c₀ v, Bool.or_false, ← C₀'.big.ctrl_eq, h.C₀_ctrl c₀ c₁ v] at h2'
      refine h.hLa₀.1 v ⟨h2, ?_⟩
      show ((L.big.L.ctrl v).isSome || _) = true
      rw [← L.big.ctrl_eq]
      cases e : L.big.P.ctrl v with
      | none => rw [e] at h2'; exact nomatch h2'
      | some c => rfl
  obtain ⟨j, ⟨m₀, m₁, m₂⟩, hu⟩ := h.ipo.2 ⟨M', C₀', h.C₁back c₀ c₁, C',
    ⟨w₀, hv₀, h.back_bound c₀ c₁ hw₀ hw₁ hv₀⟩, c₀, h.back_D₀ c₀ c₁⟩
  refine ⟨j, ⟨m₀, h.med_D₁ c₀ c₁ hw₀ hw₁ m₀ m₁, m₂⟩, ?_⟩
  rintro j' ⟨n₀, n₁, n₂⟩
  exact hu j' ⟨n₀, h.med_D₀ c₀ c₁ n₀ n₁, n₂⟩

end Data

end Transfer

end Replay

end Bigraph.Concrete

