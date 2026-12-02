/-
  The residuals of a Case 3 transition and of its replay.

  Round 10, Part B, step B7: the one use of
  linearity. A residual of a transition by a ground rule of `ρ` with
  parameter `d` and wiring `D` (no nodes) is
      `W = D ∘ σ • ((R' ⊗ id_Y) ∘ τ • η̄(d))`.
  `Res` packages that shape; its readings say what `W` is, node by node,
  parent by parent, port by port and edge by edge. The readings hold for
  any rule. They serve both the residual of `a₀`'s transition and the
  residual of its replay by `a₁`.
-/
import Bigraph.Concrete.Cut
import Bigraph.Concrete.ParamIPO
import Bigraph.Concrete.BigBridge

set_option autoImplicit false

namespace Bigraph.Concrete

namespace PRule

variable {Ctrl : Type} {S : Sig Ctrl}
variable (ρ : PRule S) (X : NSet) (hX : ρ.J.names.Disjoint X)

/-- The nodes of `R' ⊗ id_X` are those of `R'`. -/
theorem reactumX_ctrl (v : Nat) : (ρ.reactumX X hX).big.P.ctrl v = ρ.R'.big.P.ctrl v := by
  show orCtrl ρ.R'.big.P.ctrl (Big.id (S := S) ⟨0, X⟩).P.ctrl v = _
  cases hc : ρ.R'.big.P.ctrl v with
  | none => rw [orCtrl_of_none hc]; rfl
  | some c => rw [orCtrl_of_some hc]

/-- A name of `X` is linked by `R' ⊗ id_X` to itself. -/
theorem reactumX_link_name {z : Nat} (hz : X.mem z = true) :
    (ρ.reactumX X hX).big.L.link (.name z) = some (.name z) :=
  (LiG.tensorLink_name_right _ _ rfl).trans (LiG.id_link_name X hz)

/-- A port of `R'` is linked by `R' ⊗ id_X` as in `R'`. -/
theorem reactumX_link_port {v : Nat} {c : Ctrl} (h : ρ.R'.big.L.ctrl v = some c) (i : Nat) :
    (ρ.reactumX X hX).big.L.link (.port v i) = ρ.R'.big.L.link (.port v i) :=
  LiG.tensorLink_port_of_some _ _ h i

/-- The edges of `R' ⊗ id_X` are `R'`'s. -/
theorem reactumX_edge (e : Nat) :
    (ρ.reactumX X hX).big.L.edge e = (ρ.R'.big.L.edge e || false) := rfl

end PRule

namespace Residual

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## The shape of a residual, and its readings -/

section Readings

variable {K : Face} {ρ : PRule S} {Y : NSet} {hY : ρ.J.names.Disjoint Y}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, Y⟩)}
  {D : BigH S (Face.tensor ρ.J ⟨0, Y⟩) K} {τ σ : Perm}
  {y : BigH S Face.origin (Face.tensor ρ.J ⟨0, Y⟩)} {W : BigH S Face.origin K}

variable (ρ Y hY d D τ σ y W) in
/-- **A residual** `W = D ∘ σ • y`, `y = (R' ⊗ id_Y) ∘ τ • η̄(d)`, for a
    discrete parameter `d` and a wiring `D` with no nodes. -/
structure Res : Prop where
  disc : d.big.Discrete
  hy : (BIGH S).Comp (ρ.reactumX Y hY) ((BigH.inst ρ.η d).tr τ) y
  hW : (BIGH S).Comp D (y.tr σ) W
  nodeless : ∀ v, D.big.P.ctrl v = none

namespace Res

variable (h : Res ρ Y hY d D τ σ y W)
include h

/-- The nodes of `W` are those of `σ • y`. -/
theorem W_ctrl (n : Nat) : W.big.P.ctrl n = y.big.P.ctrl (σ.g n) := by
  have e : W.big.P.ctrl n = PlG.compCtrl D.big.P (y.big.tr σ).P n :=
    congrArg (fun B : Big S _ _ => B.P.ctrl n) h.hW.2
  rw [e]
  cases hc : (y.big.tr σ).P.ctrl n with
  | some c => rw [PlG.compCtrl_of_some _ _ hc]; exact hc.symm
  | none => rw [PlG.compCtrl_of_none _ _ hc, h.nodeless n]; exact hc.symm

/-- The nodes of `y`: the copies of `τ • η̄(d)`, then `R'`'s. -/
theorem y_ctrl (m : Nat) :
    y.big.P.ctrl m = orCtrl (fun m => (BigH.inst ρ.η d).big.P.ctrl (τ.g m)) ρ.R'.big.P.ctrl m := by
  have e : y.big.P.ctrl m = PlG.compCtrl (ρ.reactumX Y hY).big.P ((BigH.inst ρ.η d).big.tr τ).P m :=
    congrArg (fun B : Big S _ _ => B.P.ctrl m) h.hy.2
  refine e.trans ?_
  cases hc : (BigH.inst ρ.η d).big.P.ctrl (τ.g m) with
  | some c =>
      exact (PlG.compCtrl_of_some _ _ (show ((BigH.inst ρ.η d).big.tr τ).P.ctrl m = some c from hc)).trans
        (orCtrl_of_some (c := fun m => (BigH.inst ρ.η d).big.P.ctrl (τ.g m)) hc).symm
  | none =>
      exact (PlG.compCtrl_of_none _ _ (show ((BigH.inst ρ.η d).big.tr τ).P.ctrl m = none from hc)).trans
        ((PRule.reactumX_ctrl ρ Y hY m).trans
          (orCtrl_of_none (c := fun m => (BigH.inst ρ.η d).big.P.ctrl (τ.g m)) hc).symm)

/-- **A copy is a node of `W`**, with its control. -/
theorem ctrl_inst {n : Nat} {c : Ctrl}
    (hc : (BigH.inst ρ.η d).big.P.ctrl (τ.g (σ.g n)) = some c) : W.big.P.ctrl n = some c := by
  rw [h.W_ctrl, h.y_ctrl]; exact orCtrl_of_some hc

/-- **Off the copies, the nodes of `W` are `R'`'s.** -/
theorem ctrl_R {n : Nat} (hc : (BigH.inst ρ.η d).big.P.ctrl (τ.g (σ.g n)) = none) :
    W.big.P.ctrl n = ρ.R'.big.P.ctrl (σ.g n) := by
  rw [h.W_ctrl, h.y_ctrl]; exact orCtrl_of_none hc

/-- The parents of `W`: `σ • y`'s, read through `D`. -/
theorem W_prnt {n : Nat} {c : Ctrl} (hn : y.big.P.ctrl (σ.g n) = some c) :
    W.big.P.prnt (.inr n) = PlG.lift D.big.P (PlG.rename σ (y.big.P.prnt (.inr (σ.g n)))) := by
  have e : W.big.P.prnt (.inr n) = PlG.compPrnt D.big.P (y.big.tr σ).P (.inr n) :=
    congrArg (fun B : Big S _ _ => B.P.prnt (.inr n)) h.hW.2
  rw [e, PlG.compPrnt_of_some _ _ (show (y.big.tr σ).P.ctrl n = some c from hn)]
  rfl

/-- **The parent of a copy in `W`.** -/
theorem prnt_inst {n : Nat} {c : Ctrl}
    (hc : (BigH.inst ρ.η d).big.P.ctrl (τ.g (σ.g n)) = some c) :
    W.big.P.prnt (.inr n) = PlG.lift D.big.P (PlG.rename σ (PlG.lift (ρ.reactumX Y hY).big.P
      (PlG.rename τ ((BigH.inst ρ.η d).big.P.prnt (.inr (τ.g (σ.g n))))))) := by
  have hy : y.big.P.ctrl (σ.g n) = some c := by rw [h.y_ctrl]; exact orCtrl_of_some hc
  rw [h.W_prnt hy]
  have e : y.big.P.prnt (.inr (σ.g n)) =
      PlG.compPrnt (ρ.reactumX Y hY).big.P ((BigH.inst ρ.η d).big.tr τ).P (.inr (σ.g n)) :=
    congrArg (fun B : Big S _ _ => B.P.prnt (.inr (σ.g n))) h.hy.2
  rw [e]
  exact congrArg (fun z => PlG.lift D.big.P (PlG.rename σ z))
    (PlG.compPrnt_of_some _ _ (show ((BigH.inst ρ.η d).big.tr τ).P.ctrl (σ.g n) = some c from hc))

/-- **The parent of a node of `R'` in `W`.** -/
theorem prnt_R {n : Nat} {c : Ctrl} (h₀ : (BigH.inst ρ.η d).big.P.ctrl (τ.g (σ.g n)) = none)
    (hc : ρ.R'.big.P.ctrl (σ.g n) = some c) :
    W.big.P.prnt (.inr n) =
      PlG.lift D.big.P (PlG.rename σ ((ρ.reactumX Y hY).big.P.prnt (.inr (σ.g n)))) := by
  have hy : y.big.P.ctrl (σ.g n) = some c := by
    rw [h.y_ctrl]; exact (orCtrl_of_none (c := fun m => (BigH.inst ρ.η d).big.P.ctrl (τ.g m)) h₀).trans hc
  rw [h.W_prnt hy]
  have e : y.big.P.prnt (.inr (σ.g n)) =
      PlG.compPrnt (ρ.reactumX Y hY).big.P ((BigH.inst ρ.η d).big.tr τ).P (.inr (σ.g n)) :=
    congrArg (fun B : Big S _ _ => B.P.prnt (.inr (σ.g n))) h.hy.2
  rw [e]
  exact congrArg (fun z => PlG.lift D.big.P (PlG.rename σ z))
    (PlG.compPrnt_of_none _ _ (show ((BigH.inst ρ.η d).big.tr τ).P.ctrl (σ.g n) = none from h₀))

/-- The links of `W`'s nodes: `σ • y`'s, read through `D`. -/
theorem W_link {n : Nat} {c : Ctrl} (hn : y.big.P.ctrl (σ.g n) = some c) (i : Nat) :
    W.big.L.link (.port n i) =
      (LiG.renameL σ (y.big.L.link (.port (σ.g n) i))).bind (LiG.liftL D.big.L) := by
  have e : W.big.L.link (.port n i) = LiG.compLink D.big.L (y.big.tr σ).L (.port n i) :=
    congrArg (fun B : Big S _ _ => B.L.link (.port n i)) h.hW.2
  rw [e, LiG.compLink_port_of_some _ _ (show (y.big.tr σ).L.ctrl n = some c by
    show y.big.L.ctrl (σ.g n) = some c
    rw [← y.big.ctrl_eq]; exact hn)]
  rfl

/-- **The ports of a copy are linked through `D` as in `d`.** -/
theorem link_inst {n : Nat} {i' : Fin ρ.m'} {w : Nat}
    (hk : Inst.keep d.big.P ρ.η (τ.g (σ.g n)) = some (i', w)) (i : Nat) :
    W.big.L.link (.port n i) = (d.big.L.link (.port w i)).bind (LiG.liftL D.big.L) := by
  have hc' : (BigH.inst ρ.η d).big.P.ctrl (τ.g (σ.g n)) = d.big.P.ctrl w :=
    Inst.instCtrl_of_keep d.big.P ρ.η hk
  have hw : d.big.P.ctrl w ≠ none := Inst.keep_node d.big.P ρ.η hk
  obtain ⟨c, hc⟩ := ParamCase.ex_some hw
  rw [hc] at hc'
  have hy : y.big.P.ctrl (σ.g n) = some c := by rw [h.y_ctrl]; exact orCtrl_of_some hc'
  rw [h.W_link hy]
  have e : y.big.L.link (.port (σ.g n) i) =
      LiG.compLink (ρ.reactumX Y hY).big.L ((BigH.inst ρ.η d).big.tr τ).L (.port (σ.g n) i) :=
    congrArg (fun B : Big S _ _ => B.L.link (.port (σ.g n) i)) h.hy.2
  rw [e]
  refine (congrArg (fun z => (LiG.renameL σ z).bind (LiG.liftL D.big.L))
    (LiG.compLink_port_of_some _ _ (show ((BigH.inst ρ.η d).big.tr τ).L.ctrl (σ.g n) = some c from hc') i)).trans ?_
  have e₂ : ((BigH.inst ρ.η d).big.tr τ).L.link (.port (σ.g n) i) =
      LiG.renameL τ ((d.big.L.link (.port w i)).map (Inst.renE ρ.m')) :=
    congrArg (LiG.renameL τ) (Inst.instLink_of_keep d.big.P ρ.η d.big.L hk i)
  rw [e₂]
  cases hl : d.big.L.link (.port w i) with
  | none => rfl
  | some l =>
      cases l with
      | edge e' =>
          have := d.big.L.cod_edge _ _ hl
          rw [h.disc.1 e'] at this
          exact nomatch this
      | name z =>
          have hz : Y.mem z = true := by
            have := d.big.L.cod_name _ _ hl
            exact this
          show (LiG.renameL σ ((ρ.reactumX Y hY).big.L.link (.name z))).bind _ = _
          rw [PRule.reactumX_link_name ρ Y hY hz]
          rfl

/-- **The ports of a node of `R'` are linked through `D` as in `R'`.** -/
theorem link_R {n : Nat} {c : Ctrl} (h₀ : (BigH.inst ρ.η d).big.P.ctrl (τ.g (σ.g n)) = none)
    (hc : ρ.R'.big.P.ctrl (σ.g n) = some c) (i : Nat) :
    W.big.L.link (.port n i) =
      (LiG.renameL σ (ρ.R'.big.L.link (.port (σ.g n) i))).bind (LiG.liftL D.big.L) := by
  have hy : y.big.P.ctrl (σ.g n) = some c := by
    rw [h.y_ctrl]; exact (orCtrl_of_none (c := fun m => (BigH.inst ρ.η d).big.P.ctrl (τ.g m)) h₀).trans hc
  rw [h.W_link hy]
  have e : y.big.L.link (.port (σ.g n) i) =
      LiG.compLink (ρ.reactumX Y hY).big.L ((BigH.inst ρ.η d).big.tr τ).L (.port (σ.g n) i) :=
    congrArg (fun B : Big S _ _ => B.L.link (.port (σ.g n) i)) h.hy.2
  rw [e]
  refine (congrArg (fun z => (LiG.renameL σ z).bind (LiG.liftL D.big.L))
    (LiG.compLink_port_of_none _ _ (show ((BigH.inst ρ.η d).big.tr τ).L.ctrl (σ.g n) = none from h₀) i)).trans ?_
  rw [PRule.reactumX_link_port ρ Y hY (show ρ.R'.big.L.ctrl (σ.g n) = some c by
      rw [← ρ.R'.big.ctrl_eq]; exact hc)]

/-- **The edges of `W`**: `σ • R'`'s and `D`'s (`d` has none). -/
theorem W_edge (e : Nat) :
    W.big.L.edge e = (ρ.R'.big.L.edge (σ.g e) || D.big.L.edge e) := by
  have e₁ : W.big.L.edge e = ((y.big.tr σ).L.edge e || D.big.L.edge e) :=
    congrArg (fun B : Big S _ _ => B.L.edge e) h.hW.2
  have e₂ : y.big.L.edge (σ.g e) =
      (((BigH.inst ρ.η d).big.tr τ).L.edge (σ.g e) || (ρ.reactumX Y hY).big.L.edge (σ.g e)) :=
    congrArg (fun B : Big S _ _ => B.L.edge (σ.g e)) h.hy.2
  have e₃ : ((BigH.inst ρ.η d).big.tr τ).L.edge (σ.g e) = false := by
    show (decide (τ.g (σ.g e) % (ρ.m' + 1) = 0) && d.big.L.edge (τ.g (σ.g e) / (ρ.m' + 1))) = false
    rw [h.disc.1]; cases decide (τ.g (σ.g e) % (ρ.m' + 1) = 0) <;> rfl
  rw [e₁, show (y.big.tr σ).L.edge e = y.big.L.edge (σ.g e) from rfl, e₂, e₃,
    PRule.reactumX_edge, Bool.false_or, Bool.or_false]

end Res

end Readings

/-! ## Placing the residual: the agent's copy at home, the rest far away -/

section Placement

variable {m m' w : Nat} (P : PlG S 0 m) (η : Fin m' → Fin m) (A : PlG S 0 w) (F : Nat)

/-- **The intended position of a copy**: a copy of a node of the agent at
    that node, any other kept copy `c` at `F + c`. -/
def placeF (c : Nat) : Nat :=
  match Inst.keep P η c with
  | some p => match A.ctrl p.2 with
    | some _ => p.2
    | none => F + c
  | none => c

variable {P η A F}

theorem placeF_agent {c : Nat} {p : Fin m' × Nat} (hk : Inst.keep P η c = some p) {x : Ctrl}
    (hA : A.ctrl p.2 = some x) : placeF P η A F c = p.2 := by
  unfold placeF; rw [hk]
  show (match A.ctrl p.2 with | some _ => _ | none => _) = _
  rw [hA]

theorem placeF_far {c : Nat} {p : Fin m' × Nat} (hk : Inst.keep P η c = some p)
    (hA : A.ctrl p.2 = none) : placeF P η A F c = F + c := by
  unfold placeF; rw [hk]
  show (match A.ctrl p.2 with | some _ => _ | none => _) = _
  rw [hA]

/-- **A placement exists** when `η` is injective (the one use of
    linearity: two copies of one node of the agent would both be sent
    home) and the agent's nodes lie below `F`. -/
theorem exists_place (hlin : ∀ i j : Fin m', η i = η j → i = j)
    (hF : ∀ v, A.ctrl v ≠ none → v < F) :
    ∃ Θ : Perm, ∀ c p, Inst.keep P η c = some p → Θ.f c = placeF P η A F c := by
  obtain ⟨Θ, hΘ⟩ := exists_perm_extending (fun c => (Inst.keep P η c).isSome) ((m' + 1) * P.bound)
    (fun c hc => by
      cases hk : Inst.keep P η c with
      | none => rw [hk] at hc; exact nomatch hc
      | some p => exact Inst.lt_of_keep P η hk (fun v hv => PlG.lt_bound P hv))
    (placeF P η A F) (fun u v hu hv he => by
      cases hku : Inst.keep P η u with
      | none => rw [hku] at hu; exact nomatch hu
      | some pu =>
      cases hkv : Inst.keep P η v with
      | none => rw [hkv] at hv; exact nomatch hv
      | some pv =>
      obtain ⟨eu, ru⟩ := Inst.of_keep P η hku
      obtain ⟨ev, rv⟩ := Inst.of_keep P η hkv
      cases hAu : A.ctrl pu.2 with
      | some xu =>
          cases hAv : A.ctrl pv.2 with
          | some xv =>
              rw [placeF_agent hku hAu, placeF_agent hkv hAv] at he
              rw [he] at ru
              have := hlin _ _ (Option.some.inj (ru.symm.trans rv))
              rw [eu, ev, he, this]
          | none =>
              rw [placeF_agent hku hAu, placeF_far hkv hAv] at he
              have := hF pu.2 (by rw [hAu]; exact fun e => nomatch e)
              omega
      | none =>
          cases hAv : A.ctrl pv.2 with
          | some xv =>
              rw [placeF_far hku hAu, placeF_agent hkv hAv] at he
              have := hF pv.2 (by rw [hAv]; exact fun e => nomatch e)
              omega
          | none =>
              rw [placeF_far hku hAu, placeF_far hkv hAv] at he
              omega)
  exact ⟨Θ, fun c p hk => hΘ c (by rw [hk]; rfl)⟩

/-- **Moving a finite set past `B`**: a permutation sending each `x` of the
    set to `B + x`. -/
theorem exists_shift (sup : Nat → Bool) (N B : Nat) (hN : ∀ x, sup x = true → x < N) :
    ∃ σ : Perm, ∀ x, sup x = true → σ.f x = B + x :=
  exists_perm_extending sup N hN (fun x => B + x) (fun _ _ _ _ e => by omega)

end Placement

section Placed

variable {K : Face} {ρ : PRule S} {Y : NSet} {hY : ρ.J.names.Disjoint Y}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, Y⟩)} {w : Nat}

variable (ρ d) in
/-- **A placed residual**: `Θ` puts the copies of the agent `A`'s nodes at
    home and every other kept copy `c` at `F + c`, below `F + G`; `σ` puts
    `R'` at `F + G` and beyond. -/
structure Placed (A : PlG S 0 w) (Θ σ : Perm) (F G : Nat) : Prop where
  agent : ∀ c p, Inst.keep d.big.P ρ.η c = some p → A.ctrl p.2 ≠ none → Θ.f c = p.2
  far : ∀ c p, Inst.keep d.big.P ρ.η c = some p → A.ctrl p.2 = none → Θ.f c = F + c
  lt_F : ∀ v, A.ctrl v ≠ none → v < F
  lt_G : ∀ c p, Inst.keep d.big.P ρ.η c = some p → c < G
  onR : ∀ x, ρ.R'.big.L.supp x = true → σ.f x = F + G + x

/-- `τ = σ⁻¹ Θ` read after `σ⁻¹` is `Θ⁻¹`. -/
theorem tau_g (Θ σ : Perm) (n : Nat) : (σ.inv.mul Θ).g (σ.g n) = Θ.g n := by
  show Θ.g (σ.f (σ.g n)) = Θ.g n
  rw [σ.fg]

/-- `σ` after `τ = σ⁻¹ Θ` is `Θ`. -/
theorem sigma_tau (Θ σ : Perm) (c : Nat) : σ.f ((σ.inv.mul Θ).f c) = Θ.f c := σ.fg _

namespace Placed

variable {A : PlG S 0 w} {Θ σ : Perm} {F G : Nat} (hp : Placed ρ d A Θ σ F G)
include hp

/-- A copy of a node of the agent sits at that node. -/
theorem g_agent {c : Nat} {p : Fin ρ.m' × Nat} (hk : Inst.keep d.big.P ρ.η c = some p)
    (hA : A.ctrl p.2 ≠ none) : Θ.g p.2 = c := by
  rw [← hp.agent c p hk hA, Θ.gf]

/-- Any other kept copy `c` sits at `F + c`. -/
theorem g_far {c : Nat} {p : Fin ρ.m' × Nat} (hk : Inst.keep d.big.P ρ.η c = some p)
    (hA : A.ctrl p.2 = none) : Θ.g (F + c) = c := by
  rw [← hp.far c p hk hA, Θ.gf]

/-- **Below `F`, a copy is a copy of the agent's node there.** -/
theorem near {n : Nat} (hn : n < F) {p : Fin ρ.m' × Nat}
    (hk : Inst.keep d.big.P ρ.η (Θ.g n) = some p) : A.ctrl p.2 ≠ none ∧ p.2 = n := by
  cases hA : A.ctrl p.2 with
  | some x =>
      refine ⟨(fun e => nomatch e), ?_⟩
      have := hp.agent _ p hk (by rw [hA]; exact fun e => nomatch e)
      rw [Θ.fg] at this
      exact this.symm
  | none =>
      have := hp.far _ p hk hA
      rw [Θ.fg] at this
      omega

/-- **From `F` on, a copy `c` sits at `F + c`, off the agent.** -/
theorem far_at {n : Nat} (hn : F ≤ n) {p : Fin ρ.m' × Nat}
    (hk : Inst.keep d.big.P ρ.η (Θ.g n) = some p) : A.ctrl p.2 = none ∧ Θ.g n = n - F := by
  cases hA : A.ctrl p.2 with
  | some x =>
      have := hp.agent _ p hk (by rw [hA]; exact fun e => nomatch e)
      rw [Θ.fg] at this
      have := hp.lt_F p.2 (by rw [hA]; exact fun e => nomatch e)
      omega
  | none =>
      have := hp.far _ p hk hA
      rw [Θ.fg] at this
      exact ⟨rfl, by omega⟩

/-- A kept copy off the agent lies in `[F, F + G)`. -/
theorem far_lt {c : Nat} {p : Fin ρ.m' × Nat} (hk : Inst.keep d.big.P ρ.η c = some p)
    (hA : A.ctrl p.2 = none) : F ≤ Θ.f c ∧ Θ.f c < F + G := by
  rw [hp.far c p hk hA]
  exact ⟨Nat.le_add_right F c, Nat.add_lt_add_left (hp.lt_G c p hk) F⟩

/-- `R'` lies at `F + G` and beyond. -/
theorem R_ge {n : Nat} (hR : ρ.R'.big.L.supp (σ.g n) = true) : F + G ≤ n := by
  have := hp.onR _ hR
  rw [σ.fg] at this
  omega

/-- **The residual exists**: with `Θ`, `σ` placed, `R' ⊗ id_Y` composes
    with `τ • η̄(d)` for `τ = σ⁻¹ Θ`, and a wiring `D` with no nodes and
    its edges below `F` and off the agent composes with `σ • y`. -/
theorem exists_res (hdisc : d.big.Discrete) {D : BigH S (Face.tensor ρ.J ⟨0, Y⟩) K}
    (hD : ∀ v, D.big.P.ctrl v = none)
    (hDe : ∀ e, D.big.L.edge e = true → e < F ∧ A.ctrl e = none) :
    ∃ y W, Res ρ Y hY d D (σ.inv.mul Θ) σ y W := by
  -- a kept copy, wherever it lands, is below `F + G`
  have instLt : ∀ v, ((BigH.inst ρ.η d).big.tr (σ.inv.mul Θ)).L.supp v = true →
      ∃ p, Inst.keep d.big.P ρ.η ((σ.inv.mul Θ).g v) = some p := by
    intro v hv
    change ((Inst.instCtrl d.big.P ρ.η ((σ.inv.mul Θ).g v)).isSome ||
      Inst.instEdge ρ.m' d.big.L ((σ.inv.mul Θ).g v)) = true at hv
    have he : Inst.instEdge ρ.m' d.big.L ((σ.inv.mul Θ).g v) = false := by
      show (decide _ && d.big.L.edge _) = false
      rw [hdisc.1]; cases decide (((σ.inv.mul Θ).g v) % (ρ.m' + 1) = 0) <;> rfl
    rw [he, Bool.or_false] at hv
    exact Inst.keep_of_ctrl d.big.P ρ.η (fun e => by rw [e] at hv; exact nomatch hv)
  have hQ : ∀ v, (ρ.reactumX Y hY).big.L.supp v = ρ.R'.big.L.supp v := fun v => by
    show (((ρ.reactumX Y hY).big.L.ctrl v).isSome || (ρ.reactumX Y hY).big.L.edge v) = _
    rw [← (ρ.reactumX Y hY).big.ctrl_eq, PRule.reactumX_ctrl, PRule.reactumX_edge, Bool.or_false,
      ρ.R'.big.ctrl_eq]
    rfl
  let Wh := BIGHW S (fun _ _ => True) (fun _ _ _ => trivial)
  obtain ⟨y, hy⟩ := WRS.comp_of_disj (W := Wh) (g := ρ.reactumX Y hY)
    (f := (BigH.inst ρ.η d).tr (σ.inv.mul Θ)) (fun v hQv hIv => by
      obtain ⟨p, hk⟩ := instLt v hIv
      have hR : ρ.R'.big.L.supp v = true := (hQ v).symm.trans hQv
      have e₁ := hp.onR v hR
      have e₂ : Θ.f ((σ.inv.mul Θ).g v) = σ.f v := by
        show Θ.f (Θ.g (σ.f v)) = σ.f v
        rw [Θ.fg]
      rw [e₁] at e₂
      cases hA : A.ctrl p.2 with
      | some x =>
          have := hp.agent _ p hk (by rw [hA]; exact fun e => nomatch e)
          have := hp.lt_F p.2 (by rw [hA]; exact fun e => nomatch e)
          omega
      | none =>
          have := hp.far_lt hk hA
          omega)
  obtain ⟨W, hW⟩ := WRS.comp_of_disj (W := Wh) (g := D) (f := y.tr σ) (fun v hDv hyv => by
    have hDe' : D.big.L.edge v = true := by
      change ((D.big.L.ctrl v).isSome || D.big.L.edge v) = true at hDv
      rw [← D.big.ctrl_eq, hD v] at hDv
      exact hDv
    obtain ⟨hvF, hAv⟩ := hDe v hDe'
    change y.big.L.supp (σ.g v) = true at hyv
    rw [congrArg Big.L hy.2] at hyv
    rcases (LiG.supp_comp_iff _ _ hy.1 (σ.g v)).1 hyv with hq | hi
    · have := hp.R_ge ((hQ _).symm.trans hq)
      omega
    · obtain ⟨p, hk⟩ := instLt _ hi
      rw [tau_g] at hk
      cases hA : A.ctrl p.2 with
      | some x =>
          obtain ⟨-, e⟩ := hp.near hvF hk
          rw [e] at hA
          rw [hAv] at hA; exact nomatch hA
      | none =>
          have := hp.far _ p hk hA
          rw [Θ.fg] at this
          omega)
  exact ⟨y, W, ⟨hdisc, hy, hW, hD⟩⟩

end Placed

end Placed

/-! ## Readings at a kept copy -/

section Kept

variable {K : Face} {ρ : PRule S} {Y : NSet} {hY : ρ.J.names.Disjoint Y}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, Y⟩)}
  {D : BigH S (Face.tensor ρ.J ⟨0, Y⟩) K} {τ σ : Perm}
  {y : BigH S Face.origin (Face.tensor ρ.J ⟨0, Y⟩)} {W : BigH S Face.origin K}

namespace Res

variable (h : Res ρ Y hY d D τ σ y W)
include h

/-- The control of a kept copy is its node's. -/
theorem ctrl_keep {n : Nat} {p : Fin ρ.m' × Nat}
    (hk : Inst.keep d.big.P ρ.η (τ.g (σ.g n)) = some p) : W.big.P.ctrl n = d.big.P.ctrl p.2 := by
  obtain ⟨c, hc⟩ := ParamCase.ex_some (Inst.keep_node d.big.P ρ.η hk)
  rw [hc]
  exact h.ctrl_inst ((Inst.instCtrl_of_keep d.big.P ρ.η hk).trans hc)

/-- Off the kept copies, the controls are `R'`'s. -/
theorem ctrl_nokeep {n : Nat} (hk : Inst.keep d.big.P ρ.η (τ.g (σ.g n)) = none) :
    W.big.P.ctrl n = ρ.R'.big.P.ctrl (σ.g n) :=
  h.ctrl_R (Inst.instCtrl_of_none d.big.P ρ.η hk)

/-- The parent of a kept copy: the copy of its node's parent. -/
theorem prnt_keep {n : Nat} {p : Fin ρ.m' × Nat}
    (hk : Inst.keep d.big.P ρ.η (τ.g (σ.g n)) = some p) :
    W.big.P.prnt (.inr n) = PlG.lift D.big.P (PlG.rename σ (PlG.lift (ρ.reactumX Y hY).big.P
      (PlG.rename τ (Inst.liftc p.1 (d.big.P.prnt (.inr p.2)))))) := by
  obtain ⟨c, hc⟩ := ParamCase.ex_some (Inst.keep_node d.big.P ρ.η hk)
  refine (h.prnt_inst ((Inst.instCtrl_of_keep d.big.P ρ.η hk).trans hc)).trans ?_
  exact congrArg (fun z => PlG.lift D.big.P (PlG.rename σ (PlG.lift (ρ.reactumX Y hY).big.P
    (PlG.rename τ z)))) (Inst.instPrnt_of_keep d.big.P ρ.η hk)

/-- **The parent of a kept copy whose node has a node parent.** -/
theorem prnt_keep_in {n u : Nat} {p : Fin ρ.m' × Nat}
    (hk : Inst.keep d.big.P ρ.η (τ.g (σ.g n)) = some p)
    (hd : d.big.P.prnt (.inr p.2) = .inl u) :
    W.big.P.prnt (.inr n) = .inl (σ.f (τ.f (Inst.cpy ρ.m' p.1 u))) := by
  rw [h.prnt_keep hk, hd]
  rfl

/-- **The parent of a kept copy whose node is at a root.** -/
theorem prnt_keep_top {n : Nat} {p : Fin ρ.m' × Nat} {k : Fin (ρ.m + 0)}
    (hk : Inst.keep d.big.P ρ.η (τ.g (σ.g n)) = some p)
    (hd : d.big.P.prnt (.inr p.2) = .inr k) :
    W.big.P.prnt (.inr n) =
      PlG.lift D.big.P (PlG.rename σ ((ρ.reactumX Y hY).big.P.prnt (.inl p.1))) := by
  rw [h.prnt_keep hk, hd]
  rfl

/-- The parent of a node of `R'` off the kept copies. -/
theorem prnt_nokeep {n : Nat} {c : Ctrl} (hk : Inst.keep d.big.P ρ.η (τ.g (σ.g n)) = none)
    (hc : ρ.R'.big.P.ctrl (σ.g n) = some c) :
    W.big.P.prnt (.inr n) =
      PlG.lift D.big.P (PlG.rename σ ((ρ.reactumX Y hY).big.P.prnt (.inr (σ.g n)))) :=
  h.prnt_R (Inst.instCtrl_of_none d.big.P ρ.η hk) hc

/-- The ports of a node of `R'` off the kept copies. -/
theorem link_nokeep {n : Nat} {c : Ctrl} (hk : Inst.keep d.big.P ρ.η (τ.g (σ.g n)) = none)
    (hc : ρ.R'.big.P.ctrl (σ.g n) = some c) (i : Nat) :
    W.big.L.link (.port n i) =
      (LiG.renameL σ (ρ.R'.big.L.link (.port (σ.g n) i))).bind (LiG.liftL D.big.L) :=
  h.link_R (Inst.instCtrl_of_none d.big.P ρ.η hk) hc i

omit h in
/-- A non-node of `W` has no ports. -/
theorem link_none {n : Nat} (hn : W.big.P.ctrl n = none) (i : Nat) :
    W.big.L.link (.port n i) = none := by
  have := W.big.L.dom_port n i
  unfold portB at this
  rw [← W.big.ctrl_eq, hn] at this
  cases e : W.big.L.link (.port n i) with
  | none => rfl
  | some l => rw [e] at this; exact nomatch this

omit h in
/-- `W` is ground: no inner name is linked. -/
theorem link_name (x : Nat) : W.big.L.link (.name x) = none := by
  have := W.big.L.dom_name x
  cases e : W.big.L.link (.name x) with
  | none => rfl
  | some l => rw [e] at this; exact nomatch this

end Res

end Kept

/-! ## Residuals of one instance are support equivalent -/

section SameInstance

variable {K : Face} {ρ : PRule S} {Y : NSet} {hY : ρ.J.names.Disjoint Y}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, Y⟩)}
  {D : BigH S (Face.tensor ρ.J ⟨0, Y⟩) K} {τ σ τ' σ' : Perm}
  {y y' : BigH S Face.origin (Face.tensor ρ.J ⟨0, Y⟩)} {W W' : BigH S Face.origin K}

/-- **The residual does not depend on the translations chosen**: two
    residuals `D ∘ σ • ((R' ⊗ id_Y) ∘ τ • η̄(d))` of one instance are support
    equivalent. -/
theorem suppEquiv_res (hy : (BIGH S).Comp (ρ.reactumX Y hY) ((BigH.inst ρ.η d).tr τ) y)
    (hW : (BIGH S).Comp D (y.tr σ) W)
    (hy' : (BIGH S).Comp (ρ.reactumX Y hY) ((BigH.inst ρ.η d).tr τ') y')
    (hW' : (BIGH S).Comp D (y'.tr σ') W') : ∃ π : Perm, W.tr π = W' := by
  let Wh := BIGHW S (fun _ _ => True) (fun _ _ _ => trivial)
  have e₁ : Wh.SuppEquiv ((BigH.inst ρ.η d).tr τ) ((BigH.inst ρ.η d).tr τ') :=
    SPreCat.SuppEquiv.trans (SPreCat.SuppEquiv.symm (⟨τ, rfl⟩ : Wh.SuppEquiv (BigH.inst ρ.η d) _))
      ⟨τ', rfl⟩
  have e₂ : Wh.SuppEquiv y y' := Wh.suppEquiv_comp (SPreCat.SuppEquiv.refl _) e₁ hy hy'
  have e₃ : Wh.SuppEquiv (y.tr σ) (y'.tr σ') :=
    SPreCat.SuppEquiv.trans (SPreCat.SuppEquiv.symm (⟨σ, rfl⟩ : Wh.SuppEquiv y _))
      (SPreCat.SuppEquiv.trans e₂ ⟨σ', rfl⟩)
  exact Wh.suppEquiv_comp (g := D) (g' := D) (SPreCat.SuppEquiv.refl (𝒮 := Wh.toSPreCat) D) e₃ hW hW'

end SameInstance

/-! ## A placed residual, read off -/

section PlacedRes

variable {K : Face} {ρ : PRule S} {Y : NSet} {hY : ρ.J.names.Disjoint Y}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, Y⟩)} {w : Nat}
  {D : BigH S (Face.tensor ρ.J ⟨0, Y⟩) K} {A : PlG S 0 w} {Θ σ : Perm} {F G : Nat}
  {y : BigH S Face.origin (Face.tensor ρ.J ⟨0, Y⟩)} {W : BigH S Face.origin K}

namespace Res

variable (h : Res ρ Y hY d D (σ.inv.mul Θ) σ y W) (hp : Placed ρ d A Θ σ F G)
include h hp

omit hp in
/-- **A node of `W` is a copy or a node of `R'`.** -/
theorem node_cases {n : Nat} (hn : W.big.P.ctrl n ≠ none) :
    (∃ p, Inst.keep d.big.P ρ.η (Θ.g n) = some p) ∨
      ((BigH.inst ρ.η d).big.P.ctrl (Θ.g n) = none ∧ ρ.R'.big.P.ctrl (σ.g n) ≠ none) := by
  cases hc : (BigH.inst ρ.η d).big.P.ctrl (Θ.g n) with
  | some c => exact .inl (Inst.keep_of_ctrl d.big.P ρ.η (by
      show (BigH.inst ρ.η d).big.P.ctrl (Θ.g n) ≠ none
      rw [hc]; exact fun e => nomatch e))
  | none =>
      refine .inr ⟨rfl, ?_⟩
      rw [← h.ctrl_R (by rw [tau_g]; exact hc)]; exact hn

omit h in
/-- `R'`'s nodes lie at `F + G` and beyond. -/
theorem ge_of_R {n : Nat} (hR : ρ.R'.big.P.ctrl (σ.g n) ≠ none) : F + G ≤ n :=
  hp.R_ge (by
    show ((ρ.R'.big.L.ctrl (σ.g n)).isSome || _) = true
    rw [← ρ.R'.big.ctrl_eq]
    cases e : ρ.R'.big.P.ctrl (σ.g n) with
    | none => exact absurd e hR
    | some c => rfl)

/-- **Below `F`, a node of `W` is a copy of a node of the agent, at home.** -/
theorem near_node {n : Nat} (hnF : n < F) (hn : W.big.P.ctrl n ≠ none) :
    ∃ p, Inst.keep d.big.P ρ.η (Θ.g n) = some p ∧ A.ctrl n ≠ none ∧ p.2 = n := by
  rcases h.node_cases hn with ⟨p, hk⟩ | ⟨-, hR⟩
  · obtain ⟨hA, e⟩ := hp.near hnF hk
    rw [e] at hA
    exact ⟨p, hk, hA, e⟩
  · have := ge_of_R hp hR
    omega

omit hp in
/-- With no node at the root of `D`, a node parent through `D` is one
    already. -/
theorem lift_D {x : Nat ⊕ Fin (Face.tensor ρ.J ⟨0, Y⟩).width} {u : Nat}
    (e : PlG.lift D.big.P x = .inl u) : x = .inl u := by
  cases x with
  | inl u' => exact congrArg Sum.inl (Sum.inl.inj e)
  | inr k =>
      exact absurd (D.big.P.closed (.inl k) u (fun _ e => nomatch e) e) (by
        rw [h.nodeless u]; exact fun e => e rfl)

omit h hp in
/-- A node parent in `R' ⊗ id_Y` is a node of `R'`. -/
theorem Q_prnt {x : Fin (Face.tensor ⟨ρ.m', NSet.empty⟩ ⟨0, Y⟩).width ⊕ Nat} {r : Nat}
    (hx : ∀ v, x = .inr v → (ρ.reactumX Y hY).big.P.ctrl v ≠ none)
    (e : (ρ.reactumX Y hY).big.P.prnt x = .inl r) : ρ.R'.big.P.ctrl r ≠ none := by
  rw [← PRule.reactumX_ctrl ρ Y hY]
  exact (ρ.reactumX Y hY).big.P.closed x r hx e

/-- **From `F` on, parents stay from `F` on**, when no node of `d` off the
    agent has its parent in the agent. -/
theorem prnt_ge (hpar : ∀ v u, d.big.P.ctrl v ≠ none → A.ctrl v = none →
      d.big.P.prnt (.inr v) = .inl u → A.ctrl u = none)
    {n u : Nat} (hnF : F ≤ n) (hn : W.big.P.ctrl n ≠ none)
    (hu : W.big.P.prnt (.inr n) = .inl u) : F ≤ u := by
  rcases h.node_cases hn with ⟨p, hk⟩ | ⟨h₀, hR⟩
  · obtain ⟨hA, -⟩ := hp.far_at hnF hk
    obtain ⟨c, hc⟩ := ParamCase.ex_some (show (BigH.inst ρ.η d).big.P.ctrl (Θ.g n) ≠ none by
      show Inst.instCtrl d.big.P ρ.η (Θ.g n) ≠ none
      rw [Inst.instCtrl_of_keep d.big.P ρ.η hk]; exact Inst.keep_node d.big.P ρ.η hk)
    rw [h.prnt_inst (by rw [tau_g]; exact hc), tau_g] at hu
    have hu' := h.lift_D hu
    have e : (BigH.inst ρ.η d).big.P.prnt (.inr (Θ.g n)) =
        Inst.liftc p.1 (d.big.P.prnt (.inr p.2)) := Inst.instPrnt_of_keep d.big.P ρ.η hk
    rw [e] at hu'
    cases hd : d.big.P.prnt (.inr p.2) with
    | inl w' =>
        rw [hd] at hu'
        have hu'' : σ.f ((σ.inv.mul Θ).f (Inst.cpy ρ.m' p.1 w')) = u := Sum.inl.inj hu'
        rw [sigma_tau] at hu''
        have hk' := Inst.keep_up d.big.P ρ.η hk hd
        have hA' := hpar _ _ (Inst.keep_node d.big.P ρ.η hk) hA hd
        have := (hp.far_lt hk' hA').1
        rw [hu''] at this
        exact this
    | inr k =>
        rw [hd] at hu'
        cases hq : (ρ.reactumX Y hY).big.P.prnt (.inl p.1) with
        | inl r =>
            change PlG.rename σ ((ρ.reactumX Y hY).big.P.prnt (.inl p.1)) = .inl u at hu'
            rw [hq] at hu'
            have hu'' : σ.f r = u := Sum.inl.inj hu'
            have hr := Q_prnt (x := .inl p.1) (fun _ e => nomatch e) hq
            have := ge_of_R hp (n := σ.f r) (by rw [σ.gf]; exact hr)
            omega
        | inr k' =>
            change PlG.rename σ ((ρ.reactumX Y hY).big.P.prnt (.inl p.1)) = .inl u at hu'
            rw [hq] at hu'
            exact nomatch hu'
  · obtain ⟨c, hc⟩ := ParamCase.ex_some hR
    rw [h.prnt_R (by rw [tau_g]; exact h₀) hc] at hu
    have hu' := h.lift_D hu
    cases hq : (ρ.reactumX Y hY).big.P.prnt (.inr (σ.g n)) with
    | inl r =>
        rw [hq] at hu'
        have hu'' : σ.f r = u := Sum.inl.inj hu'
        have hr := Q_prnt (x := .inr (σ.g n)) (fun v e => by
          cases e; rw [PRule.reactumX_ctrl]; exact hR) hq
        have := ge_of_R hp (n := σ.f r) (by rw [σ.gf]; exact hr)
        omega
    | inr k' => rw [hq] at hu'; exact nomatch hu'

end Res

end PlacedRes

end Residual

namespace Replay

variable {Ctrl : Type} {S : Sig Ctrl}

/-! ## The region of the agent -/

/-- **`q` lies in the region `j`**: a node of `P` with root `j`, or the
    root `j` itself. -/
def QIn {m : Nat} (P : PlG S 0 m) (q : Nat ⊕ Fin m) (j : Fin m) : Prop :=
  match q with
  | .inl u => Inst.nodeRoot P u = some j
  | .inr k => k = j

section Region

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)}

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- `q` lies in some region of `d`. -/
theorem exists_qIn : ∃ j, QIn d.big.P q j := by
  cases hq : q with
  | inl u =>
      obtain ⟨hd, -⟩ := h.qnode u hq
      obtain ⟨r, hr⟩ := Inst.nodeRoot_exists hd
      exact ⟨r, hr⟩
  | inr k => exact ⟨k, rfl⟩

omit h in
/-- A node whose parent is `q`, in `P`, lies in `q`'s region. -/
theorem root_of_q {P : PlG S 0 (ρ.m + 0)} {j : Fin (ρ.m + 0)} (hq : QIn d.big.P q j)
    (hPq : ∀ u, q = .inl u → Inst.nodeRoot P u = Inst.nodeRoot d.big.P u)
    {v : Nat} (hv : P.ctrl v ≠ none) (hp : P.prnt (.inr v) = q) : Inst.nodeRoot P v = some j := by
  cases hqq : q with
  | inl u =>
      rw [hqq] at hp hq
      exact Inst.nodeRoot_down hv hp ((hPq u hqq).trans hq)
  | inr k =>
      rw [hqq] at hp hq
      rw [hq] at hp
      exact Inst.nodeRoot_eq hv (.here hp)

/-- **The nodes of `d` off both agents keep their roots in `d₁`.** -/
theorem old_root {w : Nat} (h₀ : a₀.big.P.ctrl w = none) (h₁ : a₁.big.P.ctrl w = none) :
    Inst.nodeRoot h.d₁.big.P w = Inst.nodeRoot d.big.P w := by
  cases hd : d.big.P.ctrl w with
  | none =>
      have h₁' : h.d₁.big.P.ctrl w = none := (sCtrl_old h₁ h₀).trans hd
      exact (Inst.rootAux_junk _ h₁' _).trans (Inst.rootAux_junk _ hd _).symm
  | some c =>
      have hdv : d.big.P.ctrl w ≠ none := by rw [hd]; exact fun e => nomatch e
      obtain ⟨r, hr⟩ := Inst.nodeRoot_exists hdv
      rw [hr]
      have key : ∀ (x : Fin Face.origin.width ⊕ Nat) (r : Fin (ρ.m + 0)), d.big.P.RootOf x r →
          ∀ w, x = .inr w → d.big.P.ctrl w ≠ none → a₀.big.P.ctrl w = none →
            h.d₁.big.P.RootOf (.inr w) r := by
        intro x r hx
        induction hx with
        | here hp =>
            intro w e hw h₀
            subst e
            have h₁ := h.hyp.new_none hw h₀
            exact .here ((h.d₁_prnt_old h₁ h₀).trans hp)
        | @up x u r hp _ ih =>
            intro w e hw h₀
            subst e
            have h₁ := h.hyp.new_none hw h₀
            have hu : d.big.P.ctrl u ≠ none :=
              d.big.P.closed (.inr w) u (fun y e => by cases e; exact hw) hp
            exact .up ((h.d₁_prnt_old h₁ h₀).trans hp) (ih u rfl hu (h.hyp.par w u hw h₀ hp))
      refine Inst.nodeRoot_eq ?_ (key _ _ (Inst.nodeRoot_rootOf hr) w rfl hdv h₀)
      exact fun e => hdv ((sCtrl_old h₁ h₀).symm.trans e)

/-- **The nodes of `a₀` lie in `q`'s region of `d`.** -/
theorem a₀_root {j : Fin (ρ.m + 0)} (hq : QIn d.big.P q j) {v : Nat}
    (hv : a₀.big.P.ctrl v ≠ none) : Inst.nodeRoot d.big.P v = some j := by
  obtain ⟨k, hk⟩ := Inst.nodeRoot_exists hv
  have key : ∀ (x : Fin Face.origin.width ⊕ Nat) (k : Fin I.width), a₀.big.P.RootOf x k →
      ∀ v, x = .inr v → a₀.big.P.ctrl v ≠ none → Inst.nodeRoot d.big.P v = some j := by
    intro x k hx
    induction hx with
    | here hp =>
        intro v e hv
        subst e
        exact root_of_q hq (fun _ _ => rfl) (h.shape.a_in_d h.hLa₀ h.hDr hv) (h.qtop v _ hv hp)
    | @up x u k hp _ ih =>
        intro v e hv
        subst e
        have hu : a₀.big.P.ctrl u ≠ none :=
          a₀.big.P.closed (.inr v) u (fun y e => by cases e; exact hv) hp
        exact Inst.nodeRoot_down (h.shape.a_in_d h.hLa₀ h.hDr hv)
          (h.shape.a_prnt_d h.hLa₀ h.hDr hv hp) (ih u rfl hu)
  exact key _ _ (Inst.nodeRoot_rootOf hk) v rfl hv

/-- **The nodes of `a₁` lie in `q`'s region of `d₁`.** -/
theorem a₁_root {j : Fin (ρ.m + 0)} (hq : QIn d.big.P q j) {v : Nat}
    (hv : a₁.big.P.ctrl v ≠ none) : Inst.nodeRoot h.d₁.big.P v = some j := by
  obtain ⟨k, hk⟩ := Inst.nodeRoot_exists hv
  have hq' : ∀ u, q = .inl u → Inst.nodeRoot h.d₁.big.P u = Inst.nodeRoot d.big.P u :=
    fun u e => h.old_root (h.qnode u e).2 (h.hyp.q_node u e).2.2
  have key : ∀ (x : Fin Face.origin.width ⊕ Nat) (k : Fin I.width), a₁.big.P.RootOf x k →
      ∀ v, x = .inr v → a₁.big.P.ctrl v ≠ none → Inst.nodeRoot h.d₁.big.P v = some j := by
    intro x k hx
    induction hx with
    | here hp =>
        intro v e hv
        subst e
        obtain ⟨c, hc⟩ := ParamCase.ex_some hv
        exact root_of_q hq hq' (fun e => nomatch (sCtrl_new hc).symm.trans e)
          (h.d₁_prnt_new_top hc hp)
    | @up x u k hp _ ih =>
        intro v e hv
        subst e
        obtain ⟨c, hc⟩ := ParamCase.ex_some hv
        have hu : a₁.big.P.ctrl u ≠ none :=
          a₁.big.P.closed (.inr v) u (fun y e => by cases e; exact hv) hp
        exact Inst.nodeRoot_down (fun e => nomatch (sCtrl_new hc).symm.trans e)
          (h.d₁_prnt_new_in hc hp) (ih u rfl hu)
  exact key _ _ (Inst.nodeRoot_rootOf hk) v rfl hv

end Data

end Region

/-! ## The two residuals of a Case 3 transition -/

section Resid

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)}

/-- The bound below which both agents lie. -/
def FB (a₀ a₁ : BigH S Face.origin I) : Nat := a₀.big.L.bound + a₁.big.L.bound

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- The bound below which the kept copies of both parameters lie. -/
def GB : Nat := (ρ.m' + 1) * (d.big.P.bound + h.d₁.big.P.bound)

omit h in
theorem a₀_lt {v : Nat} (hv : a₀.big.L.supp v = true) : v < FB a₀ a₁ := by
  have := a₀.big.L.lt_bound hv
  unfold FB; omega

omit h in
theorem a₁_lt {v : Nat} (hv : a₁.big.L.supp v = true) : v < FB a₀ a₁ := by
  have := a₁.big.L.lt_bound hv
  unfold FB; omega

omit h in
theorem a_node_supp {a : BigH S Face.origin I} {v : Nat} (hv : a.big.P.ctrl v ≠ none) :
    a.big.L.supp v = true := by
  show ((a.big.L.ctrl v).isSome || _) = true
  rw [← a.big.ctrl_eq]
  cases e : a.big.P.ctrl v with
  | none => exact absurd e hv
  | some c => rfl

omit h in
theorem a_edge_supp {a : BigH S Face.origin I} {v : Nat} (hv : a.big.L.edge v = true) :
    a.big.L.supp v = true := by
  show (_ || a.big.L.edge v) = true
  rw [hv, Bool.or_true]

omit h in
theorem a_edge_node {a : BigH S Face.origin I} {v : Nat} (hv : a.big.L.edge v = true) :
    a.big.P.ctrl v = none := by
  cases e : a.big.P.ctrl v with
  | none => rfl
  | some c =>
      have := a.big.L.node_edge v (by rw [← a.big.ctrl_eq, e]; exact fun e => nomatch e)
      rw [hv] at this; exact nomatch this

/-- **A placement of `a₀`'s residual**, for a linear rule. -/
theorem placed₀ (hlin : ρ.Linear) {σ : Perm}
    (hσ : ∀ x, ρ.R'.big.L.supp x = true → σ.f x = FB a₀ a₁ + h.GB + x) :
    ∃ Θ, Residual.Placed ρ d a₀.big.P Θ σ (FB a₀ a₁) h.GB := by
  obtain ⟨Θ, hΘ⟩ := Residual.exists_place (P := d.big.P) (η := ρ.η) (A := a₀.big.P)
    (F := FB a₀ a₁) hlin (fun v hv => a₀_lt (a_node_supp hv))
  refine ⟨Θ, ⟨fun c p hk hA => ?_, fun c p hk hA => ?_, fun v hv => a₀_lt (a_node_supp hv),
    fun c p hk => ?_, hσ⟩⟩
  · obtain ⟨x, hx⟩ := ParamCase.ex_some hA
    rw [hΘ c p hk]; exact Residual.placeF_agent hk hx
  · rw [hΘ c p hk]; exact Residual.placeF_far hk hA
  · have := Inst.lt_of_keep d.big.P ρ.η hk (fun v hv => PlG.lt_bound d.big.P hv)
    have h2 : (ρ.m' + 1) * d.big.P.bound ≤ h.GB := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega

/-- **A placement of the replay's residual**, for a linear rule. -/
theorem placed₁ (hlin : ρ.Linear) {σ : Perm}
    (hσ : ∀ x, ρ.R'.big.L.supp x = true → σ.f x = FB a₀ a₁ + h.GB + x) :
    ∃ Θ, Residual.Placed ρ h.d₁ a₁.big.P Θ σ (FB a₀ a₁) h.GB := by
  obtain ⟨Θ, hΘ⟩ := Residual.exists_place (P := h.d₁.big.P) (η := ρ.η) (A := a₁.big.P)
    (F := FB a₀ a₁) hlin (fun v hv => a₁_lt (a_node_supp hv))
  refine ⟨Θ, ⟨fun c p hk hA => ?_, fun c p hk hA => ?_, fun v hv => a₁_lt (a_node_supp hv),
    fun c p hk => ?_, hσ⟩⟩
  · obtain ⟨x, hx⟩ := ParamCase.ex_some hA
    rw [hΘ c p hk]; exact Residual.placeF_agent hk hx
  · rw [hΘ c p hk]; exact Residual.placeF_far hk hA
  · have := Inst.lt_of_keep h.d₁.big.P ρ.η hk (fun v hv => PlG.lt_bound h.d₁.big.P hv)
    have h2 : (ρ.m' + 1) * h.d₁.big.P.bound ≤ h.GB :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega

/-- **`a₀`'s placed residual exists.** -/
theorem res₀ {Θ σ : Perm} (hp : Residual.Placed ρ d a₀.big.P Θ σ (FB a₀ a₁) h.GB) :
    ∃ y W, Residual.Res ρ X hX d D₀ (σ.inv.mul Θ) σ y W :=
  hp.exists_res h.disc (h.shape.D_nodeless h.hLa₀ h.hDr) (fun e he => by
    rw [h.D₀_edge] at he
    exact ⟨a₀_lt (a_edge_supp he), a_edge_node he⟩)

/-- **The replay's placed residual exists.** -/
theorem res₁ {Θ σ : Perm} (hp : Residual.Placed ρ h.d₁ a₁.big.P Θ σ (FB a₀ a₁) h.GB) :
    ∃ y W, Residual.Res ρ (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX)) h.d₁ h.D₁ (σ.inv.mul Θ) σ y W :=
  hp.exists_res h.d₁_discrete h.D₁_ctrl (fun e he => by
    change a₁.big.L.edge e = true at he
    exact ⟨a₁_lt (a_edge_supp he), a_edge_node he⟩)

/-- **A copy off the agents is kept in `d` iff in `d₁`.** -/
theorem keep_off {c : Nat} {p : Fin ρ.m' × Nat} :
    (Inst.keep d.big.P ρ.η c = some p ∧ a₀.big.P.ctrl p.2 = none) ↔
      (Inst.keep h.d₁.big.P ρ.η c = some p ∧ a₁.big.P.ctrl p.2 = none) := by
  constructor
  · rintro ⟨hk, h₀⟩
    obtain ⟨ec, er⟩ := Inst.of_keep d.big.P ρ.η hk
    have h₁ := h.hyp.new_none (Inst.keep_node d.big.P ρ.η hk) h₀
    refine ⟨?_, h₁⟩
    rw [ec]
    exact Inst.keep_cpy h.d₁.big.P ρ.η ((h.old_root h₀ h₁).trans er)
  · rintro ⟨hk, h₁⟩
    obtain ⟨ec, er⟩ := Inst.of_keep h.d₁.big.P ρ.η hk
    have hn := Inst.keep_node h.d₁.big.P ρ.η hk
    change sCtrl d.big.P a₀.big.P a₁.big.P p.2 ≠ none at hn
    unfold sCtrl at hn
    rw [orCtrl_of_none h₁] at hn
    obtain ⟨h₀, -⟩ := Cut.offCtrl_ne_none hn
    refine ⟨?_, h₀⟩
    rw [ec]
    exact Inst.keep_cpy d.big.P ρ.η ((h.old_root h₀ h₁).symm.trans er)

/-- **A name of a port off `a₀` is read by `D₁` as by `D₀`.** -/
theorem frameB_old {v i z : Nat} (h₀ : a₀.big.P.ctrl v = none)
    (hl : d.big.L.link (.port v i) = some (.name z)) : frameB ρ X d a₀ z = true := by
  have hY : (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩).names.mem z = true := d.big.L.cod_name _ _ hl
  have hown : owned d.big.P d.big.L a₀.big.P z = false := by
    cases e : owned d.big.P d.big.L a₀.big.P z with
    | false => rfl
    | true =>
        obtain ⟨v', i', hv', hl'⟩ := owned_exists e
        obtain ⟨p, -, hu⟩ := h.disc.2 z hY
        have e₁ := hu _ hl
        have e₂ := hu _ hl'
        rw [← e₂] at e₁
        cases e₁
        exact absurd h₀ hv'
  unfold frameB
  rw [hY, hown]
  cases ρ.J.names.mem z <;> rfl

/-- A name of `R` is read by `D₁` as by `D₀`. -/
theorem D₁_link_J {z : Nat} (hz : ρ.J.names.mem z = true) :
    h.D₁.big.L.link (.name z) = D₀.big.L.link (.name z) :=
  D1link_frame (by unfold frameB; rw [hz]; rfl)

/-- A name of a port of `d` off `a₀` is read by `D₁` as by `D₀`. -/
theorem D₁_link_old {v i z : Nat} (h₀ : a₀.big.P.ctrl v = none)
    (hl : d.big.L.link (.port v i) = some (.name z)) :
    h.D₁.big.L.link (.name z) = D₀.big.L.link (.name z) :=
  D1link_frame (h.frameB_old h₀ hl)

end Data

end Resid

/-! ## The two residuals agree off the agents -/

section Compare

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)}

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q) {Θ₀ Θ₁ σ : Perm}
  {y₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)}
  {y₁ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩)} {W₀ W₁ : BigH S Face.origin K}
  (hp₀ : Residual.Placed ρ d a₀.big.P Θ₀ σ (FB a₀ a₁) h.GB)
  (hp₁ : Residual.Placed ρ h.d₁ a₁.big.P Θ₁ σ (FB a₀ a₁) h.GB)
  (hr₀ : Residual.Res ρ X hX d D₀ (σ.inv.mul Θ₀) σ y₀ W₀)
  (hr₁ : Residual.Res ρ (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX)) h.d₁ h.D₁ (σ.inv.mul Θ₁) σ y₁ W₁)
include hp₀ hp₁

/-- **From `F` on, a copy kept in `a₀`'s residual is kept in the replay's,
    at the same place.** -/
theorem far_keep₀ {n : Nat} (hnF : FB a₀ a₁ ≤ n) {p : Fin ρ.m' × Nat}
    (hk : Inst.keep d.big.P ρ.η (Θ₀.g n) = some p) :
    Inst.keep h.d₁.big.P ρ.η (Θ₁.g n) = some p ∧ Θ₁.g n = Θ₀.g n ∧
      a₀.big.P.ctrl p.2 = none ∧ a₁.big.P.ctrl p.2 = none := by
  obtain ⟨h₀, e₀⟩ := hp₀.far_at hnF hk
  rw [e₀] at hk
  obtain ⟨hk₁, h₁⟩ := h.keep_off.1 ⟨hk, h₀⟩
  have e₁ := hp₁.far _ p hk₁ h₁
  rw [show FB a₀ a₁ + (n - FB a₀ a₁) = n by omega] at e₁
  have e₁' : Θ₁.g n = n - FB a₀ a₁ := by
    have := congrArg Θ₁.g e₁; rw [Θ₁.gf] at this; exact this.symm
  rw [e₁', e₀]
  exact ⟨hk₁, rfl, h₀, h₁⟩

/-- The converse of `far_keep₀`. -/
theorem far_keep₁ {n : Nat} (hnF : FB a₀ a₁ ≤ n) {p : Fin ρ.m' × Nat}
    (hk : Inst.keep h.d₁.big.P ρ.η (Θ₁.g n) = some p) :
    Inst.keep d.big.P ρ.η (Θ₀.g n) = some p := by
  obtain ⟨h₁, e₁⟩ := hp₁.far_at hnF hk
  rw [e₁] at hk
  obtain ⟨hk₀, h₀⟩ := h.keep_off.2 ⟨hk, h₁⟩
  have e₀ := hp₀.far _ p hk₀ h₀
  rw [show FB a₀ a₁ + (n - FB a₀ a₁) = n by omega] at e₀
  have e₀' : Θ₀.g n = n - FB a₀ a₁ := by
    have := congrArg Θ₀.g e₀; rw [Θ₀.gf] at this; exact this.symm
  rw [e₀']
  exact hk₀

theorem far_nokeep {n : Nat} (hnF : FB a₀ a₁ ≤ n)
    (hk : Inst.keep d.big.P ρ.η (Θ₀.g n) = none) : Inst.keep h.d₁.big.P ρ.η (Θ₁.g n) = none := by
  cases e : Inst.keep h.d₁.big.P ρ.η (Θ₁.g n) with
  | none => rfl
  | some p => rw [h.far_keep₁ hp₀ hp₁ hnF e] at hk; exact nomatch hk

include hr₀ hr₁

/-- **From `F` on, the residuals have the same nodes.** -/
theorem ctrl_far {n : Nat} (hnF : FB a₀ a₁ ≤ n) : W₀.big.P.ctrl n = W₁.big.P.ctrl n := by
  cases hk : Inst.keep d.big.P ρ.η (Θ₀.g n) with
  | some p =>
      obtain ⟨hk₁, -, h₀, h₁⟩ := h.far_keep₀ hp₀ hp₁ hnF hk
      rw [hr₀.ctrl_keep (by rw [Residual.tau_g]; exact hk),
        hr₁.ctrl_keep (by rw [Residual.tau_g]; exact hk₁)]
      exact (sCtrl_old h₁ h₀).symm
  | none =>
      have hk₁ := h.far_nokeep hp₀ hp₁ hnF hk
      rw [hr₀.ctrl_nokeep (by rw [Residual.tau_g]; exact hk),
        hr₁.ctrl_nokeep (by rw [Residual.tau_g]; exact hk₁)]

/-- **From `F` on, the residuals have the same parents.** -/
theorem prnt_far {n : Nat} (hnF : FB a₀ a₁ ≤ n) :
    W₀.big.P.prnt (.inr n) = W₁.big.P.prnt (.inr n) := by
  cases hk : Inst.keep d.big.P ρ.η (Θ₀.g n) with
  | some p =>
      obtain ⟨hk₁, -, h₀, h₁⟩ := h.far_keep₀ hp₀ hp₁ hnF hk
      rw [hr₀.prnt_keep (by rw [Residual.tau_g]; exact hk),
        hr₁.prnt_keep (by rw [Residual.tau_g]; exact hk₁)]
      have hk' : Inst.keep d.big.P ρ.η (Θ₀.g n) = some p := hk
      rw [show h.d₁.big.P.prnt (.inr p.2) = d.big.P.prnt (.inr p.2) from h.d₁_prnt_old h₁ h₀]
      cases hd : d.big.P.prnt (.inr p.2) with
      | inl w' =>
          have hkw := Inst.keep_up d.big.P ρ.η hk' hd
          have hw₀ := h.hyp.par _ _ (Inst.keep_node d.big.P ρ.η hk') h₀ hd
          obtain ⟨hkw₁, hw₁⟩ := h.keep_off.1 ⟨hkw, hw₀⟩
          show Sum.inl (σ.f ((σ.inv.mul Θ₀).f (Inst.cpy ρ.m' p.1 w'))) =
            Sum.inl (σ.f ((σ.inv.mul Θ₁).f (Inst.cpy ρ.m' p.1 w')))
          rw [Residual.sigma_tau, Residual.sigma_tau, hp₀.far _ _ hkw hw₀, hp₁.far _ _ hkw₁ hw₁]
      | inr k => rfl
  | none =>
      have hk₁ := h.far_nokeep hp₀ hp₁ hnF hk
      cases hR : ρ.R'.big.P.ctrl (σ.g n) with
      | some c =>
          rw [hr₀.prnt_nokeep (by rw [Residual.tau_g]; exact hk) hR,
            hr₁.prnt_nokeep (by rw [Residual.tau_g]; exact hk₁) hR]
          rfl
      | none =>
          have e₀ : W₀.big.P.ctrl n = none := by
            rw [hr₀.ctrl_nokeep (by rw [Residual.tau_g]; exact hk)]; exact hR
          have e₁ : W₁.big.P.ctrl n = none := by
            rw [hr₁.ctrl_nokeep (by rw [Residual.tau_g]; exact hk₁)]; exact hR
          rw [W₀.big.P.junk n e₀, W₁.big.P.junk n e₁]

/-- **From `F` on, the residuals link the same ports alike.** -/
theorem link_far {n : Nat} (hnF : FB a₀ a₁ ≤ n) (i : Nat) :
    W₀.big.L.link (.port n i) = W₁.big.L.link (.port n i) := by
  cases hk : Inst.keep d.big.P ρ.η (Θ₀.g n) with
  | some p =>
      obtain ⟨hk₁, -, h₀, h₁⟩ := h.far_keep₀ hp₀ hp₁ hnF hk
      rw [hr₀.link_inst (by rw [Residual.tau_g]; exact hk),
        hr₁.link_inst (by rw [Residual.tau_g]; exact hk₁), h.d₁_link_old h₁ h₀]
      cases hl : d.big.L.link (.port p.2 i) with
      | none => rfl
      | some l =>
          cases l with
          | edge e => rfl
          | name z => exact (h.D₁_link_old h₀ hl).symm
  | none =>
      have hk₁ := h.far_nokeep hp₀ hp₁ hnF hk
      cases hR : ρ.R'.big.P.ctrl (σ.g n) with
      | some c =>
          rw [hr₀.link_nokeep (by rw [Residual.tau_g]; exact hk) hR,
            hr₁.link_nokeep (by rw [Residual.tau_g]; exact hk₁) hR]
          cases hl : ρ.R'.big.L.link (.port (σ.g n) i) with
          | none => rfl
          | some l =>
              cases l with
              | edge e => rfl
              | name z => exact (h.D₁_link_J (ρ.R'.big.L.cod_name _ _ hl)).symm
      | none =>
          have e₀ : W₀.big.P.ctrl n = none := by
            rw [hr₀.ctrl_nokeep (by rw [Residual.tau_g]; exact hk)]; exact hR
          have e₁ : W₁.big.P.ctrl n = none := by
            rw [hr₁.ctrl_nokeep (by rw [Residual.tau_g]; exact hk₁)]; exact hR
          rw [Residual.Res.link_none e₀, Residual.Res.link_none e₁]

omit hp₁ in
/-- **Off the agents, the residuals have the same edges.** -/
theorem cEdge_eq (e : Nat) : Cut.cEdge a₀.big W₀.big e = Cut.cEdge a₁.big W₁.big e := by
  show (W₀.big.L.edge e && !a₀.big.L.edge e) = (W₁.big.L.edge e && !a₁.big.L.edge e)
  rw [hr₀.W_edge, hr₁.W_edge, h.D₀_edge]
  change ((ρ.R'.big.L.edge (σ.g e) || a₀.big.L.edge e) && !a₀.big.L.edge e) =
    ((ρ.R'.big.L.edge (σ.g e) || a₁.big.L.edge e) && !a₁.big.L.edge e)
  cases hR : ρ.R'.big.L.edge (σ.g e) with
  | true =>
      have hge := hp₀.R_ge (n := e) (by
        show (_ || ρ.R'.big.L.edge (σ.g e)) = true
        rw [hR, Bool.or_true])
      have h₀ : a₀.big.L.edge e = false := by
        cases e' : a₀.big.L.edge e with
        | false => rfl
        | true => have := a₀_lt (a₁ := a₁) (a_edge_supp e'); omega
      have h₁ : a₁.big.L.edge e = false := by
        cases e' : a₁.big.L.edge e with
        | false => rfl
        | true => have := a₁_lt (a₀ := a₀) (a_edge_supp e'); omega
      rw [h₀, h₁]
  | false =>
      cases a₀.big.L.edge e <;> cases a₁.big.L.edge e <;> rfl

omit hp₁ hr₁ in
/-- Below `F`, a node of `a₀`'s residual is a node of `a₀`. -/
theorem near₀ {n : Nat} (hnF : n < FB a₀ a₁) (h₀ : a₀.big.P.ctrl n = none) :
    W₀.big.P.ctrl n = none := by
  cases hW : W₀.big.P.ctrl n with
  | none => rfl
  | some c =>
      obtain ⟨-, -, hA, -⟩ := hr₀.near_node hp₀ hnF (by rw [hW]; exact fun e => nomatch e)
      exact absurd h₀ hA

omit hp₀ hr₀ in
/-- Below `F`, a node of the replay's residual is a node of `a₁`. -/
theorem near₁ {n : Nat} (hnF : n < FB a₀ a₁) (h₁ : a₁.big.P.ctrl n = none) :
    W₁.big.P.ctrl n = none := by
  cases hW : W₁.big.P.ctrl n with
  | none => rfl
  | some c =>
      obtain ⟨-, -, hA, -⟩ := hr₁.near_node hp₁ hnF (by rw [hW]; exact fun e => nomatch e)
      exact absurd h₁ hA

omit hp₀ hp₁ hr₀ hr₁ in
theorem ge_of_not {a : BigH S Face.origin I} {n : Nat} (hlt : ∀ v, a.big.L.supp v = true → v < FB a₀ a₁)
    (hnF : FB a₀ a₁ ≤ n) : a.big.P.ctrl n = none := by
  cases e : a.big.P.ctrl n with
  | none => rfl
  | some c =>
      have := hlt n (a_node_supp (by rw [e]; exact fun e => nomatch e))
      omega

/-- **Off the agents, the residuals have the same nodes.** -/
theorem off_eq (n : Nat) :
    offCtrl a₀.big.P.ctrl W₀.big.P.ctrl n = offCtrl a₁.big.P.ctrl W₁.big.P.ctrl n := by
  cases Nat.lt_or_ge n (FB a₀ a₁) with
  | inl hnF =>
      have l : offCtrl a₀.big.P.ctrl W₀.big.P.ctrl n = none := by
        cases e : a₀.big.P.ctrl n with
        | some c => exact Cut.off_of_some e
        | none => rw [Cut.off_of_none e]; exact h.near₀ hp₀ hr₀ hnF e
      have r : offCtrl a₁.big.P.ctrl W₁.big.P.ctrl n = none := by
        cases e : a₁.big.P.ctrl n with
        | some c => exact Cut.off_of_some e
        | none => rw [Cut.off_of_none e]; exact h.near₁ hp₁ hr₁ hnF e
      rw [l, r]
  | inr hnF =>
      rw [Cut.off_of_none (ge_of_not (fun _ hv => a₀_lt hv) hnF),
        Cut.off_of_none (ge_of_not (fun _ hv => a₁_lt hv) hnF)]
      exact h.ctrl_far hp₀ hp₁ hr₀ hr₁ hnF

/-- **Off the agents, the residuals have the same parents.** -/
theorem cPrnt_eq (p : Nat ⊕ Fin K.width) (n : Nat) :
    Cut.cPrnt a₀.big W₀.big p (.inr n) = Cut.cPrnt a₁.big W₁.big p (.inr n) := by
  cases Nat.lt_or_ge n (FB a₀ a₁) with
  | inl hnF =>
      have l : Cut.cPrnt a₀.big W₀.big p (.inr n) = .inl n := by
        cases e : a₀.big.P.ctrl n with
        | some c => exact Cut.cPrnt_of_some e
        | none => rw [Cut.cPrnt_of_none e]; exact W₀.big.P.junk n (h.near₀ hp₀ hr₀ hnF e)
      have r : Cut.cPrnt a₁.big W₁.big p (.inr n) = .inl n := by
        cases e : a₁.big.P.ctrl n with
        | some c => exact Cut.cPrnt_of_some e
        | none => rw [Cut.cPrnt_of_none e]; exact W₁.big.P.junk n (h.near₁ hp₁ hr₁ hnF e)
      rw [l, r]
  | inr hnF =>
      rw [Cut.cPrnt_of_none (ge_of_not (fun _ hv => a₀_lt hv) hnF),
        Cut.cPrnt_of_none (ge_of_not (fun _ hv => a₁_lt hv) hnF)]
      exact h.prnt_far hp₀ hp₁ hr₀ hr₁ hnF

/-- **Off the agents, the residuals link the same ports alike.** -/
theorem cLink_eq (f : Nat → Option Lk) (n i : Nat) :
    Cut.cLink a₀.big W₀.big f (.port n i) = Cut.cLink a₁.big W₁.big f (.port n i) := by
  cases Nat.lt_or_ge n (FB a₀ a₁) with
  | inl hnF =>
      have l : Cut.cLink a₀.big W₀.big f (.port n i) = none := by
        cases e : a₀.big.P.ctrl n with
        | some c => exact Cut.cLink_of_some e i
        | none =>
            rw [Cut.cLink_of_none e]
            exact Residual.Res.link_none (h.near₀ hp₀ hr₀ hnF e) i
      have r : Cut.cLink a₁.big W₁.big f (.port n i) = none := by
        cases e : a₁.big.P.ctrl n with
        | some c => exact Cut.cLink_of_some e i
        | none =>
            rw [Cut.cLink_of_none e]
            exact Residual.Res.link_none (h.near₁ hp₁ hr₁ hnF e) i
      rw [l, r]
  | inr hnF =>
      rw [Cut.cLink_of_none (ge_of_not (fun _ hv => a₀_lt hv) hnF),
        Cut.cLink_of_none (ge_of_not (fun _ hv => a₁_lt hv) hnF)]
      exact h.link_far hp₀ hp₁ hr₀ hr₁ hnF i

end Data

end Compare

/-! ## The agents occur in their residuals -/

section Occur

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)}

variable (ρ X hX D₀) in
/-- **The place of the agent in its residual**: the copy of `q` in the
    copy `j'`, or where `R'` puts the site `j'`. -/
def pR (q : Nat ⊕ Fin (ρ.m + 0)) (j' : Fin ρ.m') (F : Nat) (σ : Perm) : Nat ⊕ Fin K.width :=
  match q with
  | .inl u => .inl (F + Inst.cpy ρ.m' j' u)
  | .inr _ => PlG.lift D₀.big.P (PlG.rename σ ((ρ.reactumX X hX).big.P.prnt (.inl j')))

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q) {Θ₀ Θ₁ σ : Perm}
  {y₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)}
  {y₁ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩)} {W₀ W₁ : BigH S Face.origin K}
  (hp₀ : Residual.Placed ρ d a₀.big.P Θ₀ σ (FB a₀ a₁) h.GB)
  (hp₁ : Residual.Placed ρ h.d₁ a₁.big.P Θ₁ σ (FB a₀ a₁) h.GB)
  (hr₀ : Residual.Res ρ X hX d D₀ (σ.inv.mul Θ₀) σ y₀ W₀)
  (hr₁ : Residual.Res ρ (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX)) h.d₁ h.D₁ (σ.inv.mul Θ₁) σ y₁ W₁)

include hp₀ hr₀ in
/-- **From `F` on, a port of `a₀`'s residual linked to an edge is linked
    to an edge from `F` on**: copies off `a₀` reach names through `D₀`,
    and `R'`'s edges lie past `F`. -/
theorem link_edge_ge {n i e : Nat} (hnF : FB a₀ a₁ ≤ n)
    (hl : W₀.big.L.link (.port n i) = some (.edge e)) : FB a₀ a₁ ≤ e := by
  cases hW : W₀.big.P.ctrl n with
  | none => rw [Residual.Res.link_none hW] at hl; exact nomatch hl
  | some c =>
      rcases hr₀.node_cases (by rw [hW]; exact fun e => nomatch e) with ⟨p, hk⟩ | ⟨h₀, hR⟩
      · obtain ⟨ha, -⟩ := hp₀.far_at hnF hk
        rw [hr₀.link_inst (by rw [Residual.tau_g]; exact hk)] at hl
        cases hd : d.big.L.link (.port p.2 i) with
        | none => rw [hd] at hl; exact nomatch hl
        | some l =>
            cases l with
            | edge e' =>
                have := d.big.L.cod_edge _ _ hd
                rw [h.disc.1 e'] at this; exact nomatch this
            | name z =>
                rw [hd] at hl
                obtain ⟨y, hy⟩ := h.frame (h.frameB_old ha hd)
                change D₀.big.L.link (.name z) = _ at hl
                rw [hy] at hl; exact nomatch hl
      · obtain ⟨c', hc'⟩ := ParamCase.ex_some hR
        have hk : Inst.keep d.big.P ρ.η (Θ₀.g n) = none := by
          cases e' : Inst.keep d.big.P ρ.η (Θ₀.g n) with
          | none => rfl
          | some p =>
              exact absurd ((Inst.instCtrl_of_keep d.big.P ρ.η e').symm.trans h₀)
                (Inst.keep_node d.big.P ρ.η e')
        rw [hr₀.link_nokeep (by rw [Residual.tau_g]; exact hk) hc'] at hl
        cases hR' : ρ.R'.big.L.link (.port (σ.g n) i) with
        | none => rw [hR'] at hl; exact nomatch hl
        | some l =>
            cases l with
            | edge e' =>
                rw [hR'] at hl
                have he : σ.f e' = e := by
                  have := Option.some.inj hl; exact (Lk.edge.inj this)
                have hs := hp₀.onR e' (by
                  show (_ || ρ.R'.big.L.edge e') = true
                  rw [ρ.R'.big.L.cod_edge _ _ hR', Bool.or_true])
                omega
            | name z =>
                rw [hR'] at hl
                obtain ⟨y, hy⟩ := h.frame (z := z) (by
                  rw [ρ.R'.big.L.cod_name _ _ hR']; rfl)
                change D₀.big.L.link (.name z) = _ at hl
                rw [hy] at hl; exact nomatch hl

include hp₀ hr₀ in
/-- **`a₀` occurs in its placed residual** when its region is copied, as
    the copy `j'`: at the place `pR`, its names sent where `L` links them. -/
theorem occurs₀ {j : Fin (ρ.m + 0)} (hq : QIn d.big.P q j) {j' : Fin ρ.m'} (hj : ρ.η j' = j) :
    Cut.Occurs a₀.big W₀.big (pR ρ X hX D₀ q j' (FB a₀ a₁) σ)
      (fun x => L.big.L.link (.name x)) := by
  have hkv : ∀ v, a₀.big.P.ctrl v ≠ none →
      Inst.keep d.big.P ρ.η (Inst.cpy ρ.m' j' v) = some (j', v) := fun v hv =>
    Inst.keep_cpy d.big.P ρ.η ((h.a₀_root hq hv).trans (congrArg some hj.symm))
  have hgv : ∀ v, a₀.big.P.ctrl v ≠ none →
      Inst.keep d.big.P ρ.η ((σ.inv.mul Θ₀).g (σ.g v)) = some (j', v) := fun v hv => by
    rw [Residual.tau_g, hp₀.g_agent (hkv v hv) hv]; exact hkv v hv
  have hqk : ∀ u, q = .inl u →
      Inst.keep d.big.P ρ.η (Inst.cpy ρ.m' j' u) = some (j', u) ∧ a₀.big.P.ctrl u = none :=
    fun u e => by
      have hq' : Inst.nodeRoot d.big.P u = some j := by rw [e] at hq; exact hq
      exact ⟨Inst.keep_cpy d.big.P ρ.η (hq'.trans (congrArg some hj.symm)), (h.qnode u e).2⟩
  -- the place of a root-level copy, when `q` is a root
  have hpr : ∀ k u, q = .inr k → pR ρ X hX D₀ q j' (FB a₀ a₁) σ = .inl u →
      ∃ r, (ρ.reactumX X hX).big.P.prnt (.inl j') = .inl r ∧ u = σ.f r ∧
        ρ.R'.big.P.ctrl r ≠ none ∧ W₀.big.P.ctrl u = ρ.R'.big.P.ctrl r ∧ FB a₀ a₁ ≤ u := by
    intro k u hqq hu
    rw [hqq] at hu
    change PlG.lift D₀.big.P (PlG.rename σ ((ρ.reactumX X hX).big.P.prnt (.inl j'))) = .inl u at hu
    have hu' := hr₀.lift_D hu
    cases hQ : (ρ.reactumX X hX).big.P.prnt (.inl j') with
    | inr k' => rw [hQ] at hu'; exact nomatch hu'
    | inl r =>
        rw [hQ] at hu'
        have hur : σ.f r = u := Sum.inl.inj hu'
        have hr := Residual.Res.Q_prnt (x := .inl j') (fun _ e => nomatch e) hQ
        have hge := Residual.Res.ge_of_R hp₀ (n := u) (by rw [← hur, σ.gf]; exact hr)
        have hk : Inst.keep d.big.P ρ.η (Θ₀.g u) = none := by
          cases e' : Inst.keep d.big.P ρ.η (Θ₀.g u) with
          | none => rfl
          | some p =>
              obtain ⟨-, e2⟩ := hp₀.far_at (Nat.le_trans (Nat.le_add_right _ _) hge) e'
              rw [e2] at e'
              have := hp₀.lt_G _ _ e'
              omega
        refine ⟨r, rfl, hur.symm, hr, ?_, Nat.le_trans (Nat.le_add_right _ _) hge⟩
        rw [hr₀.ctrl_nokeep (by rw [Residual.tau_g]; exact hk), ← hur, σ.gf]
  refine
    { ctrl := ?_, prnt := ?_, prnt_root := ?_, p_node := ?_, p_atomic := ?_, closed := ?_,
      edge := ?_, link := ?_, f_dom := ?_, f_off := ?_, f_edge := ?_, f_name := ?_,
      edge_closed := ?_ }
  · intro v c hc
    have hv : a₀.big.P.ctrl v ≠ none := by rw [hc]; exact fun e => nomatch e
    rw [hr₀.ctrl_keep (hgv v hv)]
    exact h.shape.ctrl_d h.hLa₀ h.hDr hc
  · intro v u hv hp
    have hu : a₀.big.P.ctrl u ≠ none :=
      a₀.big.P.closed (.inr v) u (fun y e => by cases e; exact hv) hp
    rw [hr₀.prnt_keep_in (hgv v hv) (h.shape.a_prnt_d h.hLa₀ h.hDr hv hp), Residual.sigma_tau,
      hp₀.agent _ _ (hkv u hu) hu]
  · intro v k hv hp
    have hd := h.qtop v k hv hp
    cases hqq : q with
    | inl u =>
        rw [hqq] at hd
        obtain ⟨hku, hu₀⟩ := hqk u hqq
        rw [hr₀.prnt_keep_in (hgv v hv) hd, Residual.sigma_tau, hp₀.far _ _ hku hu₀]
        rfl
    | inr k' =>
        rw [hqq] at hd
        rw [hr₀.prnt_keep_top (hgv v hv) hd]
        rfl
  · intro u hu
    cases hqq : q with
    | inl u₀ =>
        rw [hqq] at hu
        change Sum.inl (FB a₀ a₁ + Inst.cpy ρ.m' j' u₀) = Sum.inl u at hu
        cases hu
        obtain ⟨hku, hu₀⟩ := hqk u₀ hqq
        refine ⟨?_, ge_of_not (fun _ hv => a₀_lt hv) (Nat.le_add_right _ _)⟩
        rw [hr₀.ctrl_keep (by rw [Residual.tau_g, hp₀.g_far hku hu₀]; exact hku)]
        exact (h.qnode u₀ hqq).1
    | inr k =>
        obtain ⟨r, -, -, hr, hW, hge⟩ := hpr k u hqq hu
        exact ⟨by rw [hW]; exact hr, ge_of_not (fun _ hv => a₀_lt hv) hge⟩
  · intro u c hu hc
    cases hqq : q with
    | inl u₀ =>
        rw [hqq] at hu
        change Sum.inl (FB a₀ a₁ + Inst.cpy ρ.m' j' u₀) = Sum.inl u at hu
        cases hu
        obtain ⟨hku, hu₀⟩ := hqk u₀ hqq
        rw [hr₀.ctrl_keep (by rw [Residual.tau_g, hp₀.g_far hku hu₀]; exact hku)] at hc
        exact h.hyp.q_atomic u₀ c hqq hc
    | inr k =>
        obtain ⟨r, hQ, -, -, hW, -⟩ := hpr k u hqq hu
        rw [hW] at hc
        exact (ρ.reactumX X hX).big.P.atomic (.inl j') r c (fun _ e => nomatch e) hQ
          (by rw [PRule.reactumX_ctrl]; exact hc)
  · intro v u hv hp hu
    cases Nat.lt_or_ge v (FB a₀ a₁) with
    | inl hvF =>
        obtain ⟨-, -, hA, -⟩ := hr₀.near_node hp₀ hvF hv
        exact hA
    | inr hvF =>
        have := hr₀.prnt_ge hp₀ h.hyp.par hvF hv hp
        have := a₀_lt (a₁ := a₁) (a_node_supp hu)
        omega
  · intro e he
    rw [hr₀.W_edge, h.D₀_edge, he, Bool.or_true]
  · intro v i hv
    rw [hr₀.link_inst (hgv v hv)]
    obtain ⟨c, hc⟩ := ParamCase.ex_some hv
    cases Nat.lt_or_ge i (S.ar c) with
    | inl hi =>
        obtain ⟨z, hz⟩ := h.d_link_of_a₀ hc hi
        show (d.big.L.link (.port v i)).bind _ = _
        rw [hz]
        show D₀.big.L.link (.name z) = _
        rw [h.D₀_owned hv hz]
        congr 1
    | inr hi =>
        have hd : d.big.L.link (.port v i) = none := by
          have := d.big.L.dom_port v i
          unfold portB at this
          rw [← d.big.ctrl_eq, h.shape.ctrl_d h.hLa₀ h.hDr hc] at this
          replace this : (d.big.L.link (.port v i)).isSome = decide (i < S.ar c) := this
          rw [decide_eq_false (Nat.not_lt.2 hi)] at this
          cases e : d.big.L.link (.port v i) with
          | none => rfl
          | some l => rw [e] at this; exact nomatch this
        have ha : a₀.big.L.link (.port v i) = none := by
          have := a₀.big.L.dom_port v i
          unfold portB at this
          rw [← a₀.big.ctrl_eq, hc] at this
          replace this : (a₀.big.L.link (.port v i)).isSome = decide (i < S.ar c) := this
          rw [decide_eq_false (Nat.not_lt.2 hi)] at this
          cases e : a₀.big.L.link (.port v i) with
          | none => rfl
          | some l => rw [e] at this; exact nomatch this
        show (d.big.L.link (.port v i)).bind _ = _
        rw [hd, ha]; rfl
  · intro x; exact L.big.L.dom_name x
  · intro x e hf
    have := L.big.L.cod_edge _ _ hf
    rw [h.L_open e] at this; exact nomatch this
  · intro x e hf
    have := L.big.L.cod_edge _ _ hf
    rw [h.L_open e] at this; exact nomatch this
  · intro x y hf; exact L.big.L.cod_name _ _ hf
  · intro v i e h₀ hl
    cases hW : W₀.big.P.ctrl v with
    | none => rw [Residual.Res.link_none hW] at hl; exact nomatch hl
    | some c =>
        cases Nat.lt_or_ge v (FB a₀ a₁) with
        | inl hvF =>
            obtain ⟨-, -, hA, -⟩ := hr₀.near_node hp₀ hvF (by rw [hW]; exact fun e => nomatch e)
            exact absurd h₀ hA
        | inr hvF =>
            have := h.link_edge_ge hp₀ hr₀ hvF hl
            cases e' : a₀.big.L.edge e with
            | false => rfl
            | true => have := a₀_lt (a₁ := a₁) (a_edge_supp e'); omega

include hp₀ hp₁ hr₀ hr₁ in
/-- **`a₁` occurs in the replay's placed residual**, at the same place
    along the same links as `a₀` in its own. -/
theorem occurs₁ {j : Fin (ρ.m + 0)} (hq : QIn d.big.P q j) {j' : Fin ρ.m'} (hj : ρ.η j' = j) :
    Cut.Occurs a₁.big W₁.big (pR ρ X hX D₀ q j' (FB a₀ a₁) σ)
      (fun x => L.big.L.link (.name x)) := by
  have occ₀ := h.occurs₀ hp₀ hr₀ hq hj
  have hkv : ∀ v, a₁.big.P.ctrl v ≠ none →
      Inst.keep h.d₁.big.P ρ.η (Inst.cpy ρ.m' j' v) = some (j', v) := fun v hv =>
    Inst.keep_cpy h.d₁.big.P ρ.η ((h.a₁_root hq hv).trans (congrArg some hj.symm))
  have hgv : ∀ v, a₁.big.P.ctrl v ≠ none →
      Inst.keep h.d₁.big.P ρ.η ((σ.inv.mul Θ₁).g (σ.g v)) = some (j', v) := fun v hv => by
    rw [Residual.tau_g, hp₁.g_agent (hkv v hv) hv]; exact hkv v hv
  -- a place of `p`'s is a node of `a₀`'s residual from `F` on
  have hpF : ∀ u, pR ρ X hX D₀ q j' (FB a₀ a₁) σ = .inl u → FB a₀ a₁ ≤ u := fun u hu => by
    obtain ⟨hW, ha⟩ := occ₀.p_node u hu
    cases Nat.lt_or_ge u (FB a₀ a₁) with
    | inl hlt => exact absurd (h.near₀ hp₀ hr₀ hlt ha) hW
    | inr hge => exact hge
  refine
    { ctrl := ?_, prnt := ?_, prnt_root := ?_, p_node := ?_, p_atomic := ?_, closed := ?_,
      edge := ?_, link := ?_, f_dom := ?_, f_off := ?_, f_edge := ?_, f_name := ?_,
      edge_closed := ?_ }
  · intro v c hc
    have hv : a₁.big.P.ctrl v ≠ none := by rw [hc]; exact fun e => nomatch e
    rw [hr₁.ctrl_keep (hgv v hv)]
    exact sCtrl_new hc
  · intro v u hv hp
    obtain ⟨c, hc⟩ := ParamCase.ex_some hv
    have hu : a₁.big.P.ctrl u ≠ none :=
      a₁.big.P.closed (.inr v) u (fun y e => by cases e; exact hv) hp
    rw [hr₁.prnt_keep_in (hgv v hv) (h.d₁_prnt_new_in hc hp), Residual.sigma_tau,
      hp₁.agent _ _ (hkv u hu) hu]
  · intro v k hv hp
    obtain ⟨c, hc⟩ := ParamCase.ex_some hv
    have hd := h.d₁_prnt_new_top hc hp
    cases hqq : q with
    | inl u =>
        replace hd := hd.trans hqq
        have hu₀ := (h.qnode u hqq).2
        have hu₁ := (h.hyp.q_node u hqq).2.2
        have hq' : Inst.nodeRoot d.big.P u = some j := by rw [hqq] at hq; exact hq
        have hku : Inst.keep h.d₁.big.P ρ.η (Inst.cpy ρ.m' j' u) = some (j', u) :=
          Inst.keep_cpy h.d₁.big.P ρ.η
            (((h.old_root hu₀ hu₁).trans hq').trans (congrArg some hj.symm))
        rw [hr₁.prnt_keep_in (hgv v hv) hd, Residual.sigma_tau, hp₁.far _ _ hku hu₁]
        rfl
    | inr k' =>
        replace hd := hd.trans hqq
        rw [hr₁.prnt_keep_top (hgv v hv) hd]
        rfl
  · intro u hu
    have hge := hpF u hu
    obtain ⟨hW, -⟩ := occ₀.p_node u hu
    exact ⟨by rw [← h.ctrl_far hp₀ hp₁ hr₀ hr₁ hge]; exact hW,
      ge_of_not (fun _ hv => a₁_lt hv) hge⟩
  · intro u c hu hc
    rw [← h.ctrl_far hp₀ hp₁ hr₀ hr₁ (hpF u hu)] at hc
    exact occ₀.p_atomic u c hu hc
  · intro v u hv hp hu
    cases Nat.lt_or_ge v (FB a₀ a₁) with
    | inl hvF =>
        obtain ⟨-, -, hA, -⟩ := hr₁.near_node hp₁ hvF hv
        exact hA
    | inr hvF =>
        have hv₀ : W₀.big.P.ctrl v ≠ none := by rw [h.ctrl_far hp₀ hp₁ hr₀ hr₁ hvF]; exact hv
        have hp₀' : W₀.big.P.prnt (.inr v) = .inl u := by
          rw [h.prnt_far hp₀ hp₁ hr₀ hr₁ hvF]; exact hp
        have := hr₀.prnt_ge hp₀ h.hyp.par hvF hv₀ hp₀'
        have := a₁_lt (a₀ := a₀) (a_node_supp hu)
        omega
  · intro e he
    rw [hr₁.W_edge]
    show (_ || a₁.big.L.edge e) = true
    rw [he, Bool.or_true]
  · intro v i hv
    rw [hr₁.link_inst (hgv v hv)]
    obtain ⟨c, hc⟩ := ParamCase.ex_some hv
    cases Nat.lt_or_ge i (S.ar c) with
    | inl hi =>
        have hvB := h.nhyp.nodes v hv
        show (h.d₁.big.L.link (.port v i)).bind _ = _
        rw [h.d₁_link_new hc hi]
        show D1link ρ X d a₀ a₁ L D₀ (.name (enc (Data.N₁ (ρ := ρ) (X := X)) (Data.B₁ a₁) v i)) = _
        rw [D1link_new (frameB_enc v i) (h.newB_enc hc hi), decV_enc hvB, decI_enc hvB]
        congr 1
    | inr hi =>
        have ha : a₁.big.L.link (.port v i) = none := by
          have := a₁.big.L.dom_port v i
          unfold portB at this
          rw [← a₁.big.ctrl_eq, hc] at this
          replace this : (a₁.big.L.link (.port v i)).isSome = decide (i < S.ar c) := this
          rw [decide_eq_false (Nat.not_lt.2 hi)] at this
          cases e : a₁.big.L.link (.port v i) with
          | none => rfl
          | some l => rw [e] at this; exact nomatch this
        show (h.d₁.big.L.link (.port v i)).bind _ = _
        rw [h.d₁_link_new_out hc (Nat.not_lt.2 hi), ha]; rfl
  · intro x; exact L.big.L.dom_name x
  · intro x e hf
    have := L.big.L.cod_edge _ _ hf
    rw [h.L_open e] at this; exact nomatch this
  · intro x e hf
    have := L.big.L.cod_edge _ _ hf
    rw [h.L_open e] at this; exact nomatch this
  · intro x y hf; exact L.big.L.cod_name _ _ hf
  · intro v i e h₁ hl
    cases hW : W₁.big.P.ctrl v with
    | none => rw [Residual.Res.link_none hW] at hl; exact nomatch hl
    | some c =>
        cases Nat.lt_or_ge v (FB a₀ a₁) with
        | inl hvF =>
            obtain ⟨-, -, hA, -⟩ := hr₁.near_node hp₁ hvF (by rw [hW]; exact fun e => nomatch e)
            exact absurd h₁ hA
        | inr hvF =>
            rw [← h.link_far hp₀ hp₁ hr₀ hr₁ hvF] at hl
            have := h.link_edge_ge hp₀ hr₀ hvF hl
            cases e' : a₁.big.L.edge e with
            | false => rfl
            | true => have := a₁_lt (a₀ := a₀) (a_edge_supp e'); omega

end Data

end Occur

/-! ## A discarded region: the residuals differ by idle edges -/

section Discard

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)}

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q) {Θ₀ Θ₁ σ : Perm}
  {y₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)}
  {y₁ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩)} {W₀ W₁ : BigH S Face.origin K}
  (hp₀ : Residual.Placed ρ d a₀.big.P Θ₀ σ (FB a₀ a₁) h.GB)
  (hp₁ : Residual.Placed ρ h.d₁ a₁.big.P Θ₁ σ (FB a₀ a₁) h.GB)
  (hr₀ : Residual.Res ρ X hX d D₀ (σ.inv.mul Θ₀) σ y₀ W₀)
  (hr₁ : Residual.Res ρ (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX)) h.d₁ h.D₁ (σ.inv.mul Θ₁) σ y₁ W₁)
  {j : Fin (ρ.m + 0)} (hq : QIn d.big.P q j) (hnone : ∀ j' : Fin ρ.m', ρ.η j' ≠ j)
include hq hnone

include hp₀ hr₀ in
/-- With `a₀`'s region discarded, `a₀`'s residual has no node below `F`. -/
theorem none₀ {n : Nat} (hnF : n < FB a₀ a₁) : W₀.big.P.ctrl n = none := by
  cases hW : W₀.big.P.ctrl n with
  | none => rfl
  | some c =>
      obtain ⟨p, hk, hA, e⟩ := hr₀.near_node hp₀ hnF (by rw [hW]; exact fun e => nomatch e)
      have r₁ := (Inst.of_keep d.big.P ρ.η hk).2
      rw [e] at r₁
      exact absurd (Option.some.inj (r₁.symm.trans (h.a₀_root hq hA))) (hnone p.1)

include hp₁ hr₁ in
/-- With the region discarded, the replay's residual has no node below `F`. -/
theorem none₁ {n : Nat} (hnF : n < FB a₀ a₁) : W₁.big.P.ctrl n = none := by
  cases hW : W₁.big.P.ctrl n with
  | none => rfl
  | some c =>
      obtain ⟨p, hk, hA, e⟩ := hr₁.near_node hp₁ hnF (by rw [hW]; exact fun e => nomatch e)
      have r₁ := (Inst.of_keep h.d₁.big.P ρ.η hk).2
      rw [e] at r₁
      exact absurd (Option.some.inj (r₁.symm.trans (h.a₁_root hq hA))) (hnone p.1)

include hp₀ hp₁ hr₀ hr₁ in
/-- **The residuals link alike.** -/
theorem links_eq : W₀.big.L.link = W₁.big.L.link := funext fun pt => by
  cases pt with
  | name x => rw [Residual.Res.link_name, Residual.Res.link_name]
  | port n i =>
      cases Nat.lt_or_ge n (FB a₀ a₁) with
      | inl hnF =>
          rw [Residual.Res.link_none (h.none₀ hp₀ hr₀ hq hnone hnF),
            Residual.Res.link_none (h.none₁ hp₁ hr₁ hq hnone hnF)]
      | inr hnF => exact h.link_far hp₀ hp₁ hr₀ hr₁ hnF i

include hp₀ hr₀ in
/-- **No point of `a₀`'s residual is linked to an edge below `F`**: `a₀`'s
    edges are idle there. -/
theorem unused₀ {e : Nat} (he : e < FB a₀ a₁) : W₀.big.L.usedB e = false := by
  cases hu : W₀.big.L.usedB e with
  | false => rfl
  | true =>
      obtain ⟨pt, hpt⟩ := (W₀.big.L.usedB_iff e).1 hu
      cases pt with
      | name x => rw [Residual.Res.link_name] at hpt; exact nomatch hpt
      | port n i =>
          cases Nat.lt_or_ge n (FB a₀ a₁) with
          | inl hnF =>
              rw [Residual.Res.link_none (h.none₀ hp₀ hr₀ hq hnone hnF)] at hpt
              exact nomatch hpt
          | inr hnF =>
              have := h.link_edge_ge hp₀ hr₀ hnF hpt
              omega

include hp₀ hp₁ hr₀ hr₁ in
/-- **Without their idle edges, the residuals are equal.** -/
theorem lean_eq : W₀.big.lean = W₁.big.lean := by
  have hc : ∀ n, W₀.big.P.ctrl n = W₁.big.P.ctrl n := fun n => by
    cases Nat.lt_or_ge n (FB a₀ a₁) with
    | inl hnF => rw [h.none₀ hp₀ hr₀ hq hnone hnF, h.none₁ hp₁ hr₁ hq hnone hnF]
    | inr hnF => exact h.ctrl_far hp₀ hp₁ hr₀ hr₁ hnF
  have hl := h.links_eq hp₀ hp₁ hr₀ hr₁ hq hnone
  refine Big.ext (PlG.ext (funext hc) (funext fun w => ?_))
    (LiG.ext (funext fun n => ?_) (funext fun e => ?_) hl)
  · cases w with
    | inl s => exact s.elim0
    | inr n =>
        cases Nat.lt_or_ge n (FB a₀ a₁) with
        | inl hnF =>
            show W₀.big.P.prnt (.inr n) = W₁.big.P.prnt (.inr n)
            rw [W₀.big.P.junk n (h.none₀ hp₀ hr₀ hq hnone hnF),
              W₁.big.P.junk n (h.none₁ hp₁ hr₁ hq hnone hnF)]
        | inr hnF => exact h.prnt_far hp₀ hp₁ hr₀ hr₁ hnF
  · show W₀.big.L.ctrl n = W₁.big.L.ctrl n
    rw [← W₀.big.ctrl_eq, ← W₁.big.ctrl_eq]
    exact hc n
  · show (W₀.big.L.edge e && W₀.big.L.usedB e) = (W₁.big.L.edge e && W₁.big.L.usedB e)
    rw [← LiG.usedB_congr hl e]
    cases Nat.lt_or_ge e (FB a₀ a₁) with
    | inl heF => rw [h.unused₀ hp₀ hr₀ hq hnone heF, Bool.and_false, Bool.and_false]
    | inr heF =>
        rw [hr₀.W_edge, hr₁.W_edge, h.D₀_edge]
        change ((ρ.R'.big.L.edge (σ.g e) || a₀.big.L.edge e) && _) =
          ((ρ.R'.big.L.edge (σ.g e) || a₁.big.L.edge e) && _)
        have h₀ : a₀.big.L.edge e = false := by
          cases e' : a₀.big.L.edge e with
          | false => rfl
          | true => have := a₀_lt (a₁ := a₁) (a_edge_supp e'); omega
        have h₁ : a₁.big.L.edge e = false := by
          cases e' : a₁.big.L.edge e with
          | false => rfl
          | true => have := a₁_lt (a₀ := a₀) (a_edge_supp e'); omega
        rw [h₀, h₁]

end Data

end Discard

/-! ## B7: the residuals -/

section B7

variable {I K : Face} {ρ : PRule S} {X : NSet} {hX : ρ.J.names.Disjoint X}
  {d : BigH S Face.origin (Face.tensor ⟨ρ.m, NSet.empty⟩ ⟨0, X⟩)}
  {r₀ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {a₀ a₁ : BigH S Face.origin I}
  {L : BigH S I K} {D₀ : BigH S (Face.tensor ρ.J ⟨0, X⟩) K} {x₀ x₁ : BigH S Face.origin K}
  {q : Nat ⊕ Fin (ρ.m + 0)}

namespace Data

variable (h : Data ρ X hX d r₀ a₀ a₁ L D₀ x₀ x₁ q)
include h

/-- **B7, a copied region** (TR-580 Thm 13.7, Case 3, for a linear rule):
    when `a₀`'s region is copied, as the copy `j'`, the residual `y₀` of
    `a₀`'s transition is `G ∘ a₀` up to `≏`, and the replay by `a₁` has the
    residual `G ∘ a₁`, for one context `G`. -/
theorem resid_once (hlin : ρ.Linear) {j : Fin (ρ.m + 0)} (hq : QIn d.big.P q j)
    {j' : Fin ρ.m'} (hj : ρ.η j' = j) {τ σ : Perm}
    {y : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {y₀ : BigH S Face.origin K}
    (hy : (BIGH S).Comp (ρ.reactumX X hX) ((BigH.inst ρ.η d).tr τ) y)
    (hy₀ : (BIGH S).Comp D₀ (y.tr σ) y₀) :
    ∃ (τ₁ σ₁ : Perm) (y₁ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩))
      (a₁' : BigH S Face.origin K) (G : BigH S I K) (z₀ : BigH S Face.origin K),
      (BIGH S).Comp (ρ.reactumX (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX)))
        ((BigH.inst ρ.η h.d₁).tr τ₁) y₁ ∧
      (BIGH S).Comp h.D₁ (y₁.tr σ₁) a₁' ∧
      (∃ π : Perm, y₀.tr π = z₀) ∧ (BIGH S).Comp G a₀ z₀ ∧ (BIGH S).Comp G a₁ a₁' := by
  obtain ⟨σ', hσ'⟩ := Residual.exists_shift ρ.R'.big.L.supp ρ.R'.big.L.bound (FB a₀ a₁ + h.GB)
    (fun x hx => ρ.R'.big.L.lt_bound hx)
  obtain ⟨Θ₀, hp₀⟩ := h.placed₀ hlin hσ'
  obtain ⟨Θ₁, hp₁⟩ := h.placed₁ hlin hσ'
  obtain ⟨y₀', W₀, hr₀⟩ := h.res₀ hp₀
  obtain ⟨y₁', W₁, hr₁⟩ := h.res₁ hp₁
  have occ₀ := h.occurs₀ hp₀ hr₀ hq hj
  have occ₁ := h.occurs₁ hp₀ hp₁ hr₀ hr₁ hq hj
  exact ⟨σ'.inv.mul Θ₁, σ', y₁', W₁, Cut.cutH occ₀, W₀, hr₁.hy, hr₁.hW,
    Residual.suppEquiv_res hy hy₀ hr₀.hy hr₀.hW, Cut.comp_cutH occ₀,
    Cut.comp_cutH_eq occ₀ occ₁ (h.off_eq hp₀ hp₁ hr₀ hr₁) (h.cPrnt_eq hp₀ hp₁ hr₀ hr₁ _)
      (h.cEdge_eq hp₀ hr₀ hr₁) (h.cLink_eq hp₀ hp₁ hr₀ hr₁ _)⟩

/-- **B7, a discarded region** (TR-580 Thm 13.7, Case 3, for a linear
    rule): when no copy is made of `a₀`'s region, the residual `y₀` of
    `a₀`'s transition and a residual of the replay by `a₁` are
    lean-support equivalent: they differ only in idle edges, `a₀`'s and
    `a₁`'s. -/
theorem resid_discard (hlin : ρ.Linear) {j : Fin (ρ.m + 0)} (hq : QIn d.big.P q j)
    (hnone : ∀ j' : Fin ρ.m', ρ.η j' ≠ j) {τ σ : Perm}
    {y : BigH S Face.origin (Face.tensor ρ.J ⟨0, X⟩)} {y₀ : BigH S Face.origin K}
    (hy : (BIGH S).Comp (ρ.reactumX X hX) ((BigH.inst ρ.η d).tr τ) y)
    (hy₀ : (BIGH S).Comp D₀ (y.tr σ) y₀) :
    ∃ (τ₁ σ₁ : Perm) (y₁ : BigH S Face.origin (Face.tensor ρ.J ⟨0, X₁ ρ X d a₀ a₁⟩))
      (a₁' : BigH S Face.origin K),
      (BIGH S).Comp (ρ.reactumX (X₁ ρ X d a₀ a₁) (hX₁ (hX := hX)))
        ((BigH.inst ρ.η h.d₁).tr τ₁) y₁ ∧
      (BIGH S).Comp h.D₁ (y₁.tr σ₁) a₁' ∧ y₀.big.LeanEquiv a₁'.big := by
  obtain ⟨σ', hσ'⟩ := Residual.exists_shift ρ.R'.big.L.supp ρ.R'.big.L.bound (FB a₀ a₁ + h.GB)
    (fun x hx => ρ.R'.big.L.lt_bound hx)
  obtain ⟨Θ₀, hp₀⟩ := h.placed₀ hlin hσ'
  obtain ⟨Θ₁, hp₁⟩ := h.placed₁ hlin hσ'
  obtain ⟨y₀', W₀, hr₀⟩ := h.res₀ hp₀
  obtain ⟨y₁', W₁, hr₁⟩ := h.res₁ hp₁
  obtain ⟨π, hπ⟩ := Residual.suppEquiv_res hy hy₀ hr₀.hy hr₀.hW
  refine ⟨σ'.inv.mul Θ₁, σ', y₁', W₁, hr₁.hy, hr₁.hW, ?_⟩
  exact (Big.LeanEquiv.of_tr π (congrArg BigH.big hπ)).trans
    ⟨Perm.one, (Big.tr_fix_eq Perm.one _ (fun _ _ => rfl)).trans
      (h.lean_eq hp₀ hp₁ hr₀ hr₁ hq hnone)⟩

end Data

end B7

end Replay

end Bigraph.Concrete

