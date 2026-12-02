/-
  **The occurrence checker** (statements S2 / S2e).

  A matcher (untrusted, not here) proposes an OCCURRENCE CERTIFICATE: the
  rule, the names `X` its parameter links to, the context `D`, the parameter
  `d`, and a renumbering of the support.  `Occ.check` recomputes
  `D ∘ ((R ⊗ id_X) ∘ d)` on data, compares it with the agent under the
  renumbering, checks every side condition (the rule's check and family
  membership, `D` active, `d` discrete, the faces), and computes the result
  `D ∘ ((R' ⊗ id_X) ∘ η̄(d))`.

  **(S2)** If the check passes, the agent REACTS to the result in the
  library's bigraphical reactive system `BRS (rulesOf fam)`, by `WRS.React`
  (TR-580 Def 4.3).  Soundness only: the checker never claims a reaction the
  library does not have.  That a matcher finds every reaction is a separate
  statement: PROVED for `Match.step` on a finite rule list under guard G1
  (`Bigraph.Logic.cocc_G1`), OPEN otherwise (see the header of
  `Match.lean`).
-/
import BigraphSim.Rule

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

/-- Two lists with the same members. -/
def sameB (l l' : List Nat) : Bool := l.all l'.contains && l'.all l.contains

theorem same_of {l l' : List Nat} (h : sameB l l' = true) : ∀ x, l.contains x = l'.contains x := by
  unfold sameB at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  intro x
  cases ha : l.contains x with
  | true => exact (h.1 x (List.contains_iff_mem.mp ha)).symm
  | false =>
      cases hb : l'.contains x with
      | false => rfl
      | true => have := h.2 x (List.contains_iff_mem.mp hb); rw [ha] at this; cases this

/-- **An occurrence certificate.** -/
structure Occ (Ctrl : Type) where
  rule : RuleD Ctrl
  names : List Nat
  ctx : BD Ctrl
  param : BD Ctrl
  ren : Ren

namespace Occ

variable {Ctrl : Type} (S : Sig Ctrl) (fam : RuleD Ctrl → Bool)
  (a : BD Ctrl) (o : Occ Ctrl)

/-- `R ⊗ id_X`. -/
def redexX : BD Ctrl := o.rule.redex.tensorId o.names
/-- `R' ⊗ id_X`. -/
def reactumX : BD Ctrl := o.rule.reactum.tensorId o.names
/-- The ground redex `(R ⊗ id_X) ∘ d`. -/
def redexG : BD Ctrl := o.redexX.comp o.param
/-- The instance `η̄(d)`. -/
def inst : BD Ctrl := o.param.inst o.rule.eta
/-- The ground reactum `(R' ⊗ id_X) ∘ η̄(d)`. -/
def reactumG : BD Ctrl := o.reactumX.comp o.inst
/-- The matched agent `D ∘ ((R ⊗ id_X) ∘ d)`, before renumbering. -/
def whole : BD Ctrl := o.ctx.comp o.redexG
/-- **The result** `D ∘ ((R' ⊗ id_X) ∘ η̄(d))`. -/
def result : BD Ctrl := o.ctx.comp o.reactumG

/-- **The check.** -/
def check [DecidableEq Ctrl] : Bool :=
  -- the rule
  fam o.rule && o.rule.check S &&
  o.names.all (fun x => !o.rule.redex.outer.contains x) && decide o.names.Nodup &&
  -- the parameter `d : ε → ⟨m, X⟩`, discrete
  o.param.check S && o.param.discrete && o.param.sites.isEmpty && o.param.inner.isEmpty &&
  o.param.width == o.rule.m && sameB o.param.outer o.names &&
  -- the redex side
  o.redexX.check S && o.redexG.check S &&
  -- the context `D : J ⊗ ⟨0, X⟩ → I`, active
  o.ctx.check S && o.ctx.active S && o.ctx.sites.length == o.rule.redex.width &&
  sameB (o.ctx.inner.map (·.1)) (o.rule.redex.outer ++ o.names) &&
  o.ctx.width == a.width && sameB o.ctx.outer a.outer &&
  -- the match, up to renumbering
  o.whole.check S && o.ren.check o.whole.n && o.whole.perm o.ren == a &&
  -- the reactum side
  o.inst.check S && (o.param.instRen o.rule.eta).check (o.param.instBound o.rule.eta) &&
  o.reactumX.check S && o.reactumG.check S && o.result.check S

/-- **The occurrence checker**: the result, if the certificate checks. -/
def checkOcc [DecidableEq Ctrl] : Option (BD Ctrl) := if o.check S fam a then some o.result else none

variable {S fam a o}

/-- What `check` establishes. -/
structure Ok (S : Sig Ctrl) (fam : RuleD Ctrl → Bool) (a : BD Ctrl) (o : Occ Ctrl) : Prop where
  fam : fam o.rule = true
  rule : o.rule.check S = true
  names : ∀ x ∈ o.names, o.rule.redex.outer.contains x = false
  namesNodup : o.names.Nodup
  param : o.param.check S = true
  discrete : o.param.discrete = true
  pSites : o.param.sites = []
  pInner : o.param.inner = []
  pWidth : o.param.width = o.rule.m
  pOuter : ∀ x, o.param.outer.contains x = o.names.contains x
  redexX : o.redexX.check S = true
  redexG : o.redexG.check S = true
  ctx : o.ctx.check S = true
  active : o.ctx.active S = true
  cSites : o.ctx.sites.length = o.rule.redex.width
  cInner : ∀ x, (o.ctx.inner.map (·.1)).contains x = (o.rule.redex.outer ++ o.names).contains x
  cWidth : o.ctx.width = a.width
  cOuter : ∀ y, o.ctx.outer.contains y = a.outer.contains y
  whole : o.whole.check S = true
  ren : o.ren.check o.whole.n = true
  match_ : o.whole.perm o.ren = a
  inst : o.inst.check S = true
  instRen : (o.param.instRen o.rule.eta).check (o.param.instBound o.rule.eta) = true
  reactumX : o.reactumX.check S = true
  reactumG : o.reactumG.check S = true
  result : o.result.check S = true

theorem ok_of_check [DecidableEq Ctrl] (h : o.check S fam a = true) : Ok S fam a o := by
  unfold check at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h3n⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩ := h
  exact ⟨h1, h2, h3, h3n, h4, h5, h6, h7, h8, same_of h9, h10, h11, h12, h13, h14, same_of h15, h16,
    same_of h17, h18, h19, h20, h21, h22, h23, h24, h25⟩

/-! ## The faces -/

section Faces

variable (ok : Ok S fam a o)
include ok

theorem fits_param :
    o.param.Fits Face.origin ((⟨o.rule.m, NSet.empty⟩ : Face).tensor ⟨0, nset o.names⟩) where
  sites := by rw [ok.pSites]; rfl
  inner := fun _ => by rw [ok.pInner]; rfl
  width := ok.pWidth
  outer := fun y => by
    show (false || o.names.contains y) = _
    rw [Bool.false_or, ok.pOuter]

theorem fits_redexX :
    o.redexX.Fits ((⟨o.rule.m, NSet.empty⟩ : Face).tensor ⟨0, nset o.names⟩)
      (o.rule.J.tensor ⟨0, nset o.names⟩) :=
  BD.tensorId_fits (RuleD.redex_fits ok.rule) o.names

theorem fits_redexG : o.redexG.Fits Face.origin (o.rule.J.tensor ⟨0, nset o.names⟩) :=
  BD.comp_fits (fits_param ok) (fits_redexX ok)

theorem fits_ctx : o.ctx.Fits (o.rule.J.tensor ⟨0, nset o.names⟩) a.outFace where
  sites := ok.cSites
  inner := fun x => by
    show ((nset o.rule.redex.outer).mem x || (nset o.names).mem x) = _
    rw [ok.cInner x, List.contains_append]; rfl
  width := ok.cWidth
  outer := fun y => (ok.cOuter y).symm

theorem fits_whole : o.whole.Fits Face.origin a.outFace :=
  BD.comp_fits (fits_redexG ok) (fits_ctx ok)

theorem fits_inst :
    o.inst.Fits Face.origin ((⟨o.rule.m', NSet.empty⟩ : Face).tensor ⟨0, nset o.names⟩) where
  sites := rfl
  inner := fun _ => rfl
  width := (RuleD.ok_of_check ok.rule).len
  outer := fun y => by
    show (false || o.names.contains y) = o.param.outer.contains y
    rw [Bool.false_or, ok.pOuter]

theorem fits_reactumX :
    o.reactumX.Fits ((⟨o.rule.m', NSet.empty⟩ : Face).tensor ⟨0, nset o.names⟩)
      (o.rule.J.tensor ⟨0, nset o.names⟩) :=
  BD.tensorId_fits (RuleD.reactum_fits ok.rule) o.names

theorem fits_reactumG : o.reactumG.Fits Face.origin (o.rule.J.tensor ⟨0, nset o.names⟩) :=
  BD.comp_fits (fits_inst ok) (fits_reactumX ok)

theorem fits_result : o.result.Fits Face.origin a.outFace :=
  BD.comp_fits (fits_reactumG ok) (fits_ctx ok)

/-- The rule's outer names and `X` are disjoint. -/
theorem names_disjoint : o.rule.J.names.Disjoint (nset o.names) := fun x ⟨h1, h2⟩ => by
  have h1' : o.rule.redex.outer.contains x = true := h1
  rw [ok.names x (List.contains_iff_mem.mp h2)] at h1'
  cases h1'

end Faces

/-- An agent fits `ε → I`. -/
theorem agent_fits {a : BD Ctrl} (has : a.sites = []) (hai : a.inner = []) :
    a.Fits Face.origin a.outFace where
  sites := by rw [has]; rfl
  inner := fun _ => by rw [hai]; rfl
  width := rfl
  outer := fun _ => rfl

/-- `(σ ∘ L⁻¹) ∘ L = σ`. -/
theorem mul_inv_mul (σ L : Perm) : (σ.mul L.inv).mul L = σ := by
  cases σ with
  | mk f g fg gf =>
      show Perm.mk _ _ _ _ = Perm.mk f g fg gf
      congr 1
      · funext n; show f (L.g (L.f n)) = f n; rw [L.gf]
      · funext n; show L.g (L.f (g n)) = g n; rw [L.gf]

/-! ## S2: soundness -/

/-- **(S2) The occurrence checker is sound.**  If the certificate `o` checks
    against the agent `a`, then `a` reacts to `o.result` in the library's
    bigraphical reactive system of the family's rules. -/
theorem sound [DecidableEq Ctrl] (ha : a.check S = true) (has : a.sites = []) (hai : a.inner = [])
    (h : o.check S fam a = true) :
    (BRS (rulesOf (S := S) (fun r => fam r = true))).React
      (BD.toBigAt Face.origin a.outFace a ha (agent_fits has hai))
      (BD.toBigAt Face.origin a.outFace o.result (ok_of_check h).result
        (fits_result (ok_of_check h))) := by
  have ok := ok_of_check h
  have rok := RuleD.ok_of_check ok.rule
  -- the rule, as the library's
  have hρ : rulesOf (S := S) (fun r => fam r = true) (RuleD.toPRule ok.rule) :=
    ⟨o.rule, ok.rule, ok.fam, rfl⟩
  have hX := names_disjoint ok
  have eRx : (RuleD.toPRule ok.rule).redexX (nset o.names) hX =
      BD.toBigAt _ _ o.redexX ok.redexX (fits_redexX ok) :=
    (BD.tensorId_sound rok.redex (RuleD.redex_fits ok.rule) o.names _ hX ok.redexX).symm
  have eR'x : (RuleD.toPRule ok.rule).reactumX (nset o.names) hX =
      BD.toBigAt _ _ o.reactumX ok.reactumX (fits_reactumX ok) :=
    (BD.tensorId_sound rok.reactum (RuleD.reactum_fits ok.rule) o.names _ hX ok.reactumX).symm
  -- the four compositions, from S1c
  have h1 := BD.comp_sound ok.param ok.redexX (fits_param ok) (fits_redexX ok) ok.redexG
  have h2 := BD.comp_sound ok.redexG ok.ctx (fits_redexG ok) (fits_ctx ok) ok.whole
  have h3 := BD.comp_sound ok.inst ok.reactumX (fits_inst ok) (fits_reactumX ok) ok.reactumG
  have h4 := BD.comp_sound ok.reactumG ok.ctx (fits_reactumG ok) (fits_ctx ok) ok.result
  -- the match, from S2a
  have hm := ok.match_
  subst hm
  have eA := BD.perm_sound ok.whole (fits_whole ok) ok.ren ha
  -- the instance, from S2c
  have eI := BD.inst_sound' ok.param (fits_param ok) rok.lt ok.instRen ok.discrete
    (RuleD.toPRule ok.rule).η rok.len (fun _ => rfl) ok.inst (fits_inst ok)
  -- abbreviations
  generalize hρr : o.ren.perm o.whole.n ok.ren = ρr at eA
  generalize hτ1 : (o.param.instRen o.rule.eta).perm _ ok.instRen = τ1 at eI
  -- the translated parameter
  have hdisc := BD.discrete_tr (BD.discrete_sound ok.param (fits_param ok) ok.discrete)
    (rot o.redexX.n o.param.n)
  have e0 := BigH.inst_tr (RuleD.toPRule ok.rule).η
    (BD.toBigAt _ _ o.param ok.param (fits_param ok)) (rot o.redexX.n o.param.n)
  have hinst : (BigH.inst (RuleD.toPRule ok.rule).η
      ((BD.toBigAt _ _ o.param ok.param (fits_param ok)).tr (rot o.redexX.n o.param.n))).tr
        (((rot o.reactumX.n o.inst.n).mul τ1).mul
          (Inst.liftPerm (RuleD.toPRule ok.rule).m' (rot o.redexX.n o.param.n)).inv) =
      (BD.toBigAt _ _ o.inst ok.inst (fits_inst ok)).tr (rot o.reactumX.n o.inst.n) := by
    refine (congrArg (BigH.tr _) e0).trans ?_
    rw [BigH.tr_tr, mul_inv_mul, ← BigH.tr_tr]
    exact congrArg (BigH.tr _) eI.symm
  have hRule : (BRS (rulesOf (S := S) (fun r => fam r = true))).Rule
      ((BD.toBigAt _ _ o.redexG ok.redexG (fits_redexG ok)).tr (ρr.mul (rot o.ctx.n o.redexG.n)))
      ((BD.toBigAt _ _ o.reactumG ok.reactumG (fits_reactumG ok)).tr
        (ρr.mul (rot o.ctx.n o.reactumG.n))) :=
    ⟨_, .mk hρ hX hdisc (by rw [eRx]; exact h1) _ (by rw [eR'x, hinst]; exact h3)
      (ρr.mul (rot o.ctx.n o.redexG.n)) (ρr.mul (rot o.ctx.n o.reactumG.n)) rfl rfl
      (fun _ => rfl)⟩
  refine ⟨_, _, _, (BD.toBigAt _ _ o.ctx ok.ctx (fits_ctx ok)).tr ρr,
    (BD.toBigAt _ _ o.result ok.result (fits_result ok)).tr ρr, hRule, ?_, ?_, ?_, ⟨ρr, rfl⟩⟩
  · intro i
    exact ((BRS _).act_tr ρr _ i).mpr (BD.active_sound ok.ctx (fits_ctx ok) ok.active i)
  · have := (BRS (rulesOf (S := S) (fun r => fam r = true))).tr_comp ρr h2
    rw [eA]
    exact (BigH.tr_tr _ _ _) ▸ this
  · have := (BRS (rulesOf (S := S) (fun r => fam r = true))).tr_comp ρr h4
    exact (BigH.tr_tr _ _ _) ▸ this

end Occ

end BigraphSim


/-! ## Test: one certified reaction on `good` -/

namespace BigraphSim.Test

open Bigraph Bigraph.Concrete BigraphSim

/-- A rule adding a `k`, on a fresh edge, to a room: `room.□₀ → room.(k ∣ □₀)`. -/
def addK : RuleD T where
  redex := ⟨1, [.node 0], [.node .room (.root 0) []], [], []⟩
  reactum := ⟨1, [.node 0], [.node .room (.root 0) [], .node .k (.node 0) [.edge 2], .edge], [], []⟩
  eta := [0]

/-- Its occurrence in `good`: the parameter is the two `k`s on the names 5
    and 6 (discrete), and the context closes 5 and 6 onto one edge. -/
def occ1 : Occ T where
  rule := addK
  names := [5, 6]
  ctx := ⟨1, [.root 0], [.edge], [(5, .edge 0), (6, .edge 0)], []⟩
  param := ⟨1, [], [.node .k (.root 0) [.name 5], .node .k (.root 0) [.name 6]], [], [5, 6]⟩
  ren := ⟨[3, 0, 1, 2], [1, 2, 3, 0]⟩

example : occ1.check sig (fun _ => true) good = true := by decide
/-- The result: the edge, the room, the new `k` on its own edge, the old two. -/
example : occ1.result = ⟨1, [], [.edge, .node .room (.root 0) [], .node .k (.node 1) [.edge 3], .edge,
    .node .k (.node 1) [.edge 0], .node .k (.node 1) [.edge 0]], [], []⟩ := by decide
/-- The wrong renumbering is refused. -/
example : ({ occ1 with ren := ⟨[0, 1, 2, 3], [0, 1, 2, 3]⟩ } : Occ T).check sig (fun _ => true) good =
    false := by decide

theorem occ1_ok : Occ.Ok sig (fun _ => true) good occ1 := Occ.ok_of_check (by decide)

/-- **S2 on the example**: `good` reacts, in the library's BRS, to the result. -/
example : (BRS (rulesOf (S := sig) (fun r => (fun _ => true : RuleD T → Bool) r = true))).React
    (BD.toBigAt Face.origin good.outFace good (by decide) (Occ.agent_fits rfl rfl))
    (BD.toBigAt Face.origin good.outFace occ1.result occ1_ok.result (Occ.fits_result occ1_ok)) :=
  Occ.sound (by decide) rfl rfl (by decide)

end BigraphSim.Test
