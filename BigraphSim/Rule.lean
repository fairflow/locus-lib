/-
  **Reaction rules as data, and linearity** (statement
  S2c; a standing rule of this development since 2026-10-03: every rule LINEAR).

  A `RuleD` is a parametric rule on data: a redex, a reactum and `η` as a
  list.  Its check asks that both bigraphs be good, that they meet at the
  same outer face, that neither has inner names, and that `η` send the
  reactum's sites to the redex's sites INJECTIVELY (`eta.Nodup`).  A checked
  `RuleD` is a library `PRule`, and every such rule is `PRule.Linear`, so
  the library's adequacy result for linear rules applies to every BigraphSim
  reactive system with no side argument.
-/
import BigraphSim.Inst

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

/-- **A parametric reaction rule, on data.** -/
structure RuleD (Ctrl : Type) where
  redex : BD Ctrl
  reactum : BD Ctrl
  /-- `eta[j]` is the redex site whose parameter reactum site `j` receives. -/
  eta : List Nat
  deriving DecidableEq

namespace RuleD

variable {Ctrl : Type} (S : Sig Ctrl) (r : RuleD Ctrl)

/-- The redex's inner width `m`. -/
def m : Nat := r.redex.sites.length

/-- The reactum's inner width `m'`. -/
def m' : Nat := r.reactum.sites.length

/-- The common outer face `J`. -/
def J : Face := r.redex.outFace

/-- **The check**: both sides good; no inner names; the same outer width and
    names; `η` of length `m'`, into `m`, and injective. -/
def check : Bool :=
  r.redex.check S && r.reactum.check S &&
  r.redex.inner.isEmpty && r.reactum.inner.isEmpty &&
  r.reactum.width == r.redex.width &&
  r.redex.outer.all r.reactum.outer.contains && r.reactum.outer.all r.redex.outer.contains &&
  r.eta.length == r.m' && r.eta.all (fun x => decide (x < r.m)) && decide r.eta.Nodup

variable {S r}

/-- What `check` establishes. -/
structure Ok (S : Sig Ctrl) (r : RuleD Ctrl) : Prop where
  redex : r.redex.check S = true
  reactum : r.reactum.check S = true
  redexInner : r.redex.inner = []
  reactumInner : r.reactum.inner = []
  width : r.reactum.width = r.redex.width
  outer : ∀ y, r.redex.outer.contains y = r.reactum.outer.contains y
  len : r.eta.length = r.m'
  lt : ∀ x ∈ r.eta, x < r.m
  nodup : r.eta.Nodup

theorem ok_of_check (h : r.check S = true) : Ok S r := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun y => ?_, h8, h9, h10⟩
  cases ha : r.redex.outer.contains y with
  | true => exact (h6 y (List.contains_iff_mem.mp ha)).symm
  | false =>
      cases hb : r.reactum.outer.contains y with
      | false => rfl
      | true =>
          have := h7 y (List.contains_iff_mem.mp hb)
          rw [ha] at this; cases this

theorem redex_fits (h : r.check S = true) : r.redex.Fits ⟨r.m, NSet.empty⟩ r.J where
  sites := rfl
  inner := fun x => by rw [(ok_of_check h).redexInner]; rfl
  width := rfl
  outer := fun _ => rfl

theorem reactum_fits (h : r.check S = true) : r.reactum.Fits ⟨r.m', NSet.empty⟩ r.J where
  sites := rfl
  inner := fun x => by rw [(ok_of_check h).reactumInner]; rfl
  width := (ok_of_check h).width
  outer := fun y => (ok_of_check h).outer y

/-- `η` as a map of finite ordinals. -/
def etaFin (h : r.check S = true) : Fin r.m' → Fin r.m := fun j =>
  have hj : j.val < r.eta.length := by rw [(ok_of_check h).len]; exact j.isLt
  ⟨r.eta[j.val], (ok_of_check h).lt _ (List.getElem_mem hj)⟩

/-- **A checked rule, as the library's parametric rule.** -/
def toPRule (h : r.check S = true) : PRule S where
  m := r.m
  m' := r.m'
  J := r.J
  R := BD.toBigAt _ _ r.redex (ok_of_check h).redex (redex_fits h)
  R' := BD.toBigAt _ _ r.reactum (ok_of_check h).reactum (reactum_fits h)
  η := etaFin h

/-- **Every checked rule is linear.** -/
theorem toPRule_linear (h : r.check S = true) : (toPRule h).Linear := by
  intro i j e
  have e' : r.eta[i.val]'(by rw [(ok_of_check h).len]; exact i.isLt) =
      r.eta[j.val]'(by rw [(ok_of_check h).len]; exact j.isLt) :=
    congrArg Fin.val e
  exact Fin.ext ((List.getElem_inj (ok_of_check h).nodup).mp e')

end RuleD

/-- **The parametric rules of a family of rule data**: the checked members. -/
def rulesOf {Ctrl : Type} {S : Sig Ctrl} (fam : RuleD Ctrl → Prop) : PRule S → Prop :=
  fun ρ => ∃ (r : RuleD Ctrl) (h : r.check S = true), fam r ∧ ρ = RuleD.toPRule h

/-- **The standing rule, discharged: every rule of a BigraphSim family is
    linear.** -/
theorem rulesOf_linear {Ctrl : Type} {S : Sig Ctrl} {fam : RuleD Ctrl → Prop} {ρ : PRule S}
    (h : rulesOf fam ρ) : ρ.Linear := by
  obtain ⟨r, hr, -, rfl⟩ := h
  exact RuleD.toPRule_linear hr

end BigraphSim


/-! ## Tests -/

namespace BigraphSim.Test

open BigraphSim

/-- A parameter with two regions: a room holding a `k` on the name `5`, and a
    `k` on the name `6`. -/
def par2 : BD T :=
  ⟨2, [], [.node .room (.root 0) [], .node .k (.node 0) [.name 5], .node .k (.root 1) [.name 6]],
    [], [5, 6]⟩

example : par2.check sig = true ∧ par2.discrete = true := by decide
/-- The regions swapped: copy 0 is region 1, copy 1 is region 0. -/
example : par2.inst [1, 0] = ⟨2, [], [.node .k (.root 0) [.name 6], .node .room (.root 1) [],
    .node .k (.node 1) [.name 5]], [], [5, 6]⟩ := by decide
example : (par2.inst [1, 0]).check sig = true := by decide
example : (par2.instRen [1, 0]).check (par2.instBound [1, 0]) = true := by decide
/-- Region 1 discarded. -/
example : par2.inst [0] = ⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) [.name 5]], [],
    [5, 6]⟩ := by decide

/-- A rule moving the contents of a room out of it: `room.□₀ → □₀ ∣ room.k`
    is not hard (an empty room), so: `room.(k ∣ □₀) → room.(k) ∣ □₀`, with
    the two `k` ports closed by an edge each. -/
def outRule : RuleD T where
  redex := ⟨1, [.node 0], [.node .room (.root 0) [], .node .k (.node 0) [.edge 2], .edge], [], []⟩
  reactum := ⟨1, [.root 0], [.node .room (.root 0) [], .node .k (.node 0) [.edge 2], .edge], [], []⟩
  eta := [0]

example : outRule.check sig = true := by decide
/-- The same rule copying its parameter twice is refused: not linear. -/
example : ({ outRule with
    reactum := ⟨1, [.root 0, .root 0], [.node .room (.root 0) [], .node .k (.node 0) [.edge 2],
      .edge], [], []⟩, eta := [0, 0] } : RuleD T).check sig = false := by decide

end BigraphSim.Test
