/-
  **Renumbering on data** (statement S2a).

  A match finds a redex anywhere in an agent, but data composition
  (`Comp.lean`) puts the parts of `D ∘ r` in a fixed order.  So a certificate
  carries a renumbering of the support, and the checker compares the agent
  with the renumbered composite.  A renumbering of `[0, n)` is given in both
  directions (`fwd`, `bwd`) and CHECKED to be a bijection, each direction
  undoing the other, so no counting argument is needed.

  (S2a) is proved against the library's support translation `BigH.tr`: the
  bigraph built from `d.perm ρ` is `(toBigAt d).tr ρ̂`, with `ρ̂` the
  renumbering extended by the identity.
-/
import BigraphSim.Comp

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

/-- **A renumbering**: `fwd[i]` is the new number of `i`, `bwd[j]` the old
    number of `j`. -/
structure Ren where
  fwd : List Nat
  bwd : List Nat
  deriving DecidableEq

namespace Ren

/-- The forward map, the identity beyond the list. -/
def fn (ρ : Ren) (u : Nat) : Nat := (ρ.fwd[u]?).getD u

/-- The backward map, the identity beyond the list. -/
def bn (ρ : Ren) (u : Nat) : Nat := (ρ.bwd[u]?).getD u

/-- **The check**: both lists have length `n`, their entries lie below `n`,
    and each undoes the other. -/
def check (ρ : Ren) (n : Nat) : Bool :=
  ρ.fwd.length == n && ρ.bwd.length == n &&
  (List.range n).all (fun i => decide (ρ.fn i < n) && decide (ρ.bn i < n) &&
    ρ.bn (ρ.fn i) == i && ρ.fn (ρ.bn i) == i)

variable {ρ : Ren} {n : Nat}

theorem check_spec (h : ρ.check n = true) :
    ρ.fwd.length = n ∧ ρ.bwd.length = n ∧
      ∀ i, i < n → ρ.fn i < n ∧ ρ.bn i < n ∧ ρ.bn (ρ.fn i) = i ∧ ρ.fn (ρ.bn i) = i := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, fun i hi => by
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h3 i hi
    exact ⟨a, b, c, d⟩⟩

theorem fn_ge (h : ρ.check n = true) {u : Nat} (hu : n ≤ u) : ρ.fn u = u := by
  unfold fn; rw [List.getElem?_eq_none (by rw [(check_spec h).1]; exact hu)]; rfl

theorem bn_ge (h : ρ.check n = true) {u : Nat} (hu : n ≤ u) : ρ.bn u = u := by
  unfold bn; rw [List.getElem?_eq_none (by rw [(check_spec h).2.1]; exact hu)]; rfl

/-- **The renumbering as a permutation of `ℕ`.** -/
def perm (ρ : Ren) (n : Nat) (h : ρ.check n = true) : Perm where
  f := ρ.fn
  g := ρ.bn
  fg := fun u => by
    rcases Nat.lt_or_ge u n with hu | hu
    · exact ((check_spec h).2.2 u hu).2.2.2
    · rw [bn_ge h hu, fn_ge h hu]
  gf := fun u => by
    rcases Nat.lt_or_ge u n with hu | hu
    · exact ((check_spec h).2.2 u hu).2.2.1
    · rw [fn_ge h hu, bn_ge h hu]

end Ren

namespace BD

variable {Ctrl : Type} (ρ : Ren)

/-- A link, renumbered. -/
def renLk : Lk → Lk
  | .edge e => .edge (ρ.fn e)
  | .name y => .name y

/-- A parent, renumbered. -/
def renPar : Par → Par
  | .node u => .node (ρ.fn u)
  | .root r => .root r

/-- An item, renumbered. -/
def renItem : Item Ctrl → Item Ctrl
  | .node c p ls => .node c (renPar ρ p) (ls.map (renLk ρ))
  | .edge => .edge

/-- **The description renumbered along `ρ`**: the new item `j` is the old item
    `ρ.bwd[j]`, with every node and edge it mentions renumbered. -/
def perm (d : BD Ctrl) : BD Ctrl where
  width := d.width
  sites := d.sites.map (renPar ρ)
  items := ρ.bwd.map (fun i => renItem ρ (d.items[i]?.getD .edge))
  inner := d.inner.map (fun x => (x.1, renLk ρ x.2))
  outer := d.outer

variable {ρ}

theorem ictrl_ren (o : Option (Item Ctrl)) : ictrl (o.map (renItem ρ)) = ictrl o := by
  cases o with
  | none => rfl
  | some i => cases i <;> rfl
theorem iedge_ren (o : Option (Item Ctrl)) : iedge (o.map (renItem ρ)) = iedge o := by
  cases o with
  | none => rfl
  | some i => cases i <;> rfl
theorem ipar_ren (o : Option (Item Ctrl)) :
    ipar (o.map (renItem ρ)) = (ipar o).map (renPar ρ) := by
  cases o with
  | none => rfl
  | some i => cases i <;> rfl
theorem iports_ren (o : Option (Item Ctrl)) :
    iports (o.map (renItem ρ)) = (iports o).map (List.map (renLk ρ)) := by
  cases o with
  | none => rfl
  | some i => cases i <;> rfl

variable {d : BD Ctrl}

/-- **The renumbered item `v` is the old item `ρ⁻¹ v`, renumbered.** -/
theorem perm_item (hρ : ρ.check d.n = true) (v : Nat) :
    (d.perm ρ).items[v]? = (d.items[ρ.bn v]?).map (renItem ρ) := by
  obtain ⟨-, hb, hs⟩ := Ren.check_spec hρ
  show (ρ.bwd.map _)[v]? = _
  rw [List.getElem?_map]
  rcases Nat.lt_or_ge v d.n with hv | hv
  · have hbv : ρ.bwd[v]? = some (ρ.bn v) := by
      have hl : v < ρ.bwd.length := by rw [hb]; exact hv
      unfold Ren.bn; rw [List.getElem?_eq_getElem hl]; rfl
    have hlt : ρ.bn v < d.items.length := (hs v hv).2.1
    rw [hbv]
    show some (renItem ρ (d.items[ρ.bn v]?.getD .edge)) = _
    rw [List.getElem?_eq_getElem hlt]; rfl
  · rw [List.getElem?_eq_none (by rw [hb]; exact hv), Ren.bn_ge hρ hv,
      List.getElem?_eq_none (show d.items.length ≤ v from hv)]; rfl

theorem perm_ctrl (hρ : ρ.check d.n = true) (v : Nat) : (d.perm ρ).ctrl v = d.ctrl (ρ.bn v) := by
  rw [ctrl_eq, ctrl_eq, perm_item hρ, ictrl_ren]
theorem perm_isEdge (hρ : ρ.check d.n = true) (v : Nat) :
    (d.perm ρ).isEdge v = d.isEdge (ρ.bn v) := by
  rw [isEdge_eq, isEdge_eq, perm_item hρ, iedge_ren]
theorem perm_parOf (hρ : ρ.check d.n = true) (v : Nat) :
    (d.perm ρ).parOf v = (d.parOf (ρ.bn v)).map (renPar ρ) := by
  rw [parOf_eq, parOf_eq, perm_item hρ, ipar_ren]
theorem perm_ports (hρ : ρ.check d.n = true) (v : Nat) :
    (d.perm ρ).ports v = (d.ports (ρ.bn v)).map (List.map (renLk ρ)) := by
  rw [ports_eq, ports_eq, perm_item hρ, iports_ren]

theorem renameL_eq (hρ : ρ.check d.n = true) (o : Option Lk) :
    LiG.renameL (ρ.perm d.n hρ) o = o.map (renLk ρ) := by
  cases o with
  | none => rfl
  | some l => cases l <;> rfl

variable {S : Sig Ctrl} {I J : Face}

/-- A good parent, renumbered, is the library's renaming of it. -/
theorem parTo_ren (hρ : ρ.check d.n = true) (hw : d.width = J.width) {p : Par}
    (hp : d.parOk S p = true) :
    parTo J.width (renPar ρ p) = PlG.rename (ρ.perm d.n hρ) (parTo J.width p) := by
  cases p with
  | node u => rfl
  | root r =>
      simp only [parOk, decide_eq_true_eq] at hp
      have hr : r < J.width := hw ▸ hp
      show parTo J.width (.root r) = PlG.rename _ (parTo J.width (.root r))
      rw [parTo_root hr]; rfl

/-- The renumbered description fits the same faces. -/
theorem perm_fits (hf : d.Fits I J) : (d.perm ρ).Fits I J where
  sites := (List.length_map _).trans hf.sites
  inner := fun x => by
    rw [hf.inner x]
    show _ = ((d.inner.map (fun y => (y.1, renLk ρ y.2))).map (fun y : Nat × Lk => y.1)).contains x
    rw [List.map_map]; rfl
  width := hf.width
  outer := hf.outer

/-- **(S2a) Renumbering on data is the library's support translation.** -/
theorem perm_sound (hd : d.check S = true) (hf : d.Fits I J) (hρ : ρ.check d.n = true)
    (hd' : (d.perm ρ).check S = true) :
    toBigAt I J (d.perm ρ) hd' (perm_fits hf) = (toBigAt I J d hd hf).tr (ρ.perm d.n hρ) := by
  have od := ok_of_check hd
  have hctrl : (d.perm ρ).ctrl = fun v => d.ctrl (ρ.bn v) := funext (perm_ctrl hρ)
  refine BigH.ext (Big.ext (PlG.ext hctrl ?_) (LiG.ext hctrl (funext (perm_isEdge hρ)) ?_))
  · funext x
    cases x with
    | inl s =>
        have hs : s.val < d.sites.length := Nat.lt_of_lt_of_eq s.isLt hf.sites.symm
        have e1 : d.prnt I.width J.width (.inl s) = parTo J.width d.sites[s.val] :=
          prnt_of_parW (x := .inl s) (List.getElem?_eq_getElem hs)
        have e2 : (d.perm ρ).prnt I.width J.width (.inl s) =
            parTo J.width (renPar ρ d.sites[s.val]) := by
          refine prnt_of_parW (x := .inl s) ?_
          show (d.sites.map (renPar ρ))[s.val]? = _
          rw [List.getElem?_map, List.getElem?_eq_getElem hs]; rfl
        show (d.perm ρ).prnt I.width J.width (.inl s) = PlG.rename _ (d.prnt I.width J.width (.inl s))
        rw [e1, e2, parTo_ren hρ hf.width (od.sites _ (List.getElem_mem hs))]
    | inr v =>
        show (d.perm ρ).prnt I.width J.width (.inr v) =
          PlG.rename _ (d.prnt I.width J.width (.inr (ρ.bn v)))
        cases hp : d.parOf (ρ.bn v) with
        | some p =>
            obtain ⟨c, hc⟩ := ctrl_of_parOf hp
            obtain ⟨p', ls, -, hmem, hp', -⟩ := node_rec hc
            rw [hp] at hp'; cases hp'
            have e2 : (d.perm ρ).prnt I.width J.width (.inr v) = parTo J.width (renPar ρ p) := by
              refine prnt_of_parW (x := .inr v) ?_
              show (d.perm ρ).parOf v = _
              rw [perm_parOf hρ, hp]; rfl
            rw [e2, prnt_of_parW (x := .inr (ρ.bn v)) hp,
              parTo_ren hρ hf.width (node_ok od hmem).1]
        | none =>
            have e2 : (d.perm ρ).prnt I.width J.width (.inr v) = .inl v := by
              show (match (d.perm ρ).parOf v with
                | some p => parTo J.width p | none => .inl v) = _
              rw [perm_parOf hρ, hp]; rfl
            have e1 : d.prnt I.width J.width (.inr (ρ.bn v)) = .inl (ρ.bn v) := by
              show (match d.parOf (ρ.bn v) with
                | some p => parTo J.width p | none => .inl (ρ.bn v)) = _
              rw [hp]
            rw [e2, e1]
            exact congrArg Sum.inl ((ρ.perm d.n hρ).fg v).symm
  · funext pt
    cases pt with
    | name x =>
        show (d.perm ρ).link (.name x) = LiG.renameL _ (d.link (.name x))
        rw [renameL_eq hρ]
        exact find_map_pair d.inner (renLk ρ) x
    | port v i =>
        show ((d.perm ρ).ports v).bind (·[i]?) =
          LiG.renameL _ ((d.ports (ρ.bn v)).bind (·[i]?))
        rw [renameL_eq hρ, perm_ports hρ]
        cases d.ports (ρ.bn v) with
        | none => rfl
        | some ls =>
            show (ls.map (renLk ρ))[i]? = (ls[i]?).map (renLk ρ)
            rw [List.getElem?_map]

end BD

end BigraphSim


/-! ## Test: swapping the room and the first `k` of `good` -/

namespace BigraphSim.Test

open BigraphSim

def swap01 : Ren := ⟨[1, 0, 2, 3], [1, 0, 2, 3]⟩

example : swap01.check good.n = true := by decide
example : good.perm swap01 = ⟨1, [], [.node .k (.node 1) [.edge 3], .node .room (.root 0) [],
    .node .k (.node 1) [.edge 3], .edge], [], []⟩ := by decide
example : (good.perm swap01).check sig = true := by decide
/-- Not a renumbering: two items sent to one place. -/
example : (⟨[1, 1, 2, 3], [1, 0, 2, 3]⟩ : Ren).check good.n = false := by decide

end BigraphSim.Test
