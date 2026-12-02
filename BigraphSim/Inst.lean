/-
  **Instantiation on data** (statement S2c).

  The reactum of a parametric rule receives `η̄(d)`: for each site `j` of the
  reactum, a copy of the region `η j` of the parameter `d` (TR-580 Def 9.18,
  `BigH.inst`).  On data, `d.inst eta` lists the kept pairs (copy `j`, node
  `v` with `v` under the root `eta[j]`) in order, and numbers the instance by
  position in that list.

  The library numbers the node `v` of the copy `j` as `(j + 1) + (m' + 1) v`
  (`Inst.cpy`), so the data instance is the library's only up to a
  renumbering.  That renumbering is COMPUTED (`instRen`: the kept copies
  first, then every other number below a bound) and CHECKED to be a
  bijection by `Ren.check`; its construction needs no proof.

  Any `η` is handled here; linearity matters only for `PRule.Linear`
  (`Rule.lean`).
-/
import BigraphSim.Props
import Bigraph.Concrete.Discrete

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

namespace BD

variable {Ctrl : Type} (d : BD Ctrl)

/-! ## The root above a node, on data -/

/-- The root above `v`, found along at most `f` parent steps. -/
def rootUp : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, v => match d.parOf v with
    | some (.root r) => some r
    | some (.node u) => rootUp f u
    | none => none

/-! ## The instance -/

/-- **The kept pairs** `(j, v)`: the node `v` under the root `eta[j]`, for
    each copy `j` in order. -/
def kept (eta : List Nat) : List (Nat × Nat) :=
  (List.range eta.length).flatMap fun j =>
    ((List.range d.n).filter fun v => d.rootUp d.n v == eta[j]?).map fun v => (j, v)

/-- A parent in the copy `j`: a node is its kept copy, a root is the root `j`. -/
def instPar (eta : List Nat) (j : Nat) : Par → Par
  | .node u => .node ((d.kept eta).idxOf (j, u))
  | .root _ => .root j

/-- The item of the kept pair `(j, v)`. -/
def instItem (eta : List Nat) (x : Nat × Nat) : Item Ctrl :=
  match d.items[x.2]? with
  | some (.node c p ls) => .node c (d.instPar eta x.1 p) ls
  | _ => .edge

/-- **`η̄(d)` on data.** -/
def inst (eta : List Nat) : BD Ctrl where
  width := eta.length
  sites := []
  items := (d.kept eta).map (d.instItem eta)
  inner := []
  outer := d.outer

/-- The library's number of the kept pair `(j, v)`. -/
def cpyN (m' : Nat) (x : Nat × Nat) : Nat := (x.1 + 1) + (m' + 1) * x.2

/-- A bound on the library's numbers of the instance. -/
def instBound (eta : List Nat) : Nat := (eta.length + 1) * (d.n + 1)

/-- **The renumbering from the data instance to the library's**: the kept
    copies first, in order, then every other number below the bound. -/
def instRen (eta : List Nat) : Ren :=
  let cpys := (d.kept eta).map (cpyN eta.length)
  let bwd := cpys ++ (List.range (d.instBound eta)).filter (fun x => !cpys.contains x)
  ⟨(List.range (d.instBound eta)).map (fun x => bwd.idxOf x), bwd⟩

variable {d} {S : Sig Ctrl}

/-! ## The root walk agrees with the library's -/

theorem rootUp_succ (f v : Nat) : d.rootUp (f + 1) v = match d.parOf v with
    | some (.root r) => some r
    | some (.node u) => d.rootUp f u
    | none => none := rfl

/-- **What the walk finds is the root above.** -/
theorem rootUp_rootOf (ho : Ok S d) {m w : Nat} (hm : d.sites.length = m) (hw : d.width = w) :
    ∀ f v r, d.rootUp f v = some r →
      ∃ hr : r < w, (d.toPlG ho hm hw).RootOf (.inr v) ⟨r, hr⟩
  | 0, _, _, h => nomatch h
  | f + 1, v, r, h => by
      rw [rootUp_succ] at h
      cases hp : d.parOf v with
      | none => rw [hp] at h; cases h
      | some p =>
          obtain ⟨c, hc⟩ := ctrl_of_parOf hp
          obtain ⟨p', ls, -, hmem, hp', -⟩ := node_rec hc
          rw [hp] at hp'; cases hp'
          have hpo := (node_ok ho hmem).1
          have hpr : (d.toPlG ho hm hw).prnt (.inr v) = parTo w p :=
            prnt_of_parW (x := (.inr v : Fin m ⊕ Nat)) hp
          cases p with
          | root r' =>
              rw [hp] at h; cases h
              simp only [parOk, decide_eq_true_eq] at hpo
              have hr : r < w := hw ▸ hpo
              refine ⟨hr, .here ?_⟩
              rw [hpr, parTo_root hr]
          | node u =>
              rw [hp] at h
              obtain ⟨hr, hroot⟩ := rootUp_rootOf ho hm hw f u r h
              exact ⟨hr, .up hpr hroot⟩

/-- **Every node has a root, found within `n` steps.** -/
theorem rootUp_of_depth : ∀ f v k, d.depth f v = some k → ∃ r, d.rootUp f v = some r
  | 0, _, _, h => nomatch h
  | f + 1, v, k, h => by
      rw [depth_succ] at h
      rw [rootUp_succ]
      cases hp : d.parOf v with
      | none => rw [hp] at h; cases h
      | some p =>
          rw [hp] at h
          cases p with
          | root r => exact ⟨r, rfl⟩
          | node u =>
              obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.mp h
              exact rootUp_of_depth f u j hj

theorem rootUp_node (ho : Ok S d) {v : Nat} {c : Ctrl} (hc : d.ctrl v = some c) :
    ∃ r, d.rootUp d.n v = some r := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (ho.depth v c hc)
  exact rootUp_of_depth d.n v k hk

/-- A root was found: a node. -/
theorem ctrl_of_rootUp : ∀ {f v r}, d.rootUp f v = some r → ∃ c, d.ctrl v = some c
  | 0, _, _, h => nomatch h
  | f + 1, v, r, h => by
      rw [rootUp_succ] at h
      cases hp : d.parOf v with
      | none => rw [hp] at h; cases h
      | some p => exact ctrl_of_parOf hp

/-! ## The kept pairs -/

theorem mem_kept {eta : List Nat} {j v : Nat} :
    (j, v) ∈ d.kept eta ↔ j < eta.length ∧ v < d.n ∧ d.rootUp d.n v = eta[j]? := by
  unfold kept
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, beq_iff_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', v', ⟨hv', hr⟩, rfl, rfl⟩
    exact ⟨hj', hv', hr⟩
  · rintro ⟨hj, hv, hr⟩
    exact ⟨j, hj, v, ⟨hv, hr⟩, rfl, rfl⟩

/-! ## The instance against the library's -/

/-- `η` as a map of finite ordinals. -/
def etaFin {m : Nat} (eta : List Nat) (heta : ∀ x ∈ eta, x < m) : Fin eta.length → Fin m :=
  fun j => ⟨eta[j.val], heta _ (List.getElem_mem _)⟩

/-- The data instance fits `ε → ⟨m', Y⟩`. -/
theorem inst_fits {m : Nat} {Y : NSet} (hf : d.Fits Face.origin ⟨m, Y⟩) (eta : List Nat) :
    (d.inst eta).Fits Face.origin ⟨eta.length, Y⟩ where
  sites := rfl
  inner := fun _ => rfl
  width := rfl
  outer := hf.outer

section Against

variable {m : Nat} {Y : NSet} (hd : d.check S = true) (hf : d.Fits Face.origin ⟨m, Y⟩)
  {eta : List Nat} (heta : ∀ x ∈ eta, x < m)

/-- The parameter's place graph. -/
abbrev P0 : PlG S 0 m := d.toPlG (ok_of_check hd) hf.sites hf.width

/-- **A node is kept in the copy `j` iff its root is `eta[j]`.** -/
theorem kept_of_nodeRoot {j : Fin eta.length} {u : Nat}
    (h : Inst.nodeRoot (P0 hd hf) u = some (etaFin eta heta j)) : (j.val, u) ∈ d.kept eta := by
  have ho := ok_of_check hd
  have hu : d.ctrl u ≠ none := Inst.nodeRoot_node h
  cases hc : d.ctrl u with
  | none => exact absurd hc hu
  | some c =>
      obtain ⟨r, hr⟩ := rootUp_node ho hc
      obtain ⟨hrm, hroot⟩ := rootUp_rootOf ho hf.sites hf.width d.n u r hr
      have e := PlG.RootOf.unique hroot (Inst.nodeRoot_rootOf h)
      have e' : r = eta[j.val] := congrArg Fin.val e
      refine mem_kept.mpr ⟨j.isLt, lt_of_ctrl hu, ?_⟩
      rw [hr, e', List.getElem?_eq_getElem j.isLt]

theorem nodeRoot_of_kept {j u : Nat} (h : (j, u) ∈ d.kept eta) (hj : j < eta.length) :
    Inst.nodeRoot (P0 hd hf) u = some (etaFin eta heta ⟨j, hj⟩) := by
  have ho := ok_of_check hd
  obtain ⟨-, -, hr⟩ := mem_kept.mp h
  rw [List.getElem?_eq_getElem hj] at hr
  obtain ⟨c, hc⟩ := ctrl_of_rootUp hr
  obtain ⟨hrm, hroot⟩ := rootUp_rootOf ho hf.sites hf.width d.n u _ hr
  exact Inst.nodeRoot_eq (by rw [show (P0 hd hf).ctrl u = d.ctrl u from rfl, hc]; exact fun e => nomatch e)
    hroot

/-- What the library keeps is kept on data. -/
theorem kept_of_keep {n : Nat} {p : Fin eta.length × Nat}
    (h : Inst.keep (P0 hd hf) (etaFin eta heta) n = some p) : (p.1.val, p.2) ∈ d.kept eta :=
  kept_of_nodeRoot hd hf heta (Inst.of_keep _ _ h).2

/-- A kept item is a node. -/
theorem kept_node {x : Nat × Nat} (h : x ∈ d.kept eta) :
    ∃ c p ls, d.items[x.2]? = some (.node c p ls) ∧
      d.instItem eta x = .node c (d.instPar eta x.1 p) ls ∧ Item.node c p ls ∈ d.items := by
  have h' : (x.1, x.2) ∈ d.kept eta := h
  obtain ⟨hj, -, hr⟩ := mem_kept.mp h'
  rw [List.getElem?_eq_getElem hj] at hr
  obtain ⟨c, hc⟩ := ctrl_of_rootUp hr
  obtain ⟨p, ls, he, hmem, -, -⟩ := node_rec hc
  refine ⟨c, p, ls, he, ?_, hmem⟩
  unfold instItem; rw [he]

/-- The renumbering on the kept positions. -/
theorem instRen_bn {i : Nat} (hi : i < (d.kept eta).length) :
    (d.instRen eta).bn i = cpyN eta.length (d.kept eta)[i] := by
  unfold Ren.bn instRen
  simp only
  rw [List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

variable (hτ : (d.instRen eta).check (d.instBound eta) = true)

/-- **On a kept position the library keeps the same pair.** -/
theorem keep_lt {i : Nat} (hi : i < (d.kept eta).length) :
    Inst.keep (P0 hd hf) (etaFin eta heta) ((d.instRen eta).bn i) =
      some (⟨(d.kept eta)[i].1, (mem_kept.mp (List.getElem_mem hi)).1⟩, (d.kept eta)[i].2) := by
  rw [instRen_bn hi]
  exact Inst.keep_cpy _ _ (nodeRoot_of_kept hd hf heta (List.getElem_mem hi) _)

include hτ in
/-- **Beyond the kept positions the library keeps nothing.** -/
theorem keep_ge {v : Nat} (hv : (d.kept eta).length ≤ v) :
    Inst.keep (P0 hd hf) (etaFin eta heta) ((d.instRen eta).bn v) = none := by
  cases hk : Inst.keep (P0 hd hf) (etaFin eta heta) ((d.instRen eta).bn v) with
  | none => rfl
  | some p =>
      exfalso
      have hm := kept_of_keep hd hf heta hk
      have hlt : (d.kept eta).idxOf (p.1.val, p.2) < (d.kept eta).length := List.idxOf_lt_length_of_mem hm
      have hget : (d.kept eta)[(d.kept eta).idxOf (p.1.val, p.2)] = (p.1.val, p.2) :=
        List.getElem_idxOf hlt
      have e1 := instRen_bn (d := d) hlt
      rw [hget] at e1
      have e2 := (Inst.of_keep _ _ hk).1
      have e : (d.instRen eta).bn ((d.kept eta).idxOf (p.1.val, p.2)) = (d.instRen eta).bn v := by
        rw [e1, e2]; rfl
      have := congrArg (d.instRen eta).fn e
      have fg : ∀ n, (d.instRen eta).fn ((d.instRen eta).bn n) = n := ((d.instRen eta).perm _ hτ).fg
      rw [fg, fg] at this
      omega

include hτ in
/-- **(S2c) Instantiation on data is the library's instantiation**, up to the
    checked renumbering `instRen`: for a discrete parameter `d : ε → ⟨m, Y⟩`
    and any `η`, the bigraph built from `d.inst eta` is `π • η̄(d)`. -/
theorem inst_sound (hdisc : d.discrete = true) (hI : (d.inst eta).check S = true) :
    toBigAt Face.origin ⟨eta.length, Y⟩ (d.inst eta) hI (inst_fits hf eta) =
      (BigH.inst (etaFin eta heta) (toBigAt Face.origin ⟨m, Y⟩ d hd hf)).tr
        ((d.instRen eta).perm _ hτ) := by
  have ho := ok_of_check hd
  have noE : ∀ e, d.isEdge e = false := (discrete_sound hd hf hdisc).1
  have item : ∀ v, (d.inst eta).items[v]? = ((d.kept eta)[v]?).map (d.instItem eta) :=
    fun v => List.getElem?_map
  have fg : ∀ n, (d.instRen eta).fn ((d.instRen eta).bn n) = n := ((d.instRen eta).perm _ hτ).fg
  -- the controls
  have hctrl : ∀ v, (d.inst eta).ctrl v =
      Inst.instCtrl (P0 hd hf) (etaFin eta heta) ((d.instRen eta).bn v) := by
    intro v
    rw [ctrl_eq, item]
    rcases Nat.lt_or_ge v (d.kept eta).length with hv | hv
    · obtain ⟨c, p, ls, he, hi, -⟩ := kept_node (d := d) (List.getElem_mem hv)
      rw [List.getElem?_eq_getElem hv, Option.map_some, hi,
        Inst.instCtrl_of_keep _ _ (keep_lt hd hf heta hv)]
      show some c = d.ctrl _
      rw [ctrl_eq, he]; rfl
    · rw [List.getElem?_eq_none hv, Inst.instCtrl_of_none _ _ (keep_ge hd hf heta hτ hv)]; rfl
  refine BigH.ext (Big.ext (PlG.ext (funext hctrl) ?_) (LiG.ext (funext hctrl) ?_ ?_))
  · -- the parents
    funext x
    cases x with
    | inl s => exact s.elim0
    | inr v =>
        show (d.inst eta).prnt 0 eta.length (.inr v) =
          PlG.rename ((d.instRen eta).perm _ hτ)
            (Inst.instPrnt (P0 hd hf) (etaFin eta heta) (.inr ((d.instRen eta).bn v)))
        rcases Nat.lt_or_ge v (d.kept eta).length with hv | hv
        · have hmem : ((d.kept eta)[v].1, (d.kept eta)[v].2) ∈ d.kept eta := List.getElem_mem hv
          have hj := (mem_kept.mp hmem).1
          obtain ⟨c, p, ls, he, hi, hnode⟩ := kept_node (d := d) hmem
          have hpar : (d.inst eta).parOf v = some (d.instPar eta (d.kept eta)[v].1 p) := by
            rw [parOf_eq, item, List.getElem?_eq_getElem hv, Option.map_some, hi]; rfl
          have hpu : d.parOf (d.kept eta)[v].2 = some p := by rw [parOf_eq, he]; rfl
          rw [prnt_of_parW (x := (.inr v : Fin 0 ⊕ Nat)) hpar,
            Inst.instPrnt_of_keep _ _ (keep_lt hd hf heta hv)]
          show _ = PlG.rename _ (Inst.liftc _ (d.prnt 0 m (.inr (d.kept eta)[v].2)))
          rw [prnt_of_parW (x := (.inr (d.kept eta)[v].2 : Fin 0 ⊕ Nat)) hpu]
          cases p with
          | node u' =>
              have hup : (P0 hd hf).prnt (.inr (d.kept eta)[v].2) = .inl u' :=
                prnt_of_parW (x := (.inr (d.kept eta)[v].2 : Fin 0 ⊕ Nat)) hpu
              have hroot := Inst.nodeRoot_up (nodeRoot_of_kept hd hf heta hmem hj) hup
              have hm' := kept_of_nodeRoot hd hf heta (j := ⟨_, hj⟩) hroot
              have hlt := List.idxOf_lt_length_of_mem hm'
              have e1 := instRen_bn (d := d) hlt
              rw [List.getElem_idxOf hlt] at e1
              show Sum.inl ((d.kept eta).idxOf ((d.kept eta)[v].1, u')) =
                Sum.inl ((d.instRen eta).fn (Inst.cpy eta.length ⟨_, hj⟩ u'))
              rw [show Inst.cpy eta.length ⟨_, hj⟩ u' =
                (d.instRen eta).bn ((d.kept eta).idxOf ((d.kept eta)[v].1, u')) from e1.symm, fg]
          | root r =>
              have hpo := (node_ok ho hnode).1
              simp only [parOk, decide_eq_true_eq] at hpo
              have hr : r < m := Nat.lt_of_lt_of_eq hpo hf.width
              rw [show d.instPar eta (d.kept eta)[v].1 (.root r) = .root (d.kept eta)[v].1 from rfl,
                parTo_root hj, parTo_root hr]
              rfl
        · have hpar : (d.inst eta).parOf v = none := by
            rw [parOf_eq, item, List.getElem?_eq_none hv]; rfl
          rw [Inst.instPrnt_of_none _ _ (keep_ge hd hf heta hτ hv)]
          show (match (d.inst eta).parOf v with
            | some p => parTo eta.length p | none => .inl v) = _
          rw [hpar]
          exact congrArg Sum.inl (fg v).symm
  · -- the edges
    funext v
    show (d.inst eta).isEdge v = (decide ((d.instRen eta).bn v % (eta.length + 1) = 0) &&
      d.isEdge ((d.instRen eta).bn v / (eta.length + 1)))
    rw [noE, Bool.and_false, isEdge_eq, item]
    rcases Nat.lt_or_ge v (d.kept eta).length with hv | hv
    · obtain ⟨c, p, ls, -, hi, -⟩ := kept_node (d := d) (List.getElem_mem hv)
      rw [List.getElem?_eq_getElem hv, Option.map_some, hi]; rfl
    · rw [List.getElem?_eq_none hv]; rfl
  · -- the links
    funext pt
    cases pt with
    | name x => rfl
    | port v i =>
        show ((d.inst eta).ports v).bind (·[i]?) = LiG.renameL _
          (Inst.instLink (P0 hd hf) (etaFin eta heta) (d.toLiG ho hf.inner hf.outer)
            (.port ((d.instRen eta).bn v) i))
        rcases Nat.lt_or_ge v (d.kept eta).length with hv | hv
        · obtain ⟨c, p, ls, he, hi, hnode⟩ := kept_node (d := d) (List.getElem_mem hv)
          have hports : (d.inst eta).ports v = some ls := by
            rw [ports_eq, item, List.getElem?_eq_getElem hv, Option.map_some, hi]; rfl
          rw [hports, Inst.instLink_of_keep _ _ _ (keep_lt hd hf heta hv) i]
          show ls[i]? = LiG.renameL _ (((d.ports (d.kept eta)[v].2).bind (·[i]?)).map _)
          rw [show d.ports (d.kept eta)[v].2 = some ls by rw [ports_eq, he]; rfl, Option.bind_some]
          cases hl : ls[i]? with
          | none => rfl
          | some l =>
              have hok := (node_ok ho hnode).2.2 l (List.mem_of_getElem? hl)
              cases l with
              | edge e => simp only [lkOk] at hok; rw [noE e] at hok; cases hok
              | name y => rfl
        · have hports : (d.inst eta).ports v = none := by
            rw [ports_eq, item, List.getElem?_eq_none hv]; rfl
          rw [hports, Inst.instLink_of_none _ _ _ (keep_ge hd hf heta hτ hv) i]; rfl

include hτ heta in
/-- **(S2c), at any width `m'`**: the same, for any `η : Fin m' → Fin m`
    agreeing with the list. -/
theorem inst_sound' (hdisc : d.discrete = true) {m' : Nat} (η : Fin m' → Fin m)
    (hlen : eta.length = m') (hη : ∀ j : Fin m', (η j).val = eta[j.val]'(hlen ▸ j.isLt))
    (hI : (d.inst eta).check S = true) (hfI : (d.inst eta).Fits Face.origin ⟨m', Y⟩) :
    toBigAt Face.origin ⟨m', Y⟩ (d.inst eta) hI hfI =
      (BigH.inst η (toBigAt Face.origin ⟨m, Y⟩ d hd hf)).tr ((d.instRen eta).perm _ hτ) := by
  subst hlen
  have e : η = etaFin eta heta := funext fun j => Fin.ext (hη j)
  subst e
  exact inst_sound hd hf heta hτ hdisc hI

end Against

/-- Reading a point of a translate is injective. -/
theorem trPt_inj (π : Perm) : ∀ a b : Pt, LiG.trPt π a = LiG.trPt π b → a = b
  | .name x, .name y, h => h
  | .port v i, .port w j, h => by
      have h' : Pt.port (π.g v) i = Pt.port (π.g w) j := h
      injection h' with e1 e2
      have : v = w := by rw [← π.fg v, ← π.fg w, e1]
      rw [this, e2]
  | .name _, .port _ _, h => nomatch h
  | .port _ _, .name _, h => nomatch h

/-- **Discreteness survives translation.** -/
theorem discrete_tr {I J : Face} {A : Big S I J} (h : A.Discrete) (π : Perm) :
    (A.tr π).Discrete := by
  refine ⟨fun e => h.1 (π.g e), fun y hy => ?_⟩
  obtain ⟨p, hp, hu⟩ := h.2 y hy
  let q : Pt := match p with
    | .name x => .name x
    | .port v i => .port (π.f v) i
  have hq : LiG.trPt π q = p := by
    cases p with
    | name x => rfl
    | port v i => show Pt.port (π.g (π.f v)) i = _; rw [π.gf]
  refine ⟨q, ?_, fun q' hq' => ?_⟩
  · show LiG.renameL π (A.L.link (LiG.trPt π q)) = _
    rw [hq, hp]; rfl
  · exact trPt_inj π _ _ ((hu _ (LiG.renameL_eq_name π hq')).trans hq.symm)

end BD

end BigraphSim

