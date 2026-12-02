/-
  **Activity and discreteness, decided on data** (statement
  S2d).

  A reaction context must be ACTIVE at every site (TR-580 Def 7.3,
  `PlG.ActiveAt`: every node above the site has an active control), and the
  parameter of a ground rule must be DISCRETE (`Big.Discrete`: no edges, and
  each outer name linked from exactly one point).  Both are decided here on
  the data, and each Bool check is proved SOUND for the library's
  proposition.  Completeness (the check accepts whenever the proposition
  holds) is not claimed: activity walks up at most `n + 1` parent steps and
  refuses if it runs out, which is the safe direction.
-/
import BigraphSim.TensorId

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

namespace BD

variable {Ctrl : Type} (S : Sig Ctrl) (d : BD Ctrl)

/-! ## Activity -/

/-- Every node from the parent `p` up to its root has an active control, found
    within `f` steps. -/
def actUp : Nat → Par → Bool
  | 0, _ => false
  | _ + 1, .root _ => true
  | f + 1, .node u => match d.ctrl u, d.parOf u with
    | some c, some p => !S.passive c && actUp f p
    | _, _ => false

/-- **Active at the site `s`**, decided. -/
def activeAt (s : Nat) : Bool :=
  match d.sites[s]? with
  | some p => d.actUp S (d.n + 1) p
  | none => false

/-- **Active at every site**, decided. -/
def active : Bool := (List.range d.sites.length).all (d.activeAt S)

/-! ## Discreteness -/

/-- The points that can be linked: the inner names, and the ports of the
    nodes. -/
def points : List Pt :=
  d.inner.map (fun x => .name x.1) ++
    (List.range d.n).flatMap (fun v => match d.ports v with
      | some ls => (List.range ls.length).map (Pt.port v)
      | none => [])

/-- **Discrete**, decided: no edges, and each outer name linked from exactly
    one point. -/
def discrete : Bool :=
  d.items.all (fun i => match i with | .edge => false | .node _ _ _ => true) &&
  d.outer.all (fun y => (d.points.filter (fun p => d.link p == some (.name y))).length == 1)

variable {S d}
variable {I J : Face}

/-! ## Soundness of activity -/

theorem actUp_sound (ho : Ok S d) (hf : d.Fits I J) {x : Fin I.width ⊕ Nat} {v : Nat}
    (habove : (d.toPlG ho hf.sites hf.width).Above x v) :
    ∀ f p, d.parW x = some p → d.parOk S p = true → d.actUp S f p = true →
      ∀ c, d.ctrl v = some c → S.passive c = false := by
  induction habove with
  | @parent w v' hp =>
      intro f p hw hpo ha c hc
      change d.prnt I.width J.width w = .inl v' at hp
      rw [prnt_of_parW hw] at hp
      obtain ⟨rfl, -⟩ := parTo_inl hpo hf.width hp
      cases f with
      | zero => cases ha
      | succ f =>
          simp only [actUp, hc] at ha
          cases hq : d.parOf v' with
          | none => rw [hq] at ha; cases ha
          | some q =>
              rw [hq] at ha
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
              exact ha.1
  | @up w u v' hp _ ih =>
      intro f p hw hpo ha c hc
      change d.prnt I.width J.width w = .inl u at hp
      rw [prnt_of_parW hw] at hp
      obtain ⟨rfl, cu, hcu, -⟩ := parTo_inl hpo hf.width hp
      cases f with
      | zero => cases ha
      | succ f =>
          simp only [actUp, hcu] at ha
          cases hq : d.parOf u with
          | none => rw [hq] at ha; cases ha
          | some q =>
              rw [hq] at ha
              simp only [Bool.and_eq_true] at ha
              obtain ⟨p', ls, -, hmem, hp', -⟩ := node_rec hcu
              rw [hq] at hp'; cases hp'
              exact ih f q hq (node_ok ho hmem).1 ha.2 c hc

/-- **(S2d, activity)** The data check is sound for `ActiveAt`. -/
theorem activeAt_sound (h : d.check S = true) (hf : d.Fits I J) (s : Fin I.width)
    (ha : d.activeAt S s.val = true) :
    (toBigAt I J d h hf).big.P.ActiveAt s := by
  have ho := ok_of_check h
  have hs : s.val < d.sites.length := Nat.lt_of_lt_of_eq s.isLt hf.sites.symm
  intro v c habove hc
  have hp : d.sites[s.val]? = some d.sites[s.val] := List.getElem?_eq_getElem hs
  unfold activeAt at ha
  rw [hp] at ha
  exact actUp_sound ho hf habove (d.n + 1) _ hp (ho.sites _ (List.getElem_mem hs)) ha c hc

/-- **(S2d, activity)** Active at every site. -/
theorem active_sound (h : d.check S = true) (hf : d.Fits I J) (ha : d.active S = true) :
    ∀ s, (toBigAt I J d h hf).big.P.ActiveAt s := by
  intro s
  refine activeAt_sound h hf s ?_
  unfold active at ha
  rw [List.all_eq_true] at ha
  exact ha s.val (List.mem_range.mpr (Nat.lt_of_lt_of_eq s.isLt hf.sites.symm))

/-! ## Soundness of discreteness -/

/-- Every linked point is among `points`. -/
theorem mem_points {p : Pt} {l : Lk} (h : d.link p = some l) : p ∈ d.points := by
  cases p with
  | name x =>
      simp only [link] at h
      obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp h
      have hmem := List.mem_of_find?_eq_some hy
      have hx : y.1 = x := by
        have := List.find?_some hy
        simpa using this
      apply List.mem_append_left
      rw [List.mem_map]
      exact ⟨y, hmem, by rw [hx]⟩
  | port v i =>
      simp only [link] at h
      obtain ⟨ls, hls, hl⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c, hc⟩ := ctrl_of_ports hls
      have hv : v < d.n := lt_of_ctrl (by rw [hc]; exact fun e => nomatch e)
      have hi : i < ls.length := by
        rcases Nat.lt_or_ge i ls.length with hi | hi
        · exact hi
        · rw [List.getElem?_eq_none hi] at hl; cases hl
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨v, List.mem_range.mpr hv, ?_⟩
      rw [hls]
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- **(S2d, discreteness)** The data check is sound for `Big.Discrete`. -/
theorem discrete_sound (h : d.check S = true) (hf : d.Fits I J) (hd : d.discrete = true) :
    (toBigAt I J d h hf).big.Discrete := by
  unfold discrete at hd
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hd
  obtain ⟨he, hy⟩ := hd
  refine ⟨fun e => ?_, fun y hmem => ?_⟩
  · show d.isEdge e = false
    rw [isEdge_eq]
    cases hi : d.items[e]? with
    | none => rfl
    | some it =>
        cases it with
        | node c p ls => rfl
        | edge =>
            have := he _ (List.mem_of_getElem? hi)
            cases this
  · have hy' : d.outer.contains y = true := (hf.outer y).symm.trans hmem
    have h1 := hy y (List.contains_iff_mem.mp hy')
    rw [beq_iff_eq] at h1
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h1
    have hpmem : p ∈ d.points.filter (fun q => d.link q == some (.name y)) := by
      rw [hp]; exact List.mem_singleton_self p
    have hpl : d.link p = some (.name y) := by
      have := (List.mem_filter.mp hpmem).2
      exact beq_iff_eq.mp this
    refine ⟨p, hpl, fun q hq => ?_⟩
    have hqmem : q ∈ d.points.filter (fun q => d.link q == some (.name y)) :=
      List.mem_filter.mpr ⟨mem_points hq, beq_iff_eq.mpr hq⟩
    rw [hp] at hqmem
    exact List.eq_of_mem_singleton hqmem

end BD

end BigraphSim


/-! ## Tests -/

namespace BigraphSim.Test

open Bigraph BigraphSim

/-- The same controls with every non-atomic control passive. -/
def sigPassive : Sig T where
  ar := sig.ar
  atomic := sig.atomic
  active := fun _ _ => false

example : wrap.active sig = true := by decide
/-- A site under a passive room is not active. -/
example : wrap.active sigPassive = false := by decide
/-- A room holding a `k` linked to the outer name `5`: discrete. -/
example : (⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) [.name 5]], [], [5]⟩ :
    BD T).discrete = true := by decide
/-- `good` has an edge: not discrete. -/
example : good.discrete = false := by decide
/-- Two ports on one outer name: not discrete. -/
example : (⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) [.name 5],
    .node .k (.node 0) [.name 5]], [], [5]⟩ : BD T).discrete = false := by decide

end BigraphSim.Test
