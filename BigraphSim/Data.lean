/-
  **Bigraphs as finite data, and the builder** (statement
  S1).

  A `BD` is a proof-free description of a concrete bigraph.  Its support
  (nodes AND edges, one supply of numbers, as `LiG` requires) is one list,
  `items`, numbered by position: an item is a node, with its control, its
  parent and the link of each port, or an edge.  Composition is then "the
  outer factor's items, then the inner factor's, shifted" (`Comp.lean`).

  `BD.check` decides every invariant of a hard bigraph on this data, and
  `BD.toBigAt I J` turns a checked description that FITS the faces `I`, `J`
  into the EXISTING `BigH S I J` of `Bigraph/Concrete/Hard.lean`.  The faces
  are parameters, not computed, so that two descriptions meeting at a face
  compose without a cast.  Nothing here re-defines a bigraph: the
  description is an input format, and the only bigraphs are the library's.
-/
import Bigraph.Concrete.Hard

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

/-- **A parent**: a node, or a root. -/
inductive Par where
  | node (v : Nat)
  | root (r : Nat)
  deriving DecidableEq, Repr

/-- **An item of the support**: a node (control, parent, port links), or an
    edge. -/
inductive Item (Ctrl : Type) where
  | node (c : Ctrl) (p : Par) (ls : List Lk)
  | edge
  deriving DecidableEq

/-- **A bigraph as finite data.** -/
structure BD (Ctrl : Type) where
  /-- The outer width: the number of roots. -/
  width : Nat
  /-- The parent of each site; the inner width is the length. -/
  sites : List Par
  /-- The support, numbered by position. -/
  items : List (Item Ctrl)
  /-- Each inner name with its link. -/
  inner : List (Nat × Lk)
  /-- The outer names. -/
  outer : List Nat
  deriving DecidableEq

/-! ## Finite name sets from lists -/

/-- One past the largest member of a list, or `0`. -/
def supL (l : List Nat) : Nat := l.foldr (fun a b => max (a + 1) b) 0

theorem lt_supL {l : List Nat} {x : Nat} (h : x ∈ l) : x < supL l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a t ih =>
      simp only [supL, List.foldr_cons] at *
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

/-- **The name set of a list.** -/
def nset (l : List Nat) : NSet :=
  NSet.ofTest (fun x => l.contains x) (supL l) fun x hx => by
    cases h : l.contains x with
    | false => rfl
    | true =>
        have := lt_supL (List.contains_iff_mem.mp h)
        exact absurd hx (Nat.not_le_of_lt this)

@[simp] theorem nset_mem (l : List Nat) (x : Nat) : (nset l).mem x = l.contains x := rfl

namespace BD

variable {Ctrl : Type} (d : BD Ctrl)

/-! ## Reading the data -/

/-- The size of the support. -/
def n : Nat := d.items.length

/-- The control of `v`, if `v` is a node. -/
def ctrl (v : Nat) : Option Ctrl :=
  match d.items[v]? with
  | some (.node c _ _) => some c
  | _ => none

/-- The parent of `v`, if `v` is a node. -/
def parOf (v : Nat) : Option Par :=
  match d.items[v]? with
  | some (.node _ p _) => some p
  | _ => none

/-- The port links of `v`, if `v` is a node. -/
def ports (v : Nat) : Option (List Lk) :=
  match d.items[v]? with
  | some (.node _ _ ls) => some ls
  | _ => none

/-- `e` is an edge. -/
def isEdge (e : Nat) : Bool :=
  match d.items[e]? with
  | some .edge => true
  | _ => false

/-- A parent as the library's parent, in a target of width `w`: a node, or a
    root in range (a root out of range is excluded by `check`, and sent to
    node `0` here). -/
def parTo (w : Nat) (p : Par) : Nat ⊕ Fin w :=
  match p with
  | .node u => .inl u
  | .root r => if h : r < w then .inr ⟨r, h⟩ else .inl 0

/-- **The parent map** of the place graph, at widths `m → w`. -/
def prnt (m w : Nat) : Fin m ⊕ Nat → Nat ⊕ Fin w
  | .inl s => match d.sites[s.val]? with
    | some p => parTo w p
    | none => .inl 0
  | .inr v => match d.parOf v with
    | some p => parTo w p
    | none => .inl v

/-- **The link map** of the link graph. -/
def link : Pt → Option Lk
  | .name x => (d.inner.find? (·.1 == x)).map (·.2)
  | .port v i => (d.ports v).bind (·[i]?)

/-- The inner face the data describes, `⟨m, X⟩`. -/
def inFace : Face := ⟨d.sites.length, nset (d.inner.map (·.1))⟩

/-- The outer face the data describes, `⟨n, Y⟩`. -/
def outFace : Face := ⟨d.width, nset d.outer⟩

/-- **The data fits the faces `I → J`**: the same widths and the same names. -/
structure Fits (I J : Face) : Prop where
  sites : d.sites.length = I.width
  inner : ∀ x, I.names.mem x = (d.inner.map (·.1)).contains x
  width : d.width = J.width
  outer : ∀ y, J.names.mem y = d.outer.contains y

theorem fits_self : d.Fits d.inFace d.outFace :=
  ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-! ## The check -/

variable (S : Sig Ctrl)

/-- A good parent: a non-atomic node, or a root in range. -/
def parOk (p : Par) : Bool :=
  match p with
  | .node u => match d.ctrl u with
    | some c => !S.atomic c
    | none => false
  | .root r => decide (r < d.width)

/-- A good link: an edge, or an outer name. -/
def lkOk (l : Lk) : Bool :=
  match l with
  | .edge e => d.isEdge e
  | .name y => d.outer.contains y

/-- A good item: a node with a good parent, its arity's worth of ports, and
    good links; or an edge. -/
def itemOk (x : Item Ctrl) : Bool :=
  match x with
  | .node c p ls => d.parOk S p && ls.length == S.ar c && ls.all d.lkOk
  | .edge => true

/-- The depth of `v` below its root, looked for along at most `f` parent
    steps. -/
def depth : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, v => match d.parOf v with
    | some (.root _) => some 0
    | some (.node u) => (depth f u).map (· + 1)
    | none => none

/-- `x` is the parent of an item. -/
def itemHas (x : Par) (i : Item Ctrl) : Bool :=
  match i with
  | .node _ p _ => p == x
  | .edge => false

/-- `x` has a child (a site or a node whose parent is `x`). -/
def hasChild (x : Par) : Bool := d.sites.contains x || d.items.any (itemHas x)

/-- **The check**: every invariant of a hard bigraph, decided on the data,
    and that the name lists are sets: no outer name is listed twice, and no
    inner name is given two links. -/
def check : Bool :=
  d.sites.all (d.parOk S) &&
  d.items.all (d.itemOk S) &&
  d.inner.all (fun x => d.lkOk x.2) &&
  (List.range d.n).all (fun v => match d.ctrl v with
    | some _ => (d.depth d.n v).isSome
    | none => true) &&
  (List.range d.width).all (fun r => d.hasChild (.root r)) &&
  (List.range d.n).all (fun v => match d.ctrl v with
    | some c => S.atomic c || d.hasChild (.node v)
    | none => true) &&
  decide d.outer.Nodup &&
  decide (d.inner.map (·.1)).Nodup

end BD

/-! ## The check, unpacked -/

namespace BD

variable {Ctrl : Type} {S : Sig Ctrl} {d : BD Ctrl}

/-- **What `check` establishes**, as propositions. -/
structure Ok (S : Sig Ctrl) (d : BD Ctrl) : Prop where
  sites : ∀ p ∈ d.sites, d.parOk S p = true
  items : ∀ x ∈ d.items, d.itemOk S x = true
  inner : ∀ x ∈ d.inner, d.lkOk x.2 = true
  depth : ∀ v c, d.ctrl v = some c → (d.depth d.n v).isSome = true
  roots : ∀ r, r < d.width → d.hasChild (.root r) = true
  nonAtomic : ∀ v c, d.ctrl v = some c → S.atomic c = false → d.hasChild (.node v) = true
  outerNodup : d.outer.Nodup
  innerNodup : (d.inner.map (·.1)).Nodup

theorem ctrl_eq_none {v : Nat} (h : d.n ≤ v) : d.ctrl v = none := by
  unfold ctrl; rw [List.getElem?_eq_none h]

theorem lt_of_ctrl {v : Nat} (h : d.ctrl v ≠ none) : v < d.n :=
  Nat.lt_of_not_le fun hle => h (ctrl_eq_none hle)

theorem ok_of_check (h : d.check S = true) : Ok S d := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hn⟩, hi⟩, hd⟩, hr⟩, ha⟩, ho⟩, hin⟩ := h
  refine ⟨hs, hn, hi, fun v c hc => ?_, hr, fun v c hc hat => ?_, ho, hin⟩
  · have := hd v (lt_of_ctrl (by rw [hc]; exact fun e => nomatch e))
    rw [hc] at this; exact this
  · have := ha v (lt_of_ctrl (by rw [hc]; exact fun e => nomatch e))
    simp only [hc, hat, Bool.false_or] at this; exact this

/-! ## Reading lemmas -/

/-- **A node's record.** -/
theorem node_rec {v : Nat} {c : Ctrl} (h : d.ctrl v = some c) :
    ∃ p ls, d.items[v]? = some (.node c p ls) ∧ Item.node c p ls ∈ d.items ∧
      d.parOf v = some p ∧ d.ports v = some ls := by
  unfold ctrl at h
  split at h
  · rename_i c' p ls he
    cases h
    exact ⟨p, ls, he, List.mem_of_getElem? he, by unfold parOf; rw [he],
      by unfold ports; rw [he]⟩
  · cases h

/-- A parent: a node. -/
theorem ctrl_of_parOf {v : Nat} {p : Par} (h : d.parOf v = some p) :
    ∃ c, d.ctrl v = some c := by
  unfold parOf at h; unfold ctrl
  split at h
  · rename_i c p' ls he; exact ⟨c, rfl⟩
  · cases h

/-- Ports: a node. -/
theorem ctrl_of_ports {v : Nat} {ls : List Lk} (h : d.ports v = some ls) :
    ∃ c, d.ctrl v = some c := by
  unfold ports at h; unfold ctrl
  split at h
  · rename_i c p ls' he; exact ⟨c, rfl⟩
  · cases h

/-- A good node: good parent, arity, links. -/
theorem node_ok (ho : Ok S d) {c : Ctrl} {p : Par} {ls : List Lk}
    (h : Item.node c p ls ∈ d.items) :
    d.parOk S p = true ∧ ls.length = S.ar c ∧ ∀ l ∈ ls, d.lkOk l = true := by
  have := ho.items _ h
  simp only [itemOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- A good parent that is sent to a node is that node, a non-atomic one. -/
theorem parTo_inl {w : Nat} {p : Par} {u : Nat} (hp : d.parOk S p = true)
    (hw : d.width = w) (h : parTo w p = .inl u) :
    p = .node u ∧ ∃ c, d.ctrl u = some c ∧ S.atomic c = false := by
  cases p with
  | node u' =>
      simp only [parTo, Sum.inl.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      simp only [parOk] at hp
      cases hc : d.ctrl u' with
      | none => rw [hc] at hp; cases hp
      | some c => rw [hc] at hp; exact ⟨c, rfl, by simpa using hp⟩
  | root r =>
      simp only [parOk, decide_eq_true_eq] at hp
      subst hw
      simp [parTo, hp] at h

theorem parTo_root {w r : Nat} (h : r < w) : parTo w (.root r) = .inr ⟨r, h⟩ := by
  simp [parTo, h]

/-- The data parent of a place: a site's, or a node's. -/
def parW {m : Nat} : Fin m ⊕ Nat → Option Par
  | .inl s => d.sites[s.val]?
  | .inr v => d.parOf v

theorem prnt_of_parW {m w : Nat} {x : Fin m ⊕ Nat} {p : Par} (h : d.parW x = some p) :
    d.prnt m w x = parTo w p := by
  cases x with
  | inl s => simp only [parW] at h; simp [prnt, h]
  | inr v => simp only [parW] at h; simp [prnt, h]

/-- **A place has a good parent, and `prnt` is it.** -/
theorem prnt_of_place (ho : Ok S d) {m w : Nat} (hm : d.sites.length = m)
    (x : Fin m ⊕ Nat) (hx : ∀ v, x = .inr v → d.ctrl v ≠ none) :
    ∃ p, d.parW x = some p ∧ d.parOk S p = true ∧ d.prnt m w x = parTo w p := by
  cases x with
  | inl s =>
      have hs : s.val < d.sites.length := hm ▸ s.isLt
      refine ⟨d.sites[s.val], List.getElem?_eq_getElem hs, ho.sites _ (List.getElem_mem hs), ?_⟩
      exact prnt_of_parW (List.getElem?_eq_getElem hs)
  | inr v =>
      cases hc : d.ctrl v with
      | none => exact absurd hc (hx v rfl)
      | some c =>
          obtain ⟨p, ls, -, hmem, hp, -⟩ := node_rec hc
          exact ⟨p, hp, (node_ok ho hmem).1, prnt_of_parW hp⟩

/-! ## Depth -/

theorem depth_succ (f v : Nat) : d.depth (f + 1) v = match d.parOf v with
    | some (.root _) => some 0
    | some (.node u) => (d.depth f u).map (· + 1)
    | none => none := rfl

theorem depth_mono {f v k : Nat} (h : d.depth f v = some k) : d.depth (f + 1) v = some k := by
  induction f generalizing v k with
  | zero => simp [depth] at h
  | succ f ih =>
      rw [depth_succ] at h ⊢
      cases hp : d.parOf v with
      | none => rw [hp] at h; exact h
      | some p =>
          cases p with
          | root r => rw [hp] at h; exact h
          | node u =>
              rw [hp] at h
              obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
              show Option.map (· + 1) (d.depth (f + 1) u) = _
              rw [ih hj]; rfl

/-- The depth function witnessing acyclicity. -/
def dep (v : Nat) : Nat := (d.depth d.n v).getD 0

theorem dep_lt (ho : Ok S d) {m w : Nat} (hw : d.width = w) {v u : Nat} (hv : d.ctrl v ≠ none)
    (hp : d.prnt m w (.inr v) = .inl u) : d.dep u < d.dep v := by
  cases hc : d.ctrl v with
  | none => exact absurd hc hv
  | some c =>
  obtain ⟨p, ls, -, hmem, hpar, -⟩ := node_rec hc
  rw [prnt_of_parW (x := (.inr v : Fin m ⊕ Nat)) hpar] at hp
  obtain ⟨rfl, -⟩ := parTo_inl (node_ok ho hmem).1 hw hp
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (ho.depth v c hc)
  obtain ⟨f, hf⟩ : ∃ f, d.n = f + 1 := ⟨d.n - 1, by have := lt_of_ctrl hv; omega⟩
  have hk' := hk
  rw [hf, depth_succ, hpar] at hk'
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hk'
  have hu : d.depth d.n u = some j := by rw [hf]; exact depth_mono hj
  simp [dep, hk, hu]

/-! ## Children -/

theorem child_of_hasChild {m : Nat} (hm : d.sites.length = m) {x : Par}
    (h : d.hasChild x = true) :
    ∃ w : Fin m ⊕ Nat, (∀ v, w = .inr v → d.ctrl v ≠ none) ∧ d.parW w = some x := by
  simp only [hasChild, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨y, hy, hyx⟩
  · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (List.contains_iff_mem.mp h)
    refine ⟨.inl ⟨i, hm ▸ hi⟩, fun _ h => ?_, ?_⟩
    · cases h
    · show d.sites[i]? = some x
      rw [List.getElem?_eq_getElem hi, e]
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    cases hyi : d.items[i] with
    | edge => rw [hyi] at hyx; cases hyx
    | node c p ls =>
        rw [hyi] at hyx
        have hpx : p = x := by simpa [itemHas] using hyx
        subst hpx
        have he : d.items[i]? = some (.node c p ls) := by
          rw [List.getElem?_eq_getElem hi, hyi]
        refine ⟨.inr i, fun v e => ?_, ?_⟩
        · cases e; unfold ctrl; rw [he]; exact fun e => nomatch e
        · show d.parOf i = some p
          unfold parOf; rw [he]

/-! ## The place graph -/

theorem tight_ctrl : ∀ v, d.n ≤ v → d.ctrl v = none := fun _ hv => ctrl_eq_none hv

/-- **The place graph** of a checked description, at fitting widths. -/
def toPlG (ho : Ok S d) {m w : Nat} (hm : d.sites.length = m) (hw : d.width = w) :
    PlG S m w where
  ctrl := d.ctrl
  prnt := d.prnt m w
  bound := tightBound d.ctrl d.n
  bound_spec := tightBound_spec d.ctrl d.n d.tight_ctrl
  bound_tight := tightBound_tight d.ctrl d.n
  junk := fun v hv => by
    cases hp : d.parOf v with
    | none => show d.prnt m w (.inr v) = .inl v; simp [prnt, hp]
    | some p =>
        obtain ⟨c, hc⟩ := ctrl_of_parOf hp
        rw [hc] at hv; cases hv
  closed := fun x u hx hp => by
    obtain ⟨p, -, hpo, he⟩ := prnt_of_place ho hm x hx
    rw [he] at hp
    obtain ⟨-, c, hc, -⟩ := parTo_inl hpo hw hp
    rw [hc]; exact fun e => nomatch e
  acyclic := ⟨d.dep, fun _ _ hv hp => dep_lt ho hw hv hp⟩
  atomic := fun x u c hx hp hc => by
    obtain ⟨p, -, hpo, he⟩ := prnt_of_place ho hm x hx
    rw [he] at hp
    obtain ⟨-, c', hc', hat⟩ := parTo_inl hpo hw hp
    rw [hc] at hc'; cases hc'; exact hat

/-- **The place graph is hard.** -/
theorem toPlG_hard (ho : Ok S d) {m w : Nat} (hm : d.sites.length = m) (hw : d.width = w) :
    (d.toPlG ho hm hw).Hard := by
  refine ⟨fun r hb => ?_, fun v c hc hat hb => ?_⟩
  · obtain ⟨x, hx, hp⟩ := child_of_hasChild hm (ho.roots r.val (hw ▸ r.isLt))
    refine hb x hx ?_
    show d.prnt m w x = _
    rw [prnt_of_parW hp, parTo_root r.isLt]
  · obtain ⟨x, hx, hp⟩ := child_of_hasChild hm (ho.nonAtomic v c hc hat)
    refine hb x hx ?_
    show d.prnt m w x = _
    rw [prnt_of_parW hp]; rfl

/-! ## The link graph -/

theorem find_isSome (l : List (Nat × Lk)) (x : Nat) :
    ((l.find? (·.1 == x)).map (·.2)).isSome = (l.map (·.1)).contains x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.find?_cons, List.map_cons, List.contains_cons]
      cases h : (a.1 == x) with
      | true =>
          have h' : (x == a.1) = true := by rw [beq_iff_eq] at h ⊢; exact h.symm
          rw [h']; rfl
      | false =>
          have h' : (x == a.1) = false := by
            rw [beq_eq_false_iff_ne] at h ⊢; exact fun e => h e.symm
          rw [h', Bool.false_or, ← ih]

/-- **Every link in the data is a good one.** -/
theorem lkOk_of_link (ho : Ok S d) {p : Pt} {l : Lk} (h : d.link p = some l) :
    d.lkOk l = true := by
  cases p with
  | name x =>
      simp only [link] at h
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ho.inner y (List.mem_of_find?_eq_some hy)
  | port v i =>
      simp only [link] at h
      obtain ⟨ls, hls, hl⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c, hc⟩ := ctrl_of_ports hls
      obtain ⟨p, ls', -, hmem, -, hp⟩ := node_rec hc
      rw [hp] at hls; cases hls
      exact (node_ok ho hmem).2.2 l (List.mem_of_getElem? hl)

theorem isSome_getElem? (l : List Lk) (i : Nat) : (l[i]?).isSome = decide (i < l.length) := by
  rcases Nat.lt_or_ge i l.length with h | h
  · rw [List.getElem?_eq_getElem h]; exact (decide_eq_true h).symm
  · rw [List.getElem?_eq_none h]; exact (decide_eq_false (Nat.not_lt_of_ge h)).symm

theorem isEdge_eq_none {v : Nat} (h : d.n ≤ v) : d.isEdge v = false := by
  unfold isEdge; rw [List.getElem?_eq_none h]

theorem liG_bound_spec (v : Nat) (hv : d.n ≤ v) : ((d.ctrl v).isSome || d.isEdge v) = false := by
  rw [ctrl_eq_none hv, isEdge_eq_none hv]; rfl

theorem liG_bound_tight : d.n = 0 ∨ ((d.ctrl (d.n - 1)).isSome || d.isEdge (d.n - 1)) = true := by
  rcases Nat.eq_zero_or_pos d.n with h | h
  · exact .inl h
  · right
    have hlt : d.n - 1 < d.items.length := Nat.sub_lt h Nat.one_pos
    have he := List.getElem?_eq_getElem hlt
    cases hi : d.items[d.n - 1] with
    | node c p ls =>
        have : d.ctrl (d.n - 1) = some c := by unfold ctrl; rw [he, hi]
        rw [this]; rfl
    | edge =>
        have : d.isEdge (d.n - 1) = true := by unfold isEdge; rw [he, hi]
        rw [this, Bool.or_true]

theorem liG_node_edge (v : Nat) (hv : d.ctrl v ≠ none) : d.isEdge v = false := by
  cases hc : d.ctrl v with
  | none => exact absurd hc hv
  | some c =>
      obtain ⟨p, ls, he, -⟩ := node_rec hc
      unfold isEdge; rw [he]

/-- **The link graph** of a checked description, at fitting names. -/
def toLiG (ho : Ok S d) {X Y : NSet} (hX : ∀ x, X.mem x = (d.inner.map (·.1)).contains x)
    (hY : ∀ y, Y.mem y = d.outer.contains y) : LiG S X Y where
  ctrl := d.ctrl
  edge := d.isEdge
  link := d.link
  bound := d.n
  bound_spec := fun v hv => d.liG_bound_spec v hv
  bound_tight := d.liG_bound_tight
  node_edge := fun v hv => d.liG_node_edge v hv
  dom_name := fun x => (find_isSome d.inner x).trans (hX x).symm
  dom_port := fun v i => by
    show ((d.ports v).bind (·[i]?)).isSome = portB S d.ctrl v i
    cases hc : d.ctrl v with
    | none =>
        have hp : d.ports v = none := by
          cases hp : d.ports v with
          | none => rfl
          | some ls => obtain ⟨c, hc'⟩ := ctrl_of_ports hp; rw [hc] at hc'; cases hc'
        rw [hp]; unfold portB; rw [hc]; rfl
    | some c =>
        obtain ⟨p, ls, -, hmem, -, hp⟩ := node_rec hc
        rw [hp, Option.bind_some, isSome_getElem?, (node_ok ho hmem).2.1]
        unfold portB; rw [hc]
  cod_edge := fun _ _ h => lkOk_of_link ho h
  cod_name := fun _ y h => by
    rw [hY y]; exact lkOk_of_link ho h

/-! ## The builder -/

/-- **The builder**: a checked description fitting `I → J`, as the library's
    hard bigraph `I → J`. -/
def toBigAt (I J : Face) (d : BD Ctrl) (h : d.check S = true) (hf : d.Fits I J) : BigH S I J :=
  ⟨⟨d.toPlG (ok_of_check h) hf.sites hf.width, d.toLiG (ok_of_check h) hf.inner hf.outer, rfl⟩,
    d.toPlG_hard (ok_of_check h) hf.sites hf.width⟩

/-- **The builder at the faces the data describes.** -/
def toBig (d : BD Ctrl) (h : d.check S = true) : BigH S d.inFace d.outFace :=
  toBigAt d.inFace d.outFace d h d.fits_self

/-! ## S1a: the builder is faithful to the data -/

/-- **(S1a)** The bigraph built from `d` has `d`'s nodes and controls, `d`'s
    parents, `d`'s edges and `d`'s links: what the data says is what the
    bigraph is, so a picture of the data is a picture of the bigraph. -/
theorem toBig_faithful {I J : Face} (h : d.check S = true) (hf : d.Fits I J) :
    (toBigAt I J d h hf).big.P.ctrl = d.ctrl ∧
    (toBigAt I J d h hf).big.P.prnt = d.prnt I.width J.width ∧
    (toBigAt I J d h hf).big.L.edge = d.isEdge ∧
    (toBigAt I J d h hf).big.L.link = d.link :=
  ⟨rfl, rfl, rfl, rfl⟩

end BD

end BigraphSim

/-! ## Tests: what `check` accepts and refuses -/

namespace BigraphSim.Test

open Bigraph Bigraph.Concrete BigraphSim

/-- Two controls: a non-atomic `room` with no ports, an atomic `k` with one. -/
inductive T where
  | room | k
  deriving DecidableEq

/-- Their signature. -/
def sig : Sig T where
  ar := fun | .room => 0 | .k => 1
  atomic := fun | .room => false | .k => true
  active := fun _ _ => true

/-- A room holding two `k`s, their ports joined by the edge `3`. -/
def good : BD T :=
  ⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) [.edge 3], .node .k (.node 0) [.edge 3],
    .edge], [], []⟩

example : good.check sig = true := by decide

/-- A room with nothing in it: barren, so not hard. -/
example : (⟨1, [], [.node .room (.root 0) []], [], []⟩ : BD T).check sig = false := by decide
/-- Two rooms each inside the other: a cycle. -/
example : (⟨0, [], [.node .room (.node 1) [], .node .room (.node 0) []], [], []⟩ : BD T).check sig =
    false := by decide
/-- A `k` with no port link: wrong arity. -/
example : (⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) []], [], []⟩ : BD T).check sig =
    false := by decide
/-- A room inside an atomic `k`. -/
example : (⟨1, [.node 0], [.node .k (.root 0) [.edge 2], .node .room (.node 0) [], .edge], [], []⟩ :
    BD T).check sig = false := by decide
/-- A port linked to an outer name that is not there. -/
example : (⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) [.name 7]], [], []⟩ :
    BD T).check sig = false := by decide
/-- A port linked to a node, not an edge. -/
example : (⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) [.edge 0]], [], []⟩ :
    BD T).check sig = false := by decide
/-- A root out of range. -/
example : (⟨1, [], [.node .room (.root 0) [], .node .k (.root 1) [.edge 2], .edge], [], []⟩ :
    BD T).check sig = false := by decide

/-- The builder runs on the good description. -/
def goodBig : BigH sig good.inFace good.outFace := good.toBig (by decide)

end BigraphSim.Test

