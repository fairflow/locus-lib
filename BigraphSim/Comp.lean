/-
  **Composition on data** (statement S1c).

  `B.comp A` describes `B ∘ A`: `B`'s items, then `A`'s shifted past them by
  `k = B.n`.  A parent of `A` that is a root `r` becomes `B`'s parent of the
  site `r`; a link of `A` to an outer name `y` becomes `B`'s link of the inner
  name `y`.  That is the library's `compPrnt` / `compLink` (`lift`, `liftL`),
  computed on data.

  (S1c) is proved against the library's composition, not a second one: the
  bigraph built from `B.comp A` IS `B ∘ (π • A)` in ´BIG_h, where `π` is the
  rotation moving `A`'s support past `B`'s.  The check of the composite is a
  hypothesis: it is computed on data whenever a composite is built, so the
  theorem needs only that it passed.
-/
import BigraphSim.Data

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

/-! ## The rotation `[0, a) → [k, k + a)` -/

/-- **The rotation** sending `[0, a)` to `[k, k + a)` and `[a, a + k)` to
    `[0, k)`, fixing everything from `a + k` on: a permutation of `ℕ`. -/
def rot (k a : Nat) : Perm where
  f := fun v => if v < a then v + k else if v < a + k then v - a else v
  g := fun v => if v < k then v + a else if v < k + a then v - k else v
  fg := fun v => by
    by_cases h1 : v < k
    · have e : (if v < k then v + a else if v < k + a then v - k else v) = v + a := if_pos h1
      rw [e, if_neg (by omega), if_pos (by omega)]; omega
    · by_cases h2 : v < k + a
      · have e : (if v < k then v + a else if v < k + a then v - k else v) = v - k := by
          rw [if_neg h1, if_pos h2]
        rw [e, if_pos (by omega)]; omega
      · have e : (if v < k then v + a else if v < k + a then v - k else v) = v := by
          rw [if_neg h1, if_neg h2]
        rw [e, if_neg (by omega), if_neg (by omega)]
  gf := fun v => by
    by_cases h1 : v < a
    · have e : (if v < a then v + k else if v < a + k then v - a else v) = v + k := if_pos h1
      rw [e, if_neg (by omega), if_pos (by omega)]; omega
    · by_cases h2 : v < a + k
      · have e : (if v < a then v + k else if v < a + k then v - a else v) = v - a := by
          rw [if_neg h1, if_pos h2]
        rw [e, if_pos (by omega)]; omega
      · have e : (if v < a then v + k else if v < a + k then v - a else v) = v := by
          rw [if_neg h1, if_neg h2]
        rw [e, if_neg (by omega), if_neg (by omega)]

theorem rot_f_lt {k a v : Nat} (h : v < a) : (rot k a).f v = v + k := if_pos h

theorem rot_g_lt {k a v : Nat} (h : v < k) : (rot k a).g v = v + a := if_pos h

theorem rot_g_mid {k a v : Nat} (h1 : k ≤ v) (h2 : v < k + a) : (rot k a).g v = v - k := by
  show (if v < k then v + a else if v < k + a then v - k else v) = _
  rw [if_neg (Nat.not_lt_of_ge h1), if_pos h2]

theorem rot_g_ge {k a v : Nat} (h : k + a ≤ v) : (rot k a).g v = v := by
  show (if v < k then v + a else if v < k + a then v - k else v) = _
  rw [if_neg (by omega), if_neg (by omega)]

namespace BD

variable {Ctrl : Type}

/-! ## Reading an item -/

/-- The control of an item. -/
def ictrl : Option (Item Ctrl) → Option Ctrl
  | some (.node c _ _) => some c
  | _ => none

/-- The parent of an item. -/
def ipar : Option (Item Ctrl) → Option Par
  | some (.node _ p _) => some p
  | _ => none

/-- The ports of an item. -/
def iports : Option (Item Ctrl) → Option (List Lk)
  | some (.node _ _ ls) => some ls
  | _ => none

/-- An item is an edge. -/
def iedge : Option (Item Ctrl) → Bool
  | some .edge => true
  | _ => false

theorem ctrl_eq (d : BD Ctrl) (v : Nat) : d.ctrl v = ictrl d.items[v]? := by
  unfold ctrl; generalize d.items[v]? = o
  cases o with
  | none => rfl
  | some i => cases i <;> rfl
theorem parOf_eq (d : BD Ctrl) (v : Nat) : d.parOf v = ipar d.items[v]? := by
  unfold parOf; generalize d.items[v]? = o
  cases o with
  | none => rfl
  | some i => cases i <;> rfl
theorem ports_eq (d : BD Ctrl) (v : Nat) : d.ports v = iports d.items[v]? := by
  unfold ports; generalize d.items[v]? = o
  cases o with
  | none => rfl
  | some i => cases i <;> rfl
theorem isEdge_eq (d : BD Ctrl) (v : Nat) : d.isEdge v = iedge d.items[v]? := by
  unfold isEdge; generalize d.items[v]? = o
  cases o with
  | none => rfl
  | some i => cases i <;> rfl

/-! ## Shifting the inner factor -/

variable (B : BD Ctrl) (k : Nat)

/-- A link of the inner factor, in the composite: an edge moves up by `k`; an
    outer name becomes the outer factor's link of that inner name. -/
def shiftLk : Lk → Lk
  | .edge e => .edge (e + k)
  | .name y => (B.link (.name y)).getD (.name y)

/-- A parent of the inner factor, in the composite: a node moves up by `k`; a
    root becomes the outer factor's parent of that site. -/
def shiftPar : Par → Par
  | .node u => .node (u + k)
  | .root r => B.sites[r]?.getD (.root r)

/-- An item of the inner factor, in the composite. -/
def shiftItem : Item Ctrl → Item Ctrl
  | .node c p ls => .node c (shiftPar B k p) (ls.map (shiftLk B k))
  | .edge => .edge

/-- **The composite `B ∘ A`, on data.** -/
def comp (A : BD Ctrl) : BD Ctrl where
  width := B.width
  sites := A.sites.map (shiftPar B B.n)
  items := B.items ++ A.items.map (shiftItem B B.n)
  inner := A.inner.map (fun x => (x.1, shiftLk B B.n x.2))
  outer := B.outer

variable {B k}

theorem ictrl_shift (o : Option (Item Ctrl)) : ictrl (o.map (shiftItem B k)) = ictrl o := by
  cases o with
  | none => rfl
  | some i => cases i <;> rfl
theorem iedge_shift (o : Option (Item Ctrl)) : iedge (o.map (shiftItem B k)) = iedge o := by
  cases o with
  | none => rfl
  | some i => cases i <;> rfl
theorem ipar_shift (o : Option (Item Ctrl)) :
    ipar (o.map (shiftItem B k)) = (ipar o).map (shiftPar B k) := by
  cases o with
  | none => rfl
  | some i => cases i <;> rfl
theorem iports_shift (o : Option (Item Ctrl)) :
    iports (o.map (shiftItem B k)) = (iports o).map (List.map (shiftLk B k)) := by
  cases o with
  | none => rfl
  | some i => cases i <;> rfl

variable {A : BD Ctrl}

theorem comp_item_lt {v : Nat} (h : v < B.n) : (B.comp A).items[v]? = B.items[v]? :=
  List.getElem?_append_left h

theorem comp_item_ge {v : Nat} (h : B.n ≤ v) :
    (B.comp A).items[v]? = (A.items[v - B.n]?).map (shiftItem B B.n) := by
  show (B.items ++ A.items.map (shiftItem B B.n))[v]? = _
  rw [List.getElem?_append_right h, List.getElem?_map]; rfl

theorem comp_n : (B.comp A).n = B.n + A.n := by
  show (B.items ++ A.items.map _).length = _
  rw [List.length_append, List.length_map]; rfl

/-! ## Reading the composite -/

theorem comp_ctrl_lt {v : Nat} (h : v < B.n) : (B.comp A).ctrl v = B.ctrl v := by
  rw [ctrl_eq, ctrl_eq, comp_item_lt h]
theorem comp_ctrl_ge {v : Nat} (h : B.n ≤ v) : (B.comp A).ctrl v = A.ctrl (v - B.n) := by
  rw [ctrl_eq, ctrl_eq, comp_item_ge h, ictrl_shift]
theorem comp_isEdge_lt {v : Nat} (h : v < B.n) : (B.comp A).isEdge v = B.isEdge v := by
  rw [isEdge_eq, isEdge_eq, comp_item_lt h]
theorem comp_isEdge_ge {v : Nat} (h : B.n ≤ v) : (B.comp A).isEdge v = A.isEdge (v - B.n) := by
  rw [isEdge_eq, isEdge_eq, comp_item_ge h, iedge_shift]
theorem comp_parOf_lt {v : Nat} (h : v < B.n) : (B.comp A).parOf v = B.parOf v := by
  rw [parOf_eq, parOf_eq, comp_item_lt h]
theorem comp_parOf_ge {v : Nat} (h : B.n ≤ v) :
    (B.comp A).parOf v = (A.parOf (v - B.n)).map (shiftPar B B.n) := by
  rw [parOf_eq, parOf_eq, comp_item_ge h, ipar_shift]
theorem comp_ports_lt {v : Nat} (h : v < B.n) : (B.comp A).ports v = B.ports v := by
  rw [ports_eq, ports_eq, comp_item_lt h]
theorem comp_ports_ge {v : Nat} (h : B.n ≤ v) :
    (B.comp A).ports v = (A.ports (v - B.n)).map (List.map (shiftLk B B.n)) := by
  rw [ports_eq, ports_eq, comp_item_ge h, iports_shift]

theorem find_map_pair (l : List (Nat × Lk)) (f : Lk → Lk) (x : Nat) :
    ((l.map (fun y => (y.1, f y.2))).find? (·.1 == x)).map (·.2) =
      ((l.find? (·.1 == x)).map (·.2)).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, List.find?_cons, List.find?_cons]
      cases h : (a.1 == x) with
      | true => rfl
      | false => exact ih

theorem comp_link_name (x : Nat) :
    (B.comp A).link (.name x) = (A.link (.name x)).map (shiftLk B B.n) :=
  find_map_pair A.inner (shiftLk B B.n) x

/-- Not a node or an edge beyond the support. -/
theorem ctrl_ge {d : BD Ctrl} {v : Nat} (h : d.n ≤ v) : d.ctrl v = none := ctrl_eq_none h
theorem parOf_ge {d : BD Ctrl} {v : Nat} (h : d.n ≤ v) : d.parOf v = none := by
  rw [parOf_eq, List.getElem?_eq_none h]; rfl
theorem ports_ge {d : BD Ctrl} {v : Nat} (h : d.n ≤ v) : d.ports v = none := by
  rw [ports_eq, List.getElem?_eq_none h]; rfl

/-- Not a node: no parent and no ports. -/
theorem parOf_of_ctrl_none {d : BD Ctrl} {v : Nat} (h : d.ctrl v = none) : d.parOf v = none := by
  cases hp : d.parOf v with
  | none => rfl
  | some p => obtain ⟨c, hc⟩ := ctrl_of_parOf hp; rw [hc] at h; cases h
theorem ports_of_ctrl_none {d : BD Ctrl} {v : Nat} (h : d.ctrl v = none) : d.ports v = none := by
  cases hp : d.ports v with
  | none => rfl
  | some p => obtain ⟨c, hc⟩ := ctrl_of_ports hp; rw [hc] at h; cases h

theorem lt_of_isEdge {d : BD Ctrl} {v : Nat} (h : d.isEdge v = true) : v < d.n :=
  Nat.lt_of_not_le fun hle => by rw [isEdge_eq_none hle] at h; cases h

/-! ## S1c -/

variable {S : Sig Ctrl} {I J K : Face}

/-- **A good parent of the inner factor, read through the composite**, is the
    shifted parent. -/
theorem lift_parTo (hB : Ok S B) (hfA : A.Fits I J) (hfB : B.Fits J K)
    {p : Par} (hp : A.parOk S p = true) :
    PlG.lift (B.toPlG hB hfB.sites hfB.width)
        (PlG.rename (rot B.n A.n) (parTo J.width p)) =
      parTo K.width (shiftPar B B.n p) := by
  cases p with
  | node u =>
      simp only [parOk] at hp
      cases hc : A.ctrl u with
      | none => rw [hc] at hp; cases hp
      | some c =>
          have hu : u < A.n := lt_of_ctrl (by rw [hc]; exact fun e => nomatch e)
          show Sum.inl ((rot B.n A.n).f u) = Sum.inl (u + B.n)
          rw [rot_f_lt hu]
  | root r =>
      simp only [parOk, decide_eq_true_eq] at hp
      have hr : r < J.width := hfA.width ▸ hp
      have hrB : r < B.sites.length := hfB.sites ▸ hr
      rw [parTo_root hr]
      show B.prnt J.width K.width (.inl ⟨r, hr⟩) = _
      simp only [prnt, shiftPar, List.getElem?_eq_getElem hrB, Option.getD_some]

/-- **A good link of the inner factor, read through the composite**, is the
    shifted link. -/
theorem liftL_renameL (hB : Ok S B) (hfA : A.Fits I J) (hfB : B.Fits J K)
    {l : Lk} (hl : A.lkOk l = true) :
    (LiG.renameL (rot B.n A.n) (some l)).bind (LiG.liftL (B.toLiG hB hfB.inner hfB.outer)) =
      some (shiftLk B B.n l) := by
  cases l with
  | edge e =>
      have he : e < A.n := lt_of_isEdge hl
      show some (Lk.edge ((rot B.n A.n).f e)) = some (Lk.edge (e + B.n))
      rw [rot_f_lt he]
  | name y =>
      have h1 : J.names.mem y = true := (hfA.outer y).trans hl
      have h2 := (find_isSome B.inner y).trans ((hfB.inner y).symm.trans h1)
      show B.link (.name y) = some ((B.link (.name y)).getD (.name y))
      cases h : B.link (.name y) with
      | none => rw [link] at h; rw [h] at h2; cases h2
      | some l' => rfl

/-- The composite fits `I → K`. -/
theorem comp_fits (hfA : A.Fits I J) (hfB : B.Fits J K) : (B.comp A).Fits I K where
  sites := (List.length_map _).trans hfA.sites
  inner := fun x => by
    rw [hfA.inner x]
    show _ = ((A.inner.map (fun y => (y.1, shiftLk B B.n y.2))).map
      (fun y : Nat × Lk => y.1)).contains x
    rw [List.map_map]; rfl
  width := hfB.width
  outer := hfB.outer

/-- The trichotomy every pointwise argument below runs on: `v` is in `B`'s
    support, in `A`'s shifted support, or beyond both. -/
theorem tri (b a v : Nat) : v < b ∨ (b ≤ v ∧ v < b + a) ∨ b + a ≤ v := by
  rcases Nat.lt_or_ge v b with h | h
  · exact .inl h
  · rcases Nat.lt_or_ge v (b + a) with h' | h'
    · exact .inr (.inl ⟨h, h'⟩)
    · exact .inr (.inr h')

/-- **(S1c) Composition on data is the library's composition.**  For checked
    descriptions `A : I → J` and `B : J → K` whose composite passes the check,
    the bigraph built from `B.comp A` is `B ∘ (π • A)` in ´BIG_h, `π` the
    rotation moving `A`'s support past `B`'s. -/
theorem comp_sound (hA : A.check S = true) (hB : B.check S = true) (hfA : A.Fits I J)
    (hfB : B.Fits J K) (hC : (B.comp A).check S = true) :
    (BIGH S).Comp (toBigAt J K B hB hfB) ((toBigAt I J A hA hfA).tr (rot B.n A.n))
      (toBigAt I K (B.comp A) hC (comp_fits hfA hfB)) := by
  have oA := ok_of_check hA
  have oB := ok_of_check hB
  -- the controls agree
  have hctrl : ∀ v, (B.comp A).ctrl v =
      (match A.ctrl ((rot B.n A.n).g v) with | some c => some c | none => B.ctrl v) := by
    intro v
    rcases tri B.n A.n v with h | ⟨h1, h2⟩ | h
    · rw [rot_g_lt h, comp_ctrl_lt h, ctrl_ge (d := A) (by omega)]
    · rw [rot_g_mid h1 h2, comp_ctrl_ge h1]
      cases A.ctrl (v - B.n) with
      | some c => rfl
      | none => exact (ctrl_ge h1).symm
    · rw [rot_g_ge h, comp_ctrl_ge (by omega), ctrl_ge (d := A) (v := v - B.n) (by omega),
        ctrl_ge (d := A) (v := v) (by omega), ctrl_ge (d := B) (v := v) (by omega)]
  refine ⟨fun v ⟨hv1, hv2⟩ => ?_, ?_⟩
  · -- disjoint supports
    change ((A.ctrl ((rot B.n A.n).g v)).isSome || A.isEdge ((rot B.n A.n).g v)) = true at hv1
    change ((B.ctrl v).isSome || B.isEdge v) = true at hv2
    rcases Nat.lt_or_ge v B.n with h | h
    · rw [rot_g_lt h, ctrl_ge (by omega), isEdge_eq_none (by omega)] at hv1; cases hv1
    · rw [ctrl_ge h, isEdge_eq_none h] at hv2; cases hv2
  · refine Big.ext (PlG.ext (funext hctrl) ?_) (LiG.ext (funext hctrl) ?_ ?_)
    · -- the parents agree
      funext x
      cases x with
      | inl s =>
          have hs : s.val < A.sites.length := Nat.lt_of_lt_of_eq s.isLt hfA.sites.symm
          have e1 : A.prnt I.width J.width (.inl s) = parTo J.width A.sites[s.val] :=
            prnt_of_parW (x := .inl s) (List.getElem?_eq_getElem hs)
          have e2 : (B.comp A).prnt I.width K.width (.inl s) =
              parTo K.width (shiftPar B B.n A.sites[s.val]) := by
            refine prnt_of_parW (x := .inl s) ?_
            show (A.sites.map (shiftPar B B.n))[s.val]? = _
            rw [List.getElem?_map, List.getElem?_eq_getElem hs]; rfl
          show (B.comp A).prnt I.width K.width (.inl s) =
            PlG.lift (B.toPlG oB hfB.sites hfB.width)
              (PlG.rename (rot B.n A.n) (A.prnt I.width J.width (.inl s)))
          rw [e1, e2, lift_parTo oB hfA hfB (oA.sites _ (List.getElem_mem hs))]
      | inr v =>
          show (B.comp A).prnt I.width K.width (.inr v) =
            (match A.ctrl ((rot B.n A.n).g v) with
              | some _ => PlG.lift (B.toPlG oB hfB.sites hfB.width)
                  (PlG.rename (rot B.n A.n) (A.prnt I.width J.width (.inr ((rot B.n A.n).g v))))
              | none => B.prnt J.width K.width (.inr v))
          rcases tri B.n A.n v with h | ⟨h1, h2⟩ | h
          · rw [rot_g_lt h, ctrl_ge (d := A) (by omega)]
            show (match (B.comp A).parOf v with
              | some p => parTo K.width p | none => .inl v) =
              (match B.parOf v with | some p => parTo K.width p | none => .inl v)
            rw [comp_parOf_lt h]
          · rw [rot_g_mid h1 h2]
            cases hc : A.ctrl (v - B.n) with
            | some c =>
                obtain ⟨p, ls, -, hmem, hp, -⟩ := node_rec hc
                have e1 : A.prnt I.width J.width (.inr (v - B.n)) = parTo J.width p :=
                  prnt_of_parW (x := .inr (v - B.n)) hp
                have e2 : (B.comp A).prnt I.width K.width (.inr v) =
                    parTo K.width (shiftPar B B.n p) := by
                  refine prnt_of_parW (x := .inr v) ?_
                  show (B.comp A).parOf v = _
                  rw [comp_parOf_ge h1, hp]; rfl
                rw [e1, e2, lift_parTo oB hfA hfB (node_ok oA hmem).1]
            | none =>
                show (match (B.comp A).parOf v with
                  | some p => parTo K.width p | none => .inl v) =
                  (match B.parOf v with | some p => parTo K.width p | none => .inl v)
                rw [comp_parOf_ge h1, parOf_of_ctrl_none hc, parOf_ge h1]; rfl
          · rw [rot_g_ge h, ctrl_ge (d := A) (by omega)]
            show (match (B.comp A).parOf v with
              | some p => parTo K.width p | none => .inl v) =
              (match B.parOf v with | some p => parTo K.width p | none => .inl v)
            rw [comp_parOf_ge (by omega), parOf_ge (d := A) (by omega), parOf_ge (d := B) (by omega)]
            rfl
    · -- the edges agree
      funext v
      show (B.comp A).isEdge v = (A.isEdge ((rot B.n A.n).g v) || B.isEdge v)
      rcases tri B.n A.n v with h | ⟨h1, h2⟩ | h
      · rw [rot_g_lt h, comp_isEdge_lt h, isEdge_eq_none (d := A) (by omega), Bool.false_or]
      · rw [rot_g_mid h1 h2, comp_isEdge_ge h1, isEdge_eq_none (d := B) h1, Bool.or_false]
      · rw [rot_g_ge h, comp_isEdge_ge (by omega), isEdge_eq_none (d := A) (v := v - B.n)
          (by omega), isEdge_eq_none (d := A) (v := v) (by omega),
          isEdge_eq_none (d := B) (v := v) (by omega)]; rfl
    · -- the links agree
      funext pt
      cases pt with
      | name x =>
          show (B.comp A).link (.name x) =
            (LiG.renameL (rot B.n A.n) (A.link (.name x))).bind
              (LiG.liftL (B.toLiG oB hfB.inner hfB.outer))
          rw [comp_link_name]
          cases hl : A.link (.name x) with
          | none => rfl
          | some l => rw [liftL_renameL oB hfA hfB (lkOk_of_link oA hl)]; rfl
      | port v i =>
          show ((B.comp A).ports v).bind (·[i]?) =
            (match A.ctrl ((rot B.n A.n).g v) with
              | some _ => (LiG.renameL (rot B.n A.n) (A.link (.port ((rot B.n A.n).g v) i))).bind
                  (LiG.liftL (B.toLiG oB hfB.inner hfB.outer))
              | none => (B.ports v).bind (·[i]?))
          rcases tri B.n A.n v with h | ⟨h1, h2⟩ | h
          · rw [rot_g_lt h, ctrl_ge (d := A) (by omega), comp_ports_lt h]
          · rw [rot_g_mid h1 h2, comp_ports_ge h1]
            cases hc : A.ctrl (v - B.n) with
            | some c =>
                obtain ⟨p, ls, -, hmem, -, hp⟩ := node_rec hc
                show _ = (LiG.renameL (rot B.n A.n) ((A.ports (v - B.n)).bind (·[i]?))).bind _
                rw [hp, Option.map_some, Option.bind_some, Option.bind_some, List.getElem?_map]
                cases hl : ls[i]? with
                | none => rfl
                | some l =>
                    rw [Option.map_some,
                      liftL_renameL oB hfA hfB ((node_ok oA hmem).2.2 l (List.mem_of_getElem? hl))]
            | none =>
                rw [ports_of_ctrl_none hc, ports_ge (d := B) h1]; rfl
          · rw [rot_g_ge h, ctrl_ge (d := A) (by omega), comp_ports_ge (by omega),
              ports_ge (d := A) (v := v - B.n) (by omega), ports_ge (d := B) (v := v) (by omega)]
            rfl

end BD

end BigraphSim


/-! ## Test: a room put round `good`'s room -/

namespace BigraphSim.Test

open Bigraph Bigraph.Concrete BigraphSim

/-- A context `⟨1, ∅⟩ → ⟨1, ∅⟩`: one room round the site. -/
def wrap : BD T := ⟨1, [.node 0], [.node .room (.root 0) []], [], []⟩

example : wrap.check sig = true := by decide
/-- The composite: a room holding a room holding two `k`s on one edge. -/
example : wrap.comp good = ⟨1, [], [.node .room (.root 0) [], .node .room (.node 0) [],
    .node .k (.node 1) [.edge 4], .node .k (.node 1) [.edge 4], .edge], [], []⟩ := by decide
example : (wrap.comp good).check sig = true := by decide

/-- S1c, instantiated: the built composite is `wrap ∘ (π • good)`. -/
example : (BIGH sig).Comp (BD.toBigAt good.outFace good.outFace wrap (by decide)
      ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩)
    ((BD.toBigAt good.inFace good.outFace good (by decide) good.fits_self).tr (rot 1 4))
    (BD.toBigAt good.inFace good.outFace (wrap.comp good) (by decide)
      (BD.comp_fits good.fits_self ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩)) :=
  BD.comp_sound _ _ _ _ _

end BigraphSim.Test
