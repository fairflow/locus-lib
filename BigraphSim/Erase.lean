/-
  **Erasing the data of controls is a simulation** (statement
  E1), and **the controls of a built bigraph** (the bridge lemma of F1).

  A map `κ : Ctrl → K` forgets the data a control carries (`word w ↦ word`).
  `mapCtrl κ` renames every node's control and changes nothing else.  If `κ`
  ERASES the signature `S` to `SK` (it keeps arity, atomicity and activity),
  then every check the occurrence checker makes is unchanged by the
  renaming, so a certified step of the model is mapped to a certified step
  of the erased rule in the erased agent (`Occ.check_mapCtrl`).  The family
  is replaced by the erased rule itself, given explicitly.

  `mapCtrl` need not be injective: nothing below inverts it.  The match
  `o.whole.perm o.ren = a` is carried across by `perm_mapCtrl`.
-/
import BigraphSim.Prov

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

variable {Ctrl K : Type} (κ : Ctrl → K)

/-- **`κ` erases `S` to `SK`**: the same arity, atomicity and activity. -/
structure Erases (S : Sig Ctrl) (SK : Sig K) (κ : Ctrl → K) : Prop where
  ar : ∀ c, SK.ar (κ c) = S.ar c
  atomic : ∀ c, SK.atomic (κ c) = S.atomic c
  active : ∀ c h h', SK.active (κ c) h' = S.active c h

/-- An item with its control renamed. -/
def Item.mapCtrl : Item Ctrl → Item K
  | .node c p ls => .node (κ c) p ls
  | .edge => .edge

/-- **A description with every control renamed**; nothing else changes. -/
def BD.mapCtrl (d : BD Ctrl) : BD K :=
  ⟨d.width, d.sites, d.items.map (Item.mapCtrl κ), d.inner, d.outer⟩

/-- A rule with every control renamed. -/
def RuleD.mapCtrl (r : RuleD Ctrl) : RuleD K :=
  ⟨r.redex.mapCtrl κ, r.reactum.mapCtrl κ, r.eta⟩

/-- An occurrence certificate with every control renamed; the names and the
    renumbering are unchanged. -/
def Occ.mapCtrl (o : Occ Ctrl) : Occ K :=
  ⟨o.rule.mapCtrl κ, o.names, o.ctx.mapCtrl κ, o.param.mapCtrl κ, o.ren⟩

theorem Erases.passive {S : Sig Ctrl} {SK : Sig K} {κ : Ctrl → K} (hκ : Erases S SK κ)
    (c : Ctrl) : SK.passive (κ c) = S.passive c := by
  cases ha : S.atomic c with
  | true =>
      rw [Sig.atomic_passive S ha, Sig.atomic_passive SK ((hκ.atomic c).trans ha)]
  | false =>
      have ha' : SK.atomic (κ c) = false := (hκ.atomic c).trans ha
      rw [Sig.active_not_passive S ha, Sig.active_not_passive SK ha', hκ.active c ha ha']

namespace BD

variable {κ}

/-! ## Reading the renamed data -/

theorem items_mapCtrl_get (d : BD Ctrl) (v : Nat) :
    (d.mapCtrl κ).items[v]? = d.items[v]?.map (Item.mapCtrl κ) := List.getElem?_map

theorem sites_mapCtrl (d : BD Ctrl) : (d.mapCtrl κ).sites = d.sites := rfl

theorem n_mapCtrl (d : BD Ctrl) : (d.mapCtrl κ).n = d.n := List.length_map _

theorem ctrl_mapCtrl (d : BD Ctrl) (v : Nat) : (d.mapCtrl κ).ctrl v = (d.ctrl v).map κ := by
  rw [ctrl_eq, ctrl_eq, items_mapCtrl_get]
  cases d.items[v]? with
  | none => rfl
  | some i => cases i <;> rfl

theorem parOf_mapCtrl (d : BD Ctrl) (v : Nat) : (d.mapCtrl κ).parOf v = d.parOf v := by
  rw [parOf_eq, parOf_eq, items_mapCtrl_get]
  cases d.items[v]? with
  | none => rfl
  | some i => cases i <;> rfl

theorem ports_mapCtrl (d : BD Ctrl) (v : Nat) : (d.mapCtrl κ).ports v = d.ports v := by
  rw [ports_eq, ports_eq, items_mapCtrl_get]
  cases d.items[v]? with
  | none => rfl
  | some i => cases i <;> rfl

theorem isEdge_mapCtrl (d : BD Ctrl) (v : Nat) : (d.mapCtrl κ).isEdge v = d.isEdge v := by
  rw [isEdge_eq, isEdge_eq, items_mapCtrl_get]
  cases d.items[v]? with
  | none => rfl
  | some i => cases i <;> rfl

theorem link_mapCtrl (d : BD Ctrl) : (d.mapCtrl κ).link = d.link := by
  funext p
  cases p with
  | name x => rfl
  | port v i => show ((d.mapCtrl κ).ports v).bind _ = (d.ports v).bind _; rw [ports_mapCtrl]

theorem depth_mapCtrl (d : BD Ctrl) : (d.mapCtrl κ).depth = d.depth := by
  funext f
  induction f with
  | zero => rfl
  | succ f ih => funext v; rw [depth_succ, depth_succ, parOf_mapCtrl, ih]

theorem rootUp_mapCtrl (d : BD Ctrl) : (d.mapCtrl κ).rootUp = d.rootUp := by
  funext f
  induction f with
  | zero => rfl
  | succ f ih => funext v; rw [rootUp_succ, rootUp_succ, parOf_mapCtrl, ih]

theorem itemHas_mapCtrl (x : Par) (i : Item Ctrl) : itemHas x (i.mapCtrl κ) = itemHas x i := by
  cases i <;> rfl

theorem hasChild_mapCtrl (d : BD Ctrl) (x : Par) : (d.mapCtrl κ).hasChild x = d.hasChild x := by
  show (d.sites.contains x || (d.items.map (Item.mapCtrl κ)).any (itemHas x)) = _
  rw [List.any_map]
  have : (itemHas x ∘ Item.mapCtrl κ) = itemHas x := funext fun i => itemHas_mapCtrl x i
  rw [this]; rfl

theorem points_mapCtrl (d : BD Ctrl) : (d.mapCtrl κ).points = d.points := by
  unfold points
  rw [n_mapCtrl]
  congr 1
  congr 1
  funext v
  rw [ports_mapCtrl]

/-! ## The check is unchanged -/

theorem all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x, f x = g x) :
    l.all f = l.all g := by
  rw [funext h]

variable {S : Sig Ctrl} {SK : Sig K}

theorem parOk_mapCtrl (hκ : Erases S SK κ) (d : BD Ctrl) (p : Par) :
    (d.mapCtrl κ).parOk SK p = d.parOk S p := by
  cases p with
  | root r => rfl
  | node u =>
      show (match (d.mapCtrl κ).ctrl u with | some c => !SK.atomic c | none => false) =
        (match d.ctrl u with | some c => !S.atomic c | none => false)
      rw [ctrl_mapCtrl]
      cases d.ctrl u with
      | none => rfl
      | some c => show (!SK.atomic (κ c)) = !S.atomic c; rw [hκ.atomic]

theorem lkOk_mapCtrl (d : BD Ctrl) (l : Lk) : (d.mapCtrl κ).lkOk l = d.lkOk l := by
  cases l with
  | edge e => show (d.mapCtrl κ).isEdge e = d.isEdge e; rw [isEdge_mapCtrl]
  | name y => rfl

theorem lkOk_mapCtrl' (d : BD Ctrl) : (d.mapCtrl κ).lkOk = d.lkOk :=
  funext (lkOk_mapCtrl d)

theorem itemOk_mapCtrl (hκ : Erases S SK κ) (d : BD Ctrl) (i : Item Ctrl) :
    (d.mapCtrl κ).itemOk SK (i.mapCtrl κ) = d.itemOk S i := by
  cases i with
  | edge => rfl
  | node c p ls =>
      show ((d.mapCtrl κ).parOk SK p && ls.length == SK.ar (κ c) && ls.all (d.mapCtrl κ).lkOk) =
        (d.parOk S p && ls.length == S.ar c && ls.all d.lkOk)
      rw [parOk_mapCtrl hκ, hκ.ar, lkOk_mapCtrl']

/-- **The check is unchanged by an erasing renaming.** -/
theorem check_mapCtrl (hκ : Erases S SK κ) (d : BD Ctrl) :
    (d.mapCtrl κ).check SK = d.check S := by
  have h1 : (d.mapCtrl κ).parOk SK = d.parOk S := funext (parOk_mapCtrl hκ d)
  have h2 : (d.mapCtrl κ).items.all ((d.mapCtrl κ).itemOk SK) = d.items.all (d.itemOk S) := by
    show (d.items.map (Item.mapCtrl κ)).all _ = _
    rw [List.all_map]
    have : ((d.mapCtrl κ).itemOk SK ∘ Item.mapCtrl κ) = d.itemOk S :=
      funext (itemOk_mapCtrl hκ d)
    rw [this]
  have h5 : (d.mapCtrl κ).hasChild = d.hasChild := funext (hasChild_mapCtrl d)
  unfold check
  rw [h1, h2, lkOk_mapCtrl', n_mapCtrl, h5]
  -- the two `Nodup` conjuncts read `outer` and `inner`, which the renaming keeps
  congr 1
  congr 1
  congr 1
  · congr 2
    refine all_congr' fun v => ?_
    rw [ctrl_mapCtrl, depth_mapCtrl]
    cases d.ctrl v <;> rfl
  · refine all_congr' fun v => ?_
    rw [ctrl_mapCtrl]
    cases d.ctrl v with
    | none => rfl
    | some c => show (SK.atomic (κ c) || _) = _; rw [hκ.atomic]

/-- Activity is unchanged by an erasing renaming. -/
theorem actUp_mapCtrl (hκ : Erases S SK κ) (d : BD Ctrl) :
    ∀ f p, (d.mapCtrl κ).actUp SK f p = d.actUp S f p
  | 0, _ => rfl
  | _ + 1, .root _ => rfl
  | f + 1, .node u => by
      show (match (d.mapCtrl κ).ctrl u, (d.mapCtrl κ).parOf u with
        | some c, some p => !SK.passive c && (d.mapCtrl κ).actUp SK f p
        | _, _ => false) = (match d.ctrl u, d.parOf u with
        | some c, some p => !S.passive c && d.actUp S f p
        | _, _ => false)
      rw [ctrl_mapCtrl, parOf_mapCtrl]
      cases d.ctrl u with
      | none => rfl
      | some c =>
          cases d.parOf u with
          | none => rfl
          | some p =>
              show (!SK.passive (κ c) && _) = _
              rw [hκ.passive, actUp_mapCtrl hκ d f p]

theorem active_mapCtrl (hκ : Erases S SK κ) (d : BD Ctrl) :
    (d.mapCtrl κ).active SK = d.active S := by
  have : (d.mapCtrl κ).activeAt SK = d.activeAt S := funext fun s => by
    unfold activeAt
    rw [n_mapCtrl, sites_mapCtrl]
    cases d.sites[s]? with
    | none => rfl
    | some p => exact actUp_mapCtrl hκ d _ p
  unfold active
  rw [this]; rfl

theorem discrete_mapCtrl (d : BD Ctrl) : (d.mapCtrl κ).discrete = d.discrete := by
  unfold discrete
  rw [points_mapCtrl, link_mapCtrl]
  congr 1
  show (d.items.map (Item.mapCtrl κ)).all _ = _
  rw [List.all_map]
  refine all_congr' fun i => ?_
  cases i <;> rfl

/-! ## The operations commute with the renaming -/

theorem shiftItem_mapCtrl (B : BD Ctrl) (k : Nat) (i : Item Ctrl) :
    shiftItem (B.mapCtrl κ) k (i.mapCtrl κ) = (shiftItem B k i).mapCtrl κ := by
  cases i <;> rfl

theorem comp_mapCtrl (B A : BD Ctrl) : (B.comp A).mapCtrl κ = (B.mapCtrl κ).comp (A.mapCtrl κ) := by
  show BD.mk _ _ _ _ _ = BD.mk _ _ _ _ _
  rw [n_mapCtrl]
  congr 1
  show List.map (Item.mapCtrl κ) (B.items ++ A.items.map (shiftItem B B.n)) =
    B.items.map (Item.mapCtrl κ) ++ (A.items.map (Item.mapCtrl κ)).map (shiftItem (B.mapCtrl κ) B.n)
  rw [List.map_append, List.map_map, List.map_map]
  congr 2
  exact funext fun i => (shiftItem_mapCtrl B B.n i).symm

theorem tensorId_mapCtrl (d : BD Ctrl) (X : List Nat) :
    (d.tensorId X).mapCtrl κ = (d.mapCtrl κ).tensorId X := rfl

theorem renItem_mapCtrl (ρ : Ren) (i : Item Ctrl) :
    renItem ρ (i.mapCtrl κ) = (renItem ρ i).mapCtrl κ := by
  cases i <;> rfl

theorem perm_mapCtrl (d : BD Ctrl) (ρ : Ren) : (d.perm ρ).mapCtrl κ = (d.mapCtrl κ).perm ρ := by
  show BD.mk _ _ _ _ _ = BD.mk _ _ _ _ _
  congr 1
  show List.map (Item.mapCtrl κ) (ρ.bwd.map fun i => renItem ρ (d.items[i]?.getD .edge)) =
    ρ.bwd.map fun i => renItem ρ ((d.items.map (Item.mapCtrl κ))[i]?.getD .edge)
  rw [List.map_map]
  congr 1
  funext i
  show (renItem ρ (d.items[i]?.getD .edge)).mapCtrl κ = _
  rw [List.getElem?_map]
  cases d.items[i]? with
  | none => rfl
  | some it => exact (renItem_mapCtrl ρ it).symm

theorem kept_mapCtrl (d : BD Ctrl) (eta : List Nat) : (d.mapCtrl κ).kept eta = d.kept eta := by
  unfold kept; rw [n_mapCtrl, rootUp_mapCtrl]

theorem instPar_mapCtrl (d : BD Ctrl) (eta : List Nat) :
    (d.mapCtrl κ).instPar eta = d.instPar eta := by
  funext j p
  cases p with
  | root r => rfl
  | node u => show Par.node _ = Par.node _; rw [kept_mapCtrl]

theorem inst_mapCtrl (d : BD Ctrl) (eta : List Nat) :
    (d.inst eta).mapCtrl κ = (d.mapCtrl κ).inst eta := by
  show BD.mk _ _ _ _ _ = BD.mk _ _ _ _ _
  congr 1
  show List.map (Item.mapCtrl κ) ((d.kept eta).map (d.instItem eta)) =
    ((d.mapCtrl κ).kept eta).map ((d.mapCtrl κ).instItem eta)
  rw [kept_mapCtrl, List.map_map]
  congr 1
  funext x
  show (d.instItem eta x).mapCtrl κ = (match (d.mapCtrl κ).items[x.2]? with
    | some (.node c p ls) => .node c ((d.mapCtrl κ).instPar eta x.1 p) ls
    | _ => .edge)
  rw [items_mapCtrl_get, instPar_mapCtrl]
  unfold instItem
  cases d.items[x.2]? with
  | none => rfl
  | some it => cases it <;> rfl

theorem instBound_mapCtrl (d : BD Ctrl) (eta : List Nat) :
    (d.mapCtrl κ).instBound eta = d.instBound eta := by
  unfold instBound; rw [n_mapCtrl]

theorem instRen_mapCtrl (d : BD Ctrl) (eta : List Nat) :
    (d.mapCtrl κ).instRen eta = d.instRen eta := by
  unfold instRen; rw [kept_mapCtrl, instBound_mapCtrl]

theorem ctrls_mapCtrl (d : BD Ctrl) : (d.mapCtrl κ).ctrls = d.ctrls.map κ := by
  show (d.items.map (Item.mapCtrl κ)).filterMap Item.ctl = (d.items.filterMap Item.ctl).map κ
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext i
  cases i <;> rfl

end BD

namespace RuleD

variable {κ} {S : Sig Ctrl} {SK : Sig K}

theorem check_mapCtrl (hκ : Erases S SK κ) (r : RuleD Ctrl) :
    (r.mapCtrl κ).check SK = r.check S := by
  unfold check
  rw [show (r.mapCtrl κ).redex = r.redex.mapCtrl κ from rfl,
    show (r.mapCtrl κ).reactum = r.reactum.mapCtrl κ from rfl,
    BD.check_mapCtrl hκ, BD.check_mapCtrl hκ]
  rfl

end RuleD

/-! ## E1 -/

namespace Occ

variable {κ} {S : Sig Ctrl} {SK : Sig K}

theorem redexX_mapCtrl (o : Occ Ctrl) : (o.mapCtrl κ).redexX = o.redexX.mapCtrl κ := rfl
theorem reactumX_mapCtrl (o : Occ Ctrl) : (o.mapCtrl κ).reactumX = o.reactumX.mapCtrl κ := rfl

theorem redexG_mapCtrl (o : Occ Ctrl) : (o.mapCtrl κ).redexG = o.redexG.mapCtrl κ :=
  (BD.comp_mapCtrl o.redexX o.param).symm

theorem inst_mapCtrl (o : Occ Ctrl) : (o.mapCtrl κ).inst = o.inst.mapCtrl κ :=
  (BD.inst_mapCtrl o.param o.rule.eta).symm

theorem reactumG_mapCtrl (o : Occ Ctrl) : (o.mapCtrl κ).reactumG = o.reactumG.mapCtrl κ := by
  unfold reactumG; rw [inst_mapCtrl, reactumX_mapCtrl, BD.comp_mapCtrl]

theorem whole_mapCtrl (o : Occ Ctrl) : (o.mapCtrl κ).whole = o.whole.mapCtrl κ := by
  unfold whole; rw [redexG_mapCtrl, BD.comp_mapCtrl]; rfl

theorem result_mapCtrl (o : Occ Ctrl) : (o.mapCtrl κ).result = o.result.mapCtrl κ := by
  unfold result; rw [reactumG_mapCtrl, BD.comp_mapCtrl]; rfl

theorem sameB_of_same {l l' : List Nat} (h : ∀ x, l.contains x = l'.contains x) :
    sameB l l' = true := by
  unfold sameB
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨fun x hx => (h x).symm.trans (List.contains_iff_mem.mpr hx),
    fun x hx => (h x).trans (List.contains_iff_mem.mpr hx)⟩

/-- **The converse of `ok_of_check`.** -/
theorem check_of_ok [DecidableEq Ctrl] {fam : RuleD Ctrl → Bool} {a : BD Ctrl} {o : Occ Ctrl}
    (ok : Ok S fam a o) : o.check S fam a = true := by
  unfold check
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok.fam, ok.rule⟩, ok.names⟩, ok.namesNodup⟩, ok.param⟩, ok.discrete⟩,
    ok.pSites⟩, ok.pInner⟩, ok.pWidth⟩, sameB_of_same ok.pOuter⟩, ok.redexX⟩, ok.redexG⟩, ok.ctx⟩,
    ok.active⟩, ok.cSites⟩, sameB_of_same ok.cInner⟩, ok.cWidth⟩, sameB_of_same ok.cOuter⟩,
    ok.whole⟩, ok.ren⟩, ok.match_⟩, ok.inst⟩, ok.instRen⟩, ok.reactumX⟩, ok.reactumG⟩, ok.result⟩

/-- **(E1) Erasing the data is a simulation.**  If the certificate `o`
    checks against `a` for the family `fam`, then the erased certificate
    checks against the erased agent, for the erased rule given explicitly
    (any family containing it), and its result is the erased result. -/
theorem check_mapCtrl [DecidableEq Ctrl] [DecidableEq K] (hκ : Erases S SK κ)
    {fam : RuleD Ctrl → Bool} {a : BD Ctrl} {o : Occ Ctrl} (h : o.check S fam a = true) :
    (o.mapCtrl κ).check SK (fun _ => true) (a.mapCtrl κ) = true ∧
    (o.mapCtrl κ).rule = o.rule.mapCtrl κ ∧
    (o.mapCtrl κ).result = o.result.mapCtrl κ := by
  have ok := ok_of_check h
  refine ⟨check_of_ok ⟨rfl, ?_, ok.names, ok.namesNodup, ?_, ?_, ok.pSites, ok.pInner, ok.pWidth, ok.pOuter,
    ?_, ?_, ?_, ?_, ok.cSites, ok.cInner, ok.cWidth, ok.cOuter, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, result_mapCtrl o⟩
  · exact (RuleD.check_mapCtrl hκ o.rule).trans ok.rule
  · exact (BD.check_mapCtrl hκ o.param).trans ok.param
  · exact (BD.discrete_mapCtrl o.param).trans ok.discrete
  · rw [redexX_mapCtrl, BD.check_mapCtrl hκ]; exact ok.redexX
  · rw [redexG_mapCtrl, BD.check_mapCtrl hκ]; exact ok.redexG
  · exact (BD.check_mapCtrl hκ o.ctx).trans ok.ctx
  · exact (BD.active_mapCtrl hκ o.ctx).trans ok.active
  · rw [whole_mapCtrl, BD.check_mapCtrl hκ]; exact ok.whole
  · rw [whole_mapCtrl, BD.n_mapCtrl]; exact ok.ren
  · rw [whole_mapCtrl, ← BD.perm_mapCtrl]; exact congrArg (BD.mapCtrl κ) ok.match_
  · rw [inst_mapCtrl, BD.check_mapCtrl hκ]; exact ok.inst
  · show ((o.param.mapCtrl κ).instRen o.rule.eta).check ((o.param.mapCtrl κ).instBound o.rule.eta)
      = true
    rw [BD.instRen_mapCtrl, BD.instBound_mapCtrl]; exact ok.instRen
  · rw [reactumX_mapCtrl, BD.check_mapCtrl hκ]; exact ok.reactumX
  · rw [reactumG_mapCtrl, BD.check_mapCtrl hκ]; exact ok.reactumG
  · rw [result_mapCtrl, BD.check_mapCtrl hκ]; exact ok.result

end Occ

/-! ## F1 bridge: the controls of a built bigraph -/

namespace BD

variable {S : Sig Ctrl}

/-- The nodes of the support, read by number, carry the controls of the
    items. -/
theorem mem_filterMap_ctrl (d : BD Ctrl) (c : Ctrl) :
    c ∈ (List.range d.n).filterMap d.ctrl ↔ c ∈ d.ctrls := by
  rw [List.mem_filterMap, mem_ctrls]
  constructor
  · rintro ⟨v, -, hv⟩
    obtain ⟨p, ls, -, hmem, -⟩ := node_rec hv
    exact ⟨_, hmem, rfl⟩
  · rintro ⟨it, hit, hc⟩
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hit
    refine ⟨v, List.mem_range.mpr hv, ?_⟩
    rw [ctrl_eq, List.getElem?_eq_getElem hv]
    revert hc
    cases d.items[v] with
    | edge => intro h; cases h
    | node c' p ls => intro h; exact h

/-- **(F1 bridge) The controls of the built bigraph are the controls of the
    data.** -/
theorem mem_ctrls_toBigAt {I J : Face} {d : BD Ctrl} (h : d.check S = true) (hf : d.Fits I J)
    (c : Ctrl) :
    c ∈ (List.range (toBigAt I J d h hf).big.L.bound).filterMap (toBigAt I J d h hf).big.L.ctrl ↔
      c ∈ d.ctrls :=
  mem_filterMap_ctrl d c

end BD

/-- **(F1 bridge, rules)** The controls of a checked rule's library redex
    are the controls of its redex data. -/
theorem RuleD.mem_ctrls_toPRule {S : Sig Ctrl} {r : RuleD Ctrl} (h : r.check S = true)
    (c : Ctrl) :
    c ∈ (List.range (RuleD.toPRule h).R.big.L.bound).filterMap (RuleD.toPRule h).R.big.L.ctrl ↔
      c ∈ r.redex.ctrls :=
  BD.mem_ctrls_toBigAt (RuleD.ok_of_check h).redex (RuleD.redex_fits h) c

/-- **A generator complete for a family**: given any finite set of controls,
    it lists every member of the family whose redex controls lie in it. -/
def GenComplete (fam : RuleD Ctrl → Prop) (g : List Ctrl → List (RuleD Ctrl)) : Prop :=
  ∀ cs r, fam r → (∀ c ∈ r.redex.ctrls, c ∈ cs) → r ∈ g cs

end BigraphSim

