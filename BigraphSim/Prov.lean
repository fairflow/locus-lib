/-
  **Provenance of controls** (spike D1 of the data design).

  Every control in the result of a checked occurrence comes from the agent
  or from the rule's reactum, and every control of the redex is in the
  agent.  Hence an invariant of controls (for example "every `vocabT rows`
  has distinct rows") that holds of the agent and that each rule of the
  family preserves, from its redex to its reactum, holds of the result:
  `Occ.preserves`.
-/
import BigraphSim.Match
import BigraphSim.Term

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

variable {Ctrl : Type}

/-- The control of an item, if it is a node. -/
def Item.ctl : Item Ctrl → Option Ctrl
  | .node c _ _ => some c
  | .edge => none

namespace BD

/-- **The controls** of a description, with multiplicity. -/
def ctrls (d : BD Ctrl) : List Ctrl := d.items.filterMap Item.ctl

theorem mem_ctrls {d : BD Ctrl} {c : Ctrl} :
    c ∈ d.ctrls ↔ ∃ it ∈ d.items, Item.ctl it = some c := List.mem_filterMap

theorem ctl_shiftItem (B : BD Ctrl) (k : Nat) (it : Item Ctrl) :
    Item.ctl (shiftItem B k it) = Item.ctl it := by
  cases it <;> rfl

theorem ctrls_comp (B A : BD Ctrl) : (B.comp A).ctrls = B.ctrls ++ A.ctrls := by
  unfold ctrls comp
  rw [List.filterMap_append, List.filterMap_map]
  have : (Item.ctl ∘ shiftItem B B.n) = (Item.ctl : Item Ctrl → Option Ctrl) :=
    funext fun it => ctl_shiftItem B B.n it
  rw [this]

theorem ctrls_tensorId (d : BD Ctrl) (X : List Nat) : (d.tensorId X).ctrls = d.ctrls := rfl

theorem ctrls_inst {d : BD Ctrl} {eta : List Nat} {c : Ctrl} (h : c ∈ (d.inst eta).ctrls) :
    c ∈ d.ctrls := by
  obtain ⟨it, hit, hc⟩ := mem_ctrls.1 h
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hit
  unfold instItem at hc
  cases hx : d.items[x.2]? with
  | none => rw [hx] at hc; cases hc
  | some it' =>
      rw [hx] at hc
      cases it' with
      | edge => cases hc
      | node c' p ls =>
          cases hc
          exact mem_ctrls.2 ⟨_, List.mem_of_getElem? hx, rfl⟩

theorem ctrls_perm {d : BD Ctrl} {ρ : Ren} (h : ρ.check d.n = true) {c : Ctrl}
    (hc : c ∈ d.ctrls) : c ∈ (d.perm ρ).ctrls := by
  obtain ⟨it, hit, hcit⟩ := mem_ctrls.1 hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hit
  obtain ⟨-, hb, hs⟩ := Ren.check_spec h
  obtain ⟨hf, -, hbf, -⟩ := hs i hi
  have hbi : ρ.bwd[ρ.fn i]? = some i := by
    rw [List.getElem?_eq_getElem (by rw [hb]; exact hf)]
    have : ρ.bn (ρ.fn i) = ρ.bwd[ρ.fn i]'(by rw [hb]; exact hf) := by
      unfold Ren.bn; rw [List.getElem?_eq_getElem (by rw [hb]; exact hf)]; rfl
    rw [← this, hbf]
  refine mem_ctrls.2 ⟨renItem ρ (d.items[i]?.getD .edge), ?_, ?_⟩
  · unfold perm
    exact List.mem_map.2 ⟨i, List.mem_of_getElem? hbi, rfl⟩
  · rw [List.getElem?_eq_getElem hi]
    revert hcit
    cases d.items[i] with
    | edge => intro h; cases h
    | node c' p ls => intro h; exact h

theorem filterMap_ctl_node {α : Type} (l : List α) (f : α → Ctrl) (g : α → Par) (h : α → List Lk) :
    l.filterMap (Item.ctl ∘ fun x => Item.node (f x) (g x) (h x)) = l.map f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg _ ih

/-- **The controls of a compiled term** are those the walk collects, in
    order; link naming does not touch them. -/
theorem ctrls_compile (outer : List (String × Nat)) (roots : List (List (Tm Ctrl))) :
    (Tm.compile outer roots).ctrls = (Tm.goRoots 0 roots ⟨[], []⟩).nodes.map (·.1) := by
  unfold Tm.compile ctrls
  simp only
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
  have h0 : ∀ l : List String, l.filterMap (Item.ctl ∘ fun (_ : String) => (Item.edge : Item Ctrl)) = [] := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [h0, List.append_nil]
  exact filterMap_ctl_node _ _ _ _

end BD

namespace Tm

mutual
/-- The controls of a term, in preorder. -/
def ctrlsT : Tm Ctrl → List Ctrl
  | .node c _ kids => c :: ctrlsL kids
  | .site _ => []
/-- The controls of a list of terms, in preorder. -/
def ctrlsL : List (Tm Ctrl) → List Ctrl
  | [] => []
  | t :: ts => ctrlsT t ++ ctrlsL ts
end

mutual
theorem go_ctrls : ∀ (par : Par) (t : Tm Ctrl) (acc : Acc Ctrl),
    (go par t acc).nodes.map (·.1) = acc.nodes.map (·.1) ++ ctrlsT t
  | par, .node c ls kids, acc => by
      rw [go, goList_ctrls, ctrlsT, List.map_append]
      show acc.nodes.map (·.1) ++ [c] ++ ctrlsL kids = acc.nodes.map (·.1) ++ c :: ctrlsL kids
      rw [List.append_assoc]; rfl
  | par, .site i, acc => by rw [go, ctrlsT, List.append_nil]
theorem goList_ctrls : ∀ (par : Par) (ts : List (Tm Ctrl)) (acc : Acc Ctrl),
    (goList par ts acc).nodes.map (·.1) = acc.nodes.map (·.1) ++ ctrlsL ts
  | par, [], acc => by rw [goList, ctrlsL, List.append_nil]
  | par, t :: ts, acc => by rw [goList, goList_ctrls, go_ctrls, ctrlsL, List.append_assoc]
end

theorem goRoots_ctrls : ∀ (r : Nat) (roots : List (List (Tm Ctrl))) (acc : Acc Ctrl),
    (goRoots r roots acc).nodes.map (·.1) = acc.nodes.map (·.1) ++ roots.flatMap ctrlsL
  | r, [], acc => by rw [goRoots, List.flatMap_nil, List.append_nil]
  | r, ts :: rest, acc => by
      rw [goRoots, goRoots_ctrls, goList_ctrls, List.flatMap_cons, List.append_assoc]

end Tm

/-- **The controls of a compiled term are those of the trees**, in preorder. -/
theorem BD.ctrls_compile_trees (outer : List (String × Nat)) (roots : List (List (Tm Ctrl))) :
    (Tm.compile outer roots).ctrls = roots.flatMap Tm.ctrlsL := by
  rw [BD.ctrls_compile, Tm.goRoots_ctrls]; rfl

namespace Occ

variable [DecidableEq Ctrl] {S : Sig Ctrl} {fam : RuleD Ctrl → Bool} {a : BD Ctrl} {o : Occ Ctrl}

theorem ctrls_whole (hc : o.check S fam a = true) {c : Ctrl} (h : c ∈ o.whole.ctrls) :
    c ∈ a.ctrls := by
  have ok := ok_of_check hc
  rw [← ok.match_]
  exact BD.ctrls_perm ok.ren h

/-- **Every control of the redex is in the agent.** -/
theorem ctrls_redex (hc : o.check S fam a = true) {c : Ctrl} (h : c ∈ o.rule.redex.ctrls) :
    c ∈ a.ctrls := by
  apply ctrls_whole hc
  unfold whole redexG redexX
  rw [BD.ctrls_comp, BD.ctrls_comp, BD.ctrls_tensorId]
  exact List.mem_append_right _ (List.mem_append_left _ h)

/-- **Every control of the result comes from the agent or the reactum.** -/
theorem ctrls_result (hc : o.check S fam a = true) {c : Ctrl} (h : c ∈ o.result.ctrls) :
    c ∈ a.ctrls ∨ c ∈ o.rule.reactum.ctrls := by
  unfold result reactumG reactumX at h
  rw [BD.ctrls_comp, BD.ctrls_comp, BD.ctrls_tensorId] at h
  rcases List.mem_append.1 h with h | h
  · left; apply ctrls_whole hc; unfold whole; rw [BD.ctrls_comp]; exact List.mem_append_left _ h
  rcases List.mem_append.1 h with h | h
  · right; exact h
  · left; apply ctrls_whole hc
    unfold whole redexG; rw [BD.ctrls_comp, BD.ctrls_comp]
    exact List.mem_append_right _ (List.mem_append_right _ (BD.ctrls_inst h))

/-- **Invariants of controls transfer along a checked occurrence**: if `P`
    holds of every control of the agent, and every rule of the family
    takes `P` on its redex to `P` on its reactum, then `P` holds of every
    control of the result. -/
theorem preserves (P : Ctrl → Prop)
    (hfam : ∀ r, fam r = true → (∀ c ∈ r.redex.ctrls, P c) → ∀ c ∈ r.reactum.ctrls, P c)
    (hc : o.check S fam a = true) (ha : ∀ c ∈ a.ctrls, P c) : ∀ c ∈ o.result.ctrls, P c := by
  have hf : fam o.rule = true := (ok_of_check hc).fam
  intro c h
  rcases ctrls_result hc h with h | h
  · exact ha c h
  · exact hfam o.rule hf (fun c' h' => ha c' (ctrls_redex hc h')) c h

end Occ

end BigraphSim

