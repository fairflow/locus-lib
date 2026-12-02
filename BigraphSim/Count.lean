/-
  **Counting controls along a checked occurrence.**

  `Prov.lean` tracks WHICH controls a result can have; this file tracks HOW
  MANY.  For any test `q` on controls:

      countP q (result) ≤ countP q (agent) − countP q (redex) + countP q (reactum)

  in the form `Occ.countP_result_le`: if the rule's reactum has at most as
  many `q`-controls as its redex, so has the result compared with the
  agent.  Three facts: composition concatenates the controls; a checked
  renumbering permutes them; and the instance `η̄(d)` of a LINEAR rule
  (`η` injective) keeps each node of the parameter at most once.  Copying
  rules would break the third, which is where linearity is used.
-/
import BigraphSim.Prov

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

variable {Ctrl : Type}

/-! ## Lists -/

namespace CountAux

/-- A duplicate-free list whose elements are all equal has at most one. -/
theorem length_le_one_of_nodup {α : Type} : ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a = b) →
    l.length ≤ 1
  | [], _, _ => Nat.zero_le _
  | [_], _, _ => Nat.le_refl _
  | a :: b :: _, hn, he => by
      have hab : a = b := he a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
      exact absurd hab ((List.nodup_cons.1 hn).1 ∘ fun h => h ▸ List.mem_cons_self)

/-- Sum of a pointwise sum. -/
theorem sum_map_add {α : Type} (f g : α → Nat) : ∀ l : List α,
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: l => by
      simp only [List.map_cons, List.sum_cons]
      rw [sum_map_add f g l]; omega

/-- Counting by indicator. -/
theorem sum_map_ite {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.map fun x => if p x then 1 else 0).sum = l.countP p
  | [] => rfl
  | x :: l => by
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      rw [sum_map_ite p l]; omega

/-- **Disjoint filters count at most once**: if each `v` passes the test
    `P j` for at most one `j ∈ js`, the filters of `l` by the `P j`
    together count no more `h`-elements than `l`. -/
theorem sum_countP_filter_le {β : Type} (js : List Nat) (P : Nat → β → Bool) (h : β → Bool)
    (hd : ∀ v, (js.filter fun j => P j v).length ≤ 1) :
    ∀ l : List β, (js.map fun j => (l.filter (P j)).countP h).sum ≤ l.countP h
  | [] => by
      have : ∀ js' : List Nat, (js'.map fun j => (([] : List β).filter (P j)).countP h).sum = 0 := by
        intro js'; induction js' with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; rfl
      rw [this]; exact Nat.zero_le _
  | x :: l => by
      have step : ∀ j, ((x :: l).filter (P j)).countP h =
          (l.filter (P j)).countP h + (if (P j x && h x) then 1 else 0) := by
        intro j
        rw [List.filter_cons]
        cases hp : P j x with
        | false => simp only [Bool.false_and, if_neg Bool.false_ne_true]; rfl
        | true =>
            simp only [ite_true, Bool.true_and, List.countP_cons]
      rw [show (js.map fun j => ((x :: l).filter (P j)).countP h) =
          js.map (fun j => (l.filter (P j)).countP h + (if (P j x && h x) then 1 else 0)) from
          List.map_congr_left fun j _ => step j]
      rw [sum_map_add, sum_map_ite, List.countP_cons]
      have ih := sum_countP_filter_le js P h hd l
      have hx : js.countP (fun j => P j x && h x) ≤ (if h x then 1 else 0) := by
        cases hh : h x with
        | false =>
            have : js.countP (fun j => P j x && false) = 0 := by
              have e : (fun j => P j x && false) = fun _ => false := funext fun j => Bool.and_false _
              rw [e]
              clear e hd ih step
              induction js with
              | nil => rfl
              | cons _ _ ihj => rw [List.countP_cons, ihj]; rfl
            rw [this]; exact Nat.zero_le _
        | true =>
            have : js.countP (fun j => P j x && true) = (js.filter fun j => P j x).length := by
              rw [List.countP_eq_length_filter]; congr 1; congr 1; funext j; rw [Bool.and_true]
            rw [this]; exact hd x
      omega

section Erase

variable {α : Type} [DecidableEq α]

theorem erase_cons_eq (a b : α) (l : List α) :
    (b :: l).erase a = if b = a then l else b :: l.erase a := by
  show (match b == a with | true => l | false => b :: l.erase a) = _
  cases h : decide (b = a) with
  | true =>
      have hb : b = a := of_decide_eq_true h
      rw [if_pos hb, show (b == a) = true from beq_iff_eq.2 hb]
  | false =>
      have hb : ¬ b = a := of_decide_eq_false h
      rw [if_neg hb, show (b == a) = false from beq_eq_false_iff_ne.2 hb]

theorem mem_of_mem_erase {a x : α} : ∀ {l : List α}, x ∈ l.erase a → x ∈ l
  | [], h => h
  | b :: l, h => by
      rw [erase_cons_eq] at h
      cases (inferInstance : Decidable (b = a)) with
      | isTrue hb => rw [if_pos hb] at h; exact List.mem_cons_of_mem _ h
      | isFalse hb =>
          rw [if_neg hb] at h
          rcases List.mem_cons.1 h with h | h
          · exact h ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_of_mem_erase h)

theorem mem_erase_of_ne {a x : α} (hx : x ≠ a) : ∀ {l : List α}, x ∈ l → x ∈ l.erase a
  | [], h => h
  | b :: l, h => by
      rw [erase_cons_eq]
      cases (inferInstance : Decidable (b = a)) with
      | isTrue hb =>
          rw [if_pos hb]
          rcases List.mem_cons.1 h with h | h
          · exact absurd (h.trans hb) hx
          · exact h
      | isFalse hb =>
          rw [if_neg hb]
          rcases List.mem_cons.1 h with h | h
          · exact h ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (mem_erase_of_ne hx h)

theorem not_mem_erase_self {a : α} : ∀ {l : List α}, l.Nodup → a ∉ l.erase a
  | [], _, h => absurd (show a ∈ ([] : List α) from h) List.not_mem_nil
  | b :: l, hn, h => by
      rw [erase_cons_eq] at h
      cases (inferInstance : Decidable (b = a)) with
      | isTrue hb => rw [if_pos hb] at h; exact (List.nodup_cons.1 hn).1 (hb ▸ h)
      | isFalse hb =>
          rw [if_neg hb] at h
          rcases List.mem_cons.1 h with h | h
          · exact hb h.symm
          · exact not_mem_erase_self (List.nodup_cons.1 hn).2 h

theorem perm_cons_erase' {a : α} : ∀ {l : List α}, a ∈ l → List.Perm l (a :: l.erase a)
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => by
      rw [erase_cons_eq]
      cases (inferInstance : Decidable (b = a)) with
      | isTrue hb => rw [if_pos hb, hb]
      | isFalse hb =>
          rw [if_neg hb]
          rcases List.mem_cons.1 h with h | h
          · exact absurd h.symm hb
          · exact ((perm_cons_erase' h).cons b).trans (List.Perm.swap a b _)

/-- **Duplicate-free lists with the same members are permutations**
    (choice-free; the core lemma is classical). -/
theorem perm_of_nodup_mem : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
    List.Perm l₁ l₂
  | [], [], _, _, _ => List.Perm.nil
  | [], b :: _, _, _, h => absurd ((h b).2 List.mem_cons_self) List.not_mem_nil
  | a :: t, l₂, h₁, h₂, h => by
      have ha : a ∈ l₂ := (h a).1 List.mem_cons_self
      refine List.Perm.trans ?_ (perm_cons_erase' ha).symm
      refine List.Perm.cons a (perm_of_nodup_mem (List.nodup_cons.1 h₁).2 (h₂.erase a) fun x => ?_)
      constructor
      · intro hx
        have hxa : x ≠ a := fun e => (List.nodup_cons.1 h₁).1 (e ▸ hx)
        exact mem_erase_of_ne hxa ((h x).1 (List.mem_cons_of_mem _ hx))
      · intro hx
        have hxa : x ≠ a := fun e => not_mem_erase_self h₂ (e ▸ hx)
        rcases List.mem_cons.1 ((h x).2 (mem_of_mem_erase hx)) with e | e
        · exact absurd e hxa
        · exact e

end Erase

/-- `range n` has no duplicates (choice-free; the core lemma is classical). -/
theorem nodup_range' : ∀ n, (List.range n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
      rw [List.range_succ]
      exact List.nodup_append.2 ⟨nodup_range' n, List.Pairwise.cons (fun _ h => absurd h List.not_mem_nil)
        List.Pairwise.nil, fun a ha b hb => by
          rw [List.mem_range] at ha; rw [List.mem_singleton] at hb; omega⟩

end CountAux

namespace BD

open CountAux

/-! ## Renumbering permutes the controls -/

theorem bn_inj {ρ : Ren} {n : Nat} (h : ρ.check n = true) {u v : Nat} (e : ρ.bn u = ρ.bn v) : u = v := by
  have hf := (ρ.perm n h).fg
  have := congrArg ρ.fn e
  rwa [show ρ.fn (ρ.bn u) = u from hf u, show ρ.fn (ρ.bn v) = v from hf v] at this

theorem bwd_eq {ρ : Ren} {n : Nat} (h : ρ.check n = true) : ρ.bwd = (List.range n).map ρ.bn := by
  obtain ⟨-, hb, -⟩ := Ren.check_spec h
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hb]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    unfold Ren.bn; rw [List.getElem?_eq_getElem h1]; rfl

theorem map_bn_perm {ρ : Ren} {n : Nat} (h : ρ.check n = true) : List.Perm ((List.range n).map ρ.bn) (List.range n) := by
  obtain ⟨-, -, hs⟩ := Ren.check_spec h
  have hgf := (ρ.perm n h).fg
  have hnd : ((List.range n).map ρ.bn).Nodup :=
    List.Pairwise.map ρ.bn (fun a b hab e => hab (bn_inj h e)) (nodup_range' _)
  refine perm_of_nodup_mem hnd (nodup_range' _) ?_
  intro x
  rw [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact (hs i (List.mem_range.1 hi)).2.1
  · intro hx
    exact ⟨ρ.fn x, List.mem_range.2 (hs x hx).1, (hs x hx).2.2.1⟩

theorem items_eq_range (d : BD Ctrl) :
    (List.range d.n).map (fun i => d.items[i]?.getD .edge) = d.items := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_range]; rfl
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem h2]; rfl

theorem ctl_renItem (ρ : Ren) (it : Item Ctrl) : Item.ctl (renItem ρ it) = Item.ctl it := by
  cases it <;> rfl

/-- **A checked renumbering permutes the controls.** -/
theorem ctrls_perm_perm {d : BD Ctrl} {ρ : Ren} (h : ρ.check d.n = true) : List.Perm (d.perm ρ).ctrls d.ctrls := by
  unfold ctrls perm
  simp only
  rw [bwd_eq h, List.map_map]
  rw [← List.map_map, List.filterMap_map]
  have hp := (map_bn_perm h).filterMap (Item.ctl ∘ fun (i : Nat) => renItem ρ (d.items[i]?.getD .edge))
  refine hp.trans ?_
  have : (Item.ctl ∘ fun (i : Nat) => renItem ρ (d.items[i]?.getD (Item.edge : Item Ctrl))) =
      (Item.ctl ∘ fun (i : Nat) => d.items[i]?.getD (Item.edge : Item Ctrl)) := funext fun i => ctl_renItem ρ _
  rw [this, ← List.filterMap_map, items_eq_range]

/-! ## The instance of a linear rule keeps each node at most once -/

theorem ctl_instItem (d : BD Ctrl) (eta : List Nat) (x : Nat × Nat) :
    Item.ctl (d.instItem eta x) = d.ctrl x.2 := by
  unfold instItem ctrl
  cases d.items[x.2]? with
  | none => rfl
  | some it => cases it <;> rfl

theorem filter_eta_le_one {eta : List Nat} (hn : eta.Nodup) (r : Option Nat) :
    ((List.range eta.length).filter fun j => r == eta[j]?).length ≤ 1 := by
  apply length_le_one_of_nodup (List.Pairwise.filter _ (nodup_range' _))
  intro a ha b hb
  rw [List.mem_filter, List.mem_range, beq_iff_eq] at ha hb
  rw [List.getElem?_eq_getElem ha.1] at ha
  rw [List.getElem?_eq_getElem hb.1] at hb
  have : eta[a] = eta[b] := Option.some.inj (ha.2.symm.trans hb.2)
  exact (List.getElem_inj hn).1 this

/-- **A linear instance has no more `q`-controls than its parameter.** -/
theorem countP_inst_le (d : BD Ctrl) {eta : List Nat} (hn : eta.Nodup) (q : Ctrl → Bool) :
    (d.inst eta).ctrls.countP q ≤ d.ctrls.countP q := by
  unfold ctrls inst kept
  simp only
  rw [List.filterMap_map, List.countP_filterMap, List.countP_flatMap]
  have hc : ∀ x : Nat × Nat, ((Item.ctl ∘ d.instItem eta) x |>.map q).getD false =
      ((d.ctrl x.2).map q).getD false := fun x => by
    show ((Item.ctl (d.instItem eta x)).map q).getD false = _
    rw [ctl_instItem]
  have e : (List.map (List.countP (fun x => ((Item.ctl ∘ d.instItem eta) x |>.map q).getD false) ∘
      fun j => ((List.range d.n).filter fun v => d.rootUp d.n v == eta[j]?).map fun v => (j, v))
        (List.range eta.length)) =
      (List.range eta.length).map fun j =>
        ((List.range d.n).filter fun v => d.rootUp d.n v == eta[j]?).countP
          fun v => ((d.ctrl v).map q).getD false := by
    apply List.map_congr_left
    intro j _
    simp only [Function.comp, List.countP_map]
    congr 1
    funext v
    exact hc (j, v)
  rw [e]
  have h2 : (List.range d.n).countP (fun v => ((d.ctrl v).map q).getD false) =
      d.items.countP (fun it => ((Item.ctl it).map q).getD false) := by
    rw [← items_eq_range d, List.countP_map]
    congr 1
    funext v
    show ((d.ctrl v).map q).getD false = ((Item.ctl (d.items[v]?.getD .edge)).map q).getD false
    unfold ctrl
    cases d.items[v]? with
    | none => rfl
    | some it => cases it <;> rfl
  rw [List.countP_filterMap, ← h2]
  exact sum_countP_filter_le _ (fun j v => d.rootUp d.n v == eta[j]?) _
    (fun v => filter_eta_le_one hn (d.rootUp d.n v)) _

end BD

namespace Occ

variable [DecidableEq Ctrl] {S : Sig Ctrl} {fam : RuleD Ctrl → Bool} {a : BD Ctrl} {o : Occ Ctrl}

/-- **A checked occurrence of a rule that does not create `q`-controls
    creates none**: the result has at most as many as the agent. -/
theorem countP_result_le (hc : o.check S fam a = true) (q : Ctrl → Bool)
    (hr : o.rule.reactum.ctrls.countP q ≤ o.rule.redex.ctrls.countP q) :
    o.result.ctrls.countP q ≤ a.ctrls.countP q := by
  have ok := ok_of_check hc
  have hn : o.rule.eta.Nodup := by
    exact (RuleD.ok_of_check ok.rule).nodup
  have hw : a.ctrls.countP q = o.whole.ctrls.countP q := by
    rw [← ok.match_]; exact (BD.ctrls_perm_perm ok.ren).countP_eq q
  rw [hw]
  unfold result whole reactumG redexG reactumX redexX inst
  rw [BD.ctrls_comp, BD.ctrls_comp, BD.ctrls_comp, BD.ctrls_comp, BD.ctrls_tensorId, BD.ctrls_tensorId]
  simp only [List.countP_append]
  have := BD.countP_inst_le o.param hn q
  omega

omit [DecidableEq Ctrl] in
/-- Count after `filterMap`. -/
theorem count_filterMap {β : Type} [DecidableEq β] (f : Ctrl → Option β) (c : β) :
    ∀ l : List Ctrl, (l.filterMap f).count c = l.countP (fun x => f x == some c)
  | [] => rfl
  | x :: l => by
      rw [List.countP_cons, ← count_filterMap f c l]
      cases hf : f x with
      | none =>
          rw [List.filterMap_cons_none hf]
          rfl
      | some y =>
          rw [List.filterMap_cons_some hf, List.count_cons]
          cases (inferInstance : Decidable (y = c)) with
          | isTrue e => subst e; simp only [beq_self_eq_true, ite_true]
          | isFalse e =>
              have h1 : (y == c) = false := beq_eq_false_iff_ne.2 e
              have h2 : (some y == some c) = false := beq_eq_false_iff_ne.2 fun h => e (Option.some.inj h)
              rw [h1, h2]

theorem count_le_one_of_nodup {β : Type} [DecidableEq β] (c : β) : ∀ {l : List β}, l.Nodup → l.count c ≤ 1
  | [], _ => Nat.zero_le _
  | x :: l, h => by
      rw [List.count_cons]
      have ih := count_le_one_of_nodup c (List.nodup_cons.1 h).2
      cases (inferInstance : Decidable (x = c)) with
      | isTrue e =>
          subst e
          have : l.count x = 0 := List.count_eq_zero.2 (List.nodup_cons.1 h).1
          rw [this, beq_self_eq_true]; exact Nat.le_refl _
      | isFalse e => rw [beq_eq_false_iff_ne.2 e]; exact ih

theorem nodup_of_count_le_one {β : Type} [DecidableEq β] : ∀ {l : List β}, (∀ c, l.count c ≤ 1) → l.Nodup
  | [], _ => List.Pairwise.nil
  | x :: l, h => by
      refine List.nodup_cons.2 ⟨fun hx => ?_, nodup_of_count_le_one fun c => ?_⟩
      · have h1 := h x
        rw [List.count_cons, beq_self_eq_true] at h1
        have : 0 < l.count x := List.count_pos_iff.2 hx
        simp only [ite_true] at h1
        omega
      · have h1 := h c
        rw [List.count_cons] at h1
        exact Nat.le_trans (Nat.le_add_right _ _) h1

/-- **Keys stay keys**: if, in every rule of the family, each key occurs in
    the reactum at most as often as in the redex, then distinct keys in the
    agent stay distinct in the result.  (`f` reads a key off a control.) -/
theorem nodup_keys_result {β : Type} [DecidableEq β] (f : Ctrl → Option β) (hc : o.check S fam a = true)
    (hr : ∀ c, (o.rule.reactum.ctrls.filterMap f).count c ≤ (o.rule.redex.ctrls.filterMap f).count c)
    (ha : (a.ctrls.filterMap f).Nodup) : (o.result.ctrls.filterMap f).Nodup := by
  apply nodup_of_count_le_one
  intro c
  rw [count_filterMap]
  have h1 := countP_result_le hc (fun x => f x == some c) (by rw [← count_filterMap, ← count_filterMap]; exact hr c)
  have h2 := count_le_one_of_nodup c ha
  rw [count_filterMap] at h2
  omega

end Occ

end BigraphSim

