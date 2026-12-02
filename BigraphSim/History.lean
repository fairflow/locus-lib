/-
  **A branching history of states** (stage S6 of the simulator).

  The walk harness of Miolingo's CCS spec let a user step, go Back and
  Forward, and record and replay traces.  Here the same, over certified
  reactions, and BRANCHING: going back and firing a different reaction
  starts a new branch, and the old one is kept.

  A history is a list of nodes (a state, its parent, and the reaction that
  led to it) with a current position.  `fire` takes the `i`th enabled
  reaction of the current state (`Match.step`); `back`, `forward` and `jump`
  move without changing the tree; `run` extends it under a strategy.

  **Soundness**: in every history built from a good agent by these
  operations, each node's parent reacts to it (`Certified`), so the path
  from the root to ANY node is a chain of certified reactions (`path_sound`).
-/
import BigraphSim.Run

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

namespace Hist

variable {Ctrl : Type} [DecidableEq Ctrl] (S : Sig Ctrl) (rules : List (RuleD Ctrl))

/-- A node: a state, its parent, and the rule index of the reaction that led
    to it. -/
structure Node (Ctrl : Type) where
  state : BD Ctrl
  parent : Option Nat
  rule : Option Nat

/-- **A history**: the nodes (the root first) and the current position. -/
structure History (Ctrl : Type) where
  nodes : List (Node Ctrl)
  cur : Nat

/-- A history holding only the agent. -/
def init (a : BD Ctrl) : History Ctrl := ⟨[⟨a, none, none⟩], 0⟩

/-- The current state. -/
def current (h : History Ctrl) : Option (BD Ctrl) := h.nodes[h.cur]?.map (·.state)

/-- The children of a node. -/
def children (h : History Ctrl) (j : Nat) : List Nat :=
  (List.range h.nodes.length).filter fun c => match h.nodes[c]? with
    | some n => n.parent == some j
    | none => false

/-- **Fire** the `i`th enabled reaction of the current state.  If a child of
    the current node already holds its result, move there; otherwise add a
    new node, starting a new branch if the current node has children. -/
def fire (h : History Ctrl) (i : Nat) : History Ctrl :=
  match h.nodes[h.cur]? with
  | none => h
  | some n => match (Match.step S rules n.state)[i]? with
    | none => h
    | some (k, _, r) =>
        match (children h h.cur).find? fun c => (h.nodes[c]?.map (·.state)) == some r with
        | some c => ⟨h.nodes, c⟩
        | none => ⟨h.nodes ++ [⟨r, some h.cur, some k⟩], h.nodes.length⟩

/-- **Back** to the parent. -/
def back (h : History Ctrl) : History Ctrl :=
  match h.nodes[h.cur]?.bind (·.parent) with
  | some p => ⟨h.nodes, p⟩
  | none => h

/-- **Forward** to the newest child. -/
def forward (h : History Ctrl) : History Ctrl :=
  match (children h h.cur).getLast? with
  | some c => ⟨h.nodes, c⟩
  | none => h

/-- **Jump** to any node. -/
def jump (h : History Ctrl) (j : Nat) : History Ctrl :=
  if j < h.nodes.length then ⟨h.nodes, j⟩ else h

/-- **Run** from the current node under a strategy, within `f` steps,
    recording every reaction fired. -/
def run (strat : Run.Strategy Ctrl) (goal : BD Ctrl → Bool) : Nat → History Ctrl → History Ctrl
  | 0, h => h
  | f + 1, h => match current h with
    | none => h
    | some a =>
        if goal a then h else
        match strat (Match.step S rules a) with
        | .error _ => h
        | .ok i => run strat goal f (fire S rules h i)

/-- The nodes from the root to `j` (looked for along at most `f` parents). -/
def pathIdx (h : History Ctrl) : Nat → Nat → List Nat
  | 0, j => [j]
  | f + 1, j => match h.nodes[j]?.bind (·.parent) with
    | some p => pathIdx h f p ++ [j]
    | none => [j]

/-- **The states from the root to `j`.** -/
def path (h : History Ctrl) (j : Nat) : List (BD Ctrl) :=
  (pathIdx h h.nodes.length j).filterMap fun i => h.nodes[i]?.map (·.state)

/-- The rule indices fired from the root to the current node: a replayable
    trace. -/
def trace (h : History Ctrl) : List Nat :=
  (pathIdx h h.nodes.length h.cur).filterMap fun i => h.nodes[i]?.bind (·.rule)

/-! ## Soundness -/

variable {S rules}

/-- **A valid history**: every node a good agent, the current position a
    node, and each node's parent earlier and reacting to it. -/
structure Valid (h : History Ctrl) : Prop where
  cur : h.cur < h.nodes.length
  good : ∀ n ∈ h.nodes, Run.Good S n.state
  parent : ∀ j (hj : j < h.nodes.length) p, h.nodes[j].parent = some p →
    ∃ hp : p < j, Run.Certified S rules (h.nodes[p]'(Nat.lt_trans hp hj)).state h.nodes[j].state

theorem init_valid {a : BD Ctrl} (ha : Run.Good S a) : Valid (S := S) (rules := rules) (init a) where
  cur := Nat.zero_lt_one
  good := fun n hn => by
    simp only [init, List.mem_singleton] at hn
    subst hn; exact ha
  parent := fun j hj p hp => by
    have : j = 0 := by simp only [init, List.length_singleton] at hj; omega
    subst this
    cases hp

theorem fire_valid {h : History Ctrl} (hv : Valid (S := S) (rules := rules) h) (i : Nat) :
    Valid (S := S) (rules := rules) (fire S rules h i) := by
  unfold fire
  split
  · exact hv
  · rename_i n hn
    split
    · exact hv
    · rename_i k o r hk
      have hnmem : n ∈ h.nodes := List.mem_of_getElem? hn
      have hmem : (k, o, r) ∈ Match.step S rules n.state := List.mem_of_getElem? hk
      obtain ⟨hcert, hgood⟩ := Run.step_certified (hv.good n hnmem) hmem
      split
      · rename_i c hc
        have hcm := List.mem_of_find?_eq_some hc
        simp only [children, List.mem_filter, List.mem_range] at hcm
        exact ⟨hcm.1, hv.good, hv.parent⟩
      · refine ⟨by simp, fun m hm => ?_, fun j hj p hp => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact hv.good m hm
          · exact hgood
        · rw [List.length_append, List.length_singleton] at hj
          rcases Nat.lt_or_ge j h.nodes.length with hjl | hjl
          · rw [List.getElem_append_left hjl] at hp ⊢
            obtain ⟨hpj, hc⟩ := hv.parent j hjl p hp
            refine ⟨hpj, ?_⟩
            rw [List.getElem_append_left (Nat.lt_trans hpj hjl)]
            exact hc
          · have hje : j = h.nodes.length := by omega
            subst hje
            rw [List.getElem_append_right (Nat.le_refl _)] at hp ⊢
            simp only [Nat.sub_self, List.getElem_singleton, Option.some.injEq] at hp ⊢
            subst hp
            refine ⟨hv.cur, ?_⟩
            rw [List.getElem_append_left hv.cur]
            have e : h.nodes[h.cur]'hv.cur = n := by
              rw [List.getElem?_eq_getElem hv.cur] at hn; exact Option.some.inj hn
            rw [e]; exact hcert

theorem back_valid {h : History Ctrl} (hv : Valid (S := S) (rules := rules) h) :
    Valid (S := S) (rules := rules) (back h) := by
  unfold back
  split
  · rename_i p hp
    rw [List.getElem?_eq_getElem hv.cur, Option.bind_some] at hp
    obtain ⟨hpc, -⟩ := hv.parent h.cur hv.cur p hp
    exact ⟨Nat.lt_trans hpc hv.cur, hv.good, hv.parent⟩
  · exact hv

theorem forward_valid {h : History Ctrl} (hv : Valid (S := S) (rules := rules) h) :
    Valid (S := S) (rules := rules) (forward h) := by
  unfold forward
  split
  · rename_i c hc
    have hcm := List.mem_of_getLast? hc
    simp only [children, List.mem_filter, List.mem_range] at hcm
    exact ⟨hcm.1, hv.good, hv.parent⟩
  · exact hv

theorem jump_valid {h : History Ctrl} (hv : Valid (S := S) (rules := rules) h) (j : Nat) :
    Valid (S := S) (rules := rules) (jump h j) := by
  unfold jump
  split
  · rename_i hj; exact ⟨hj, hv.good, hv.parent⟩
  · exact hv

theorem run_valid (strat : Run.Strategy Ctrl) (goal : BD Ctrl → Bool) :
    ∀ f {h : History Ctrl}, Valid (S := S) (rules := rules) h →
      Valid (S := S) (rules := rules) (run S rules strat goal f h)
  | 0, _, hv => hv
  | f + 1, h, hv => by
      unfold run
      split
      · exact hv
      · split
        · exact hv
        · split
          · exact hv
          · exact run_valid strat goal f (fire_valid hv _)

/-- In a valid history, the path to a node is a chain of certified
    reactions (indices). -/
theorem pathIdx_chain {h : History Ctrl} (hv : Valid (S := S) (rules := rules) h) :
    ∀ f j, j < h.nodes.length →
      Run.Chain (fun x y => ∃ (hx : x < h.nodes.length) (hy : y < h.nodes.length),
        Run.Certified S rules h.nodes[x].state h.nodes[y].state) (pathIdx h f j) ∧
      (pathIdx h f j).getLast? = some j ∧ ∀ i ∈ pathIdx h f j, i < h.nodes.length
  | 0, j, hj => ⟨.single j, rfl, fun i hi => by
      simp only [pathIdx, List.mem_singleton] at hi; rw [hi]; exact hj⟩
  | f + 1, j, hj => by
      unfold pathIdx
      split
      · rename_i p hp
        rw [List.getElem?_eq_getElem hj, Option.bind_some] at hp
        obtain ⟨hpj, hc⟩ := hv.parent j hj p hp
        obtain ⟨ih, hlast, hall⟩ := pathIdx_chain hv f p (Nat.lt_trans hpj hj)
        refine ⟨Run.Chain.snoc ih hlast ⟨Nat.lt_trans hpj hj, hj, hc⟩, ?_, ?_⟩
        · rw [List.getLast?_append, List.getLast?_singleton]; rfl
        · intro i hi
          rw [List.mem_append, List.mem_singleton] at hi
          rcases hi with hi | rfl
          · exact hall i hi
          · exact hj
      · exact ⟨.single j, rfl, fun i hi => by
          rw [List.mem_singleton] at hi; subst hi; exact hj⟩

/-- Mapping a chain of indices to the nodes' states. -/
theorem chain_states {h : History Ctrl} :
    ∀ {l : List Nat}, Run.Chain (fun x y => ∃ (hx : x < h.nodes.length) (hy : y < h.nodes.length),
        Run.Certified S rules h.nodes[x].state h.nodes[y].state) l →
      (∀ i ∈ l, i < h.nodes.length) →
      Run.Chain (Run.Certified S rules) (l.filterMap fun i => h.nodes[i]?.map (·.state))
  | [], _, _ => .nil
  | [a], _, hall => by
      have ha := hall a (List.mem_singleton_self a)
      simp only [List.filterMap_cons, List.filterMap_nil, List.getElem?_eq_getElem ha,
        Option.map_some]
      exact .single _
  | a :: b :: l, .cons ⟨ha, hb, hc⟩ hrest, hall => by
      have ih := chain_states hrest (fun i hi => hall i (List.mem_cons_of_mem a hi))
      simp only [List.filterMap_cons, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
        Option.map_some] at ih ⊢
      exact .cons hc ih

/-- **(S6) The path from the root to any node of a valid history is a chain
    of certified reactions.** -/
theorem path_sound {h : History Ctrl} (hv : Valid (S := S) (rules := rules) h) {j : Nat}
    (hj : j < h.nodes.length) : Run.Chain (Run.Certified S rules) (path h j) := by
  obtain ⟨hc, -, hall⟩ := pathIdx_chain hv h.nodes.length j hj
  exact chain_states hc hall

end Hist

end BigraphSim


/-! ## Tests -/

namespace BigraphSim.Test

open BigraphSim BigraphSim.Hist

/-- Fire `addK`, go back, fire `delK` instead: two branches from `good`. -/
def h1 : History T :=
  fire sig [addK, delK] (back (fire sig [addK, delK] (init good) 0)) 1

example : (h1.nodes.length, h1.cur, children h1 0) = (3, 2, [1, 2]) := by decide
/-- Forward from the root goes to the newest branch. -/
example : (forward (jump h1 0)).cur = 2 := by decide
/-- Firing the same reaction again moves to the existing child, adds no node. -/
example : (fire sig [addK, delK] (jump h1 0) 0).nodes.length = 3 := by decide
/-- The path to node 1 and its replayable trace. -/
example : ((path h1 1).map countK, trace (jump h1 1)) = ([2, 3], [0]) := by decide
/-- Running `autoUnique` (only `addK` internal) on from the current node. -/
example : ((Hist.run sig [addK, delK] (Run.autoUnique (· == 0)) (fun d => countK d == 4) 10
    (jump h1 1)).nodes.map fun n => countK n.state) = [2, 3, 1, 4] := by decide

/-- **The history is valid, and every path in it is certified.** -/
example : Valid (S := sig) (rules := [addK, delK]) h1 :=
  fire_valid (back_valid (fire_valid (init_valid ⟨by decide, rfl, rfl⟩) 0)) 1

example : Run.Chain (Run.Certified sig [addK, delK]) (path h1 2) :=
  path_sound (fire_valid (back_valid (fire_valid (init_valid ⟨by decide, rfl, rfl⟩) 0)) 1)
    (by decide)

end BigraphSim.Test
