/-
  **Small step and large step** (stages S4 and S5 of the simulator).

  SMALL STEP is one certified reaction: an element of `Match.step`, whose
  certificate passed the proved checker (`Match.step_sound`).  With it,
  `independent` records which other enabled occurrences touch neither its
  redex nor its parameter (data only: that independent steps COMMUTE is a
  statement about the library's BRS and is OPEN; it is the Kock question (when do
  independent effects commute?) in its operational form).

  LARGE STEP comes in two forms.
  * `run`: from a state, step under a STRATEGY until a goal holds, nothing is
    enabled, the strategy declines (a real choice), or the fuel runs out.
    The default strategy is `autoUnique` (adequacy-ux C5): fire the unique
    enabled reaction among the rules the MODEL marks as internal (those that
    may fire without the user choosing), and stop when there are none or
    several, so a real choice is never silently resolved.  "Internal" is not
    a notion of the theory: TR-580 has no τ.  Its reaction relation is
    unlabelled; its transitions are labelled by contexts, and the analogue of
    τ is a transition with the identity label (`react_of_trans_id`, an
    identity-labelled transition is a reaction).
  * `search`: breadth-first, a shortest path to a state where the goal
    holds, within a depth bound.

  **Soundness**: every trace `run` produces, and every path `search`
  returns, is a chain of reactions of the library's bigraphical reactive
  system of the rule list (`Certified`, from `Occ.sound`).
-/
import BigraphSim.Match

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

namespace Run

variable {Ctrl : Type} [DecidableEq Ctrl] (S : Sig Ctrl) (rules : List (RuleD Ctrl))

/-! ## Chains -/

/-- `R` holds between consecutive elements. -/
inductive Chain {α : Type} (R : α → α → Prop) : List α → Prop where
  | nil : Chain R []
  | single (a : α) : Chain R [a]
  | cons {a b : α} {l : List α} : R a b → Chain R (b :: l) → Chain R (a :: b :: l)

theorem Chain.snoc {α : Type} {R : α → α → Prop} {x y : α} :
    ∀ {m : List α}, Chain R m → m.getLast? = some y → R y x → Chain R (m ++ [x])
  | [], _, h, _ => nomatch h
  | [a], _, h, hr => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      exact .cons hr (.single x)
  | a :: b :: l, hc, h, hr => by
      cases hc with
      | cons hab hrest =>
          have h' : (b :: l).getLast? = some y := by
            rw [List.getLast?_cons_cons] at h; exact h
          exact .cons hab (Chain.snoc hrest h' hr)

/-- A chain of the converse, reversed. -/
theorem Chain.reverse {α : Type} {R : α → α → Prop} :
    ∀ {p : List α}, Chain (fun x y => R y x) p → Chain R p.reverse
  | [], _ => .nil
  | [a], _ => .single a
  | x :: y :: l, .cons hyx hrest => by
      have ih := Chain.reverse hrest
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      have e : l.reverse ++ ([y] ++ [x]) = (l.reverse ++ [y]) ++ [x] := by
        rw [List.append_assoc]
      rw [e]
      refine Chain.snoc ?_ ?_ hyx
      · rw [← List.reverse_cons]; exact ih
      · rw [List.getLast?_append, List.getLast?_singleton]; rfl

/-! ## Certified reaction between data states -/

/-- An agent: a good ground description (no sites, no inner names). -/
def Good (a : BD Ctrl) : Prop := a.check S = true ∧ a.sites = [] ∧ a.inner = []

/-- **`a` reacts to `b`** in the library's BRS of the rule list, at a common
    outer face. -/
def Certified (a b : BD Ctrl) : Prop :=
  ∃ (I : Face) (ha : a.check S = true) (hb : b.check S = true)
    (hfa : a.Fits Face.origin I) (hfb : b.Fits Face.origin I),
    (BRS (rulesOf (S := S) (fun r => (fun r => rules.contains r) r = true))).React
      (BD.toBigAt Face.origin I a ha hfa) (BD.toBigAt Face.origin I b hb hfb)

variable {S rules}

omit [DecidableEq Ctrl] in
theorem result_sites (o : Occ Ctrl) : o.result.sites = [] := rfl
omit [DecidableEq Ctrl] in
theorem result_inner (o : Occ Ctrl) : o.result.inner = [] := rfl

/-- **A small step is a certified reaction, to a good agent.** -/
theorem step_certified {a : BD Ctrl} (ha : Good S a) {k : Nat} {o : Occ Ctrl} {r : BD Ctrl}
    (h : (k, o, r) ∈ Match.step S rules a) : Certified S rules a r ∧ Good S r := by
  obtain ⟨hc, rfl, hreact⟩ := Match.step_sound ha.1 ha.2.1 ha.2.2 h
  have ok := Occ.ok_of_check hc
  exact ⟨⟨_, ha.1, ok.result, Occ.agent_fits ha.2.1 ha.2.2, Occ.fits_result ok, hreact⟩,
    ok.result, rfl, rfl⟩

/-! ## Small step: independence -/

variable (S rules)

/-- The agent's numbers of the redex's image (the footprint). -/
def footprint (o : Occ Ctrl) : List Nat :=
  (o.ren.fwd.drop o.ctx.n).take o.rule.redex.n

/-- The agent's numbers of the parameter. -/
def paramPart (o : Occ Ctrl) : List Nat :=
  o.ren.fwd.drop (o.ctx.n + o.rule.redex.n)

/-- **Independent occurrences**: neither's redex meets the other's redex or
    parameter.

    UNBRIDGED.  A test on the renumbering lists of two certificates.  That
    two such reactions commute in the library's reactive system is OPEN;
    the name claims no more than the disjointness tested here. -/
def independent (o o' : Occ Ctrl) : Bool :=
  (footprint o).all (fun v => !(footprint o').contains v && !(paramPart o').contains v) &&
  (footprint o').all (fun v => !(paramPart o).contains v)

/-- **A small step, with what it is independent of**: each enabled
    reaction, and the indices of the other enabled reactions independent of
    it. -/
def small (a : BD Ctrl) : List ((Nat × Occ Ctrl × BD Ctrl) × List Nat) :=
  let ss := Match.step S rules a
  ss.map fun x => (x, (List.range ss.length).filter fun j => match ss[j]? with
    | some y => !(y.2.1.ren == x.2.1.ren && y.1 == x.1) && independent x.2.1 y.2.1
    | none => false)

/-! ## Large step: run under a strategy -/

/-- Why a run stopped. -/
inductive Stop where
  /-- The goal holds. -/
  | goal
  /-- Nothing is enabled. -/
  | stuck
  /-- The strategy declines: `n` reactions are enabled, a real choice. -/
  | choice (n : Nat)
  /-- Out of fuel. -/
  | fuel
  deriving DecidableEq, Repr

/-- A strategy: given the enabled reactions, the index of the one to fire, or
    why not. -/
abbrev Strategy (Ctrl : Type) := List (Nat × Occ Ctrl × BD Ctrl) → Except Stop Nat

/-- **`autoUnique`** (adequacy-ux C5): fire the unique enabled reaction of a
    rule the model marks INTERNAL; stop when there is none or more than one.
    (Named after Miolingo's CCS harness `autoTau`; there is no τ in the
    bigraph theory, see the header.) -/
def autoUnique (internal : Nat → Bool) : Strategy Ctrl := fun ss =>
  let inner := (List.range ss.length).filter fun i => match ss[i]? with
    | some x => internal x.1
    | none => false
  match inner with
  | [i] => .ok i
  | [] => if ss.isEmpty then .error .stuck else .error (.choice ss.length)
  | is => .error (.choice is.length)

/-- Fire the first enabled reaction (deterministic exploration). -/
def first : Strategy Ctrl := fun ss => if ss.isEmpty then .error .stuck else .ok 0

/-- A run: the states visited, what fired, and why it stopped. -/
structure Trace (Ctrl : Type) where
  states : List (BD Ctrl)
  fired : List (Nat × Occ Ctrl)
  stop : Stop

/-- **Run** under a strategy until the goal holds, within `f` steps. -/
def run (strat : Strategy Ctrl) (goal : BD Ctrl → Bool) : Nat → BD Ctrl → Trace Ctrl
  | 0, a => ⟨[a], [], if goal a then .goal else .fuel⟩
  | f + 1, a =>
      if goal a then ⟨[a], [], .goal⟩ else
      match strat (Match.step S rules a) with
      | .error s => ⟨[a], [], s⟩
      | .ok i => match (Match.step S rules a)[i]? with
        | some (k, o, r) =>
            ⟨a :: (run strat goal f r).states, (k, o) :: (run strat goal f r).fired,
              (run strat goal f r).stop⟩
        | none => ⟨[a], [], .stuck⟩

/-! ## Large step: search for the goal -/

/-- One breadth-first layer: every path extended by every enabled reaction.
    A path is kept newest state first. -/
def expand (paths : List (List (BD Ctrl))) : List (List (BD Ctrl)) :=
  paths.flatMap fun p => match p with
    | [] => []
    | a :: _ => (Match.step S rules a).map fun x => x.2.2 :: p

/-- **Search**, breadth-first within depth `f`, for a shortest path (oldest
    state first) from `a` to a state where the goal holds. -/
def search (goal : BD Ctrl → Bool) : Nat → List (List (BD Ctrl)) → Option (List (BD Ctrl))
  | 0, paths => (paths.find? fun p => match p with | b :: _ => goal b | [] => false).map List.reverse
  | f + 1, paths =>
      match paths.find? (fun p => match p with | b :: _ => goal b | [] => false) with
      | some p => some p.reverse
      | none => search goal f (expand S rules paths)

/-! ## Soundness of the large steps -/

variable {S rules}

theorem run_states (strat : Strategy Ctrl) (goal : BD Ctrl → Bool) :
    ∀ f a, ∃ tl, (run S rules strat goal f a).states = a :: tl
  | 0, a => ⟨[], rfl⟩
  | f + 1, a => by
      unfold run
      split
      · exact ⟨[], rfl⟩
      · split
        · exact ⟨[], rfl⟩
        · split
          · exact ⟨_, rfl⟩
          · exact ⟨[], rfl⟩

/-- **(S5) Every run is a chain of certified reactions.** -/
theorem run_sound (strat : Strategy Ctrl) (goal : BD Ctrl → Bool) :
    ∀ f a, Good S a → Chain (Certified S rules) (run S rules strat goal f a).states
  | 0, a, _ => .single a
  | f + 1, a, ha => by
      unfold run
      split
      · exact .single a
      · split
        · exact .single a
        · rename_i i _
          split
          · rename_i k o r hget
            have hmem : (k, o, r) ∈ Match.step S rules a := List.mem_of_getElem? hget
            obtain ⟨hcert, hgood⟩ := step_certified ha hmem
            obtain ⟨tl, htl⟩ := run_states (S := S) (rules := rules) strat goal f r
            have ih := run_sound strat goal f r hgood
            show Chain _ (a :: (run S rules strat goal f r).states)
            rw [htl] at ih ⊢
            exact .cons hcert ih
          · exact .single a

/-- A path in the search: newest state first, a chain of certified reactions
    read backwards, from `a`, ending at a good state. -/
def PathOk (a : BD Ctrl) (p : List (BD Ctrl)) : Prop :=
  Chain (fun x y => Certified S rules y x) p ∧ p.getLast? = some a ∧
    ∃ b t, p = b :: t ∧ Good S b

theorem expand_ok {a : BD Ctrl} {paths : List (List (BD Ctrl))}
    (h : ∀ p ∈ paths, PathOk (S := S) (rules := rules) a p) :
    ∀ p ∈ expand S rules paths, PathOk (S := S) (rules := rules) a p := by
  intro q hq
  unfold expand at hq
  rw [List.mem_flatMap] at hq
  obtain ⟨p, hp, hq⟩ := hq
  obtain ⟨hc, hlast, b, t, rfl, hb⟩ := h p hp
  simp only [List.mem_map] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨k, o, r⟩ := x
  obtain ⟨hcert, hr⟩ := step_certified hb hx
  refine ⟨.cons hcert hc, ?_, r, _, rfl, hr⟩
  rw [List.getLast?_cons_cons]; exact hlast

/-- **(S5) What the search finds is a chain of certified reactions from `a`
    to a state where the goal holds.** -/
theorem search_sound (goal : BD Ctrl → Bool) {a : BD Ctrl} :
    ∀ f (paths : List (List (BD Ctrl))) (q : List (BD Ctrl)),
      (∀ p ∈ paths, PathOk (S := S) (rules := rules) a p) →
      search S rules goal f paths = some q →
      Chain (Certified S rules) q ∧ q.head? = some a ∧ ∃ b, q.getLast? = some b ∧ goal b = true := by
  intro f
  induction f with
  | zero =>
      intro paths q hok hs
      simp only [search, Option.map_eq_some_iff] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      obtain ⟨hc, hlast, b, t, rfl, -⟩ := hok p (List.mem_of_find?_eq_some hp)
      exact ⟨Chain.reverse hc, by rw [List.head?_reverse]; exact hlast,
        b, by rw [List.getLast?_reverse]; rfl, by have h := List.find?_some hp; exact h⟩
  | succ f ih =>
      intro paths q hok hs
      simp only [search] at hs
      split at hs
      · rename_i p hp
        cases hs
        obtain ⟨hc, hlast, b, t, rfl, -⟩ := hok p (List.mem_of_find?_eq_some hp)
        exact ⟨Chain.reverse hc, by rw [List.head?_reverse]; exact hlast,
          b, by rw [List.getLast?_reverse]; rfl, by have h := List.find?_some hp; exact h⟩
      · exact ih _ q (expand_ok hok) hs

/-- **Search from a good agent.** -/
theorem search_from (goal : BD Ctrl → Bool) {a : BD Ctrl} (ha : Good S a) (f : Nat)
    {q : List (BD Ctrl)} (hs : search S rules goal f [[a]] = some q) :
    Chain (Certified S rules) q ∧ q.head? = some a ∧ ∃ b, q.getLast? = some b ∧ goal b = true :=
  search_sound goal f [[a]] q (fun p hp => by
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨.single a, rfl, a, [], rfl, ha⟩) hs

end Run

end BigraphSim


/-! ## Tests -/

namespace BigraphSim.Test

open BigraphSim BigraphSim.Run

/-- The number of `k`s. -/
def countK (d : BD T) : Nat := d.items.countP fun | .node .k _ _ => true | _ => false

/-- Two rooms side by side, each holding a `k` on an edge of its own. -/
def twoRooms : BD T :=
  ⟨1, [], [.node .room (.root 0) [], .node .k (.node 0) [.edge 4], .node .room (.root 0) [],
    .node .k (.node 2) [.edge 5], .edge, .edge], [], []⟩

example : twoRooms.check sig = true := by decide
/-- Small step: `addK` in either room, each independent of the other. -/
example : ((small sig [addK] twoRooms).map (·.2)) = [[1], [0]] := by decide
/-- In `good`, every step touches the one room: no independence. -/
example : ((small sig [addK, delK] good).map (·.2)) = [[], [], []] := by decide
/-- `autoUnique` with every rule internal: two ways to delete a `k` is a real
    choice, so the run stops at once and says so. -/
example : (run sig [delK] (autoUnique fun _ => true) (fun _ => false) 5 good).stop = .choice 2 := by
  decide
/-- `first`: delete one `k`; then the room holds only one, which `delK`
    cannot take (its site would be empty), so the run is stuck. -/
example : ((run sig [delK] first (fun _ => false) 5 good).states.length,
    (run sig [delK] first (fun _ => false) 5 good).stop) = (2, .stuck) := by decide
/-- `autoUnique` with only `addK` internal fires it, the unique internal step,
    until the room holds four `k`s. -/
example : ((run sig [addK, delK] (autoUnique (· == 0)) (fun d => countK d == 4) 10 good).states.map
    countK, (run sig [addK, delK] (autoUnique (· == 0)) (fun d => countK d == 4) 10 good).stop) =
    ([2, 3, 4], .goal) := by decide
/-- Search: the shortest path from `good` to three `k`s is one `addK`. -/
example : ((search sig [addK, delK] (fun d => countK d == 3) 3 [[good]]).map
    fun q => q.map countK) = some [2, 3] := by decide
/-- Search: one `k` is reachable by one `delK`. -/
example : ((search sig [addK, delK] (fun d => countK d == 1) 3 [[good]]).map
    fun q => q.map countK) = some [2, 1] := by decide

/-- **The run above is a chain of certified reactions** of the library's BRS. -/
example : Chain (Certified sig [addK, delK])
    (run sig [addK, delK] (autoUnique (· == 0)) (fun d => countK d == 4) 10 good).states :=
  run_sound _ _ 10 good ⟨by decide, rfl, rfl⟩

end BigraphSim.Test
