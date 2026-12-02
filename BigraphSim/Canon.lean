/-
  **Equality up to renumbering** (spike D2 of the data design).

  Two descriptions are equal up to renumbering when each, renumbered by a
  checked `Ren`, gives the same data.  By `perm_sound` (S2a) the library
  bigraphs are then equal up to support translation.

  The renumberings are FOUND by an untrusted heuristic (colour refinement,
  then a stable sort) and CHECKED; the heuristic may fail on graphs with
  non-trivial symmetries, and then the check says no, never yes wrongly.
  Everything is structural recursion on `Nat` and lists, so the kernel can
  evaluate it (`decide +kernel`): no `UInt64` hashing.
-/
import BigraphSim.Ren

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

namespace Canon

variable {Ctrl : Type} [DecidableEq Ctrl]

/-- Mix two colours. -/
def mixN (a b : Nat) : Nat := (a * 1000003 + b + 1) % 2305843009213693951

/-- Insert `x` after every element whose key is at most its key (stable). -/
def ins (key : Nat → Nat) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if key x < key y then x :: y :: ys else y :: ins key x ys

/-- Stable insertion sort by `key`. -/
def isort (key : Nat → Nat) (l : List Nat) : List Nat := l.foldl (fun acc x => ins key x acc) []

/-- The points of a description: (link, node, port). -/
def points (d : BD Ctrl) : List (Lk × Nat × Nat) :=
  (List.range d.n).flatMap fun v => match d.items[v]? with
    | some (Item.node _ _ ls) => (List.range ls.length).filterMap fun i => (ls[i]?).map fun l => (l, v, i)
    | _ => []

/-- One round of colour refinement. -/
def round (d : BD Ctrl) (pts : List (Lk × Nat × Nat)) (c : List Nat) : List Nat :=
  (List.range d.n).map fun v =>
    let col := fun u => c.getD u 0
    let kids := isort id (((List.range d.n).filter fun u => d.parOf u == some (.node v)).map col)
    let par := match d.parOf v with
      | some (.node u) => col u
      | some (.root r) => r + 7
      | none => 3
    let ports := (pts.filter (·.2.1 == v)).map fun (l, _, i) =>
      (isort id ((pts.filter fun q => q.1 == l && q.2.1 != v).map fun q => mixN (col q.2.1) q.2.2)).foldl mixN i
    mixN (mixN (mixN (col v) (kids.foldl mixN 11)) par) (ports.foldl mixN 13)

/-- **Colours**, from the code of each control in the reference list `refs`
    (shared by the two descriptions compared, so codes agree). -/
def colours (refs : List Ctrl) (d : BD Ctrl) : List Nat :=
  let pts := points d
  let c0 := (List.range d.n).map fun v => match d.ctrl v with
    | some c => refs.idxOf c + 1
    | none => 0
  round d pts (round d pts (round d pts c0))

/-- **The renumbering found**: nodes by colour, then edges by their first
    point, then anything else.  A heuristic, NOT a canonical form: two
    descriptions equal up to renumbering may get different results (the
    namespace name says more than the code does).  Every use passes the
    result through `Ren.check`. -/
def ren (refs : List Ctrl) (d : BD Ctrl) : Ren :=
  let col := colours refs d
  let nodes := isort (fun v => col.getD v 0) ((List.range d.n).filter fun v => (d.ctrl v).isSome)
  let rank := fun v => nodes.idxOf v
  let pts := points d
  let first := fun e => (pts.filter (·.1 == Lk.edge e)).foldl (fun m q => min m (rank q.2.1 * 64 + q.2.2)) (64 * d.n + 64)
  let edges := isort first ((List.range d.n).filter d.isEdge)
  let rest := (List.range d.n).filter fun v => !(d.ctrl v).isSome && !d.isEdge v
  let order := nodes ++ edges ++ rest
  ⟨(List.range d.n).map (order.idxOf ·), order⟩

/-- The controls, in order. -/
def ctrlsOf (d : BD Ctrl) : List Ctrl := (List.range d.n).filterMap d.ctrl

/-- **Equal up to renumbering**, checked. -/
def eqUpTo (x y : BD Ctrl) : Bool :=
  let refs := ctrlsOf x ++ ctrlsOf y
  let ρ := ren refs x
  let σ := ren refs y
  ρ.check x.n && σ.check y.n && decide (x.perm ρ = y.perm σ)

/-- What `eqUpTo` certifies. -/
theorem eqUpTo_spec {x y : BD Ctrl} (h : eqUpTo x y = true) :
    ∃ ρ σ : Ren, ρ.check x.n = true ∧ σ.check y.n = true ∧ x.perm ρ = y.perm σ := by
  unfold eqUpTo at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, _, h.1.1, h.1.2, h.2⟩

end Canon

end BigraphSim

