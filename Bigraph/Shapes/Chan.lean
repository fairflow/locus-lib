/-
  **Channels with de Bruijn binders**, for calculi whose terms are read as
  bigraphs (`Bigraph/Shapes/Core.lean`).  A channel is a free name, or the
  name bound by the `i`-th enclosing binder; so α-equivalent terms are
  equal, and moving a term under a binder shifts its indices instead of
  renaming.  Nothing here depends on a calculus.
-/

set_option autoImplicit false

namespace Bigraph.Shapes

/-- A channel: a free name, or the name bound by the `i`-th enclosing binder. -/
inductive Chan where
  | free (n : Nat)
  | bound (i : Nat)
deriving DecidableEq, Repr

/-- The exchange of indices `k` and `k + 1`. -/
def swapN (k i : Nat) : Nat := if i = k then k + 1 else if i = k + 1 then k else i

theorem swapN_succ (k i : Nat) : swapN (k + 1) (i + 1) = swapN k i + 1 := by
  unfold swapN
  by_cases h1 : i = k
  · rw [if_pos (by omega), if_pos h1]
  · by_cases h2 : i = k + 1
    · rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]

theorem swapN_zero (k : Nat) : swapN (k + 1) 0 = 0 := by
  unfold swapN; rw [if_neg (by omega), if_neg (by omega)]

namespace Chan

/-- Indices at or above the cutoff `k` move up by one. -/
def shift (k : Nat) : Chan → Chan
  | .free n => .free n
  | .bound i => if i < k then .bound i else .bound (i + 1)

/-- Its free names under `k` binders, `ρ` naming the indices that escape. -/
def fv (ρ : Nat → Nat) (k : Nat) : Chan → List Nat
  | .free n => [n]
  | .bound i => if i < k then [] else [ρ (i - k)]

/-- Its name, `ρ` naming the indices. -/
def name (ρ : Nat → Nat) : Chan → Nat
  | .free n => n
  | .bound i => ρ i

theorem fv_shift (ρ : Nat → Nat) {j k : Nat} (hj : j ≤ k) (c : Chan) :
    (c.shift j).fv ρ (k + 1) = c.fv ρ k := by
  cases c with
  | free n => rfl
  | bound i =>
      simp only [shift]
      by_cases hi : i < j
      · rw [if_pos hi]
        simp only [fv, if_pos (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hi hj)),
          if_pos (Nat.lt_of_lt_of_le hi hj)]
      · rw [if_neg hi]
        simp only [fv]
        by_cases hk : i < k
        · rw [if_pos (Nat.succ_lt_succ hk), if_pos hk]
        · rw [if_neg (fun h => hk (Nat.lt_of_succ_lt_succ h)), if_neg hk, Nat.add_sub_add_right]

/-- Indices `k` and `k + 1` exchanged: the two innermost of three binders
    trade places when `k = 0`. -/
def swap (k : Nat) : Chan → Chan
  | .free n => .free n
  | .bound i => .bound (swapN k i)

/-- Exchanging two indices below the depth changes no free name. -/
theorem fv_swap (ρ : Nat → Nat) {j k : Nat} (hjk : j + 2 ≤ k) (c : Chan) :
    (c.swap j).fv ρ k = c.fv ρ k := by
  cases c with
  | free n => rfl
  | bound i =>
      show (if swapN j i < k then [] else [ρ (swapN j i - k)]) = (if i < k then [] else [ρ (i - k)])
      unfold swapN
      by_cases h1 : i = j
      · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]
      · by_cases h2 : i = j + 1
        · rw [if_neg h1, if_pos h2, if_pos (by omega), if_pos (by omega)]
        · rw [if_neg h1, if_neg h2]

/-- Under one more binder, the exchange moves up one. -/
theorem shift_swap (k : Nat) (c : Chan) : (c.swap k).shift 0 = (c.shift 0).swap (k + 1) := by
  cases c with
  | free n => rfl
  | bound i =>
      show (if swapN k i < 0 then Chan.bound (swapN k i) else Chan.bound (swapN k i + 1)) =
        (if i < 0 then Chan.bound i else Chan.bound (i + 1)).swap (k + 1)
      rw [if_neg (Nat.not_lt_zero _), if_neg (Nat.not_lt_zero _)]
      show Chan.bound (swapN k i + 1) = Chan.bound (swapN (k + 1) (i + 1))
      rw [swapN_succ]

end Chan

end Bigraph.Shapes
