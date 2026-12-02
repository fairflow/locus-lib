/-
  **A pruned search for the matcher** (2026-10-10).

  `Match.embeds` lists every control-preserving injective map from the
  redex's nodes to the agent's, and `Match.guard` then refuses the maps
  whose parents do not fit.  With two sessions most maps are refused: a
  redex of `k` nodes has about `2^k` maps and one or two survive.

  `embedsF` refuses a map as soon as it is extended wrongly, by the two
  tests `guard` makes: a redex node inside a redex node goes inside its
  image, and the nodes under one redex root go under one place.  The search
  stays untrusted: `occurrencesF` keeps only certificates that pass the
  proved checker, so every theorem about checked occurrences applies
  (`occurrencesF_check`).

  That `occurrencesF` returns the same list as `Match.occurrences` is
  PROVED in the project's logic library (2026-10-12):
  `Bigraph.Logic.FastBridge.occurrencesF_eq :
     Match.occurrencesF S fam rule a = Match.occurrences S fam rule a`
  (`Logic/MatchFastBridge.lean`; this file cannot import it).  So the
  logic library's theorems about `Match.occurrences` apply to this search.
  The bridge takes the pruning test as a parameter
  (`occurrencesP_eq_of_guard`): a change to the pruning here must be told
  to the logic library first.
-/
import BigraphSim.Match

set_option autoImplicit false

namespace BigraphSim

open Bigraph Bigraph.Concrete

namespace Match

variable {Ctrl : Type} [DecidableEq Ctrl]

/-- **May `φ` be extended by `v ↦ u`?**  The parent tests of `guard`, on
    the part of the map built so far. -/
def fitsPar (R a : BD Ctrl) (φ : List (Nat × Nat)) (v u : Nat) : Bool :=
  (match R.parOf v with
    | some (.node v') => match look φ v' with
        | some u' => a.parOf u == some (.node u')
        | none => true
    | some (.root r) => φ.all fun (w, x) => R.parOf w != some (.root r) || a.parOf x == a.parOf u
    | none => true) &&
  φ.all fun (w, x) => R.parOf w != some (.node v) || a.parOf x == some (.node u)

/-- **Control-preserving injective maps whose parents fit**, built node by
    node. -/
def embedsF (R a : BD Ctrl) : List (List (Nat × Nat)) :=
  let na := nodes a
  (nodes R).foldl (fun acc v => acc.flatMap fun φ =>
    (na.filter fun u => a.ctrl u == R.ctrl v && !(φ.any (·.2 == u)) && fitsPar R a φ v u).map
      fun u => φ ++ [(v, u)]) [[]]

/-- Every candidate of the pruned search. -/
def candidatesF (rule : RuleD Ctrl) (a : BD Ctrl) : List (Except String (Occ Ctrl)) :=
  (embedsF rule.redex a).flatMap (certs rule a)

/-- **The checked occurrences found by the pruned search.** -/
def occurrencesF (S : Sig Ctrl) (fam : RuleD Ctrl → Bool) (rule : RuleD Ctrl) (a : BD Ctrl) :
    List (Occ Ctrl) :=
  (candidatesF rule a).filterMap fun
    | .ok o => if o.check S fam a then some o else none
    | .error _ => none

/-- **What the pruned search returns passes the proved checker.** -/
theorem occurrencesF_check {S : Sig Ctrl} {fam : RuleD Ctrl → Bool} {rule : RuleD Ctrl}
    {a : BD Ctrl} {o : Occ Ctrl} (h : o ∈ occurrencesF S fam rule a) : o.check S fam a = true := by
  unfold occurrencesF at h
  rw [List.mem_filterMap] at h
  obtain ⟨c, -, hc⟩ := h
  cases c with
  | error _ => cases hc
  | ok o' =>
      simp only at hc
      cases hk : o'.check S fam a with
      | false => rw [hk] at hc; cases hc
      | true => rw [hk] at hc; cases hc; exact hk

end Match

end BigraphSim

