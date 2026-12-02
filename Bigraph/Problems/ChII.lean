/-
  **The problem book for Chapter II**: the answers
  that Lean checks.  Each declaration is named in the page's last line of the
  problem it answers.  The problems in Lean are in `ChIILean.lean`.

  Chapter II is the tutorial's chapter on dynamics; its Lean is `Bigraph/React.lean`
  (activity, rules, reaction, instances), `Bigraph/CCSFull*.lean` and
  `Bigraph/Dynamics.lean` (CCS and its encoding), and `Bigraph/Toy.lean` (the
  panels and the list).
-/
import Bigraph.Dynamics
import Bigraph.Toy
import Meta.Audit

set_option autoImplicit false

namespace Bigraph.Problems.ChII

open Bigraph Bg Bigraph.CCSFull Bigraph.Dynamics
open Locus.CCSFull (Chan Act Proc Sum SC Red InSum co NamesIn)

/-! ## Problem II.1: activity of a composite (Milner's Exercise 7.1) -/

/-- The active ion `A`, with one site inside. -/
abbrev A := Examples.box .act
/-- The passive ion `B`. -/
abbrev B := Examples.box .pas

/-- `F = A ⊗ 1`: one site, inside an `A`, and an empty second region. -/
abbrev F : Bg Examples.sig (Iface.ofWidth (Name := Nat) 1) (Iface.ofWidth 1 ⊗ᵢ Iface.ofWidth 1) :=
  A ⊗ (merge Examples.sig 0 : Bg Examples.sig (Iface.ofWidth (Name := Nat) 0) (Iface.ofWidth 1))

/-- `G = merge₂ ◦ (A ⊗ B)`: an `A` and a `B` side by side in one region,
    a site in each. -/
abbrev G : Bg Examples.sig (Iface.ofWidth (Name := Nat) 1 ⊗ᵢ Iface.ofWidth 1) (Iface.ofWidth 1) :=
  merge Examples.sig 2 ◦ (A ⊗ B)

/-! ## Problems II.4 and II.10: what the three CCS rules copy -/

/-- The instantiations of the three rules, as lists: reactum site `j` is
    filled from redex site `ϱ j`. -/
theorem inst_maps :
    (List.ofFn Bigraph.Shapes.ssInst).map Fin.val = [0, 2] ∧ (List.ofFn rsInst).map Fin.val = [0, 0, 1] ∧
    (List.ofFn rrInst).map Fin.val = [0, 1, 0, 1] := by decide

/-- Problem II.7: the faces of the three rules on channel `0` (`a`), the
    first sum sending: the two-sums rule has four sites and its reactum two;
    the server-and-sum rule three and three; the two-servers rule two and
    four.  All share the outer face `⟨1, {a}⟩`. -/
theorem rule_faces :
    (ssRule true 0).m = 4 ∧ (ssRule true 0).m' = 2 ∧ (ssRule true 0).J.width = 1 ∧
      (ssRule true 0).J.names.names = [0] ∧ (rsRule true 0).m = 3 ∧ (rsRule true 0).m' = 3 ∧
      (rrRule true 0).m = 2 ∧ (rrRule true 0).m' = 4 := by decide

/-! ## Problems II.12–II.14: the toy -/

open ToyFig BigraphSim in
/-- Problem II.12: two toggles at once.  Every interleaving ends with the
    shown panel holding a `pong`; the hidden panel holds a `pong` if the
    released `ping` reacted between the toggles, and a `ping` if not.  Both
    happen. -/
theorem two_toggles :
    (terminals 6 (placeTop (placeTop pinged .toggle) .toggle)).map
        (fun d => (kidsOf d .shown, kidsOf d .hidden)) =
      [([.pong], [.ping]), ([.pong], [.pong]), ([.pong], [.ping]), ([.pong], [.pong])] := by
  decide +kernel

open ToyFig BigraphSim in
/-- Problem II.13: `add 1` in the list `1, 3` stops at the first cell: two
    reactions, and the list is unchanged. -/
theorem add_one_present :
    (go (placeIn list13 .list (.add 1))).fired.length = 2 ∧
      walk (final (go (placeIn list13 .list (.add 1)))) = [1, 3] := by
  decide +kernel

open ToyFig BigraphSim in
/-- Problem II.14: `add 2` again, in the list `1, 3, 2` that the first
    `add 2` left: four reactions, the last a hit, and the list is unchanged. -/
theorem add_two_again :
    (go (placeIn (final (go add2)) .list (.add 2))).fired.length = 4 ∧
      walk (final (go (placeIn (final (go add2)) .list (.add 2)))) = [1, 3, 2] := by
  decide +kernel

/-! ## Problem II.15: counting the parts of an encoding -/

/-- The encodings of `ā.0 + b.c̄.0`, `!a.b̄.0` and `ν(ȳ.0 | y.0)`: five
    nodes, three nodes, and four nodes with one edge. -/
theorem encode_counts :
    (encode pSum).finV.elems.length = 5 ∧ (encode pRep).finV.elems.length = 3 ∧
      (encode pRes).finV.elems.length = 4 ∧ (encode pRes).finE.elems.length = 1 := by
  decide

/-! ## Problem II.16: two clients of one server -/

/-- `!a.b̄.0 | ā.0 | ā.0`. -/
def pTwo : Proc := .par (.par (.rep (.rcv a) (pre0 (.snd b))) (pre0 (.snd a))) (pre0 (.snd a))

/-- After the first client is served. -/
def qTwo : Proc :=
  .par (.par (.par (.rep (.rcv a) (pre0 (.snd b))) (pre0 (.snd b))) .nil) (pre0 (.snd a))

/-- The first client is served. -/
theorem red_two : Red pTwo qTwo := .parL _ (.repSum .here rfl)

/-- Problem II.16: the reduction is a reaction (Theorem II.7, soundness). -/
theorem react_two :
    React ccsRules (agent Xabc ρ0 pTwo (by decide)) (agent Xabc ρ0 qTwo (by decide)) :=
  red_sound red_two Xabc ρ0 (by simp [pTwo]; wf) (by decide)

/-! ## Problem II.17: the fragment -/

/-- `ν(ȳ.0 | y.0)` and `νy.!a.ȳ` are in the fragment; `!a.νy.ȳ` is not. -/
theorem fragment : pRes.WF ∧ pOut.WF ∧ ¬ pIn.WF := by
  refine ⟨by simp [pRes]; wf, by simp [pOut]; wf, ?_⟩
  simp [pIn, Locus.CCSFull.Proc.WF, Locus.CCSFull.Proc.ResFree]

/-! ## Problem II.20: scope extrusion, one agent -/

/-- `a.0 | ν(ȳ.0)` and `ν(a.0 | ȳ.0)`: congruent by scope extrusion (the
    shifted `a.0` is `a.0`, its channel being free), so one agent
    (Theorem II.6). -/
theorem extrusion_agent :
    agent Xabc ρ0 (.par (pre0 (.rcv a)) (.res (pre0 (.snd y)))) (by decide)
      = agent Xabc ρ0 (.res (.par (pre0 (.rcv a)) (pre0 (.snd y)))) (by decide) :=
  sc_sound (.resPar _ _ rfl) (by decide)

end Bigraph.Problems.ChII

#axioms_within Bigraph.Problems.ChII.F [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.G [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.inst_maps [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.rule_faces [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.two_toggles [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.add_one_present [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.add_two_again [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.encode_counts [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.react_two [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.fragment [propext, Quot.sound]
#axioms_within Bigraph.Problems.ChII.extrusion_agent [propext, Quot.sound]
