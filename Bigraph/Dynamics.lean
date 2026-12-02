/-
  The worked examples of the bigraph tutorial's chapter on dynamics
  (Chapter II), kernel-checked.

  Documentation is derived from the Lean, never kept beside it.  Every
  process the page draws or writes in CCS notation is a
  definition below (the generator prints the notation from the term), and
  every reaction it states is a theorem below.

  Channels are natural numbers; the page writes `0`, `1`, `2` as `a`, `b`,
  `c`, and a send on `a` as `ā`.
-/
import Bigraph.CCSBindIff

namespace Bigraph.Dynamics

open Bigraph Bg Bigraph.CCSFull
open Locus.CCSFull (Chan Act Proc Sum SC Red InSum co NamesIn)

/-! ## Printing controls -/

/-- A control of the widened signature prints as its constructor, checked
    against `repr` as in `Bigraph/Tutorial.lean`. -/
instance : ToString Bigraph.CCSFull.Ctl :=
  ⟨fun | .alt => "alt" | .snd => "snd" | .rcv => "rcv" | .rsnd => "rsnd" | .rrcv => "rrcv"
       | .nu => "nu"⟩

#guard [Bigraph.CCSFull.Ctl.alt, .snd, .rcv, .rsnd, .rrcv, .nu].all fun c =>
  toString c == ((repr c).pretty.splitOn ".").getLast!

/-- …and so does a control of the finite signature. -/
instance : ToString Bigraph.CCS.Ctl := ⟨fun | .snd => "snd" | .rcv => "rcv"⟩

#guard [Bigraph.CCS.Ctl.snd, .rcv].all fun c =>
  toString c == ((repr c).pretty.splitOn ".").getLast!

/-! ## Names -/

/-- The channels `a`, `b`, `c`. -/
def Xabc : NameSet Nat := ⟨[0, 1, 2], by decide⟩

/-- The environment of a closed process: it is never consulted. -/
def ρ0 : Nat → Nat := fun _ => 0

instance (X : List Nat) (ρ : Nat → Nat) (p : Proc) : Decidable (NamesIn X ρ p) :=
  inferInstanceAs (Decidable (∀ n ∈ p.fn ρ 0, n ∈ X))

def a : Chan := .free 0
def b : Chan := .free 1
def c : Chan := .free 2
/-- The innermost binder. -/
def y : Chan := .bound 0

/-- `α.0`, as a one-summand sum. -/
def pre0 (α : Act) : Proc := .sum (.pre α .nil)

/-- Membership of the fragment, for the examples: unfold and close. -/
macro "wf" : tactic => `(tactic| simp [Locus.CCSFull.Proc.WF, Locus.CCSFull.Sum.WF,
  Locus.CCSFull.Proc.ResFree, Locus.CCSFull.Sum.ResFree, pre0])

/-- The bigraph a figure draws: the encoding over `a`, `b`, `c`. -/
def encode (p : Proc) (h : NamesIn Xabc.names ρ0 p := by decide) : Bg sig Iface.origin ⟨1, Xabc⟩ :=
  enc Xabc ρ0 p h

/-! ## Encodings -/

/-- **A sum**: one `alt` node, a prefix node for each summand. -/
def pSum : Proc := .sum (.plus (.pre (.snd a) .nil) (.pre (.rcv b) (pre0 (.snd c))))

/-- **A replicated prefix**: an `rrcv` node around its body. -/
def pRep : Proc := .rep (.rcv a) (pre0 (.snd b))

/-- **A restriction**: an edge, linking every port on the bound channel. -/
def pRes : Proc := .res (.par (pre0 (.snd y)) (pre0 (.rcv y)))

/-! ## Reactions -/

/-- Two sums communicating on `a`; the other summands are discarded. -/
def pChoice : Proc :=
  .par (.sum (.plus (.pre (.snd a) .nil) (.pre (.rcv b) .nil))) (.sum (.pre (.rcv a) (pre0 (.snd c))))

def qChoice : Proc := .par .nil (pre0 (.snd c))

theorem red_choice : Red pChoice qChoice :=
  .comm (.left .here) .here rfl

theorem react_choice :
    React ccsRules (agent Xabc ρ0 pChoice (by decide)) (agent Xabc ρ0 qChoice (by decide)) :=
  red_sound red_choice Xabc ρ0 (by simp [pChoice]; wf) (by decide)

/-- A replicated receive and a send: the body is copied out. -/
def pRepl : Proc := .par (.rep (.rcv a) (pre0 (.snd b))) (pre0 (.snd a))

def qRepl : Proc := .par (.par (.rep (.rcv a) (pre0 (.snd b))) (pre0 (.snd b))) .nil

theorem red_repl : Red pRepl qRepl :=
  .repSum .here rfl

theorem react_repl :
    React ccsRules (agent Xabc ρ0 pRepl (by decide)) (agent Xabc ρ0 qRepl (by decide)) :=
  red_sound red_repl Xabc ρ0 (by simp [pRepl]; wf) (by decide)

/-- A private channel: the restriction stays round the reduct. -/
def qRes : Proc := .res (.par .nil .nil)

theorem red_res : Red pRes qRes :=
  .res (.comm .here .here rfl)

theorem react_res :
    React ccsRules (agent Xabc ρ0 pRes (by decide)) (agent Xabc ρ0 qRes (by decide)) :=
  red_sound red_res Xabc ρ0 (by simp [pRes]; wf) (by decide)

/-! ## The boundary of stage 1 -/

/-- `νy.!a.ȳ`: every copy of the body sends on the same `y`. -/
def pOut : Proc := .res (.rep (.rcv a) (pre0 (.snd y)))

/-- `!a.νy.ȳ`: every copy has its own `y`. -/
def pIn : Proc := .rep (.rcv a) (.res (pre0 (.snd y)))

/-- **One agent, two processes**: the encoding cannot place the edge of
    `νy`, and CCS does not identify the two. -/
theorem boundary :
    agent Xabc ρ0 pOut (by decide) = agent Xabc ρ0 pIn (by decide) ∧ ¬ SC pOut pIn :=
  ⟨res_rep_agent Xabc ρ0 (.rcv a) 0 rfl _ _ _, res_rep_not_sc _ _ trivial⟩

/-! ## Stage 2: restriction with a place -/

/-- The bigraph a stage-2 figure draws: restriction a binder node. -/
def encodeB (p : Proc) (h : NamesIn Xabc.names ρ0 p := by decide) : Bg sig Iface.origin ⟨1, Xabc⟩ :=
  encB Xabc ρ0 p h

/-- **Stage 2 tells them apart**: the binder node of `νy` is outside the
    replicated prefix in one, inside it in the other. -/
theorem boundaryB : agentB Xabc ρ0 pOut (by decide) ≠ agentB Xabc ρ0 pIn (by decide) :=
  res_rep_agentB_ne Xabc ρ0 (.rcv a) _ _ _

/-- `!a.νy.ȳ | ā.0`: a server whose every copy has its own `y`, and a
    client. -/
def pPriv : Proc := .par pIn (pre0 (.snd a))

/-- One copy served, with its own `y`, apart from the server's. -/
def qPriv : Proc := .par (.par pIn (.res (pre0 (.snd y)))) .nil

theorem red_priv : Red pPriv qPriv :=
  .repSum .here rfl

/-- **The copy gets its own private channel**: a reaction of the second
    encoding, outside the stage-1 fragment. -/
theorem react_priv :
    React ccsRulesB (agentB Xabc ρ0 pPriv (by decide)) (agentB Xabc ρ0 qPriv (by decide)) :=
  red_soundB red_priv Xabc ρ0 (by decide)

theorem not_wf_priv : ¬ pPriv.WF := fun h => h.1

/-! ## The finite check: the two-futures agent -/

/-- The channels `a`, `b` of the finite check. -/
def Xab : NameSet Nat := ⟨[0, 1], by decide⟩

/-- The bigraph a figure of the finite check draws. -/
def encode₀ (p : Locus.CCS.Proc) (h : Bigraph.CCS.NamesIn Xab p := by decide) :
    Bg Bigraph.CCS.sig Iface.origin ⟨1, Xab⟩ :=
  Bigraph.CCS.enc Xab p h

end Bigraph.Dynamics

/-! ## Axiom bounds -/

